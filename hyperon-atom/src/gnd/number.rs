use crate::*;

use std::borrow::Cow;
use std::fmt::Display;
use std::cmp::Ordering;
use std::num::IntErrorKind;
use std::sync::Arc;
use num_bigint::{BigInt, Sign};
use num_traits::{FromPrimitive, Signed, ToPrimitive};

pub const ATOM_TYPE_NUMBER : Atom = sym!("Number");

#[derive(Clone, Debug)]
pub enum Number {
    Integer(i64),
    Float(f64),
    BigInt(LargeInteger),
}

/// An exact integer outside the i64 range. Cloning a number shares its digits.
#[derive(Clone, Debug)]
pub struct LargeInteger(Arc<BigInt>);

impl AsRef<BigInt> for LargeInteger {
    fn as_ref(&self) -> &BigInt {
        &self.0
    }
}

impl PartialEq<Self> for Number {
    fn eq(&self, other: &Self) -> bool {
        self.partial_cmp(other) == Some(Ordering::Equal)
    }
}

impl PartialOrd<Self> for Number {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        match (self, other) {
            (Self::Integer(a), Self::Integer(b)) => Some(a.cmp(b)),
            (Self::Float(a), Self::Float(b)) => a.partial_cmp(b),
            (Self::Integer(a), Self::Float(b)) => compare_integer_float(*a, *b),
            (Self::Float(a), Self::Integer(b)) => compare_integer_float(*b, *a).map(Ordering::reverse),
            (Self::BigInt(a), Self::BigInt(b)) => Some(a.as_ref().cmp(b.as_ref())),
            (Self::BigInt(a), Self::Integer(_)) => Some(a.cmp_small()),
            (Self::Integer(_), Self::BigInt(b)) => Some(b.cmp_small().reverse()),
            (Self::BigInt(a), Self::Float(b)) => compare_bigint_float(a, *b),
            (Self::Float(a), Self::BigInt(b)) => compare_bigint_float(b, *a).map(Ordering::reverse),
        }
    }
}

// Keep the integer exact. Within this half-open interval the truncated float
// fits in i64; only an equal truncation needs its fractional part examined.
const I64_END: f64 = 9223372036854775808.0;

fn compare_integer_float(integer: i64, float: f64) -> Option<Ordering> {
    if float.is_nan() { return None; }
    if float >= I64_END { return Some(Ordering::Less); }
    if float < -I64_END { return Some(Ordering::Greater); }
    let integral_order = integer.cmp(&(float as i64));
    if integral_order != Ordering::Equal {
        Some(integral_order)
    } else {
        0.0f64.partial_cmp(&float.fract())
    }
}

impl LargeInteger {
    fn cmp_small(&self) -> Ordering {
        if self.0.sign() == Sign::Minus { Ordering::Less } else { Ordering::Greater }
    }
}

fn compare_bigint_float(integer: &LargeInteger, float: f64) -> Option<Ordering> {
    if float.is_nan() { return None; }
    if float == f64::INFINITY { return Some(Ordering::Less); }
    if float == f64::NEG_INFINITY { return Some(Ordering::Greater); }
    if (-I64_END..I64_END).contains(&float) { return Some(integer.cmp_small()); }
    let truncated = BigInt::from_f64(float).expect("finite float");
    // At this magnitude the float already has no fractional bits.
    Some(integer.as_ref().cmp(&truncated))
}

impl Into<Number> for i64 {
    fn into(self) -> Number {
        Number::Integer(self)
    }
}

impl Into<Number> for f64 {
    fn into(self) -> Number {
        Number::Float(self)
    }
}

impl Into<i64> for Number {
    fn into(self) -> i64 {
        match self {
            Number::Integer(n) => n,
            Number::Float(n) => n as i64,
            Number::BigInt(n) if n.as_ref().is_negative() => i64::MIN,
            Number::BigInt(_) => i64::MAX,
        }
    }
}

impl Into<f64> for Number {
    fn into(self) -> f64 {
        match self {
            Number::Integer(n) => n as f64,
            Number::Float(n) => n,
            Number::BigInt(n) => n.as_ref().to_f64().unwrap_or_else(||
                if n.as_ref().is_negative() { f64::NEG_INFINITY } else { f64::INFINITY }),
        }
    }
}

impl TryFrom<&Atom> for Number {
    type Error = &'static str;
    fn try_from(value: &Atom) -> Result<Self, Self::Error> {
        std::convert::TryInto::<&dyn GroundedAtom>::try_into(value).and_then(Self::try_from)
    }
}

impl TryFrom<&dyn GroundedAtom> for Number {
    type Error = &'static str;
    fn try_from(value: &dyn GroundedAtom) -> Result<Self, Self::Error> {
        match value.as_any_ref().downcast_ref::<Self>() {
            Some(number) => Ok(number.clone()),
            None => NumberSerializer::convert(value),
        }
    }
}

impl From<BigInt> for Number {
    fn from(value: BigInt) -> Self {
        match value.to_i64() {
            Some(small) => Self::Integer(small),
            None => Self::BigInt(LargeInteger(Arc::new(value))),
        }
    }
}

impl From<u64> for Number {
    fn from(value: u64) -> Self {
        match i64::try_from(value) {
            Ok(small) => Self::Integer(small),
            Err(_) => BigInt::from(value).into(),
        }
    }
}

impl Number {
    pub fn from_int_str(num: &str) -> Result<Self, String> {
        match num.parse::<i64>() {
            Ok(n) => Ok(Self::Integer(n)),
            Err(error) => {
                if matches!(error.kind(), IntErrorKind::PosOverflow | IntErrorKind::NegOverflow) {
                    // BigInt's parser also accepts underscores. Preserve the integer grammar.
                    let digits = num.strip_prefix(['+', '-']).unwrap_or(num);
                    if digits.bytes().all(|digit| digit.is_ascii_digit()) {
                        if let Ok(value) = num.parse::<BigInt>() {
                            return Ok(value.into());
                        }
                    }
                }
                Err(format!("Could not parse integer: '{num}', {error}"))
            }
        }
    }

    pub fn from_float_str(num: &str) -> Result<Self, String> {
        let n = num.parse::<f64>().map_err(|e| format!("Could not parse float: '{num}', {e}"))?;
        Ok(Self::Float(n))
    }

    /// Promote both operands to float if either is floating point.
    /// Integral operands retain their exact representations.
    pub fn promote(a: Number, b: Number) -> (Number, Number) {
        if matches!(a, Self::Float(_)) || matches!(b, Self::Float(_)) {
            (Self::Float(a.into()), Self::Float(b.into()))
        } else {
            (a, b)
        }
    }

    pub fn from_atom(atom: &Atom) -> Option<Self> {
        Number::try_from(atom).ok()
    }

    /// Convert to a machine integer, with the existing float-to-i64 cast.
    /// Exact integers outside the machine range are rejected.
    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Self::Integer(n) => Some(*n),
            Self::Float(n) => Some(*n as i64),
            Self::BigInt(_) => None,
        }
    }

    /// View an exact integer without copying the digits of a wide value.
    pub fn as_bigint(&self) -> Option<Cow<'_, BigInt>> {
        match self {
            Self::Integer(n) => Some(Cow::Owned((*n).into())),
            Self::Float(_) => None,
            Self::BigInt(n) => Some(Cow::Borrowed(n.as_ref())),
        }
    }

    /// The exact integer equal to an integral float, for numeric hash keys.
    pub fn from_integral_float(value: f64) -> Option<Self> {
        if value.fract() != 0.0 { return None; }
        if (-I64_END..I64_END).contains(&value) {
            Some(Self::Integer(value as i64))
        } else {
            BigInt::from_f64(value).map(Self::from)
        }
    }

    pub fn abs(self) -> Self {
        match self {
            Self::Integer(n) => match n.checked_abs() {
                Some(n) => Self::Integer(n),
                None => BigInt::from(n).abs().into(),
            },
            Self::BigInt(n) if n.as_ref().is_negative() => n.as_ref().abs().into(),
            Self::BigInt(_) => self,
            Self::Float(n) => Self::Float(n.abs()),
        }
    }
}

impl Display for Number {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Integer(n) => write!(f, "{}", n),
            Self::Float(n) => write!(f, "{:?}", n),
            Self::BigInt(n) => Display::fmt(n.as_ref(), f),
        }
    }
}

impl Grounded for Number {
    fn type_(&self) -> Atom {
        ATOM_TYPE_NUMBER
    }

    fn serialize(&self, serializer: &mut dyn serial::Serializer) -> serial::Result {
        match self {
            &Self::Integer(n) => serializer.serialize_i64(n),
            &Self::Float(n) => serializer.serialize_f64(n),
            Self::BigInt(n) => serializer.serialize_bigint(n.as_ref()),
        }
    }
}

#[derive(Default)]
struct NumberSerializer {
    value: Option<Number>,
}

impl serial::Serializer for NumberSerializer {
    fn serialize_i64(&mut self, v: i64) -> serial::Result {
        self.value = Some(Number::Integer(v));
        Ok(())
    }
    fn serialize_f64(&mut self, v: f64) -> serial::Result {
        self.value = Some(Number::Float(v));
        Ok(())
    }
    fn serialize_bigint(&mut self, v: &BigInt) -> serial::Result {
        self.value = Some(v.clone().into());
        Ok(())
    }
}

impl ConvertingSerializer<Number> for NumberSerializer {
    fn check_type(gnd: &dyn GroundedAtom) -> bool {
        gnd.type_() == ATOM_TYPE_NUMBER
    }

    fn into_type(self) -> Option<Number> {
        self.value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn number() {
        assert_eq!(Number::from_int_str("12345").unwrap(), Number::Integer(12345i64));
        assert_eq!(Number::from_float_str("123.45").unwrap(), Number::Float(123.45f64));
        assert_eq!(Number::from_float_str("12345e-02").unwrap(), Number::Float(123.45f64));
        assert_eq!(Number::from_float_str("1.2345e+2").unwrap(), Number::Float(123.45f64));
        assert_eq!(format!("{}", Number::Integer(12345i64)), "12345");
        assert_eq!(format!("{}", Number::Float(123.45f64)), "123.45");
    }

    #[test]
    fn integer_literals_use_a_canonical_representation() {
        assert!(matches!(Number::from_int_str("-9223372036854775808").unwrap(),
                         Number::Integer(i64::MIN)));
        assert!(matches!(Number::from_int_str("+0009223372036854775807").unwrap(),
                         Number::Integer(i64::MAX)));
        for text in ["9223372036854775808", "-9223372036854775809", "340282366920938463463374607431768211456"] {
            let number = Number::from_int_str(text).unwrap();
            assert!(matches!(number, Number::BigInt(_)));
            assert_eq!(number.to_string(), text);
        }
        assert!(Number::from_int_str("9223372036854775808_0").is_err());
        assert!(Number::from_int_str("9223372036854775808.0").is_err());
        assert!(Number::from_int_str("--9223372036854775808").is_err());
        assert!(matches!(Number::from(BigInt::from(42)), Number::Integer(42)));
    }

    #[test]
    fn wide_integer_comparison_uses_the_floats_exact_value() {
        let boundary = Number::from_int_str("9223372036854775808").unwrap();
        let neighbor = Number::from_int_str("9223372036854775809").unwrap();
        assert_eq!(boundary, Number::Float(I64_END));
        assert!(neighbor > Number::Float(I64_END));
        assert!(Number::Integer(i64::MAX) < boundary);
        assert!(Number::from_int_str("-9223372036854775809").unwrap() < Number::Float(-I64_END));
        assert!(neighbor < Number::Float(f64::INFINITY));
        assert_eq!(neighbor.partial_cmp(&Number::Float(f64::NAN)), None);
        let large: BigInt = BigInt::from(1u8) << 200usize;
        assert_eq!(Number::from(large.clone()), Number::Float(2.0_f64.powi(200)));
        assert!(Number::from(large + 1u8) > Number::Float(2.0_f64.powi(200)));
    }

    #[test]
    fn mixed_comparisons_keep_integer_precision() {
        let cases = [
            (9007199254740993, 9007199254740992.0, Ordering::Greater),
            (-9007199254740993, -9007199254740992.0, Ordering::Less),
            (i64::MAX, 9223372036854775808.0, Ordering::Less),
            (i64::MIN, -9223372036854775808.0, Ordering::Equal),
            (0, f64::from_bits(1), Ordering::Less),
            (0, -f64::from_bits(1), Ordering::Greater),
            (0, -0.0, Ordering::Equal),
            (1, 1.25, Ordering::Less),
            (-1, -1.25, Ordering::Greater),
            (42, 42.0, Ordering::Equal),
            (i64::MAX, f64::INFINITY, Ordering::Less),
            (i64::MIN, f64::NEG_INFINITY, Ordering::Greater),
        ];
        for (integer, float, order) in cases {
            let a = Number::Integer(integer);
            let b = Number::Float(float);
            assert_eq!(a.partial_cmp(&b), Some(order));
            assert_eq!(b.partial_cmp(&a), Some(order.reverse()));
            assert_eq!(a == b, order == Ordering::Equal);
        }
        assert_eq!(Number::Integer(0).partial_cmp(&Number::Float(f64::NAN)), None);
        assert_ne!(Number::Integer(0), Number::Float(f64::NAN));
    }

    #[test]
    fn mixed_equality_does_not_bridge_distinct_integers() {
        let low = Number::Integer(9007199254740992);
        let rounded = Number::Float(9007199254740992.0);
        let high = Number::Integer(9007199254740993);
        assert_eq!(low, rounded);
        assert_ne!(rounded, high);
        assert_ne!(low, high);
        for a in [&low, &rounded, &high] {
            for b in [&low, &rounded, &high] {
                for c in [&low, &rounded, &high] {
                    if a == b && b == c { assert_eq!(a, c); }
                }
            }
        }
    }
}
