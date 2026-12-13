; Can a deduction use premises that contradict each other?
;
; PLN deduction concludes P → R from P → Q and Q → R, with a truth value
; computed from all five premises. Its formula only makes sense when the
; premises are consistent: the strength of P → Q must be possible given the
; strengths of P and Q, and likewise for Q → R. The formula from
; trueagi-io/chaining (experimental/common/formula/DeductionFormula.metta,
; MIT / GPL-3.0 dual license) answers (STV 1 0), "no information", when
; they are not.
;
; Here consistency is part of the rule's type. The rule asks for evidence of
; (IsTrue (consistent ...)), and the type checker computes the condition.
; Only (IsTrue True) has evidence, so a deduction from inconsistent premises
; has no type at all.

(: Statement Type)
(: P Statement)
(: Q Statement)
(: R Statement)
(: X Statement)
(: Y Statement)
(: Z Statement)
(: → (-> Statement Statement Statement))
(: TV Type)
(: STV (-> Number Number TV))
(: ≞ (-> Statement TV Type))

; Evidence that a computed condition holds.
(: IsTrue (-> Bool Type))
(: holds (IsTrue True))

; Arithmetic helpers from the chaining repository.
(: min (-> Number Number Number))
(= (min $x $y) (if (< $x $y) $x $y))
(: max (-> Number Number Number))
(= (max $x $y) (if (> $x $y) $x $y))
(: clamp (-> Number Number Number Number))
(= (clamp $x $l $u) (max $l (min $u $x)))

; P(B|A) must lie between the smallest and the largest intersection
; probability that P(A) and P(B) allow.
(: possible-conditional (-> Number Number Number Bool))
(= (possible-conditional $as $bs $abs)
   (and (< 0 $as)
        (and (<= (clamp (/ (- (+ $as $bs) 1) $as) 0 1) $abs)
             (<= $abs (clamp (/ $bs $as) 0 1)))))
(: consistent (-> TV TV TV TV TV Bool))
(= (consistent (STV $ps $pc) (STV $qs $qc) (STV $rs $rc) (STV $pqs $pqc) (STV $qrs $qrc))
   (and (possible-conditional $ps $qs $pqs) (possible-conditional $qs $rs $qrs)))

; The truth value of P → R when the premises are consistent.
(: deduction-tv (-> TV TV TV TV TV TV))
(= (deduction-tv (STV $ps $pc) (STV $qs $qc) (STV $rs $rc) (STV $pqs $pqc) (STV $qrs $qrc))
   (STV (if (< 0.9999 $qs)
            $rs
            (+ (* $pqs $qrs) (/ (* (- 1 $pqs) (- $rs (* $qs $qrs))) (- 1 $qs))))
        (min $pc (min $qc (min $rc (min $pqc $qrc))))))

; Deduction, with consistency as a premise the type checker computes.
(: deduction
   (-> (≞ $p $ptv) (≞ $q $qtv) (≞ $r $rtv) (≞ (→ $p $q) $pqtv) (≞ (→ $q $r) $qrtv)
       (IsTrue (consistent $ptv $qtv $rtv $pqtv $qrtv))
       (≞ (→ $p $r) (deduction-tv $ptv $qtv $rtv $pqtv $qrtv))))

; The knowledge base of the chaining repository's deduction test.
(: p-holds (≞ P (STV 0.5 0.1)))
(: q-holds (≞ Q (STV 0.6 0.2)))
(: r-holds (≞ R (STV 0.7 0.3)))
(: p-implies-q (≞ (→ P Q) (STV 0.8 0.4)))
(: q-implies-r (≞ (→ Q R) (STV 0.9 0.5)))
; A second chain whose first implication is impossible: when X and Y are
; both almost certain, X → Y cannot have strength 0.1.
(: x-holds (≞ X (STV 0.9 0.5)))
(: y-holds (≞ Y (STV 0.95 0.5)))
(: z-holds (≞ Z (STV 0.5 0.5)))
(: x-implies-y (≞ (→ X Y) (STV 0.1 0.5)))
(: y-implies-z (≞ (→ Y Z) (STV 0.5 0.5)))

; A small search: find the two implications of a chain from A to C and the
; evidence for A, B and C, and propose holds as the consistency evidence.
; The search does not compute consistency; the type checker does. It returns
; the proof as data, (Proposed PROOF), without running it.
(: Proposed (-> Atom Proposal))
(= (fact $s) (match &self (: $evidence (≞ $s $tv)) $evidence))
(= (deduce $a $c)
   (match &self (: $ab (≞ (→ $a $b) $abtv))
     (match &self (: $bc (≞ (→ $b $c) $bctv))
       (let* (($pa (fact $a)) ($pb (fact $b)) ($pc (fact $c)))
         (Proposed (deduction $pa $pb $pc $ab $bc holds))))))

; Does a proposed proof have a type? Atom: it is judged as written.
(: judge (-> Atom Symbol))
(= (judge $proof)
   (case (get-type $proof)
     ((Empty rejected)
      ($type accepted))))

; 1. The chain P → Q → R: the search's proof, the type checker's verdict, and
;    the type it certifies, truth value included.
!(let (Proposed $proof) (deduce P R)
   (p-implies-r (Proposed $proof) (judge $proof) (certified (get-type $proof))))

; 2. The chain X → Y → Z: the search proposes a proof of the same shape, and
;    the type checker rejects it, because X → Y with strength 0.1 is
;    impossible when X has strength 0.9 and Y 0.95.
!(let (Proposed $proof) (deduce X Z)
   (x-implies-z (Proposed $proof) (judge $proof)))

; 3. What the type checker computed for each chain's consistency condition.
!(p-q-r-consistent
   (consistent (STV 0.5 0.1) (STV 0.6 0.2) (STV 0.7 0.3) (STV 0.8 0.4) (STV 0.9 0.5)))
!(x-y-z-consistent
   (consistent (STV 0.9 0.5) (STV 0.95 0.5) (STV 0.5 0.5) (STV 0.1 0.5) (STV 0.5 0.5)))
