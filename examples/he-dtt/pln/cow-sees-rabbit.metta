; Does the cow see the rabbit? A PLN puzzle with truth values the type
; checker certifies.
;
; The puzzle and the modus ponens formula are from trueagi-io/chaining,
; experimental/pln/dependent-types (MIT / GPL-3.0 dual license). Here every
; fact and rule is an HE type declaration:
;   - the general rule takes the animal it applies to as an argument;
;   - the truth value of a conclusion is part of the rule's type, so the
;     type checker computes it from the premises' truth values;
;   - a small backward chainer only finds the shape of a proof, and the
;     type checker then certifies it, truth value included.

; Statements about animals.
(: Animal Type)
(: cow Animal)
(: dog Animal)
(: rabbit Animal)
(: Statement Type)
(: big (-> Animal Statement))
(: need (-> Animal Animal Statement))
(: see (-> Animal Animal Statement))
(: chase (-> Animal Animal Statement))
(: → (-> Statement Statement Statement))   ; implication

; (≞ S tv) is the type of evidence that statement S holds with simple truth
; value tv = (STV strength confidence).
(: TV Type)
(: STV (-> Number Number TV))
(: ≞ (-> Statement TV Type))

; The knowledge base.
(: cow-is-big (≞ (big cow) (STV 0.99 0.99)))
(: cow-needs-dog (≞ (need cow dog) (STV 0.99 0.99)))
(: dog-sees-rabbit (≞ (see dog rabbit) (STV 0.99 0.99)))
(: rabbit-chases-cow (≞ (chase rabbit cow) (STV 0.99 0.99)))
(: rabbit-chases-dog (≞ (chase rabbit dog) (STV 0.99 0.99)))
(: rabbit-is-big (≞ (big rabbit) (STV 0.99 0.99)))
(: rabbit-sees-dog (≞ (see rabbit dog) (STV 0.99 0.99)))
; If the cow chases the dog, then the cow sees the rabbit.
(: cow-chasing-dog-sees-rabbit
   (≞ (→ (chase cow dog) (see cow rabbit)) (STV 0.99 0.99)))
; For every animal x: if x is big, then x chases the dog.
(: big-animals-chase-dog
   (-> (: $x Animal) (≞ (→ (big $x) (chase $x dog)) (STV 0.99 0.99))))

; Modus ponens. Its conclusion's truth value is computed by PLN's formula,
; with P(B | not A) taken as 0.2 as in the original.
(: min (-> Number Number Number))
(= (min $x $y) (if (< $x $y) $x $y))
(: mp-tv (-> TV TV TV))
(= (mp-tv (STV $as $ac) (STV $abs $abc))
   (STV (+ (* $abs $as) (* 0.2 (- 1 $as))) (min (min $abc 1) $ac)))
(: modus-ponens (-> (≞ $a $atv) (≞ (→ $a $b) $abtv) (≞ $b (mp-tv $atv $abtv))))

; A backward chainer. It finds the shape of a proof of statement S within a
; depth, from facts, instances of the general rule and modus ponens. It does
; not compute truth values.
(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(= (implication $a $b) (match &self (: $fact (≞ (→ $a $b) $tv)) $fact))
(= (implication $a $b)
   (match &self (: $rule (-> (: $x Animal) (≞ (→ $a $b) $tv))) ($rule $x)))
(= (prove $s $depth) (match &self (: $fact (≞ $s $tv)) $fact))
(= (prove $b (S $depth))
   (let $ab (implication $a $b)
     (let $pa (prove $a $depth) (modus-ponens $pa $ab))))

; Check a proposed proof of a claim. Atom: the proof is judged as written.
(: check (-> Atom Atom Symbol))
(= (check $claim $proof)
   (case (get-type (= $claim $proof))
     ((%Undefined% accepted)
      (Empty rejected))))

; 1. The chainer's proof that the cow sees the rabbit, and the type the
;    checker certifies for it, truth value included.
!(let $proof (prove (see cow rabbit) (S (S Z)))
   (cow-sees-rabbit $proof (certified (get-type $proof))))

; 2. Two proofs that the rabbit chases the dog, a fact and a derivation,
;    each with its own certified truth value.
!(let $proof (prove (chase rabbit dog) (S Z))
   (rabbit-chases-dog $proof (certified (get-type $proof))))

; 3. Right: the chainer's proof, claimed with the truth value the type
;    checker computed for it.
(: cow-sees-rabbit-claim (≞ (see cow rabbit) (STV 0.975859 0.99)))
!(proof-with-its-certified-truth-value
   (check cow-sees-rabbit-claim
          (modus-ponens (modus-ponens cow-is-big (big-animals-chase-dog cow))
                        cow-chasing-dog-sees-rabbit)))

; 4. Wrong: the general rule applied to the rabbit, used to conclude
;    something about the cow.
(: cow-chases-dog-claim (≞ (chase cow dog) (STV 0.9821 0.99)))
!(rule-for-the-wrong-animal
   (check cow-chases-dog-claim
          (modus-ponens cow-is-big (big-animals-chase-dog rabbit))))

; 5. Wrong: the chainer's proof, claimed with full certainty.
(: cow-sees-rabbit-certainly (≞ (see cow rabbit) (STV 1.0 1.0)))
!(overclaimed-truth-value
   (check cow-sees-rabbit-certainly
          (modus-ponens (modus-ponens cow-is-big (big-animals-chase-dog cow))
                        cow-chasing-dog-sees-rabbit)))

; 6. Wrong: evidence that the rabbit is big, used for the cow.
!(premise-about-the-wrong-animal
   (check cow-chases-dog-claim
          (modus-ponens rabbit-is-big (big-animals-chase-dog cow))))
