; Which set did you actually prove this for?
;
; Trusted here are the HE checker and two assumed lemmas, PowerI and
; Subq_Empty. There is no recursive proof in this example.
; Megalodon proves Empty_In_Power by applying PowerI to Subq_Empty.
; https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg#L104-L114
; The AI Mathematician MeTTa port lists those lemmas at 44 and 45,
; followed by this goal at 46. We use HE's dependent arrows here.
; https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_0.metta#L73-L78

(: Set Type)
(: A Set)
(: B Set)
(: EmptySet Set)
(: Power (-> Set Set))
(: In (-> Set Set Type))
(: Subset (-> Set Set Type))

; Every subset of X belongs to the power set of X.
(: power-intro (-> (: $x Set) (: $y Set)
                   (Subset $y $x) (In $y (Power $x))))
; The empty set is a subset of every set.
(: empty-subset (-> (: $x Set) (Subset EmptySet $x)))

; Search backwards for a rule with the requested conclusion, then a
; lemma for its premise. The search knows neither lemma by name.
(= (search $goal)
   (match &self (: $rule (-> (: $x Set) (: $y Set) $need $goal))
     (match &self (: $lemma (-> (: $z Set) $need))
       ($rule $x $y ($lemma $z)))))

; Ask HE to check the proposed equation. A well-typed equation has
; type %Undefined%. An ill-typed one has no type.
(: empty-in-power (-> (: $x Set) (In EmptySet (Power $x))))
(= (verdict $x $body)
   (case (get-type (= (empty-in-power $x) $body))
     ((%Undefined% accepted)
      (Empty rejected))))

; Search can bind a variable. Check that it is still a variable before
; testing the equation for an arbitrary set.
(= (general $x $body)
   (if (== (get-metatype $x) Variable)
       (verdict $x $body)
       specialized))

; A proof with a parameter works for every set.
!(let $p (search (In EmptySet (Power $x)))
   (Proof $p (Proves (get-type $p)) (For-all (general $x $p))))

; One fixed proof passes at A and fails when offered for all X.
!(let $p (search (In EmptySet (Power A)))
   (Proof $p (At-A (verdict A $p)) (For-all (general $x $p))))

; A buggy search might bind the supposedly arbitrary X to A first.
; A successful check at A then answers a different question.
!(let $x A
   (let $p (search (In EmptySet (Power $x)))
     (Search-fixed-X (general $x $p))))

; Even a true conclusion needs the right evidence. The last argument
; proves EmptySet is a subset of B, while the rule needs a subset of A.
!(collapse (power-intro A EmptySet (empty-subset B)))
