; Can a proof about one set pass as a proof about every set?
;
; Theorem: for every set X, the empty set is a member of the power set of X.
;
; With dependent types, a theorem is a type and a proof is a term of that
; type. A small search below finds a proof, and HE's type checker then
; judges four proposed proofs: two right ones and two wrong ones.
;
; The two lemmas are assumed, not proved here. Megalodon proves the same
; theorem with the same term, fun X => PowerI X Empty (Subq_Empty X):
; https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg#L104-L114
; The lemmas are 44 and 45 of AI Mathematician's MeTTa port:
; https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_0.metta#L73-L78

; Sets, the empty set, power sets, membership and subsets.
(: Set Type)
(: A Set)
(: B Set)
(: EmptySet Set)
(: Power (-> Set Set))          ; (Power X) is the power set of X
(: In (-> Set Set Type))        ; (In Y X) says Y is a member of X
(: Subset (-> Set Set Type))    ; (Subset Y X) says Y is a subset of X

; Lemma: if Y is a subset of X, then Y is a member of the power set of X.
(: power-intro (-> (: $x Set) (: $y Set) (Subset $y $x) (In $y (Power $x))))
; Lemma: the empty set is a subset of every set X.
(: empty-subset (-> (: $x Set) (Subset EmptySet $x)))

; The theorem, as the type of empty-in-power.
(: empty-in-power (-> (: $x Set) (In EmptySet (Power $x))))

; Search: find a rule whose conclusion matches the goal, then a lemma for
; the rule's premise. The search does not know either lemma by name.
(= (search $goal)
   (match &self (: $rule (-> (: $x Set) (: $y Set) $need $goal))
     (match &self (: $lemma (-> (: $z Set) $need))
       ($rule $x $y ($lemma $z)))))

; Check: is (= THEOREM PROOF) a well-typed definition? HE types a
; well-typed definition %Undefined%, and gives an ill-typed one no type.
; Atom: check receives the proof as written, without running it.
(: check (-> Atom Atom Symbol))
(= (check $theorem $proof)
   (case (get-type (= $theorem $proof))
     ((%Undefined% accepted)
      (Empty rejected))))

; The search finds a proof for an arbitrary set X.
!(found-proof (search (In EmptySet (Power $x))))

; 1. That proof, for every set X.
!(proof-for-every-X
   (check (empty-in-power $x) (power-intro $x EmptySet (empty-subset $x))))

; 2. The same proof written for the set A, as a proof about A.
!(proof-for-A
   (check (empty-in-power A) (power-intro A EmptySet (empty-subset A))))

; 3. Wrong: the proof about A, offered as the proof for every X.
!(proof-about-A-offered-for-every-X
   (check (empty-in-power $x) (power-intro A EmptySet (empty-subset A))))

; 4. Wrong: a proof about A that uses evidence about B.
!(evidence-about-B-in-a-proof-about-A
   (check (empty-in-power A) (power-intro A EmptySet (empty-subset B))))

; HE's own error for attempt 4: argument 3 has to prove that the empty set
; is a subset of A, but it proves that it is a subset of B.
!(power-intro A EmptySet (empty-subset B))
