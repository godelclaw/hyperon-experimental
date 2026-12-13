; Can a type check save the search from building a proof?
;
; Four candidate chains reach Hub. Each can be extended in three ways. Checking
; only complete terms builds 4 + 12 deductions. Checking each prefix
; first builds 4 + 3. Both searches must return the same two proofs.
; The program counts explicit requests to the type checker, not its
; internal steps. That cost can depend on the size of the proof.
;
; Try setting the strengths of to-south, to-east and to-west to
; 0.875. Now every prefix survives. Early checking builds just as many
; terms and costs four more checks. The counts do not measure time.
;
; Rust main at 3f76dc46 cannot discharge the computed consistency
; premise. It certifies no proofs in either mode.
;
; Based on the PLN consistency example in this directory and on
; Nil Geisweiller's deduction formula in trueagi-io/chaining.
; https://github.com/trueagi-io/chaining/blob/45de84d76dcde57986a97c258b1a21104516aec9/experimental/common/formula/DeductionFormula.metta
; The MIT license for the original is included below.

(: Statement Type)
(: Start Statement)
(: North Statement)
(: South Statement)
(: West Statement)
(: East Statement)
(: Hub Statement)
(: Goal Statement)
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

; Seek Start → Goal through any of four intermediate statements and
; then Hub. Three different facts connect Hub to Goal.
;
; Each endpoint has strength 3/4. The smallest possible intersection
; is 1/2, so every conditional strength must be at least 2/3. Only
; North clears the first step. The final link last-c fails too.
(: start (≞ Start (STV 0.75 1)))
(: north (≞ North (STV 0.75 1)))
(: south (≞ South (STV 0.75 1)))
(: east (≞ East (STV 0.75 1)))
(: west (≞ West (STV 0.75 1)))
(: hub (≞ Hub (STV 0.75 1)))
(: goal (≞ Goal (STV 0.75 1)))
(: to-north (≞ (→ Start North) (STV 0.875 0.9)))
(: to-south (≞ (→ Start South) (STV 0.5 0.9)))
(: to-east  (≞ (→ Start East)  (STV 0.25 0.9)))
(: to-west  (≞ (→ Start West)  (STV 0.125 0.9)))
(: via-north (≞ (→ North Hub) (STV 0.875 0.9)))
(: via-south (≞ (→ South Hub) (STV 0.875 0.9)))
(: via-east  (≞ (→ East Hub)  (STV 0.875 0.9)))
(: via-west  (≞ (→ West Hub)  (STV 0.875 0.9)))
(: last-a (≞ (→ Hub Goal) (STV 0.75 0.6)))
(: last-b (≞ (→ Hub Goal) (STV 0.875 0.8)))
(: last-c (≞ (→ Hub Goal) (STV 0.5 0.9)))

(: Depth Type)
(: Z Depth)
(: S (-> Depth Depth))
(: Proposal Type)
(: Proposed (-> Atom Proposal))
(= (fact $s) (match &self (: $evidence (≞ $s $tv)) $evidence))

; Hold proposed terms as syntax. Count each deduction as soon as it
; is built, before it can fail. The two modes differ only in whether
; intermediate terms must pass get-type before the search continues.
; Within one proposal, repeated derivations of the same type count
; once. Two occurrences of the same proposal still count twice.
(= (consider $mode $log $stage $a $c (Proposed $p))
   (let $_ (add-atom $log (built $stage))
     (if (or (== $stage final) (== $mode check-during))
         (let $_checked (add-atom $log (checked $stage))
           (let (≞ (→ $a $c) $tv) (unique (get-type $p))
             (if (== $stage final)
                 (Certified (Proposed $p) $tv)
                 (Proposed $p))))
         (Proposed $p))))

; Backward chaining. To prove A → C by deduction, first seek a proof
; of A → B, then match the last link B → C. A surviving prefix can
; therefore give rise to several complete proof terms.
(= (search $mode $log $stage $a $c Z)
   (match &self (: $ac (≞ (→ $a $c) $tv)) (Proposed $ac)))
(= (search $mode $log $stage $a $c (S $k))
   (let (Proposed $left) (search $mode $log partial $a $b $k)
     (match &self (: $right (≞ (→ $b $c) $tv))
       (let* (($pa (fact $a)) ($pb (fact $b)) ($pc (fact $c)))
         (consider $mode $log $stage $a $c
           (Proposed (deduction $pa $pb $pc $left $right holds)))))))

; Every run has a private space. Repeated entries count separately.
; A check is one explicit get-type request. Reading a fact, internal
; type comparisons and the final comparison of the bags are excluded.
(= (count $log $event)
   (let $hits (collapse (match $log $event hit)) (size-atom $hits)))
(= (run $mode)
   (let* (($log (new-space))
          ($proofs (collapse (search $mode $log final Start Goal (S (S Z)))))
          ($np (count $log (built partial)))
          ($nf (count $log (built final)))
          ($nc (count $log (checked $stage))))
     (Run ($mode (intermediate $np) (complete $nf)
                 (built (+ $np $nf)) (checks $nc) (certified (size-atom $proofs)))
          $proofs)))

; Compare the actual proof terms, with multiplicity, before displaying
; the successful prefixes and their final truth values. Group by last
; edge so the two engines can enumerate the alternatives in either order.
(= (show $last $results)
   (let $prefixes
     (collapse
       (let (Certified (Proposed (deduction $a $b $c $first $last holds)) $tv)
            (superpose $results)
         (via (Proposed $first) (certified $tv))))
     (println! (final-link $last $prefixes))))

!(let* (((Run $late $after) (run check-after))
        ((Run $early $during) (run check-during))
        (() (println! $late))
        (() (println! $early))
        (() (assertEqual (superpose $after) (superpose $during))))
   (if (== (size-atom $after) 0)
       no-certified-proofs
       (let* ((() (show last-a $after))
              (() (show last-b $after))
              (() (show last-c $after)))
         same-certified-proofs)))

; MIT License
;
; Copyright (c) 2021 SingularityNET Foundation
;
; Permission is hereby granted, free of charge, to any person obtaining a copy
; of this software and associated documentation files (the "Software"), to deal
; in the Software without restriction, including without limitation the rights
; to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
; copies of the Software, and to permit persons to whom the Software is
; furnished to do so, subject to the following conditions:
;
; The above copyright notice and this permission notice shall be included in all
; copies or substantial portions of the Software.
;
; THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
; IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
; FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
; AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
; LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
; OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
; SOFTWARE.
