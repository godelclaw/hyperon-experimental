; Which proofs could you have written at that point in the library?
;
; Twelve goals in library order. HE and the search use the very same
; declarations. A result is printed only if the proof has the requested
; type, the references are available, and arbitrary parameters stayed
; distinct and free. The labelled mistakes are deliberately proposed
; directly to the checker.
;
; Adapted from Nil Geisweiller's curried syn, used under the MIT license
; reproduced below. Keep its recursive step. The leaves also instantiate
; HE dependent binders so each curried function expects the right proof.
; https://github.com/trueagi-io/chaining/blob/45de84d76dcde57986a97c258b1a21104516aec9/dtl/backward/curried.metta
;
; First-order presentation of selected statements from Megalodon's library
; and AI Mathematician's MeTTa port. Property stands for the predicate
; parameter of separation. Zero is the empty set and one is its successor.
; https://github.com/ai4reason/Megalodon/blob/b3d6959865d4a3b89041425df71b0713052cf7fa/examples/form100/100thms_12.mg
; https://github.com/yenat/ai-mathematician/blob/6232750992a56f387e23b32914a22ded68f7108a/phase2/bc/lib_order.metta
;
; Run with the HE dependent-types branch or CeTTa --lang he --profile he-dtt.
; Rust main at 3f76dc46 refuses the first positive example. It treats
; (: $y Set) as a literal argument type.
;
; The declarations of earlier lemmas are assumptions. This small fragment
; uses a closed vocabulary of proof constructors. It is not a checker for
; arbitrary MeTTa programs.

(: Set Type)
(: Property Type)
(: A Set)
(: B Set)
(: Null Set)
(: Power (-> Set Set))
(: Union (-> Set Set Set))
(: Inter (-> Set Set Set))
(: Minus (-> Set Set Set))
(: Sep (-> Set Property Set))
(: Succ (-> Set Set))
(: In (-> Set Set Type))
(: Sub (-> Set Set Type))
(: Same (-> Set Set Type))
(: Apart (-> Set Set Type))
(: Natural (-> Set Type))
(: Depth Type)
(: Z Depth)
(: S (-> Depth Depth))

; Instantiate earlier declarations. A depth of two permits two curried
; proof applications along a path.
(: syn (-> $a Depth $b $b))
(= (syn $kb $_ (: ($f $x) $goal))
   (match $kb (: $f (-> (: $x Set) $goal)) (: ($f $x) $goal)))
(= (syn $kb $_ (: ($f $x $y) $goal))
   (match $kb (: $f (-> (: $x Set) (: $y $kind) $goal)) (: ($f $x $y) $goal)))
(= (syn $kb $_ (: ($f $x $y $z) $goal))
   (match $kb (: $f (-> (: $x Set) (: $y Set) (: $z Set) $goal))
     (: ($f $x $y $z) $goal)))
(= (syn $kb (S $k) (: ($prfabs $prfarg) $ccln))
   (let* (((: $prfabs (-> $prms $ccln)) (syn $kb $k (: $prfabs (-> $prms $ccln))))
          ((: $prfarg $prms) (syn $kb $k (: $prfarg $prms))))
     (: ($prfabs $prfarg) $ccln)))

(= (try $goal) (let (: $p $goal) (syn &self (S (S Z)) (: $p $goal)) $p))

; Search may specialize the requested goal or identify its parameters.
; A proof for X=Y says nothing about two arbitrary sets.
(= (open-one $x) (== (get-metatype $x) Variable))
(= (open-two $x $y)
   (and (open-one $x) (and (open-one $y) (not (== $x $y)))))

; HE supports gradual typing. An undeclared premise can therefore fit
; a known type. Require a citation for every proof leaf as well.
; In this fragment a symbol-headed call instantiates object arguments.
; A curried application combines two proof terms, both checked here.
(: known (-> Atom Bool))
(= (known $name)
   (case (match &self (: $name $type) present)
     ((present True) (Empty False))))
(: cited (-> Atom Bool))
(: cited-argument (-> Atom Bool))
(= (cited-argument ($proof)) (cited $proof))
(= (cited $p)
   (case (get-metatype $p)
     ((Symbol (known $p))
      (Expression
        (let ($head $args) (decons-atom $p)
          (case (get-metatype $head)
            ((Symbol (known $head))
             (Expression (and (cited $head) (cited-argument $args)))
             ($_ False)))))
      ($_ False))))

(: verdict (-> Atom Atom Symbol))
(= (verdict $goal $p)
   (if (cited $p)
       (case (get-type $p)
         ((Empty rejected)
          ($actual (if (== $actual $goal) certified rejected))))
       rejected))
(= (report $name $g $p)
   (if (== (verdict $g $p) certified)
       ($name (found $p) certified)
       (empty)))
(= (one $name $x $g)
   (let $p (try $g)
     (if (open-one $x) (report $name $g $p) (empty))))
(= (two $name $x $y $g)
   (let $p (try $g)
     (if (open-two $x $y) (report $name $g $p) (empty))))
(= (closed $name $g)
   (let $p (try $g) (report $name $g $p)))

; 46. The empty set belongs to every power set.
(: set-ext (-> (: $x Set) (: $y Set) (-> (Sub $x $y) (-> (Sub $y $x) (Same $x $y)))))
(: power-I (-> (: $x Set) (: $y Set) (-> (Sub $y $x) (In $y (Power $x)))))
(: empty-sub (-> (: $x Set) (Sub Null $x)))

!(proof-for-A-offered-for-every-X
   (verdict (In Null (Power $x)) ((power-I A Null) (empty-sub A))))
!(evidence-about-B-used-for-A
   (verdict (In Null (Power A)) ((power-I A Null) (empty-sub B))))
!(cites-itself (verdict (In Null (Power $x)) (Empty-In-Power $x)))
!(unavailable-premise (verdict (In Null (Power A)) ((power-I A Null) future-fact)))
!(unknown-premise-constructor (verdict (In Null (Power A)) ((power-I A Null) (fake A))))
!(unfilled-premise (verdict (In Null (Power A)) ((power-I A Null) $missing)))
!(one Empty-In-Power $x (In Null (Power $x)))

; 80. Every set belongs to its own power set.
(: sub-refl (-> (: $x Set) (Sub $x $x)))
!(one Self-In-Power $x (In $x (Power $x)))

; 117. Binary union commutes. Two inclusions give equality.
(: union-flip (-> (: $x Set) (: $y Set) (Sub (Union $x $y) (Union $y $x))))
!(identifies-X-and-Y
   (verdict (Same (Union $x $y) (Union $y $x))
      (((set-ext (Union $x $x) (Union $x $x))
        (sub-refl (Union $x $x))) (sub-refl (Union $x $x)))))
!(two Union-commutes $x $y (Same (Union $x $y) (Union $y $x)))

; 139. Separating a set by a property gives an element of its power set.
(: sep-sub (-> (: $x Set) (: $p Property) (Sub (Sep $x $p) $x)))
!(two Separation-in-Power $x $p (In (Sep $x $p) (Power $x)))

; 153 and 154. First prove inclusion, then use it in both directions.
(: inter-left (-> (: $x Set) (: $y Set) (Sub (Inter $x $y) $x)))
(: inter-right (-> (: $x Set) (: $y Set) (Sub (Inter $x $y) $y)))
(: inter-max (-> (: $x Set) (: $y Set) (: $z Set)
                  (-> (Sub $z $x) (-> (Sub $z $y) (Sub $z (Inter $x $y))))))
!(uses-later-lemma (verdict (Sub (Inter $x $y) (Inter $y $x)) (inter-flip $x $y)))
; Only a checked answer extends the space. The statement we store
; shares its indices with the goal passed to the checker.
!(let $goal (Sub (Inter $x $y) (Inter $y $x))
   (let $result (two Intersection-in-flip $x $y $goal)
     (let $_ (add-atom &self (: inter-flip (-> (: $x Set) (: $y Set) $goal)))
       $result)))
!(two Intersection-commutes $x $y (Same (Inter $x $y) (Inter $y $x)))

; 161. Removing elements also yields a subset.
(: minus-sub (-> (: $x Set) (: $y Set) (Sub (Minus $x $y) $x)))
!(two Difference-in-Power $x $y (In (Minus $x $y) (Power $x)))

; 170. A successor differs from zero.
(: apart-sym (-> (: $x Set) (: $y Set) (-> (Apart $x $y) (Apart $y $x))))
(: zero-not-succ (-> (: $x Set) (Apart Null (Succ $x))))
!(one Successor-nonzero $x (Apart (Succ $x) Null))

; 172 and 174. Zero belongs to one, and one belongs to two.
(: succ-I (-> (: $x Set) (In $x (Succ $x))))
!(closed Zero-in-one (In Null (Succ Null)))
!(closed One-in-two (In (Succ Null) (Succ (Succ Null))))

; 178 and 179. Two can be proved natural from zero, or via the
; new lemma that one is natural. Both proofs are checked.
(: nat-zero (Natural Null))
(= (syn $kb $_ (: $p (Natural $x)))
   (match $kb (: $p (Natural $x)) (: $p (Natural $x))))
(: nat-step (-> (: $x Set) (-> (Natural $x) (Natural (Succ $x)))))
!(let $goal (Natural (Succ Null))
   (let $result (closed One-is-natural $goal)
     (let $_ (add-atom &self (: nat-one $goal)) $result)))
!(closed Two-is-natural (Natural (Succ (Succ Null))))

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
