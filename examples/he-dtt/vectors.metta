; Three runners, two times. Can the last runner silently disappear?
; A vector carries its length in its type. The only constructor for a
; nonempty vector adds one to the length.
!(pragma! type-check auto)
(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(: plus (-> Nat Nat Nat))
(= (plus Z $m) $m)
(= (plus (S $n) $m) (S (plus $n $m)))

(: Vec (-> Type Nat Type))
(: Nil (Vec $a Z))
(: Cons (-> $a (Vec $a $n) (Vec $a (S $n))))

; Appending two vectors computes the length of the result.
(: append (-> (Vec $a $n) (Vec $a $m) (Vec $a (plus $n $m))))
(= (append Nil $ys) $ys)
(= (append (Cons $x $xs) $ys) (Cons $x (append $xs $ys)))

; The same $n occurs in both input types. No case for missing times.
(: Time Type)
(: Finish (-> String Number Time))
(: results (-> (Vec String $n) (Vec Number $n) (Vec Time $n)))
(= (results Nil Nil) Nil)
(= (results (Cons $name $names) (Cons $t $times))
   (Cons (Finish $name $t) (results $names $times)))
(: first (-> (Vec $a (S $n)) $a))
(= (first (Cons $x $xs)) $x)

; The type of the row of names is inferred, including its length.
!(get-type (append (Cons "Iris" (Cons "Jo" Nil)) (Cons "Kai" Nil)))
!(results
   (append (Cons "Iris" (Cons "Jo" Nil)) (Cons "Kai" Nil))
   (Cons 11 (Cons 12 (Cons 13 Nil))))

; Drop the last time. There is no common length to assign to $n.
!(case (get-type
         (results
           (append (Cons "Iris" (Cons "Jo" Nil)) (Cons "Kai" Nil))
           (Cons 11 (Cons 12 Nil))))
   ((Empty missing-time-rejected) ($t $t)))

; The same length index governs access to the first element.
!(first (Cons "Iris" Nil))
!(case (get-type (first (append Nil Nil)))
   ((Empty empty-head-rejected) ($t $t)))

; Check a proposed implementation before adding it. In this one the
; recursive step forgets the first runner, breaking the promised sum.
!(case (get-type (= (append (Cons $x $xs) $ys) (append $xs $ys)))
   ((Empty dropped-runner-rejected) ($t $t)))
