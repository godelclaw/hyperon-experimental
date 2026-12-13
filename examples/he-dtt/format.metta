; Which argument goes first? The layout decides.
; A single layout computes both the printed template and the argument type.
; Words carries literal text without placeholder braces in this example.
!(pragma! type-check auto)
(: Layout Type)
(: Done Layout)
(: Words (-> String Layout Layout))
(: Name (-> Layout Layout))
(: Seconds (-> Layout Layout))

(= (Fields Done) ())
(= (Fields (Words $s $rest)) (Fields $rest))
(= (Fields (Name $rest)) (let $fields (Fields $rest) (cons-atom String $fields)))
(= (Fields (Seconds $rest)) (let $fields (Fields $rest) (cons-atom Number $fields)))

(= (template Done) "")
(= (template (Words $s $rest)) (let $tail (template $rest) (format-args "{}{}" ($s $tail))))
(= (template (Name $rest)) (let $tail (template $rest) (format-args "{}{}" ("{}" $tail))))
(= (template (Seconds $rest)) (let $tail (template $rest) (format-args "{}{}" ("{}" $tail))))

; The argument type reads the value of the first argument.
(: render (-> (: $layout Layout) (Fields $layout) String))
(= (render $layout $values) (let $t (template $layout) (format-args $t $values)))

(: result-card (-> Layout))
(= (result-card) (Name (Words " finished in " (Seconds (Words " s" Done)))))
(: stopwatch (-> Layout))
(= (stopwatch) (Seconds (Words " s - " (Name Done))))

!(Fields (result-card))
!(template (result-card))
!(render (result-card) ("Iris" 11))
!(Fields (stopwatch))
!(template (stopwatch))
!(render (stopwatch) (11 "Iris"))

; Swap the layout but keep the earlier payload. The call has no type.
!(case (get-type (render (stopwatch) ("Iris" 11)))
   ((Empty wrong-order-rejected) ($t $t)))
!(case (get-type (render (result-card) ("Iris")))
   ((Empty missing-time-rejected) ($t $t)))
; Quoted digits are a String, even though they print like a number.
!(case (get-type (render (result-card) ("Iris" "11")))
   ((Empty quoted-time-rejected) ($t $t)))
