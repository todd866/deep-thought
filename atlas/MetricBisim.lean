import Mathlib
namespace DeepThought.MetricBisim
noncomputable section
variable {S C L : Type} [DecidableEq L]

/-- One entry per enabled choice. Repetitions preserve multiplicity. -/
abbrev Rows (X A : Type) := X → List (A × X)

def score {X : Type} (rows : Rows X L) (weight : List L → L → ℚ) :
    List L → X → ℚ
  | [], _ => 1
  | a::w, x =>
    let row := rows x
    weight (row.map Prod.fst) a *
      (row.map (fun z => if z.1 = a then score rows weight w z.2 else 0)).sum

def certificate (rows : Rows S L) (small : Rows C L) (f : S → C) :=
  ∀ s, ((rows s).map (fun z => (z.1,f z.2))).Perm (small (f s))

def symmetricWeight (weight : List L → L → ℚ) :=
  ∀ u v : List L, u.Perm v → ∀ a, weight u a = weight v a

theorem quotient (rows : Rows S L) (small : Rows C L) (f : S → C)
    (ok : certificate rows small f) (weight : List L → L → ℚ) (sym : symmetricWeight weight)
    (w : List L) (s : S) :
    score rows weight w s = score small weight w (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have p := (ok s).map Prod.fst
    have same : (rows s |>.map Prod.fst).Perm ((small (f s)).map Prod.fst) := by
      simpa [List.map_map,Function.comp_def] using p
    have q := ((ok s).map (fun z => if z.1 = a then score small weight w z.2 else 0)).sum_eq
    rw [score,score]
    simp only [sym _ _ same a,ih]
    congr 1
    simpa [List.map_map,Function.comp_def] using q

theorem allWords (rows : Rows S L) (small : Rows C L) (f : S → C)
    (ok : certificate rows small f) (s t : S) (eq : f s = f t)
    (weight : List L → L → ℚ) (sym : symmetricWeight weight) (w : List L) :
    score rows weight w s = score rows weight w t := by
  rw [quotient rows small f ok weight sym w s,quotient rows small f ok weight sym w t,eq]

theorem uniform (rows : Rows S L) (small : Rows C L) (f : S → C)
    (ok : certificate rows small f) (s t : S) (eq : f s = f t) (w : List L) :
    score rows (fun u _ => 1 / (u.length:ℚ)) w s =
    score rows (fun u _ => 1 / (u.length:ℚ)) w t := by
  apply allWords rows small f ok s t eq
  intro u v h a
  simp only [h.length_eq]

theorem multiplicity (rows : Rows S L) (small : Rows C L) (f : S → C)
    (ok : certificate rows small f) (s t : S) (eq : f s = f t) (w : List L) :
    score rows (fun _ _ => 1) w s = score rows (fun _ _ => 1) w t :=
  allWords rows small f ok s t eq _ (by intro _ _ _ _; rfl) w

end
end DeepThought.MetricBisim
