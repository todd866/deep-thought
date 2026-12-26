import GapLaw
namespace DeepThought.GapPrediction
open MeasureTheory Set DeepThought.GapShift DeepThought.GapLaw
noncomputable section

def event : List Bool → Set ℝ
  | [] => R
  | a::w => {y | y ∈ R ∧ flag y = a ∧ tail y ∈ event w}

def weight (a : Bool) : ℝ := if a then 1/4 else 3/4

def mass (w : List Bool) := volume.real (event w)
def chance (w : List Bool) := (w.map weight).prod

theorem finiteMass (w : List Bool) : volume (event w) ≠ ⊤ := by
  have h : event w ⊆ R := by
    cases w with
    | nil => exact Set.Subset.rfl
    | cons a w => exact fun _ m => m.1
  exact ne_of_lt (lt_of_le_of_lt (measure_mono h) (by simp [R,Real.volume_Ico]))

theorem upper (a : Bool) (w : List Bool) : mass (a::w) ≤ weight a * mass w := by
  have cover (y : ℝ) (h : y ∈ event (a::w)) :
      y ∈ pack (stripe y) '' event w ∧ flag y = a :=
    ⟨⟨tail y,h.2.2,recover ⟨y,h.1⟩⟩,h.2.1⟩
  have one (i : Letter) : volume.real (pack i '' event w) ≤ 1/4 * mass w := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finiteMass w))
      (branch i (event w))
    simpa [measureReal_def,mass,ENNReal.toReal_mul,c] using h
  cases a with
  | false =>
    have sub : event (false::w) ⊆ pack 0 '' event w ∪ pack 1 '' event w ∪ pack 2 '' event w := by
      intro y h
      obtain ⟨m,p⟩ := cover y h
      unfold flag at p
      generalize stripe y = i at m p
      fin_cases i
      · exact Or.inl (Or.inl m)
      · exact Or.inl (Or.inr m)
      · exact Or.inr m
      · contradiction
    have fin (i : Letter) : volume (pack i '' event w) ≠ ⊤ := ne_of_lt
      (lt_of_le_of_lt (branch i _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (finiteMass w))))
    apply (measureReal_mono sub (measure_union_ne_top (measure_union_ne_top (fin 0) (fin 1)) (fin 2))).trans
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add (one 0) (one 1))) (one 2)).trans ?_
    norm_num [weight]; linarith
  | true =>
    have sub : event (true::w) ⊆ pack 3 '' event w := by
      intro y h
      obtain ⟨m,p⟩ := cover y h
      simpa only [of_decide_eq_true p] using m
    have fin := ne_of_lt (lt_of_le_of_lt (branch 3 (event w))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (finiteMass w))))
    exact (measureReal_mono sub fin).trans (one 3)

theorem extension (w : List Bool) (a : Bool) : mass (w ++ [a]) = mass w * weight a := by
  have split (v : List Bool) : event v ⊆ event (v ++ [false]) ∪ event (v ++ [true]) := by
    induction v with
    | nil =>
      intro y h
      have t : tail y ∈ R := splitRange ⟨y,h⟩
      cases e : flag y
      · exact Or.inl ⟨h,e,t⟩
      · exact Or.inr ⟨h,e,t⟩
    | cons b v ih =>
      intro y h
      rcases ih h.2.2 with l|l
      · exact Or.inl ⟨h.1,h.2.1,l⟩
      · exact Or.inr ⟨h.1,h.2.1,l⟩
  have bounds (v : List Bool) : mass v ≤ 32 * chance v := by
    induction v with
    | nil => norm_num [mass,event,R,measureReal_def,Real.volume_Ico,chance]
    | cons b v ih =>
      refine (upper b v).trans ?_
      have q := mul_le_mul_of_nonneg_left ih (show 0 ≤ weight b by unfold weight; split <;> norm_num)
      simp only [chance,List.map_cons,List.prod_cons] at *
      linarith
  have exactMass (v : List Bool) : mass v = 32 * chance v := by
    induction v using List.reverseRecOn with
    | nil => norm_num [mass,event,R,measureReal_def,Real.volume_Ico,chance]
    | append_singleton v b ih =>
      have cap : mass v ≤ mass (v ++ [false]) + mass (v ++ [true]) :=
        (measureReal_mono (split v) (measure_union_ne_top (finiteMass _) (finiteMass _))).trans
          (measureReal_union_le _ _)
      have l := bounds (v ++ [false])
      have r := bounds (v ++ [true])
      cases b <;> simp [chance,weight] at ih l r ⊢ <;> linarith
  rw [exactMass,exactMass w]
  simp [chance,mul_assoc]

theorem symmetric (w : List Bool) : mass w.reverse = mass w := by
  have e (v : List Bool) : mass v = mass [] * chance v := by
    induction v using List.reverseRecOn with
    | nil => simp [chance]
    | append_singleton v b ih => rw [extension,ih]; simp [chance,mul_assoc]
  rw [e,e w]
  simp [chance,List.prod_reverse]

private theorem cut {Y : Type} [MeasurableSpace Y] {a : ℝ} {f g : ℝ → Y}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if x < a then f x else g x) :=
  Measurable.ite (show MeasurableSet {x : ℝ | x < a} from measurableSet_Iio) hf hg

theorem measurableEvent (w : List Bool) : MeasurableSet (event w) := by
  have mt : Measurable tail := by
    unfold tail
    repeat' first | apply cut | fun_prop
  have ms : Measurable stripe := by
    unfold stripe
    repeat' first | apply cut | exact measurable_const
  induction w with
  | nil => exact measurableSet_Ico
  | cons a w ih =>
    have mf : Measurable flag := (measurable_of_finite (fun i : Letter => decide (i = 3))).comp ms
    exact measurableSet_Ico.inter ((measurableSet_eq_fun mf measurable_const).inter (mt ih))

theorem trace (z : R × R) (w : List Bool) :
    (z.2 : ℝ) ∈ event w ↔ ∀ (i : ℕ) (h : i < w.length), flag (machine^[i] z).2 = w[i] := by
  induction w generalizing z with
  | nil => simp only [event,List.length_nil]; exact iff_of_true z.2.property (fun i h => by omega)
  | cons a w ih =>
    constructor
    · intro m i h
      cases i with
      | zero => exact m.2.1
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact (ih (machine z)).mp m.2.2 i (by simpa using h)
    · intro seen
      refine ⟨z.2.property,seen 0 (by simp),?_⟩
      apply (ih (machine z)).mpr
      intro i hi
      have h := seen (i+1) (by simpa using hi)
      rw [Function.iterate_succ_apply] at h
      exact h

theorem positive (w : List Bool) : 0 < mass w := by
  induction w using List.reverseRecOn with
  | nil => norm_num [mass,measureReal_def,event,R,Real.volume_Ico]
  | append_singleton v b ih =>
    rw [extension]
    exact mul_pos ih (by unfold weight; split <;> norm_num)

theorem forecast (w : List Bool) (guess : Bool) :
    mass (w ++ [guess]) / mass w ≤ 3/4 := by
  rw [extension,mul_div_cancel_left₀ _ (positive w).ne']
  cases guess <;> norm_num [weight]

-- Equal prior odds, and a classifier allowed to use the whole presented word.
theorem fair (guessForward : List Bool → Bool) (w : List Bool) :
    (if guessForward w then mass w else 0) +
    (if guessForward w then 0 else mass w.reverse) = mass w := by
  rw [symmetric]; cases guessForward w <;> simp

end
end DeepThought.GapPrediction
