import GapShift
namespace DeepThought.GapLaw
open MeasureTheory Set Filter DeepThought.GapShift
open scoped ENNReal
noncomputable section

def c := ENNReal.ofReal (1/4)

def small (f : ℝ → ℝ) := ∀ s : Set ℝ, volume (f '' s) ≤ c * volume s

theorem affine (a : ℝ) : small (fun x => x/4+a) := by
  intro s
  have e : (fun x => x/4+a) '' s =
      (fun x => x + -a) ⁻¹' ((fun x : ℝ => 4*x) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change 4*(x/4+a + -a) ∈ s
      convert hx using 1; ring
    · intro h
      exact ⟨_,h,by ring⟩
  rw [e,measure_preimage_add_right,Real.volume_preimage_mul_left (by norm_num : (4:ℝ) ≠ 0)]
  norm_num [c]

theorem piece (a : ℝ) {f g : ℝ → ℝ} (hf : small f) (hg : small g) :
    small (fun x => if x < a then f x else g x) := by
  intro s
  have sub : (fun x => if x < a then f x else g x) '' s ⊆
      f '' (s ∩ Iio a) ∪ g '' (s \ Iio a) := by
    rintro _ ⟨x,hx,rfl⟩
    dsimp only
    split_ifs with h
    · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (hf _) (hg _)).trans
  rw [← mul_add,measure_inter_add_sdiff _ measurableSet_Iio]

theorem branch (i : Letter) : small (pack i) := by
  unfold pack
  by_cases hi : i = 3
  · have zero : small (fun x : ℝ => x/4) := by simpa using affine 0
    simpa only [pack,hi,ite_true] using
      (piece 4 zero (piece 16 (affine 8) (piece 28 (affine 16) (affine 24))))
  · simpa only [pack,hi,ite_false,add_comm] using affine (1+11*(i.val:ℝ))

def flag (y : ℝ) := decide (stripe y = 3)
def record (y : ℝ) (n : ℕ) := flag (tail^[n] y)

def cylinder (w : ℕ → Bool) (n : ℕ) :=
  {y : ℝ | y ∈ R ∧ ∀ t < n, record y t = w t}

theorem decay (n : ℕ) (w : ℕ → Bool) :
    volume (cylinder w n) ≤ (3*c)^n * volume R := by
  induction n generalizing w with
  | zero => rw [pow_zero,one_mul]; exact measure_mono (fun _ h => h.1)
  | succ n ih =>
    let s := cylinder (fun j => w (j+1)) n
    have b : volume (cylinder w (n+1)) ≤ 3*c*volume s := by
      have cover (y : ℝ) (h : y ∈ cylinder w (n+1)) :
          y ∈ pack (stripe y) '' s ∧ flag y = w 0 := by
        refine ⟨⟨tail y,⟨splitRange ⟨y,h.1⟩,?_⟩,recover ⟨y,h.1⟩⟩,h.2 0 (by omega)⟩
        intro j hj
        simpa only [record,Function.iterate_succ_apply] using h.2 (j+1) (by omega)
      cases e : w 0
      · have sub : cylinder w (n+1) ⊆ pack 0 '' s ∪ pack 1 '' s ∪ pack 2 '' s := by
          intro y h
          obtain ⟨m,p⟩ := cover y h
          rw [e] at p
          unfold flag at p
          generalize stripe y = i at m p
          fin_cases i
          · exact Or.inl (Or.inl m)
          · exact Or.inl (Or.inr m)
          · exact Or.inr m
          · contradiction
        refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
        refine (add_le_add ((measure_union_le _ _).trans
          (add_le_add (branch 0 s) (branch 1 s))) (branch 2 s)).trans ?_
        exact le_of_eq (by ring)
      · have sub : cylinder w (n+1) ⊆ pack 3 '' s := by
          intro y h
          obtain ⟨m,p⟩ := cover y h
          rw [e] at p
          simpa only [of_decide_eq_true p] using m
        apply (measure_mono sub).trans
        apply (branch 3 s).trans
        have l : c ≤ 3*c := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ≥0∞) ≤ 3) (show 0 ≤ c from bot_le))
        exact mul_le_mul_of_nonneg_right l bot_le
    apply b.trans
    rw [pow_succ',mul_assoc (3*c) ((3*c)^n) (volume R)]
    exact mul_le_mul_of_nonneg_left (ih (fun j => w (j+1))) bot_le

theorem fixedNull (w : ℕ → Bool) : volume {y | y ∈ R ∧ record y = w} = 0 := by
  have fin : volume R ≠ ⊤ := by simp [R,Real.volume_Ico]
  have sub : {y | y ∈ R ∧ record y = w} ⊆ R := fun _ h => h.1
  have f := ne_of_lt (lt_of_le_of_lt (measure_mono sub) (lt_top_iff_ne_top.mpr fin))
  suffices e : (volume {y | y ∈ R ∧ record y = w}).toReal = 0 by
    exact ((ENNReal.toReal_eq_zero_iff _).mp e).resolve_right f
  apply le_antisymm _ ENNReal.toReal_nonneg
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3*(1/4))
    (by norm_num)).mul_const (volume R).toReal
  rw [zero_mul] at lim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  apply Eventually.of_forall
  intro n
  have b : volume {y | y ∈ R ∧ record y = w} ≤ (3*c)^n * volume R := by
    refine le_trans (measure_mono ?_) (decay n w)
    intro y h
    exact ⟨h.1,fun i _ => congrFun h.2 i⟩
  have e := ENNReal.toReal_mono (by unfold c; finiteness) b
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_mul] at e
  norm_num [c] at e ⊢
  exact e

theorem observed (z : R × R) (n : ℕ) :
    flag (machine^[n] z).2 = record z.2 n := by
  have h (i : ℕ) : ((machine^[i] z).2 : ℝ) = tail^[i] z.2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' tail,← ih]
      rfl
  rw [h]; rfl

def loop (a p : ℕ) (v : Fin (a+p+1) → Bool) (n : ℕ) :=
  if h : n < a then v ⟨n,by omega⟩ else
    v ⟨a+(n-a)%(p+1),by have := Nat.mod_lt (n-a) (show 0 < p+1 by omega); omega⟩

theorem nonrepeating : volume {y | y ∈ R ∧ ∃ a p : ℕ, ∃ v : Fin (a+p+1) → Bool,
    record y = loop a p v} = 0 := by
  simp only [Set.ofPred_and,Set.ofPred_exists,inter_iUnion]
  exact measure_iUnion_null fun a => measure_iUnion_null fun p =>
    measure_iUnion_null fun v => fixedNull (loop a p v)

end
end DeepThought.GapLaw
