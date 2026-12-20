import Mathlib

namespace DeepThought.RecordRecovery
noncomputable section
variable {X C E : Type} [Fintype X] [Nonempty X] [Fintype C] [Fintype E]

/-- Probability of predicting the original label given the probability of keeping the observed label. -/
def hit (a b : Bool) (q : ℝ) := if a = b then q else 1-q

/-- Uniform initial state. The joint law of cue and disturbance is independent of it. -/
def score (label : X → Bool) (T : E → Equiv.Perm X) (w : C → E → ℝ)
    (keep : C → X → ℝ) :=
  (∑ c, ∑ e, w c e * ∑ x, hit (label x) (label (T e x)) (keep c (T e x))) /
    (Fintype.card X : ℝ)

def mass (w : C → E → ℝ) (flip : E → Bool) (c : C) (b : Bool) :=
  ∑ e, if flip e = b then w c e else 0

def best (w : C → E → ℝ) (flip : E → Bool) :=
  ∑ c, max (mass w flip c false) (mass w flip c true)

def choose (w : C → E → ℝ) (flip : E → Bool) (c : C) (_ : X) : ℝ :=
  if mass w flip c true ≤ mass w flip c false then 1 else 0

omit [Nonempty X] in
theorem rearrange (label : X → Bool) (T : E → Equiv.Perm X) (w : C → E → ℝ)
    (flip : E → Bool) (h : ∀ e x, label x = label (T e x) ↔ flip e = false)
    (keep : C → X → ℝ) :
    score label T w keep =
      (∑ c, ∑ y, (mass w flip c false * keep c y +
        mass w flip c true * (1 - keep c y))) / (Fintype.card X : ℝ) := by
  unfold score
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  have changeVar (e : E) : (∑ x, hit (label x) (label (T e x)) (keep c (T e x))) =
      ∑ y, if flip e = false then keep c y else 1 - keep c y := by
    simp only [hit, h]
    exact Equiv.sum_comp (T e) (fun y => if flip e = false then keep c y else 1 - keep c y)
  simp_rw [changeVar, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold mass
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases flip e <;> simp

theorem bound (label : X → Bool) (T : E → Equiv.Perm X) (w : C → E → ℝ)
    (flip : E → Bool) (h : ∀ e x, label x = label (T e x) ↔ flip e = false)
    (keep : C → X → ℝ) (hk : ∀ c y, keep c y ∈ Set.Icc (0:ℝ) 1) :
    score label T w keep ≤ best w flip := by
  rw [rearrange label T w flip h, div_le_iff₀ (by positivity)]
  unfold best
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  have r := hk c y
  generalize mass w flip c false = a
  generalize mass w flip c true = b
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left a b) r.1,
    mul_le_mul_of_nonneg_right (le_max_right a b) (sub_nonneg.mpr r.2)]

theorem attainable (label : X → Bool) (T : E → Equiv.Perm X) (w : C → E → ℝ)
    (flip : E → Bool) (h : ∀ e x, label x = label (T e x) ↔ flip e = false) :
    score label T w (choose w flip) = best w flip := by
  rw [rearrange label T w flip h, div_eq_iff (by positivity)]
  unfold best
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  unfold choose
  split <;> rename_i hc
  · simp [max_eq_left hc, mul_comm]
  · simp [max_eq_right (le_of_not_ge hc), mul_comm]

theorem loss (w : C → E → ℝ) (flip : E → Bool) (hw : (∑ c, ∑ e, w c e) = 1) :
    1 - best w flip = ∑ c, min (mass w flip c false) (mass w flip c true) := by
  rw [sub_eq_iff_eq_add, ← hw]
  unfold best
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [min_add_max]
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases flip e <;> simp

theorem perfect (w : C → E → ℝ) (flip : E → Bool) (hw : (∑ c, ∑ e, w c e) = 1)
    (hn : ∀ c e, 0 ≤ w c e) :
    best w flip = 1 ↔ ∀ c, mass w flip c false = 0 ∨ mass w flip c true = 0 := by
  have pos (c : C) (b : Bool) : 0 ≤ mass w flip c b := by
    unfold mass
    exact Finset.sum_nonneg fun e _ => by split <;> simp [hn]
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, loss w flip hw,
      Finset.sum_eq_zero_iff_of_nonneg (fun c _ => le_min (pos c false) (pos c true))]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro c
  have p := pos c false
  have q := pos c true
  rcases le_total (mass w flip c false) (mass w flip c true) with h|h
  · rw [min_eq_left h]; grind
  · rw [min_eq_right h]; grind

/-- A trace may include every future state, with no bound on its length. -/
theorem future {H : Type} (label : X → Bool) (T : E → Equiv.Perm X) (w : C → E → ℝ)
    (flip : E → Bool) (h : ∀ e x, label x = label (T e x) ↔ flip e = false)
    (trace : C → X → H) (predictTrue : H → ℝ)
    (hp : ∀ t, predictTrue t ∈ Set.Icc (0:ℝ) 1) :
    score label T w (fun c y => if label y then predictTrue (trace c y)
      else 1 - predictTrue (trace c y)) ≤ best w flip := by
  apply bound label T w flip h
  intro c y
  split
  · exact hp _
  · obtain ⟨a,b⟩ := hp (trace c y)
    constructor <;> linarith

omit [Fintype X] [Nonempty X] [Fintype C] in
theorem legal (w : C → E → ℝ) (flip : E → Bool) (c : C) (y : X) :
    choose w flip c y ∈ Set.Icc (0:ℝ) 1 := by
  unfold choose
  split <;> simp

/-- Every additive binary disturbance either preserves all labels or reverses all. -/
theorem parityAction {V : Type} [Fintype V] (e x : V → ZMod 2) :
    decide ((∑ i, x i) = 0) = decide ((∑ i, (Equiv.addRight e x) i) = 0) ↔
      decide ((∑ i, e i) ≠ 0) = false := by
  change decide ((∑ i, x i) = 0) = decide ((∑ i, (x i + e i)) = 0) ↔ _
  rw [Finset.sum_add_distrib]
  exact (by decide : ∀ a b : ZMod 2,
    decide (a = 0) = decide (a+b = 0) ↔ decide (b ≠ 0) = false) _ _

def bias (w : C → E → ℝ) (flip : E → Bool) :=
  ∑ c, |mass w flip c false - mass w flip c true|

theorem advantage (w : C → E → ℝ) (flip : E → Bool) (hw : (∑ c, ∑ e, w c e) = 1) :
    2 * best w flip - 1 = bias w flip := by
  have l := loss w flip hw
  rw [show 2 * best w flip - 1 = best w flip - (1 - best w flip) by ring, l]
  unfold best bias
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  generalize mass w flip c false = a
  generalize mass w flip c true = b
  rcases le_total a b with h|h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem compose {D F : Type} [Fintype D] [Fintype F]
    (w : C → E → ℝ) (v : D → F → ℝ) (f : E → Bool) (g : F → Bool) :
    bias (fun (c : C × D) (e : E × F) => w c.1 e.1 * v c.2 e.2)
      (fun e => xor (f e.1) (g e.2)) = bias w f * bias v g := by
  unfold bias
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← abs_mul]
  congr 1
  unfold mass
  simp only [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro e _
  cases f e <;> cases g k <;> simp

/-- Fixed fair one-step marginals, adjustable probability of agreement. -/
def pairLaw (t : ℝ) (_ : Unit) (e : Bool × Bool) : ℝ :=
  if e.1 = e.2 then t / 2 else (1-t) / 2

theorem paired (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (∀ e, 0 ≤ pairLaw t () e) ∧
    (∑ e, pairLaw t () e) = 1 ∧
    (∀ b, mass (pairLaw t) Prod.fst () b = 1/2 ∧ mass (pairLaw t) Prod.snd () b = 1/2) ∧
    best (pairLaw t) (fun e => xor e.1 e.2) = max t (1-t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    unfold pairLaw
    split <;> linarith
  · simp [Fintype.sum_prod_type, pairLaw]; ring
  · intro b
    cases b <;> simp [mass, Fintype.sum_prod_type, pairLaw] <;> ring
  · simp [best, mass, Fintype.sum_prod_type, pairLaw]
    congr 1; ring

end
end DeepThought.RecordRecovery
