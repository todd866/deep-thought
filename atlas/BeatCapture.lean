import Mathlib

namespace DeepThought.BeatCapture
open Filter Topology
noncomputable section

def f (x : ℝ) := 1-x^2
def back (x : ℝ) := Real.sqrt (1-x)
def orbit (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => f (orbit x n)

theorem inside {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    f x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := h
  unfold f
  constructor <;> nlinarith

theorem reversible {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    back (f x) = x ∧ f (back x) = x := by
  unfold back f
  rw [sub_sub_cancel,Real.sqrt_sq h.1,Real.sq_sqrt (sub_nonneg.mpr h.2)]
  simp

theorem stationary {x : ℝ} (h : x+x^2 = 1) (k : ℕ) : orbit x k = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,ih]; unfold f; linarith

theorem gap (x : ℝ) :
    f (f x) = x - x*(1-x)*(1-x-x^2) := by unfold f; ring

theorem captureLow {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h : x+x^2 < 1) :
    Tendsto (fun n => orbit x (2*n)) atTop (𝓝 0) := by
  let r := 1-(1-x)*(1-x-x^2)
  have x0 := hx.1
  have x1 := hx.2
  have r0 : 0 ≤ r := by
    unfold r
    nlinarith [mul_nonneg x0 (show 0 ≤ 1-x-x^2 by linarith)]
  have r1 : r < 1 := sub_lt_self _ (mul_pos (by nlinarith) (by linarith))
  have bound (n : ℕ) : 0 ≤ orbit x (2*n) ∧ orbit x (2*n) ≤ x ∧
      orbit x (2*n) ≤ r^n*x := by
    induction n with
    | zero => simpa [orbit] using x0
    | succ n ih =>
      obtain ⟨a,b,c⟩ := ih
      let y := orbit x (2*n)
      have y0 : 0 ≤ y := a
      have yx : y ≤ x := b
      have step : f (f y) ≤ r*y := by
        rw [gap]
        have m := mul_le_mul (show 1-x ≤ 1-y by linarith)
          (show 1-x-x^2 ≤ 1-y-y^2 by nlinarith) (by linarith) (by linarith)
        unfold r
        nlinarith [mul_le_mul_of_nonneg_left m y0]
      rw [Nat.mul_succ,orbit,orbit]
      refine ⟨(inside (inside ⟨y0,yx.trans x1⟩)).1,step.trans ?_,step.trans ?_⟩
      · nlinarith
      · rw [pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left c r0
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const x
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (bound n).1) (fun n => (bound n).2.2)

theorem captureHigh {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h : 1 < x+x^2) :
    Tendsto (fun n => orbit x (2*n)) atTop (𝓝 1) := by
  have h' : f x + (f x)^2 < 1 := by
    have a := (inside hx).1
    have b : f x < x := by unfold f; linarith
    have e : f x + x^2 = 1 := by unfold f; ring
    nlinarith
  have he (k : ℕ) : orbit (f x) k = orbit x (k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit,ih]; rfl
  have l := captureLow (inside hx) h'
  have cf : Continuous f := by unfold f; fun_prop
  have t := (cf.tendsto 0).comp l
  have shift : Tendsto (fun n => orbit x (2*(n+1))) atTop (𝓝 1) := by
    simp only [Function.comp_def,he,show f 0 = 1 by norm_num [f]] at t
    simp only [Nat.mul_succ]
    exact t
  exact (tendsto_add_atTop_iff_nat 1).mp shift

def low (x : ℝ) := x ≤ 1/4
def high (x : ℝ) := 9/10 ≤ x

theorem enter {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h : x+x^2 ≠ 1) :
    ∃ k, low (orbit x k) ∨ high (orbit x k) := by
  rcases lt_or_gt_of_ne h with a|a
  · obtain ⟨n,hn⟩ := ((captureLow hx a).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists
    exact ⟨2*n,Or.inl (le_of_lt hn)⟩
  · obtain ⟨n,hn⟩ := ((captureHigh hx a).eventually
      (lt_mem_nhds (by norm_num : (9:ℝ)/10 < 1))).exists
    exact ⟨2*n,Or.inr (le_of_lt hn)⟩

theorem swap {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (he : |y - f x| ≤ 3/80) :
    (low x → high y) ∧ (high x → low y) := by
  have a := hx.1
  rw [abs_le] at he
  unfold f at he
  unfold low high
  constructor <;> intro h <;> nlinarith

def holds (d : ℝ) := ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
  |y-f x| ≤ d → (low x → high y) ∧ (high x → low y)

theorem exactTrap (d : ℝ) : holds d ↔ d ≤ 3/80 := by
  constructor
  · intro h
    by_contra! bad
    let y := max 0 (15/16-d)
    have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩
    have e : |y-f (1/4)| ≤ d := by
      rw [abs_le]
      unfold y f
      rcases le_total 0 (15/16-d) with l|l
      · rw [max_eq_right l]; constructor <;> linarith
      · rw [max_eq_left l]; constructor <;> linarith
    have r := (h (1/4) y (by constructor <;> norm_num) hy e).1 le_rfl
    exact (not_lt_of_ge r) (max_lt (by norm_num) (by linarith))
  · exact fun h _ _ hx _ e => swap hx (e.trans h)

theorem persist (x : ℕ → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0:ℝ) 1)
    (noise : ∀ k, |x (k+1)-f (x k)| ≤ 3/80) (h : low (x 0) ∨ high (x 0))
    (k : ℕ) : (low (x k) ∧ high (x (k+1))) ∨ (high (x k) ∧ low (x (k+1))) := by
  have s := fun i => swap (hx i) (noise i)
  induction k with
  | zero =>
    exact h.elim (fun a => Or.inl ⟨a,(s 0).1 a⟩) (fun a => Or.inr ⟨a,(s 0).2 a⟩)
  | succ k ih =>
    exact ih.elim (fun a => Or.inr ⟨a.2,(s _).2 a.2⟩) (fun a => Or.inl ⟨a.2,(s _).1 a.2⟩)

def observes (x e r : ℝ) := ∃ i : ℤ, |r-x/2-i| ≤ 2*e

theorem sensor (e : ℝ) :
    (∃ D : ℝ → Prop, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ r, observes x e r →
      (low x → D r) ∧ (high x → ¬ D r)) ↔ e < 13/160 := by
  constructor
  · rintro ⟨D,h⟩
    by_contra! bad
    have a := (h (1/4) (by constructor <;> norm_num) (23/80)
      ⟨0,by push_cast; rw [abs_le]; constructor <;> linarith⟩).1 le_rfl
    exact (h (9/10) (by constructor <;> norm_num) (23/80)
      ⟨0,by push_cast; rw [abs_le]; constructor <;> linarith⟩).2 le_rfl a
  · intro he
    refine ⟨fun r => ∃ j : ℤ, |r-j| < 23/80,?_⟩
    rintro x ⟨x0,x1⟩ r ⟨i,hi⟩
    rw [abs_le] at hi
    unfold low high
    constructor
    · intro h
      exact ⟨i,by rw [abs_lt]; constructor <;> linarith⟩
    · rintro h ⟨j,hj⟩
      rw [abs_lt] at hj
      have a : (i:ℝ) < j := by linarith
      have b : (j:ℝ) < i+1 := by linarith
      have p : i < j := by exact_mod_cast a
      have q : j < i+1 := by exact_mod_cast b
      omega

theorem inverseSensitivity (C : ℝ) (hc : 0 < C) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, C * |f x - f 0| < |x - 0| := by
  let x := 1/(C+1)
  have hp : 0 < x := by unfold x; positivity
  have eq : x*(C+1) = 1 := div_mul_cancel₀ _ (by linarith)
  refine ⟨x,⟨hp.le,by nlinarith⟩,?_⟩
  rw [show f x-f 0 = -(x^2) by unfold f; ring,abs_neg,abs_of_nonneg (sq_nonneg _),
    sub_zero,abs_of_pos hp]
  nlinarith [mul_lt_mul_of_pos_right (show C*x < 1 by nlinarith) hp]

variable {H : Type}
def liftStep (T : ℝ → H ≃ H) (s : ℝ × H) := (f s.1, T s.1 s.2)
def liftBack (T : ℝ → H ≃ H) (s : ℝ × H) :=
  (back s.1, (T (back s.1)).symm s.2)

theorem liftedInverse (T : ℝ → H ≃ H) (s : ℝ × H) (h : s.1 ∈ Set.Icc (0:ℝ) 1) :
    liftBack T (liftStep T s) = s ∧ liftStep T (liftBack T s) = s := by
  simp [liftStep,liftBack,(reversible h).1,(reversible h).2]

theorem feedback (S : ℝ × H → ℝ × H)
    (bound : ∀ s, s.1 ∈ Set.Icc (0:ℝ) 1 →
      (S s).1 ∈ Set.Icc (0:ℝ) 1 ∧ |(S s).1 - f s.1| ≤ 3/80)
    (s : ℝ × H) (hs : s.1 ∈ Set.Icc (0:ℝ) 1) (h : low s.1 ∨ high s.1)
    (k : ℕ) :
    let x := fun i : ℕ => (S^[i] s).1
    (low (x k) ∧ high (x (k+1))) ∨ (high (x k) ∧ low (x (k+1))) := by
  have mem (i : ℕ) : (S^[i] s).1 ∈ Set.Icc (0:ℝ) 1 := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (bound _ ih).1
  apply persist _ mem _ h k
  intro i
  rw [Function.iterate_succ_apply']
  exact (bound _ (mem i)).2

end
end DeepThought.BeatCapture
