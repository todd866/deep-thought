import Mathlib
namespace DeepThought.RingRelax
open Finset
noncomputable section

abbrev Profile := ℕ → ℝ
def cyclic (m : ℕ) (f : Profile) := ∀ i, f (i+m) = f i
def total (m : ℕ) (f : Profile) := ∑ i ∈ range m, f i
def step (f : Profile) : Profile := fun i => (f i + f (i+1))/2
def flow (f : Profile) : ℕ → Profile
  | 0 => f
  | t+1 => step (flow f t)

variable {m : ℕ} {f : Profile}

theorem shift (h : cyclic m f) (j : ℕ) :
    (∑ i ∈ range m, f (j+i)) = total m f := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    have t := sum_range_sub (fun i => f (j+i)) m
    rw [sum_sub_distrib,h,Nat.add_zero,sub_self,sub_eq_zero] at t
    rw [← ih,← t]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

theorem conserved (h : cyclic m f) (t : ℕ) :
    cyclic m (flow f t) ∧ total m (flow f t) = total m f := by
  induction t with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    rw [flow]
    constructor
    · intro i
      simp only [step,ih.1 i,ih.1 (i+1),show i+m+1 = i+1+m by omega]
    · have s := shift ih.1 1
      simp only [Nat.add_comm 1] at s
      unfold total step
      rw [← sum_div,sum_add_distrib,s]
      change (total m (flow f t) + total m (flow f t))/2 = _
      rw [ih.2]
      unfold total
      ring

def energy (m : ℕ) (f : Profile) := total m (fun i => (f i)^2)
def rough (m : ℕ) (f : Profile) := total m (fun i => (f (i+1)-f i)^2)

theorem drop (h : cyclic m f) :
    4 * energy m (step f) + rough m f = 4 * energy m f := by
  have s := shift (m := m) (f := fun i => f i ^ 2) (by intro i; dsimp; rw [h i]) 1
  simp only [Nat.add_comm 1] at s
  calc
    _ = 2 * energy m f + 2 * (∑ i ∈ range m, f (i+1)^2) := by
      unfold energy rough total step
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [s]; unfold energy; ring

theorem smoothTime (h : cyclic m f) {d : ℝ} (hd : 0 < d) :
    ∃ t, rough m (flow f t) < d^2 := by
  by_contra! bad
  have loss (t : ℕ) : 4 * energy m (flow f t) + t * d^2 ≤ 4 * energy m f := by
    induction t with
    | zero => simp [flow]
    | succ t ih =>
      rw [flow,Nat.cast_succ]
      nlinarith [drop (conserved h t).1,bad t]
  obtain ⟨t,ht⟩ := exists_nat_gt (4 * energy m f / d^2)
  have pos : 0 ≤ energy m (flow f t) := by unfold energy total; positivity
  linarith [(div_lt_iff₀ (sq_pos_of_pos hd)).mp ht,loss t]

theorem spread (h : cyclic m f) (hm : 0 < m) {d : ℝ} (hd : 0 < d)
    (small : rough m f < d^2) (i j : ℕ) :
    |f (i+j)-f i| ≤ j*d := by
  have edge (k : ℕ) : |f (k+1)-f k| ≤ d := by
    have s := shift (m := m) (f := fun a => (f (a+1)-f a)^2)
      (by intro a; dsimp; rw [show a+m+1=a+1+m by omega,h a,h (a+1)]) k
    have b := single_le_sum (f := fun a => (f (k+a+1)-f (k+a))^2)
      (fun a _ => sq_nonneg _) (show 0 ∈ range m from mem_range.mpr hm)
    rw [s] at b
    simp only [Nat.add_zero] at b
    change _ ≤ rough m f at b
    nlinarith [sq_abs (f (k+1)-f k)]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    nlinarith [abs_sub_le (f (i+j+1)) (f (i+j)) (f i),edge (i+j)]

theorem closeToMean (h : cyclic m f) (hm : 0 < m) {d : ℝ} (hd : 0 < d)
    (small : rough m f < d^2) (i : ℕ) :
    |f i - total m f / m| ≤ m*d := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have b (j : ℕ) (hj : j ∈ range m) :
      |f (i+j)-f i| ≤ m*d :=
    (spread h hm hd small i j).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hj).le) hd.le)
  have t := (abs_sum_le_sum_abs (fun j => f (i+j)-f i) (range m)).trans (sum_le_sum b)
  rw [sum_sub_distrib,shift h,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at t
  rw [← mul_le_mul_iff_right₀ hpos,← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,
      mul_sub,mul_div_cancel₀ _ hpos.ne',abs_sub_comm]
  exact t

theorem persists {r : ℝ} {t : ℕ} (inside : ∀ i, |flow f t i| < r) :
    ∀ u ≥ t, ∀ i, |flow f u i| < r := by
  intro u hu
  induction u,hu using Nat.le_induction with
  | base => exact inside
  | succ u _ ih =>
    intro i
    rw [flow,step,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le (flow f u i) (flow f u (i+1)),ih i,ih (i+1)]

theorem capture (h : cyclic m f) (hm : 0 < m) {r : ℝ}
    (margin : |total m f / m| < r) :
    ∃ t, ∀ u ≥ t, ∀ i, |flow f u i| < r := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  let d := (r - |total m f / m|) / m / 2
  have hd : 0 < d := half_pos (div_pos (sub_pos.mpr margin) hpos)
  obtain ⟨t,small⟩ := smoothTime h hd
  refine ⟨t,persists ?_⟩
  intro i
  have z := closeToMean (conserved h t).1 hm hd small i
  rw [(conserved h t).2] at z
  have e : m*d = (r - |total m f / m|)/2 := by
    unfold d
    rw [← mul_div_assoc,mul_div_cancel₀ _ hpos.ne']
  rw [e] at z
  linarith [abs_sub_abs_le_abs_sub (flow f t i) (total m f / m)]

def residual (x target : Profile) : Profile := fun i => x (i+1) - x i - target i
def adjust (x target : Profile) : Profile := fun i => x i + residual x target i / 2

theorem localPhase (x target : Profile) :
    residual (adjust x target) target = step (residual x target) := by
  funext i
  simp only [residual,adjust,step]
  ring

theorem exactCapture (h : cyclic m f) (hm : 0 < m) (r : ℝ) :
    (∃ t, ∀ u ≥ t, ∀ i, |flow f u i| < r) ↔ |total m f / m| < r := by
  refine ⟨?_,capture h hm⟩
  rintro ⟨t,inside⟩
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  rw [← (conserved h t).2,abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,mul_comm]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  have z := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne')
    (fun i _ => inside t le_rfl i)
  simpa using z

def phases (x target : Profile) : ℕ → Profile
  | 0 => x
  | t+1 => adjust (phases x target t) target

theorem phaseFlow (x target : Profile) (t : ℕ) :
    residual (phases x target t) target = flow (residual x target) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [phases,localPhase,ih,flow]

/-- The phase lift advances by the same number of turns after each circuit. -/
theorem winding (x target : Profile) (k : ℤ) (ht : cyclic m target)
    (hx : ∀ i, x (i+m) = x i + 2*k) (t i : ℕ) :
    phases x target t (i+m) = phases x target t i + 2*k := by
  induction t generalizing i with
  | zero => exact hx i
  | succ t ih =>
    simp only [phases,adjust,residual,show i+m+1 = i+1+m by omega,ih i,ih (i+1),ht i]
    ring

theorem circuit (x target : Profile) (k : ℤ) (ht : cyclic m target)
    (hx : ∀ i, x (i+m) = x i + 2*k) (hm : 0 < m) (r : ℝ) :
    (∃ t, ∀ u ≥ t, ∀ i, |residual (phases x target u) target i| < r) ↔
      |(2*k - total m target) / (m:ℝ)| < r := by
  have cyc : cyclic m (residual x target) := by
    intro i
    simp only [residual,show i+m+1 = i+1+m by omega,hx i,hx (i+1),ht i]
    ring
  have sum : total m (residual x target) = 2*k - total m target := by
    unfold total residual
    rw [sum_sub_distrib,sum_range_sub]
    have z := hx 0
    rw [zero_add] at z
    rw [z]
    ring
  simp only [phaseFlow]
  rw [exactCapture cyc hm,sum]

def lifted : Profile := fun i => if i % 4 = 0 then -5/4 else 3/4
def wrapped : Profile := fun _ => 3/4

theorem aliasControl :
    (∀ i, ∃ k : ℤ, lifted i = wrapped i + 2*k) ∧
    (∃ t, ∀ u ≥ t, ∀ i, |flow lifted u i| < 1/3) ∧
    ¬ (∃ t, ∀ u ≥ t, ∀ i, |flow wrapped u i| < 1/3) := by
  have l : cyclic 4 lifted := by intro i; simp [lifted]
  have w : cyclic 4 wrapped := by intro i; rfl
  rw [exactCapture l (by decide),exactCapture w (by decide)]
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold lifted wrapped
    split
    · exact ⟨-1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  all_goals norm_num [total,sum_range_succ,lifted,wrapped]

end
end DeepThought.RingRelax
