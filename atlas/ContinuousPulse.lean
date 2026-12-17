import PulseReturn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace DeepThought.ContinuousPulse
open ScalarResponse PulseReturn
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shifted (W : ι → ι → ℝ) (d : ℝ) (i j : ι) := W i j - d * delta i j

theorem action (W : ι → ι → ℝ) (d : ℝ) (x : ι → ℝ) (i : ι) :
    act (shifted W d) x i = act W x i - d * x i := by
  simp [act,shifted,delta,sub_mul,Finset.sum_sub_distrib]

theorem twice (W : ι → ι → ℝ) (d : ℝ) (x : ι → ℝ) (i : ι) :
    act (shifted W d) (act (shifted W d) x) i =
      act W (act W x) i - 2*d*act W x i + d^2*x i := by
  rw [action,action]
  have h : act W (act (shifted W d) x) i = act W (act W x) i - d*act W x i := by
    unfold act
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change W i j * act (shifted W d) x j = _
    rw [action]
    unfold act
    ring
  rw [h]
  ring

omit [DecidableEq ι] in
theorem jet (K : ι → ι → ℝ) (q : ι → ℝ → ℝ)
    (ode : ∀ i, iteratedDeriv 2 (q i) = fun t => act K (fun j => q j t) i)
    (m : ℕ) (smooth : ∀ j, ContDiffAt ℝ m (q j) 0) (i : ι) :
    iteratedDeriv (m+2) (q i) 0 = act K (fun j => iteratedDeriv m (q j) 0) i := by
  have split : iteratedDeriv (m+2) (q i) = iteratedDeriv m (iteratedDeriv 2 (q i)) := by
    rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ' (n := 1)]
    rw [iteratedDeriv_one]
  rw [split,ode]
  unfold act
  rw [iteratedDeriv_fun_sum (f := fun j t => K i j * q j t)
    (fun j _ => contDiffAt_const.mul (smooth j))]
  simp only [iteratedDeriv_const_mul_field]

theorem sixth (q : ℝ → ℝ) (hs : ContDiffAt ℝ 6 q 0)
    (h0 : q 0 = 0) (h1 : iteratedDeriv 1 q 0 = 0) (h3 : iteratedDeriv 3 q 0 = 0) :
    iteratedDeriv 6 (q*q) 0 = 30 * iteratedDeriv 2 q 0 * iteratedDeriv 4 q 0 := by
  rw [iteratedDeriv_mul (n := 6) hs hs]
  norm_num [Finset.sum_range_succ,Nat.choose,h0,h1,h3,iteratedDeriv_zero]
  ring

end
end DeepThought.ContinuousPulse

namespace DeepThought.ContinuousPulse
open ScalarResponse PulseReturn
noncomputable section
variable {n : ℕ}
abbrev Site (n : ℕ) := Fin 3 × Fin n

structure Motion (A B C : Link n) (d : ℝ) (f : Fin n → ℝ) where
  q : Site n → ℝ → ℝ
  smooth : ∀ i, ContDiffAt ℝ 6 (q i) 0
  ode : ∀ i, iteratedDeriv 2 (q i) =
    fun t => act (shifted (edge A B C) d) (fun j => q j t) i
  start : ∀ i, q i 0 = launch f i
  rest : ∀ i, iteratedDeriv 1 (q i) 0 = 0

theorem layer (A B C : Link n) (f : Fin n → ℝ) (i : Fin n) :
    act (edge A B C) (launch f) (0,i) = act C f i := by
  simp only [act,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [edge,launch]

theorem double_layer (A B C : Link n) (f : Fin n → ℝ) (i : Fin n) :
    act (edge A B C) (act (edge A B C) (launch f)) (0,i) = act A (act B f) i := by
  have h := two_steps A B C f i
  have first : advance (edge A B C) 0 (launch f) = act (edge A B C) (launch f) := by
    funext j
    simp [advance]
  rw [first] at h
  simpa [advance,show launch f (0,i) = 0 by simp [launch]] using h

theorem readout {A B C : Link n} {d : ℝ} {f : Fin n → ℝ}
    (M : Motion A B C d f) (i : Fin n) :
    iteratedDeriv 6 (M.q (0,i) * M.q (0,i)) 0 =
      30 * act C f i * (act A (act B f) i - 2*d*act C f i) := by
  have zero : M.q (0,i) 0 = 0 := by rw [M.start]; simp [launch]
  have three : iteratedDeriv 3 (M.q (0,i)) 0 = 0 := by
    rw [jet _ _ M.ode 1 (fun j => (M.smooth j).of_le (by norm_num)) (0,i)]
    simp [M.rest,act]
  have two (j : Site n) : iteratedDeriv 2 (M.q j) 0 =
      act (shifted (edge A B C) d) (launch f) j := by
    rw [M.ode]
    simp only [M.start]
  have four : iteratedDeriv 4 (M.q (0,i)) 0 =
      act A (act B f) i - 2*d*act C f i := by
    rw [jet _ _ M.ode 2 (fun j => (M.smooth j).of_le (by norm_num)) (0,i)]
    simp only [two,twice,double_layer,layer]
    simp [launch]
  rw [sixth _ (M.smooth _) zero (M.rest _) three,four,two,action,layer]
  simp [launch]

theorem contrast {A B C : Link n} {d : ℝ} {f : Fin n → ℝ}
    (M : Motion A B C d f) (N : Motion A B (-C) d f) (i : Fin n) :
    iteratedDeriv 6 (M.q (0,i) * M.q (0,i)) 0 -
      iteratedDeriv 6 (N.q (0,i) * N.q (0,i)) 0 =
      60 * act C f i * act A (act B f) i := by
  have h : act (-C) f i = -act C f i := by simp [act,Finset.sum_neg_distrib]
  rw [readout M,readout N,h]
  ring

end
end DeepThought.ContinuousPulse

namespace DeepThought.ContinuousPulse
open ScalarResponse PulseReturn
noncomputable section
variable {n : ℕ} {A B C : Link n} {d : ℝ} {f : Fin n → ℝ}

def intensity (M : Motion A B C d f) (i : Fin n) := M.q (0,i) * M.q (0,i)

theorem fourth (M : Motion A B C d f) (i : Fin n) :
    iteratedDeriv 4 (intensity M i) 0 = 6 * (act C f i)^2 := by
  have hs : ContDiffAt ℝ 4 (M.q (0,i)) 0 := (M.smooth _).of_le (by norm_num)
  have zero : M.q (0,i) 0 = 0 := by rw [M.start]; simp [launch]
  have h : iteratedDeriv 2 (M.q (0,i)) 0 = act C f i := by
    rw [M.ode]
    simp only [M.start,action,layer]
    simp [launch]
  rw [intensity,iteratedDeriv_mul (n := 4) hs hs]
  norm_num [Finset.sum_range_succ,Nat.choose,zero,M.rest,h,iteratedDeriv_zero]
  ring

theorem recover (M : Motion A B C d f) (i : Fin n) (known : act A (act B f) i ≠ 0) :
    (iteratedDeriv 6 (intensity M i) 0 + 10*d*iteratedDeriv 4 (intensity M i) 0) /
      (30 * act A (act B f) i) = act C f i := by
  rw [fourth,intensity,readout M]
  apply (div_eq_iff (mul_ne_zero (by norm_num) known)).mpr
  ring

theorem distinguished (M : Motion A B C d f) (N : Motion A B (-C) d f)
    (i : Fin n) (direct : act C f i ≠ 0) (indirect : act A (act B f) i ≠ 0) :
    intensity M i ≠ intensity N i := by
  intro h
  have eq := contrast M N i
  change iteratedDeriv 6 (intensity M i) 0 - iteratedDeriv 6 (intensity N i) 0 = _ at eq
  rw [h,sub_self] at eq
  exact (mul_ne_zero (mul_ne_zero (by norm_num) direct) indirect) eq.symm

theorem discrete_shift (A B C : Link n) (d : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    let V := shifted (edge A B C) d
    advance V (launch f) (advance V 0 (launch f)) (0,i) =
      act A (act B f) i - 2*d*act C f i := by
  have h : advance (shifted (edge A B C) d) 0 (launch f) =
      act (shifted (edge A B C) d) (launch f) := by funext j; simp [advance]
  dsimp only
  rw [h,advance,twice,layer,double_layer]
  simp [launch]

end
end DeepThought.ContinuousPulse
