import BalancedPendulum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DeepThought.CollectiveReadout
open Real PendulumReadout BalancedPendulum
noncomputable section
variable {n : ℕ}

def gain (K : ℝ) (x : Fin n → ℝ) := 1 + 4*K*∑ j, x j

def lift (s : Fin n → Bool) (a : Fin n → ℝ) (i : Fin n × Bool) :=
  orient s i (a i.1)

theorem balance (s : Fin n → Bool) (a : Fin n → ℝ) (y : ℝ) :
    (∑ j : Fin n, (sin (lift s a (j,true) - y) + sin (lift s a (j,false) - y))) =
    (-2*sin y)*(∑ j, cos (a j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold lift
  rw [pair s j (a j)]
  simp only [sin_sub,sin_neg,cos_neg]
  ring

theorem force_lift (s : Fin n → Bool) (K : ℝ) (W : Fin n × Bool → ℝ)
    (a : Fin n → ℝ) (i : Fin n × Bool) (c : Bool) :
    weighted K W (fun j => lift s a j.1) i c =
    orient s i (-gain K (fun j => cos (a j)) * sin (a i.1)) := by
  rw [twin_force K W (lift s a)]
  unfold force
  rw [balance]
  by_cases h : s i.1 = i.2 <;> simp [lift,orient,h,gain] <;> ring

theorem network (s : Fin n → Bool) (K : ℝ) (W : Fin n × Bool → ℝ)
    (a v : Fin n → ℝ → ℝ)
    (ha : ∀ i t, HasDerivAt (a i) (v i t) t)
    (hv : ∀ i t, HasDerivAt (v i) (-gain K (fun j => cos (a j t)) * sin (a i t)) t)
    (i : Fin n × Bool) (c : Bool) (t : ℝ) :
    HasDerivAt (fun u => orient s i (a i.1 u)) (orient s i (v i.1 t)) t ∧
    HasDerivAt (fun u => orient s i (v i.1 u))
      (weighted K W (fun j => lift s (fun k => a k t) j.1) i c) t ∧
    obs (orient s i (a i.1 t)) (orient s i (v i.1 t)) = obs (a i.1 t) (v i.1 t) := by
  rw [force_lift]
  by_cases h : s i.1 = i.2
  · simp only [orient,ite_eq_left h]
    exact ⟨ha _ t,hv _ t,trivial⟩
  · simp only [orient,ite_eq_right h]
    exact ⟨(ha _ t).neg,(hv _ t).neg,hidden _ _⟩

theorem distinct_lifts (a : Fin n → ℝ) (h : ∀ i, sin (a i) ≠ 0) :
    Function.Injective (fun s : Fin n → Bool => fun i => sin (lift s a i)) := by
  intro s r eq
  funext j
  have e := congrFun eq (j,true)
  cases hs : s j <;> cases hr : r j <;> simp [lift,orient,hs,hr] at e ⊢ <;>
    exact h j (by linarith)

theorem closure {a v : ℝ → ℝ} {t C : ℝ}
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (-C*sin (a t)) t) :
    HasDerivAt (fun u => cos (a u)) (-sin (a t)*v t) t ∧
    HasDerivAt (fun u => -sin (a u)*v u)
      (C*(1-cos (a t)^2)-cos (a t)*v t^2) t ∧
    HasDerivAt (fun u => v u^2) (2*C*(-sin (a t)*v t)) t := by
  refine ⟨ha.cos,?_,?_⟩
  · convert ha.sin.neg.mul hv using 1
    · simp only [Pi.neg_apply]
      rw [show 1-cos (a t)^2 = sin (a t)^2 by linarith [sin_sq_add_cos_sq (a t)]]
      ring
  · convert hv.pow 2 using 1; norm_num; ring

theorem recover (a v C : ℝ) :
    let x := cos a
    let y := -sin a*v
    let w := C*(1-x^2)-x*v^2
    y^2 + x*(C*(1-x^2)-w) = v^2 := by
  dsimp
  linear_combination v^2 * sin_sq_add_cos_sq a

theorem fold (v C : ℝ) : obs 0 v = (1,0) ∧
    C*(1-cos 0^2)-cos 0*v^2 = -v^2 := by simp [obs]

end
end DeepThought.CollectiveReadout
