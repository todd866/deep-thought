import PendulumReadout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DeepThought.BalancedPendulum
open Real PendulumReadout
noncomputable section

variable {n : ℕ}

def orient (s : Fin n → Bool) (i : Fin n × Bool) (x : ℝ) :=
  if s i.1 = i.2 then x else -x

def force (K : ℝ) (q : Fin n × Bool → ℝ) (i : Fin n × Bool) :=
  -sin (q i) + K * ∑ j : Fin n,
    (sin (q (j,true) - q i) + sin (q (j,false) - q i))

def reduced (n : ℕ) (K x : ℝ) := -sin x - K*n*sin (2*x)

theorem pair (s : Fin n → Bool) (j : Fin n) (x y : ℝ) :
    sin (orient s (j,true) x - y) + sin (orient s (j,false) x - y) =
      sin (x-y) + sin (-x-y) := by
  cases h : s j <;> simp [orient,h,add_comm]

theorem factor (s : Fin n → Bool) (K x : ℝ) (i : Fin n × Bool) :
    force K (fun j => orient s j x) i = orient s i (reduced n K x) := by
  unfold force
  simp_rw [pair]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : s i.1 = i.2
  · simp [orient,h,reduced,show -x-x = -(2*x) by ring]
    ring
  · simp [orient,h,reduced,show x+x = 2*x by ring]
    ring

theorem trajectory (s : Fin n → Bool) (K : ℝ) (a v : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (reduced n K (a t)) t)
    (i : Fin n × Bool) (t : ℝ) :
    HasDerivAt (fun u => orient s i (a u)) (orient s i (v t)) t ∧
    HasDerivAt (fun u => orient s i (v u))
      (force K (fun j => orient s j (a t)) i) t ∧
    obs (orient s i (a t)) (orient s i (v t)) = obs (a t) (v t) := by
  rw [factor]
  by_cases h : s i.1 = i.2
  · simp only [orient,ite_eq_left h]
    exact ⟨ha t,hv t,trivial⟩
  · simp only [orient,ite_eq_right h]
    exact ⟨(ha t).neg,(hv t).neg,hidden _ _⟩

theorem distinct (x : ℝ) (hx : sin x ≠ 0) :
    Function.Injective (fun s : Fin n → Bool => fun i => sin (orient s i x)) := by
  intro s r eq
  funext j
  have e := congrFun eq (j,true)
  cases hs : s j <;> cases hr : r j <;> simp [orient,hs,hr] at e ⊢ <;>
    exact hx (by linarith)

/-- Duplicate each vertex. Give each twin link its own extra weight. -/
def weighted (K : ℝ) (W : Fin n × Bool → ℝ)
    (q : (Fin n × Bool) × Bool → ℝ) (i : Fin n × Bool) (c : Bool) :=
  -sin (q (i,c)) + K * (∑ j : Fin n,
    (sin (q ((j,true),true) - q (i,c)) + sin (q ((j,false),true) - q (i,c)) +
     (sin (q ((j,true),false) - q (i,c)) + sin (q ((j,false),false) - q (i,c))))) +
  W i * sin (q (i,!c) - q (i,c))

theorem twin_force (K : ℝ) (W : Fin n × Bool → ℝ) (q : Fin n × Bool → ℝ)
    (i : Fin n × Bool) (c : Bool) :
    weighted K W (fun j => q j.1) i c = force (2*K) q i := by
  simp only [weighted,force,sub_self,sin_zero,mul_zero,add_zero,Finset.sum_add_distrib]
  ring

theorem weighted_trajectory (s : Fin n → Bool) (K : ℝ) (W : Fin n × Bool → ℝ)
    (a v : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (reduced n (2*K) (a t)) t)
    (i : Fin n × Bool) (c : Bool) (t : ℝ) :
    HasDerivAt (fun u => orient s i (a u)) (orient s i (v t)) t ∧
    HasDerivAt (fun u => orient s i (v u))
      (weighted K W (fun j => orient s j.1 (a t)) i c) t ∧
    obs (orient s i (a t)) (orient s i (v t)) = obs (a t) (v t) := by
  rw [twin_force K W (fun j => orient s j (a t))]
  exact trajectory s (2*K) a v ha hv i t

end
end DeepThought.BalancedPendulum
