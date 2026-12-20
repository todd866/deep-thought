import Mathlib

namespace DeepThought.ScalarReturn
noncomputable section
open Module
variable {H : Type} [AddCommGroup H] [Module ℝ H] {n : ℕ}

def delta (i j : Fin n) : ℝ := if i = j then 1 else 0

theorem separate (x : Fin n → H) (p : Fin n → H →ₗ[ℝ] ℝ) (ε : ℝ)
    (small : n * ε < 1)
    (near : ∀ i j, |p i (x j) - delta i j| ≤ ε) :
    LinearIndependent ℝ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  by_contra hj
  let s := ∑ i, |a i|
  have pos : 0 < s := lt_of_lt_of_le (abs_pos.mpr hj)
    (Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have row (i : Fin n) : |a i| ≤ s * ε := by
    have z := congrArg (p i) ha
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at z
    have e : (∑ k, a k * (p i (x k) - delta i k)) = -a i := by
      simp [mul_sub, Finset.sum_sub_distrib, z, delta]
    calc
      |a i| = |∑ k, a k * (p i (x k) - delta i k)| := by rw [e, abs_neg]
      _ ≤ ∑ k, |a k * (p i (x k) - delta i k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ s * ε := by
        unfold s
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (near i k) (abs_nonneg _)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  have b : s ≤ (n : ℝ) * (s * ε) := by simpa [s] using total
  nlinarith [mul_lt_mul_of_pos_left small pos]

theorem window [FiniteDimensional ℝ H] (A : Module.End ℝ H) (v : H) (r : H →ₗ[ℝ] ℝ)
    (m : ℕ) (ε : ℝ) (small : n * ε < 1)
    (near : ∀ i j : Fin n, |r ((A ^ (i.val + (m - j.val))) v) - delta i j| ≤ ε) :
    n ≤ finrank ℝ H := by
  let x := fun j : Fin n => (A ^ (m-j.val)) v
  let p := fun i : Fin n => r.comp (A ^ i.val)
  have li := separate x p ε small (by
    intro i j
    simpa only [p, x, LinearMap.comp_apply, pow_add, mul_apply_eq_comp] using near i j)
  simpa using li.fintype_card_le_finrank

open Classical in
def pulse (t : ℕ) : ℝ := if ∃ k : ℕ, 0 < k ∧ t = k*k then 1 else 0

theorem isolated (k : ℕ) (hk : 0 < k) (i j : Fin (2*k-1)) :
    pulse (i.val + (k*k - j.val)) = delta i j := by
  have hm : j.val ≤ k*k := by nlinarith [j.isLt, Nat.sub_le (2*k) 1, Nat.zero_le ((k-1)*(k-1))]
  have cut : k*k - j.val + j.val = k*k := Nat.sub_add_cancel hm
  unfold pulse delta
  split
  · rename_i h
    obtain ⟨b,hb,e⟩ := h
    have eq : b = k := by
      rcases lt_trichotomy b k with l|l|l
      · have z : b+1 ≤ k := l
        nlinarith [Nat.mul_self_le_mul_self z, j.isLt, show j.val+1 < 2*k by omega]
      · exact l
      · have z : k+1 ≤ b := l
        nlinarith [Nat.mul_self_le_mul_self z, show i.val < 2*k by omega]
    subst b
    rw [ite_eq_left (Fin.ext (by omega))]
  · rename_i h
    rw [ite_eq_right (by intro e; subst j; exact h ⟨k,hk, by omega⟩)]

theorem unbounded [FiniteDimensional ℝ H] (A : Module.End ℝ H) (v : H) (r : H →ₗ[ℝ] ℝ) :
    ¬ ∀ t : ℕ, r ((A ^ t) v) = pulse t := by
  intro all
  let k := finrank ℝ H + 1
  have b := window (n := 2*k-1) A v r (k*k) 0 (by simp) (by
    intro i j
    rw [all, isolated k (by omega), sub_self, abs_zero])
  omega

section Smooth
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem linearize (F : X → X) (g : X → ℝ) (a v : X) (fixed : F a = a)
    (hf : DifferentiableAt ℝ F a) (hg : DifferentiableAt ℝ g a) (t : ℕ) :
    fderiv ℝ (g ∘ F^[t]) a v =
      (fderiv ℝ g a).toLinearMap (((fderiv ℝ F a).toLinearMap ^ t) v) := by
  have point (k : ℕ) : F^[k] a = a := Function.iterate_fixed fixed k
  have step (k : ℕ) (x : X) : fderiv ℝ F^[k] a x =
      ((fderiv ℝ F a).toLinearMap ^ k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', fderiv_comp a (by rw [point]; exact hf)
        (hf.iterate fixed k), point, ContinuousLinearMap.comp_apply, ih,
        pow_succ', mul_apply_eq_comp]
      rfl
  rw [fderiv_comp a (by rw [point]; exact hg) (hf.iterate fixed t), point,
    ContinuousLinearMap.comp_apply, step]
  rfl

theorem noFiniteEquilibrium [FiniteDimensional ℝ X] (F : X → X) (g : X → ℝ)
    (a v : X) (fixed : F a = a) (hf : DifferentiableAt ℝ F a)
    (hg : DifferentiableAt ℝ g a) :
    ¬ ∀ t : ℕ, fderiv ℝ (g ∘ F^[t]) a v = pulse t := by
  intro h
  apply unbounded (fderiv ℝ F a).toLinearMap v (fderiv ℝ g a).toLinearMap
  intro t
  rw [← linearize F g a v fixed hf hg t, h]

theorem finiteWindow [FiniteDimensional ℝ X] (F : X → X) (g : X → ℝ)
    (a v : X) (fixed : F a = a) (hf : DifferentiableAt ℝ F a)
    (hg : DifferentiableAt ℝ g a) (k : ℕ) (hk : 0 < k) (ε : ℝ)
    (small : ((2*k-1 : ℕ) : ℝ) * ε < 1)
    (close : ∀ t : ℕ, (k-1)^2 < t → t < (k+1)^2 →
      |fderiv ℝ (g ∘ F^[t]) a v - pulse t| ≤ ε) :
    2*k-1 ≤ finrank ℝ X := by
  apply window (fderiv ℝ F a).toLinearMap v (fderiv ℝ g a).toLinearMap (k*k) ε small
  intro i j
  rw [← linearize F g a v fixed hf hg, ← isolated k hk i j]
  have hm : j.val ≤ k*k := by nlinarith [j.isLt, Nat.sub_le (2*k) 1]
  have cut := Nat.sub_add_cancel hm
  have lo : j.val + 1 < 2*k := by omega
  have hi : i.val < 2*k := by omega
  apply close
  · have e : (k-1)^2 + 2*k = k*k+1 := by
      have u : k-1+1 = k := by omega
      nlinarith [congrArg (fun z : ℕ => z*z) u]
    omega
  · nlinarith

end Smooth

/-- Bilateral shift on the algebraic space of real sequences. -/
def shift : (ℤ → ℝ) ≃ₗ[ℝ] (ℤ → ℝ) where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by rfl
  map_smul' c x := by rfl

def tape (i : ℤ) : ℝ := pulse i.toNat

theorem advance (x : ℤ → ℝ) (t : ℕ) (i : ℤ) :
    (shift.toLinearMap ^ t) x i = x (i+t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift.toLinearMap ^ t) x (i+1) = _
    rw [ih]
    congr 1
    omega

theorem realization (t : ℕ) :
    (shift.toLinearMap ^ t) tape 0 = pulse t := by simp [advance,tape]

/-- A moving clock can reproduce the response in two real coordinates. -/
def tick (z : ℝ × ℝ) := (z.1 + 1, z.2)
def readClock (z : ℝ × ℝ) := pulse ⌊z.1 + 1/2⌋₊ * z.2

theorem ticking (t : ℕ) (z : ℝ × ℝ) : tick^[t] z = (z.1 + t, z.2) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [tick, add_assoc]

open Filter Topology in
theorem moving (t : ℕ) :
    fderiv ℝ (readClock ∘ tick^[t]) (0,0) (0,1) = pulse t := by
  have eq : readClock ∘ tick^[t] =ᶠ[𝓝 ((0,0) : ℝ × ℝ)] fun z => pulse t * z.2 := by
    have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), z.1 ∈ Set.Ioo (-(1/2:ℝ)) (1/2) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [near] with z hz
    obtain ⟨lo,hi⟩ := hz
    have floor : ⌊z.1 + (t:ℝ) + 1/2⌋₊ = t :=
      Nat.floor_eq_iff (by linarith : 0 ≤ z.1 + (t:ℝ) + 1/2) |>.mpr
        ⟨by linarith, by linarith⟩
    simp only [Function.comp_apply, ticking, readClock, floor]
  rw [eq.fderiv_eq]
  have d : HasFDerivAt (fun z : ℝ × ℝ => pulse t * z.2)
      (pulse t • ContinuousLinearMap.snd ℝ ℝ ℝ) (0,0) := by
    exact
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((0,0) : ℝ × ℝ))).const_smul (pulse t)
  rw [d.fderiv]
  simp

/-- A finite cycle can mimic any prescribed finite prefix. -/
def cycle (N : ℕ) : (ZMod N → ℝ) ≃ₗ[ℝ] (ZMod N → ℝ) where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by rfl
  map_smul' c x := by rfl

theorem finitePrefix (N : ℕ) [NeZero N] (s : ℕ → ℝ) (t : ℕ) (ht : t < N) :
    ((cycle N).toLinearMap ^ t) (fun j => s j.val) 0 = s t := by
  have e (k : ℕ) (i : ZMod N) (x : ZMod N → ℝ) :
      ((cycle N).toLinearMap ^ k) x i = x (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change ((cycle N).toLinearMap ^ k) x (i+1) = _
      rw [ih]
      rw [Nat.cast_succ]
      congr 1
      abel
  rw [e, zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt ht]

end
end DeepThought.ScalarReturn
