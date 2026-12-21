import Mathlib
namespace DeepThought.QuadraticFilter

def weight (j : ℕ) := (1 + 30*j + 28*j^2) % 63
def bit (x : Fin 64) (i : ℕ) := x.val / 2^i % 2

/-- Index bits are deviations from the target at sites 0,4,1,6,2,5 in that order. -/
def charge (x : Fin 64) :=
  (weight 0 * bit x 0 + weight 4 * bit x 1 + (63-weight 1) * bit x 2 +
   (63-weight 6) * bit x 3 + (63-weight 2) * bit x 4 + weight 5 * bit x 5) % 63

set_option maxRecDepth 4000 in
theorem encoding : ∀ x : Fin 64, charge x = x.val % 63 := by decide

theorem collision (x y : Fin 64) :
    charge x = charge y ↔ x = y ∨ (x = 0 ∧ y = 63) ∨ (x = 63 ∧ y = 0) := by
  rw [encoding,encoding]
  omega

theorem invisible (x y : Fin 64) (i : Fin 6) (same : bit x i.val = bit y i.val)
    (survives : charge x = charge y) : x = y := by
  have h : ∀ k : Fin 6, bit 0 k.val ≠ bit 63 k.val := by decide
  rcases (collision x y).mp survives with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact False.elim (h i same)
  · exact False.elim (h i same.symm)

theorem minimum {M : Type*} [Fintype M] (f : Fin 64 → M)
    (onlyPair : ∀ x y, f x = f y → charge x = charge y) : 63 ≤ Fintype.card M := by
  let g := fun i : Fin 63 => f i.castSucc
  have inj : Function.Injective g := by
    intro i j e
    have h := (collision i.castSucc j.castSucc).mp (onlyPair _ _ e)
    have u : i.castSucc.val = i.val := rfl
    have v : j.castSucc.val = j.val := rfl
    omega
  simpa using Fintype.card_le_of_injective g inj

theorem average (z : ℂ) (root : z^63 = 1) :
    (∑ k ∈ Finset.range 63, z^k) / 63 = if z = 1 then 1 else 0 := by
  split
  · subst z; norm_num
  next h =>
    have a := geom_sum_mul z 63
    rw [root,sub_self] at a
    rw [(mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr h),zero_div]

theorem filter_pair (f : ℕ → ℂ) (root : ∀ j, f j ^ 63 = 1)
    (inj : Set.InjOn f (Set.Iio 63)) (x y : Fin 64) :
    (∑ k ∈ Finset.range 63, (f (charge x) / f (charge y))^k) / 63 =
      if x = y ∨ (x = 0 ∧ y = 63) ∨ (x = 63 ∧ y = 0) then 1 else 0 := by
  have nz : f (charge y) ≠ 0 := by
    intro a
    have h := root (charge y)
    rw [a] at h; norm_num at h
  have lt (t : Fin 64) : charge t ∈ Set.Iio 63 := Nat.mod_lt _ (by decide)
  have eq : f (charge x) = f (charge y) ↔ charge x = charge y :=
    ⟨fun h => inj (lt x) (lt y) h,congrArg f⟩
  rw [average _ (by rw [div_pow,root,root,div_one])]
  simp only [div_eq_one_iff_eq nz,eq,collision]

def phase (p : ℝ → ℝ) := p 0 - p 1 - p 2 + p 4 + p 5 - p 6

theorem cubic (a b c d : ℝ) :
    phase (fun j => a+b*j+c*j^2+d*j^3) = -36*d := by
  unfold phase; ring

/-- Two equiprobable opposite phases measured by a binary parity observable. -/
theorem readout (c : ℝ) :
    ((1 + 2*c)/2 + (1 - (-2*c))/2)/2 = 1/2 + c := by ring

/-- In the single-pair X formula all non-target terms are nonpositive. -/
theorem concurrence (g : ℝ) (rest : Fin 31 → ℝ) (neg : ∀ i, rest i ≤ 0) :
    2 * max 0 (max g (Finset.univ.sup' Finset.univ_nonempty rest)) = 2 * max 0 g := by
  have h : Finset.univ.sup' Finset.univ_nonempty rest ≤ 0 :=
    Finset.sup'_le _ _ fun i _ => neg i
  rw [← max_assoc,max_eq_left (h.trans (le_max_left _ _))]
end DeepThought.QuadraticFilter
