import AdaptiveDepth
noncomputable section
namespace DeepThought.BiasEdge
open NormalBudget RootCoin
variable {α : Type} [Fintype α] {s S : ℝ}

-- The decoder can recreate the whole observation, not only a yes/no decision.
def reproduces (S : ℝ) (P : Bool → α → ℝ) :=
  ∃ k : Bool → α → ℝ, (∀ y x, 0 ≤ k y x) ∧ (∀ y, ∑ x, k y x = 1) ∧
    ∀ z x, P z x = ∑ y, ticket S z y * k y x

theorem criterion (pos : 0 < S) (_hi : S ≤ 1) (P : Bool → α → ℝ)
    (massP : ∀ z, ∑ x, P z x = 1) :
    reproduces S P ↔ ∀ z x, (1-S)*P z x ≤ (1+S)*P (!z) x := by
  constructor
  · rintro ⟨k,l,_,e⟩ z x
    rw [e,e]
    have a := mul_nonneg pos.le (l (!z) x)
    cases z <;> simp [ticket] at a ⊢ <;> linarith
  · intro h
    let k := fun y x => ((1+S)*P y x - (1-S)*P (!y) x)/(2*S)
    refine ⟨k,?_,?_,?_⟩
    · intro y x
      have u := h (!y) x
      rw [Bool.not_not] at u
      exact div_nonneg (sub_nonneg.mpr u) (by positivity)
    · intro y
      unfold k
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,massP,massP]
      field_simp
      ring
    · intro z x
      cases z <;> simp [ticket,k] <;> field_simp <;> ring

theorem extreme (lo : 0 ≤ s) (hi : s ≤ 1) {t : ℕ} (z : Bool) (x : Word t) :
    ((1-s)/2)^t ≤ law s z x ∧ law s z x ≤ ((1+s)/2)^t := by
  induction t with
  | zero => simp [law]
  | succ t ih =>
    have lb : (1-s)/2 ≤ ticket s z (x 0) := by unfold ticket; split <;> linarith
    have ub : ticket s z (x 0) ≤ (1+s)/2 := by unfold ticket; split <;> linarith
    let w : Word t := fun i => x i.succ
    have e : law s z x = ticket s z (x 0) * law s z w := Fin.prod_univ_succ _
    have a : 0 ≤ (1-s)/2 := by linarith
    rw [e,pow_succ',pow_succ']
    exact ⟨mul_le_mul lb (ih w).1 (pow_nonneg a _) (a.trans lb),
      mul_le_mul ub (ih w).2 (nonneg lo hi z w) (by linarith)⟩

theorem repeated (lo : 0 ≤ s) (hi : s ≤ 1) (pos : 0 < S) (top : S ≤ 1) (t : ℕ) :
    reproduces S (fun z (x : Word t) => law s z x) ↔
      (1-S)*((1+s)/2)^t ≤ (1+S)*((1-s)/2)^t := by
  rw [criterion pos top _ (fun z => mass s z t)]
  constructor
  · intro h
    simpa [law,ticket,div_pow] using h true (fun _ => true)
  · intro h z x
    exact (mul_le_mul_of_nonneg_left (extreme lo hi z x).2 (by linarith : 0 ≤ 1-S)).trans
      (h.trans (mul_le_mul_of_nonneg_left (extreme lo hi (!z) x).1 (by linarith : 0 ≤ 1+S)))

theorem pair (lo : 0 ≤ s) (hi : s ≤ 1) (pos : 0 < S) (top : S ≤ 1) :
    reproduces S (fun z (x : Word 2) => law s z x) ↔ 2*s ≤ S*(1+s^2) := by
  rw [repeated lo hi pos top]
  constructor <;> intro h <;> linarith

-- Prior probability of true is (1-S)/2. Gain is relative to always guessing false.
def gain (S : ℝ) (P Q : ℝ) := ((1-S)*P - (1+S)*Q)/2

theorem oneRead (pos : 0 < S) (f : Bool → ℝ) (lo : ∀ y, 0 ≤ f y) :
    gain S (∑ y, ticket S true y * f y) (∑ y, ticket S false y * f y) ≤ 0 := by
  simp [gain,ticket]
  linarith [mul_nonneg pos.le (lo false)]

theorem witness (lo : 0 ≤ s) (hi : s ≤ 1) (pos : 0 < S) (top : S ≤ 1) (t : ℕ) :
    ¬ reproduces S (fun z (x : Word t) => law s z x) ↔
    0 < gain S (law s true (fun _ : Fin t => true)) (law s false (fun _ : Fin t => true)) := by
  rw [repeated lo hi pos top]
  simp [gain,law,ticket,div_pow]

theorem rare :
    gain (3/4) (law (1/2) true (fun _ : Fin 2 => true))
      (law (1/2) false (fun _ : Fin 2 => true)) = 1/64 := by
  norm_num [gain,law,ticket]

end DeepThought.BiasEdge
