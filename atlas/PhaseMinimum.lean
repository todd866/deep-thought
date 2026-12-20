import PhaseDensity

namespace DeepThought.PhaseMinimum
open DeepThought.PhaseCube DeepThought.PhaseLimit DeepThought.PhaseDensity
noncomputable section
open Classical
variable {α : Type} [Fintype α] {q k : ℕ} {d : ℝ}

theorem exhausted (y : Field α q) (hd : 0 < d) (h : stores y d k)
    (full : Fintype.card α + 1 = 2^k) (p : Mask y d) :
    ∃ a, one y hd a = p := by
  have b := (capacity y d k).mp h
  rw [Nat.card_eq_fintype_card] at b
  have e : Finset.univ.image (one y hd) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (singleton y hd),Finset.card_univ,
      Finset.card_univ,Fintype.card_option,full]
    exact b
  have u : p ∈ Finset.univ.image (one y hd) := by rw [e]; simp
  simpa using u

theorem width (y z : Field α q) (hd : 0 < d) (h : stores y d k)
    (full : Fintype.card α + 1 = 2^k) (move : ∀ i j, |z i j-y i j| ≤ d)
    (t : Finset α) (fit : inside z d t) : t.card ≤ 2^q := by
  obtain ⟨c,w⟩ := fit
  let p : Mask z d := ⟨fun i => decide (i ∈ t),
    c,fun i hi => w i (of_decide_eq_true hi)⟩
  obtain ⟨f,hf⟩ := PhaseCube.partition y z hd move p
  have key (i : ↥t) : ∃ b, (f b).val i.val = true :=
    (hf i.val).mp (decide_eq_true i.property)
  choose g hg using key
  have inj : Function.Injective g := by
    intro i j eq
    have a := hg i
    have b := hg j
    rw [eq] at a
    obtain ⟨u,e⟩ := exhausted y hd h full (f (g j))
    rw [← e] at a b
    cases u with
    | none => simp [one] at a
    | some v =>
      simp [one] at a b
      exact Subtype.ext (a.trans b.symm)
  simpa [Corner] using Fintype.card_le_of_injective _ inj

theorem loss (y z : Field α q) (hd : 0 < d) (h : stores y d k)
    (full : Fintype.card α + 1 = 2^k) (move : ∀ i j, |z i j-y i j| ≤ d)
    (r : ℕ) (hr : 2^q+r ≤ Fintype.card α) :
    Nat.card (Mask z d) * 4^r ≤ 2^Fintype.card α * 3^r := by
  apply boxDensity
  intro t ht
  exact (Nat.add_le_add_right (width y z hd h full move t ht) r).trans hr

theorem minimum (y z : Field α q) (hd : 0 < d) (h : stores y d k)
    (move : ∀ i j, |z i j-y i j| ≤ d) (hk : 3 ≤ k)
    (need : ¬ stores z d (2^k-2)) : k ≤ q := by
  have b := (capacity y d k).mp h
  rw [Nat.card_eq_fintype_card] at b
  have a := Fintype.card_le_of_injective _ (singleton y hd)
  rw [Fintype.card_option] at a
  have u : Fintype.card α + 1 ≤ 2^k := a.trans b
  have v : Nat.card (Mask z d) ≤ 2^Fintype.card α := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective (fun p : Mask z d => p.val) Subtype.val_injective
  rw [capacity] at need
  have full : Fintype.card α + 1 = 2^k := by
    by_contra ne
    exact need (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  by_contra! lt
  have e : 2^q+3 ≤ Fintype.card α := by
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show q+1 ≤ k by omega)
    rw [pow_succ] at t
    have l : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have l := loss y z hd h full move 3 e
  have x : Fintype.card α = (2^k-2)+1 := by
    rw [← full]
    have pos : 0 < Fintype.card α := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^q+3) e
    omega
  rw [x,pow_succ] at l
  norm_num only [show (4:ℕ)^3 = 64 by decide,show (3:ℕ)^3 = 27 by decide] at l
  omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem nine (y z : Field α 9) (hd : 0 < d) (h : stores y d 10)
    (labels : Fintype.card α = 1023) (move : ∀ i j, |z i j-y i j| ≤ d) :
    stores z d 811 := by
  have a := loss y z hd h (by rw [labels]; decide) move 511 (by rw [labels]; decide)
  rw [labels] at a
  rw [capacity]
  apply le_of_mul_le_mul_right _ (show (0:ℕ) < 4^511 by positivity)
  exact a.trans (by norm_num)

end
end DeepThought.PhaseMinimum
