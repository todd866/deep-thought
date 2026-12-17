import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Permutation histograms and the cut criterion for locally invertible edges. -/
namespace DeepThought.SquareReadout

variable {V : Type}

theorem imbalance (f : Bool → Bool → ℤ) (a b : Bool) :
    f a b - f b a =
      (f false b - f b false) - (f false a - f a false) := by
  cases a <;> cases b <;> omega

theorem reversal [Fintype V] (p : Equiv.Perm V) (b : V → Bool)
    (f : Bool → Bool → ℤ) :
    ∑ i, f (b i) (b (p i)) = ∑ i, f (b (p i)) (b i) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have step := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun i _ => imbalance f (b i) (b (p i)))
  rw [step]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp p (fun i => f false (b i) - f (b i) false))

theorem histogram [Fintype V] {W : Type} [DecidableEq W] (p : Equiv.Perm V)
    (b : V → Bool) (score : Bool → Bool → W) (w : W) :
    (∑ i, if score (b i) (b (p i)) = w then (1 : ℤ) else 0) =
      ∑ i, if score (b (p i)) (b i) = w then (1 : ℤ) else 0 :=
  reversal p b (fun u v => if score u v = w then 1 else 0)

def NoCut (edge : V → V → Prop) : Prop :=
  ∀ b : V → Bool, (∀ i j, edge i j → b i = b j) → ∀ i j, b i = b j

theorem constant {edge : V → V → Prop} (h : NoCut edge)
    {W : Type} (g : V → W) (agree : ∀ i j, edge i j → g i = g j) :
    ∀ i j, g i = g j := by
  classical
  intro i j
  have same := h (fun k => decide (g i = g k))
    (by intro u v e; rw [agree u v e]) i j
  simpa using same.symm

theorem relative {edge : V → V → Prop} (h : NoCut edge)
    {G : Type} [AddCommGroup G] (x y : V → G)
    (same : ∀ i j, edge i j → x j - x i = y j - y i) :
    ∀ i j, x i - y i = x j - y j := by
  apply constant h (fun i => x i - y i)
  intro i j e
  rw [sub_eq_sub_iff_add_eq_add]
  have hh := sub_eq_sub_iff_add_eq_add.mp (same i j e)
  rw [add_comm, hh, add_comm]

/-- A labeled test distinguishes opposite binary perturbations precisely
when it distinguishes the two orientations of a cut edge. -/
def sensitive {W : Type} (measured : V → V → Prop)
    (test : V → V → Bool → Bool → W) (i j : V) : Prop :=
  measured i j ∧ test i j false true ≠ test i j true false

theorem detects_iff [Fintype V] {W : Type} [DecidableEq W]
    (measured : V → V → Prop) (test : V → V → Bool → Bool → W) :
    NoCut (sensitive measured test) ↔
      ∀ b : V → Bool,
        (∀ i j, measured i j → test i j (b i) (b j) = test i j (b j) (b i)) →
        (∀ (p : Equiv.Perm V) (score : Bool → Bool → W) (w : W),
          (∑ i, if score (b i) (b (p i)) = w then (1 : ℤ) else 0) =
            ∑ i, if score (b (p i)) (b i) = w then (1 : ℤ) else 0) →
        ∀ i j, b i = b j := by
  constructor
  · intro connected b same _
    apply connected b
    intro i j edge
    have eq := same i j edge.1
    have ne := edge.2
    cases hi : b i <;> cases hj : b j <;> simp only [hi,hj] at eq
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  · intro detect b uncut
    apply detect b _ (fun p score w => histogram p b score w)
    intro i j hij
    by_cases h : test i j false true = test i j true false
    · cases b i <;> cases b j <;> simp [h]
    · rw [uncut i j ⟨hij,h⟩]

end DeepThought.SquareReadout
