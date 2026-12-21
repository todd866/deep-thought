import Mathlib
namespace DeepThought.LiftClock
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev V (n : ℕ) := ZMod n → ℝ
def view (x : V n) : ZMod n → UnitAddCircle := fun i => ↑(x i)
def clock (f : V n → UnitAddCircle) : Prop :=
  (∀ x (e : Equiv.Perm (ZMod n)), f (x ∘ e) = f x) ∧
  (∀ x (t : ℝ), f (fun i => x i + t) = f x + ↑t)

def base (i : ZMod n) : ℝ := i.val / (n : ℝ)
def write (j i : ZMod n) := base (i - j) + base j

theorem invisible (j : ZMod n) : view (write j) = view base := by
  funext i
  simp only [view, write, base, AddCircle.coe_add, ← ZMod.toAddCircle_apply]
  simp

theorem forced {f : V n → UnitAddCircle} (h : clock f) (j : ZMod n) :
    f (write j) = f base + ZMod.toAddCircle j := by
  have a := h.2 (base ∘ Equiv.subRight j) (base j)
  rw [h.1] at a
  rw [ZMod.toAddCircle_apply]
  exact a

theorem lower {f : V n → UnitAddCircle} (h : clock f) {M : Type} [Fintype M]
    (mem : V n → M) (read : (ZMod n → UnitAddCircle) → M → UnitAddCircle)
    (ok : ∀ x, read (view x) (mem x) = f x) : n ≤ Fintype.card M := by
  have inj : Function.Injective (mem ∘ write) := by
    intro i j e
    change mem (write i) = mem (write j) at e
    have a : f (write i) = f (write j) := by rw [← ok, ← ok (write j), invisible, invisible, e]
    simpa only [forced h, add_right_inj, ZMod.toAddCircle_inj] using a
  simpa using Fintype.card_le_of_injective _ inj

def mean (x : V n) : UnitAddCircle := ↑((∑ i, x i) / (n : ℝ))

theorem lawful : clock (mean (n := n)) := by
  constructor
  · intro x e
    unfold mean
    rw [show ∑ i, (x ∘ e) i = ∑ i, x i from Equiv.sum_comp e x]
  · intro x t
    unfold mean
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
      AddCircle.coe_add]

def sectionOf (a : UnitAddCircle) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective a)
def residue (x : V n) : ZMod n := ↑⌊∑ i, (x i - sectionOf (view x i))⌋
def decode (y : ZMod n → UnitAddCircle) (m : ZMod n) :=
  mean (sectionOf ∘ y) + ZMod.toAddCircle m

theorem upper (x : V n) : decode (view x) (residue x) = mean x := by
  have step (i : ZMod n) : ∃ k : ℤ, (k : ℝ) = x i - sectionOf (view x i) := by
    have a : (↑(sectionOf (view x i)) : UnitAddCircle) = view x i :=
      Classical.choose_spec (QuotientAddGroup.mk_surjective (view x i))
    have b : (↑(x i - sectionOf (view x i)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, a]; exact sub_self _
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp b
  choose k hk using step
  have e : ((∑ i, k i : ℤ) : ℝ) = ∑ i, (x i - sectionOf (view x i)) := by
    simp [hk]
  unfold decode residue mean
  rw [← e, Int.floor_intCast, ZMod.toAddCircle_intCast, ← AddCircle.coe_add, e,
    Finset.sum_sub_distrib, ← add_div]
  simp

theorem program (j : ZMod n) (x : V n) :
    mean (write j + x) = mean (base + x) + ZMod.toAddCircle j := by
  have a (u : V n) : mean (u + x) = mean u + mean x := by
    simp [mean, Finset.sum_add_distrib, add_div]
  rw [a, a, forced lawful, add_right_comm]

theorem advance (x d : V n) :
    residue (x + d) = residue x + residue (sectionOf ∘ view x + d) := by
  let y := sectionOf ∘ view x
  have same : view (y + d) = view (x + d) := by
    funext i
    have a : (↑(y i) : UnitAddCircle) = view x i :=
      Classical.choose_spec (QuotientAddGroup.mk_surjective (view x i))
    simp only [view, Pi.add_apply, AddCircle.coe_add]
    rw [a]; rfl
  have add (u : V n) : mean (u + d) = mean u + mean d := by
    simp [mean, Finset.sum_add_distrib, add_div]
  have a := upper (x + d)
  have b := upper (y + d)
  have c := upper x
  unfold decode at a b c
  rw [same, add] at b
  rw [add, ← c] at a
  apply (ZMod.toAddCircle_injective n)
  rw [map_add]
  apply add_left_cancel (a := mean (sectionOf ∘ view (x + d)))
  rw [a, add_comm (ZMod.toAddCircle (residue x)) (ZMod.toAddCircle (residue (y + d))),
    ← add_assoc, b]
  change mean y + _ + _ = mean y + _ + _
  exact add_right_comm _ _ _

theorem toggle (x : V 2) :
    mean (write (1 : ZMod 2) + x) = mean (base + x) + ↑((1:ℝ)/2) := by
  rw [program, ZMod.toAddCircle_apply, show (1 : ZMod 2).val = 1 by decide]
  norm_num
end
end DeepThought.LiftClock
