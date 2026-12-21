import Mathlib
-- Check after atlas/LiftClock.lean via check-sample-clock.sh.
namespace DeepThought.SampleClock
open DeepThought.LiftClock
noncomputable section
variable {n : ℕ} [NeZero n]

def center (a : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 (-(1/2:ℝ)) a).val
def total (x : V n) : ℝ := ∑ i, x i
def spot (x : V n) : UnitAddCircle := ↑(total x)
def sheet (n : ℕ) (r : ℝ) : ZMod n := ↑⌊r + 1/2⌋
def step (a b : UnitAddCircle) (m : ZMod n) :=
  m + sheet n (center a + center (b - a))
def read (a : UnitAddCircle) (m : ZMod n) : UnitAddCircle :=
  ↑(center a / (n : ℝ)) + ZMod.toAddCircle m

theorem anonymous (x : V n) (p : Equiv.Perm (ZMod n)) :
    (∑ i, view x (p i)) = spot x := by
  rw [Equiv.sum_comp p (view x)]
  simp [spot, total, view]

theorem small {r : ℝ} (h : |r| < 1/2) : center ↑r = r := by
  have a := abs_lt.mp h
  have e : r ∈ Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ) + 1) := ⟨a.1.le,by linarith [a.2]⟩
  unfold center
  rw [AddCircle.equivIco_coe_eq e]

theorem splitTurn (r : ℝ) : center ↑r = r - ↑⌊r + 1/2⌋ := by
  let k := ⌊r + 1/2⌋
  have a : (↑(k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  have e : r - k ∈ Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ) + 1) :=
    ⟨by unfold k; linarith [Int.floor_le (r + 1/2)],
     by unfold k; linarith [Int.lt_floor_add_one (r + 1/2)]⟩
  have b : (↑(r - k : ℝ) : UnitAddCircle) = ↑r := by rw [AddCircle.coe_sub,a,sub_zero]
  unfold center
  rw [← b,AddCircle.equivIco_coe_eq e]

theorem correct (x : V n) : read (spot x) (sheet n (total x)) = mean x := by
  unfold read spot sheet
  rw [splitTurn, ZMod.toAddCircle_intCast, ← AddCircle.coe_add, ← add_div, sub_add_cancel]
  rfl

theorem update (x y : V n) (h : |total y - total x| < 1/2) :
    step (spot x) (spot y) (sheet n (total x)) = sheet n (total y) := by
  unfold step spot sheet
  rw [← AddCircle.coe_sub, small h, splitTurn,
    show total x - ↑⌊total x + 1/2⌋ + (total y - total x) + 1/2 =
      total y + 1/2 - ↑⌊total x + 1/2⌋ by ring, Int.floor_sub_intCast]
  push_cast
  abel

theorem budget (x y : V n) (h : ∀ i, |y i - x i| < 1 / (2 * (n : ℝ))) :
    |total y - total x| < 1/2 := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have b := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at b
  convert b using 1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp


def track (obs : ℕ → UnitAddCircle) (m : ZMod n) : ℕ → ZMod n
  | 0 => m
  | t+1 => step (obs t) (obs (t+1)) (track obs m t)

theorem stream (x : ℕ → V n) (obs : ℕ → UnitAddCircle)
    (seen : ∀ t, obs t = spot (x t))
    (speed : ∀ t, |total (x (t+1)) - total (x t)| < 1/2) (t : ℕ) :
    read (obs t) (track obs (sheet n (total (x 0))) t) = mean (x t) := by
  have inv : track obs (sheet n (total (x 0))) t = sheet n (total (x t)) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [track, ih, seen, seen, update _ _ (speed t)]
  rw [inv, seen, correct]

def halfGap (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))
def spin (n : ℕ) (t : ℝ) : V n := fun i => base i + t

set_option maxHeartbeats 800000 in
theorem collision (n : ℕ) [NeZero n] :
    view (spin n (halfGap n)) = view (spin n (-halfGap n)) ∘ Equiv.addRight 1 := by
  funext i
  change (↑(base i + halfGap n) : UnitAddCircle) = ↑(base (i + 1) + -halfGap n)
  have e : (↑(base (i + 1)) : UnitAddCircle) = ↑(base i) + ↑(1 / (n : ℝ)) := by
    unfold base
    rw [← ZMod.toAddCircle_apply, ← ZMod.toAddCircle_apply, map_add]
    simpa using congrArg (fun z => ZMod.toAddCircle i + z) (ZMod.toAddCircle_natCast (N := n) 1)
  rw [AddCircle.coe_add, AddCircle.coe_add, e, add_assoc, ← AddCircle.coe_add (x := (1 / (n : ℝ))) (y := -halfGap n)]
  rw [show 1 / (n : ℝ) + -halfGap n = halfGap n by unfold halfGap; ring]

omit [NeZero n] in
theorem separated (hn : 2 ≤ n) (f : V n → UnitAddCircle) (h : clock f) :
    f (spin n (halfGap n)) ≠ f (spin n (-halfGap n)) := by
  unfold spin
  rw [h.2, h.2, ne_eq, add_right_inj]
  intro e
  have b : (↑(1 / (n : ℝ)) : UnitAddCircle) = 0 := by
    rw [show 1 / (n : ℝ) = halfGap n - -halfGap n by unfold halfGap; ring,
      AddCircle.coe_sub, e, sub_self]
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have c : 1 / (n : ℝ) ∈ Set.Ico 0 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have d := (AddCircle.coe_eq_zero_iff_of_mem_Ico c).mp b
  exact (by positivity : 0 < 1 / (n : ℝ)).ne' d
end
end DeepThought.SampleClock
