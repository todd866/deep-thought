import PackedPhase
namespace DeepThought.PhaseCommand
open PackedPhase TorusPatch CubeMap Metric
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩
abbrev Label := Fin 145

theorem gap : spaced orbit := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · rw [dist_comm]; exact forwardOrbit _ _ h
  · exact forwardOrbit _ _ h

theorem translate (i k : Label) : orbit (i+k) = orbit i + orbit k := by
  funext j
  simp only [orbit, Pi.add_apply, ← AddCircle.coe_add]
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨-(gen j * (((i.val+k.val)/145 : ℕ) : ℤ)), ?_⟩
  have a : (↑(i+k).val : ℝ) = i.val + (k.val:ℝ) - 145 * (((i.val+k.val)/145 : ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div (i.val+k.val) 145
  simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_mul,Int.cast_natCast,a]
  ring

def pulse (k : Label) (x : Space 6) := (system gap).F x + orbit k
def region (i : Label) := closedBall (orbit i) W

theorem advance {i k : Label} {x y : Space 6} (h : x ∈ region i)
    (e : dist (pulse k x) y ≤ 8) : y ∈ region (i+k) := by
  have a := (guards gap i).holds x h (y - orbit k) (by
    change dist ((system gap).F x) (y - orbit k) ≤ 8
    rw [← dist_add_right _ _ (orbit k),sub_add_cancel]; exact e)
  unfold region
  rw [translate,mem_closedBall,← dist_sub_right _ _ (orbit k),add_sub_cancel_right]
  exact a

inductive Run : Space 6 → List Label → Space 6 → Prop
| nil (x) : Run x [] x
| cons {x y z k ks} : dist (pulse k x) y ≤ 8 → Run y ks z → Run x (k::ks) z

theorem attainable (x : Space 6) (ks : List Label) : ∃ y, Run x ks y := by
  induction ks generalizing x with
  | nil => exact ⟨x,.nil _⟩
  | cons k ks ih =>
    obtain ⟨z,hz⟩ := ih (pulse k x)
    exact ⟨z,.cons (by simp) hz⟩

theorem distortion (k : Label) (x y : Space 6) :
    dist (pulse k x) (pulse k y) ≤ 18 * dist x y ∧
    dist x y ≤ 18 * dist (pulse k x) (pulse k y) := by
  unfold pulse
  rw [dist_add_right]
  exact ⟨(system gap).forward x y,(system gap).back x y⟩

theorem execute {x y ks} (r : Run x ks y) {i : Label} (h : x ∈ region i) :
    ∀ j, y ∈ region j ↔ j = i + ks.sum := by
  induction r generalizing i with
  | nil =>
    simp only [List.sum_nil,add_zero]
    intro j
    exact ⟨fun b => by_contra fun n => Set.disjoint_left.mp (PackedPhase.disjoint gap j i n) b h,
      fun eq => eq.symm ▸ h⟩
  | cons e _ ih => simpa [add_assoc] using ih (advance h e)

theorem fixedMeansIdentity {ks : List Label} {x y : Space 6} {i : Label}
    (r : Run x ks y) (h : x ∈ region i) (b : y ∈ region i)
    {u v : Space 6} {j : Label} (q : Run u ks v) (c : u ∈ region j) : v ∈ region j := by
  have t := (execute r h i).mp b
  have z : ks.sum = 0 := add_left_cancel (t.symm.trans (add_zero i).symm)
  exact (execute q c j).mpr (by rw [z, add_zero])

end
end DeepThought.PhaseCommand
