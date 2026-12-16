import RecordWindow
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-! Ordered changes between two registrations. A continuous shear feeds
one carrier into a fixed output port. The parameter labels progress along
an intervention. No physical clock or rate is assigned to it. -/
namespace DeepThought.RecordChange
open Function RecordCut RecordWindow
noncomputable section

def port : Question := ⟨0,0⟩

def move (j : ℕ) (s : ℝ) (x : Carriers) := update x 0 (x 0 + s * x (j+1))

theorem source (j : ℕ) (s : ℝ) (x : Carriers) : move j s x (j+1) = x (j+1) := by
  simp [move]

theorem score (j : ℕ) (s : ℝ) (x : Carriers) : move j s x 0 = x 0 + s * x (j+1) :=
  update_self _ _ _

theorem compose (j : ℕ) (s t : ℝ) (x : Carriers) :
    move j t (move j s x) = move j (s+t) x := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [score,score,source,score]
    ring
  · simp [move,h]

theorem start (j : ℕ) (x : Carriers) : move j 0 x = x := by simp [move]

theorem reverse (j : ℕ) (s : ℝ) (x : Carriers) : move j (-s) (move j s x) = x := by
  rw [compose,add_neg_cancel,start]

theorem jointly (j : ℕ) : Continuous (fun p : ℝ × Carriers => move j p.1 p.2) := by
  unfold move
  exact continuous_snd.update _ (by fun_prop)

def change (j : ℕ) (s : ℝ) : Carriers ≃ₜ Carriers where
  toFun := move j s
  invFun := move j (-s)
  left_inv := reverse j s
  right_inv x := by rw [compose,neg_add_cancel,start]
  continuous_toFun := (jointly j).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (jointly j).comp (continuous_const.prodMk continuous_id)

theorem no_smallest (j : ℕ) (x : Carriers) (active : x (j+1) ≠ 0) (a b : ℝ) (lt : a < b) :
    ∃ c, a < c ∧ c < b ∧ move j a x ≠ move j c x ∧ move j c x ≠ move j b x := by
  have inject : Injective (fun s => move j s x) := by
    intro s t h
    have e : move j s x 0 = move j t x 0 := congrFun h 0
    rw [score,score] at e
    exact mul_right_cancel₀ active (add_left_cancel e)
  obtain ⟨c,h,k⟩ := exists_between lt
  exact ⟨c,h,k,inject.ne h.ne,inject.ne k.ne⟩

/-- A single later port can be switched either way. All previous
questions, answers and all sufficiently low post-write carriers agree. -/
theorem pending (m : Mode) (p : Plan) (x : Carriers) (n floor : ℕ) :
    ∃ j ≥ floor, ∃ a b : Carriers,
      (play m p a n).1 = (play m p x n).1 ∧
      (play m p b n).1 = (play m p x n).1 ∧
      (∀ i ≤ j, (play m p a n).2 i = (play m p b n).2 i) ∧
      move j 1 (play m p a n).2 0 = -1 ∧ move j 1 (play m p b n).2 0 = 1 := by
  obtain ⟨k,h⟩ := limit m p x n
  let j := max floor k
  let u := (play m p x n).2 0
  let a := splice (j+1) x (fun _ => -1-u)
  let b := splice (j+1) x (fun _ => 1-u)
  refine ⟨j,le_max_left _ _,a,b,?_⟩
  unfold a b
  rw [h (j+1) (by unfold j; omega),h (j+1) (by unfold j; omega)]
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro i hi
    simp [splice,hi]
  · simp [score,splice,u]
  · simp [score,splice,u]

/-- Same start and finish, with a different intermediate verdict. -/
def detour (j : ℕ) (x : Carriers) (s : ℝ) := move j (4*s*(1-s)) x

theorem reconsider (j : ℕ) (x : Carriers) (a : 0 < x 0) (b : x 0 + x (j+1) < 0) :
    Continuous (detour j x) ∧ detour j x 0 = x ∧ detour j x 1 = x ∧
    answer port x = true ∧ answer port (detour j x (1/2)) = false := by
  refine ⟨(jointly j).comp ((show Continuous (fun s : ℝ => 4*s*(1-s)) by fun_prop).prodMk
    continuous_const),by simp [detour,start],by simp [detour,start],(yes _ _).mpr a.le,?_⟩
  apply (no _ _).mpr
  norm_num [detour,score,port]
  exact b

end
end DeepThought.RecordChange
