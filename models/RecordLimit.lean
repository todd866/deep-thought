import RecordWindow
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Real.Lemmas

/-! Distinguish "at every finite stage" from "after taking all stages
together". The two registration laws give different answers. -/
namespace DeepThought.RecordLimit
open Function RecordCut RecordWindow
noncomputable section

def history (m : Mode) (p : Plan) (x : Carriers) (n : ℕ) := (play m p x n).1

theorem unchanged (p : Plan) (x : Carriers) (n : ℕ) : (play .retain p x n).2 = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def schedule (f : ℕ → ℕ × ℚ) : Plan :=
  fun log => ⟨(f log.length).1, (f log.length).2⟩

theorem sample (f : ℕ → ℕ × ℚ) (x : Carriers) (n : ℕ) :
    history .retain (schedule f) x (n+1) =
      answer ⟨(f n).1,(f n).2⟩ x :: history .retain (schedule f) x n := by
  rw [history,play]
  simp only [schedule,RecordWindow.length,unchanged,history]

theorem distinguish (f : ℕ → ℕ × ℚ) (full : Surjective f) (x y : Carriers)
    (h : history .retain (schedule f) x = history .retain (schedule f) y)
    (i : ℕ) : ¬ x i < y i := by
  intro lt
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn lt
  obtain ⟨n,en⟩ := full (i,r)
  have eq := congrFun h (n+1)
  rw [sample,sample,en,List.cons.injEq] at eq
  exact Bool.false_ne_true (((no ⟨i,r⟩ x).mpr lo).symm.trans
    (eq.1.trans ((yes ⟨i,r⟩ y).mpr hi.le)))

theorem recover : ∃ p : Plan, Injective (history .retain p) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × ℚ)
  refine ⟨schedule f,fun x y h => ?_⟩
  funext i
  exact le_antisymm (le_of_not_gt (distinguish f hf y x h.symm i))
    (le_of_not_gt (distinguish f hf x y h i))

theorem forever (p : Plan) (x y : Carriers)
    (bit : answer (p []) x = answer (p []) y)
    (rest : ∀ i, i ≠ (p []).site → x i = y i) :
    history .erase p x = history .erase p y := by
  have h (n : ℕ) : play .erase p x (n+1) = play .erase p y (n+1) := by
    induction n with
    | zero =>
      have e := (merge _ _ _).mpr ⟨bit,rest⟩
      simp only [play,bit,e]
    | succ n ih => rw [play,ih]; rfl
  funext n
  cases n with
  | zero => rfl
  | succ n => exact congrArg Prod.fst (h n)

theorem lost (p : Plan) : ¬ Injective (history .erase p) := by
  let q := p []
  let x : Carriers := fun _ => q.level + 1
  let y := update x q.site (q.level + 2)
  have bit : answer q x = answer q y := by
    rw [(yes q x).mpr (by simp [x]), (yes q y).mpr (by simp [y])]
  have rest : ∀ i, i ≠ q.site → x i = y i := fun i e => (update_of_ne e _ _).symm
  intro injective
  have absurd := congrFun (injective (forever p x y bit rest)) q.site
  simp [y,x] at absurd

theorem boundary (q : Question) : ¬ Continuous (answer q) := by
  intro h
  let x : Carriers := fun _ => q.level - 1
  let y : Carriers := fun _ => q.level + 1
  have eq := isPreconnected_univ.constant h.continuousOn (Set.mem_univ x) (Set.mem_univ y)
  rw [(no q x).mpr (by simp [x]),(yes q y).mpr (by simp [y])] at eq
  contradiction

end
end DeepThought.RecordLimit
