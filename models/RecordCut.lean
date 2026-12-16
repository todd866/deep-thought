import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! One registered bit from countably many real carriers. The source
update and the public answer are specified separately. -/
namespace DeepThought.RecordCut
open Function
noncomputable section

abbrev Carriers := ℕ → ℝ

structure Question where
  site : ℕ
  level : ℝ

inductive Mode where
  | retain
  | erase
  deriving DecidableEq

def answer (q : Question) (x : Carriers) : Bool := decide (q.level ≤ x q.site)

def canonical (q : Question) (b : Bool) := if b then q.level + 1 else q.level - 1

def after (m : Mode) (q : Question) (x : Carriers) : Carriers :=
  match m with
  | .retain => x
  | .erase => update x q.site (canonical q (answer q x))

theorem yes (q : Question) (x : Carriers) : answer q x = true ↔ q.level ≤ x q.site :=
  decide_eq_true_iff

theorem no (q : Question) (x : Carriers) : answer q x = false ↔ x q.site < q.level := by
  simp [answer]

theorem untouched (m : Mode) (q : Question) (x : Carriers) (i : ℕ) (ne : i ≠ q.site) :
    after m q x i = x i := by
  cases m <;> simp [after,ne]

theorem stable (m : Mode) (q : Question) (x : Carriers) :
    answer q (after m q x) = answer q x := by
  cases m with
  | retain => rfl
  | erase =>
    cases h : answer q x
    · apply (no _ _).mpr
      simp [after,h,canonical]
    · apply (yes _ _).mpr
      simp [after,h,canonical]

theorem merge (q : Question) (x y : Carriers) :
    after .erase q x = after .erase q y ↔
      answer q x = answer q y ∧ ∀ i, i ≠ q.site → x i = y i := by
  constructor
  · intro h
    refine ⟨(stable .erase q x).symm.trans ((congrArg (answer q) h).trans (stable .erase q y)),?_⟩
    intro i ne
    simpa only [untouched _ _ _ i ne] using congrFun h i
  · rintro ⟨bit,rest⟩
    funext i
    by_cases e : i = q.site
    · simp [after,e,bit]
    · rw [untouched _ _ _ _ e,untouched _ _ _ _ e,rest _ e]

/-- A new threshold separates any two differing values of a retained carrier. -/
theorem probe (x y : Carriers) (i : ℕ) (h : x i < y i) :
    let q : Question := ⟨i,(x i+y i)/2⟩
    answer q x = false ∧ answer q y = true := by
  simp only [no,yes]
  constructor <;> linarith

theorem separates (x y : Carriers) : (∀ q, answer q x = answer q y) ↔ x = y := by
  refine ⟨fun h => ?_,fun e => by rw [e]; exact fun _ => rfl⟩
  funext i
  rcases lt_trichotomy (x i) (y i) with l | e | g
  · obtain ⟨a,b⟩ := probe x y i l
    exact False.elim (Bool.false_ne_true (a.symm.trans ((h _).trans b)))
  · exact e
  · obtain ⟨a,b⟩ := probe y x i g
    exact False.elim (Bool.false_ne_true (a.symm.trans ((h _).symm.trans b)))

/-- One threshold gives identical first answers. After erase no future
question can distinguish the two starts, while retention takes one. -/
theorem intervention (q : Question) (x y : Carriers) (bit : answer q x = answer q y)
    (rest : ∀ i, i ≠ q.site → x i = y i) (changed : x q.site < y q.site) :
    (∀ read : Carriers → Bool, read (after .erase q x) = read (after .erase q y)) ∧
    ∃ r, answer r (after .retain q x) = false ∧ answer r (after .retain q y) = true := by
  exact ⟨fun read => congrArg read ((merge q x y).mpr ⟨bit,rest⟩),
    ⟨⟨q.site,_⟩,probe x y q.site changed⟩⟩

end
end DeepThought.RecordCut
