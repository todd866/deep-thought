import Selection
open DeepThought.Selection

/- The two classified states exchange labels. The failed state stays failed. -/
namespace SelectionTests

def output : Option Bool → Option (Label Unit)
  | none => none
  | some b => some (fun _ => b)

def act (m : Label Unit) (x : Option Bool) : Option Bool := x.map (fun b => m () ^^ b)

theorem paired (m : Label Unit) : Equivariant output m (act m) := by
  intro s l
  cases s with
  | none => simp [output, act]
  | some b =>
    simp only [act, output, Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      funext i
      cases i
      rfl
    · intro h
      funext i
      have p := congrFun h i
      cases i
      simpa [rephase] using p

def states : List (Option Bool) := [none, some false, some true]

theorem balanced (a b : Label Unit) [DecidableEq (Label Unit)] :
    states.countP (successful output a) = states.countP (successful output b) := by
  apply all_counts_equal
  intro m
  refine ⟨act m, ?_, paired m⟩
  unfold states
  cases h : m ()
  · simp [act, h]
  · simp [act, h, List.Perm.swap]

#print axioms DeepThought.Selection.counts_given_trace
#print axioms DeepThought.Selection.indistinguishable
#print axioms balanced
end SelectionTests
