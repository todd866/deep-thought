import Mathlib
namespace DeepThought.ShearHistory
noncomputable section

abbrev Point := ℝ × ℝ × ℝ
inductive Pulse where
  | X (a : ℝ)
  | Y (b : ℝ)
  | Z (c : ℝ)
open Pulse

def move (p : Point) : Pulse → Point
  | X a => (p.1 + a*p.2.1,p.2)
  | Y b => (p.1,p.2.1+b*p.2.2,p.2.2)
  | Z c => (p.1,p.2.1,p.2.2+c)

def back : Pulse → Pulse
  | X a => X (-a)
  | Y b => Y (-b)
  | Z c => Z (-c)

def run (w : List Pulse) (p : Point) := w.foldl move p
def undo (w : List Pulse) := w.reverse.map back

theorem reverse (w : List Pulse) (p : Point) : run (undo w) (run w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have k := ih (move p a)
    unfold run undo at *
    simp only [List.reverse_cons,List.map_append,List.foldl_append,List.foldl_cons,k]
    cases a <;> simp [back,move]

def loop (a b : ℝ) := [X a,Y b,X (-a),Y (-b)]
def word (a b c : ℝ) := [Z c] ++ loop a b ++ [Z (-c)] ++ undo (loop a b)

theorem shift (a b c : ℝ) (p : Point) :
    run (word a b c) p = (p.1-a*b*c,p.2) := by
  simp [word,loop,undo,run,move,back]
  <;> ring

/-- First and ordered second integrals of the pulse path in arbitrary
linear projections. For one straight pulse the diagonal term is half. -/
def project (q : Point) : Pulse → ℝ
  | X a => q.1*a
  | Y b => q.2.1*b
  | Z c => q.2.2*c

def level1 (q : Point) (w : List Pulse) := (w.map (project q)).sum

def level2 (q r : Point) : List Pulse → ℝ
  | [] => 0
  | h :: w => project q h * (project r h/2 + level1 r w) + level2 q r w

theorem silent (a b c : ℝ) (q r : Point) :
    level1 q (word a b c) = 0 ∧ level2 q r (word a b c) = 0 := by
  simp [word,loop,undo,back,level2,level1,project]
  constructor <;> ring

theorem pairControls (a b c : ℝ) (p : Point) :
    run (word 0 b c) p = p ∧ run (word a 0 c) p = p ∧ run (word a b 0) p = p := by
  simp [shift]

theorem flip (a b c : ℝ) (p : Point) :
    (run (word a b c) p).1 + (run (word a b (-c)) p).1 = 2*p.1 := by
  rw [shift,shift]; dsimp; ring

theorem scale (a b c k : ℝ) (p : Point) :
    (run (word (k*a) (k*b) (k*c)) p).1 - p.1 =
      k^3*((run (word a b c) p).1 - p.1) := by
  rw [shift,shift]; dsimp; ring

theorem noSecondOrder (a b c : ℝ) (nz : a*b*c ≠ 0) (p : Point) :
    ¬ ∃ f : (Point → ℝ) → (Point → Point → ℝ) → ℝ,
      ∀ w, f (fun q => level1 q w) (fun q r => level2 q r w) = (run w p).1 := by
  rintro ⟨f,h⟩
  have eq (u : ℝ) : f (fun _ => 0) (fun _ _ => 0) = p.1-a*b*u := by
    have v := h (word a b u)
    simp only [shift,fun q => (silent a b u q q).1,fun q r => (silent a b u q r).2] at v
    exact v
  exact nz (by linarith [eq c,eq 0])
end
end DeepThought.ShearHistory
