import Init

namespace DeepThought.MetaLoop

inductive Branch where | left | centre | right
deriving DecidableEq
open Branch

def A : Branch → Branch
  | left => centre
  | centre => left
  | right => right

def B : Branch → Branch
  | left => left
  | centre => right
  | right => centre

def forward (q : Branch) := B (A (B (A q)))
def backward (q : Branch) := A (B (A (B q)))
def cancel (q : Branch) := B (B (A (A q)))

theorem inverse (q : Branch) :
    A (A q) = q ∧ B (B q) = q ∧ backward (forward q) = q ∧
      forward (backward q) = q ∧ cancel q = q := by
  cases q <;> decide

/-- Parallel transport in a fibre over one unchanged public record. -/
def silent {R : Type} (f : Branch → Branch) (p : R × Branch) := (p.1,f p.2)

theorem silentPath {R : Type} (p : R × Branch) (fs : List (Branch → Branch)) :
    (fs.foldl (fun x f => silent f x) p).1 = p.1 := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => exact ih (silent f p)

/-- A blank target is centre. Nonblank targets are permuted, never erased. -/
def probe (q r : Branch) : Branch × Branch :=
  (q, match q with | left => A r | centre => r | right => B r)

theorem reuse (q r : Branch) :
    (probe q centre) = (q,q) ∧ (probe q r).1 = q ∧
      probe (probe q r).1 (probe q r).2 = (q,r) := by
  cases q <;> cases r <;> decide

theorem contrast :
    (probe (forward centre) centre).2 = right ∧
    (probe (backward centre) centre).2 = left ∧
    (probe (cancel centre) centre).2 = centre := by decide

/-- Reliable overwriting into a fixed branch must leave the old branch
distinguishable in the remaining degrees of freedom. -/
theorem overwrite {H : Type} (f : Branch → Branch × H)
    (recover : ∀ x y, f x = f y → x = y)
    (fixed : ∀ x y, (f x).1 = (f y).1) (x y : Branch) :
    (f x).2 = (f y).2 → x = y :=
  fun e => recover x y (Prod.ext (fixed x y) e)

end DeepThought.MetaLoop
