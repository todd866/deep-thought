import Init

namespace DeepThought.ObserverInterview

-- false records an observed nonresponse to an offered threshold.
def reply (x t : Nat) : Bool := decide (t ≤ x)

theorem adjacent (x : Nat) (ts : List Nat) :
    ts.map (reply x) = ts.map (reply (x+1)) ↔ x+1 ∉ ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.cons.injEq, ih, List.mem_cons, not_or]
    have eq : reply x t = reply (x+1) t ↔ x+1 ≠ t := by
      unfold reply
      simp only [decide_eq_decide]
      omega
    rw [eq]

def search (ask : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => lo
  | n+1, lo =>
    let mid := lo + 2^n
    search ask n (if ask mid then mid else lo)

theorem identify (x n lo : Nat) (lower : lo ≤ x) (upper : x < lo + 2^n) :
    search (reply x) n lo = x := by
  induction n generalizing lo with
  | zero => simp [search]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at upper
    simp only [search, reply, decide_eq_true_eq]
    split <;> apply ih <;> omega

-- A one-use channel first shows a context, then takes one action.
def answer (context action hidden : Bool) : Option Bool :=
  if context == action then some hidden else none

theorem adaptive (context hidden : Bool) :
    answer context context hidden = some hidden := by simp [answer]

theorem fixedCollision (action : Bool) :
    answer (!action) action true = answer (!action) action false := by
  cases action <;> decide

end DeepThought.ObserverInterview
