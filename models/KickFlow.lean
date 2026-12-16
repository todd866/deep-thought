import ArraySampling
import Mathlib.Data.ZMod.Basic

/-! The quiet ring in additive coordinates, with its exact change of basis. -/
namespace DeepThought.KickFlow
open Function ArrayClock
variable {n : ℕ}

abbrev Bit := ZMod 2
abbrev Row (n : ℕ) := Fin n → Bit
abbrev Pair (n : ℕ) := Row n × Row n

def digit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

theorem plus (a b : Bool) : digit (a ^^ b) = digit a + digit b := by
  cases a <;> cases b <;> decide

theorem twice (x : Row n) : x + x = 0 := by
  have h : ∀ a : Bit, a + a = 0 := by decide
  funext i
  exact h _

def coords (n : ℕ) : State n ≃ Pair n where
  toFun x := (fun j => digit (x j 0), fun j => digit (x j 1))
  invFun y j := word (digit.symm (y.1 j)) (digit.symm (y.2 j))
  left_inv x := by
    apply same <;> intro j <;> simp [word]
  right_inv y := by
    ext j <;> simp [word]

def shift (d : Equiv.Perm (Fin n)) (x : Row n) : Row n := fun i => x (d.symm i)

theorem shift_add (d : Equiv.Perm (Fin n)) (x y : Row n) :
    shift d (x+y) = shift d x + shift d y := rfl

theorem onto (d : Equiv.Perm (Fin n)) : Surjective (shift d) := by
  intro y
  exact ⟨fun j => y (d j),funext fun j => congrArg y (d.apply_symm_apply j)⟩

def tick (d : Equiv.Perm (Fin n)) (s : Pair n) : Pair n := (s.2,shift d (s.1+s.2))
def run (d : Equiv.Perm (Fin n)) (t : ℕ) := (tick d)^[t]

theorem physical (d : Equiv.Perm (Fin n)) (t : ℕ) (x : State n) :
    coords n ((round d)^[t] x) = run d t (coords n x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', run,iterate_succ_apply',← run,← ih]
    refine Prod.ext rfl (funext fun j => ?_)
    exact plus _ _

theorem invertible (d : Equiv.Perm (Fin n)) (t : ℕ) : Bijective (run d t) := by
  have e : run d t = (coords n) ∘ (round d)^[t] ∘ (coords n).symm := by
    funext x
    simp only [comp_apply,physical,Equiv.apply_symm_apply]
  rw [e]
  exact (coords n).bijective.comp (((round d).bijective.iterate t).comp (coords n).symm.bijective)

theorem linear (d : Equiv.Perm (Fin n)) (t : ℕ) (x y : Pair n) :
    run d t (x+y) = run d t x + run d t y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run at *
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih]
    refine Prod.ext rfl ?_
    simp only [tick,Prod.fst_add,Prod.snd_add,shift_add]
    ac_rfl

theorem equivariant (d : Equiv.Perm (Fin n)) (t : ℕ) (x : Pair n) :
    run d t (shift d x.1, shift d x.2) =
      (shift d (run d t x).1,shift d (run d t x).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run at *
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    rfl

end DeepThought.KickFlow
