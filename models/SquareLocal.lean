import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Uniform magic square game. Each hidden state includes any private
random tapes. A player receives only their own question. -/
namespace DeepThought.SquareLocal
open Finset
abbrev Index := Fin 3
abbrev Bit := ZMod 2
abbrev Cell := Index × Index
abbrev Table := Index → Index → Bit

structure Plan where
  alice : Table
  bob : Table
  rows : ∀ i, ∑ j, alice i j = 0
  cols : ∀ j, ∑ i, bob j i = 1

/-- Bit one denotes a minus sign. Bob's outer index is a column. -/
def wins (p : Plan) := univ.filter (fun c : Cell => p.alice c.1 c.2 = p.bob c.2 c.1)

theorem obstruction (p : Plan) : ¬ ∀ i j, p.alice i j = p.bob j i := by
  intro e
  have h : (0 : Bit) = 1 := calc
    0 = ∑ i, ∑ j, p.alice i j := by simp [p.rows]
    _ = ∑ j, ∑ i, p.bob j i := by simp_rw [e]; exact sum_comm
    _ = 1 := by simp only [p.cols,sum_const,card_univ,Fintype.card_fin]; decide
  exact zero_ne_one h

theorem ceiling (p : Plan) : (wins p).card ≤ 8 := by
  have strict : wins p ⊂ (univ : Finset Cell) := by
    refine ⟨subset_univ _,fun sub => obstruction p (fun i j => ?_)⟩
    exact (mem_filter.mp (sub (mem_univ (i,j)))).2
  have h := card_lt_card strict
  have h9 : (wins p).card < 9 := by simpa [Cell,Index] using h
  exact Nat.le_of_lt_succ h9

def optimum : Plan where
  alice i j := if i = 0 ∧ j ≠ 2 then 1 else 0
  bob _ i := if i = 0 then 1 else 0
  rows := by decide
  cols := by decide

theorem attained : (wins optimum).card = 8 := by decide

/-- H may include arbitrarily many classical modes and reversible
histories. The same ensemble must be used for all nine questions. -/
theorem shared {H : Type*} (p : H → Plan) (mean : (H → ℝ) → ℝ)
    (mono : Monotone mean) (const : ∀ a, mean (fun _ => a) = a) :
    mean (fun h => ((wins (p h)).card : ℝ) / 9) ≤ 8 / 9 := by
  apply le_trans (b := mean (fun _ => 8/9)) _ (const _).le
  apply mono
  intro h
  have b : ((wins (p h)).card : ℝ) ≤ 8 := by exact_mod_cast ceiling (p h)
  change ((wins (p h)).card : ℝ) / 9 ≤ 8 / 9
  linarith

end DeepThought.SquareLocal
