import GapPrediction
namespace DeepThought.GapArrow
open DeepThought.GapShift DeepThought.GapLaw DeepThought.GapPrediction
noncomputable section

def frame (z : R × R) (i : ℕ) : Bool × Bool :=
  let u := machine^[i+1] z
  (flag u.1,flag u.2)

theorem stored (z : R × R) : flag (machine z).1 = flag z.2 := by
  unfold flag
  change decide (stripe (pack (stripe z.2) z.1) = 3) = _
  rw [(readBack (stripe z.2) z.1).1]

theorem pair (z : R × R) (i : ℕ) :
    frame z i = (record z.2 i,record z.2 (i+1)) := by
  unfold frame
  dsimp only
  rw [← observed z i,← observed z (i+1),Function.iterate_succ_apply',stored]

-- A backwards playback passes the forward overlap test precisely when
-- each frame's first bit equals the NEXT frame's second bit.
def passes (z : R × R) (r : ℕ) :=
  ∀ i < 2*r, (frame z i).1 = (frame z (i+1)).2

theorem overlap (z : R × R) (i : ℕ) : (frame z i).2 = (frame z (i+1)).1 := by
  rw [pair,pair]

theorem periodTwo (z : R × R) (r : ℕ) : passes z r ↔
    ∀ i < 2*r, record z.2 i = record z.2 (i+2) := by
  simp only [passes,pair]

theorem sameParity (z : R × R) (r : ℕ) (h : passes z r)
    (i j : ℕ) (hi : i ≤ 2*r+1) (hj : j ≤ 2*r+1) (eq : i%2 = j%2) :
    record z.2 i = record z.2 j := by
  have red (k : ℕ) (hk : k ≤ 2*r+1) : record z.2 k = record z.2 (k%2) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases l : k < 2
      · rw [Nat.mod_eq_of_lt l]
      have p := (periodTwo z r).mp h (k-2) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at p
      rw [← p,ih (k-2) (by omega) (by omega),show (k-2)%2 = k%2 by omega]
  rw [red i hi,red j hj,eq]

theorem palindrome (z : R × R) (r : ℕ) (h : passes z r)
    (i : ℕ) (hi : i ≤ 2*r) : frame z i = frame z (2*r-i) := by
  rw [pair,pair]
  exact Prod.ext (sameParity z r h _ _ (by omega) (by omega) (by omega))
    (sameParity z r h _ _ (by omega) (by omega) (by omega))

def alternate (a b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => alternate a b n ++ [a,b]

theorem wordMass (a b : Bool) (n : ℕ) :
    mass (alternate a b n) = mass [] * (weight a * weight b)^n := by
  induction n with
  | zero => simp [alternate]
  | succ n ih =>
    rw [alternate,show [a,b] = [a] ++ [b] by rfl,← List.append_assoc,extension,extension,ih,pow_succ]
    ring

theorem tiedMass (n : ℕ) :
    mass (alternate false false n) + mass (alternate false true n) +
    mass (alternate true false n) + mass (alternate true true n) =
    mass [] * ((3/4:ℝ)^n + (1/4:ℝ)^n)^2 := by
  simp only [wordMass,weight,ite_true,Bool.false_eq_true,ite_false,mul_pow]
  ring

end
end DeepThought.GapArrow
