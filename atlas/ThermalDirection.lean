import DirectionOdds
import LoopPreference
import BiasPower
namespace DeepThought.ThermalDirection
open DeepThought.CircularOrder Interleaving LoopPreference DirectionOdds
noncomputable section

-- Opposite endpoint spins, with both choices of the starting spin summed.
def twist (q : Nat) (x : List Bool) :=
  paths q x true false + paths q x false true

def mass (q k h : Nat) : ℚ :=
  ((q:ℚ)+2)^k + if h % 2 = 0 then (q:ℚ)^k else -(q:ℚ)^k

theorem together (q : Nat) (x : List Bool) :
    twist q x + loop q x = 2*(q+2)^x.length := by
  unfold twist loop
  have := openChain q x
  omega

theorem local_equality (q : Nat) (x y : List Bool) :
    twist q (x ++ false::y) + twist q (x ++ true::y) =
      loop q (x ++ false::y) + loop q (x ++ true::y) := by
  have a := together q (x ++ false::y)
  have b := together q (x ++ true::y)
  simp only [List.length_append,List.length_cons] at a b
  have c := hidden q x y
  omega

theorem parity_count (x : List Bool) : parity x = true ↔ x.count true % 2 = 1 := by
  induction x with
  | nil => decide
  | cons a x ih =>
    cases a <;> cases p : parity x <;> simp [parity,p] at * <;> omega

theorem weight_formula (q : Nat) (x : List Bool) :
    (twist q x : ℚ) = mass q x.length ((frame x).count true) := by
  have a : (twist q x : ℚ) + loop q x = 2*((q:ℚ)+2)^x.length := by
    exact_mod_cast together q x
  have p := partition q x
  have e := parity_count x
  rw [mass,frame,List.count_cons,List.count_reverse]
  cases h : parity x
  · rw [h] at p e
    simp at p e
    have b : (loop q x : ℚ) = ((q:ℚ)+2)^x.length + (q:ℚ)^x.length := by exact_mod_cast p
    simp [show (x.count true + 1)%2 ≠ 0 by omega]
    linarith
  · rw [h] at p e
    simp at p e
    have b : (loop q x : ℚ) + (q:ℚ)^x.length = ((q:ℚ)+2)^x.length := by exact_mod_cast p
    simp [show (x.count true + 1)%2 = 0 by omega]
    linarith

def wins (q k : Nat) (x : List Bool) :=
  score (mass q k) (mask (plan x)).reverse ≤ score (mass q k) (mask (plan x))

theorem contest (q k : Nat) (x : List Bool) (hk : k%2 = 0) (l : x.length = k)
    (p : (frame x).count true % 2 = 0) :
    wins q k x ↔ ((k:ℚ)+1)*((q:ℚ)+2)^k ≤
      2*((frame x).count true:ℚ)*((q:ℚ)+2)^k + ((k:ℚ)+1)*(q:ℚ)^k := by
  have len : (frame x).length = k+1 := by simp [frame,l]
  have mixed : false ∈ frame x := by
    by_contra hn
    have e : (frame x).count true = (frame x).length := by
      apply List.count_eq_length.mpr
      intro b hb
      cases b
      · exact (hn hb).elim
      · rfl
    omega
  obtain ⟨a,b⟩ := counts x mixed
  have c := total x mixed
  rw [a,b,l] at c
  have e : ((frame x).count false:ℚ) = (k:ℚ)+1 - (frame x).count true := by
    have r : ((frame x).count true:ℚ) + (frame x).count false = (k:ℚ)+1 := by exact_mod_cast c
    linarith
  rw [wins,likelihood,likelihood,a,b]
  simp only [mass,p,show (frame x).count false % 2 ≠ 0 by omega,ite_true,ite_false,e]
  constructor <;> intro t <;> linarith

def allWins (q k : Nat) := ∀ x : List Bool, x.length = k →
  (frame x).count true % 2 = 0 → wins q k x

theorem threshold (q k : Nat) (hk : k%2 = 0) (pos : 0 < k) :
    allWins q k ↔ ((k:ℚ)-3)*((q:ℚ)+2)^k ≤ ((k:ℚ)+1)*(q:ℚ)^k := by
  constructor
  · intro h
    let x := true :: List.replicate (k-1) false
    have l : x.length = k := by simp [x]; omega
    have p : (frame x).count true = 2 := by simp [frame,x]; exact List.count_eq_zero_of_not_mem (by simp)
    have e := (contest q k x hk l (by rw [p])).mp (h x l (by rw [p]))
    rw [p] at e
    norm_num at e
    linarith
  · intro h x l p
    apply (contest q k x hk l p).mpr
    have low : 0 < (frame x).count true := by simp [frame]
    have h2 : (2:ℚ) ≤ (frame x).count true := by
      exact_mod_cast (show 2 ≤ (frame x).count true by omega)
    have b := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ((q:ℚ)+2)^k by positivity)
    linarith

theorem exact_weight (q k : Nat) (hk : k%2 = 0) (pos : 0 < k) :
    allWins q k ↔ k*(k-1) ≤ 2*(q+1) := by
  rw [threshold q k hk pos,BiasPower.criterion,BiasPower.sharp q k hk pos]

end
end DeepThought.ThermalDirection
