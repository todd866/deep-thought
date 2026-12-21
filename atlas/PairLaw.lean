import Excursion
namespace DeepThought.PairLaw
open AnalogProgram Excursion

/-- Integer primitives. False is protected, true is vulnerable. -/
def level (b : Bool) (n : ℕ) : ℕ :=
  (if b then [3,2,1,0,1,2,1,2,2,1,1,2,1,2,2]
        else [2,1,0,0,1,0,1,1,2,2,1,0,1,0,1])[n%15]?.getD 0

def symbol (b : Bool) (n : ℕ) : ℤ := (level b (n+1) : ℤ) - level b n

def pairs (b : Bool) (d : ℕ) :=
  (List.range 15).map (fun n => (symbol b n,symbol b (n+d)))

def lexLE (a b : ℤ × ℤ) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
instance : DecidableRel lexLE := fun a b => by unfold lexLE; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem twoTime (d : Fin 15) :
    (pairs false d.val).insertionSort lexLE = (pairs true d.val).insertionSort lexLE := by
  revert d
  decide +kernel

theorem samePairs (d : Fin 15) : (pairs false d.val).Perm (pairs true d.val) := by
  have a := List.perm_insertionSort lexLE (pairs false d.val)
  rw [twoTime] at a
  exact a.symm.trans (List.perm_insertionSort lexLE _)

def triples (b : Bool) :=
  ((List.range 15).filter fun n =>
    symbol b n == -1 && symbol b (n+1) == -1 && symbol b (n+2) == -1).length

theorem threeTime : triples false = 0 ∧ triples true = 1 := by decide +kernel

theorem rangeSmall (n : ℕ) : level false n ≤ 2 := by
  have h : ∀ i : Fin 15, level false i.val ≤ 2 := by decide
  simpa [level] using h ⟨n%15, Nat.mod_lt n (by decide)⟩


inductive Test where
  | no | yes
  | ask (time : ℕ) (neg zero pos : Test)
open Test

def classify (w : ℕ → ℤ) : Test → Bool
  | no => false
  | yes => true
  | ask t a b c => if w t < 0 then classify w a else
      if w t = 0 then classify w b else classify w c

def feasible (start budget : ℕ) : Test → Bool
  | no | yes => true
  | ask t a b c => start ≤ t && t < 15 && 0 < budget &&
      feasible (t+1) (budget-1) a && feasible (t+1) (budget-1) b &&
      feasible (t+1) (budget-1) c

def probe := ask 0
  (ask 1 (ask 2 yes no (ask 3 no no yes)) (ask 2 no no (ask 7 yes no no))
    (ask 2 no (ask 8 no yes yes) (ask 4 no no yes)))
  (ask 1 (ask 2 no yes no) no (ask 2 (ask 6 yes no yes) no no))
  (ask 1 (ask 5 (ask 6 yes no no) (ask 6 no no yes) yes)
    (ask 2 (ask 3 no yes no) no (ask 3 yes no no)) (ask 2 (ask 3 no no yes) no no))

theorem fourSamples : feasible 0 4 probe = true ∧
    ∀ b : Bool, ∀ s : Fin 15, classify (fun n => symbol b (s.val+n)) probe = b := by
  decide +kernel

noncomputable section
def source (b : Bool) (s n : ℕ) : ℝ := (level b (s+n) : ℝ) * (5/6)
def state (b : Bool) (s : ℕ) := path 3 (source b s)

theorem signal (b : Bool) (s n : ℕ) : state b s (n+1) =
    cell (state b s n) ((symbol b (s+n) : ℝ) * (5/6)) := by
  unfold state
  rw [path]
  unfold source symbol
  push_cast
  rw [Nat.add_assoc,sub_mul]

theorem survives (s n : ℕ) : 0 < state false s n := by
  apply (thresholdSq (5/3) (by norm_num)).mpr (by norm_num) (source false s) _ n
  intro k
  unfold source
  have a : (level false (s+k) : ℝ) ≤ 2 := by exact_mod_cast rangeSmall (s+k)
  constructor
  · positivity
  · linarith

theorem hit (x : ℝ) (h : 0 < x) :
    cell x (-5/6) ≤ 17/12 := by
  unfold cell clip f
  refine max_le (by norm_num) (le_trans (min_le_right _ _) ?_)
  linarith [mul_nonneg (sq_nonneg (x-3)) (show 0 ≤ x+6 by linarith)]

theorem descend (x : ℝ) (h : 0 < x) : cell x (-5/6) ≤ x - 3/4 := by
  unfold cell clip f
  refine max_le (by linarith) (le_trans (min_le_right _ _) ?_)
  linarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]

theorem burst (s : ℕ) : ∃ k : ℕ, k ≤ 14 ∧ symbol true (s+k) = -1 ∧
    symbol true (s+(k+1)) = -1 ∧ symbol true (s+(k+2)) = -1 := by
  let k := (15-s%15)%15
  have r : (s+k)%15 = 0 := by unfold k; omega
  refine ⟨k,by omega,?_⟩
  have a : (s+k+1)%15 = 1 := by omega
  have b : (s+k+2)%15 = 2 := by omega
  have c : (s+k+3)%15 = 3 := by omega
  simp [symbol,level,← Nat.add_assoc,r,a,b,c]

theorem fails (s : ℕ) : ∃ n ≤ 17, state true s n ≤ 0 := by
  obtain ⟨k,hk,a,b,c⟩ := burst s
  by_contra! pos
  have x := hit _ (pos k (by omega))
  have y := descend _ (pos (k+1) (by omega))
  have z := descend _ (pos (k+2) (by omega))
  have p := pos (k+3) (by omega)
  rw [signal, c] at p
  norm_num at p
  have e := signal true s k
  have g := signal true s (k+1)
  rw [a] at e
  rw [b] at g
  norm_num at e g
  linarith

end
end DeepThought.PairLaw
