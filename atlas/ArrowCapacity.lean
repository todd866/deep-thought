import Mathlib
namespace DeepThought.ArrowCapacity

def marker : List Nat := [1,1,0,1,0]
def route (a b c : Bool) : List Nat :=
  (if a then [1,0] else []) ++ (if b then [0] else []) ++
    [0,1,1] ++ (if c then [1] else []) ++ [0,1,0]

def clips (w : List Nat) : List (List Nat) :=
  (List.range w.length).map fun i => ((marker ++ w).drop i).take 6

def choices := [false,true]
def words := choices.flatMap fun a => choices.flatMap fun b =>
  choices.map fun c => route a b c

theorem distinctChoices : words.length = 8 ∧ words.Nodup := by decide

theorem firstReturn : ∀ a b c : Bool,
    let w := route a b c
    (marker ++ w).drop w.length = marker ∧
    ((clips w).map (fun e => e.drop 1)).dropLast.contains marker = false := by
  decide

def edges := (words.flatMap clips).eraseDups

set_option maxHeartbeats 2000000 in
theorem perfect : edges.length = 18 ∧
    edges.all (fun e => !(edges.contains e.reverse)) = true := by decide

def mass (x : ℝ) := x^6 * (1+x)^2 * (1+x^2)

theorem expansion (x : ℝ) :
    mass x = x^6 + 2*x^7 + 2*x^8 + 2*x^9 + x^10 := by
  unfold mass
  ring

theorem bracket : ∃ x : ℝ, x ∈ Set.Icc (76603149/100000000 : ℝ)
    (76603150/100000000 : ℝ) ∧ mass x = 1 := by
  apply intermediate_value_Icc (by norm_num) (show Continuous mass by
    unfold mass
    fun_prop).continuousOn
  norm_num [Set.mem_Icc, mass]

theorem sparseGap (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 77/100)
    (n : ℕ) (hn : 6 ≤ n) : x^n < 1/3 := by
  calc
    x^n ≤ x^6 := pow_le_pow_of_le_one hx (by linarith) hn
    _ ≤ (77/100 : ℝ)^6 := pow_le_pow_left₀ hx hu _
    _ < 1/3 := by norm_num
end DeepThought.ArrowCapacity
