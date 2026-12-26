import Mathlib
import LoopPreference
namespace DeepThought.LoopRefresh
open LoopPreference Finset
def sign (x : Bool) : ℚ := if x then -1 else 1

def edge (r : ℚ) (x a b : Bool) := 1 + r * sign (x ^^ a ^^ b)

theorem normal (r : ℚ) (a b : Bool) :
    edge r false a b + edge r true a b = 2 := by
  cases a <;> cases b <;> simp [edge,sign] <;> ring

theorem gauge (r : ℚ) (x a b : Bool) :
    edge r (!x) (!a) b = edge r x a b ∧ edge r (!x) a (!b) = edge r x a b := by
  cases a <;> cases b <;> cases x <;> exact ⟨rfl,rfl⟩

def rate (r : ℚ) (seen : List Nat) (i : Nat) := if i ∈ seen then r else 0

def joint (r : ℚ) (seen : List Nat) (s x : Nat → Bool) (n : Nat) :=
  ∏ i ∈ range n, edge (rate r seen i) (x i) (s i) (s (i+1))

theorem initial (r : ℚ) (s x : Nat → Bool) (n : Nat) : joint r [] s x n = 1 := by
  simp [joint,edge,rate]

-- Density after summing the old bit out, then drawing the new one from its endpoints.
theorem redraw (r : ℚ) (seen : List Nat) (s x : Nat → Bool) (n i : Nat) (hi : i < n) :
    joint r (i::seen) s x n =
      (joint r seen s (Function.update x i false) n +
       joint r seen s (Function.update x i true) n) / 2 * edge r (x i) (s i) (s (i+1)) := by
  let rest := ∏ j ∈ (range n).erase i, edge (rate r seen j) (x j) (s j) (s (j+1))
  have split (l : List Nat) (y : Nat → Bool)
      (eq : ∀ j, j ≠ i → rate r l j = rate r seen j ∧ y j = x j) :
      joint r l s y n = rest * edge (rate r l i) (y i) (s i) (s (i+1)) := by
    unfold joint
    rw [← prod_erase_mul _ _ (mem_range.mpr hi)]
    congr 1
    apply prod_congr rfl
    intro j hj
    obtain ⟨a,b⟩ := eq j (mem_erase.mp hj).1
    rw [a,b]
  rw [split (i::seen) x (by intro j ne; simp [rate,ne]),
      split seen (Function.update x i false) (by intro j ne; simp [ne]),
      split seen (Function.update x i true) (by intro j ne; simp [ne]),
      Function.update_self,Function.update_self,← mul_add,normal]
  rw [show rate r (i::seen) i = r by simp [rate]]
  ring

-- Average over free internal phases with both ends fixed.
def walk (r : ℚ) (seen : List Nat) : Nat → List Bool → Bool → Bool → ℚ
  | _, [], a, b => if a = b then 2 else 0
  | i, x::xs, a, b =>
    (edge (rate r seen i) x a false * walk r seen (i+1) xs false b +
     edge (rate r seen i) x a true * walk r seen (i+1) xs true b) / 2

def amp (r : ℚ) (seen : List Nat) : Nat → Nat → ℚ
  | _, 0 => 1
  | i, k+1 => rate r seen i * amp r seen (i+1) k

theorem integrate (r : ℚ) (seen : List Nat) (i : Nat) (xs : List Bool) (a b : Bool) :
    walk r seen i xs a b = 1 + amp r seen i xs.length * sign (parity xs ^^ a ^^ b) := by
  induction xs generalizing i a with
  | nil => cases a <;> cases b <;> norm_num [walk,parity,amp,sign]
  | cons x xs ih =>
    rw [walk,ih,ih,List.length_cons,amp,parity]
    cases x <;> cases a <;> cases b <;> cases parity xs <;> norm_num [edge,sign] <;> ring

theorem coverage (r : ℚ) (seen : List Nat) (i n : Nat) :
    amp r seen i n = if ∀ j ∈ Finset.Ico i (i+n), j ∈ seen then r^n else 0 := by
  induction n generalizing i with
  | zero => simp [amp]
  | succ n ih =>
    have c : (∀ j ∈ Finset.Ico i (i+(n+1)), j ∈ seen) ↔
        i ∈ seen ∧ ∀ j ∈ Finset.Ico (i+1) (i+1+n), j ∈ seen := by
      simp only [Finset.mem_Ico]
      constructor
      · intro h
        exact ⟨h i (by omega),fun j hj => h j (by omega)⟩
      · rintro ⟨a,b⟩ j hj
        by_cases h : j = i
        · exact h.symm ▸ a
        · exact b j (by omega)
    rw [amp,ih,rate,if_congr c rfl rfl,pow_succ']
    split_ifs <;> simp_all

def visible (r : ℚ) (seen : List Nat) (xs : List Bool) :=
  (walk r seen 0 xs false false + walk r seen 0 xs true true) / 2

theorem closed (r : ℚ) (seen : List Nat) (xs : List Bool) :
    visible r seen xs = 1 + amp r seen 0 xs.length * sign (parity xs) := by
  rw [visible,integrate,integrate]
  cases parity xs <;> norm_num [sign]

theorem untouched (r : ℚ) (seen : List Nat) (xs : List Bool)
    (j : Nat) (lt : j < xs.length) (absent : j ∉ seen) :
    visible r seen xs = 1 := by
  have a : ¬ ∀ i ∈ Finset.Ico 0 (0+xs.length), i ∈ seen :=
    fun h => absent (h j (by simp [lt]))
  rw [closed,coverage,ite_eq_right a]
  ring

theorem deletion (r : ℚ) (seen : List Nat) (x y : List Bool) :
    visible r seen (x ++ false::y) + visible r seen (x ++ true::y) = 2 := by
  rw [closed,closed,join,join,parity,parity]
  simp only [List.length_append,List.length_cons]
  cases parity x <;> cases parity y <;> norm_num [sign] <;> ring

theorem shared (r : ℚ) (seen : List Nat) (x y : List Bool)
    (full : ∀ i < x.length+y.length, i ∈ seen) :
    visible r seen (x++y) =
      if parity x = parity y then 1+r^(x.length+y.length) else 1-r^(x.length+y.length) := by
  have h : ∀ i ∈ Finset.Ico 0 (0+(x.length+y.length)), i ∈ seen := by
    intro i hi
    exact full i (by simpa using hi)
  rw [closed,List.length_append,coverage,ite_eq_left h,join]
  cases parity x <;> cases parity y <;> norm_num [sign] <;> ring

-- Cutting the cycle into two paths, without selecting either endpoint.
theorem split_path (r : ℚ) (seen : List Nat) (i : Nat) (x y : List Bool) (a b : Bool) :
    walk r seen i (x++y) a b =
      (walk r seen i x a false * walk r seen (i+x.length) y false b +
       walk r seen i x a true * walk r seen (i+x.length) y true b) / 2 := by
  induction x generalizing i a with
  | nil => cases a <;> simp [walk]
  | cons u x ih =>
    rw [List.cons_append,walk,ih,ih,walk,walk,List.length_cons,
      show i+(x.length+1) = i+1+x.length by omega]
    ring

-- A redraw obeys detailed balance for the stipulated edge law.
theorem balance (r : ℚ) (x y a b : Bool) :
    edge r x a b * (edge r y a b / 2) = edge r y a b * (edge r x a b / 2) := by ring

end DeepThought.LoopRefresh
