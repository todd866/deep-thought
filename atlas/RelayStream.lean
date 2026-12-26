import TritInduction
import MidpointClock
namespace DeepThought.RelayStream
open DeepThought.TritRelay DeepThought.TritInduction

-- Zero-based cell index. Launch from all ones.
def cell : ℕ → ℕ → T
  | _, 0 => 1
  | 0, t+1 => cell 0 t + 1
  | n+1, t+1 => next (wire (cell n t)) (cell (n+1) t)
termination_by _ t => t

def trace (n t : ℕ) : ℕ → List T
  | 0 => []
  | l+1 => cell n t :: trace n (t+1) l

theorem early (n t : ℕ) (h : t ≤ n) : cell n t = 1 := by
  induction t generalizing n with
  | zero => rw [cell]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cell, ih n (by omega), ih (n+1) (by omega)]
      rfl

theorem split_trace (n t l k : ℕ) :
    trace n t (l+k) = trace n t l ++ trace n (t+l) k := by
  induction l generalizing t with
  | zero => simp [trace]
  | succ l ih =>
    rw [Nat.succ_add, trace, trace, ih, List.cons_append, show t+1+l=t+(l+1) by omega]

theorem simulate (n t l : ℕ) :
    stop (trace n t l) (cell (n+1) t) = cell (n+1) (t+l) ∧
    play (trace n t l) (cell (n+1) t) = trace (n+1) (t+1) l := by
  induction l generalizing t with
  | zero => simp [trace, stop, play]
  | succ l ih =>
    rw [trace, stop, play, ← cell.eq_3, trace, show t+(l+1)=t+1+l by omega]
    exact ⟨(ih _).1, congrArg _ (ih _).2⟩

def L (n : ℕ) := 3^(n+1)

theorem triple (n : ℕ) : L (n+1) = L n + L n + L n := by
  unfold L
  rw [pow_succ 3 (n+1)]
  omega

theorem lift_period (n p t : ℕ) (up : ∀ i, cell n (i+p) = cell n i)
    (hit : cell (n+1) (t+p) = cell (n+1) t) :
    ∀ i, cell (n+1) (i+p) = cell (n+1) i := by
  have back : ∀ j, cell (n+1) (j+p) = cell (n+1) j → cell (n+1) p = 1 := by
    intro j
    induction j with
    | zero => simp [cell]
    | succ j ih =>
      rw [Nat.succ_add, cell, cell, up]
      intro e
      apply ih
      unfold next at e
      split at e <;> exact (by simpa using e)
  have start := back t hit
  intro i
  induction i with
  | zero => simpa [cell] using start
  | succ i ih => rw [Nat.succ_add, cell, cell, up, ih]

theorem shift (n p : ℕ) (up : ∀ i, cell n (i+p) = cell n i) (t l : ℕ) :
    trace n (t+p) l = trace n t l := by
  induction l generalizing t with
  | zero => rfl
  | succ l ih =>
    rw [trace, trace, up, show t+p+1=t+1+p by omega, ih]

theorem orbit (n : ℕ) :
    (∀ t, cell n (t+L n) = cell n t) ∧ trace n (n+1) (L n) = signal n := by
  induction n with
  | zero =>
    refine ⟨?_, by decide +kernel⟩
    intro t
    induction t with
    | zero => decide +kernel
    | succ t ih => rw [Nat.succ_add, cell, cell, ih]
  | succ n ih =>
    obtain ⟨up, word⟩ := ih
    have e := simulate n (n+1) (L (n+1))
    rw [early (n+1) (n+1) le_rfl, triple, split_trace, split_trace,
        ← Nat.add_assoc (n+1) (L n) (L n), shift n _ up, shift n _ up, shift n _ up, word] at e
    have u : ∀ i, cell n (i+L (n+1)) = cell n i := by
      intro i
      rw [triple, ← Nat.add_assoc, ← Nat.add_assoc, up, up, up]
    obtain ⟨a,b,c⟩ := rotation n
    refine ⟨lift_period n _ (n+1) u ?_, ?_⟩
    · rw [triple, ← e.1, append_stop, append_stop, a,b,c, early _ _ le_rfl]
    · rw [triple, ← e.2, relay]

theorem odd_prefix {w} (h : Tiles w) (r : ℕ) (hr : r%2 = 1) (le : r ≤ w.length) :
    stop (w.take r) 2 = 0 := by
  induction h generalizing r with
  | nil => simp at le; omega
  | a _ ih | b _ ih =>
    simp only [List.length_cons] at le
    match r with
    | 0 => omega
    | 1 => rfl
    | k+2 => exact ih k (by omega) (by omega)

def H (n : ℕ) := (L n + 1)/2

theorem arithmetic (n : ℕ) :
    2*H n = L n+1 ∧ n+1 < H n ∧ (H n - (n+1))%2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold H at *
    rw [triple]
    omega

theorem zero_next (n : ℕ) : cell (n+1) (H (n+1)) = 0 := by
  obtain ⟨up, word⟩ := orbit n
  have a := arithmetic n
  have b := arithmetic (n+1)
  rw [triple] at b
  let r := H n - (n+1)
  have le : r ≤ (stage n).length := by
    have e : (signal n).length = L n := (invariant n).2.2
    simp [signal] at e
    unfold r
    omega
  have cut : trace n (n+1) r = (stage n).take r := by
    have g := congrArg (List.take r) word
    rw [show L n = r + (L n - r) by unfold r; omega, split_trace, signal,
      List.take_append_of_le_length le] at g
    have len : ∀ k, (trace n (n+1) k).length = k := by
      suffices ∀ k t, (trace n t k).length = k from fun k => this k _
      intro k
      induction k with
      | zero => simp [trace]
      | succ k ih => simp [trace, ih]
    rw [List.take_append_of_le_length (len r).ge, List.take_of_length_le (len r).le] at g
    exact g
  have e := (simulate n (n+1) (L n + r)).1
  rw [split_trace, shift n _ up, word, cut, early _ _ le_rfl, append_stop,
      (rotation n).1, odd_prefix (invariant n).1 r a.2.2 le] at e
  rw [show H (n+1) = n+1+(L n+r) by unfold r; omega, ← e]

def uniform (n t : ℕ) (x : T) := ∀ i, i ≤ n → cell i t = x

theorem prefix_period (n t i : ℕ) (hi : i ≤ n) : cell i (t+L n) = cell i t := by
  induction n generalizing t with
  | zero => obtain rfl : i = 0 := (by omega); exact (orbit 0).1 t
  | succ n ih =>
    by_cases e : i = n+1
    · subst i; exact (orbit _).1 t
    · rw [triple, ← Nat.add_assoc, ← Nat.add_assoc, ih _ (by omega), ih _ (by omega), ih _ (by omega)]

theorem zero_mark (n : ℕ) : uniform n (H n) 0 := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    decide +kernel
  | succ n ih =>
    intro i hi
    by_cases e : i = n+1
    · subst i; exact zero_next n
    · have a := arithmetic n
      have b := arithmetic (n+1)
      rw [triple] at b
      rw [show H (n+1) = H n + L n by omega, prefix_period _ _ _ (by omega)]
      exact ih i (by omega)

theorem restart (n t : ℕ) (h : uniform n t 1) (j i : ℕ) (hi : i ≤ n) :
    cell i (t+j) = cell i j := by
  induction j generalizing i with
  | zero => rw [Nat.add_zero, h i hi, cell]
  | succ j ih =>
    cases i with
    | zero => rw [← Nat.add_assoc, cell, cell, ih _ hi]
    | succ i => rw [← Nat.add_assoc, cell, cell, ih i (by omega), ih _ hi]

theorem no_early (n t : ℕ) (h : uniform n t 1) (ht : t < L n) : t = 0 := by
  induction n generalizing t with
  | zero =>
    have a := h 0 le_rfl
    change t < 3 at ht
    interval_cases t <;> first | rfl | revert a; decide +kernel
  | succ n ih =>
    rw [triple] at ht
    have pos : 0 < L n := by unfold L; positivity
    have r : t % L n = 0 := by
      apply ih _ _ (Nat.mod_lt t pos)
      intro i hi
      have e : ∀ k, cell i (t % L n + L n*k) = cell i (t % L n) := by
        intro k
        induction k with
        | zero => simp
        | succ k hk => rw [Nat.mul_succ, ← Nat.add_assoc, prefix_period n _ _ hi, hk]
      rw [← e (t/L n), Nat.mod_add_div]
      exact h i (by omega)
    have u := restart _ _ h (n+1) (n+1) le_rfl
    rw [early _ _ le_rfl, Nat.add_comm t] at u
    have e := (simulate n (n+1) (L n)).1
    rw [(orbit n).2, early _ _ le_rfl, (rotation n).1] at e
    have f := (simulate n (n+1+L n) (L n)).1
    rw [shift n _ (orbit n).1, (orbit n).2, ← e, (rotation n).2.1] at f
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero r
    have kl : k < 3 := by
      apply (Nat.mul_lt_mul_left pos).mp
      rw [← hk]; omega
    interval_cases k
    · simpa using hk
    · rw [hk, Nat.mul_one, ← e] at u
      contradiction
    · rw [hk, Nat.mul_two, ← Nat.add_assoc, ← f] at u
      contradiction

theorem trigger (n t : ℕ) (ht : t < L n) :
    uniform n (H n+t) 1 ↔ t = L n/2 := by
  have a := arithmetic n
  have e : uniform n (L n) 1 := by
    intro i hi
    simpa only [Nat.zero_add, cell] using prefix_period n 0 i hi
  constructor
  · intro h
    by_cases b : H n+t < L n
    · have g := no_early _ _ h b
      omega
    · have g : uniform n (H n+t-L n) 1 := by
        intro i hi
        rw [← prefix_period n _ _ hi, Nat.sub_add_cancel (by omega)]
        exact h i hi
      have z := no_early _ _ g (by omega)
      omega
  · intro b
    rwa [show H n+t=L n by omega]

open DeepThought.MidpointClock

theorem simultaneous {n t d : ℕ} (ht : t < L n)
    (hit : uniform n (H n+t) 1) (hd : 1 < d) (h : d ∣ L n) (j : ℕ) :
    gain d j ≤ gain d t ∧ Real.sqrt 3 / 2 ≤ gain d t := by
  rw [(trigger n t ht).mp hit]
  have odd : Odd (L n) := Odd.pow (by decide : Odd 3)
  exact ⟨optimal odd (by omega) h j, floor_bound odd hd h⟩


-- Launch the same local dynamics at zero on the whole half-line.
def fromZero (i t : ℕ) := cell i (H i+t)

theorem consistent (i n t : ℕ) (hi : i ≤ n) : fromZero i t = cell i (H n+t) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases e : i = n+1
    · subst i; rfl
    · have a := arithmetic n
      have b := arithmetic (n+1)
      rw [triple] at b
      rw [show H (n+1)+t = H n+t+L n by omega, prefix_period n _ _ (by omega)]
      exact ih (by omega)

theorem launch (i : ℕ) : fromZero i 0 = 0 := zero_mark i i le_rfl

theorem local_rule (i t : ℕ) :
    fromZero 0 (t+1) = fromZero 0 t + 1 ∧
    fromZero (i+1) (t+1) = next (wire (fromZero i t)) (fromZero (i+1) t) := by
  rw [consistent i (i+1) t (by omega)]
  unfold fromZero
  rw [← Nat.add_assoc, cell, ← Nat.add_assoc, cell]
  exact ⟨rfl, rfl⟩

theorem finite_hit (n : ℕ) : ∀ i, i ≤ n → fromZero i (L n/2) = 1 := by
  have e := arithmetic n
  have h := (trigger n (L n/2) (by omega)).mpr rfl
  intro i hi
  rw [consistent i n _ hi]
  exact h i hi

theorem no_global_hit (t : ℕ) : ¬ ∀ i, fromZero i t = 1 := by
  intro h
  have e := arithmetic t
  have a : uniform t (H t+t) 1 := by
    intro i hi
    rw [← consistent i _ _ hi]
    exact h i
  have b := (trigger t t (by omega)).mp a
  omega

end DeepThought.RelayStream
