import AutonomousTrace
namespace DeepThought.DyadicReplay
open ContinuousHistory AutonomousTrace
open scoped Classical
noncomputable section

def tick : Equiv.Perm ℤ := Equiv.addRight 1
def pulseAt (n : ℕ) := decide (∃ k : ℕ, n = 2^k)
def code (q : ℤ) : State := (pulseAt q.toNat, decide (q % 2 = 1))
abbrev Output := Bool × Bool × Bool
def trace (n : ℕ) := raw code (run tick code (0,false,false) n)

theorem position (n : ℕ) : tick^[n] 0 = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change (n : ℤ) + 1 = _
    simp

theorem alternating_bit (n : ℕ) : bit (trace n) = decide (n % 2 = 1) := by
  unfold trace
  rw [clock,project]
  simp [position,code]
  omega

def diff (u v : Output) := u.1 ^^ v.1
theorem extract (n : ℕ) : diff (trace n) (trace (n+1)) = pulseAt n := by
  have h := congrArg Prod.fst (decode tick code (0,false,false) n)
  simpa [diff,trace,position,code] using h

theorem at_power (k : ℕ) : pulseAt (2^k) = true := by
  exact decide_eq_true (show ∃ j : ℕ, 2^k = 2^j from ⟨k,rfl⟩)

theorem odd_gap (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1) :
    pulseAt n = false := by
  apply decide_eq_false
  rintro ⟨_|k,rfl⟩
  · simp at hn
  · rw [pow_succ] at ho
    omega

theorem gap (k n : ℕ) (a : 2^k < n) (b : n < 2^k * 2) :
    pulseAt n = false := by
  apply decide_eq_false
  rintro ⟨j,rfl⟩
  rcases le_or_gt j k with l|g
  · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) l)) a
  · rw [← pow_succ] at b
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) g)) b

variable {Y : Type} (G : Y → Y) (out : Y → Output) (y : Y)
def replay (N : ℕ) := ∀ t < N, out (G^[t] y) = trace t

theorem shift {i j N : ℕ} (h : replay G out y N)
    (e : G^[i] y = G^[j] y) (t : ℕ) (a : i+t < N) (b : j+t < N) :
    trace (i+t) = trace (j+t) := by
  rw [← h _ a,← h _ b,add_comm i t,add_comm j t,
    Function.iterate_add_apply,Function.iterate_add_apply,e]

theorem shift_bit {i j N : ℕ} (h : replay G out y N)
    (e : G^[i] y = G^[j] y) (t : ℕ) (a : i+t+1 < N) (b : j+t+1 < N) :
    pulseAt (i+t) = pulseAt (j+t) := by
  rw [← extract,← extract,shift G out y h e t (by omega) (by omega),
    add_assoc i t 1,add_assoc j t 1,shift G out y h e (t+1) (by omega) (by omega)]

theorem start {p d : ℕ} (hp : 2 ≤ p) (even : p % 2 = 0)
    (last : pulseAt p = true) (h : replay G out y (p+2))
    (pos : 0 < d) (lt : d < p+2) (e : G^[0] y = G^[d] y) : False := by
  have r := congrArg bit (shift G out y h e 0 (by omega) (by omega))
  simp [alternating_bit] at r
  by_cases hd : d = p
  · have m := shift_bit G out y h e 0 (by omega) (by omega)
    have z : pulseAt 0 = false := by
      apply decide_eq_false
      rintro ⟨k,hk⟩
      have : 0 < (2:ℕ)^k := by positivity
      omega
    simp [hd,z,last] at m
  · have m := shift_bit G out y h e 1 (by omega) (by omega)
    have o := odd_gap (d+1) (by omega) (by omega)
    have u : pulseAt 1 = true := at_power 0
    simp [o,u] at m

variable [Fintype Y]

theorem distinct_cost (n : ℕ)
    (sep : ∀ i j : ℕ, i < j → j < n → G^[i] y ≠ G^[j] y) :
    n ≤ Fintype.card Y := by
  let f := fun i : Fin n => G^[i.val] y
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (sep _ _ l j.isLt e).elim
    · exact Fin.ext m
    · exact (sep _ _ g i.isLt e.symm).elim
  simpa using Fintype.card_le_of_injective f inj

theorem deterministic (k : ℕ) (h : replay G out y (2^k*2+2)) :
    2^k+1 ≤ Fintype.card Y := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have last : pulseAt (2^k*2) = true := at_power (k+1)
  apply distinct_cost G y
  intro i j l b e
  by_cases z : i = 0
  · subst i
    exact start G out y (by omega) (by omega) last h l (by omega) e
  · have m := shift_bit G out y h e (2^k*2-j) (by omega) (by omega)
    rw [gap k _ (by omega) (by omega),show j+(2^k*2-j) = 2^k*2 by omega,last] at m
    contradiction

theorem reversible_cost (k : ℕ) (h : replay G out y (2^k*2+2))
    (rev : Function.Injective G) : 2^k*2+2 ≤ Fintype.card Y := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have last : pulseAt (2^k*2) = true := at_power (k+1)
  apply distinct_cost G y
  intro i j l b e
  apply start G out y (by omega) (by omega) last h (d := j-i) (by omega) (by omega)
  apply rev.iterate i
  rw [Function.iterate_zero_apply,← Function.iterate_add_apply,show i+(j-i) = j by omega]
  exact e

theorem no_finite (h : ∀ t, out (G^[t] y) = trace t) : False := by
  have a := deterministic G out y (Fintype.card Y) (fun t _ => h t)
  have b : Fintype.card Y < 2^Fintype.card Y := Nat.lt_two_pow_self
  omega

theorem changes (k : ℕ) : (trace (2^k)).1 ≠ (trace (2^k*2)).1 := by
  have flat (n : ℕ) (a : 2^k < n) (b : n ≤ 2^k*2) :
      (trace n).1 = (trace (2^k+1)).1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases l : 2^k < n
      · have d := extract n
        rw [gap k n l (by omega)] at d
        have eq : (trace n).1 = (trace (n+1)).1 := by
          unfold diff at d
          simpa using d
        exact eq.symm.trans (ih l (by omega))
      · rw [show n = 2^k by omega]
  have hp : 0 < (2:ℕ)^k := by positivity
  rw [flat _ (by omega) le_rfl]
  intro e
  have d := extract (2^k)
  rw [at_power,diff,e] at d
  simp at d

theorem sharp_lower (k : ℕ) (h : replay G out y (2^k*8+2)) :
    2^k*7+1 ≤ Fintype.card Y := by
  let q := 2^k
  have hp : 0 < q := by unfold q; positivity
  have a : 2^(k+1) = q*2 := by rw [pow_succ]
  have b : 2^(k+2) = q*4 := by rw [pow_succ,a]; omega
  have last : pulseAt (q*8) = true := by
    rw [show q*8 = 2^(k+3) by rw [pow_succ,b]; omega,at_power]
  change replay G out y (q*8+2) at h
  change q*7+1 ≤ _
  apply distinct_cost G y
  intro i j l bound e
  have m := shift_bit G out y h e (q*8-j) (by omega) (by omega)
  rw [show j+(q*8-j) = q*8 by omega,last] at m
  by_cases big : q*4 < i+(q*8-j)
  · rw [gap (k+2) _ (by omega) (by omega)] at m
    contradiction
  by_cases mid : q*4 = i+(q*8-j)
  · have same := shift G out y h e (q*8-j) (by omega) (by omega)
    rw [← mid,show j+(q*8-j) = q*8 by omega] at same
    have ne := changes (k+2)
    rw [b,show q*4*2 = q*8 by omega,same] at ne
    exact ne rfl
  by_cases high : q*2 < i+(q*8-j)
  · rw [gap (k+1) _ (by omega) (by omega)] at m
    contradiction
  by_cases z : i = 0
  · subst i
    exact start G out y (by omega) (by omega) last h l (by omega) e
  have early := shift_bit G out y h e (q-i) (by omega) (by omega)
  rw [show i+(q-i) = q by omega, gap (k+2) (j+(q-i)) (by omega) (by omega)] at early
  exact Bool.noConfusion ((at_power k).symm.trans early)

end
end DeepThought.DyadicReplay
