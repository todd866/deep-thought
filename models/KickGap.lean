import KickTransport
import KickChannel
import ReaderClock

/-! A complete classification for all gaps on rings of power-of-two size.
More generally, the wiring need only have order dividing a power of two. -/
namespace DeepThought.KickGap
open Function KickFlow KickImage KickPeriod KickScale KickChannel KickTransport KickParity
variable {n : ℕ} {A : Type*}

theorem dyadic (d : Equiv.Perm (Fin n)) (m : ℕ) (label : Pair n → A) :
    Protected (run d (2^m)) label ↔ ∀ x y, label x = label y := by
  simp only [classify,full,Set.mem_univ,forall_true_left]

theorem triple (d : Equiv.Perm (Fin n)) (m : ℕ) (label : Pair n → A) :
    Protected (run d (3*2^m)) label ↔ ∀ x y,
      parity (d^(2^m)) x.1 = parity (d^(2^m)) y.1 → label x = label y := by
  simp only [classify,resonant,agreement]

theorem frozen (d : Equiv.Perm (Fin n)) (m t : ℕ) (close : d^(2^m) = 1)
    (off : ¬ 3 ∣ t) (label : Pair n → A) :
    Protected (run d t) label ↔ ∀ x y, label x = label y := by
  obtain ⟨a,b,ha,hb,eq⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right t (3*2^m))
  have one : a = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with r | r
    · exact r
    · subst a
      exact False.elim (off (dvd_trans (show 3 ∣ t.gcd (3*2^m) by rw [← eq]; simp)
        (Nat.gcd_dvd_left _ _)))
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  rw [one,one_mul] at eq
  rw [classify,reduce d _ _ (by positivity) (period d m close),← eq,full]
  simp

theorem aligned (d : Equiv.Perm (Fin n)) (m k : ℕ) (close : d^(2^m) = 1)
    (label : Pair n → A) :
    Protected (run d (3*k)) label ↔ ∀ x y,
      parity (d^(k.gcd (2^m))) x.1 = parity (d^(k.gcd (2^m))) y.1 →
        label x = label y := by
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right k (2^m))
  rw [classify,reduce d _ _ (by positivity) (period d m close),Nat.gcd_mul_left,hr,resonant]
  simp only [agreement]

theorem ring (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n)
    (m : ℕ) (size : n = 2^m) (t : ℕ) (label : Pair n → A) :
    Protected (run d t) label ↔
      if 3 ∣ t then ∀ x y,
        parity (d^((t/3).gcd n)) x.1 = parity (d^((t/3).gcd n)) y.1 → label x = label y
      else ∀ x y, label x = label y := by
  have close := ReaderClock.circuit d i len m size
  split
  · rename_i valid
    obtain ⟨k,rfl⟩ := valid
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    have step : k.gcd n = k.gcd (2^m) := by rw [size]
    rw [step]
    exact aligned d m k close label
  · exact frozen d m t close ‹_› label

end DeepThought.KickGap
