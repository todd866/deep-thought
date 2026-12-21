import Mathlib
namespace DeepThought.OddTrace

-- Same recurrence as ClockEcho.HistoryOdd.period at df1ba57b8.
def period : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (period k) (2*k+1)

theorem coprime (k b : ℕ) : (period k).Coprime (2^b) := by
  apply Nat.Coprime.pow_right
  induction k with
  | zero => simp [period]
  | succ k ih =>
    have h : (2*k+1).Coprime 2 := Nat.coprime_two_right.mpr ⟨k,rfl⟩
    exact Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (ih.mul_left h)

variable {A : Type} {obs : ℕ → A} {k : ℕ}

theorem same (law : ∀ p, period k ∣ p → ∀ n, obs (n+p) = obs n)
    (t : ℕ) : obs t = obs (t % period k) := by
  have e := law (period k * (t / period k)) (dvd_mul_right _ _) (t % period k)
  rwa [Nat.mod_add_div] at e

theorem hidden (law : ∀ p, period k ∣ p → ∀ n, obs (n+p) = obs n)
    (t b r : ℕ) : ∃ u : ℕ, u ≡ r [MOD 2^b] ∧ (∀ j, obs (u+j) = obs (t+j)) := by
  obtain ⟨u,h,e⟩ := Nat.chineseRemainder (coprime k b) t r
  refine ⟨u,e,fun j => ?_⟩
  rw [same law (u+j),same law (t+j),show (u+j) % period k = (t+j) % period k from h.add_right j]

theorem noParity (law : ∀ p, period k ∣ p → ∀ n, obs (n+p) = obs n)
    (read : (ℕ → A) → ℕ) :
    ∃ t, read (fun j => obs (t+j)) ≠ t % 2 := by
  by_contra! ok
  obtain ⟨u,e,h⟩ := hidden law 0 1 1
  have a := ok u
  rw [funext h, ok 0] at a
  norm_num [Nat.ModEq] at e
  omega
end DeepThought.OddTrace
