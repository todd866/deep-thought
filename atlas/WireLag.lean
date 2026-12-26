import WireRecovery

/-! Recover a silent wait from a single later view. The observer counts
arrivals from a full row. It never receives the raw update indices. -/
namespace DeepThought.WireLag
open WireClock WireEvents WireRecovery
open scoped Classical
noncomputable section

variable {N k n m : ℕ} {w : Word} {a : ℕ → ℕ}

structure Size (N k n : ℕ) : Prop where
  cycle : n+k+1 = N+N
  width : n < k
  pos : 0 < n

theorem wide (s : Size N k n) : N ≤ k := by
  have := s.cycle
  have := s.width
  omega

def wait (a : ℕ → ℕ) (m : ℕ) := last a m - a m

theorem finish (p : Stream N k w a) (m : ℕ) : last a m = a m + wait a m := by
  have := p.inc m
  unfold wait last
  omega

theorem bridge (p : Stream N k w a) (m : ℕ) :
    a (m+1) = a m + wait a m + 1 := by
  rw [← finish p m]
  have := p.inc m
  unfold last
  omega

theorem during (p : Stream N k w a) (h : Full (view k w (a m)))
    {t : ℕ} (lo : a m ≤ t) (hi : t < last a m + k) : w t = true := by
  have hk : 0 < k := by
    by_contra! bad
    apply p.next m
    funext i
    have := i.isLt
    omega
  by_cases less : t ≤ last a m
  · exact on_plateau p hk h lo less
  have full : Full (view k w (last a m)) := by
    rw [plateau p m (by rw [finish p]; omega) le_rfl]
    exact h
  have e := full ⟨t-last a m,by omega⟩
  simpa only [view,Nat.add_sub_of_le (by omega : last a m ≤ t)] using e

theorem bound (s : Size N k n) (p : Stream N k w a)
    (h : Full (view k w (a m))) : wait a m ≤ n := by
  have := s.cycle
  have := s.width
  have zero := before_full p (by omega) h
  by_contra! bad
  have top := finish p m
  have one := during p h (t:=a m + (N+N) - 1) (by omega) (by omega)
  rw [zero] at one
  contradiction

-- The first zero at distance d from the right edge is a certificate
-- for exactly d extra shifts. No alignment with a launch is needed.
structure Suffix (v : Fin k → Bool) (d : ℕ) : Prop where
  short : d < k
  zero : v ⟨k-1-d,by omega⟩ = false
  ones : ∀ j : Fin k, k-1-d < j.val → v j = true

theorem suffix_unique {v : Fin k → Bool} {d e : ℕ}
    (r : Suffix v d) (u : Suffix v e) : d = e := by
  have hd := r.short
  have he := u.short
  rcases lt_trichotomy d e with lt | eq | gt
  · have one := u.ones ⟨k-1-d,by omega⟩ (by dsimp; omega)
    exact absurd (r.zero.symm.trans one) (by decide)
  · exact eq
  · have one := r.ones ⟨k-1-e,by omega⟩ (by dsimp; omega)
    exact absurd (u.zero.symm.trans one) (by decide)

def trailing (v : Fin k → Bool) := if e : ∃ d, Suffix v d then e.choose else k

theorem certificate (s : Size N k n) (p : Stream N k w a)
    (h : Full (view k w (a m))) :
    Suffix (view k w (a (m+(n+1)))) (wait a m) := by
  have := s.cycle
  have := s.width
  have lim := bound s p h
  rw [following p (wide s) h _ (by omega) (by omega),finish p m]
  refine ⟨by omega,?_,?_⟩
  · unfold view
    rw [show a m + wait a m + (n+1) + (k-1-wait a m) = a m + (N+N) - 1 by omega]
    exact before_full p (by omega) h
  · intro j after
    unfold view
    let i := wait a m + j.val - k
    rw [show a m + wait a m + (n+1) + j.val = (a m + i) + (N+N) by unfold i; omega,
        p.live.cycle]
    exact h ⟨i,by unfold i; omega⟩

theorem read_wait (s : Size N k n) (p : Stream N k w a)
    (h : Full (view k w (a m))) :
    trailing (view k w (a (m+(n+1)))) = wait a m := by
  have r := certificate s p h
  unfold trailing
  split
  · rename_i e
    exact suffix_unique e.choose_spec r
  · rename_i bad
    exact absurd ⟨_,r⟩ bad

end
end DeepThought.WireLag
