import WireEvents

/-! Recover a periodic binary word from a finite stream of changes, with
no timing input. The hidden index maps for two readers may be different. -/
namespace DeepThought.WireRecovery
open WireClock WireEvents
open scoped Classical
noncomputable section

variable {N k L : ℕ} {w x : Word} {a b : ℕ → ℕ}

-- The first sample must itself be an arrival. Subsequent arrivals are
-- exactly the first different views. The indices are hidden witnesses.
structure Stream (N k : ℕ) (w : Word) (a : ℕ → ℕ) : Prop where
  live : Live N w
  first : a 0 = 0
  fresh : ∀ i, view k w (a i + (N+N) - 1) ≠ view k w (a i)
  inc : ∀ i, a i < a (i+1)
  hold : ∀ i t, a i ≤ t → t < a (i+1) → view k w t = view k w (a i)
  next : ∀ i, view k w (a i) ≠ view k w (a (i+1))

-- Construct the hidden indices from the word. No assumption that a
-- changing signal keeps producing arrivals is needed.
theorem exists_stream (h : Live N w) (hk : 0 < k)
    (start : view k w (N+N-1) ≠ view k w 0) : ∃ a, Stream N k w a := by
  have seek (t : ℕ) : ∃ u, t < u ∧ view k w t ≠ view k w u := by
    obtain ⟨j,v⟩ := (moved h (t+1)).vacancy
    have z : w (j+(t+1)) = false := v
    have o := h.pair _ z
    by_contra! still
    have rest (u : ℕ) (lt : t < u) : w t = w u := congrFun (still u lt) ⟨0,hk⟩
    rw [← rest _ (by omega)] at z o
    exact absurd (z.symm.trans o) (by decide)
  let jump (t : ℕ) := Nat.find (seek t)
  have spec (t : ℕ) : t < jump t ∧ view k w t ≠ view k w (jump t) :=
    Nat.find_spec (seek t)
  have unchanged (i t : ℕ) (lo : i ≤ t) (hi : t < jump i) :
      view k w t = view k w i := by
    by_contra ne
    have lt : i < t := lt_of_le_of_ne lo (fun e => ne (congrArg (view k w) e.symm))
    exact Nat.find_min (seek i) hi ⟨lt,Ne.symm ne⟩
  let a (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => jump t) i
  have step (i : ℕ) : a i < a (i+1) ∧ view k w (a i) ≠ view k w (a (i+1)) := spec (a i)
  have hold (i t : ℕ) (lo : a i ≤ t) (hi : t < a (i+1)) :
      view k w t = view k w (a i) := unchanged _ _ lo hi
  refine ⟨a,h,rfl,?_,fun i => (step i).1,hold,fun i => (step i).2⟩
  intro i
  cases i with
  | zero => simpa only [Nat.zero_add, show a 0 = 0 from rfl] using start
  | succ i =>
    have lt := (step i).1
    have prev : view k w (a (i+1)+(N+N)-1) = view k w (a (i+1)-1) := by
      funext j
      unfold view
      rw [show a (i+1)+(N+N)-1+j.val = a (i+1)-1+j.val+(N+N) by omega,h.cycle]
    rw [prev,hold i _ (by omega) (by omega)]
    exact (step i).2

def Full (v : Fin k → Bool) : Prop := ∀ i, v i = true

theorem unit_step (p : Stream N k w a) (wide : N ≤ k) {i : ℕ}
    (e : ¬ Full (view k w (a i))) : a (i+1) = a i + 1 := by
  have := p.inc i
  by_contra! bad
  exact e (silent_full p.live wide (p.hold i _ (by omega) (by omega)).symm)

theorem contiguous (p : Stream N k w a) (wide : N ≤ k) (m : ℕ)
    (e : ∀ i < m, ¬ Full (view k w (a i))) : a m = m := by
  induction m with
  | zero => exact p.first
  | succ m ih =>
    rw [unit_step p wide (e m (by omega)),ih (fun i lt => e i (by omega))]

-- Two windows with starts 0 and L cover the entire two-lap word.
theorem cover (h : Live N w) (g : Live N x) (len : k+L = N+N) (le : L ≤ k)
    (e : view k w 0 = view k x 0) (d : view k w L = view k x L) : w = x := by
  funext t
  rw [WireClock.reduce h.cycle t,WireClock.reduce g.cycle t]
  have pos : 0 < N+N := by
    obtain ⟨i,v⟩ := h.vacancy
    have f := h.pair i v
    by_contra! z
    rw [show N = 0 by omega,Nat.add_zero,v] at f
    contradiction
  have lt := Nat.mod_lt t pos
  by_cases small : t%(N+N) < k
  · simpa [view] using congrFun e ⟨_,small⟩
  · have eq : L+(t%(N+N)-L) = t%(N+N) := by omega
    simpa [view,eq] using congrFun d ⟨t%(N+N)-L,by omega⟩

-- The arrival of a full window follows a vacancy. The *last* full
-- window precedes a vacancy, which remains visible for k shifts.
def last (a : ℕ → ℕ) (m : ℕ) := a (m+1) - 1

theorem plateau (p : Stream N k w a) (m : ℕ) {t : ℕ}
    (lo : a m ≤ t) (hi : t ≤ last a m) : view k w t = view k w (a m) := by
  have := p.inc m
  unfold last at hi
  exact p.hold m t lo (by omega)

theorem before_full (p : Stream N k w a) (hn : 0 < N) {m : ℕ}
    (h : Full (view k w (a m))) : w (a m + (N+N) - 1) = false := by
  cases z : w (a m + (N+N) - 1) with
  | false => rfl
  | true =>
    exfalso
    apply p.fresh m
    funext i
    rw [h]
    unfold view
    by_cases eq : i.val = 0
    · rw [eq,Nat.add_zero,z]
    rw [show a m + (N+N) - 1 + i.val = a m + (i.val-1) + (N+N) by omega,
        p.live.cycle]
    exact h ⟨i.val-1,by omega⟩

theorem after_full (p : Stream N k w a) {m : ℕ}
    (h : Full (view k w (a m))) : w (last a m + k) = false := by
  have step : a (m+1) = last a m + 1 := by unfold last; have := p.inc m; omega
  have endview : Full (view k w (last a m)) := by
    rw [plateau p m (by have := p.inc m; omega) le_rfl]
    exact h
  cases z : w (last a m + k) with
  | false => rfl
  | true =>
    exfalso
    apply p.next m
    funext i
    rw [h,step]
    unfold view
    by_cases eq : i.val+1 = k
    · rw [show last a m + 1 + i.val = last a m + k by omega,z]
    rw [show last a m + 1 + i.val = last a m + (i.val+1) by omega]
    exact (endview ⟨i.val+1,by omega⟩).symm

theorem following (p : Stream N k w a) (wide : N ≤ k) {m : ℕ}
    (h : Full (view k w (a m))) (j : ℕ) (pos : 0 < j) (le : j ≤ k) :
    a (m+j) = last a m + j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      change a (m+1) = last a m + 1
      unfold last
      have := p.inc m
      omega
    have prev := ih (by omega) (by omega)
    have active : ¬ Full (view k w (a (m+j))) := by
      intro full
      have e := full ⟨k-j,by omega⟩
      simp only [view,prev,show last a m+j+(k-j) = last a m+k by omega,after_full p h] at e
      contradiction
    rw [← Nat.add_assoc,unit_step p wide active,prev,Nat.add_assoc]

theorem on_plateau (p : Stream N k w a) (hk : 0 < k) {m : ℕ}
    (h : Full (view k w (a m))) {t : ℕ} (lo : a m ≤ t) (hi : t ≤ last a m) :
    w t = true := congrFun (plateau p m lo hi) ⟨0,hk⟩ |>.trans (h ⟨0,hk⟩)

-- Once the words agree at departure, a longer wait in the second
-- would put the first reader's preceding vacancy inside the second plateau.
theorem delay_bound (p : Stream N k w a) (q : Stream N k x b)
    (hn : 0 < N) (hk : 0 < k) {m : ℕ} (start : a m = b m)
    (h : Full (view k w (a m))) (g : Full (view k x (b m)))
    (same : move w (last a m) = move x (last b m)) : last b m ≤ last a m := by
  have zero := before_full p hn h
  have bound : last a m < a m + (N+N) - 1 := by
    by_contra! bad
    have one := on_plateau p hk h (by omega) bad
    rw [zero] at one
    contradiction
  by_contra! longer
  have lo : a m ≤ last a m := by unfold last; have := p.inc m; omega
  let t := a m + (N+N) - 1 - last a m
  let j := last b m - last a m + a m - 1
  have one := on_plateau q hk g (t:=j) (by unfold j; omega) (by unfold j; omega)
  have e := congrFun same t
  unfold move at e
  rw [show t + last a m = a m + (N+N) - 1 by unfold t; omega,
      show t + last b m = j+(N+N) by unfold t j; omega,q.live.cycle,zero,one] at e
  contradiction

theorem align (p : Stream N k w a) (q : Stream N k x b)
    (hn : 0 < N) (hk : 0 < k) {m : ℕ} (start : a m = b m)
    (h : Full (view k w (a m))) (g : Full (view k x (b m)))
    (same : move w (last a m) = move x (last b m)) : w = x := by
  have l := delay_bound p q hn hk start h g same
  have r := delay_bound q p hn hk start.symm g h same.symm
  rw [show last b m = last a m by omega] at same
  funext t
  let u := (N+N) * last a m
  have le : last a m ≤ u := by
    simpa [u] using Nat.mul_le_mul_right (last a m) (by omega : 1 ≤ N+N)
  have e := congrFun same (t+u-last a m)
  unfold move at e
  rw [Nat.sub_add_cancel (by omega : last a m ≤ t+u),
      multiple p.live.cycle (last a m),multiple q.live.cycle (last a m)] at e
  exact e

theorem departure (p : Stream N k w a) (wide : N ≤ k)
    {m : ℕ} (h : Full (view k w (a m))) (j : ℕ) (le : j ≤ k) :
    view k (move w (last a m)) j = view k w (a (m+j)) := by
  have eq : view k (move w (last a m)) j = view k w (last a m + j) := by
    funext i
    unfold view move
    congr 1
    omega
  rw [eq]
  by_cases z : j = 0
  · subst j
    simp only [Nat.add_zero]
    exact plateau p m (by unfold last; have := p.inc m; omega) le_rfl
  rw [following p wide h j (by omega) le]

-- An upper bound on the number of event records. Neither the start
-- indices of later arrivals nor a count of silent steps enters 'same'.
theorem recover (p : Stream N k w a) (q : Stream N k x b)
    (len : k+L = N+N) (le : L ≤ k) (pos : 0 < L)
    (same : ∀ i < L+L, view k w (a i) = view k x (b i)) : w = x := by
  have wide : N ≤ k := by omega
  have run (m : ℕ) (ml : m ≤ L) (none : ∀ i < m, ¬ Full (view k w (a i))) :
      a m = m ∧ b m = m := by
    refine ⟨contiguous p wide m none,contiguous q wide m ?_⟩
    intro i lt
    rw [← same i (by omega)]
    exact none i lt
  by_cases hit : ∃ i, i < L ∧ Full (view k w (a i))
  · let m := Nat.find hit
    obtain ⟨ml,h⟩ : m < L ∧ Full (view k w (a m)) := Nat.find_spec hit
    have g : Full (view k x (b m)) := by rw [← same m (by omega)]; exact h
    have origin := run m ml.le (fun i lt full => Nat.find_min hit lt ⟨by omega,full⟩)
    apply align p q (by omega) (by omega) (origin.1.trans origin.2.symm) h g
    apply cover (moved p.live _) (moved q.live _) len le
    · rw [departure p wide h 0 (by omega),departure q wide g 0 (by omega)]
      exact same _ (by omega)
    · rw [departure p wide h L le,departure q wide g L le]
      exact same _ (by omega)
  · have origin := run L le_rfl (fun i lt full => hit ⟨i,lt,full⟩)
    apply cover p.live q.live len le
    · simpa only [p.first,q.first] using same 0 (by omega)
    · simpa only [origin.1,origin.2] using same L (by omega)

end
end DeepThought.WireRecovery
