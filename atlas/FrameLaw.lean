import Mathlib

namespace DeepThought.FrameLaw
noncomputable section
abbrev Bit := ZMod 2
abbrev Tape (T : Type) (n : ℕ) := T → Fin n → Bit
variable {T R : Type} {n : ℕ}

def parity (x : Tape T n) (t : T) : Bit := ∑ i, x t i

/-- A transcript specifies all addresses it inspected. Rereading those
addresses suffices to replay it, even when the policy was adaptive. -/
structure Reader (T : Type) (n : ℕ) (R : Type) where
  trace : Tape T n → R
  seen : R → T → Fin n → Prop
  replay : ∀ x y, trace x = trace y ↔ ∀ t i, seen (trace x) t i → x t i = y t i

/-- Unbounded, adaptive coordinate queries. The query at k depends
only on answers strictly before k. Finite runs can repeat a final read. -/
def adaptive (ask : (ℕ → Bit) → ℕ → T × Fin n)
    (answer : Tape T n → ℕ → Bit)
    (causal : ∀ r s k, (∀ i < k, r i = s i) → ask r k = ask s k)
    (reads : ∀ x k, answer x k = x (ask (answer x) k).1 (ask (answer x) k).2) :
    Reader T n (ℕ → Bit) where
  trace := answer
  seen r t i := ∃ k, ask r k = (t,i)
  replay := by
    intro x y
    constructor
    · intro e t i h
      obtain ⟨k,hk⟩ := h
      have a := reads x k
      have b := reads y k
      rw [← e] at b
      rw [hk] at a b
      exact a.symm.trans b
    · intro h
      funext k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have q := causal (answer x) (answer y) k ih
        have a := reads x k
        have b := reads y k
        rw [← q] at b
        exact a.trans ((h _ _ ⟨k,rfl⟩).trans b.symm)

def Full (D : Reader T n R) (r : R) (t : T) := ∀ i, D.seen r t i

theorem complete (D : Reader T n R) (x y : Tape T n) (e : D.trace x = D.trace y)
    (t : T) (h : Full D (D.trace x) t) : parity x t = parity y t := by
  have q : x t = y t := funext fun i => (D.replay x y).mp e t i (h i)
  simp [parity, q]

/-- The possible joint signals are exactly the extensions of the fully read frames. -/
theorem compatible (D : Reader T n R) (x : Tape T n) (s : T → Bit) :
    (∃ y, D.trace x = D.trace y ∧ parity y = s) ↔
    ∀ t, Full D (D.trace x) t → parity x t = s t := by
  classical
  constructor
  · rintro ⟨y, e, rfl⟩ t h
    exact complete D x y e t h
  intro h
  have localFix (t : T) : ∃ z : Fin n → Bit,
      (∀ i, D.seen (D.trace x) t i → x t i = z i) ∧ (∑ i, z i) = s t := by
    by_cases a : Full D (D.trace x) t
    · exact ⟨x t, fun _ _ => rfl, h t a⟩
    unfold Full at a
    push Not at a
    obtain ⟨j,hj⟩ := a
    refine ⟨fun i => x t i + if i = j then s t - parity x t else 0, ?_, ?_⟩
    · intro i hi
      have ne : i ≠ j := by rintro rfl; contradiction
      simp [ne]
    · simp [Finset.sum_add_distrib, parity]
  choose y hy hs using localFix
  exact ⟨y, (D.replay x y).mpr hy, funext hs⟩

/-- Translation by the difference of two realisations pairs their entire
fibres over the same transcript. Finite fibres therefore have equal size. -/
def fibre (D : Reader T n R) (r : R) (s : T → Bit) :=
  {z : Tape T n // D.trace z = r ∧ parity z = s}

theorem translate (D : Reader T n R) (x y z : Tape T n)
    (e : D.trace x = D.trace y) (a : D.trace z = D.trace x) (b : parity z = parity x) :
    D.trace (z - x + y) = D.trace y ∧ parity (z - x + y) = parity y := by
  constructor
  · symm
    apply (D.replay _ _).mpr
    intro t i hi
    rw [← e, ← a] at hi
    simp [(D.replay z x).mp a t i hi]
  · funext t
    have q := congrFun b t
    unfold parity at *
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, q]

def pair (D : Reader T n R) (x y : Tape T n) (e : D.trace x = D.trace y) :
    fibre D (D.trace x) (parity x) ≃ fibre D (D.trace y) (parity y) where
  toFun z := ⟨z.val - x + y, translate D x y z.val e z.property.1 z.property.2⟩
  invFun z := ⟨z.val - y + x, translate D y x z.val e.symm z.property.1 z.property.2⟩
  left_inv z := Subtype.ext (by change z.val - x + y - y + x = z.val; abel)
  right_inv z := Subtype.ext (by change z.val - y + x - x + y = z.val; abel)

theorem realise [NeZero n] (s : T → Bit) : ∃ x : Tape T n, parity x = s := by
  refine ⟨fun t i => if i = 0 then s t else 0, ?_⟩
  funext t
  simp [parity]

def signal (colour : T → Bit) (a b : Bit) (t : T) := a + colour t * b

/-- Unknown initial offset. The reader may infer the slope only if it
fully samples at least one frame of each colour. -/
theorem identify (D : Reader T n R) (x : Tape T n) (colour : T → Bit)
    (a b : Bit) (hx : parity x = signal colour a b) :
    (∀ y a' b', D.trace x = D.trace y → parity y = signal colour a' b' → b' = b) ↔
    ∀ c : Bit, ∃ t, colour t = c ∧ Full D (D.trace x) t := by
  constructor
  · intro known
    by_contra! h
    obtain ⟨c,hc⟩ := h
    have fit : ∀ t, Full D (D.trace x) t →
        parity x t = signal colour (a - (1-c)) (b+1) t := by
      intro t f
      have ne : colour t ≠ c := fun e => hc t e f
      have diff : ∀ u v : Bit, u ≠ v → u = 1-v := by decide
      rw [hx]
      unfold signal
      rw [diff _ _ ne]
      ring
    obtain ⟨y,e,hy⟩ := (compatible D x _).mpr fit
    have bad := known y _ _ e hy
    exact (by decide : ∀ z : Bit, z+1 ≠ z) b bad
  · intro h y a' b' e hy
    obtain ⟨t,ht,ft⟩ := h 0
    obtain ⟨u,hu,fu⟩ := h 1
    have p := complete D x y e t ft
    have q := complete D x y e u fu
    simp [hx,hy,signal,ht] at p
    simp [hx,hy,signal,hu,p] at q
    exact q.symm

def shift (n : ℕ) : Tape ℤ n ≃ Tape ℤ n where
  toFun x t := x (t+1)
  invFun x t := x (t-1)
  left_inv x := by funext t; simp
  right_inv x := by funext t; simp

/-- The same invertible shift preserves the slope and advances the offset. -/
theorem dynamics (x : Tape ℤ n) (a b : Bit)
    (h : parity x = signal (fun t : ℤ => (t : Bit)) a b) :
    parity (shift n x) = signal (fun t : ℤ => (t : Bit)) (a+b) b := by
  funext t
  change parity x (t+1) = _
  rw [h]
  simp [signal]
  ring

end
end DeepThought.FrameLaw
