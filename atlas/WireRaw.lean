import WireFlag

/-! No prefiltered event stream. One flag driven on every raw update
detects changes and reports the wait of every observed full plateau. -/
namespace DeepThought.WireRaw
open WireClock WireEvents WireRecovery WireLag WireFlag
open scoped Classical
noncomputable section

variable {N k n t m : ℕ} {w : Word}

def armed (n k : ℕ) (w : Word) := flag n (view k w)

def pulse (b : Bool) (v : Row k) := decide (¬ (b = true ∧ Full v))

-- At the reporting instant the current row starts n+1 places after
-- the last full row. Index the latent cycle from that candidate row.
def due (n k : ℕ) (w : Word) : Option ℕ :=
  if Full (view k w 0) ∧ w k = false then some (trailing (view k w (n+1))) else none

theorem inside (f : Full (view k w m)) {i : ℕ}
    (lo : m ≤ i) (hi : i < m+k) : w i = true := by
  have r := f ⟨i-m,by omega⟩
  simpa only [view,Nat.add_sub_of_le lo] using r

theorem trigger (s : Size N k n) (w : Word) (t : ℕ) :
    ready n (view k w t) ↔ w (t+(k-(n+1))) = false := by
  have := s.width
  constructor
  · rintro ⟨j,e,z⟩
    rw [← e]
    exact z
  · exact fun z => ⟨⟨_,by omega⟩,rfl,z⟩

theorem not_yet (s : Size N k n) (f : Full (view k w m))
    (lo : m ≤ t) (hi : t < m+(n+1)) : ¬ ready n (view k w t) := by
  have := s.width
  rw [trigger s,inside f (by omega) (by omega)]
  decide

theorem next_full (s : Size N k n) (f : Full (view k w m))
    (no : ¬ ready n (view k w (m+(n+1)))) : Full (view k w (m+1)) := by
  have := s.width
  rw [trigger s,show m+(n+1)+(k-(n+1)) = m+k by omega] at no
  intro i
  unfold view
  by_cases eq : m+1+i.val = m+k
  · rw [eq]
    exact Bool.eq_true_of_not_eq_false no
  exact inside f (by omega) (by omega)

theorem recent (s : Size N k n) (w : Word) (t : ℕ) :
    armed n k w t = true ↔
    ∃ m, Full (view k w m) ∧ m < t ∧ t ≤ m+(n+1) := by
  unfold armed
  induction t with
  | zero => simp [flag]
  | succ t ih =>
    rw [flag]
    unfold update
    by_cases f : Full (view k w t)
    · rw [ite_eq_left f]
      exact iff_of_true rfl ⟨t,f,by omega,by omega⟩
    rw [ite_eq_right f]
    constructor
    · intro active
      split at active
      · contradiction
      rename_i no
      obtain ⟨m,h,lo,hi⟩ := ih.mp active
      by_cases edge : t = m+(n+1)
      · rw [edge] at no
        exact ⟨m+1,next_full s h no,by omega,by omega⟩
      exact ⟨m,h,by omega,by omega⟩
    · rintro ⟨m,h,lo,hi⟩
      have lt : m < t := by
        by_contra! bad
        rw [show m = t by omega] at h
        contradiction
      rw [ite_eq_right (not_yet s h lt.le (by omega))]
      exact ih.mpr ⟨m,h,lt,by omega⟩

-- On a full input the flag also tells us whether the preceding row
-- was full. Thus it can replace a separate change detector.
theorem detects (s : Size N k n) (h : Live N w) (t : ℕ) :
    pulse (armed n k w (t+1)) (view k w (t+1)) = true ↔
      view k w t ≠ view k w (t+1) := by
  have := s.width
  have eq : armed n k w (t+1) = true ∧ Full (view k w (t+1)) ↔
      view k w t = view k w (t+1) := by
    constructor
    · rintro ⟨b,f⟩
      obtain ⟨m,g,lo,hi⟩ := (recent s w _).mp b
      funext i
      rw [f]
      unfold view
      by_cases z : i.val = 0
      · rw [z,Nat.add_zero]
        exact inside g (by omega) (by omega)
      exact inside f (by omega) (by omega)
    · intro e
      have f := silent_full h (wide s) e
      exact ⟨(recent s w _).mpr ⟨t,f,by omega,by omega⟩,e ▸ f⟩
  simp [pulse,eq]

theorem moved_row (w : Word) (t i k : ℕ) :
    view k (move w t) i = view k w (t+i) := by
  funext j
  unfold view move
  congr 1
  omega

theorem exact_raw (s : Size N k n) (w : Word) (t : ℕ) :
    report n (armed n k w (t+(n+1))) (view k w (t+(n+1))) = due n k (move w t) := by
  have := s.width
  have e : armed n k w (t+(n+1)) = true ∧ ready n (view k w (t+(n+1))) ↔
      Full (view k w t) ∧ w (t+k) = false := by
    have r := trigger s w (t+(n+1))
    rw [show t+(n+1)+(k-(n+1)) = t+k by omega] at r
    constructor
    · rintro ⟨b,z⟩
      obtain ⟨m,g,lo,hi⟩ := (recent s w _).mp b
      have u : t = m := by
        by_contra! bad
        exact not_yet s g lo.le (by omega) z
      exact ⟨u.symm ▸ g,r.mp z⟩
    · rintro ⟨g,z⟩
      exact ⟨(recent s w _).mpr ⟨t,g,by omega,by omega⟩,r.mpr z⟩
  unfold report due
  rw [moved_row,moved_row,Nat.add_zero,show move w t k = w (t+k) by
    unfold move; rw [Nat.add_comm]]
  simp only [e,Nat.add_zero]

theorem reports_wait (s : Size N k n) {a : ℕ → ℕ} (p : Stream N k w a)
    (f : Full (view k w (a m))) :
    due n k (move w (last a m)) = some (wait a m) := by
  have := s.width
  unfold due
  rw [moved_row,moved_row,Nat.add_zero,plateau p m (by rw [finish p]; omega) le_rfl]
  have z : move w (last a m) k = false := by
    unfold move
    rw [Nat.add_comm,after_full p f]
  rw [ite_eq_left (And.intro f z),← following p (wide s) f _ (by omega) (by omega),
    read_wait s p f]

end
end DeepThought.WireRaw
