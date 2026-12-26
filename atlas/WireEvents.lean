import WireClock

/-! No-update events are invisible. Phase must stay put there and advance
once precisely when an ordered block of k observations changes. -/
namespace DeepThought.WireEvents
open WireClock
open scoped Classical
noncomputable section

variable {N k M : ℕ} {w : Word} {f : Word → ℕ}

def view (k : ℕ) (w : Word) (t : ℕ) : Fin k → Bool := fun a => w (t+a.val)
def event (k : ℕ) (w : Word) (t : ℕ) := if view k w t = view k w (t+1) then 0 else 1
def hits (k : ℕ) (w : Word) (n : ℕ) := ∑ t ∈ Finset.range n, event k w t

-- Even a putative reader of the complete hidden word must satisfy these
-- equations. It has no external phase, counter or separate launch marker.
structure Phase (N k M : ℕ) (f : Word → ℕ) : Prop where
  range : ∀ w, Live N w → f w < M
  step : ∀ w, Live N w → f (move w 1) = (f w + event k w 0)%M

theorem change (k : ℕ) (w : Word) (t : ℕ) :
    event k w t = 1 ↔ ∃ a < k, w (t+a) ≠ w (t+a+1) := by
  have e : view k w t ≠ view k w (t+1) ↔ ∃ a < k, w (t+a) ≠ w (t+a+1) := by
    constructor
    · intro ne
      by_contra! all
      apply ne
      funext a
      unfold view
      rw [show t+1+a.val = t+a.val+1 by omega,all _ a.isLt]
    · rintro ⟨a,lt,d⟩ eq
      apply d
      rw [show t+a+1 = t+1+a by omega]
      exact congrFun eq ⟨a,lt⟩
  simp [event,e]

theorem tally (r : Phase N k M f) (h : Live N w) (n : ℕ) :
    f (move w n) = (f w + hits k w n)%M := by
  induction n with
  | zero =>
    simp [hits,Nat.mod_eq_of_lt (r.range w h)]
    rfl
  | succ n ih =>
    have m : move w (n+1) = move (move w n) 1 := by funext t; unfold move; congr 1; omega
    have v (t : ℕ) : view k (move w n) t = view k w (n+t) := by
      funext a
      unfold view move
      congr 1
      omega
    have e : event k (move w n) 0 = event k w n := by simp only [event,v,Nat.add_zero]
    rw [m,r.step _ (moved h n),ih,e,Nat.mod_add_mod,Nat.add_assoc]
    unfold hits
    rw [Finset.sum_range_succ]

theorem closes (r : Phase N k M f) (h : Live N w) {n : ℕ} (p : Period w n) :
    M ∣ hits k w n := by
  have e := tally r h n
  rw [show move w n = w from funext p] at e
  have d := Nat.mod_add_div (f w+hits k w n) M
  rw [← e] at d
  exact ⟨_,(Nat.add_left_cancel d).symm⟩

-- One contiguous block of empty readings and a complementary occupied run.
def band (N b : ℕ) : Word := fun t => decide (b ≤ t%(N+N))

theorem band_live {b : ℕ} (hb : 0 < b) (le : b ≤ N) : Live N (band N b) := by
  refine ⟨first_lap (by omega) ?_ ?_,⟨0,by simp [band,hb.ne']⟩⟩
  · intro t
    simp [band]
  · intro t lt _
    simp [band,Nat.mod_eq_of_lt (by omega : t+N < N+N),show b ≤ t+N by omega]

theorem band_step {b t : ℕ} (hb : 0 < b) (small : b ≤ k) (wide : k+b ≤ N+N)
    (lt : t < N+N) :
    event k (band N b) t = if t < b ∨ N+N ≤ t+k then 1 else 0 := by
  split
  · rename_i edge
    rw [change]
    rcases edge with q|q
    · refine ⟨b-1-t,by omega,?_⟩
      rw [show t+(b-1-t) = b-1 by omega,show b-1+1 = b by omega]
      simp [band,Nat.mod_eq_of_lt (by omega : b-1 < N+N),
        Nat.mod_eq_of_lt (by omega : b < N+N),show ¬ b ≤ b-1 by omega]
    · refine ⟨N+N-1-t,by omega,?_⟩
      rw [show t+(N+N-1-t) = N+N-1 by omega,show N+N-1+1 = N+N by omega]
      simp [band,Nat.mod_eq_of_lt (by omega : N+N-1 < N+N),
        show b ≤ N+N-1 by omega,hb.ne']
  · rename_i away
    have eq : view k (band N b) t = view k (band N b) (t+1) := by
      funext a
      simp [view,band,Nat.mod_eq_of_lt (by omega : t+a.val < N+N),
        Nat.mod_eq_of_lt (by omega : t+1+a.val < N+N),
        show b ≤ t+a.val by omega,show b ≤ t+1+a.val by omega]
    simp [event,eq]

theorem band_count {b : ℕ} (hb : 0 < b) (small : b ≤ k) (wide : k+b ≤ N+N) :
    hits k (band N b) (N+N) = k+b := by
  have aux (t : ℕ) (le : t ≤ N+N) :
      hits k (band N b) t = min t b + (t+k-(N+N)) := by
    induction t with
    | zero => simp [hits, Nat.sub_eq_zero_of_le (by omega : k ≤ N+N)]
    | succ t ih =>
      unfold hits at *
      rw [Finset.sum_range_succ,ih (by omega),band_step hb small wide (by omega)]
      split <;> omega
  rw [aux _ le_rfl]
  omega

theorem no_phase (hn : 2 ≤ N) (hm : 2 ≤ M) (lo : 2 ≤ k) (hi : k+2 ≤ N+N) :
    ¬ ∃ f, Phase N k M f := by
  rintro ⟨g,r⟩
  have a := band_live (b:=1) (N:=N) (by omega) (by omega)
  have b := band_live (b:=2) (N:=N) (by omega) (by omega)
  have u := closes r a a.cycle
  have v := closes r b b.cycle
  rw [band_count (by omega) (by omega) (by omega)] at u v
  have one : M ∣ 1 := (Nat.dvd_add_right u).mp v
  exact (by omega : ¬ M ≤ 1) (Nat.le_of_dvd (by decide) one)

theorem single (N : ℕ) : Phase N 1 2 (fun w => if w 0 then 1 else 0) := by
  constructor
  · intro x _
    split <;> decide
  · intro x _
    have e : view 1 x 0 = view 1 x (0+1) ↔ x 0 = x 1 := by
      constructor
      · exact fun eq => congrFun eq 0
      · intro eq
        funext t
        fin_cases t
        exact eq
    simp only [event,e,move,Nat.zero_add]
    cases x 0 <;> cases x 1 <;> decide

theorem single_iff (hn : 1 ≤ N) (hm : 2 ≤ M) :
    (∃ f, Phase N 1 M f) ↔ M = 2 := by
  constructor
  · rintro ⟨g,r⟩
    have a := band_live (b:=1) (by omega) hn
    have u := closes r a a.cycle
    rw [band_count (by omega) (by omega) (by omega)] at u
    have := Nat.le_of_dvd (by decide) u
    omega
  · rintro rfl
    exact ⟨_,single N⟩

theorem flat (eq : view k w t = view k w (t+1)) (n : ℕ) (le : n ≤ k) :
    w (t+n) = w t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : w (t+n) = w (t+1+n) := congrFun eq ⟨n,by omega⟩
    rw [show t+n.succ = t+1+n by omega,← a,ih (by omega)]

-- At half a cycle of taps, only a completely occupied view can pause.
theorem silent_full (h : Live N w) (wide : N ≤ k) {t : ℕ}
    (e : view k w t = view k w (t+1)) : ∀ i, view k w t i = true := by
  intro i
  unfold view
  rw [flat e i.val i.isLt.le]
  cases a : w t with
  | true => rfl
  | false =>
    have z := h.pair t a
    rw [flat e N wide,a] at z
    contradiction

theorem no_silence (hn : 0 < N) (h : Live N w) (wide : N+N ≤ k+1) (t : ℕ) :
    event k w t = 1 := by
  unfold event
  split
  · rename_i e
    obtain ⟨n,v⟩ := (moved h t).vacancy
    have all (j : ℕ) : move w t j = w t := by
      rw [WireClock.reduce (moved h t).cycle j]
      unfold move
      rw [Nat.add_comm]
      exact flat e _ (by have := Nat.mod_lt j (by omega : 0 < N+N); omega)
    have occ := (moved h t).pair n v
    rw [all] at occ v
    exact absurd (v.symm.trans occ) (by decide)
  · rfl

theorem wide_iff (shape : N%8 = 4) (wide : N+N ≤ k+1) :
    (∃ f, Phase N k M f) ↔ M ∣ 8 := by
  constructor
  · rintro ⟨g,r⟩
    have h : Live N (beacon 8) := beacon_live 8 (by omega) (by omega)
    have p : Period (beacon 8) 8 := by intro t; simp [beacon]
    have u := closes r h p
    simpa [hits,no_silence (by omega) h wide] using u
  · intro d
    have r := divide (reads_eight shape (le_refl (N+N))) d
    refine ⟨_,r.range,?_⟩
    intro x h
    rw [no_silence (by omega) h wide]
    exact r.step x h

end
end DeepThought.WireEvents
