import RingBath
namespace DeepThought.RingOracle
open DeepThought.RingRelax DeepThought.RingSparse DeepThought.RingPack DeepThought.RingBath
noncomputable section

/-- Skip the newest w details, then read just the original k. -/
def window (s : State) (w k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, s.outgoing (w+j) i

theorem retained (y : Profile) (w k i : ℕ) :
    window (run (start y) (k+w)) w k i = saved y k i := by
  induction w with
  | zero => simp [window,saved]
  | succ w ih =>
    rw [← ih,Nat.add_succ,run]
    unfold window
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.succ_add]
    rfl

def sense (x : Profile) (N k w j : ℕ) (e : ℝ) (s : State) : Bool :=
  let i := N+j*(k+1)
  decide ((1:ℝ)/2 < window s w k i - saved x k i + e)

def valid (x : Profile) (N k w : ℕ) (bits : ℕ → Bool) (s : State) :=
  ∀ j, let i := N+j*(k+1)
       |window s w k i - saved x k i - (if bits j then (1:ℝ) else 0)| ≤ (1/2:ℝ)^k

theorem loaded (x : Profile) (N k w : ℕ) (bits : ℕ → Bool) :
    valid x N k w bits (run (start (addSignal x N k bits)) (k+w)) := by
  intro j
  dsimp only
  rw [retained]
  exact archiveBit x N k bits k j le_rfl

theorem robust (x : Profile) (N k w j : ℕ) (bits : ℕ → Bool) (e : ℝ) (s : State)
    (ok : valid x N k w bits s) (margin : (1/2:ℝ)^k + |e| < 1/2) :
    sense x N k w j e s = bits j := by
  have h := ok j
  dsimp only at h
  rw [abs_le] at h
  have lo := neg_le_abs e
  have hi := le_abs_self e
  unfold sense
  dsimp only
  cases hb : bits j <;> simp [hb] at h margin ⊢ <;> linarith

/-- Controlled flip. The switch is an added readout, separate from tick. -/
def flip (c b : Bool) := if c then !b else b

def query (read : State → Bool) (p : State × Bool) := (p.1, flip (read p.1) p.2)

theorem twice (read : State → Bool) (p : State × Bool) : query read (query read p) = p := by
  rcases p with ⟨s,b⟩
  cases h : read s <;> simp [query,flip,h]

def gate (read : State → Bool) : Equiv.Perm (State × Bool) :=
  ⟨query read,query read,twice read,twice read⟩

theorem reuse (x : Profile) (N k w j : ℕ) (bits : ℕ → Bool) (e : ℝ) (b : Bool)
    (margin : (1/2:ℝ)^k + |e| < 1/2) :
    let s := run (start (addSignal x N k bits)) (k+w)
    gate (sense x N k w j e) (s,b) = (s,flip (bits j) b) := by
  intro s
  change (s,flip (sense x N k w j e s) b) = _
  rw [show sense x N k w j e s = bits j from robust x N k w j bits e s (loaded x N k w bits) margin]

theorem readOnlyFamily (x : Profile) (sites : ℕ → Finset ℕ) {r δ : ℝ}
    (hr : 0 < r) (hd : δ < 1/2) :
    ∃ k N : ℕ, ∀ bits : ℕ → Bool,
      let y := addSignal x N k bits
      (∀ t i, i ∈ sites t ∨ k ≤ t →
        fits r ((run (start y) t).visible i) ((run (start x) t).visible i)) ∧
      ∀ w j e b, |e| ≤ δ →
        let s := run (start y) (k+w)
        gate (sense x N k w j e) (s,b) = (s,flip (bits j) b) := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one (lt_min hr (sub_pos.mpr hd)) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨a,c⟩ := lt_min_iff.mp h
  obtain ⟨N,hN⟩ := hidden x (fun _ => 0) sites k a
  refine ⟨k,N,fun bits => ⟨?_,?_⟩⟩
  · intro t i hi
    rw [projection,projection]
    exact (hN bits).2.2 t i hi
  · intro w j e b he
    exact reuse x N k w j bits e b (by linarith)

/-- Translate one stored real value. -/
def shift (w i : ℕ) (d : ℝ) (s : State) : State :=
  { s with outgoing := fun t a => s.outgoing t a + if t = w ∧ a = (i:ℤ) then d else 0 }

theorem windowShift (w k i l : ℕ) (d : ℝ) (s : State) :
    window (shift w i d s) w (k+1) l = window s w (k+1) l + if l = i then d else 0 := by
  unfold window shift
  simp [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_and]

def toggle (w k i : ℕ) (base : ℝ) (s : State) :=
  shift w i (1 + 2*base - 2*window s w (k+1) i) s

theorem involution (w k i : ℕ) (base : ℝ) (s : State) :
    toggle w k i base (toggle w k i base s) = s := by
  unfold toggle
  rw [windowShift,ite_eq_left rfl]
  rcases s with ⟨a,b,c⟩
  simp only [shift,State.mk.injEq,true_and]
  funext t z
  split <;> ring

theorem silent (w k i : ℕ) (base : ℝ) (s : State) (t : ℕ) :
    (run (toggle w k i base s) t).visible = (run s t).visible ∧
    (run (toggle w k i base s) t).incoming = (run s t).incoming := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => simp only [run,tick,ih.1,ih.2,and_self]

theorem later (s : State) (w k i t : ℕ) :
    window (run s t) (w+t) k i = window s w k i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih,run]
    unfold window
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_succ w t,Nat.succ_add]
    rfl

theorem selective (w k i l t : ℕ) (base : ℝ) (s : State) :
    window (run (toggle w k i base s) t) (w+t) (k+1) l =
      if l = i then 1 + 2*base - window s w (k+1) l else window s w (k+1) l := by
  rw [later,toggle,windowShift]
  split
  · subst l; ring
  · ring

theorem edit (x : Profile) (N k w j t : ℕ) (bits : ℕ → Bool) (s : State)
    (h : valid x N (k+1) w bits s) :
    let i := N+j*(k+1+1)
    valid x N (k+1) (w+t) (fun l => if l = j then !(bits l) else bits l)
      (run (toggle w k i (saved x (k+1) i) s) t) := by
  intro i l
  have a := h l
  dsimp only at a ⊢
  rw [selective]
  by_cases eq : l = j
  · subst l
    simp only [i,ite_true]
    rw [abs_le] at a ⊢
    cases b : bits j <;> simp [b] at a ⊢ <;> constructor <;> linarith
  · have ne : N+l*(k+1+1) ≠ i := by
      intro e
      exact eq (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1+1) (Nat.add_left_cancel e))
    simpa only [ne,eq,ite_false] using a

end
end DeepThought.RingOracle
