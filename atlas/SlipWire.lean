import SlipDuplex
namespace DeepThought.SlipWire
open SlipParity SlipDuplex
open SlipReturn (run Wire)
noncomputable section
variable {N : ℕ} [NeZero N]
abbrev Prep (N : ℕ) := Fin N → Bool × Bool
abbrev Log (N : ℕ) := Fin N → Fin 2 × Fin 2
def bank (a : Prep N) := load (fun j => (a j).1) (fun j => (a j).2)

def line (x : Chain N) (u : Wire N) : ℕ → Wire N
  | 0 => u
  | t+1 => send t (run x (t+1)).1 (line x u t)

omit [NeZero N] in
theorem physical (x : Chain N) (u : Wire N) (t : ℕ) :
    machine N t ((run x t).1,line x u t) = ((run x (t+1)).1,line x u (t+1)) := rfl

private theorem one_val : (1 : Fin (2*N+1)).val = 1 := by
  have h : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  change 1 % (2*N+1) = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem transit (x : Chain N) (u : Wire N) (t : ℕ) (j : Fin (2*N+1))
    (h : j.val+t ≤ 2*N) :
    line x u t j = wire x t j + u ⟨j.val+t,by omega⟩ := by
  induction t generalizing j with
  | zero => simp [line,wire]
  | succ t ih =>
    have a : (j+1).val = j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    change line x u t (j+1) + sensor t (run x (t+1)).1 j = _
    rw [ih (j+1) (by omega),wire_step,add_right_comm]
    rw [show (⟨(j+1).val+t,by omega⟩ : Fin (2*N+1)) =
      ⟨j.val+(t+1),by omega⟩ from Fin.ext (by simp; omega)]

def initial (u : Wire N) : Log N := fun j =>
  (u ⟨2*j.val+1,by omega⟩, u ⟨2*j.val+2,by omega⟩)

def test (a : Prep N) (u : Wire N) : Log N := fun j =>
  (line (bank a) u (2*j.val+1) 0,line (bank a) u (2*j.val+2) 0)

theorem observation (a : Prep N) (u : Wire N) : test a u = encode a + initial u := by
  funext i
  unfold test
  rw [transit _ _ _ _ (by simp),transit _ _ _ _ (by simp; omega)]
  simp only [Fin.val_zero,zero_add]
  rfl

def fill (l : Log N) : Wire N := fun j =>
  if h : j.val=0 then 0 else
    let i : Fin N := ⟨(j.val-1)/2,by omega⟩
    if j.val%2=1 then (l i).1 else (l i).2

omit [NeZero N] in
theorem realise (l : Log N) : initial (fill l) = l := by
  funext j
  have a : (⟨(2*j.val+1-1)/2,by omega⟩ : Fin N) = j := by apply Fin.ext; simp
  have b : (⟨(2*j.val+2-1)/2,by omega⟩ : Fin N) = j := by apply Fin.ext; simp; omega
  simp only [initial,fill,dite_eq_right (by omega : 2*j.val+1≠0),
    dite_eq_right (by omega : 2*j.val+2≠0),ite_eq_left (by omega : (2*j.val+1)%2=1),
    ite_eq_right (by omega : ¬(2*j.val+2)%2=1),a,b]

theorem compatible (a : Prep N) (r : Log N) : ∃ u, test a u = r := by
  exact ⟨fill (r-encode a),by rw [observation,realise,add_sub_cancel]⟩

def solve : Prep N ≃ Log N := Equiv.ofBijective encode (bijective N)

def possible (S : Set (Log N)) (r : Log N) :=
  {a : Prep N // ∃ u : Wire N, initial u ∈ S ∧ test a u = r}

def alternatives (S : Set (Log N)) (r : Log N) : S ≃ possible S r where
  toFun z := ⟨solve.symm (r-z.val),fill z.val,by rw [realise]; exact z.property, by
    rw [observation,realise]
    change solve (solve.symm _) + _ = _
    rw [Equiv.apply_symm_apply,sub_add_cancel]⟩
  invFun a := ⟨r-encode a.val,by
    obtain ⟨u,h,e⟩ := a.property
    have z : r-encode a.val = initial u := by
      rw [observation] at e; exact sub_eq_of_eq_add (by rw [add_comm]; exact e.symm)
    rw [z]
    exact h⟩
  left_inv z := by
    apply Subtype.ext
    change r-solve (solve.symm (r-z.val)) = z.val
    rw [Equiv.apply_symm_apply,sub_sub_cancel]
  right_inv a := by
    apply Subtype.ext
    change solve.symm (r-(r-solve a.val)) = a.val
    rw [sub_sub_cancel,Equiv.symm_apply_apply]

theorem count (S : Set (Log N)) (r : Log N) :
    Nat.card (possible S r) = Nat.card S := (Nat.card_congr (alternatives S r)).symm

theorem full_uncertainty (r : Log N) :
    Nat.card (possible Set.univ r) = 2^(2*N) := by
  rw [count,Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.Set.univ (Log N))]
  simp only [Log,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,pow_mul]
  rfl

theorem side_budget {S : Set (Log N)} {r : Log N} {k : ℕ}
    (aux : possible S r → Fin k → Fin 2) (recovers : Function.Injective aux) :
    Nat.card S ≤ 2^k := by
  rw [← count S r]
  have t := Nat.card_le_card_of_injective aux recovers
  simpa [Nat.card_eq_fintype_card] using t

def idle (N : ℕ) : Equiv.Perm (Wire N) where
  toFun u j := u (j+1)
  invFun u j := u (j-1)
  left_inv := by intro u; funext j; simp
  right_inv := by intro u; funext j; simp

omit [NeZero N] in
theorem idle_shift (u : Wire N) (t : ℕ) (j : Fin (2*N+1)) :
    ((idle N)^[t] u) j = u (((Equiv.addRight (1 : Fin (2*N+1)))^[t]) j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (Equiv.addRight _)]
    exact ih (j+1)

theorem passive (u : Wire N) (t : ℕ) (j : Fin (2*N+1)) (h : j.val+t ≤ 2*N) :
    ((idle N)^[t] u) j = u ⟨j.val+t,by omega⟩ := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have a : (j+1).val = j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    rw [Function.iterate_succ_apply']
    change ((idle N)^[t] u) (j+1) = _
    rw [ih _ (by omega)]
    congr 1
    exact Fin.ext (by simp only; omega)

def calibration (u : Wire N) : Log N := fun i =>
  (((idle N)^[2*i.val+1] u) 0,((idle N)^[2*i.val+2] u) 0)

theorem measured (u : Wire N) : calibration u = initial u := by
  funext i
  unfold calibration
  rw [passive _ _ _ (by simp),passive _ _ _ (by simp; omega)]
  simp only [Fin.val_zero,zero_add]
  rfl

open scoped Fin.CommRing in
theorem restored (u : Wire N) : (idle N)^[2*N+1] u = u := by
  have shift (j : Fin (2*N+1)) (t : ℕ) :
      (Equiv.addRight (1 : Fin (2*N+1)))^[t] j = j + (t : Fin (2*N+1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc]
      rfl
  funext j
  rw [idle_shift,shift]
  have e : ((2*N+1:ℕ) : Fin (2*N+1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_self]; rfl
  rw [e,add_zero]

theorem calibrated_readout (a : Prep N) (u : Wire N) :
    solve.symm (test a ((idle N)^[2*N+1] u) - calibration u) = a := by
  rw [restored,observation,measured,add_sub_cancel_right]
  exact solve.symm_apply_apply a

-- A common reference costs ambiguity only once, even for a sequence of runs.
variable {I : Type}
def batch (S : Set (Log N)) (r : I → Log N) :=
  {a : I → Prep N // ∃ u : Wire N, initial u ∈ S ∧ ∀ i, test (a i) u = r i}

def common_reference (j : I) (S : Set (Log N)) (r : I → Log N) :
    S ≃ batch S r where
  toFun z := ⟨fun i => solve.symm (r i-z.val),fill z.val,by rw [realise]; exact z.property, by
    intro i
    rw [observation,realise]
    change solve (solve.symm _) + _ = _
    rw [Equiv.apply_symm_apply,sub_add_cancel]⟩
  invFun a := ⟨r j-encode (a.val j),by
    obtain ⟨u,h,e⟩ := a.property
    have z : r j-encode (a.val j) = initial u := by
      have t := e j
      rw [observation] at t
      exact sub_eq_of_eq_add (by rw [add_comm]; exact t.symm)
    rw [z]; exact h⟩
  left_inv z := by
    apply Subtype.ext
    change r j-solve (solve.symm (r j-z.val)) = z.val
    rw [Equiv.apply_symm_apply,sub_sub_cancel]
  right_inv a := by
    obtain ⟨u,h,e⟩ := a.property
    apply Subtype.ext
    funext i
    change solve.symm (r i-(r j-encode (a.val j))) = a.val i
    have z (k : I) : r k = encode (a.val k) + initial u :=
      (e k).symm.trans (observation _ _)
    rw [z i,z j,add_sub_cancel_left,add_sub_cancel_right]
    exact solve.symm_apply_apply _

theorem batch_count (j : I) (S : Set (Log N)) (r : I → Log N) :
    Nat.card (batch S r) = Nat.card S := (Nat.card_congr (common_reference j S r)).symm

theorem anchor (a b : Prep N) (u : Wire N) :
    solve.symm (test b u - (test a u - encode a)) = b := by
  rw [observation,observation,add_sub_cancel_left,add_sub_cancel_right]
  exact solve.symm_apply_apply b
end
end DeepThought.SlipWire
