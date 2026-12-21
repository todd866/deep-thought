import WindowReader
namespace DeepThought.PairWindow
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.WindowReader
noncomputable section

abbrev Word (d : ℕ) := ZMod (d+1) → Bool
abbrev State (d q : ℕ) := Bool × ZMod q × Word d

def roll (d : ℕ) : Equiv.Perm (Word d) where
  toFun w i := w (i+1)
  invFun w i := w (i-1)
  left_inv w := by ext; simp
  right_inv w := by ext; simp

def tick (d q : ℕ) : Equiv.Perm (State d q) where
  toFun s := (!s.1, if s.1 then (s.2.1+1,roll d s.2.2) else s.2)
  invFun s := (!s.1, if s.1 then s.2 else (s.2.1-1,(roll d).symm s.2.2))
  left_inv := by rintro ⟨e,j,w⟩; cases e <;> simp
  right_inv := by rintro ⟨e,j,w⟩; cases e <;> simp

variable {q : ℕ} (g : ZMod q → Bool) (d : ℕ)
def addr (e : Bool) (j : ZMod q) : ZMod (d+1) := if e = g j then 0 else d

def change (i : ZMod (d+1)) (w : Word d) : Word d := Function.update w i (!(w i))

def toggle : Equiv.Perm (State d q) where
  toFun s := (s.1,s.2.1,change d (addr g d s.1 s.2.1) s.2.2)
  invFun s := (s.1,s.2.1,change d (addr g d s.1 s.2.1) s.2.2)
  left_inv s := by simp [change]
  right_inv s := by simp [change]

def read (s : State d q) := if s.1 = g s.2.1 then s.2.2 0 else false

theorem pairs (m : ℕ) (e : Bool) (j : ZMod q) (w : Word d) :
    (tick d q)^[2*m] (e,j,w) = (e,j+m,fun i => w (i+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih]
    cases e <;> simp [Function.iterate_succ_apply',tick,roll,add_assoc,add_comm,add_left_comm]

theorem even (m : ℕ) (e : Bool) (j : ZMod q) (w : Word d) :
    sample (tick d q) (read g d) (2*m) (e,j,w) =
      if e = g (j+m) then w m else false := by simp [sample,pairs,read]

theorem odd (m : ℕ) (e : Bool) (j : ZMod q) (w : Word d) :
    sample (tick d q) (read g d) (2*m+1) (e,j,w) =
      if (!e) = g (j+(m+e.toNat : ℕ)) then w (m+e.toNat : ℕ) else false := by
  unfold sample
  rw [Function.iterate_succ_apply',pairs]
  cases e <;> simp [tick,read,roll,add_assoc,add_comm,add_left_comm]

theorem unchanged (e : Bool) (j : ZMod q) (w : Word d) (m : ℕ) (lo : 0 < m) (hi : m < d) :
    change d (addr g d e j) w m = w m := by
  have ne : (m : ZMod (d+1)) ≠ addr g d e j := by
    unfold addr
    split <;> intro h <;> have a := congrArg ZMod.val h <;>
      simp [ZMod.val_natCast,Nat.mod_eq_of_lt (show m < d+1 by omega)] at a <;> omega
  exact Function.update_of_ne ne _ _

theorem symmetry (hd : 0 < d) (anti : ∀ j, g (j+d) = !(g j)) :
    Balanced (tick d q) (toggle g d) (read g d) (2*d-1) := by
  rintro ⟨e,j,w⟩
  have ne : (d : ZMod (d+1)) ≠ 0 := by
    intro h
    have z := congrArg ZMod.val h
    simp [ZMod.val_natCast] at z
    omega
  rw [show 2*d-1+1 = 2*d by omega]
  simp only [toggle,Equiv.coe_fn_mk]
  constructor
  · intro i lo hi
    obtain ⟨m,hm⟩ : ∃ m, i = 2*m ∨ i = 2*m+1 := ⟨i/2,by omega⟩
    rcases hm with rfl|rfl
    · rw [even,even,unchanged g d e j w m (by omega) (by omega)]
    rw [odd,odd]
    cases e
    · by_cases z : m = 0
      · subst m; cases a : g j <;> simp [addr,a,change]
        exact Function.update_of_ne (Ne.symm ne) _ _
      · simp [unchanged g d false j w m (by omega) (by omega)]
    · by_cases z : m+1 = d
      · simp only [Bool.toNat_true,z,anti]
        cases a : g j <;> simp [addr,a,change]
        exact Function.update_of_ne ne _ _
      · simp only [Bool.toNat_true,unchanged g d true j w (m+1) (by omega) (by omega)]
  · rw [even,even,anti]
    cases e <;> cases a : g j <;> simp [read,addr,a,change]

def gate (u : ℕ) (j : ZMod (2*u)) := decide (j.val ≥ u)

theorem antiGate (u m : ℕ) (hu : 0 < u) :
    ∀ j, gate u (j + (↑(u*(2*m+1)) : ZMod (2*u))) = !(gate u j) := by
  intro j
  let _ : NeZero (2*u) := ⟨by omega⟩
  have e : (↑(u*(2*m+1)) : ZMod (2*u)) = (u : ZMod (2*u)) := by
    rw [show u*(2*m+1) = 2*u*m+u by ring,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self]
    simp
  rw [e]
  unfold gate
  have b := ZMod.val_lt j
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show u < 2*u by omega)]
  apply Bool.eq_iff_iff.mpr
  by_cases t : j.val+u < 2*u
  · rw [Nat.mod_eq_of_lt t]; simp; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp; omega

theorem upper (u m : ℕ) [NeZero u] :
    let D := u*(2*m+1)
    (∃ (r : Reader (State D (2*u))) (L : State D (2*u) → Bool), EndZero r (2*D+1) L) ∧
      Fintype.card (State D (2*u)) = (4*u) * 2^(D+1) := by
  have hu := NeZero.pos u
  have pos : 0 < u*(2*m+1) := by positivity
  have a := construct _ _ _ (symmetry (gate u) (u*(2*m+1)) pos (antiGate u m hu))
  rw [show 2*(u*(2*m+1))-1+2 = 2*(u*(2*m+1))+1 by omega] at a
  refine ⟨⟨_,_,a⟩,?_⟩
  simp [State,Word,ZMod.card]
  ring

theorem required (hd : 0 < d)
    (h : Balanced (tick d q) (toggle g d) (read g d) (2*d-1)) (j : ZMod q) :
    g (j+d) = !(g j) := by
  by_contra bad
  have eq : g (j+d) = g j := by
    revert bad
    cases g j <;> cases g (j+d) <;> decide
  have z := (h (!(g j),j,fun _ => false)).2
  rw [show 2*d-1+1=2*d by omega] at z
  simp only [toggle,Equiv.coe_fn_mk,even,eq] at z
  cases a : g j <;> simp [read,a] at z

theorem evenPeriod (gap p : ℕ) (f : ℕ → Bool) (per : ∀ i, f (i+p) = f i)
    (anti : ∀ i, f (i+gap) = !(f i)) : 2 ∣ p := by
  have mult (i : ℕ) : f (i*p) = f 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul,per,ih]
  have twice (i : ℕ) : f (2*i*gap) = f 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2*(i+1)*gap = 2*i*gap+gap+gap by ring,anti,anti,ih]
      simp
  by_contra h
  let t := p/2
  have eq : p = 2*t+1 := by omega
  have z : gap*p = 2*t*gap+gap := by
    calc
      _ = gap*(2*t+1) := congrArg (gap * ·) eq
      _ = _ := by ring
  have clash := mult gap
  rw [z,anti,twice] at clash
  revert clash
  cases f 0 <;> decide

theorem periodDivides (a m p : ℕ) (f : ℕ → Bool) (per : ∀ i, f (i+p) = f i)
    (anti : ∀ i, f (i+2^a*(2*m+1)) = !(f i)) : 2^(a+1) ∣ p := by
  induction a generalizing p f with
  | zero => exact evenPeriod _ _ f per anti
  | succ a ih =>
    obtain ⟨t,ht⟩ := evenPeriod _ _ f per anti
    have small (i : ℕ) : f (2*(i+t)) = f (2*i) := by rw [Nat.mul_add,← ht,per]
    have flip (i : ℕ) : f (2*(i+2^a*(2*m+1))) = !(f (2*i)) := by
      rw [show 2*(i+2^a*(2*m+1))=2*i+2^(a+1)*(2*m+1) by ring,anti]
    obtain ⟨v,hv⟩ := ih t (fun i => f (2*i)) small flip
    exact ⟨v,by rw [ht,hv]; ring⟩

theorem necessaryPeriod (a m : ℕ)
    (h : Balanced (tick d q) (toggle g d) (read g d) (2*d-1))
    (fact : d = 2^a*(2*m+1)) : 2^(a+1) ∣ q := by
  subst d
  apply periodDivides a m q (fun i => g i)
  · intro i
    simp [Nat.cast_add]
  · intro i
    rw [Nat.cast_add]
    exact required g _ (by positivity) h _
end
end DeepThought.PairWindow
