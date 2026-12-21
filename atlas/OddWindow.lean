import WindowReader
namespace DeepThought.OddWindow
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.WindowReader
noncomputable section

abbrev Phase (d : ℕ) := Fin (2*d+1)
abbrev State (d : ℕ) := Phase d × Tape (d+1)

def tick (d : ℕ) : Equiv.Perm (Phase d) where
  toFun j := ⟨if j.val < 2*d then j.val+1 else 0,by split <;> omega⟩
  invFun j := ⟨if j.val = 0 then 2*d else j.val-1,by split <;> omega⟩
  left_inv j := by apply Fin.ext; dsimp; split_ifs <;> simp_all; omega
  right_inv j := by apply Fin.ext; dsimp; split_ifs <;> omega

def shiftPhase (d : ℕ) : Equiv.Perm (State d) := (tick d).prodCongr (Equiv.refl _)
def idx {d : ℕ} (p : Phase d) : Fin (d+1) := ⟨p.val/2,by omega⟩
def flip (d : ℕ) : Equiv.Perm (State d) where
  toFun s := (s.1, Function.update s.2 (idx s.1) (!(s.2 (idx s.1))))
  invFun s := (s.1, Function.update s.2 (idx s.1) (!(s.2 (idx s.1))))
  left_inv s := by simp
  right_inv s := by simp

def read (d : ℕ) (s : State d) := if s.1.val % 2 = 0 then s.2 (idx s.1) else false

theorem advance (d i : ℕ) (p : Phase d) (w : Tape (d+1)) :
    (shiftPhase d)^[i] (p,w) = ((tick d)^[i] p,w) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl

theorem position (d i : ℕ) (hi : i ≤ 2*d) (p : Phase d) :
    ((tick d)^[i] p).val =
      if p.val+i ≤ 2*d then p.val+i else p.val+i-(2*d+1) := by
  induction i with
  | zero => simp [show p.val ≤ 2*d by omega]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (if ((tick d)^[i] p).val < 2*d then ((tick d)^[i] p).val+1 else 0) = _
    rw [ih (by omega)]
    split_ifs <;> omega

theorem mask (d : ℕ) (p : Phase d) (w : Tape (d+1)) (i : ℕ) :
    sample (shiftPhase d) (read d) i (flip d (p,w)) =
      if ((tick d)^[i] p).val % 2 = 0 ∧ idx ((tick d)^[i] p) = idx p then
        !(sample (shiftPhase d) (read d) i (p,w))
      else sample (shiftPhase d) (read d) i (p,w) := by
  simp only [sample,flip,Equiv.coe_fn_mk,advance,read]
  split_ifs <;> simp_all

theorem symmetry (d : ℕ) (hd : 0 < d) :
    Balanced (shiftPhase d) (flip d) (read d) (2*d-1) := by
  rintro ⟨p,w⟩
  have len : 2*d-1+1 = 2*d := by omega
  constructor
  · intro i lo hi
    rw [mask,ite_eq_right]
    rintro ⟨a,b⟩
    have c := position d i (by omega) p
    have e := congrArg Fin.val b
    simp only [idx] at e
    split at c <;> omega
  · rw [len,mask]
    have c := position d (2*d) le_rfl p
    have test : (((tick d)^[2*d] p).val % 2 = 0 ∧ idx ((tick d)^[2*d] p) = idx p) ↔
        p.val % 2 ≠ 0 := by
      simp only [Fin.ext_iff,idx]
      split at c <;> omega
    simp only [test]
    by_cases even : p.val % 2 = 0
    · simp [even,read,flip]
    · simp [even,read,flip]

theorem upper (d : ℕ) (hd : 0 < d) :
    (∃ (r : Reader (State d)) (L : State d → Bool), EndZero r (2*d+1) L) ∧
    Fintype.card (State d) = (2*d+1) * 2^(d+1) := by
  have u := construct _ _ _ (symmetry d hd)
  rw [show 2*d-1+2 = 2*d+1 by omega] at u
  exact ⟨⟨_,_,u⟩,by simp [State,Phase,Tape]⟩
end
end DeepThought.OddWindow
