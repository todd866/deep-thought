import ParityBoundary
namespace DeepThought.ParityHalf
open DeepThought.TransitionErrors DeepThought.ParityBoundary
noncomputable section

abbrev Cell (k : ℕ) := Bool × Tape (k+1)
def toggle (k : ℕ) (a : Bool) : Equiv.Perm (Tape (k+1)) where
  toFun w := Function.update w 0 (w 0 ^^ a)
  invFun w := Function.update w 0 (w 0 ^^ a)
  left_inv w := by simp
  right_inv w := by simp

def move (k : ℕ) (a : Bool) : Equiv.Perm (Cell k) where
  toFun s := (!s.1, if s.1 then shift k a s.2 else toggle k a s.2)
  invFun s := (!s.1, if s.1 then (toggle k a).symm s.2 else (shift k a).symm s.2)
  left_inv := by rintro ⟨b,x⟩; cases b <;> simp
  right_inv := by rintro ⟨b,x⟩; cases b <;> simp

def reader (k : ℕ) : Reader (Cell k) :=
  ⟨move k,fun s b => if s.1 then b else s.2 0⟩

def bit {k : ℕ} (w : Tape (k+1)) (j : ℕ) : Bool :=
  if h : j ≤ k then w ⟨k-j,by omega⟩ else false
def trail {k : ℕ} (w : Tape (k+1)) : ℕ → Bool
  | 0 => false
  | j+1 => trail w j ^^ bit w j

theorem fixed {k : ℕ} (w : Tape (k+1)) (a : Bool) (j : ℕ) (hj : j ≤ k) :
    trail (toggle k a w) j = trail w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j ≤ k := by omega
    rw [trail,trail,ih h]
    have ne : (⟨k-j,by omega⟩ : Fin (k+1)) ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [bit,h,toggle,ne]

theorem rotate {k : ℕ} (w : Tape (k+1)) (a : Bool) (j : ℕ) (hj : j ≤ k) :
    trail w (j+1) = (w (Fin.last k) ^^ trail (shift k a w) j) := by
  induction j with
  | zero => simp [trail,bit,Fin.last]
  | succ j ih =>
    have h : j ≤ k := by omega
    have e : bit (shift k a w) j = bit w (j+1) := by
      unfold bit
      rw [dite_eq_left h,dite_eq_left hj]
      have q : (⟨k-j,by omega⟩ : Fin (k+1)) = (⟨k-(j+1),by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
      rw [q]
      simp only [shift,Equiv.coe_fn_mk,Fin.cons_succ]
      rfl
    rw [trail,ih h,trail,e,Bool.xor_assoc]

def V (k i : ℕ) (s : Cell k) :=
  if s.1 then trail s.2 ((i+1)/2) else s.2 0 ^^ trail s.2 (i/2)

theorem step (k i : ℕ) (hi : i < 2*k+1) (s : Cell k) (a : Bool) :
    ((reader k).guess s a ^^ V k i ((reader k).step a s)) = V k (i+1) s := by
  rcases s with ⟨p,w⟩
  cases p
  · simp [V,reader,move,fixed w a ((i+1)/2) (by omega)]
  · simp only [V,reader,move,Equiv.coe_fn_mk,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    rw [show (i+1+1)/2 = i/2+1 by omega,rotate w a (i/2) (by omega)]
    simp [shift,Bool.xor_comm]

theorem finish (k : ℕ) (s : Cell k) (a : Bool) :
    (a ^^ V k (2*k+1) ((reader k).step a s)) = trail s.2 (k+1) := by
  rcases s with ⟨p,w⟩
  have d : (2*k+1)/2 = k := by omega
  have e : (2*k+1+1)/2 = k+1 := by omega
  cases p
  · simp only [V,reader,move,Equiv.coe_fn_mk,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,e]
    rw [trail,trail,fixed w a k le_rfl]
    simp [bit,toggle,Bool.xor_comm]
  · simp only [V,reader,move,Equiv.coe_fn_mk,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,d]
    rw [rotate w a k le_rfl]
    simp [shift,Bool.xor_comm]

theorem half (k : ℕ) : EndZero (reader k) (2*k+2) (fun s => trail s.2 (k+1)) ∧
    Fintype.card (Cell k) = 2^(k+2) := by
  refine ⟨certify (reader k) (2*k+1) (V k) _ ?_ (step k) (finish k),?_⟩
  · rintro ⟨b,w⟩; cases b <;> simp [V,reader,trail]
  · simp [Cell,Tape,pow_succ]; ring
end
end DeepThought.ParityHalf
