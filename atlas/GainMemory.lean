import GainTrace
noncomputable section
namespace DeepThought.GainMemory

/-- Separation of the two signal gains. Update after each write. -/
def r : ℕ → ℝ
  | 0 => 1/100
  | t+1 => r t * (2-r t)

theorem unit (t : ℕ) : 0 ≤ r t ∧ r t ≤ 1 := by
  induction t with
  | zero => norm_num [r]
  | succ t ih =>
    rw [r]
    constructor <;> nlinarith [sq_nonneg (1-r t)]

theorem grows : Monotone r := by
  apply monotone_nat_of_le_succ
  intro n
  rw [r]
  nlinarith [unit n]

theorem early : r 6 ≤ 48/100 ∧ 72/100 ≤ r 7 ∧ 92/100 ≤ r 8 := by
  norm_num [r]

abbrev Run := GainTrace.Run r
abbrev Seen := GainTrace.Seen r

theorem project (w : List Bool) (x y : ℝ) (h : Run w x y) :
    Seen w ((x-y)/2) :=
  GainTrace.project r w x y h

theorem bounded (w : List Bool) (z : ℝ) (h : Seen w z) :
    -(3/200) ≤ z ∧ z ≤ r (w.length-1) + 3/200 :=
  GainTrace.bounded r unit grows w z h

theorem margin (n : ℕ) (h : 7 ≤ n) : 81/100 < 2*r n - r (n-1) := by
  rcases h.eq_or_lt with e|l
  · subst n
    norm_num
    linarith [early]
  · have a := grows (show 8 ≤ n by omega)
    have b := grows (Nat.sub_le n 1)
    linarith [early]

theorem peel (u v : List Bool) (len : u.length = v.length) (late : 7 ≤ u.length)
    (b c : Bool) (x y E : ℝ) (a : Seen (b::u) x) (d : Seen (c::v) y)
    (close : |x-y| ≤ E) (small : E ≤ 24/100) :
    b = c ∧ ∃ p q, Seen u p ∧ Seen v q ∧ |p-q| ≤ 3*E+6/100 :=
  GainTrace.peel r unit grows 7 margin u v len late b c x y E a d close small

theorem recover (u v : List Bool) (len : u.length = v.length) (late : 10 ≤ u.length)
    (x y : ℝ) (a : Run u x y) (d : Run v x y) : u.take 3 = v.take 3 :=
  GainTrace.recover r unit grows 7 margin u v len late x y a d

theorem lift (w : List Bool) (z : ℝ) (h : Seen w z) : Run w z (-z) :=
  GainTrace.lift r w z h

def ideal : List Bool → ℝ
  | [] => 0
  | b::w => (ideal w + if b then 2*r w.length else 0)/3

theorem clean (w : List Bool) : Seen w (ideal w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    refine ⟨_,ih,?_⟩
    rw [ideal,abs_le]
    constructor <;> linarith

theorem move (w : List Bool) (b : Bool) (z : ℝ)
    (h : |z - ideal (false::false::b::w)| ≤ 13/900) : Seen (false::false::b::w) z := by
  let d := (z - ideal (false::false::b::w))*9/13
  refine ⟨ideal (false::b::w) + 4*d/3,⟨ideal (b::w) + d,⟨_,clean w,?_⟩,?_⟩,?_⟩ <;>
    unfold d <;> simp only [ideal, Bool.false_eq_true,↓reduceIte,abs_le] at h ⊢ <;>
    constructor <;> linarith

theorem nine :
    ∃ u v : List Bool, ∃ x y, u.length = 9 ∧ v.length = 9 ∧ u.take 3 ≠ v.take 3 ∧
      Run u x y ∧ Run v x y := by
  refine ⟨false::false::false::List.replicate 6 true,false::false::true::List.replicate 6 false,
    11/500,-(11/500),by simp,by simp,by simp,lift _ _ (move _ _ _ ?_),lift _ _ (move _ _ _ ?_)⟩ <;>
    norm_num [List.replicate_succ,ideal,r,abs_le]

theorem before (n : ℕ) (a : 3 ≤ n) (b : n < 10) :
    ∃ u v : List Bool, ∃ x y, u.length = n ∧ v.length = n ∧ u.take 3 ≠ v.take 3 ∧
      Run u x y ∧ Run v x y := by
  by_cases h : n = 9
  · subst n; exact nine
  have upper : n ≤ 8 := by omega
  let tail := List.replicate (n-3) false
  refine ⟨false::false::false::tail,false::false::true::tail,1/100,-(1/100),
    by simp [tail]; omega,by simp [tail]; omega,by simp,
    lift _ _ (move _ _ _ ?_),lift _ _ (move _ _ _ ?_)⟩ <;>
    unfold tail <;> interval_cases n <;> norm_num [List.replicate_succ,ideal,r,abs_le]

end DeepThought.GainMemory
