import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Bool.Basic

/-! An unbounded array in two-sided time. A site passes the XOR of
two successive symbols downstream, so its upstream neighbour is
reconstructed by discrete integration with a single free bit. -/
namespace DeepThought.ArrayIntegral
noncomputable section
abbrev Stream := ℤ → Bool
abbrev Tapes := ℤ → Stream
abbrev Bits := ℕ → Bool

variable {A : Type*}
def walk (z : A) (f r : ℤ → A → A) (t : ℤ) : A :=
  Int.inductionOn' (motive := fun _ => A) t 0 z (fun k _ => f k) (fun k _ => r k)

theorem start (z : A) (f r : ℤ → A → A) : walk z f r 0 = z := Int.inductionOn'_self

theorem back (z : A) (f r : ℤ → A → A) {t : ℤ} (h : t ≤ 0) :
    walk z f r (t-1) = r t (walk z f r t) := by
  unfold walk
  rw [Int.inductionOn'_sub_one h]

theorem step (z : A) (f r : ℤ → A → A) (ok : ∀ t x, f t (r (t+1) x) = x) (t : ℤ) :
    walk z f r (t+1) = f t (walk z f r t) := by
  by_cases h : 0 ≤ t
  · unfold walk
    rw [Int.inductionOn'_add_one h]
  · have e := back z f r (show t+1 ≤ 0 by omega)
    rw [add_sub_cancel_right] at e
    rw [e,ok]

def diff (u : Stream) : Stream := fun t => u (t-2) ^^ u (t-1)

def primitive (s : Stream) (b : Bool) : Stream :=
  walk b (fun t v => v ^^ s (t+2)) (fun t v => v ^^ s (t+1))

theorem initial (s : Stream) (b : Bool) : primitive s b 0 = b := start _ _ _

theorem integrate (s : Stream) (b : Bool) : diff (primitive s b) = s := by
  have h (t : ℤ) : primitive s b (t+1) = (primitive s b t ^^ s (t+2)) := by
    unfold primitive
    rw [step]
    · intro k v
      simp [show k+1+1 = k+2 by omega]
  funext t
  have e := h (t-2)
  rw [show t-2+1 = t-1 by omega,sub_add_cancel] at e
  simp [diff,e]

theorem determined {u v : Stream} (h : diff u = diff v) (atZero : u 0 = v 0) : u = v := by
  funext t
  induction t with
  | zero => exact atZero
  | succ k ih =>
    have e := congrFun h ((k:ℤ)+2)
    simp only [diff,add_sub_cancel_right,show (k:ℤ)+2-1 = k+1 by omega,ih] at e
    exact Bool.xor_right_inj.mp e
  | pred k ih =>
    have e := congrFun h (-(k:ℤ)+1)
    simp only [diff,add_sub_cancel_right,show -(k:ℤ)+1-2 = -k-1 by omega,ih] at e
    exact Bool.xor_left_inj.mp e

def Legal (w : Tapes) := ∀ j, diff (w j) = w (j+1)

def hidden (w : Tapes) (k : ℕ) := w (-(k:ℤ)-1) 0

def build (s : Stream) (b : Bits) : Tapes :=
  walk s (fun _ => diff) (fun j u => primitive u (b (-j).toNat))

theorem legal (s : Stream) (b : Bits) : Legal (build s b) :=
  fun j => (step s _ (fun k u => primitive u (b (-k).toNat))
    (fun _ u => integrate u _) j).symm

theorem visible (s : Stream) (b : Bits) : build s b 0 = s := start _ _ _

theorem secret (s : Stream) (b : Bits) : hidden (build s b) = b := by
  funext k
  unfold hidden build
  rw [back _ _ _ (show -(k:ℤ) ≤ 0 by omega),initial,neg_neg,Int.toNat_natCast]

theorem unique {w v : Tapes} (hw : Legal w) (hv : Legal v)
    (h : w 0 = v 0) (b : hidden w = hidden v) : w = v := by
  funext j
  induction j with
  | zero => exact h
  | succ k ih => rw [← hw,← hv,ih]
  | pred k ih =>
    apply determined _ (congrFun b k)
    rw [hw,hv,sub_add_cancel,ih]

end
end DeepThought.ArrayIntegral
