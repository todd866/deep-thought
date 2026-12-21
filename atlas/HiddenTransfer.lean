import RecordTransfer
import ParityRigidity
namespace DeepThought.HiddenTransfer
open DeepThought.RecordTransfer DeepThought.ParityCurrent DeepThought.ParityRigidity
noncomputable section
variable {n : ℕ} (p : Bool → ℝ) (T : Equiv.Perm (Word n × Bool))
def dev (w : Word n) := density p T w - 1
def bias := p true - p false

theorem levels (h : p true + p false = 1) (w : Word n) :
    dev p T w = 0 ∨ dev p T w = bias p ∨ dev p T w = -bias p := by
  unfold dev density bias
  cases label T w true <;> cases label T w false <;> first | left; linarith | right; left; linarith | right; right; linarith

theorem snap (h : p true + p false = 1) {ε : ℝ}
    (small : ε < |bias p|) (leak : hidden (dev p T) ε) : hidden (dev p T) 0 := by
  intro i w
  have e := abs_le.mp (leak i w)
  rcases levels p T h w with a|a|a <;>
    rcases levels p T h (ParityCurrent.flip i w) with b|b|b <;>
    rcases lt_abs.mp small with u|u <;> rw [abs_le] <;> constructor <;> linarith

theorem readAt (h : p true + p false = 1) (ne : bias p ≠ 0)
    (w : Word n) (v : Bool) (hv : dev p T w = if v then bias p else -bias p) :
    ∀ b, label T w b = v := by
  intro b
  unfold dev density bias at hv
  unfold bias at ne
  cases b <;> cases v <;> cases a : label T w true <;> cases c : label T w false <;>
    simp [a,c] at hv ⊢ <;> exfalso <;> apply ne <;> linarith

theorem dichotomy (h : p true + p false = 1) (ne : bias p ≠ 0)
    (leak : hidden (dev p T) 0) :
    (∀ w, density p T w = 1) ∨
      ∃ invert : Bool, ∀ w b, label T w b = xor (parity w) invert := by
  obtain ⟨c,hc⟩ := exactShape leak
  have z : dev p T (fun _ => false) = c := by simpa [parity] using hc (fun _ => false)
  have l := levels p T h (fun _ => false)
  rw [z] at l
  rcases l with a|a|a
  · left
    intro w
    apply sub_eq_zero.mp
    change dev p T w = 0
    simp [hc,a]
  · right
    refine ⟨true,fun w => readAt p T h ne w _ ?_⟩
    rw [hc,a]; cases parity w <;> simp
  right
  refine ⟨false,fun w => readAt p T h ne w _ ?_⟩
  rw [hc,a]; cases parity w <;> simp

theorem allOrNothing (h : p true + p false = 1) {ε : ℝ} (he : 0 ≤ ε)
    (small : ε < |bias p|) (leak : hidden (dev p T) ε) :
    output p T = 0 ∨ output p T = (Fintype.card (Word n) : ℝ) * resource p := by
  have ne := abs_pos.mp (he.trans_lt small)
  rcases dichotomy p T h ne (snap p T h small leak) with u|⟨v,hv⟩
  · left; simp [output,u,RecordDivergence.term]
  right
  have m := (decodable T).mpr ⟨fun w => xor (parity w) v,fun w b => (hv w b).symm⟩
  simpa [m] using balance p T h

variable (i : Fin n)
def swapBit (s : Word n × Bool) : Word n × Bool :=
  (if parity s.1 = s.2 then s.1 else ParityCurrent.flip i s.1, parity s.1)

theorem swapTwice : Function.Involutive (swapBit i) := by
  rintro ⟨w,r⟩
  by_cases a : parity w = r
  · simp [swapBit,a]
  have b : (!parity w) = r := by cases e : parity w <;> cases r <;> simp_all
  simp [swapBit,a,opposite,b,Ne.symm a,twice i w]

def controlled (s : (Word n × Bool) × Bool) : (Word n × Bool) × Bool :=
  if s.2 then (swapBit i s.1,true) else s

theorem controlledTwice : Function.Involutive (controlled i) := by
  rintro ⟨x,b⟩
  cases b <;> simp [controlled,swapTwice i x]

/-- Sum out register and independent fair selector, using the inverse permutation. -/
def observed (w : Word n) :=
  (∑ b : Bool, ∑ r : Bool, p (controlled i ((w,r),b)).1.2) / 2

theorem halfBias (h : p true + p false = 1) (w : Word n) :
    observed p i w - 1 = if parity w then bias p / 2 else -(bias p / 2) := by
  unfold observed
  simp only [Fintype.sum_bool]
  change (p (parity w) + p (parity w) + (p true + p false)) / 2 - 1 = _
  unfold bias
  cases parity w <;> simp <;> linarith

theorem concealed (h : p true + p false = 1) :
    hidden (fun w => observed p i w - 1) 0 := by
  intro j w
  simp only [halfBias p i h,opposite]
  cases parity w <;> simp

theorem intermediate (h : p true + p false = 1) (ne : bias p ≠ 0) (w : Word n) :
    0 < |observed p i w - 1| ∧ |observed p i w - 1| < |bias p| := by
  rw [halfBias p i h]
  have a := abs_pos.mpr ne
  cases parity w <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)] <;> constructor <;> linarith
end
end DeepThought.HiddenTransfer
