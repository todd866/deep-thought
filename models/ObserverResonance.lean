import ObserverCoupling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace DeepThought.ObserverResonance

abbrev State := ℂ × ℂ
def pulse (l p : ℂ) (s : State) : State := (s.1+p,s.2+l*p)
def step (a b c : ℂ) (s : State) : State := (a*s.1,b*s.2+c*s.1)
def back (a b c : ℂ) (s : State) : State := (s.1/a,(s.2-c*(s.1/a))/b)
def readout (m : ℂ) (s : State) := s.2+m*s.1
def shear (k : ℂ) (s : State) : State := (s.1,s.2+k*s.1)

theorem reversible (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (s : State) :
    back a b c (step a b c s) = s ∧ step a b c (back a b c s) = s := by
  constructor <;> ext1 <;> simp [back,step,ha,hb] <;> field_simp; ring

theorem sensor (k m : ℂ) (s : State) :
    readout (m-k) (shear k s) = readout m s := by
  simp only [readout,shear]; ring

theorem drive (k l p : ℂ) (s : State) :
    pulse (l+k) p (shear k s) = shear k (pulse l p s) := by
  ext1 <;> simp [pulse,shear]; ring

theorem evolve (k a b c : ℂ) (s : State) :
    step a b (c+(a-b)*k) (shear k s) = shear k (step a b c s) := by
  ext1 <;> simp [step,shear]; ring

theorem adaptive {M : Type} (a b c l m k : ℂ) (act : M → ℂ → ℂ) (upd : M → ℂ → M)
    (n : ℕ) (s : State) (mem : M) :
    ObserverCoupling.interact (readout m) (fun z p => step a b c (pulse l p z))
      act upd n s mem =
    ObserverCoupling.interact (readout (m-k))
      (fun z p => step a b (c+(a-b)*k) (pulse (l+k) p z))
      act upd n (shear k s) mem := by
  apply ObserverCoupling.indistinguishable _ _ _ _ _ _ (fun x y => y = shear k x)
  · rintro x _ rfl
    exact (sensor k m x).symm
  · rintro x _ p rfl
    exact (congrArg (step a b _) (drive k l p x)).trans (evolve k a b c _)
  · rfl

def d0 (l m : ℂ) := l+m
def d1 (a b c l m : ℂ) := c+a*m+b*l

theorem experiment (a b c l m : ℂ) (s : State) :
    readout m (pulse l 1 s) - readout m s = d0 l m ∧
    readout m (step a b c (pulse l 1 s)) - readout m (step a b c s) = d1 a b c l m := by
  simp only [readout,step,pulse,d0,d1]; constructor <;> ring

theorem resonance (a c l m : ℂ) : d1 a a c l m - a*d0 l m = c := by
  unfold d0 d1; ring

theorem ambiguity (a b c : ℂ) (hne : a ≠ b) :
    c+(a-b)*(-c/(a-b)) = 0 := by
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  ring

theorem complete (a b c l m C L M : ℂ) (now : d0 l m = d0 L M)
    (later : d1 a b c l m = d1 a b C L M) :
    ∃ k : ℂ, C = c+(a-b)*k ∧ L = l+k ∧ M = m-k := by
  unfold d0 at now
  unfold d1 at later
  refine ⟨L-l, ?_, by ring, ?_⟩
  · linear_combination a * now - later
  · linear_combination -now

def residual (a b c l m : ℂ) := d1 a b c l m - a * d0 l m

theorem bias (a b c l m : ℂ) : residual a b c l m = c+(b-a)*l := by
  unfold residual d0 d1
  ring

theorem detuning (a b c l m : ℂ) :
    ‖residual a b c l m - c‖ = ‖b-a‖ * ‖l‖ := by
  rw [bias, add_sub_cancel_left, norm_mul]

theorem twoSettings (a b u v c l m r : ℂ) (diff : b-a ≠ v-u) :
    ((b-a)*residual u v c l r - (v-u)*residual a b c l m) /
      ((b-a)-(v-u)) = c := by
  rw [bias, bias, div_eq_iff (sub_ne_zero.mpr diff)]
  ring

theorem swap (a b c l m r : ℂ) :
    (residual a b c l m + residual b a c l r)/2 = c := by
  rw [bias,bias]
  ring

end DeepThought.ObserverResonance
