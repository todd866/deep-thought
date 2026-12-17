import Ontology
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace DeepThought.Pointer
noncomputable section

/-- On either side of any nonempty cut the all-zero and all-one words
span the support. These are their labels in the compressed basis. -/
def amp (a b : ℝ) (z : ℂ) (i j : Bool) : ℂ :=
  if i = j then (if i then a*z else b) else 0

def marginal (a b : ℝ) (z : ℂ) (i j : Bool) :=
  ∑ t : Bool, amp a b z i t * star (amp a b z j t)

theorem blind (a b : ℝ) (z : ℂ) (h : z * star z = 1) :
    marginal a b z = marginal a b 1 := by
  funext i j
  cases i <;> cases j <;> simp [marginal,amp]
  calc
    _ = (a:ℂ)^2 * (z * (starRingEnd ℂ) z) := by ring
    _ = _ := by simp [show z * (starRingEnd ℂ) z = 1 from h, sq]

/-- Full joint pointer probabilities do not determine squared overlap. -/
def pointer (a b : ℝ) (z : ℂ) (i j : Bool) :=
  Complex.normSq (amp a b z i j)

def visibilitySq (a b : ℝ) (z : ℂ) :=
  Complex.normSq ((a:ℂ)*b*(1+z))

theorem ambiguity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ¬ Ontology.Determines (fun z : {z : ℂ // z * star z = 1} =>
      (marginal a b z.val, pointer a b z.val)) (fun z => visibilitySq a b z.val) := by
  intro h
  have eq : pointer a b 1 = pointer a b (-1) := by
    funext i j
    cases i <;> cases j <;> simp [pointer,amp]
  have m := blind a b (-1) (by simp)
  have bad := h ⟨1,by simp⟩ ⟨-1,by simp⟩ (Prod.ext m.symm eq)
  change visibilitySq a b 1 = visibilitySq a b (-1) at bad
  simp [visibilitySq,Complex.normSq_apply] at bad
  exact bad.elim ha.ne' hb.ne'

theorem trade (a b : ℝ) (normal : a^2+b^2=1) :
    (a^2-b^2)^2 + (2*a*b)^2 = 1 := by
  calc
    _ = (a^2+b^2)^2 := by ring
    _ = 1 := by rw [normal]; norm_num

theorem parityReadout (a b : ℝ) (z : ℂ) (h : Complex.normSq z = 1) :
    visibilitySq a b z = 2*(a*b)^2 + a*b*(2*a*b*z.re) := by
  unfold visibilitySq
  simp [Complex.normSq_apply] at h ⊢
  linear_combination (a*b)^2*h

end
end DeepThought.Pointer

namespace DeepThought.Pointer

/-- Integrated transfers along A→B→C→A. Only A exchanges with the exterior.
A negative value reverses the corresponding arrow. -/
def balance (p : ℝ × ℝ × ℝ × ℝ) :=
  let (x,y,z,out) := p
  (z-x-out,x-y,y-z)

theorem exportFixed : Ontology.Determines balance (fun p => p.2.2.2) := by
  rintro ⟨x,y,z,e⟩ ⟨a,b,c,f⟩ h
  simp only [balance,Prod.mk.injEq] at h
  dsimp
  linarith

theorem circulation (x y z e k : ℝ) :
    balance (x+k,y+k,z+k,e) = balance (x,y,z,e) := by
  simp only [balance,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem internalHidden : ¬ Ontology.Determines balance (fun p => p.1) := by
  intro h
  have bad := h _ _ (circulation 0 0 0 0 1)
  norm_num at bad

end DeepThought.Pointer

namespace DeepThought.Pointer

/-- An arbitrarily large word and a mask remain jointly recoverable.
Only the second coordinate is exposed to the reader. -/
def masked {W : Type} (feature : W → Bool) (p : W × Bool) :=
  (p.1, Bool.xor (feature p.1) p.2)

theorem reverseMask {W : Type} (feature : W → Bool) (p : W × Bool) :
    masked feature (masked feature p) = p := by
  rcases p with ⟨w,b⟩
  unfold masked
  cases h : feature w <;> cases b <;> rfl

theorem allCompatible {W : Type} (feature : W → Bool) (w : W) (output : Bool) :
    ∃ mask, (masked feature (w,mask)).2 = output :=
  ⟨(masked feature (w,output)).2,congrArg Prod.snd (reverseMask feature (w,output))⟩

end DeepThought.Pointer
