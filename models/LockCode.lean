import LockRelative

/-! Binary phases seen up to an unknown common rotation.
One of the observed oscillators can serve as an internal reference.
Exactly one bit of the full alphabet is lost. -/
namespace DeepThought.LockCode
open Real LockBudget
noncomputable section
variable {d : ℕ} {I : Type*}

abbrev Word (d : ℕ) := Bool × (Fin d → Bool)
abbrev Picture (d : ℕ) := (ℝ × ℝ) × (Fin d → ℝ × ℝ)

def point (a : ℝ) : ℝ × ℝ := (cos a, sin a)
def view (b : Word d) (a : ℝ) : Picture d :=
  (point (centre b.1 + a),fun i => point (centre (b.2 i) + a))

def relative (b : Word d) : Fin d → Bool := fun i => decide (b.2 i ≠ b.1)
def compareToFirst (p : Picture d) : Fin d → Bool :=
  fun i => decide ((p.2 i).1 * p.1.1 + (p.2 i).2 * p.1.2 < 0)

theorem decode (b : Word d) (a : ℝ) :
    compareToFirst (view b a) = relative b := by
  funext i
  unfold compareToFirst view point relative
  dsimp only
  rw [← cos_sub,add_sub_add_right_eq_sub]
  cases b.1 <;> cases b.2 i <;> norm_num [centre]

theorem normal (b : Word d) :
    view b (-centre b.1) = view (false, relative b) 0 := by
  apply Prod.ext
  · simp [view,centre]
  · funext i
    change point (centre (b.2 i) + -centre b.1) = point (centre (relative b i) + 0)
    unfold relative
    cases b.1 <;> cases b.2 i <;> simp [point,centre]

def Recovers (write : I → Word d) : Prop :=
  ∃ read : Picture d → I, ∀ i a, read (view (write i) a) = i

theorem criterion [Nonempty I] (write : I → Word d) :
    Recovers write ↔ Function.Injective (relative ∘ write) := by
  constructor
  · rintro ⟨read,ok⟩ i j equal
    change relative (write i) = relative (write j) at equal
    have h (k : I) := ok k (-centre (write k).1)
    simp_rw [normal] at h
    exact (h i).symm.trans (by rw [equal,h])
  · intro inj
    refine ⟨Function.invFun (relative ∘ write) ∘ compareToFirst,fun i a => ?_⟩
    rw [Function.comp_apply,decode]
    exact Function.leftInverse_invFun inj i

theorem ceiling [Fintype I] [Nonempty I] {write : I → Word d} (h : Recovers write) :
    Fintype.card I ≤ 2^d := by
  rw [← count]
  exact Fintype.card_le_of_injective _ ((criterion write).mp h)

theorem attain (d : ℕ) : Recovers (fun b : Fin d → Bool => (false,b)) := by
  refine ⟨compareToFirst,fun b a => ?_⟩
  rw [decode]
  funext i
  simp [relative]

end
end DeepThought.LockCode
