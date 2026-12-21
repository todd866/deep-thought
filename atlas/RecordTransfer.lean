import RecordDivergence
namespace DeepThought.RecordTransfer
open DeepThought.RecordDivergence Finset Real
noncomputable section
variable {X : Type} (p : Bool → ℝ)
def resource := term (p true) (1/2) + term (p false) (1/2)
theorem nonnegative (hp : ∀ b, 0 ≤ p b) (h : p true + p false = 1) :
    0 ≤ resource p := by
  have a := aggregate univ p (fun _ => 1/2) hp (fun _ => by norm_num)
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,h] at a
  norm_num [resource,term] at a ⊢
  exact a

/- T maps an output pair back to its unique input pair. -/
variable (T : Equiv.Perm (X × Bool))
def label (x : X) (b : Bool) := (T (x,b)).2
def density (x : X) := p (label T x true) + p (label T x false)
def mixed (x : X) : ℝ := if label T x true = label T x false then 0 else 1

theorem localBalance (h : p true + p false = 1) (x : X) :
    term (density p T x) 1 + mixed T x * resource p =
      ∑ b, term (p (label T x b)) (1/2) := by
  rw [Fintype.sum_bool]
  unfold mixed density resource
  cases label T x true <;> cases label T x false <;>
    simp [h,show p false + p true = 1 by linarith,term,div_eq_mul_inv] <;>
    ring_nf

theorem decodable : (∀ x, mixed T x = 0) ↔
    ∃ read : X → Bool, ∀ x b, read x = label T x b := by
  constructor
  · intro h
    refine ⟨fun x => label T x true, fun x b => ?_⟩
    cases b
    · simpa [mixed] using h x
    rfl
  rintro ⟨read,h⟩ x
  simp [mixed,← h]

variable [Fintype X]
theorem total (f : Bool → ℝ) :
    ∑ x, ∑ b, f (label T x b) = (Fintype.card X : ℝ) * (f true + f false) := by
  have a := Equiv.sum_comp T (fun z => f z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at a
  simpa [label,Fintype.sum_bool,mul_add] using a

theorem normalized (h : p true + p false = 1) :
    ∑ x, density p T x = (Fintype.card X : ℝ) := by
  simpa [density,Fintype.sum_bool,h] using total T p

def output := ∑ x, term (density p T x) 1
theorem balance (h : p true + p false = 1) :
    output p T + (∑ x, mixed T x) * resource p = (Fintype.card X : ℝ) * resource p := by
  unfold output
  rw [sum_mul,← sum_add_distrib]
  simp_rw [localBalance p T h]
  exact total T (fun b => term (p b) (1/2))

theorem upper (hp : ∀ b, 0 ≤ p b) (h : p true + p false = 1) :
    output p T ≤ (Fintype.card X : ℝ) * resource p := by
  rw [← balance p T h]
  exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun x _ => by unfold mixed; split <;> norm_num)
    (nonnegative p hp h))

theorem optimal (h : p true + p false = 1) (pos : 0 < resource p) :
    output p T = (Fintype.card X : ℝ) * resource p ↔
      ∃ read : X → Bool, ∀ x b, read x = label T x b := by
  rw [← decodable,← balance p T h]
  have nn (x : X) (_ : x ∈ univ) : 0 ≤ mixed T x := by unfold mixed; split <;> norm_num
  simp [mul_eq_zero,pos.ne',sum_eq_zero_iff_of_nonneg nn]

/-- Count decoding errors when the inputs are tested uniformly. -/
def errors (read : X → Bool) (x : X) : ℝ :=
  ∑ b, if read x = label T x b then (0 : ℝ) else 1

omit [Fintype X] in
theorem errorFloor (read : X → Bool) (x : X) : mixed T x ≤ errors T read x := by
  unfold mixed errors
  rw [Fintype.sum_bool]
  cases read x <;> cases label T x true <;> cases label T x false <;> norm_num

omit [Fintype X] in
theorem attain (x : X) : errors T (fun y => label T y true) x = mixed T x := by
  simp [errors,mixed]

theorem best : IsLeast (Set.range (fun read => ∑ x, errors T read x)) (∑ x, mixed T x) := by
  constructor
  · exact ⟨fun y => label T y true, by simp_rw [attain]⟩
  rintro _ ⟨read,rfl⟩
  exact sum_le_sum fun x _ => errorFloor T read x

theorem fraction [Nonempty X] (h : p true + p false = 1) :
    output p T / Fintype.card X =
    (1 - 2 * ((∑ x, mixed T x) / (2 * Fintype.card X))) * resource p := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [balance p T h]
end
end DeepThought.RecordTransfer
