import Mathlib

namespace DeepThought.StationaryTape
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
abbrev Tape := ℤ → Bool
def coin : Measure Bool := Measure.uniformOfFinset Finset.univ
theorem mass (b : Bool) : coin {b} = (2:ℝ≥0∞)⁻¹ := by
  cases b <;> norm_num [coin,Measure.uniformOfFinset_apply,Finset.filter_insert,Finset.filter_singleton,one_div]

instance fair : IsProbabilityMeasure coin := by
  constructor
  rw [show (Set.univ : Set Bool) = {true} ∪ {false} by
    ext b; cases b <;> simp,measure_union (by simp) (by simp)]
  rw [mass,mass,← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by simp)]

def law : Measure Tape := Measure.infinitePi fun _ : ℤ => coin
instance probability : IsProbabilityMeasure law := by unfold law; infer_instance

def step (x : Tape) (i : ℤ) := x (i+1)
def back (x : Tape) (i : ℤ) := x (i-1)

theorem reversible (x : Tape) : back (step x) = x ∧ step (back x) = x := by
  constructor <;> funext i <;> simp [back,step]

theorem stationary : MeasurePreserving step law law := by
  refine ⟨by unfold step; fun_prop,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => coin)
    (f := fun i => i+1) (by intro a b h; dsimp at h; omega)

theorem position (x : Tape) (k : ℕ) (i : ℤ) : (step^[k] x) i = x (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,ih]
    congr 1
    omega

def history (n : ℕ) (x : Tape) (i : Fin n) := (step^[i.val] x) 0
def archive (n : ℕ) (x : Tape) (i : Fin n) := x ((i.val : ℤ)-n)

theorem recover (n : ℕ) (x : Tape) : archive n (step^[n] x) = history n x := by
  funext i
  simp [archive,history,position]

theorem words (n : ℕ) (w : Fin n → Bool) :
    law {x | history n x = w} = (2:ℝ≥0∞)⁻¹ ^ n := by
  let J : Fin n → ℤ := fun i => i.val
  have hj : Function.Injective J := by
    intro a b h
    apply Fin.ext
    exact_mod_cast (show (a.val : ℤ) = b.val from h)
  have hh : history n = fun x i => x (J i) := by funext x i; simp [history,position,J]
  have hm : Measurable (history n) := by rw [hh]; fun_prop
  have eq : Measure.map (history n) law = Measure.infinitePi (fun _ : Fin n => coin) := by
    rw [hh]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => coin) hj
  change law (history n ⁻¹' {w}) = _
  rw [← Measure.map_apply hm (measurableSet_singleton w),eq]
  have he : ({w} : Set (Fin n → Bool)) =
      (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).pi (fun i => {w i}) := by
    ext y
    simp [Set.mem_pi,funext_iff]
  rw [he,Measure.infinitePi_pi _ (by intros; simp)]
  simp [mass]

theorem noAge {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (ht : MeasurePreserving T μ μ) (A : Ω → ℕ) (hm : Measurable A)
    (inc : ∀ᵐ x ∂μ, A x < A (T x)) : False := by
  have bound (k : ℕ) : ∀ᵐ x ∂μ, k ≤ A (T^[k] x) := by
    induction k with
    | zero => exact Eventually.of_forall fun x => Nat.zero_le _
    | succ k ih =>
      filter_upwards [ih,(ht.iterate k).quasiMeasurePreserving.ae inc] with x hx hi
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hx hi)
  have null (k : ℕ) : μ {x | A x = k} = 0 := by
    have h : MeasurableSet {x | A x = k} := measurableSet_eq_fun hm measurable_const
    rw [← (ht.iterate (k+1)).measure_preimage h.nullMeasurableSet]
    have e : ∀ᵐ x ∂μ, A (T^[k+1] x) ≠ k := by
      filter_upwards [bound (k+1)] with x hx
      omega
    simpa [ae_iff,Set.preimage_ofPred_eq] using e
  have h := measure_iUnion_null null
  have cover : (⋃ k : ℕ, {x | A x = k}) = Set.univ := by ext; simp
  rw [cover,measure_univ] at h
  exact one_ne_zero h

theorem finiteMemory {M : Type} [Fintype M] (n : ℕ) (store : Tape → M)
    (read : M → Fin n → Bool) (ok : ∀ x, read (store (step^[n] x)) = history n x) :
    2^n ≤ Fintype.card M := by
  have surj : Function.Surjective read := by
    intro w
    let x : Tape := fun i => if h : i.toNat < n then w ⟨i.toNat,h⟩ else false
    refine ⟨store (step^[n] x),?_⟩
    rw [ok]
    funext i
    simp [history,position,x,i.isLt]
  simpa using Fintype.card_le_of_surjective read surj

def reflect (x : Tape) (i : ℤ) := x (-i)

theorem symmetry : MeasurePreserving reflect law law := by
  refine ⟨by unfold reflect; fun_prop,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => coin)
    (f := fun i => -i) (by intro a b h; dsimp at h; omega)

theorem reverseTime (x : Tape) :
    reflect (reflect x) = x ∧ reflect x 0 = x 0 ∧ reflect (step x) = back (reflect x) := by
  refine ⟨?_,by simp [reflect],?_⟩
  · funext i; simp [reflect]
  · funext i; simp only [reflect,step,back]; congr 1; omega

theorem noPreferredAge (A : Tape → ℕ) (hm : Measurable A) :
    ¬ ∀ᵐ x ∂law, A x < A (step x) := noAge stationary A hm

end
end DeepThought.StationaryTape
