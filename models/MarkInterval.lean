import MarkTrap
import MarkWrite
import Mathlib.Topology.Homeomorph.Lemmas

/-! A continuous reversible write from one blank, followed by a
different fixed homeomorphism after disconnection. All memory states
remain inside [-1,1]. The inverse of storage is x ↦ x |x|. -/
namespace DeepThought.MarkInterval
open MarkTrap MarkRecurrence MarkWrite Set
noncomputable section

abbrev Memory := ↥(Set.Icc (-1 : ℝ) 1)

def blank : Memory := ⟨0,by constructor <;> norm_num⟩

theorem mark_mem (x : Memory) : mark x.val ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := x.property
  obtain ⟨h₁,h₂⟩ := h
  rcases le_total 0 x.val with e | e
  · constructor <;> nlinarith [mark_sq e,mark_nonneg e]
  · constructor <;> nlinarith [mark_neg_sq e,mark_nonpos e]

theorem unmark_mem (x : Memory) : unmark x.val ∈ Set.Icc (-1 : ℝ) 1 := by
  have bounds : |x.val| ≤ 1 := abs_le.mpr x.property
  apply abs_le.mp
  rw [unmark,abs_mul,abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) bounds).trans bounds

def hold : Memory ≃ₜ Memory where
  toFun x := ⟨mark x.val,mark_mem x⟩
  invFun x := ⟨unmark x.val,unmark_mem x⟩
  left_inv x := Subtype.ext (unmark_mark x.val)
  right_inv x := Subtype.ext (mark_unmark x.val)
  continuous_toFun := (continuous_mark.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_unmark.comp continuous_subtype_val).subtype_mk _

def slide (a x : ℝ) := x + a * (1 - |x|)

theorem increasing {a : ℝ} (h : |a| < 1) : StrictMono (slide a) := by
  intro x y e
  have dist : |a * (|y| - |x|)| < y - x := by
    rw [abs_mul]
    have upper := abs_abs_sub_abs_le y x
    rw [abs_of_pos (sub_pos.mpr e)] at upper
    exact (mul_le_mul_of_nonneg_left upper (abs_nonneg a)).trans_lt
      (mul_lt_of_lt_one_left (sub_pos.mpr e) h)
  unfold slide
  linarith [(abs_lt.mp dist).2]

theorem slide_mem {a : ℝ} (h : |a| < 1) (x : Memory) : slide a x.val ∈ Icc (-1 : ℝ) 1 := by
  have mono := (increasing h).monotone
  exact ⟨by simpa [slide] using mono x.property.1,by simpa [slide] using mono x.property.2⟩

def prepare (a : ℝ) (h : |a| < 1) : Memory ≃ₜ Memory := by
  let w := fun x : Memory => (⟨slide a x.val,slide_mem h x⟩ : Memory)
  have hc : Continuous (slide a) := by unfold slide; fun_prop
  have bij : Function.Bijective w := by
    constructor
    · exact fun _ _ e => Subtype.ext ((increasing h).injective (congrArg Subtype.val e))
    · intro y
      have hy : y.val ∈ Icc (slide a (-1)) (slide a 1) := by simp [slide]
      obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn hy
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  exact (isHomeomorph_iff_continuous_bijective.mpr
    (show Continuous w ∧ Function.Bijective w from
      ⟨(hc.comp continuous_subtype_val).subtype_mk _,bij⟩)).homeomorph w

def bias (b : Bool) (t : unitInterval) : ℝ := if b then t.val/2 else -t.val/2

theorem small (b : Bool) (t : unitInterval) : |bias b t| < 1 := by
  cases b <;> simp [bias,abs_div,abs_of_nonneg t.property.1] <;> linarith [t.property.2]

def gate (b : Bool) (t : unitInterval) := prepare (bias b t) (small b t)
def written (b : Bool) := gate b 1 blank

theorem start (b : Bool) (x : Memory) : gate b 0 x = x := by
  apply Subtype.ext
  change slide (bias b 0) x.val = x.val
  simp [slide,bias]

theorem moves {Y : Type*} [TopologicalSpace Y] {t : Y → unitInterval} {v : Y → Memory}
    (b : Bool) (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun p => gate b (t p) (v p)) := by
  have h : Continuous (fun p => slide (bias b (t p)) (v p).val) := by
    cases b <;> simp [slide,bias] <;> fun_prop
  exact h.subtype_mk (fun p => slide_mem (small b (t p)) (v p))

def writing (b : Bool) : Path blank (written b) where
  toFun t := gate b t blank
  source' := start b blank
  target' := rfl
  continuous_toFun := moves b continuous_id continuous_const

theorem encoded (b : Bool) : (written b).val = if b then 1/2 else -1/2 := by
  change slide (bias b 1) 0 = _
  simp [slide,bias]

end
end DeepThought.MarkInterval
