import QuarterCircle
namespace DeepThought.QuarterLoop
open DeepThought.QuarterCircle
noncomputable section
variable {c : ℝ}

def good (c : ℝ) (A : M) := (∀ i j, 0 ≤ A i j) ∧ Rows A ∧ c ≤ A.det
abbrev X (c : ℝ) := {A : M // good c A}
def low (A : M) := min (A 0 0) (min (A 0 1) (A 0 2))
def rim (c : ℝ) : Set (X c) := {A | avg A.val = A.val ∧ low A.val = 0}

theorem invariant (A : M) : avg (avg A) = avg A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [avg,circ] <;> ring

theorem averageGood (A : X c) : good c (avg A.val) := by
  obtain ⟨nn,h,d⟩ := A.property
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [avg,circ] <;>
      exact div_nonneg (add_nonneg (add_nonneg (nn _ _) (nn _ _)) (nn _ _)) (by norm_num)
  · intro i
    fin_cases i <;> simp [avg,circ] <;> linarith [h 0,h 1,h 2]
  · rw [decomposition _ h]
    unfold defect
    exact d.trans (le_add_of_nonneg_right (by positivity))

theorem avgContinuous : Continuous avg := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [avg,circ] <;> fun_prop

def shift (A : M) (s : ℝ) : M :=
  Matrix.of fun i j => (A i j - s)/(1-3*s)

theorem form (A : M) (fix : avg A = A) : A = circ (A 0 0) (A 0 1) (A 0 2) := by
  rw [← fix]
  rfl

theorem scaleDet (A : M) (fix : avg A = A) (h : Rows A) (s : ℝ) (hs : 0 < 1-3*s) :
    (shift A s).det = (1/(1-3*s))^2 * A.det := by
  have e (x : ℝ) : (x-s)/(1-3*s) = (1-1/(1-3*s))/3+1/(1-3*s)*x := by
    rw [div_eq_mul_one_div]
    linear_combination (1/3 : ℝ) * (div_mul_cancel₀ (1:ℝ) hs.ne')
  have eq : shift A s = circ ((A 0 0-s)/(1-3*s)) ((A 0 1-s)/(1-3*s))
      ((A 0 2-s)/(1-3*s)) := by
    rw [form A fix]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [eq,e,e,e,radial _ _ _ _ (h 0),← form A fix]

theorem lower (A : M) (fix : avg A = A) (i j : Fin 3) : low A ≤ A i j := by
  rw [form A fix]
  fin_cases i <;> fin_cases j <;> simp [low,circ,min_le_iff]

theorem bounds (hc : 0 < c) (A : M) (ha : good c A) (fix : avg A = A)
    (t : unitInterval) : 0 ≤ (t:ℝ)*low A ∧ (t:ℝ)*low A ≤ low A ∧
      0 < 1-3*((t:ℝ)*low A) := by
  have nn : 0 ≤ low A := le_min (ha.1 _ _) (le_min (ha.1 _ _) (ha.1 _ _))
  have pos := hc.trans_le ha.2.2
  rw [form A fix] at pos
  have d : 0 < 1-3*low A := (radialEndpoint _ _ _ (ha.2.1 0) nn pos).1
  have le := mul_le_of_le_one_left nn t.property.2
  exact ⟨mul_nonneg t.property.1 nn,le,by linarith⟩

theorem shiftGood (hc : 0 < c) (A : M) (ha : good c A) (fix : avg A = A)
    (t : unitInterval) : good c (shift A ((t:ℝ)*low A)) := by
  obtain ⟨nn,le,d⟩ := bounds hc A ha fix t
  refine ⟨fun i j => div_nonneg (sub_nonneg.mpr (le.trans (lower A fix i j))) d.le,?_,?_⟩
  · intro i
    simp only [shift, Matrix.of_apply, ← add_div]
    rw [div_eq_iff d.ne']
    linarith [ha.2.1 i]
  · rw [scaleDet A fix ha.2.1 _ d]
    have big : 1 ≤ 1/(1-3*((t:ℝ)*low A)) := (le_div_iff₀ d).mpr (by linarith)
    exact ha.2.2.trans (le_mul_of_one_le_left (hc.le.trans ha.2.2) (one_le_pow₀ big))

theorem endShift (A : M) (fix : avg A = A) (nn : ∀ i j, 0 ≤ shift A (low A) i j) :
    avg (shift A (low A)) = shift A (low A) ∧ low (shift A (low A)) = 0 := by
  constructor
  · generalize low A = s
    rw [form A fix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [avg,circ,shift] <;> ring
  · apply le_antisymm _ (le_min (nn _ _) (le_min (nn _ _) (nn _ _)))
    have hit : ∃ j, low A = A 0 j := by
      unfold low
      rcases min_choice (A 0 0) (min (A 0 1) (A 0 2)) with h|h
      · exact ⟨0,h⟩
      rcases min_choice (A 0 1) (A 0 2) with e|e
      · exact ⟨1,h.trans e⟩
      · exact ⟨2,h.trans e⟩
    obtain ⟨j,h⟩ := hit
    have z : shift A (low A) 0 j = 0 := by simp [shift,← h]
    fin_cases j <;> simp_all only [Fin.zero_eta,Fin.mk_one,low,min_le_iff] <;> grind

theorem blendGood (A : X c) (t : unitInterval) :
    good c ((1-(t:ℝ)) • A.val + (t:ℝ) • avg A.val) := by
  have b := averageGood A
  refine ⟨?_,?_,A.property.2.2.trans (monotoneDet _ A.property.2.1 _ t.property)⟩
  · intro i j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (A.property.1 i j))
      (mul_nonneg t.property.1 (b.1 i j))
  · intro i
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (1-(t:ℝ)) * A.property.2.1 i + (t:ℝ) * b.2.1 i

theorem strongRetract (hc : 0 < c) :
    ∃ g : C(X c,X c), Nonempty ((ContinuousMap.id _).HomotopyRel g (rim c)) ∧
      ∀ A, g A ∈ rim c := by
  let B : unitInterval × X c → M := fun p => avg p.2.val
  have hv : Continuous (fun p : unitInterval × X c => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hb : Continuous B := avgContinuous.comp hv
  have ht : Continuous (fun p : unitInterval × X c => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  let slide : unitInterval × X c → X c := fun p =>
    ⟨_,blendGood p.2 p.1⟩
  have cs : Continuous slide := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub ht).smul hv).add (ht.smul hb)
  let f : C(X c,X c) := ⟨fun A => ⟨_,averageGood A⟩,
    (avgContinuous.comp continuous_subtype_val).subtype_mk _⟩
  have H : (ContinuousMap.id _).HomotopyRel f (rim c) := {
    toFun := slide
    continuous_toFun := cs
    map_zero_left := by intro A; apply Subtype.ext; simp [slide]
    map_one_left := by intro A; apply Subtype.ext; simp [slide,f]
    prop' := by
      intro t A ha
      apply Subtype.ext
      change (1-(t:ℝ)) • A.val + (t:ℝ) • avg A.val = A.val
      rw [ha.1,← add_smul,sub_add_cancel,one_smul]
  }
  let push : unitInterval × X c → X c := fun p =>
    ⟨_,shiftGood hc _ (averageGood p.2) (invariant _) p.1⟩
  have cp : Continuous push := by
    have cl : Continuous (fun p => low (B p)) := by unfold low; fun_prop
    have cm := ht.mul cl
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    have ce : Continuous (fun p => B p i j) := by fun_prop
    exact (ce.sub cm).div (continuous_const.sub (continuous_const.mul cm))
      (fun p => (bounds hc _ (averageGood p.2) (invariant _) p.1).2.2.ne')
  let g : C(X c,X c) := ⟨fun A => push (1,A), cp.comp (continuous_const.prodMk continuous_id)⟩
  have T : f.HomotopyRel g (rim c) := {
    toFun := push
    continuous_toFun := cp
    map_zero_left := by intro A; apply Subtype.ext; ext i j; simp [push,shift,f]
    map_one_left := by intro A; rfl
    prop' := by
      intro t A ha
      apply Subtype.ext
      ext i j
      simp [push,shift,ha.1,ha.2,f]
  }
  refine ⟨g,⟨H.trans T⟩,?_⟩
  intro A
  have eq : (g A).val = shift (avg A.val) (low (avg A.val)) := by simp [g,push]
  change avg (g A).val = (g A).val ∧ low (g A).val = 0
  rw [eq]
  exact endShift _ (invariant _) (eq ▸ (g A).property.1)

theorem perimeter (cap : c ≤ 1/4) (x y z : ℝ) :
    (∃ A ∈ rim c, A.val = circ x y z) ↔
      x+y+z = 1 ∧ min x (min y z) = 0 := by
  constructor
  · rintro ⟨A,ha,e⟩
    have h := A.property.2.1 0
    have m : low A.val = 0 := ha.2
    rw [e] at h m
    exact ⟨h,m⟩
  rintro ⟨h,m⟩
  have nn := m.ge
  simp only [le_min_iff] at nn
  have d : c ≤ (circ x y z).det := by
    apply cap.trans
    have a : x = 0 ∨ y = 0 ∨ z = 0 := by
      have b := m.le
      simp only [min_le_iff] at b
      rcases b with b|b|b
      · exact Or.inl (le_antisymm b nn.1)
      · exact Or.inr (Or.inl (le_antisymm b nn.2.1))
      · exact Or.inr (Or.inr (le_antisymm b nn.2.2))
    rcases a with a|a|a
    · have b : z = 1-y := by linarith
      rw [a,b]
      convert (show (1:ℝ)/4 ≤ (circ y (1-y) 0).det from by
        rw [edge]; exact le_add_of_nonneg_right (by positivity)) using 1
      simp [Matrix.det_fin_three,circ]
    · have b : z = 1-x := by linarith
      rw [a,b]
      convert (show (1:ℝ)/4 ≤ (circ x (1-x) 0).det from by
        rw [edge]; exact le_add_of_nonneg_right (by positivity)) using 1
      simp [Matrix.det_fin_three,circ]
    · have b : y = 1-x := by linarith
      rw [a,b,edge]
      exact le_add_of_nonneg_right (by positivity)
  have goodA : good c (circ x y z) := by
    refine ⟨?_,?_,d⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [circ] <;> linarith
    · intro i
      fin_cases i <;> simp [circ] <;> linarith
  refine ⟨⟨_,goodA⟩,⟨?_,m⟩,rfl⟩
  change avg (circ x y z) = circ x y z
  ext i j
  fin_cases i <;> fin_cases j <;> simp [avg,circ] <;> ring

end
end DeepThought.QuarterLoop
