import QuarterLoop
namespace DeepThought.QuarterWinding
open DeepThought.QuarterCircle DeepThought.QuarterLoop
noncomputable section
variable {c : ℝ}

def floor3 (u : ℂ) := min u.re (min u.im 0)
def width (u : ℂ) := u.re + u.im - 3 * floor3 u
def ray (u : ℂ) : M := circ ((u.re-floor3 u)/width u)
  ((u.im-floor3 u)/width u) ((0-floor3 u)/width u)
def dir (A : M) : ℂ := ⟨A 0 0 - A 0 2, A 0 1 - A 0 2⟩

theorem widthPos (u : ℂ) (ne : u ≠ 0) : 0 < width u := by
  have a : floor3 u ≤ u.re := min_le_left _ _
  have b : floor3 u ≤ u.im := (min_le_right _ _).trans (min_le_left _ _)
  have d : floor3 u ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  unfold width
  by_contra! bad
  apply ne
  apply Complex.ext <;> simp <;> linarith

theorem hits (cap : c ≤ 1/4) (u : Circle) : ∃ A ∈ rim c, A.val = ray u := by
  have p := widthPos _ (Circle.coe_ne_zero u)
  apply (perimeter cap _ _ _).mpr
  constructor
  · rw [← add_div, ← add_div, div_eq_iff p.ne']
    unfold width
    ring
  · rw [min_div_div_right p.le,min_div_div_right p.le,
        min_sub_sub_right,min_sub_sub_right]
    simp [floor3]

def point (cap : c ≤ 1/4) (u : Circle) : rim c :=
  ⟨(hits cap u).choose,(hits cap u).choose_spec.1⟩

theorem pointVal (cap : c ≤ 1/4) (u : Circle) : (point cap u).val.val = ray u :=
  (hits cap u).choose_spec.2

theorem readRay (u : ℂ) : dir (ray u) = u / (width u : ℂ) := by
  apply Complex.ext <;> simp [dir,ray,circ,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring

theorem recover (cap : c ≤ 1/4) (u : Circle) :
    let v := dir (point cap u).val.val
    v / (‖v‖ : ℂ) = u := by
  dsimp only
  rw [pointVal,readRay,norm_div,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (widthPos _ (Circle.coe_ne_zero u))]
  have ne : (width u : ℂ) ≠ 0 := by exact_mod_cast (widthPos _ (Circle.coe_ne_zero u)).ne'
  push_cast
  field_simp

theorem restore (A : rim c) : width (dir A.val.val) = 1 ∧
    ray (dir A.val.val) = A.val.val := by
  let B := A.val.val
  have m : min (B 0 0) (min (B 0 1) (B 0 2)) = 0 := A.property.2
  have e : floor3 (dir B) = 0-B 0 2 := by
    rw [← m]
    unfold floor3 dir
    simp only
    rw [← min_sub_sub_right,← min_sub_sub_right,sub_self]
  have w : width (dir B) = 1 := by
    unfold width
    rw [e]
    simp only [dir]
    linarith [show B 0 0+B 0 1+B 0 2 = 1 from A.val.property.2.1 0]
  refine ⟨w,?_⟩
  change ray (dir B) = B
  unfold ray
  rw [w,e]
  simp only [dir,div_one,sub_sub_sub_cancel_right,sub_zero,sub_sub_cancel]
  exact (form B A.property.1).symm

theorem scaleRay (u : ℂ) (a : ℝ) (ha : 0 < a) : ray (u / (a:ℂ)) = ray u := by
  have e : floor3 (u / (a:ℂ)) = floor3 u / a := by
    simp [floor3,Complex.div_ofReal_re,Complex.div_ofReal_im,
      ← min_div_div_right ha.le]
  have w : width (u / (a:ℂ)) = width u / a := by
    unfold width
    rw [e,Complex.div_ofReal_re,Complex.div_ofReal_im]
    ring
  unfold ray
  rw [e,w,Complex.div_ofReal_re,Complex.div_ofReal_im]
  congr 1 <;> simp only [← sub_div,zero_sub,← neg_div] <;>
    exact div_div_div_cancel_right₀ ha.ne' _ _

theorem pointModel (cap : c ≤ 1/4) : ∃ e : Circle ≃ₜ rim c, ∀ u, e u = point cap u := by
  have inj : Function.Injective (point cap) := by
    intro u v h
    apply Subtype.ext
    simpa only [h,recover cap v] using (recover cap u).symm
  have sur : Function.Surjective (point cap) := by
    intro A
    let u := dir A.val.val
    have ne : u ≠ 0 := by
      have w : width u = 1 := (restore A).1
      intro h
      simp [h,width,floor3] at w
    have pos := norm_pos_iff.mpr ne
    let v : Circle := ⟨u / (‖u‖:ℂ),by
      change u / (‖u‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos pos,div_self pos.ne']⟩
    refine ⟨v,Subtype.ext (Subtype.ext ?_)⟩
    rw [pointVal]
    exact (scaleRay u _ pos).trans (restore A).2
  let f := Equiv.ofBijective (point cap) ⟨inj,sur⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := f) ?_,fun _ => rfl⟩
  change Continuous (point cap)
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous fun u => (point cap u).val.val
  simp_rw [pointVal]
  have ne (u : Circle) : width u ≠ 0 := (widthPos _ (Circle.coe_ne_zero u)).ne'
  have fl : Continuous (fun u : Circle => floor3 u) := by unfold floor3; fun_prop
  have wd : Continuous (fun u : Circle => width u) := by unfold width; fun_prop
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ray,circ] <;> fun_prop (disch := exact ne _)

theorem circleModel (cap : c ≤ 1/4) : Nonempty (Circle ≃ₜ rim c) :=
  ⟨(pointModel cap).choose⟩

theorem model (hc : 0 < c) (cap : c ≤ 1/4) :
    Nonempty (ContinuousMap.HomotopyEquiv (X c) (AddCircle (1:ℝ))) := by
  obtain ⟨g,⟨H⟩,hg⟩ := strongRetract hc
  let f : C(X c,rim c) := ⟨fun A => ⟨g A,hg A⟩,g.continuous.subtype_mk _⟩
  let j : C(rim c,X c) := ⟨Subtype.val,continuous_subtype_val⟩
  have eq : f.comp j = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro A
    exact Subtype.ext ((H.map_one_left A.val).symm.trans (H.eq_fst 1 A.property))
  let e : ContinuousMap.HomotopyEquiv (X c) (rim c) :=
    ⟨f,j,⟨H.toHomotopy.symm⟩,by rw [eq]⟩
  obtain ⟨home⟩ := circleModel cap
  exact ⟨e.trans (home.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm).toHomotopyEquiv⟩

open CategoryTheory in
theorem winding (hc : 0 < c) (cap : c ≤ 1/4) (A : X c) :
    Nonempty (FundamentalGroup (X c) A ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := model hc cap
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let x := FundamentalGroupoid.mk A
  let y := E.functor.obj x
  let iso : End x ≃* End y := {
    toFun := fun a => End.of (E.functor.map a.asHom)
    invFun := fun b => End.of (E.fullyFaithfulFunctor.preimage b.asHom)
    left_inv := fun a => congrArg End.of (E.fullyFaithfulFunctor.preimage_map a.asHom)
    right_inv := fun b => congrArg End.of (E.fullyFaithfulFunctor.map_preimage b.asHom)
    map_mul' := fun a b => congrArg End.of (E.functor.map_comp b.asHom a.asHom)
  }
  exact ⟨iso.trans (AddCircle.windingNumberIso y.as)⟩

theorem infiniteFiber (hc : 0 < c) (cap : c ≤ 1/4) (A : X c)
    {R : Type} [Finite R] (record : FundamentalGroup (X c) A → R) :
    ∃ r : R, Infinite (record ⁻¹' {r}) := by
  obtain ⟨iso⟩ := winding hc cap A
  have : Infinite (FundamentalGroup (X c) A) :=
    Infinite.of_injective (fun n : ℤ => iso.symm (Multiplicative.ofAdd n))
      (iso.symm.injective.comp Multiplicative.ofAdd.injective)
  exact Finite.exists_infinite_fiber record

end
end DeepThought.QuarterWinding
