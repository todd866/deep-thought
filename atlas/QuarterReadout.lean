import QuarterWinding
import QuarterSpeed

namespace DeepThought.QuarterReadout
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterWinding
open DeepThought.QuarterSpeed
noncomputable section
variable {c : ℝ}

def signal (t : ℝ) (A : M) : ℂ :=
  ↑(x A - z A - t*(y A-z A)/2) +
    ↑(((1-t)+t*Real.sqrt 3/2)*(y A-z A)) * Complex.I

theorem measured (A : M) : signal 1 A = ↑(u A) + ↑(v A)*Complex.I := by
  unfold signal u v
  push_cast
  ring

theorem live (hc : 0 < c) (A : X c) (t : unitInterval) : signal t A.val ≠ 0 := by
  have h : 0 < 1-(t:ℝ)+(t:ℝ)*Real.sqrt 3/2 := by
    have e := t.property.1
    have f := t.property.2
    rcases e.eq_or_lt with z|p
    · rw [← z]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr f) (by positivity)
  intro eq
  have a := congrArg Complex.re eq
  have b := congrArg Complex.im eq
  simp [signal] at a b
  have s : y A.val = z A.val := sub_eq_zero.mp (b.resolve_left h.ne')
  have p : x A.val = z A.val := by rw [s] at a; simpa [sub_eq_zero] using a
  have r := radius A.val A.property.2.1
  simp [u,v,p,s] at r
  have d : 0 ≤ defect A.val := by unfold defect; positivity
  linarith [A.property.2.2]

def normal (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖:ℂ),by
    change w / (‖w‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hw),div_self (norm_pos_iff.mpr hw).ne']⟩

def turn (hc : 0 < c) : C(unitInterval × X c,Circle) where
  toFun p := normal _ (live hc p.2 p.1)
  continuous_toFun := by
    have h : Continuous (fun p : unitInterval × X c => signal p.1 p.2.val) := by
      have hv : Continuous (fun p : unitInterval × X c => p.2.val) :=
        continuous_subtype_val.comp continuous_snd
      have ht : Continuous (fun p : unitInterval × X c => (p.1:ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have elt (i j : Fin 3) : Continuous (fun p : unitInterval × X c => p.2.val i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hv)
      have cx := (((elt 0 0).add (elt 1 1)).add (elt 2 2)).div_const 3
      have cy := (((elt 0 1).add (elt 1 2)).add (elt 2 0)).div_const 3
      have cz := (((elt 0 2).add (elt 1 0)).add (elt 2 1)).div_const 3
      have a := (cx.sub cz).sub ((ht.mul (cy.sub cz)).div_const 2)
      have b := ((continuous_const.sub ht).add ((ht.mul continuous_const).div_const 2) :
        Continuous (fun p => 1-(p.1:ℝ)+(p.1:ℝ)*Real.sqrt 3/2)).mul (cy.sub cz)
      exact (Complex.continuous_ofReal.comp a).add
        ((Complex.continuous_ofReal.comp b).mul continuous_const)
    apply Continuous.subtype_mk
    exact h.div (Complex.continuous_ofReal.comp h.norm)
      (fun p => by exact_mod_cast (norm_pos_iff.mpr (live hc p.2 p.1)).ne')

theorem onRim (hc : 0 < c) (cap : c ≤ 1/4) (a : Circle) :
    turn hc (0,(point cap a).val) = a := by
  let A := (point cap a).val
  have e : signal 0 A.val = dir A.val := by
    have f : avg A.val = A.val := (point cap a).property.1
    rw [form A.val f]
    apply Complex.ext <;> simp [signal,dir,x,y,z,circ] <;> ring
  apply Subtype.ext
  change signal 0 A.val / (‖signal 0 A.val‖:ℂ) = (a:ℂ)
  rw [e]
  exact recover cap a

def read (hc : 0 < c) (t : unitInterval) : C(X c,Circle) :=
  ⟨fun A => turn hc (t,A),(turn hc).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem phaseModel (hc : 0 < c) (cap : c ≤ 1/4) :
    ∃ e : ContinuousMap.HomotopyEquiv (X c) Circle, e.toFun = read hc 1 := by
  obtain ⟨home,ev⟩ := pointModel cap
  obtain ⟨g,⟨H⟩,hg⟩ := strongRetract hc
  let j : C(Circle,X c) := ⟨fun a => (home a).val,continuous_subtype_val.comp home.continuous⟩
  have eq : (read hc 0).comp j = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro a
    change turn hc (0,(home a).val) = a
    rw [ev]
    exact onRim hc cap a
  have back : j.comp ((read hc 0).comp g) = g := by
    apply ContinuousMap.ext
    intro A
    obtain ⟨a,h⟩ := home.surjective ⟨g A,hg A⟩
    have ha : j a = g A := congrArg Subtype.val h
    change j (read hc 0 (g A)) = g A
    rw [← ha,show read hc 0 (j a) = a from DFunLike.congr_fun eq a]
  have slide : (read hc 0).Homotopic (read hc 1) :=
    ⟨{ toFun := turn hc
       continuous_toFun := (turn hc).continuous
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  have move : (ContinuousMap.id _).Homotopic g := ⟨H.toHomotopy⟩
  refine ⟨⟨read hc 1,j,?_,?_⟩,rfl⟩
  · have p := (ContinuousMap.Homotopic.refl j).comp (slide.symm.comp move)
    rw [back] at p
    exact p.trans move.symm
  · have p := slide.symm.comp (ContinuousMap.Homotopic.refl j)
    rwa [eq] at p

theorem loopBijection (hc : 0 < c) (cap : c ≤ 1/4) (A : X c) :
    Function.Bijective (FundamentalGroup.map (read hc 1) A) := by
  obtain ⟨e,h⟩ := phaseModel hc cap
  rw [← h]
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let F := E.fullyFaithfulFunctor
  constructor
  · intro a b eq
    have p : E.functor.map a.asHom = E.functor.map b.asHom :=
      congrArg CategoryTheory.End.asHom eq
    exact congrArg CategoryTheory.End.of (F.map_injective p)
  · intro b
    let x := FundamentalGroupoid.mk A
    let y := E.functor.obj x
    let a : CategoryTheory.End y := b
    exact ⟨CategoryTheory.End.of (F.preimage a.asHom),
      congrArg CategoryTheory.End.of (F.map_preimage a.asHom)⟩

end
end DeepThought.QuarterReadout
