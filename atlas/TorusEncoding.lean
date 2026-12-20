import PhaseCapacity
noncomputable section
namespace DeepThought.TorusEncoding
open CurvatureTable NormalBudget EconomicalEdge
abbrev Phases (k : ℕ) := Fin k → Circle

def turn (a : ℝ) (z : Circle) : ℂ := ((↑((2+a)/3 : ℝ)) : ℂ) * (z : ℂ)

theorem radius {a : ℝ} (ha : |a| ≤ 1) (z : Circle) : ‖turn a z‖ = (2+a)/3 := by
  rw [abs_le] at ha
  rw [turn,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < (2+a)/3)]

theorem recover {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {z w : Circle}
    (eq : turn a z = turn b w) : a = b ∧ z = w := by
  have h := congrArg norm eq
  rw [radius ha,radius hb] at h
  have e : a=b := by linarith
  subst b
  rw [abs_le] at ha
  have pos : 0 < (2+a)/3 := by linarith
  exact ⟨rfl,Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne') eq)⟩

theorem embed (k : ℕ) : ∃ f : Phases k → Vec (k+1),
    Continuous f ∧ Function.Injective f ∧ ∀ z i, |f z i| ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0,continuous_const,fun x y _ => ?_,by simp⟩
    funext i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨f,cont,inj,bd⟩ := ih
    let tail := fun z : Phases (k+1) => fun i : Fin k => z i.succ
    let u := fun z => turn (f (tail z) 0) (z 0)
    let g : Phases (k+1) → Vec (k+2) := fun z => Fin.cons (u z).re (Fin.cons (u z).im (fun i : Fin k => f (tail z) i.succ))
    have ct : Continuous tail := by unfold tail; fun_prop
    have cf := cont.comp ct
    have cu : Continuous u := by
      change Continuous (fun z => turn ((f ∘ tail) z 0) (z 0))
      unfold turn
      fun_prop
    refine ⟨g,?_,?_,?_⟩
    · apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => exact Complex.continuous_re.comp cu
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Complex.continuous_im.comp cu
        | succ j => exact (continuous_apply j.succ).comp cf
    · intro z w e
      have ep : u z = u w := Complex.ext (congrFun e 0) (congrFun e (Fin.succ 0))
      obtain ⟨a,b⟩ := recover (bd (tail z) 0) (bd (tail w) 0) ep
      have t : tail z = tail w := by
        apply inj
        ext j
        cases j using Fin.cases with
        | zero => exact a
        | succ j => exact congrFun e j.succ.succ
      funext i
      cases i using Fin.cases with
      | zero => exact b
      | succ j => exact congrFun t j
    · intro z i
      have le : ‖u z‖ ≤ 1 := by
        unfold u
        rw [radius (bd _ _)]
        linarith [(abs_le.mp (bd (tail z) 0)).2]
      cases i using Fin.cases with
      | zero => exact (Complex.abs_re_le_norm _).trans le
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (Complex.abs_im_le_norm _).trans le
        | succ j => exact bd _ j.succ

def coeff (d : ℕ) : ℝ := 1 / (6 * (d+1 : ℝ))

def rows {n : ℕ} (d : ℕ) (i : Fin n) : Vec (n+d) :=
  Fin.append (axis i 1) (fun _ => coeff d)

theorem read {n d : ℕ} (i : Fin n) (v : Vec n) (w : Vec d) :
    dot (rows d i) (Fin.append v w) = v i + ∑ j, coeff d * w j := by
  unfold rows dot
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  have e := project i 1 v
  rw [one_mul] at e
  unfold dot at e
  rw [e]

theorem hidden (n k : ℕ) :
    ∃ (a : Fin n → Vec (n+(k+1))) (b : Word n → Vec (n+(k+1)))
      (g : Phases k → Vec (n+(k+1))),
      (∀ i j, 0 ≤ a i j) ∧ (∀ x j, 0 ≤ b x j) ∧
      (∀ i x, dot (a i) (b x) = target x i) ∧
      Continuous g ∧ Function.Injective g ∧ (∀ z j, 0 < g z j) ∧
      ∀ i z, dot (a i) (g z) = 1 := by
  obtain ⟨f,cf,hf,bd⟩ := embed k
  let w := fun z j => 2 + f z j
  let cost := fun z => ∑ j, coeff (k+1) * w z j
  let g : Phases k → Vec (n+(k+1)) :=
    fun z => Fin.append (fun _ => 1-cost z) (w z)
  have pc : 0 < coeff (k+1) := by unfold coeff; positivity
  have small (z) : cost z < 1 := by
    have le : cost z ≤ ∑ _j : Fin (k+1), coeff (k+1)*3 := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ pc.le
      unfold w; linarith [(abs_le.mp (bd z j)).2]
    apply lt_of_le_of_lt le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coeff]
    field_simp
    linarith
  refine ⟨rows (k+1),fun x => Fin.append (target x) (fun _ => 0),g,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    cases j using Fin.addCases
    · simp [rows,axis]; split <;> norm_num
    · simpa [rows] using pc.le
  · intro x j
    cases j using Fin.addCases
    · simp [target]; split <;> norm_num
    · simp
  · intro i x; rw [read]; simp
  · apply continuous_pi
    intro j
    cases j using Fin.addCases <;> simp only [g,Fin.append_left,Fin.append_right,cost,w] <;> fun_prop
  · intro x y eq
    apply hf
    ext j
    have t := congrFun eq (Fin.natAdd n j)
    simpa [g,w] using t
  · intro z j
    cases j using Fin.addCases with
    | left i => simpa [g] using small z
    | right i =>
      simp only [g,Fin.append_right,w]
      linarith [(abs_le.mp (bd z i)).1]
  · intro i z
    unfold g
    rw [read]
    unfold cost
    ring

theorem affineFloor {n k r : ℕ} (a : Fin n → Vec r) (b : Word n → Vec r)
    (close : ∀ i x, |target x i - dot (a i) (b x)| < 1/2)
    (g : Phases k → Vec r) (silent : ∀ i z, dot (a i) (g z) = 1)
    (u v : Fin k → Vec r) (s t : Vec k)
    (cosine : ∀ i z, dot (u i) (g z) = s i + (z i : ℂ).re)
    (sine : ∀ i z, dot (v i) (g z) = t i + (z i : ℂ).im) :
    n+(k+k) ≤ r := by
  by_contra! small
  obtain ⟨c,_,⟨j,nz⟩,ann,_⟩ := kernel (Fin.append a (Fin.append u v)) Finset.univ
    (by simpa using small)
  let A := fun i : Fin n => c (Fin.castAdd (k+k) i)
  let B := fun i : Fin k => c (Fin.natAdd n (Fin.castAdd k i))
  let C := fun i : Fin k => c (Fin.natAdd n (Fin.natAdd k i))
  have rel (w : Vec r) :
      (∑ i, A i * dot (a i) w) +
      ((∑ i, B i * dot (u i) w) + ∑ i, C i * dot (v i) w) = 0 := by
    have h := ann w
    rw [Fin.sum_univ_add] at h
    simp only [Fin.append_left,Fin.append_right] at h
    rw [Fin.sum_univ_add (a:=k) (b:=k)] at h
    simpa only [Fin.append_left,Fin.append_right] using h
  have both (l : Fin k) : B l = 0 ∧ C l = 0 := by
    have test (z : Circle) :
        B l * (z : ℂ).re + C l * (z : ℂ).im = 0 := by
      let x : Phases k := fun i => if i=l then z else 1
      let y : Phases k := fun i => if i=l then -z else 1
      have h := rel (g x)
      have h' := rel (g y)
      simp_rw [silent,cosine,sine] at h h'
      have sub : (∑ i, (B i * (s i + (x i : ℂ).re) - B i * (s i + (y i : ℂ).re))) +
          (∑ i, (C i * (t i + (x i : ℂ).im) - C i * (t i + (y i : ℂ).im))) = 0 := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]; linarith
      rw [Finset.sum_eq_single l (fun i _ hi => by simp [x,y,hi]) (by simp),
          Finset.sum_eq_single l (fun i _ hi => by simp [x,y,hi]) (by simp)] at sub
      simp [x,y] at sub
      linarith
    exact ⟨by simpa using test 1,by simpa using test (Circle.exp (Real.pi/2))⟩
  have za := PhaseCapacity.independent close A (fun w => by
    simpa only [fun i => (both i).1,fun i => (both i).2,zero_mul,Finset.sum_const_zero,add_zero]
      using rel w)
  apply nz
  cases j using Fin.addCases with
  | left i => exact za i
  | right i =>
    cases i using Fin.addCases with
    | left l => exact (both l).1
    | right l => exact (both l).2

def rotate {k r : ℕ} (g : Phases k → Vec r) (inj : Function.Injective g)
    (w : Phases k) : Equiv.Perm (Set.range g) :=
  let E := Equiv.ofInjective g inj
  E.symm.trans ((Equiv.mulLeft w).trans E)

theorem reverse {k r : ℕ} (g : Phases k → Vec r) (inj : Function.Injective g)
    (w : Phases k) (v : Set.range g) : rotate g inj w⁻¹ (rotate g inj w v) = v := by
  let E := Equiv.ofInjective g inj
  change E (w⁻¹ * E.symm (E (w * E.symm v))) = v
  rw [E.symm_apply_apply,inv_mul_cancel_left,E.apply_symm_apply]

end DeepThought.TorusEncoding
