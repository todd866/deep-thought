import EconomicalEdge
import PhaseObstruction
noncomputable section
namespace DeepThought.PhaseCapacity
open CurvatureTable NormalBudget EconomicalEdge
variable {n r : ℕ} {a : Fin n → Vec r} {b : Word n → Vec r}

theorem independent (close : ∀ i x, |target x i - dot (a i) (b x)| < 1/2)
    (c : Vec n) (ann : ∀ v, ∑ i, c i * dot (a i) v = 0) : ∀ i, c i = 0 := by
  let x : Word n := fun i => decide (c i ≤ 0)
  let y : Word n := fun i => !(x i)
  let f := fun i => c i * dot (a i) (b x) - c i * dot (a i) (b y)
  have pos (i) (nz : c i ≠ 0) : 0 < f i := by
    obtain ⟨l,h⟩ := abs_lt.mp (close i x)
    obtain ⟨s,t⟩ := abs_lt.mp (close i y)
    unfold f
    rw [← mul_sub]
    rcases lt_or_gt_of_ne nz with d|d
    · have p : x i = true := by simp [x,d.le]
      simp [target,y,p] at l h s t
      exact mul_pos_of_neg_of_neg d (by linarith)
    · have p : x i = false := by simp [x,d]
      simp [target,y,p] at l h s t
      exact mul_pos d (by linarith)
  intro i
  by_contra nz
  have nn (j) : 0 ≤ f j := by
    by_cases z : c j = 0
    · simp [f,z]
    · exact (pos j z).le
  have p := Finset.sum_pos' (s:=Finset.univ) (fun j _ => nn j)
    ⟨i,Finset.mem_univ _,pos i nz⟩
  simp [f,Finset.sum_sub_distrib,ann] at p

theorem lower (close : ∀ i x, |target x i - dot (a i) (b x)| < 1/2)
    (f : Circle → Vec r) (cont : Continuous f)
    (sep : ∀ z, f z ≠ f (-z))
    (silent : ∀ i z, dot (a i) (f z) = dot (a i) (f 1)) : n+2 ≤ r := by
  by_contra! small
  obtain ⟨k,hk⟩ : ∃ k, f 1 k ≠ f (-1) k := by
    by_contra! h
    exact sep 1 (funext h)
  obtain ⟨z,eq⟩ := PhaseObstruction.antipode (fun z => f z k)
    ((continuous_apply k).comp cont)
  obtain ⟨l,hl⟩ : ∃ l, f z l ≠ f (-z) l := by
    by_contra! h
    exact sep z (funext h)
  let u : Fin (n+2) → Vec r := Fin.cons (axis k 1) (Fin.cons (axis l 1) a)
  obtain ⟨c,_,⟨j,nz⟩,ann,_⟩ := kernel u Finset.univ (by simpa using small)
  have rel (v) := ann v
  simp only [Fin.sum_univ_succ,u,Fin.cons_zero,Fin.cons_succ,project,one_mul] at rel
  have same (w : Circle) : c 0 * f w k + c (Fin.succ 0) * f w l =
      c 0 * f (-w) k + c (Fin.succ 0) * f (-w) l := by
    have h := rel (f w)
    have t := rel (f (-w))
    simp_rw [silent] at h t
    linarith
  have zl : c (Fin.succ 0) = 0 := by
    have t := same z
    rw [eq] at t
    exact (mul_eq_zero.mp (show c (Fin.succ 0) * (f z l - f (-z) l) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr hl)
  have zk : c 0 = 0 := by
    have t := same 1
    rw [zl] at t
    exact (mul_eq_zero.mp (show c 0 * (f 1 k - f (-1) k) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr hk)
  have rest := independent close (fun i => c i.succ.succ)
    (fun v => by simpa only [zk,zl,zero_mul,zero_add] using rel v)
  apply nz
  cases j using Fin.cases with
  | zero => exact zk
  | succ j => cases j using Fin.cases
              · exact zl
              · exact rest _

def gain (i : Fin n) : ℝ := if i.val = 0 then 1 else 2

def rows (i : Fin n) : Vec (n+2) := Fin.cons 1 (Fin.cons (gain i) (axis i 1))

def pack (x y : ℝ) (v : Vec n) : Vec (n+2) := Fin.cons x (Fin.cons y v)

theorem read (x y : ℝ) (v : Vec n) (i : Fin n) :
    dot (rows i) (pack x y v) = x + (gain i * y + v i) := by
  simp only [dot,rows,pack,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul]
  have h := project i 1 v
  rw [one_mul] at h
  unfold dot at h
  rw [h]

def X (z : Circle) := (2 + (z : ℂ).re)/12
def Y (z : Circle) := (2 + (z : ℂ).im)/12

def loop (n : ℕ) (z : Circle) : Vec (n+2) :=
  pack (X z) (Y z) (fun i => 1-X z-gain i*Y z)

theorem continuousLoop (n : ℕ) : Continuous (loop n) := by
  apply continuous_pi
  intro k
  cases k using Fin.cases with
  | zero => simp only [loop,pack,Fin.cons_zero,X]; fun_prop
  | succ k =>
    cases k using Fin.cases <;>
      simp only [loop,pack,Fin.cons_zero,Fin.cons_succ,X,Y] <;> fun_prop

theorem faithful (n : ℕ) : Function.Injective (loop n) := by
  intro z w h
  have x := congrFun h 0
  have y := congrFun h (Fin.succ 0)
  simp only [loop,pack,Fin.cons_zero,Fin.cons_succ,X,Y] at x y
  apply Subtype.ext
  exact Complex.ext (by linarith) (by linarith)

theorem positive (z : Circle) (k : Fin (n+2)) : 0 < loop n z k := by
  have r := Complex.abs_re_le_norm (z : ℂ)
  have s := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe,abs_le] at r s
  have x : 0 < X z ∧ X z ≤ 1/4 := by unfold X; constructor <;> linarith
  have y : 0 < Y z ∧ Y z ≤ 1/4 := by unfold Y; constructor <;> linarith
  cases k using Fin.cases with
  | zero => exact x.1
  | succ k =>
    cases k using Fin.cases with
    | zero => exact y.1
    | succ i =>
      simp only [loop,pack,Fin.cons_succ,gain]
      split <;> linarith

theorem constant (z : Circle) (i : Fin n) : dot (rows i) (loop n z) = 1 := by
  unfold loop
  rw [read]
  ring

def possible (n : ℕ) : Set ℕ := {r | ∃ (a : Fin n → Vec r)
    (b : Word n → Vec r) (f : Circle → Vec r),
    (∀ i k, 0 ≤ a i k) ∧ (∀ x k, 0 ≤ b x k) ∧
    (∀ i x, |target x i - dot (a i) (b x)| < 1/2) ∧
    Continuous f ∧ Function.Injective f ∧ (∀ z k, 0 < f z k) ∧
    (∀ z i, dot (a i) (f z) = 1)}

theorem exactMinimum (n : ℕ) : IsLeast (possible n) (n+2) := by
  constructor
  · refine ⟨rows,fun x => pack 0 0 (target x),loop n,?_,?_,?_,continuousLoop n,
      faithful n,positive,constant⟩
    · intro i k
      cases k using Fin.cases with
      | zero => exact zero_le_one
      | succ k =>
        cases k using Fin.cases <;> simp only [rows,Fin.cons_zero,Fin.cons_succ,gain,axis] <;>
          split <;> norm_num
    · intro x k
      cases k using Fin.cases with
      | zero => exact le_rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => exact le_rfl
        | succ i => change 0 ≤ target x i; unfold target; split <;> norm_num
    · intro i x; rw [read]; norm_num
  · rintro r ⟨a,b,f,_,_,close,cont,inj,_,fixed⟩
    apply lower close f cont
    · intro z eq
      have h := congrArg (fun w : Circle => (w : ℂ)) (inj eq)
      simp only [Circle.coe_neg] at h
      have zero : (z : ℂ) = 0 := by linear_combination h / 2
      have w := Circle.norm_coe z
      rw [zero,norm_zero] at w
      exact zero_ne_one w
    · intro i z; rw [fixed,fixed]

/-- The phase acts on the actual activation states in the loop. -/
def advance (n : ℕ) (w : Circle) : Equiv.Perm (Set.range (loop n)) :=
  let E := Equiv.ofInjective (loop n) (faithful n)
  E.symm.trans ((Equiv.mulLeft w).trans E)

theorem motion (n : ℕ) (w z : Circle) :
    (advance n w ⟨loop n z,⟨z,rfl⟩⟩).val = loop n (w*z) := by
  let E := Equiv.ofInjective (loop n) (faithful n)
  change loop n (w * E.symm (E z)) = _
  rw [E.symm_apply_apply]

theorem reverse (n : ℕ) (w : Circle) (v : Set.range (loop n)) :
    advance n w⁻¹ (advance n w v) = v := by
  let E := Equiv.ofInjective (loop n) (faithful n)
  change E (w⁻¹ * E.symm (E (w * E.symm v))) = v
  rw [E.symm_apply_apply,inv_mul_cancel_left,E.apply_symm_apply]

theorem noScalar (n : ℕ) (g : Vec (n+2) → ℝ) (cont : Continuous g) :
    ∃ z, g (loop n z) = g (loop n (-z)) :=
  PhaseObstruction.antipode (g ∘ loop n) (cont.comp (continuousLoop n))

end DeepThought.PhaseCapacity
