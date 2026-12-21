import LagWindow
namespace DeepThought.LagPhase
open scoped ContDiff
open DeepThought.LagWindow Real
noncomputable section
abbrev Phase (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def peak (u : Word n) (x : Phase n) : ℝ :=
  ∏ i, if u i then (1-cos (x i))/2 else (1+cos (x i))/2

def angle (g : Word n → Bool) (x : Phase n) :=
  π * ∑ u : Word n, if g u then peak u x else 0

def turn (g : Word n → Bool) (x : Phase (n+1)) : Phase (n+1) :=
  Fin.snoc (Fin.tail x) (x 0 + angle g (Fin.tail x))

def undo (g : Word n → Bool) (x : Phase (n+1)) : Phase (n+1) :=
  Fin.cons (x (Fin.last n) - angle g (Fin.init x)) (Fin.init x)

theorem backwards (g : Word n → Bool) (x : Phase (n+1)) : undo g (turn g x) = x := by
  simp [undo,turn]

theorem forwards (g : Word n → Bool) (x : Phase (n+1)) : turn g (undo g x) = x := by
  simp [undo,turn]

theorem smoothAngle (g : Word n → Bool) : ContDiff ℝ ∞ (angle g) := by
  unfold angle
  refine contDiff_const.mul (ContDiff.sum ?_)
  intro u _
  by_cases h : g u
  · simp only [h,ite_true,peak]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp; fun_prop
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      refine ContDiff.mul ?_ ih
      cases u i <;> simp <;> fun_prop
  · simp only [h,Bool.false_eq_true,ite_false]
    exact contDiff_const

theorem smoothTurn (g : Word n → Bool) : ContDiff ℝ ∞ (turn g) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [turn,Fin.snoc_last]
    have h : ContDiff ℝ ∞ (fun x : Phase (n+1) => Fin.tail x) := by
      apply contDiff_pi.mpr
      intro j
      simp only [Fin.tail]
      fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun x : Phase (n+1) => x 0)).add ((smoothAngle g).comp h)
  · simp only [turn,Fin.snoc_castSucc,Fin.tail]
    fun_prop

theorem smoothUndo (g : Word n → Bool) : ContDiff ℝ ∞ (undo g) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [undo,Fin.cons_zero]
    have h : ContDiff ℝ ∞ (fun x : Phase (n+1) => Fin.init x) := by
      apply contDiff_pi.mpr
      intro j
      simp only [Fin.init]
      fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun x : Phase (n+1) => x (Fin.last n))).sub ((smoothAngle g).comp h)
  · simp only [undo,Fin.cons_succ,Fin.init]
    fun_prop

def Represents (x : Phase n) (w : Word n) := ∀ i, cos (x i) = if w i then -1 else 1

theorem start (w : Word n) : Represents (fun i => if w i then π else 0) w := by
  intro i
  cases h : w i <;> simp [h]

theorem basis {x : Phase n} {w : Word n} (h : Represents x w) (u : Word n) :
    peak u x = if u = w then 1 else 0 := by
  by_cases e : u = w
  · subst u
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    rw [h i]
    cases w i <;> norm_num
  · rw [ite_eq_right e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [h i]
    cases a : u i <;> cases b : w i <;> simp_all

theorem select {x : Phase n} {w : Word n} (h : Represents x w) (g : Word n → Bool) :
    angle g x = if g w then π else 0 := by
  unfold angle
  rw [Finset.sum_eq_single w]
  · simp [basis h]
  · intro u _ e
    simp [basis h,e]
  · simp

theorem simulate {x : Phase (n+1)} {w : Word (n+1)} (h : Represents x w)
    (g : Word n → Bool) : Represents (turn g x) (advance (rule g) w) := by
  have tail : Represents (Fin.tail x) (Fin.tail w) := fun i => h i.succ
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [turn,Fin.snoc_last,select tail,last,rule]
    cases a : g (Fin.tail w) <;> cases b : w 0 <;> simp [h 0,b]
  · rw [turn,Fin.snoc_castSucc,shift]
    exact h j.succ

theorem orbit {x : Phase (n+1)} {w : Word (n+1)} (h : Represents x w)
    (g : Word n → Bool) (k : ℕ) :
    Represents ((turn g)^[k] x) ((advance (rule g))^[k] w) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact simulate ih g

theorem flat {x : Phase n} {w : Word n} (h : Represents x w)
    (g : Word n → Bool) (v : Phase n) :
    HasDerivAt (fun t : ℝ => angle g (fun i => x i + t*v i)) 0 0 := by
  let f := fun t : ℝ => angle g (fun i => x i + t*v i)
  have sym : (fun t => f (-t)) = f := by
    funext t
    have c (i : Fin n) : cos (x i + -t*v i) = cos (x i + t*v i) := by
      have s : sin (x i) = 0 := by
        have z := sin_sq_add_cos_sq (x i)
        rw [h i] at z
        cases w i <;> norm_num at z <;> nlinarith
      rw [neg_mul,← sub_eq_add_neg,cos_sub,cos_add,s]
      ring
    simp only [f,angle,peak,c]
  have df : DifferentiableAt ℝ f 0 := by
    have a := (smoothAngle g).differentiable (by simp)
    unfold f
    fun_prop
  have neg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by exact (hasDerivAt_id' (0:ℝ)).neg
  have u := (show HasDerivAt f (deriv f 0) (-0) by simpa using df.hasDerivAt).comp 0 neg
  change HasDerivAt (fun t => f (-t)) _ _ at u
  rw [sym] at u
  have z := u.unique df.hasDerivAt
  have e : deriv f 0 = 0 := by linarith
  simpa only [e] using df.hasDerivAt

def read (x : Phase (n+1)) := decide (cos (x 0) < 0)

theorem observe {x : Phase (n+1)} {w : Word (n+1)} (h : Represents x w)
    (g : Word n → Bool) (k : ℕ) :
    read ((turn g)^[k] x) = ((advance (rule g))^[k] w) 0 := by
  rw [read,orbit h g k 0]
  cases ((advance (rule g))^[k] w) 0 <;> norm_num

theorem divergence {x : Phase (n+1)} {w : Word (n+1)} (h : Represents x w)
    (g : Word n → Bool) :
    (∀ i : Fin (n+1), read ((turn g)^[i.val] x) = w i) ∧
    read ((turn (fun t => !g t))^[n+1] x) = (!read ((turn g)^[n+1] x)) := by
  constructor
  · intro i
    rw [observe h,window]
  · rw [observe h,observe h,opposite]
end
end DeepThought.LagPhase
