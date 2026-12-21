import LagPhase
namespace DeepThought.LagPlateau
open scoped ContDiff
open DeepThought.LagWindow Real
open DeepThought.LagPhase (Phase Represents read)
noncomputable section
variable {n : ℕ}

def clean (x : Phase n) : Phase n :=
  fun i => π * smoothTransition (1/2 - cos (x i))

def angle (g : Word n → Bool) (x : Phase n) := LagPhase.angle g (clean x)

theorem smoothAngle (g : Word n → Bool) : ContDiff ℝ ∞ (angle g) := by
  apply (LagPhase.smoothAngle g).comp
  apply contDiff_pi.mpr
  intro i
  unfold clean
  refine contDiff_const.mul ?_
  exact (smoothTransition.contDiff (n := ⊤)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun x : Phase n => 1/2 - cos (x i)))

def turn (g : Word n → Bool) (x : Phase (n+1)) : Phase (n+1) :=
  Fin.snoc (Fin.tail x) (x 0 + angle g (Fin.tail x))

def undo (g : Word n → Bool) (x : Phase (n+1)) : Phase (n+1) :=
  Fin.cons (x (Fin.last n) - angle g (Fin.init x)) (Fin.init x)

theorem backwards (g : Word n → Bool) (x : Phase (n+1)) : undo g (turn g x) = x := by
  simp [undo,turn]

theorem forwards (g : Word n → Bool) (x : Phase (n+1)) : turn g (undo g x) = x := by
  simp [undo,turn]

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

def Safe (v : Phase n) := ∀ i, |v i| ≤ π/3

def roll (v : Phase (n+1)) : Phase (n+1) := Fin.snoc (Fin.tail v) (v 0)

theorem stays {v : Phase (n+1)} (hv : Safe v) : Safe (roll v) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [roll] using hv 0
  · simpa [roll,Fin.tail] using hv j.succ

theorem margin {x v : Phase n} {w : Word n} (h : Represents x w) (hv : Safe v) (i : Fin n) :
    if w i then cos ((x+v) i) ≤ -(1/2) else 1/2 ≤ cos ((x+v) i) := by
  have s : sin (x i) = 0 := by
    have z := sin_sq_add_cos_sq (x i)
    rw [h i] at z
    cases w i <;> norm_num at z <;> nlinarith
  have d := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos] : π/3 ≤ π) (hv i)
  rw [cos_abs,cos_pi_div_three] at d
  rw [Pi.add_apply,cos_add,s,h i]
  cases w i <;> norm_num <;> linarith

theorem locked {x v : Phase n} {w : Word n} (h : Represents x w) (hv : Safe v)
    (g : Word n → Bool) : angle g (x+v) = if g w then π else 0 := by
  apply LagPhase.select
  intro i
  have e := margin h hv i
  unfold clean
  cases a : w i
  · simp only [a,Bool.false_eq_true,ite_false] at e
    rw [smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · simp only [a,ite_true] at e
    rw [smoothTransition.one_of_one_le (by linarith)]
    simp

theorem transport {x v : Phase (n+1)} {w : Word (n+1)} (h : Represents x w) (hv : Safe v)
    (g : Word n → Bool) :
    turn g (x+v) = LagPhase.turn g x + roll v := by
  have t : Represents (Fin.tail x) (Fin.tail w) := fun i => h i.succ
  have a : Safe (Fin.tail v) := fun i => hv i.succ
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [turn,LagPhase.turn,roll,Pi.add_apply,Fin.snoc_last]
    rw [show Fin.tail (x+v) = Fin.tail x + Fin.tail v from rfl,locked t a,LagPhase.select t]
    ring
  · simp [turn,LagPhase.turn,roll,Fin.tail]

theorem carry {v : Phase (n+1)} (hv : Safe v) (k : ℕ) : Safe (roll^[k] v) := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact stays ih

theorem exactMotion {x v : Phase (n+1)} {w : Word (n+1)} (h : Represents x w) (hv : Safe v)
    (g : Word n → Bool) (k : ℕ) :
    (turn g)^[k] (x+v) = (LagPhase.turn g)^[k] x + roll^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact transport (LagPhase.orbit h g k) (carry hv k) g

theorem robust {x v : Phase (n+1)} {w : Word (n+1)} (h : Represents x w) (hv : Safe v)
    (g : Word n → Bool) (k : ℕ) :
    read ((turn g)^[k] (x+v)) = ((advance (rule g))^[k] w) 0 := by
  rw [exactMotion h hv,LagPhase.read]
  have m := margin (LagPhase.orbit h g k) (carry hv k) 0
  cases e : ((advance (rule g))^[k] w) 0 <;>
    simp only [e,Bool.false_eq_true,ite_true,ite_false] at m
  · exact decide_eq_false (by linarith)
  · exact decide_eq_true (by linarith)

theorem divergence {x v : Phase (n+1)} {w : Word (n+1)} (h : Represents x w) (hv : Safe v)
    (g : Word n → Bool) :
    (∀ i : Fin (n+1), read ((turn g)^[i.val] (x+v)) = w i) ∧
    read ((turn (fun t => !g t))^[n+1] (x+v)) = (!read ((turn g)^[n+1] (x+v))) := by
  constructor
  · intro i
    rw [robust h hv,window]
  · rw [robust h hv,robust h hv,opposite]

theorem cycle (v : Phase (n+1)) : roll^[n+1] v = v := by
  have z (k : ℕ) (i : Fin (n+1)) :
      roll^[k] v i = v ⟨(i.val+k)%(n+1),Nat.mod_lt _ (by omega)⟩ := by
    induction k generalizing i with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      revert i
      refine Fin.lastCases ?_ (fun j => ?_)
      · rw [roll,Fin.snoc_last,ih]
        simp [show n+k.succ = k+(n+1) by omega]
      · rw [roll,Fin.snoc_castSucc]
        change roll^[k] v j.succ = _
        rw [ih]
        congr 2
        simp [Nat.add_comm,Nat.add_left_comm]
  funext i
  rw [z]
  simp [Nat.mod_eq_of_lt i.isLt]

theorem hidden {x v u : Phase (n+1)} {w : Word (n+1)} (h : Represents x w)
    (hv : Safe v) (hu : Safe u) (ne : v ≠ u) (g : Word n → Bool) (k : ℕ) :
    (turn g)^[k] (x+v) ≠ (turn g)^[k] (x+u) ∧
    read ((turn g)^[k] (x+v)) = read ((turn g)^[k] (x+u)) := by
  have inj := Function.LeftInverse.injective (show Function.LeftInverse (undo g) (turn g) from backwards g)
  exact ⟨fun eq => ne (add_left_cancel ((inj.iterate k) eq)),by rw [robust h hv,robust h hu]⟩
end
end DeepThought.LagPlateau
