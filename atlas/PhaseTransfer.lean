import PhaseProgram
namespace DeepThought.PhaseTransfer
open DeepThought.PhaseProbes DeepThought.PhaseProgram ComplexConjugate Complex
noncomputable section

def power (v : Pair) := normSq v.1 + normSq v.2

theorem fullTransfer {M : Type} [TopologicalSpace M]
    (write : C(unitInterval × Circle,M)) (init : ∀ z, write (0,z) = write (0,1))
    (run : C(M × Pair,Pair))
    (exactRun : ∀ z x : Circle, (run (write (1,z),((x:ℂ),0))).1 = (z:ℂ)*x)
    (iso : ∀ m u v, power (run (m,u) - run (m,v)) = power (u-v)) :
    ∃ p : unitInterval × Circle,
      let u := run (write p,(1,0))
      let v := run (write p,(-1,0))
      u.1 = v.1 ∧ normSq (u.2 - v.2) = 4 := by
  let R : C(M × ℂ,ℂ) := ⟨fun q => (run (q.1,(q.2,0))).1,by fun_prop⟩
  obtain ⟨p,e⟩ := collision write init R exactRun
  change (run (write p,(1,0))).1 = (run (write p,(-1,0))).1 at e
  refine ⟨p,e,?_⟩
  have h := iso (write p) (1,0) (-1,0)
  norm_num [power,e,normSq_apply] at h ⊢
  linarith

def a (w : ℂ) : ℂ := (2 / (1 + normSq w) : ℝ) * w
def b (w : ℂ) : ℝ := (1 - normSq w) / (1 + normSq w)
theorem unit (w : ℂ) : normSq (a w) + b w ^ 2 = 1 := by
  have h : 0 < 1 + normSq w := by linarith [normSq_nonneg w]
  rw [a,map_mul,normSq_ofReal,b]
  field_simp
  ring

def mix (c : ℂ) (r : ℝ) (v : Pair) : Pair :=
  (c*v.1 - r*v.2,r*v.1 + conj c*v.2)

theorem preserve (c : ℂ) (r : ℝ) (h : normSq c + r^2 = 1) (v : Pair) :
    power (mix c r v) = power v := by
  simp [power,mix,normSq_apply] at h ⊢
  linear_combination (v.1.re^2 + v.1.im^2 + v.2.re^2 + v.2.im^2)*h

theorem reverse (c : ℂ) (r : ℝ) (h : normSq c + r^2 = 1) (v : Pair) :
    mix (conj c) (-r) (mix c r v) = v := by
  have e : c * conj c + (r:ℂ)^2 = 1 := by
    rw [mul_conj]; exact_mod_cast h
  simp only [mix,ofReal_neg,starRingEnd_self_apply]
  apply Prod.ext <;> dsimp
  · linear_combination v.1*e
  · linear_combination v.2*e

def param (t : ℝ) (p : Probes) : ℂ := 1 + t * (read p - 1)
def act (t : ℝ) (p : Probes) := mix (a (param t p)) (b (param t p))

theorem continuousAct :
    Continuous (fun s : ℝ × Probes × Pair => act s.1 s.2.1 s.2.2) := by
  have cr := readCont
  unfold act param mix a b
  have nz (w : ℂ) : 1 + normSq w ≠ 0 := by linarith [normSq_nonneg w]
  fun_prop (disch := intro x; exact nz _)

theorem endpoints (p : Probes) (z : Circle) (v : Pair) :
    act 0 p v = v ∧ act 1 (signal 1 z) v = ((z:ℂ)*v.1,conj (z:ℂ)*v.2) := by
  have h : normSq (z:ℂ) = 1 := by rw [normSq_eq_norm_sq,Circle.norm_coe]; norm_num
  norm_num [act,param,recover,mix,a,b,h]

theorem isometry (t : ℝ) (p : Probes) (u v : Pair) :
    power (act t p u - act t p v) = power (u-v) := by
  have e : act t p u - act t p v = act t p (u-v) := by
    apply Prod.ext <;> simp [act,mix,mul_sub] <;> ring
  rw [e]
  exact preserve _ _ (unit _) _

theorem invertible (t : ℝ) (p : Probes) :
    Function.Bijective (act t p) := by
  let w := param t p
  let inv := mix (conj (a w)) (-(b w))
  have l : Function.LeftInverse inv (act t p) := reverse _ _ (unit w)
  have r : Function.RightInverse inv (act t p) := by
    intro v
    have h : normSq (conj (a w)) + (-b w)^2 = 1 := by simpa using unit w
    have q := reverse _ _ h v
    rw [starRingEnd_self_apply,neg_neg] at q
    exact q
  exact ⟨l.injective,r.surjective⟩

theorem swap (v : Pair) : act (1/2) (signal 1 (-1)) v = (-v.2,v.1) := by
  have e : param (1/2) (signal 1 (-1)) = 0 := by norm_num [param,recover]
  rw [act,e]; simp [mix,a,b]


theorem duringGate (G : C((unitInterval × Circle) × Pair,Pair))
    (start : ∀ z v, G ((0,z),v) = v)
    (finish : ∀ z x : Circle, (G ((1,z),((x:ℂ),0))).1 = (z:ℂ)*x)
    (iso : ∀ p u v, power (G (p,u) - G (p,v)) = power (u-v)) :
    ∃ p : unitInterval × Circle,
      let u := G (p,(1,0))
      let v := G (p,(-1,0))
      u.1 = v.1 ∧ normSq (u.2 - v.2) = 4 := by
  let W : C(unitInterval × Circle,Pair × Pair) :=
    ⟨fun p => (G (p,(1,0)),G (p,(-1,0))),by fun_prop⟩
  let V : C(unitInterval × Circle,ℂ) :=
    ⟨fun p => ((W p).1.1 - (W p).2.1)/2,by fun_prop⟩
  let R : C(ℂ × ℂ,ℂ) := ⟨fun q => q.1*q.2,by fun_prop⟩
  have init (z : Circle) : V (0,z) = V (0,1) := by simp [V,W,start]
  have done (z x : Circle) : R (V (1,z),(x:ℂ)) = (z:ℂ)*x := by
    have a := finish z 1
    have b := finish z (-1)
    simp only [Circle.coe_one,Circle.coe_neg] at a b
    simp only [R,V,W,ContinuousMap.coe_mk,a,b]
    ring
  obtain ⟨p,e⟩ := collision V init R done
  change V p * 1 = V p * (-1) at e
  have h : (G (p,(1,0))).1 = (G (p,(-1,0))).1 := by
    simp only [V,W,ContinuousMap.coe_mk] at e
    linear_combination e
  refine ⟨p,h,?_⟩
  have d := iso p (1,0) (-1,0)
  norm_num [power,h,normSq_apply] at d ⊢
  linarith

end
end DeepThought.PhaseTransfer
