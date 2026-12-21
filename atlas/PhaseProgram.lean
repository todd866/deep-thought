import PhaseProbes
namespace DeepThought.PhaseProgram
open DeepThought.PhaseProbes ComplexConjugate
noncomputable section

theorem phaseOnly {M : Type} [TopologicalSpace M]
    (write : C(unitInterval × Circle,M)) (init : ∀ z, write (0,z) = write (0,1))
    (run : C(M × Circle,Circle)) (x : Circle) :
    ∃ z, run (write (1,z),x) = -(z*x) := by
  let H : C(unitInterval × Circle,Circle) := ⟨fun p => run (write p,x) / x,by fun_prop⟩
  obtain ⟨z,h⟩ := worst H (by intro z; simp only [H,ContinuousMap.coe_mk,init z])
  exact ⟨z,by have e := (div_eq_iff_eq_mul).mp h; simpa using e⟩

abbrev Pair := ℂ × ℂ
def upper (a : ℂ) (v : Pair) : Pair := (v.1 + a*v.2,v.2)
def lower (a : ℂ) (v : Pair) : Pair := (v.1,v.2 + a*v.1)
def block (t : ℝ) (a : ℂ) (v : Pair) : Pair :=
  upper (t*a) (lower (-(t*conj a)) (upper (t*a) v))

theorem cancel (t : ℝ) (a : ℂ) (v : Pair) : block (-t) a (block t a v) = v := by
  simp only [block,Complex.ofReal_neg,neg_mul,neg_neg]
  have u (k : ℂ) (x : Pair) : upper (-k) (upper k x) = x := by
    ext <;> simp [upper]
  have l (k : ℂ) (x : Pair) : lower k (lower (-k) x) = x := by
    ext <;> simp [lower]
  rw [u,l,u]

def gate (t : ℝ) (p : Probes) (v : Pair) := block t (read p) (block t (-1) v)
def back (t : ℝ) (p : Probes) (v : Pair) := block (-t) (-1) (block (-t) (read p) v)

theorem reversible (t : ℝ) (p : Probes) :
    Function.LeftInverse (back t p) (gate t p) ∧
    Function.RightInverse (back t p) (gate t p) := by
  have c (a : ℂ) (v : Pair) : block t a (block (-t) a v) = v := by
    simpa only [neg_neg] using cancel (-t) a v
  constructor <;> intro v <;> simp only [back,gate,cancel,c]

theorem path :
    Continuous (fun s : ℝ × Probes × Pair => gate s.1 s.2.1 s.2.2) ∧
    Continuous (fun s : ℝ × Probes × Pair => back s.1 s.2.1 s.2.2) ∧
    ∀ p v, gate 0 p v = v := by
  have cr := readCont
  refine ⟨?_,?_,?_⟩
  · unfold gate block upper lower; fun_prop
  · unfold back block upper lower; fun_prop
  · intro p v; simp [gate,block,upper,lower]

theorem execute (z : Circle) (v : Pair) :
    gate 1 (signal 1 z) v = ((z:ℂ)*v.1,conj (z:ℂ)*v.2) := by
  have h : (z:ℂ)*conj (z:ℂ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]; norm_num
  simp only [gate,recover,block,upper,lower,Complex.ofReal_one,map_neg,map_one]
  apply Prod.ext <;> dsimp <;> ring_nf <;> grind

theorem collision {M : Type} [TopologicalSpace M]
    (write : C(unitInterval × Circle,M)) (init : ∀ z, write (0,z) = write (0,1))
    (run : C(M × ℂ,ℂ))
    (exactRun : ∀ z x : Circle, run (write (1,z),(x:ℂ)) = (z:ℂ)*x) :
    ∃ p : unitInterval × Circle, run (write p,1) = run (write p,-1) := by
  by_contra! distinct
  let d := fun p : unitInterval × Circle => run (write p,1) - run (write p,-1)
  have cd : Continuous d := by unfold d; fun_prop
  have nz (p) : (‖d p‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (distinct p)) : ‖d p‖ ≠ 0)
  let H : C(unitInterval × Circle,Circle) :=
    ⟨fun p => ⟨d p / (‖d p‖ : ℂ), by
      change dist (d p / (‖d p‖ : ℂ)) 0 = 1
      rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (distinct p)))]⟩,
      by apply Continuous.subtype_mk; exact cd.div (Complex.continuous_ofReal.comp cd.norm) nz⟩
  apply noSingle H _ id
  · intro z
    have h : d (1,z) = (z:ℂ)*2 := by
      unfold d
      have a := exactRun z 1
      have b := exactRun z (-1)
      simp only [Circle.coe_one,Circle.coe_neg] at a b
      rw [a,b]; ring
    apply Subtype.ext
    change d (1,z) / (‖d (1,z)‖ : ℂ) = (z:ℂ)
    rw [h,norm_mul,Circle.norm_coe,one_mul,Complex.norm_ofNat,Complex.ofReal_ofNat]
    ring
  · intro z
    have e : d (0,z) = d (0,1) := by unfold d; rw [init z]
    apply Subtype.ext
    change d (0,z) / (‖d (0,z)‖ : ℂ) = d (0,1) / (‖d (0,1)‖ : ℂ)
    rw [e]

theorem reuse (z : Circle) (x : ℂ) (n : ℕ) :
    (gate 1 (signal 1 z))^[n] (x,0) = ((z:ℂ)^n*x,0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,execute]; simp [pow_succ]; ring

end
end DeepThought.PhaseProgram
