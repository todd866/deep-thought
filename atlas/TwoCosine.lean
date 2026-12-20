import CosineBarrier
import PhaseObstruction
noncomputable section
namespace DeepThought.TwoCosine
open PhaseRank PhaseFeedback Real
variable {n : ℕ}

abbrev Disk := unitInterval × Circle

theorem diskZero (g : Disk → ℂ) (hg : Continuous g) (init : ∀ z, g (0,z) = g (0,1))
    (edge : ∀ z, g (1,-z) = -g (1,z)) : ∃ p, g p = 0 := by
  by_contra! nz
  let f : Disk → Circle := fun x => ⟨g x / (‖g x‖ : ℂ),by
    change g x / (‖g x‖ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    simp [Complex.norm_real,norm_ne_zero_iff.mpr (nz x)]⟩
  have cf : Continuous f := by
    unfold f
    apply Continuous.subtype_mk
    apply Continuous.div hg (by fun_prop)
    intro x
    exact_mod_cast norm_ne_zero_iff.mpr (nz x)
  let H : C(unitInterval × Circle,Circle) := ⟨f,cf⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (H (0,1))
  let base : C(Circle,ℝ) := ContinuousMap.const _ a
  have start : ∀ z, H (0,z) = Circle.exp (base z) := by
    intro z
    change f (0,z) = Circle.exp a
    rw [ha]
    change f (0,z) = f (0,1)
    apply Circle.ext
    simp [f,init z]
  let cov := Circle.isCoveringMap_exp
  let lift := cov.liftHomotopy H base start
  have e (z : Circle) : Circle.exp (lift (1,z)) = f (1,z) :=
    congrFun (cov.liftHomotopy_lifts H base start) (1,z)
  obtain ⟨z,h⟩ := PhaseObstruction.antipode (fun z => lift (1,z)) (by fun_prop)
  have t := congrArg (fun u : Circle => (u:ℂ))
    ((e z).symm.trans ((congrArg Circle.exp h).trans (e (-z))))
  change g (1,z) / (‖g (1,z)‖ : ℂ) = g (1,-z) / (‖g (1,-z)‖ : ℂ) at t
  rw [edge,norm_neg] at t
  have ht := (div_left_inj₀ (show (‖g (1,z)‖ : ℂ) ≠ 0 by
    exact_mod_cast norm_ne_zero_iff.mpr (nz _))).mp t
  apply nz (1,z)
  linear_combination ht / 2

def raw (z : Circle) (i : Fin n) :=
  (4*((n:ℝ)+1))*(z:ℂ).re + i.val*((4*((n:ℝ)+1))*(z:ℂ).im)

theorem single (z : Circle) {i j : Fin n} (a : |raw z i| < 1) (b : |raw z j| < 1) :
    i = j := by
  wlog h : i.val ≤ j.val generalizing i j
  · exact (this b a (by omega)).symm
  by_contra ne
  have sep : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
  let q := 4*((n:ℝ)+1)
  have p : 0 < q := by unfold q; positivity
  have sm : |q*(z:ℂ).im| < 2 := by
    have l := abs_sub_le (raw z j) 0 (raw z i)
    have e : raw z j - raw z i = (j.val-(i.val:ℝ))*(q*(z:ℂ).im) := by unfold raw q; ring
    rw [e,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-i.val)] at l
    rw [sub_zero,zero_sub,abs_neg] at l
    nlinarith [abs_nonneg (q*(z:ℂ).im)]
  have re : |q*(z:ℂ).re| < 1+2*n := by
    have eq : q*(z:ℂ).re = raw z i - i.val*(q*(z:ℂ).im) := by unfold raw q; ring
    rw [eq]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i.val)]
    have t : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [abs_mul,abs_of_pos p] at sm re
  have l : |(z:ℂ).re| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ p.le
    unfold q at *
    linarith
  have u : |(z:ℂ).im| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ p.le
    unfold q at *
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have unit : (z:ℂ).re^2+(z:ℂ).im^2 = 1 := by
    simpa [Complex.normSq_apply,pow_two] using
      (show Complex.normSq (z:ℂ) = 1 by simp [Complex.normSq_eq_norm_sq])
  nlinarith [sq_abs (z:ℂ).re,sq_abs (z:ℂ).im,abs_nonneg (z:ℂ).re,abs_nonneg (z:ℂ).im]

def clip (x : ℝ) := min 1 (max (-1) x)
def weight (t : ℝ) (i : Fin n) := min 1 (max 0 (t - i.val))
def score (p : Disk) (i : Fin n) := 1 + weight (p.1.val*n) i * (clip (raw p.2 i) - 1)
def up (n : ℕ) (p : Disk) : Torus n := fun i => Circle.exp (score p i * (π/2))
def down (n : ℕ) (p : Disk) : Torus n := fun i => Circle.exp (-(score p i * (π/2)))

theorem edgeScore (z : Circle) (i : Fin n) : score (1,-z) i = -score (1,z) i := by
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have w : weight (1*n) i = 1 := by
    unfold weight
    rw [one_mul,max_eq_right (by linarith : 0 ≤ (n:ℝ)-i.val),min_eq_left (by linarith)]
  have r : raw (-z) i = -raw z i := by simp [raw,Circle.coe_neg]; ring
  have c (x : ℝ) : clip (-x) = -clip x := by
    unfold clip
    simp only [min_def,max_def]
    split_ifs <;> linarith
  change 1 + weight (1*n) i * (clip (raw (-z) i) - 1) =
    -(1 + weight (1*n) i * (clip (raw z i) - 1))
  rw [w,r,c]
  ring

theorem opposite (p : Disk) (i : Fin n) (a : 1 ≤ |raw p.2 i|)
    (h : i.val ≠ ⌊p.1.val*n⌋₊) : up n p i = -down n p i := by
  let t := p.1.val*n
  have w : weight t i = 0 ∨ weight t i = 1 := by
    by_cases b : t ≤ i.val
    · left
      unfold weight
      rw [max_eq_left (by linarith : t-i.val ≤ 0), min_eq_right (by norm_num)]
    · have f := Nat.le_floor (le_of_not_ge b)
      change i.val ≠ ⌊t⌋₊ at h
      have k : i.val + 1 ≤ ⌊t⌋₊ := by omega
      have q : (i.val:ℝ)+1 ≤ ⌊t⌋₊ := by exact_mod_cast k
      have u := q.trans (Nat.floor_le (by linarith : 0 ≤ t))
      right
      unfold weight
      rw [max_eq_right (by linarith : 0 ≤ t-i.val), min_eq_left (by linarith)]
  have c : clip (raw p.2 i) = 1 ∨ clip (raw p.2 i) = -1 := by
    rcases le_abs.mp a with b|b
    · left; exact min_eq_left (le_max_of_le_right b)
    · right; unfold clip; rw [max_eq_left (by linarith : raw p.2 i ≤ -1),min_eq_right (by norm_num)]
  have e : score p i = 1 ∨ score p i = -1 := by
    unfold score
    unfold t at w
    rcases w with w|w <;> rcases c with c|c <;> rw [w,c] <;> norm_num
  apply Circle.ext
  rcases e with e|e <;> simp [up,down,e,Circle.coe_neg,Circle.coe_exp,Complex.exp_mul_I]

theorem hidden (F : Torus n → ℂ) (hf : Continuous F) :
    ∃ u v : Torus n, first n (coords u) = first n (coords v) ∧ F u = F v ∧
      ∃ s : Finset (Fin n), n ≤ s.card+2 ∧ ∀ i ∈ s, u i = -v i := by
  let g : Disk → ℂ := fun p => F (up n p) - F (down n p)
  have cg : Continuous g := by
    unfold g up down score weight clip raw
    fun_prop
  have init (z : Circle) : g (0,z) = g (0,1) := by
    have e (w : Circle) (i : Fin n) : score (0,w) i = 1 := by
      have a : weight 0 i = 0 := by
        unfold weight
        rw [max_eq_left (by simp : (0:ℝ)-i.val ≤ 0),min_eq_right (by norm_num)]
      simp [score,a]
    have a : up n (0,z) = up n (0,1) := by funext i; simp only [up,e]
    have b : down n (0,z) = down n (0,1) := by funext i; simp only [down,e]
    unfold g
    rw [a,b]
  have edge (z : Circle) : g (1,-z) = -g (1,z) := by
    have a : up n (1,-z) = down n (1,z) := by funext i; simp [up,down,edgeScore]
    have b : down n (1,-z) = up n (1,z) := by funext i; simp [up,down,edgeScore]
    unfold g
    rw [a,b,neg_sub]
  obtain ⟨p,h⟩ := diskZero g cg init edge
  refine ⟨up n p,down n p,?_,sub_eq_zero.mp h,?_⟩
  · funext i
    change (Circle.exp (score p i * (π/2)) : ℂ).re = (Circle.exp (-(score p i * (π/2))) : ℂ).re
    have a (x : ℝ) : (Circle.exp x : ℂ).re = Real.cos x := by simp [Circle.coe_exp,Complex.exp_re]
    rw [a,a,Real.cos_neg]
  let A := Finset.univ.filter fun i : Fin n => |raw p.2 i| < 1
  let B := Finset.univ.filter fun i : Fin n => i.val = ⌊p.1.val*n⌋₊
  have a : A.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    single p.2 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have b : B.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  refine ⟨Finset.univ \ (A ∪ B),?_,?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have u := Finset.card_union_le A B
    omega
  intro i hi
  have m := (Finset.mem_sdiff.mp hi).2
  apply opposite
  · exact le_of_not_gt fun t => m (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)))
  · exact fun t => m (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)))

theorem sharp (hn : 2 ≤ n) :
    ∃ F : Torus n → ℂ, Continuous F ∧ ∀ u v : Torus n,
      first n (coords u) = first n (coords v) → F u = F v →
      ∀ s : Finset (Fin n), (∀ i ∈ s, u i = -v i) → s.card ≤ n-2 := by
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,hn⟩
  refine ⟨fun u => ((u j : ℂ).im : ℂ) + ((u k : ℂ).im : ℂ) * Complex.I,by fun_prop,fun u v a b s o => ?_⟩
  have avoid (i : Fin n) (e : u i = v i) : i ∉ s := by
    intro hi
    have r := o i hi
    rw [e] at r
    have q := congrArg (fun z : Circle => (z : ℂ)) r
    simp only [Circle.coe_neg] at q
    exact Circle.coe_ne_zero _ (by linear_combination (norm := ring) q / 2)
  have r := congrArg Complex.re b
  have t := congrArg Complex.im b
  simp at r t
  have x := avoid j (Circle.ext (Complex.ext (congrFun a j) r))
  have y := avoid k (Circle.ext (Complex.ext (congrFun a k) t))
  have sub : s ⊆ (Finset.univ.erase j).erase k := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e => y (e ▸ hi), Finset.mem_erase.mpr
      ⟨fun e => x (e ▸ hi),Finset.mem_univ _⟩⟩
  have mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by simp [j,k],Finset.mem_univ _⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem mem,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at bound
  omega

end DeepThought.TwoCosine
