import CurvatureCost
import NormalBudget
noncomputable section
namespace DeepThought.FullCurvature
open CurvatureTable NormalBudget
variable {n d : ℕ}

def sign (i : Fin n) (x : Word n) : ℝ := if x i then 1 else -1

def flip (i : Fin n) : Equiv.Perm (Word n) :=
  let f := fun (x : Word n) j => if j = i then !(x j) else x j
  have inv : Function.Involutive f := by
    intro x; funext j; by_cases e : j = i <;> simp [f,e]
  ⟨f,f,inv,inv⟩

theorem orthogonal (i j : Fin n) :
    (∑ x : Word n, sign i x * sign j x) = if i = j then (2:ℝ)^n else 0 := by
  by_cases e : i = j
  · subst j
    have sq (x : Word n) : sign i x * sign i x = 1 := by
      unfold sign; split <;> norm_num
    simp [sq,Word]
  · have neg (x : Word n) :
        sign i (flip i x) * sign j (flip i x) = -(sign i x * sign j x) := by
      cases a : x i <;> cases b : x j <;> simp [sign,flip,Ne.symm e,a,b]
    have k := Equiv.sum_comp (flip i) (fun x => sign i x * sign j x)
    simp only [neg,Finset.sum_neg_distrib] at k
    rw [ite_eq_right e]
    linarith

def agg (u : Fin n → Vec d) (x : Word n) : Vec d :=
  fun k => ∑ i, sign i x * u i k

theorem expand (u : Fin n → Vec d) (x : Word n) (v : Vec d) :
    dot (agg u x) v = ∑ i, sign i x * dot (u i) v := by
  unfold dot agg
  simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem symmetry (u v : Vec d) : dot u v = dot v u := by
  unfold dot; simp_rw [mul_comm]

def size {I : Type} [Fintype I] (u : I → Vec d) := ∑ i, dot (u i) (u i)

theorem parseval (u : Fin n → Vec d) :
    size (agg u) = (2:ℝ)^n * size u := by
  have pair (x : Word n) : dot (agg u x) (agg u x) =
      ∑ i, ∑ j, sign i x * sign j x * dot (u j) (u i) := by
    rw [expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [symmetry,expand,Finset.mul_sum]
    simp_rw [mul_assoc]
  unfold size
  simp_rw [pair]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,orthogonal]
  simp [ite_mul]

def mixed (h : Fin n → Word n → Vec d) := ∑ x, cost h x
def full (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d) :=
  size u + size v + 2*mixed h

variable {γ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d} {h : Fin n → Word n → Vec d}

theorem row (ok : robust γ u v h) (x : Word n) :
    (n:ℝ)*γ ≤ dot (agg u x) (v x) + cost h x := by
  have one (i : Fin n) : γ ≤ sign i x * dot (u i) (v x) + dot (h i x) (h i x) := by
    have r := ok i x
    have nn := normNN (h i x)
    unfold sign
    cases e : x i <;> simp [e,gauss] at r ⊢ <;> linarith
  rw [expand,cost,← Finset.sum_add_distrib]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)

theorem square (a b : Vec d) (r : ℝ) :
    2*r*dot a b ≤ dot a a + r^2*dot b b := by
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  nlinarith only [sq_nonneg (a k-r*b k)]

theorem bound (ok : robust γ u v h) (r : ℝ) (hr : 0 < r) (eq : r^2 = 2^n) :
    2*γ*n*r + 2*(1-1/r)*mixed h ≤ full u v h := by
  have point (x : Word n) :
      2*r*(n*γ) ≤ dot (agg u x) (agg u x) + r^2*dot (v x) (v x) + 2*r*cost h x := by
    linarith [square (agg u x) (v x) r,mul_le_mul_of_nonneg_left (row ok x) (by positivity : 0 ≤ 2*r)]
  have k := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at k
  have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
  change ↑(Fintype.card (Word n)) * _ ≤ size (agg u) + r^2 * size v + 2*r*mixed h at k
  rw [card,parseval,← eq] at k
  unfold full
  field_simp
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem strict (ok : robust γ u v h) (pos : 0 < γ) (few : d < n)
    (r : ℝ) (hr : 0 < r) (eq : r^2 = 2^n) : 2*γ*n*r < full u v h := by
  have big : 1 < (2:ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
  have a : 1 < r := by nlinarith
  have p : 0 < 1-1/r := sub_pos.mpr ((div_lt_iff₀ hr).mpr (by linarith))
  obtain ⟨x,b⟩ := forced pos u v h ok
  have c : (d:ℝ) < n := by exact_mod_cast few
  have q : 0 < mixed h := by
    apply Finset.sum_pos' (fun y _ => Finset.sum_nonneg (fun i _ => normNN _))
    exact ⟨x,Finset.mem_univ _,lt_of_lt_of_le (by have := sub_pos.mpr c; positivity) b⟩
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (bound ok r hr eq)

theorem optimal (pos : 0 < γ) (n : ℕ) (r : ℝ) (hr : 0 < r) (eq : r^2 = 2^n) :
    ∃ (a : Fin n → Vec n) (b : Word n → Vec n) (c : Fin n → Word n → Vec n),
      robust γ a b c ∧ full a b c = 2*γ*n*r := by
  let t := √(γ*r)
  have sq : t^2 = γ*r := Real.sq_sqrt (by positivity)
  let a := fun i : Fin n => axis i t
  let b := fun (x : Word n) i => sign i x * (t/r)
  let c := fun (_ : Fin n) (_ : Word n) => (0 : Vec n)
  have aa (i : Fin n) : dot (a i) (a i) = γ*r := by
    rw [show a i = axis i t by rfl,project]
    simpa [axis,pow_two] using sq
  have bb (x : Word n) : dot (b x) (b x) = n*(γ/r) := by
    have m (i : Fin n) : b x i * b x i = γ/r := by
      unfold b sign
      split <;> field_simp <;> nlinarith
    simp [dot,m]
  have cc : mixed c = 0 := by simp [mixed,cost,c,dot]
  refine ⟨a,b,c,?_,?_⟩
  · intro i x
    have k : dot (a i) (b x) = sign i x * γ := by
      rw [show a i = axis i t by rfl,project]
      unfold b
      field_simp
      rw [sq]
      ring
    rw [gauss,k]
    cases e : x i <;> simp [sign,e,c,dot]
  · rw [full,cc]
    simp only [size,aa,bb,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
    rw [card,← eq]
    field_simp
    ring

theorem minimum (ok : robust γ u v h) :
    2*γ*n*√((2:ℝ)^n) ≤ full u v h := by
  let r := √((2:ℝ)^n)
  have hr : 0 < r := by unfold r; positivity
  have e : r^2 = 2^n := Real.sq_sqrt (by positivity)
  have a : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have b : 1 ≤ r := by nlinarith
  have p : 0 ≤ 1-1/r := sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith))
  have q : 0 ≤ mixed h := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => normNN _))
  exact le_trans (le_add_of_nonneg_right (by positivity)) (bound ok r hr e)

theorem singleFloor (pos : 0 < γ) (a : Fin n → Vec 1) (b : Word n → Vec 1)
    (c : Fin n → Word n → Vec 1) (ok : robust γ a b c) :
    2*γ*n*((2:ℝ)^n-2) ≤ full a b c := by
  have r : CurvatureCost.robust γ (fun i => a i 0) (fun x => b x 0)
      (fun i x => c i x 0) := by
    intro i x
    simpa [gauss,dot,pow_two] using ok i x
  have k := CurvatureCost.minimum pos r
  have z : mixed c = ∑ i, ∑ x, c i x 0 ^ 2 := by
    unfold mixed cost
    rw [Finset.sum_comm]
    simp [dot,pow_two]
  have p : 0 ≤ size a := Finset.sum_nonneg (fun _ _ => normNN _)
  have q : 0 ≤ size b := Finset.sum_nonneg (fun _ _ => normNN _)
  unfold full
  rw [z]
  linarith

theorem twenty :
    1023 * (2*20*Real.sqrt (2^20)) < 2*20*((2:ℝ)^20-2) := by
  have k : Real.sqrt (2^20) = 1024 := by
    rw [show (2:ℝ)^20 = 1024^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [k]
  norm_num

end DeepThought.FullCurvature
