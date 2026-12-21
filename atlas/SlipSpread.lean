import SlipHistory
namespace DeepThought.SlipSpread
open Finset SlipSwitch SlipGate SlipThreshold SlipHelpers SlipSignal
open SlipLift (X region base)
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

structure Coupling (I : Type) [Fintype I] where
  w : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0
  total : ∀ i, ∑ j, w i j = 1

structure Response (P : Coupling I) (o : I) (h : I → ℝ) (μ : ℝ) : Prop where
  pin : 0 < μ
  pos : ∀ i, 0 ≤ h i
  law : ∀ i, i ≠ o → (1+μ)*h i = ∑ j, P.w i j*h j

def conc (P : Coupling I) (o : I) := ∑ j, (P.w o j)^2
def rest (o : I) := univ.erase o
def power (o : I) (h : I → ℝ) := ∑ i ∈ rest o, (h i)^2
variable {P : Coupling I} {o : I} {h : I → ℝ} {μ : ℝ}

omit [DecidableEq I] in
theorem peak (r : Response P o h μ) {i : I} (p : 0 < h i) (m : ∀ j, h j ≤ h i) : i = o := by
  by_contra ne
  have g := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (m j) (P.nonneg i j))
  rw [← sum_mul,P.total,← r.law i ne] at g
  linarith [mul_pos r.pin p]

theorem flux (r : Response P o h μ) :
    μ*(∑ i ∈ rest o, h i) + (∑ i, P.w o i*h i) = h o := by
  have g := sum_congr (s₁:=rest o) rfl (fun i hi => r.law i (mem_erase.mp hi).1)
  rw [← mul_sum] at g
  have t := sum_erase_add univ (fun i => ∑ j, P.w i j*h j) (mem_univ o)
  have z : ∑ i, ∑ j, P.w i j*h j = ∑ j, h j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp_rw [P.symm _ j]
    rw [← sum_mul,P.total,one_mul]
  unfold rest at *
  rw [z,← g] at t
  linarith [sum_erase_add univ h (mem_univ o)]

theorem direct (r : Response P o h μ) (top : h o = 1/2) :
    conc P o ≤ 4*(1+μ)^2*power o h := by
  unfold conc power rest
  rw [← sum_erase_add univ (fun i => (P.w o i)^2) (mem_univ o),P.diag,
    show (0:ℝ)^2 = 0 by norm_num,add_zero,mul_sum]
  apply sum_le_sum
  intro j hj
  have g := single_le_sum (f:=fun k => P.w j k*h k)
    (fun k _ => mul_nonneg (P.nonneg j k) (r.pos k)) (mem_univ o)
  rw [← r.law j (mem_erase.mp hj).1,top,P.symm j o] at g
  have l : P.w o j ≤ 2*(1+μ)*h j := by linarith
  linarith only [pow_le_pow_left₀ (P.nonneg o j) l 2]

private theorem contraction (P : Coupling I) (o : I) (h : I → ℝ) :
    (∑ i ∈ rest o, ∑ j ∈ rest o, P.w i j*h i*h j) ≤ power o h := by
  have z : ∑ i ∈ rest o, ∑ j ∈ rest o, P.w i j*(h i)^2 ≤ power o h := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    have g : ∑ j ∈ rest o, P.w i j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => P.nonneg i j)).trans (P.total i).le
    simpa using mul_le_mul_of_nonneg_right g (sq_nonneg (h i))
  have w : ∑ i ∈ rest o, ∑ j ∈ rest o, P.w i j*(h j)^2 ≤ power o h := by
    rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [P.symm j i]
    exact z
  have g : (∑ i ∈ rest o, ∑ j ∈ rest o, P.w i j*h i*h j) ≤
      ∑ i ∈ rest o, ∑ j ∈ rest o, (P.w i j*(h i)^2 + P.w i j*(h j)^2)/2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    linarith only [mul_nonneg (P.nonneg i j) (sq_nonneg (h i-h j))]
  simp only [← sum_div,sum_add_distrib] at g
  linarith

theorem diffuse (r : Response P o h μ) (top : h o = 1/2) :
    4*μ^2*power o h ≤ conc P o := by
  have g : (1+μ)*power o h =
      (∑ i ∈ rest o, ∑ j ∈ rest o, P.w i j*h i*h j) +
      (∑ i ∈ rest o, P.w o i*h i)/2 := by
    unfold power
    rw [mul_sum,sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have z := r.law i (mem_erase.mp hi).1
    rw [← sum_erase_add univ _ (mem_univ o),top,P.symm i o] at z
    have e : ∑ j ∈ rest o, P.w i j*h i*h j = (∑ j ∈ rest o, P.w i j*h j)*h i := by
      rw [sum_mul]; apply sum_congr rfl; intro j _; ring
    rw [e]
    unfold rest
    linear_combination h i * z
  have m : 2*μ*power o h ≤ ∑ i ∈ rest o, P.w o i*h i := by
    linarith only [g,contraction P o h]
  have cs := sum_mul_sq_le_sq_mul_sq (rest o) (P.w o) h
  have eq : ∑ i ∈ rest o, (P.w o i)^2 = conc P o := by
    unfold rest conc
    simp [P.diag]
  rw [eq] at cs
  have nn : 0 ≤ power o h := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with zero|pos
  · rw [← zero,mul_zero]; exact sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ pos
  have pn := r.pin
  have v := (pow_le_pow_left₀ (by positivity) m 2).trans cs
  change _ ≤ conc P o * power o h at v
  linarith only [v]

theorem load (r : Response P o h μ) (top : h o = 1/2)
    {c : ℝ} (cp : 0 < c) (mass : c ≤ ∑ j ∈ rest o, h j) :
    (c/(1+2*c))^2 * conc P o ≤ power o h := by
  have g := flux r
  have mp := r.pin
  have w : 0 ≤ ∑ i, P.w o i*h i :=
    sum_nonneg (fun j _ => mul_nonneg (P.nonneg o j) (r.pos j))
  have l : 2*c*(1+μ) ≤ 1+2*c := by
    linarith [mul_le_mul_of_nonneg_left mass mp.le]
  have t := pow_le_pow_left₀ (by positivity) l 2
  rw [div_pow, div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have nn : 0 ≤ power o h := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (direct r top) (sq_nonneg c),
    mul_le_mul_of_nonneg_right t nn]

omit [DecidableEq I] in
theorem support_size (P : Coupling I) (o : I) :
    1 ≤ ((univ.filter (fun j => P.w o j ≠ 0)).card:ℝ) * conc P o := by
  let S := univ.filter (fun j => P.w o j ≠ 0)
  have eq : ∑ j ∈ S, P.w o j = 1 := by
    rw [← P.total o]
    apply sum_subset (filter_subset _ _)
    intro j _ ne
    simpa [S] using ne
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (P.w o)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,eq] at cs
  have g : ∑ j ∈ S, (P.w o j)^2 ≤ conc P o :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact cs.trans (mul_le_mul_of_nonneg_left g (by positivity))

variable {n : ℕ} [NeZero n] {a b ε : ℝ}
def price (a b : ℝ) := (required a b/(1+2*required a b))^2

theorem necessary (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t i, |oddW (γ t) i| = 1/2 ∧
      ∀ (Q : Coupling (Sites n)) j μ, Response Q j (signal (γ t)) μ →
        j = Sum.inr i ∧ price a b * conc Q j ≤ ε := by
  obtain ⟨t,i,hi,mx,floor,small,_⟩ := helpers hn ha hb γ budget
  refine ⟨t,i,hi,?_⟩
  intro Q j μ bal
  let x := γ t
  let u : Sites n := Sum.inr i
  have top : signal x u = 1/2 := (readout hi mx u).2 rfl
  have all (k : Sites n) : signal x k ≤ signal x u := by
    rw [top]
    cases k <;> exact abs_sub_round _
  have eq := peak bal (show 0 < signal x u by rw [top]; norm_num) all
  change Sum.inr i = j at eq
  subst j
  refine ⟨rfl,?_⟩
  have bp : 0 < b := by linarith
  have cp : 0 < required a b := div_pos (by linarith) (by positivity)
  have z : offsets x i u = 0 := by simp [u,offsets,E]
  have e (k : Sites n) (hk : k ∈ univ.erase u) : signal x k = offsets x i k := by
    rw [(readout (x:=x) hi mx k).1,ite_eq_right (mem_erase.mp hk).1]
  have total : required a b ≤ ∑ k ∈ univ.erase u, signal x k := by
    rw [sum_congr rfl e,← add_zero (∑ k ∈ univ.erase u, offsets x i k),
        ← z,sum_erase_add _ _ (mem_univ u),Fintype.sum_sum_type]
    simpa [mass,offsets,sum_add_distrib,required,x] using floor
  refine (load bal top cp total).trans ?_
  change (∑ k ∈ univ.erase u, (signal x k)^2) ≤ ε
  rw [sum_congr rfl (fun k hk => congrArg (fun t : ℝ => t^2) (e k hk))]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans small

def count (I : Type) [Fintype I] : ℝ := Fintype.card I - (1:ℝ)

private theorem size (i : I) : ((rest i).card:ℝ) = count I := by
  unfold rest count
  rw [card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
  simp

def uniform (big : 0 < count I) : Coupling I where
  w i j := if i=j then 0 else 1/count I
  nonneg := by intro i j; split <;> positivity
  symm := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [h,Ne.symm h]
  diag := by intro i; simp
  total := by
    intro i
    rw [← sum_erase_add univ _ (mem_univ i)]
    have eq (j : I) (hj : j ∈ rest i) : (if i=j then (0:ℝ) else 1/count I) = 1/count I :=
      ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    rw [← show rest i = univ.erase i from rfl,sum_congr rfl eq,sum_const,nsmul_eq_mul,size]
    simp [big.ne']

def flat (o : I) (c : ℝ) (i : I) := if i=o then (1:ℝ)/2 else c/count I

theorem flat_response (big : 0 < count I) (o : I) {c : ℝ} (cp : 0 < c) (cs : 2*c < count I) :
    Response (uniform big) o (flat o c) (1/(2*c)-1/count I) := by
  refine ⟨sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) cs),?_,?_⟩
  · intro i; unfold flat; split <;> positivity
  intro i hi
  have eq (j : I) (hj : j ∈ rest i) :
      (uniform big).w i j * flat o c j = 1/count I * flat o c j := by
    simp [uniform,Ne.symm (mem_erase.mp hj).1]
  rw [← sum_erase_add univ _ (mem_univ i),(uniform big).diag,zero_mul,add_zero,
    ← show rest i = univ.erase i from rfl,sum_congr rfl eq,← mul_sum]
  have e (j : I) (hj : j ∈ rest o) : flat o c j = c/count I :=
    ite_eq_right (mem_erase.mp hj).1
  have g : ∑ j ∈ rest o, flat o c j = c := by
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,size]
    field_simp
  have q := sum_erase_add univ (flat o c) (mem_univ o)
  have r := sum_erase_add univ (flat o c) (mem_univ i)
  change (∑ j ∈ rest o, flat o c j) + _ = _ at q
  change (∑ j ∈ rest i, flat o c j) + _ = _ at r
  rw [g] at q
  rw [show ∑ j ∈ rest i, flat o c j = c+flat o c o-flat o c i by linarith]
  simp [flat,hi]
  field_simp
  ring

theorem flat_power (big : 0 < count I) (o : I) (c : ℝ) :
    power o (flat o c) = c^2/count I := by
  have e (j : I) (hj : j ∈ rest o) : (flat o c j)^2 = (c/count I)^2 := by
    simp [flat,(mem_erase.mp hj).1]
  unfold power
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,size]
  field_simp

theorem optimal (big : 0 < count I) (o : I) (h : I → ℝ) {c : ℝ} (cp : 0 ≤ c)
    (mass : c ≤ ∑ j ∈ rest o, h j) : power o (flat o c) ≤ power o h := by
  have cs := sum_mul_sq_le_sq_mul_sq (rest o) (fun _ => (1:ℝ)) h
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,size] at cs
  rw [flat_power big,div_le_iff₀ big,mul_comm]
  exact (pow_le_pow_left₀ cp mass 2).trans cs

theorem flat_forces_uniform {c : ℝ} (cs : 2*c < count I)
    (big : 0 < count I) (r : Response P o (flat o c) μ) :
    ∀ i j, i ≠ o → j ≠ o → P.w o i = P.w o j := by
  have eq (i : I) (hi : i ≠ o) :
      (1+μ)*(c/count I) = (1-P.w o i)*(c/count I) + P.w o i*(1/2) := by
    have z := r.law i hi
    have e (k : I) (hk : k ∈ univ.erase o) :
        P.w i k * flat o c k = P.w i k*(c/count I) := by
      simp [flat,(mem_erase.mp hk).1]
    rw [← sum_erase_add univ _ (mem_univ o),sum_congr rfl e,← sum_mul,
      sum_erase_eq_sub (mem_univ o),P.total,P.symm i o] at z
    simpa [flat,hi] using z
  intro i j hi hj
  have t : 0 < 1/2-c/count I := sub_pos.mpr ((div_lt_iff₀ big).mpr (by linarith))
  apply mul_right_cancel₀ t.ne'
  linarith only [eq i hi,eq j hj]
end
end DeepThought.SlipSpread
