import RootProbes
noncomputable section
namespace DeepThought.RootCoin
open NormalBudget RootProbes BalancedTorus
variable {t : ℕ} {s : ℝ}

def ticket (s : ℝ) (z x : Bool) : ℝ := if x=z then (1+s)/2 else (1-s)/2
def law (s : ℝ) (z : Bool) (x : Word t) := ∏ i, ticket s z (x i)

theorem mass (s : ℝ) (z : Bool) (t : ℕ) : ∑ x : Word t, law s z x = 1 := by
  have p : (∏ _i : Fin t, ∑ y : Bool, ticket s z y) = 1 := by
    cases z <;> simp [ticket] <;> ring_nf
  rw [Fintype.prod_sum] at p
  exact p

theorem nonneg (lo : 0 ≤ s) (hi : s ≤ 1) (z : Bool) (x : Word t) :
    0 ≤ law s z x := by
  apply Finset.prod_nonneg
  intro i _
  unfold ticket
  split <;> linarith

def risk (s : ℝ) (g : Word t → Bool) :=
  (∑ x, if g x then law s false x else law s true x)/2

def error (s : ℝ) (t : ℕ) := (∑ x : Word t, min (law s true x) (law s false x))/2

theorem optimal (s : ℝ) (t : ℕ) :
    IsLeast (Set.range (risk (t:=t) s)) (error s t) := by
  constructor
  · refine ⟨fun x => decide (law s false x ≤ law s true x),?_⟩
    unfold risk error
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [decide_eq_true_eq]
    split
    · next h => exact (min_eq_right h).symm
    · next h => exact (min_eq_left (le_of_not_ge h)).symm
  · rintro _ ⟨g,rfl⟩
    unfold risk error
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro x _
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem overlap (s : ℝ) (x : Word t) :
    law s true x * law s false x = ((1-s^2)/4)^t := by
  unfold law
  rw [← Finset.prod_mul_distrib]
  have h (i : Fin t) : ticket s true (x i) * ticket s false (x i) = (1-s^2)/4 := by
    cases e : x i <;> simp [ticket] <;> ring
  simp_rw [h]
  simp [div_pow]

theorem bounds (lo : 0 ≤ s) (hi : s ≤ 1) (t : ℕ) :
    4*(error s t)^2 ≤ (1-s^2)^t ∧ (1-s^2)^t ≤ 4*error s t*(1-error s t) := by
  let l := fun x : Word t => min (law s true x) (law s false x)
  let h := fun x : Word t => max (law s true x) (law s false x)
  have pl (x) : 0 ≤ l x := le_min (nonneg lo hi _ _) (nonneg lo hi _ _)
  have ph (x) : 0 ≤ h x := (pl x).trans (min_le_max)
  have prod (x) : l x * h x = ((1-s^2)/4)^t := by
    unfold l h
    rw [min_mul_max,overlap]
  let A := ∑ x, Real.sqrt (l x) * Real.sqrt (h x)
  have ap : A^2 = (1-s^2)^t := by
    have pc : 0 ≤ ((1-s^2)/4)^t := by
      rw [← prod (fun _ => true)]
      exact mul_nonneg (pl _) (ph _)
    unfold A
    simp_rw [← Real.sqrt_mul (pl _),prod]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow,Real.sq_sqrt pc]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    rw [← pow_mul,mul_comm t,pow_mul,← mul_pow]
    ring_nf
  have loSum : ∑ x, l x = 2 * error s t := by unfold error l; ring
  have hiSum : ∑ x, h x = 2 - 2 * error s t := by
    have eq : (∑ x, l x) + ∑ x, h x = 2 := by
      rw [← Finset.sum_add_distrib]
      simp only [l,h,min_add_max,Finset.sum_add_distrib,mass]
      norm_num
    linarith
  rw [← ap]
  constructor
  · have le : ∑ x, l x ≤ A := by
      apply Finset.sum_le_sum
      intro x _
      calc
        l x = Real.sqrt (l x) * Real.sqrt (l x) := (Real.mul_self_sqrt (pl x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt min_le_max) (Real.sqrt_nonneg _)
    have nn : 0 ≤ ∑ x, l x := Finset.sum_nonneg fun x _ => pl x
    rw [loSum] at le nn
    nlinarith
  · have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => Real.sqrt (l x)) (fun x => Real.sqrt (h x))
    simp_rw [Real.sq_sqrt (pl _),Real.sq_sqrt (ph _),loSum,hiSum] at cs
    unfold A
    linarith

theorem decay {x : ℝ} (hi : x ≤ 1) (t : ℕ) :
    1-t*x ≤ (1-x)^t ∧ (1+t*x)*(1-x)^t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr hi),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg x)]
    · have le : (1+((t:ℝ)+1)*x)*(1-x) ≤ 1+t*x := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg x)]
      linarith [mul_le_mul_of_nonneg_right le (pow_nonneg (sub_nonneg.mpr hi) t),ih.2]

theorem quarter (lo : 0 ≤ s) (hi : s ≤ 1) (t : ℕ) :
    (error s t ≤ 1/4 → 1/4 ≤ t*s^2) ∧
    (3 ≤ t*s^2 → error s t ≤ 1/4) := by
  obtain ⟨a,b⟩ := bounds lo hi t
  obtain ⟨l,h⟩ := decay (x:=s^2) (by nlinarith) t
  constructor
  · intro ok
    nlinarith [sq_nonneg (error s t - 1/4)]
  · intro ok
    have p := pow_nonneg (show 0 ≤ 1-s^2 by nlinarith) t
    nlinarith [mul_nonneg (sub_nonneg.mpr ok) p]

def scale (d : ℕ) : ℝ := 2^(d+1)
def report {d : ℕ} (u : Config d) (x : Bool) : Record d := fun i =>
  let a := read d (u * sign d 1) i
  let b := read d (u * sign d (-1)) i
  (a+b)/2 + (if x then 1 else -1) * scale d * (a-b)/2

theorem unbiased {d : ℕ} (u : Config d) (z : Bool) (i) :
    ticket (1/scale d) z true * report u true i +
    ticket (1/scale d) z false * report u false i =
      read d (u * sign d (if z then 1 else -1)) i := by
  have h : scale d ≠ 0 := by unfold scale; positivity
  cases z <;> simp only [ticket,report,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
    <;> field_simp <;> ring

theorem span {d : ℕ} (u : Config d) :
    output (report u true) (report u false) = 4 := by
  rw [← fixed d u]
  unfold output
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (4:ℝ)^(d+1) = (scale d)^2 by
    unfold scale; rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  simp only [report,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem samples (d t : ℕ) :
    (error (1/scale d) t ≤ 1/4 → (scale d)^2/4 ≤ t) ∧
    (3*(scale d)^2 ≤ t → error (1/scale d) t ≤ 1/4) := by
  have h : 1 ≤ scale d := one_le_pow₀ (by norm_num)
  have pos : 0 < scale d := by linarith
  have r := quarter (by positivity : 0 ≤ 1/scale d)
    (by rw [div_le_iff₀ pos]; linarith) t
  rw [div_pow,one_pow,← div_eq_mul_one_div] at r
  constructor
  · intro ok
    have e := (le_div_iff₀ (by positivity : 0 < (scale d)^2)).mp (r.1 ok)
    linarith
  · intro ok
    exact r.2 ((le_div_iff₀ (by positivity : 0 < (scale d)^2)).mpr ok)

variable {d : ℕ} {σ : Type}

def transcript (probe : σ → Config d) (update : σ → Record d → σ) :
    (t : ℕ) → σ → Word t → List (Record d)
  | 0, _, _ => []
  | t+1, state, x =>
    let y := report (probe state) (x 0)
    y :: transcript probe update t (update state y) (fun i => x i.succ)

theorem readable (probe : σ → Config d) (update : σ → Record d → σ)
    (t : ℕ) (state : σ) : Function.Injective (transcript probe update t state) := by
  induction t generalizing state with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ t ih =>
    intro x y eq
    simp only [transcript,List.cons.injEq] at eq
    obtain ⟨head,tail⟩ := eq
    have dif : report (probe state) true ≠ report (probe state) false := by
      intro e
      have h := span (probe state)
      rw [e] at h
      simp [output] at h
    have bit : x 0 = y 0 := by
      cases a : x 0 <;> cases b : y 0 <;> simp [a,b,dif,Ne.symm dif] at head ⊢
    rw [head] at tail
    have rest := ih _ tail
    funext i
    cases i using Fin.cases with
    | zero => exact bit
    | succ j => exact congrFun rest j

theorem adaptive (probe : σ → Config d) (update : σ → Record d → σ)
    (t : ℕ) (state : σ) :
    IsLeast {e | ∃ g : List (Record d) → Bool,
      risk (1/scale d) (g ∘ transcript probe update t state) = e} (error (1/scale d) t) := by
  obtain ⟨⟨g,eq⟩,low⟩ := optimal (1/scale d) t
  let f := transcript probe update t state
  have inv : Function.LeftInverse (Function.invFun f) f :=
    Function.leftInverse_invFun (readable probe update t state)
  constructor
  · refine ⟨g ∘ Function.invFun f,?_⟩
    have h : (g ∘ Function.invFun f) ∘ f = g := funext fun x => congrArg g (inv x)
    change risk _ ((g ∘ Function.invFun f) ∘ f) = _
    rw [h,eq]
  · rintro _ ⟨dec,rfl⟩
    exact low ⟨_,rfl⟩

end DeepThought.RootCoin
