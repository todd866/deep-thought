import DepthFrontier
noncomputable section
namespace DeepThought.AdaptiveDepth
open NormalBudget RootCoin
variable {S s p q : ℝ} {t : ℕ}

def value (S : ℝ) (t : ℕ) (p q : ℝ) :=
  ∑ x : Word t, min (p * law S true x) (q * law S false x)

def step (S : ℝ) (t : ℕ) (p q s : ℝ) :=
  ∑ y : Bool, value S t (p * ticket s true y) (q * ticket s false y)

theorem unfoldValue (S : ℝ) (t : ℕ) (p q : ℝ) :
    value S (t+1) p q = step S t p q S := by
  unfold step value
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=t) (fun _ => Bool)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  simp [law,Fin.prod_univ_succ,mul_assoc]

theorem prefer (lo : 0 ≤ s) (le : s ≤ S) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∑ y : Bool, min (p*ticket S true y) (q*ticket S false y)) ≤
    ∑ y : Bool, min (p*ticket s true y) (q*ticket s false y) := by
  have a := mul_nonneg hp lo
  have b := mul_nonneg hq lo
  have c := mul_le_mul_of_nonneg_left le hp
  have d := mul_le_mul_of_nonneg_left le hq
  simp [ticket,min_def]
  split_ifs <;> linarith

theorem strongest (lo : 0 ≤ s) (le : s ≤ S) (hi : S ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (t : ℕ) :
    value S (t+1) p q ≤ step S t p q s := by
  rw [unfoldValue]
  unfold step value
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Bool)) (t:=Finset.univ (α:=Word t))]
  apply Finset.sum_le_sum
  intro x _
  have h := prefer lo le (mul_nonneg hp (nonneg (lo.trans le) hi true x))
    (mul_nonneg hq (nonneg (lo.trans le) hi false x))
  simpa only [mul_right_comm p (law S true x),mul_right_comm q (law S false x)] using h

inductive Plan (S : ℝ) : ℕ → Type
  | guess (z : Bool) : Plan S 0
  | ask {n : ℕ} (s : ℝ) (lo : 0 ≤ s) (le : s ≤ S) (next : Bool → Plan S n) : Plan S (n+1)

def loss : {n : ℕ} → Plan S n → ℝ → ℝ → ℝ
  | _,.guess z,p,q => if z then q else p
  | _,.ask s _ _ next,p,q =>
    ∑ y : Bool, loss (next y) (p*ticket s true y) (q*ticket s false y)

theorem best (lo : 0 ≤ S) (hi : S ≤ 1) (t : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsLeast (Set.range (fun a : Plan S t => loss a p q)) (value S t p q) := by
  induction t generalizing p q with
  | zero =>
    have v : value S 0 p q = min p q := by simp [value,law,Word]
    rw [v]
    constructor
    · refine ⟨.guess (decide (q ≤ p)),?_⟩
      simp [loss,min_def]; split_ifs <;> linarith
    · rintro _ ⟨a,rfl⟩
      cases a with
      | guess z => cases z <;> simp [loss]
  | succ t ih =>
    have sub (s : ℝ) (a : 0 ≤ s) (b : s ≤ S) (y : Bool) :=
      ih (mul_nonneg hp (show 0 ≤ ticket s true y by unfold ticket; split <;> linarith))
         (mul_nonneg hq (show 0 ≤ ticket s false y by unfold ticket; split <;> linarith))
    constructor
    · choose next eq using fun y => (sub S lo le_rfl y).1
      refine ⟨.ask S lo le_rfl next,?_⟩
      rw [unfoldValue]
      exact Finset.sum_congr rfl (fun y _ => eq y)
    · rintro _ ⟨a,rfl⟩
      cases a with
      | ask s l h next =>
        apply (strongest l h hi hp hq t).trans
        exact Finset.sum_le_sum fun y _ => (sub s l h y).2 ⟨next y,rfl⟩

theorem equalPrior (lo : 0 ≤ S) (hi : S ≤ 1) (t : ℕ) :
    IsLeast (Set.range (fun a : Plan S t => loss a (1/2) (1/2))) (error S t) := by
  have eq : value S t (1/2) (1/2) = error S t := by
    unfold value error
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    simp only [min_def]
    split_ifs <;> linarith
  rw [← eq]
  exact best lo hi t (by norm_num) (by norm_num)

open DepthFrontier PhaseGain BalancedTorus

def ceiling (d m : ℕ) : ℝ := (2^m-1)/2^d

theorem cap (d m : ℕ) (z w : TorusEncoding.Phases (nodes d))
    (c : confined d m z w) (i : input z w = 4) (e : cost d 0 0 z w = 4*s^2) :
    s ≤ ceiling d m := by
  have r := restricted d m 0 0 1 (by norm_num) (by norm_num) (by norm_num) z w c
  rw [i,e,show (4:ℝ)^d = ((2:ℝ)^d)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num] at r
  unfold ceiling
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^d)]
  have h : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  by_contra! bad
  linarith [mul_pos (sub_pos.mpr bad) (show 0 < s*2^d + (2^m-1) by linarith)]

theorem tradeoff (d m t : ℕ) (h : m ≤ d) :
    (∀ a : Plan (ceiling d m) t, loss a (1/2) (1/2) ≤ 1/4 →
      1/4 ≤ t * (ceiling d m)^2) ∧
    (3 ≤ t * (ceiling d m)^2 → ∃ a : Plan (ceiling d m) t, loss a (1/2) (1/2) ≤ 1/4) := by
  have lo : 0 ≤ ceiling d m := div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  have hi : ceiling d m ≤ 1 := by
    unfold ceiling
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^d)]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h]
  obtain ⟨⟨a,eq⟩,low⟩ := equalPrior lo hi t
  obtain ⟨need,enough⟩ := quarter lo hi t
  exact ⟨fun b ok => need ((low ⟨b,rfl⟩).trans ok),fun ok => ⟨a,eq.trans_le (enough ok)⟩⟩

end DeepThought.AdaptiveDepth
