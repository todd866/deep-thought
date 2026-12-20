import DominantChannels
import CorrectionFeatures
noncomputable section
namespace DeepThought.EconomicalEdge
open CurvatureTable NormalBudget CapRigidity DominantChannels
variable {n : ℕ}

def weight (t : ℝ) (p i : Fin n) : Vec n := fun k =>
  (if k = p then (if i = p then t-1 else 1) else 0) +
  (if k = i then (if i = p then 0 else 1) else 0)

def target (x : Word n) (i : Fin n) : ℝ := if x i then 0 else 1

def act (t : ℝ) (p : Fin n) (x : Word n) : Vec n := fun k =>
  if k = p then target x p / t else target x k

theorem output (t : ℝ) (p i : Fin n) (x : Word n) :
    dot (weight t p i) (act t p x) =
      if i = p then (t-1)*(target x p / t) else target x p / t + target x i := by
  unfold dot weight
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases e : i = p <;> simp [act,e]

theorem missing (S : Finset (Fin n)) (p : ↥S) (k : Fin n) :
    ¬ Owns (fun i : ↥S => weight S.card p.val i.val) p k := by
  unfold Owns
  by_cases e : k = p.val
  · have form (j : ↥S) : weight S.card p.val j.val k =
        1 + (if j = p then (S.card : ℝ)-2 else 0) := by
      by_cases eq : j = p
      · subst j; simp [weight,e]; ring
      · have ne : j.val ≠ p.val := fun h => eq (Subtype.ext h)
        simp [weight,e,ne,Ne.symm ne,eq]
    simp_rw [form]
    rw [Finset.sum_add_distrib]
    simp
    linarith
  · have z : weight S.card p.val p.val k = 0 := by simp [weight,e]
    have nn : 0 ≤ ∑ j : ↥S, weight S.card p.val j.val k := by
      apply Finset.sum_nonneg
      intro j _
      simp [weight,e]
      split_ifs <;> norm_num
    dsimp only
    rw [z]
    linarith

theorem restored (t : ℝ) (p : Fin n) (T : Finset (Fin n)) (off : p ∉ T) (i : ↥T) :
    Owns (fun j : ↥T => weight t p j.val) i i.val := by
  have ne : i.val ≠ p := fun e => off (e ▸ i.property)
  have form (j : ↥T) : weight t p j.val i.val = if j = i then 1 else 0 := by
    by_cases e : j = i
    · subst j; simp [weight,ne]
    · have h : i.val ≠ j.val := fun eq => e (Subtype.ext eq.symm)
      simp [weight,ne,h,e]
  unfold Owns
  simp_rw [form]
  norm_num

theorem edge (S : Finset (Fin n)) (p : ↥S) (size : S.card + 1 = n) (big : 2 < S.card) :
    ∃ (u : Fin n → Vec 1) (v : Word n → Vec 1) (h : Fin n → Word n → Vec 1)
      (a : Fin n → Vec n) (b : Word n → Vec n),
      robust (1/2) u v h ∧ Cap 1 h ∧ (∀ i k, 0 ≤ a i k) ∧ (∀ x k, 0 ≤ b x k) ∧
      (∀ i x, |dot (h i x) (h i x) - dot (a i) (b x)| ≤ 1 / S.card) ∧
      (∀ k, ¬ Owns (fun i : ↥S => a i.val) p k) ∧
      (∀ T : Finset (Fin n), p.val ∉ T → ∀ i : ↥T, Owns (fun j : ↥T => a j.val) i i.val) ∧
      (∀ r (c : Fin n → Vec r) (f : Word n → Vec r),
        (∀ i x, 0 ≤ dot (c i) (f x)) →
        (∀ i x, |dot (h i x) (h i x) - dot (c i) (f x)| ≤ 1 / S.card) → n ≤ r) := by
  have gt : (2 : ℝ) < S.card := by exact_mod_cast big
  have pos : (0 : ℝ) < S.card := by linarith
  let u : Fin n → Vec 1 := fun _ _ => 1
  let v : Word n → Vec 1 := fun _ _ => 1/2
  let h : Fin n → Word n → Vec 1 := fun i x _ => target x i
  have ok : robust (1/2) u v h := by
    intro i x
    cases e : x i <;> norm_num [gauss,dot,u,v,h,target,e]
  refine ⟨u,v,h,weight S.card p.val,act S.card p.val,ok,?_,?_,?_,?_,missing S p,restored _ _,?_⟩
  · intro i x
    cases e : x i <;> norm_num [h,target,dot,e]
  · intro i k
    unfold weight
    split_ifs <;> linarith
  · intro x k
    unfold act target
    split_ifs <;> positivity
  · intro i x
    rw [output]
    have price : dot (h i x) (h i x) = target x i := by
      cases e : x i <;> simp [dot,h,target,e]
    rw [price]
    have rem : 1 - ((S.card : ℝ)-1)*(1 / S.card) = 1 / S.card := by
      field_simp
      ring
    by_cases e : i = p.val
    · subst i
      rw [ite_eq_left rfl]
      rcases (show target x p.val = 0 ∨ target x p.val = 1 by unfold target; split <;> simp) with z|o
      · rw [z,zero_div,mul_zero,sub_zero,abs_zero]; positivity
      · rw [o,rem,abs_of_pos (by positivity : (0:ℝ) < 1/S.card)]
    · rw [ite_eq_right e,show target x i - (target x p.val / S.card + target x i) =
          -(target x p.val / S.card) by ring,abs_neg]
      cases q : x p.val <;> simp [target,q,abs_of_pos pos]
  · intro r c f nn close
    have lt : (1 : ℝ) / S.card < 1/2 := by rw [div_lt_div_iff₀ pos (by norm_num : (0:ℝ)<2)]; linarith
    have z := CorrectionFeatures.approximate ok (by omega) c f nn
      (fun i x => lt_of_le_of_lt (close i x) lt)
    omega
end DeepThought.EconomicalEdge
