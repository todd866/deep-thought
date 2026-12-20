import EconomicalEdge
noncomputable section
namespace DeepThought.TwinEdge
open CurvatureTable NormalBudget CapRigidity DominantChannels EconomicalEdge
variable {n m : ℕ} {p q : Fin n}

def broad (t : ℝ) (P : Prop) [Decidable P] : ℝ := if P then t-1 else 1

def weight (t : ℝ) (p q i : Fin n) : Vec (n+1) :=
  Fin.cons (broad t (i=p ∨ i=q)) fun k =>
    if k=p ∨ k=q then broad t (i=k) else if k=i then 1 else 0

def act (t : ℝ) (p q : Fin n) (x : Word n) : Vec (n+1) :=
  Fin.cons (if x p = false ∧ x q = false then 1/t else 0) fun k =>
    if k=p ∨ k=q then (if x p ≠ x q ∧ x k = false then 1/t else 0) else target x k

theorem spread {S : Finset (Fin n)} (i : ↥S) (w : Fin n → ℝ)
    (lo : ∀ j, 1 ≤ w j) (hi : w i.val ≤ (S.card : ℝ)-1) :
    2 * w i.val ≤ ∑ j : ↥S, w j.val := by
  have le : ∑ j : ↥S, (1 + if j = i then w i.val - 1 else 0) ≤
      ∑ j : ↥S, w j.val := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = i
    · simp [e]
    · simpa [e] using lo j.val
  rw [Finset.sum_add_distrib] at le
  simp at le ⊢
  linarith

theorem thwart (ne : p ≠ q) (size : m+1 = n) (big : 2 < m)
    (S : Finset (Fin n)) (sz : S.card = m) :
    ∃ i : ↥S, ∀ k, ¬ Owns (fun j : ↥S => weight m p q j.val) i k := by
  have some : p ∈ S ∨ q ∈ S := by
    by_contra! off
    have le := Finset.card_le_univ (insert p (insert q S))
    rw [Finset.card_insert_of_notMem (by simp [ne,off.1]),
        Finset.card_insert_of_notMem off.2,Fintype.card_fin] at le
    omega
  obtain ⟨i,special⟩ : ∃ i : ↥S, i.val = p ∨ i.val = q := by
    rcases some with h|h
    · exact ⟨⟨p,h⟩,Or.inl rfl⟩
    · exact ⟨⟨q,h⟩,Or.inr rfl⟩
  have gt : (2:ℝ) < m := by exact_mod_cast big
  refine ⟨i,fun k => not_lt_of_ge ?_⟩
  cases k using Fin.cases with
  | zero =>
    simp only [weight,Fin.cons_zero]
    apply spread i (fun l => broad m (l=p ∨ l=q))
    · intro j; unfold broad; split <;> linarith
    · rw [sz]; unfold broad; split <;> linarith
  | succ k =>
    simp only [weight,Fin.cons_succ]
    by_cases h : k=p ∨ k=q
    · simp only [h,ite_true]
      apply spread i (fun l => broad m (l=k))
      · intro j; unfold broad; split <;> linarith
      · rw [sz]; unfold broad; split <;> linarith
    · have e : k ≠ i.val := fun eq => h (eq ▸ special)
      simp only [ite_eq_right h,ite_eq_right e,mul_zero]
      apply Finset.sum_nonneg
      intro j _
      split <;> norm_num

theorem response (ne : p ≠ q) (t : ℝ) (i : Fin n) (x : Word n) :
    dot (weight t p q i) (act t p q x) =
    (broad t (i=p ∨ i=q) * (if x p = false ∧ x q = false then 1/t else 0)) +
    (broad t (i=p) * (if x p ≠ x q ∧ x p = false then 1/t else 0) +
     broad t (i=q) * (if x p ≠ x q ∧ x q = false then 1/t else 0) +
     (if i=p ∨ i=q then 0 else target x i)) := by
  unfold dot
  rw [Fin.sum_univ_succ]
  congr 1
  let f := fun k : Fin n => weight t p q i k.succ * act t p q x k.succ
  have expand (k : Fin n) : f k =
      (if k=p then f p else 0) + (if k=q then f q else 0) +
        (if k=i then (if i=p ∨ i=q then 0 else target x i) else 0) := by
    by_cases hp : k=p
    · subst k; by_cases e : p=i
      · subst i; simp [ne]
      · simp [ne,e]
    by_cases hq : k=q
    · subst k; by_cases e : q=i
      · subst i; simp [hp]
      · simp [hp,e]
    by_cases e : k=i
    · subst k; simp [f,weight,act,hp,hq]
    · simp [f,weight,act,hp,hq,e]
  change ∑ k, f k = _
  rw [Finset.sum_congr rfl (fun k _ => expand k)]
  simp [Finset.sum_add_distrib,f,weight,act]

theorem adaptive (ne : p ≠ q) (size : m+1 = n) (big : 2 < m) :
    ∃ (u : Fin n → Vec 1) (v : Word n → Vec 1) (h : Fin n → Word n → Vec 1)
      (a : Fin n → Vec (n+1)) (b : Word n → Vec (n+1)),
      robust (1/2) u v h ∧ Cap 1 h ∧ (∀ i k, 0 ≤ a i k) ∧ (∀ x k, 0 ≤ b x k) ∧
      (∀ i x, dot (h i x) (h i x) = target x i) ∧
      (∀ i x, |dot (h i x) (h i x) - dot (a i) (b x)| ≤ 1 / m) ∧
      ∀ S : Finset (Fin n), S.card = m →
        ∃ i : ↥S, ∀ k, ¬ Owns (fun j : ↥S => a j.val) i k := by
  have gt : (2:ℝ) < m := by exact_mod_cast big
  have pos : (0:ℝ) < m := by linarith
  let h : Fin n → Word n → Vec 1 := fun i x _ => target x i
  refine ⟨fun _ _ => 1, fun _ _ => 1/2,h,weight m p q,act m p q,?_,?_,?_,?_,?_,?_,
    thwart ne size big⟩
  · intro i x
    cases e : x i <;> norm_num [gauss,h,target,dot,e]
  · intro i x
    cases e : x i <;> norm_num [h,target,dot,e]
  · intro i k
    cases k using Fin.cases <;> simp only [weight,Fin.cons_zero,Fin.cons_succ,broad] <;>
      split_ifs <;> linarith
  · intro x k
    cases k using Fin.cases <;> simp only [act,Fin.cons_zero,Fin.cons_succ,target] <;>
      split_ifs <;> positivity
  · intro i x
    cases e : x i <;> simp [dot,h,target,e]
  · intro i x
    have price : dot (h i x) (h i x) = target x i := by
      cases e : x i <;> simp [dot,h,target,e]
    rw [price,response ne]
    have rem : ((m : ℝ)-1)*(1 / m) = 1 - 1 / m := by field_simp
    simp only [one_div] at rem
    rw [abs_le]
    by_cases a : i=p
    · subst i
      cases ep : x p <;> cases eq : x q <;>
        simp [target,broad,ep,ne,rem]
    by_cases c : i=q
    · subst i
      cases ep : x p <;> cases eq : x q <;>
        simp [target,broad,eq,ne.symm,rem]
    cases ep : x p <;> cases eq : x q <;>
      simp [broad,a,c]

theorem decode {y : ℝ} (big : 2 < m) (x : Word n) (i : Fin n)
    (close : |target x i - y| ≤ 1 / m) : (y < 1/2 ↔ x i = true) := by
  have gt : (2:ℝ) < m := by exact_mod_cast big
  have lt : (1:ℝ) / m < 1/2 := by
    rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < m) (by norm_num : (0:ℝ) < 2)]
    linarith
  obtain ⟨lo,hi⟩ := abs_le.mp close
  cases e : x i <;> simp only [target,e,Bool.false_eq_true,ite_false,ite_true] at lo hi ⊢ <;>
    simp only [iff_true,iff_false,not_lt] <;> linarith

end DeepThought.TwinEdge
