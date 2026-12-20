import JointCost
noncomputable section
namespace DeepThought.FullDepth
open NormalBudget RootCoin AdaptiveDepth JointCost
variable {d m b t : ℕ}

-- A last move past the bottom cannot create an extra phase level.
def Legal : {m b : ℕ} → Strategy d m b → Prop
  | _,_,.stop _ _ _ => True
  | m,_,.move a => m < d ∧ Legal a
  | _,_,.ask _ _ _ k => ∀ y, Legal (k y)

def runs (S : ℝ) (t : ℕ) (P : Bool → ℝ) :=
  ∃ f : Word t → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ z, P z = ∑ x, law S z x * f x

theorem constant (S : ℝ) (t : ℕ) (p : ℝ) (l : 0 ≤ p) (h : p ≤ 1) :
    runs S t (fun _ => p) := by
  refine ⟨fun _ => p,fun _ => ⟨l,h⟩,fun z => ?_⟩
  rw [← Finset.sum_mul,mass,one_mul]

theorem prepend {S : ℝ} {P : Bool → Bool → ℝ} (h : ∀ y, runs S t (P y)) :
    runs S (t+1) (fun z => ∑ y, ticket S z y * P y z) := by
  unfold runs at h
  choose f hf e using h
  refine ⟨fun x => f (x 0) (fun i => x i.succ),fun x => hf _ _,fun z => ?_⟩
  conv_rhs =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=t) (fun _ => Bool)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [law,Fin.prod_univ_succ,mul_assoc]

theorem weak {s S : ℝ} {P : Bool → Bool → ℝ} (lo : 0 ≤ s) (le : s ≤ S) (pos : 0 < S)
    (h : ∀ y, runs S t (P y)) :
    runs S (t+1) (fun z => ∑ y, ticket s z y * P y z) := by
  let r := (1+s/S)/2
  have l : 0 ≤ r := by unfold r; positivity
  have u : 0 ≤ 1-r := by
    unfold r
    linarith [(div_le_one pos).mpr le]
  let Q := fun y z => r*P y z + (1-r)*P (!y) z
  have mix (y : Bool) : runs S t (Q y) := by
    obtain ⟨f,hf,ef⟩ := h y
    obtain ⟨g,hg,eg⟩ := h (!y)
    refine ⟨fun x => r*f x + (1-r)*g x,fun x => ?_,fun z => ?_⟩
    · exact ⟨add_nonneg (mul_nonneg l (hf x).1) (mul_nonneg u (hg x).1),
        by linarith [mul_le_mul_of_nonneg_left (hf x).2 l,mul_le_mul_of_nonneg_left (hg x).2 u]⟩
    · unfold Q
      rw [ef,eg,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
  have eq : (fun z => ∑ y, ticket s z y * P y z) = (fun z => ∑ y, ticket S z y * Q y z) := by
    funext z
    cases z <;> simp [ticket,Q,r] <;> field_simp <;> ring
  rw [eq]
  exact prepend mix

theorem last (a : Strategy d m (b+1)) (h : m+b = d) (hd : 0 < d) :
    runs (ceiling d d) 1 (prob a) := by
  let S := ceiling d d
  have pos : 0 < S := by
    unfold S ceiling
    exact div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))) (by positivity)
  obtain ⟨c,hc⟩ := complement a
  have L := (bound a (by omega)).2
  have U := (bound c (by omega)).2
  simp only [limit,show m+b = d by omega,hc] at L U
  let f := fun y : Bool => ((1+S)*prob a y - (1-S)*prob a (!y))/(2*S)
  have ok : ∀ y, runs S 0 (fun _ => f y) := by
    intro y
    apply constant
    · exact div_nonneg (sub_nonneg.mpr (L (!y) y)) (by positivity)
    · have u : (1-S)*(1-prob a (!y)) ≤ (1+S)*(1-prob a y) := U (!y) y
      exact (div_le_iff₀ (by positivity : 0 < 2*S)).mpr (by linarith)
  have eq : prob a = (fun z => ∑ y : Bool, ticket S z y * f y) := by
    funext z
    cases z <;> simp [ticket,f] <;> field_simp <;> ring
  rw [eq]
  exact prepend (P:=fun y _ => f y) ok

theorem simulateAll (a : Strategy d m b) (ok : Legal a) (hm : m ≤ d) (hd : 0 < d)
    (budget : m+b = d+(t+1)) : runs (ceiling d d) (t+1) (prob a) := by
  induction a generalizing t with
  | stop f l h => exact constant _ _ f l h
  | @move m b next ih =>
    rw [Legal] at ok
    exact ih ok.2 ok.1 (by omega)
  | @ask m b s l h next ih =>
    cases t with
    | zero => exact last _ (by omega) hd
    | succ t =>
      have le : s ≤ ceiling d d := by
        apply h.trans
        unfold ceiling
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm) _) (by positivity)
      have pos : 0 < ceiling d d := by
        unfold ceiling
        exact div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))) (by positivity)
      rw [Legal] at ok
      exact weak (P:=fun y => prob (next y)) l le pos
        (fun y => ih y (ok y) hm (by omega))

theorem realise (d t : ℕ) (f : Word t → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ a : Strategy d d t, Legal a ∧ ∀ z, prob a z = ∑ x, law (ceiling d d) z x * f x := by
  induction t with
  | zero =>
    let x : Word 0 := Fin.elim0
    refine ⟨.stop _ (hf x).1 (hf x).2, trivial,fun z => ?_⟩
    rw [Fintype.sum_unique]
    simp only [prob,law,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ t ih =>
    let E := Fin.consEquiv (n:=t) (fun _ => Bool)
    choose next ok eq using fun y : Bool => ih (fun x => f (E (y,x))) (fun _ => hf _)
    refine ⟨.ask _ (limits d d le_rfl).1 le_rfl next,?_,fun z => ?_⟩
    · rw [Legal]; exact ok
    rw [prob,← Equiv.sum_comp E,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [law,E,Fin.prod_univ_succ,mul_assoc]

theorem descend (a : Strategy d d t) (ok : Legal a) (k m : ℕ) (e : m+k = d) :
    ∃ c : Strategy d m (t+k), Legal c ∧ prob c = prob a := by
  induction k generalizing m with
  | zero =>
    rw [Nat.add_zero] at e
    subst m
    exact ⟨a,ok,rfl⟩
  | succ k ih =>
    obtain ⟨c,h,p⟩ := ih (m+1) (by omega)
    refine ⟨.move c,?_,p⟩
    rw [Legal]
    exact ⟨by omega,h⟩

theorem equivalence (d t : ℕ) (hd : 0 < d) (P : Bool → ℝ) :
    (∃ a : Strategy d 1 (d+t), Legal a ∧ prob a = P) ↔ runs (ceiling d d) (t+1) P := by
  constructor
  · rintro ⟨a,ok,rfl⟩
    exact simulateAll a ok hd hd (by omega)
  · rintro ⟨f,hf,e⟩
    obtain ⟨a,ok,p⟩ := realise d (t+1) f hf
    obtain ⟨c,h,q⟩ := descend a ok (d-1) 1 (by omega)
    rw [show d+t = t+1+(d-1) by omega]
    exact ⟨c,h,q.trans (funext fun z => (p z).trans (e z).symm)⟩

end DeepThought.FullDepth
