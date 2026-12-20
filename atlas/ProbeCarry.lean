import ProbeWidth
noncomputable section
namespace DeepThought.ProbeCarry
open Finset ProbeScale ProbeThree ProbeWidth
variable {n : ℕ}

-- One stage compares a retained block A and a fresh block B.
-- The unread remainder R goes to both branches.
def compareBlocks (A B : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ A then 10101/100000 else if i ∈ B then -10101/100000 else 0

theorem budget {A B : Finset ℕ} (a : A.card ≤ 49) (b : B.card ≤ 49) (D : Finset ℕ) :
    (∑ i ∈ D, compareBlocks A B i ^ 2) ≤ 1 := by
  let r : ℝ := 10101/100000
  have bound (U : Finset ℕ) (h : U.card ≤ 49) :
      (∑ i ∈ D, if i ∈ U then r^2 else 0) ≤ 49*r^2 := by
    have e := (card_le_card (show D.filter (fun i => i ∈ U) ⊆ U from
      fun _ hi => (mem_filter.mp hi).2)).trans h
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (sq_nonneg _)
  have part (i : ℕ) : compareBlocks A B i ^ 2 ≤
      (if i ∈ A then r^2 else 0) + (if i ∈ B then r^2 else 0) := by
    unfold compareBlocks r; split_ifs <;> norm_num
  apply (sum_le_sum (s := D) (fun i _ => part i)).trans
  rw [sum_add_distrib]
  exact (add_le_add (bound A a) (bound B b)).trans (by norm_num [r])

theorem stage {A B R : Finset ℕ} (a : A.card ≤ 49) (b : B.card ≤ 49)
    {p q : ProbeThree.Tree n} (hp : Works noise p (A ∪ R)) (hq : Works noise q (B ∪ R)) :
    Works noise (.ask (compareBlocks A B) (fun bit => if bit then p else q)) (A ∪ (B ∪ R)) := by
  rw [Works]
  refine ⟨budget a b,fun bit => if bit then A ∪ R else B ∪ R,?_,?_⟩
  · intro bit; cases bit <;> assumption
  intro t bit e i hi
  obtain ⟨m,h⟩ := mem_filter.mp hi
  unfold symbol at e
  split at e
  · cases e
    by_cases sign : 0 ≤ t
    · simp only [sign,decide_true,ite_true]
      by_cases ia : i ∈ A
      · exact mem_union_left _ ia
      rcases mem_union.mp ((mem_union.mp m).resolve_left ia) with ib|ir
      · simp only [compareBlocks,ite_eq_right ia,ite_eq_left ib,noise] at h
        linarith [(abs_le.mp h).2]
      · exact mem_union_right _ ir
    · simp only [sign,decide_false,Bool.false_eq_true,ite_false]
      rcases mem_union.mp m with ia|ir
      · simp only [compareBlocks,ite_eq_left ia,noise] at h
        linarith [(abs_le.mp h).1]
      · exact ir
  · contradiction

-- Each possible carry needs one final plan. Every new block adds at most one.
theorem family (n : ℕ) (R : Finset ℕ) (h : R.card = 11+49*n)
    (X : Finset (Finset ℕ)) (small : ∀ A ∈ X, A.card ≤ 49) :
    ∃ (α : Type) (_ : Fintype α) (menu : α → ProbeThree.Tree 2),
      Fintype.card α ≤ X.card + n ∧
      ∀ A ∈ X, ∃ p : ProbeThree.Tree (n+2), Works noise p (A ∪ R) ∧ Uses menu n p := by
  induction n generalizing R X with
  | zero =>
    have plans (a : X) : ∃ p : ProbeThree.Tree 2, Works noise p (a.val ∪ R) := by
      apply (equivalent (by norm_num [noise])).mpr
      apply (plateau 0 _).mpr
      have := small _ a.property
      have u := card_union_le a.val R
      omega
    choose menu ok using plans
    refine ⟨X,inferInstance,menu,by simp,?_⟩
    intro A ha
    exact ⟨menu ⟨A,ha⟩,ok ⟨A,ha⟩,⟨⟨A,ha⟩,rfl⟩⟩
  | succ n ih =>
    obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show 49 ≤ R.card by omega)
    have rest : (R \ B).card = 11+49*n := by rw [card_sdiff_of_subset sub]; omega
    have good (A) (m : A ∈ insert B X) : A.card ≤ 49 := by
      rcases mem_insert.mp m with rfl|u
      · exact sz.le
      · exact small _ u
    obtain ⟨α,inst,menu,bound,plans⟩ := ih _ rest _ good
    have le := card_insert_le B X
    refine ⟨α,inst,menu,by omega,?_⟩
    intro A ha
    obtain ⟨p,hp,up⟩ := plans A (mem_insert_of_mem ha)
    obtain ⟨q,hq,uq⟩ := plans B (mem_insert_self _ _)
    refine ⟨.ask (compareBlocks A B) (fun bit => if bit then p else q),?_,?_⟩
    · simpa only [union_sdiff_of_subset sub] using stage (small _ ha) sz.le hp hq
    · intro bit; cases bit <;> assumption


theorem recode {α β : Type} (menu : α → ProbeThree.Tree 2) (alt : β → ProbeThree.Tree 2)
    (inc : ∀ a, ∃ b, alt b = menu a) (n : ℕ) (p : ProbeThree.Tree (n+2))
    (h : Uses menu n p) : Uses alt n p := by
  induction n with
  | zero =>
    obtain ⟨a,rfl⟩ := h
    exact inc a
  | succ n ih =>
    cases p with
    | ask w next => exact fun bit => ih (next bit) (h bit)

def Fits (S : Finset ℕ) (n : ℕ) (β : Type) :=
  ∃ (menu : β → ProbeThree.Tree 2) (p : ProbeThree.Tree (n+2)),
    Works noise p S ∧ Uses menu n p

theorem sufficient {S : Finset ℕ} (h : S.card = 60+49*n) (β : Type) [Fintype β]
    (room : n+1 ≤ Fintype.card β) : Fits S n β := by
  classical
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 49 ≤ S.card by omega)
  have rest : (S \ A).card = 11+49*n := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨α,inst,menu,bound,plans⟩ := family n _ rest {A} (by simp [sz])
  obtain ⟨p,hp,u⟩ := plans A (mem_singleton_self _)
  rw [union_sdiff_of_subset sub] at hp
  rw [card_singleton] at bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card β by omega)
  let fallback : ProbeThree.Tree 2 := .ask (fun _ => 0) (fun _ => .ask (fun _ => 0) (fun _ => .stop))
  let alt := Function.extend e menu (fun _ => fallback)
  exact ⟨alt,p,hp,recode menu alt (fun a => ⟨e a,e.injective.extend_apply _ _ _⟩) n p u⟩

theorem necessary {S : Finset ℕ} (h : S.card = 60+49*n) (β : Type) [Fintype β]
    (ok : Fits S n β) : 60+49*n ≤ Fintype.card β * 60 := by
  obtain ⟨menu,p,hp,u⟩ := ok
  exact width menu p hp h u

abbrev Bits (m : ℕ) := Fin m → Bool

theorem withinOne {S : Finset ℕ} (h : S.card = 60+49*n) (m : ℕ)
    (lowerAllows : 60+49*n ≤ 2^m * 60) : Fits S n (Bits (m+1)) := by
  apply sufficient h
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ]
  omega

theorem exactFive {S : Finset ℕ} (h : S.card = 1040) (m : ℕ) :
    Fits S 20 (Bits m) ↔ 5 ≤ m := by
  constructor
  · intro ok
    have b := necessary (n := 20) h _ ok
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at b
    by_contra! e
    interval_cases m <;> norm_num at b
  · intro e
    apply sufficient (n := 20) h
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact le_trans (by decide : 21 ≤ (2:ℕ)^5) (Nat.pow_le_pow_right (by decide) e)

end DeepThought.ProbeCarry
