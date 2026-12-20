import ProbeRank
noncomputable section
namespace DeepThought.ProbeFrequency
open Finset ProbeScale ProbeThree ProbeWidth ProbeCarry ProbeRank
open scoped Classical
abbrev Plan := ProbeThree.Tree 2
variable {S : Finset ℕ} {n : ℕ}

-- Number of continuing sign strings whose final policy is outside P.
def miss (P : Finset Plan) : (n : ℕ) → ProbeThree.Tree (n+2) → ℕ
  | 0, p => if p ∈ P then 0 else 1
  | n+1, .ask _ next => miss P n (next true) + miss P n (next false)

theorem covered (P : Finset Plan) (p : ProbeThree.Tree (n+2)) (z : miss P n p = 0) :
    Uses (fun a : P => a.val) n p := by
  induction n with
  | zero =>
    have m : p ∈ P := by simpa [miss] using z
    exact ⟨⟨p,m⟩,rfl⟩
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [miss] at z
      intro b
      cases b <;> apply ih <;> omega

theorem tailBound (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (P : Finset Plan) (k : ℕ) (sz : P.card ≤ k) (le : k ≤ n) :
    2^(n-k) ≤ miss P n p := by
  induction n generalizing S with
  | zero =>
    have e : P = ∅ := card_eq_zero.mp (by omega)
    simp [miss,e]
  | succ n ih =>
    by_cases eq : k = n+1
    · have pos : miss P (n+1) p ≠ 0 := by
        intro z
        have u := covered P p z
        have b := (exactStates full P).mp ⟨_,p,h,u⟩
        rw [Fintype.card_coe] at b
        omega
      rw [eq,Nat.sub_self,pow_zero]; omega
    cases p with
    | ask w next =>
      obtain ⟨T,ok,_⟩ := splitFull h full
      have a := ih _ (ok true).2.2 (ok true).2.1 (by omega)
      have b := ih _ (ok false).2.2 (ok false).2.1 (by omega)
      rw [miss,show n+1-k = n-k+1 by omega,pow_succ]
      omega

theorem fewer {P Q : Finset Plan} (sub : P ⊆ Q) (p : ProbeThree.Tree (n+2)) :
    miss Q n p ≤ miss P n p := by
  induction n with
  | zero =>
    simp only [miss]
    split_ifs <;> first | omega | grind
  | succ n ih =>
    cases p with
    | ask w next => rw [miss,miss]; exact Nat.add_le_add (ih _) (ih _)

-- A single policy tree attains every tail bound with nested shortlists.
theorem rolling (n : ℕ) (R : Finset ℕ) (h : R.card = 11+49*n) :
    ∃ M : ℕ → Finset Plan, (∀ k ≤ n, (M k).card ≤ k) ∧ Monotone M ∧
    ∀ A : Finset ℕ, A.card ≤ 49 →
      ∃ (p : ProbeThree.Tree (n+2)) (last : Plan), Works noise p (A ∪ R) ∧
        (∀ k ≤ n, miss (M k) n p ≤ 2^(n-k)) ∧ miss (insert last (M n)) n p = 0 := by
  induction n generalizing R with
  | zero =>
    refine ⟨fun _ => ∅,by simp,monotone_const,?_⟩
    intro A a
    have cap : Can noise 2 (A ∪ R) := by
      apply (plateau 0 _).mpr
      have := card_union_le A R
      omega
    obtain ⟨p,hp⟩ := (equivalent (by norm_num [noise])).mpr cap
    exact ⟨p,p,hp,by simp [miss],by simp [miss]⟩
  | succ n ih =>
    obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show 49 ≤ R.card by omega)
    have rest : (R \ B).card = 11+49*n := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨M,size,mono,plans⟩ := ih _ rest
    obtain ⟨q,f,hq,tq,zq⟩ := plans B sz.le
    let L (k : ℕ) := if k ≤ n then M k else insert f (M n)
    have ln : L (n+1) = insert f (M n) := by simp [L]
    refine ⟨L,?_,?_,?_⟩
    · intro k hk
      unfold L; split
      · exact size k (by assumption)
      · have := card_insert_le f (M n); have := size n le_rfl; omega
    · intro i j le
      unfold L; split_ifs
      · exact mono le
      · exact (mono (by assumption : i ≤ n)).trans (subset_insert _ _)
      · omega
      · exact Subset.refl _
    intro A a
    obtain ⟨p,g,hp,tp,zp⟩ := plans A a
    refine ⟨.ask (compareBlocks A B) (fun b => if b then p else q),g,?_,?_,?_⟩
    · simpa only [union_sdiff_of_subset sub] using stage a sz.le hp hq
    · intro k hk
      simp only [miss,ite_true,Bool.false_eq_true,ite_false]
      by_cases le : k ≤ n
      · rw [show L k = M k by simp [L,le],show n+1-k = n-k+1 by omega,pow_succ]
        have := tp k le; have := tq k le; omega
      · rw [show k = n+1 by omega,ln,zq]
        have v := fewer (subset_insert f (M n)) p
        have u := tp n le_rfl
        simp at u ⊢
        omega
    · simp only [miss,ite_true,Bool.false_eq_true,ite_false,ln]
      have v := fewer (subset_insert g (insert f (M n))) q
      have u := fewer (insert_subset_insert (a := g) (subset_insert f (M n))) p
      omega


-- One more yes/no question whenever the previous shortlist missed.
def questions (M : ℕ → Finset Plan) (n : ℕ) (p : ProbeThree.Tree (n+2)) :=
  ∑ k ∈ range n, miss (M k) n p

theorem geometric (n : ℕ) : (∑ k ∈ range n, (2:ℕ)^(n-k)) + 2 = 2^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have e : ∑ k ∈ range n, (2:ℕ)^(n+1-k) = (∑ k ∈ range n, (2:ℕ)^(n-k))*2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [show n+1-k = n-k+1 by omega,pow_succ]
    rw [e,show n+1-n = 1 by omega,pow_one,pow_succ 2 (n+1)]
    omega

theorem questionBound (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (M : ℕ → Finset Plan) (size : ∀ k ≤ n, (M k).card ≤ k) :
    2^(n+1) ≤ questions M n p + 2 := by
  rw [← geometric]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro k hk
  have l := (mem_range.mp hk).le
  exact tailBound p h full _ k (size k l) l

theorem sharp (full : S.card = 60+49*n) :
    ∃ (p : ProbeThree.Tree (n+2)) (M : ℕ → Finset Plan) (last : Plan),
      Works noise p S ∧ Monotone M ∧
      (∀ k ≤ n, (M k).card = k ∧ miss (M k) n p = 2^(n-k)) ∧
      miss (insert last (M n)) n p = 0 ∧ questions M n p + 2 = 2^(n+1) := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 49 ≤ S.card by omega)
  have rest : (S \ A).card = 11+49*n := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨M,size,mono,plans⟩ := rolling n _ rest
  obtain ⟨p,last,h,tail,z⟩ := plans A sz.le
  rw [union_sdiff_of_subset sub] at h
  have e (k) (l : k ≤ n) : miss (M k) n p = 2^(n-k) :=
    le_antisymm (tail k l) (tailBound p h full _ k (size k l) l)
  refine ⟨p,M,last,h,mono,?_,z,?_⟩
  · intro k l
    refine ⟨le_antisymm (size k l) ?_,e k l⟩
    by_contra! u
    have b := tailBound p h full (M k) (M k).card le_rfl (by omega)
    rw [e k l] at b
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n-k < n-(M k).card)).not_ge b
  · rw [← geometric]
    unfold questions
    congr 1
    exact sum_congr rfl (fun k hk => e k (mem_range.mp hk).le)

end DeepThought.ProbeFrequency
