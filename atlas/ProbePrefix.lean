import ProbeFrequency
noncomputable section
namespace DeepThought.ProbePrefix
open Finset ProbeThree ProbeWidth ProbeFrequency
open scoped Classical
variable {S : Finset ℕ} {n : ℕ}

def charge (P : Finset Plan) (L : Plan → ℕ) (z : ℕ) :
    (n : ℕ) → ProbeThree.Tree (n+2) → ℝ
  | 0, p => if p ∈ P then 0 else (L p:ℝ)-z
  | n+1, .ask _ next => charge P L z n (next true) + charge P L z n (next false)

theorem peel (p : ProbeThree.Tree (n+2)) (P : Finset Plan) (L : Plan → ℕ) (z : ℕ)
    (a : Plan) :
    charge P L z n p = ((L a:ℝ)-z) * miss P n p + charge (insert a P) L (L a) n p := by
  induction n with
  | zero =>
    by_cases e : p = a
    · subst p; simp [charge,miss]
    · by_cases m : p ∈ P <;> simp [charge,miss,e,m]
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [charge,miss,charge,ih (next true),ih (next false),Nat.cast_add]
      ring

theorem nonneg (p : ProbeThree.Tree (n+2)) (P Q : Finset Plan) (L : Plan → ℕ) (z : ℕ)
    (h : miss (P ∪ Q) n p = 0) (l : ∀ a ∈ Q, z ≤ L a) :
    0 ≤ charge P L z n p := by
  induction n with
  | zero =>
    have m : p ∈ P ∪ Q := by by_contra e; simp only [miss,ite_eq_right e] at h; contradiction
    rw [charge]; split
    · exact le_rfl
    · exact sub_nonneg.mpr (Nat.cast_le.mpr (l _ ((mem_union.mp m).resolve_left (by assumption))))
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [miss] at h
      rw [charge]; exact add_nonneg (ih _ (by omega)) (ih _ (by omega))

theorem dyadic (k l : ℕ) :
    (k:ℝ)+1 ≤ l + 2^k * (1/(2:ℝ)^l) := by
  rcases le_or_gt l k with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (1:ℝ) + d ≤ 2^d := by
      simpa [one_add_one_eq_two] using one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) d
    rw [pow_add,Nat.cast_add,mul_comm ((2:ℝ)^l),mul_assoc,mul_one_div,div_self (by positivity)]
    linarith
  · have e : (k:ℝ)+1 ≤ l := by exact_mod_cast h
    exact e.trans (le_add_of_nonneg_right (by positivity))

-- The unused code space is charged at one unit per continuing history.
theorem residual (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (L : Plan → ℕ) (b k z : ℕ)
    (P Q : Finset Plan) (sum : k+b = n) (sz : P.card ≤ k)
    (cov : miss (P ∪ Q) n p = 0) (low : ∀ a ∈ Q, z ≤ L a) :
    2^b * ((k:ℝ)+3-z) ≤ charge P L z n p +
      2^n * (∑ a ∈ Q, 1/(2:ℝ)^(L a)) + 2 := by
  induction b generalizing k z P Q with
  | _ =>
    have m : (2:ℝ)^(n-k) ≤ (miss P n p : ℝ) := by
      have t := tailBound p h full P k sz (by omega)
      exact_mod_cast t
    have ne : Q.Nonempty := by
      by_contra! e
      rw [e,union_empty] at cov
      simp [cov] at m; exact (by positivity : (0:ℝ) < 2^(n-k)).not_ge m
    obtain ⟨a,ha,least⟩ := exists_min_image Q L ne
    have keep : insert a P ∪ Q.erase a = P ∪ Q := by
      ext i; simp only [mem_union,mem_insert,mem_erase]; by_cases e : i = a <;> grind
    have c : miss (insert a P ∪ Q.erase a) n p = 0 := by rw [keep,cov]
    have l : ∀ i ∈ Q.erase a, L a ≤ L i := fun i hi => least _ (mem_erase.mp hi).2
    have pos : 0 ≤ (L a:ℝ)-z := sub_nonneg.mpr (Nat.cast_le.mpr (low a ha))
    have u := mul_le_mul_of_nonneg_left m pos
    rw [peel p P L z a,← sum_erase_add Q (fun i => 1/(2:ℝ)^(L i)) ha]
    first
    | have e : k = n := by omega
      subst k
      rw [Nat.sub_self,pow_zero] at u
      rw [pow_zero]
      have d := dyadic n (L a)
      have f := nonneg p _ _ L _ c l
      have g : 0 ≤ (2:ℝ)^n * (∑ i ∈ Q.erase a, 1/(2:ℝ)^(L i)) := by positivity
      linarith
    | rename_i b ih
      have v := ih (k+1) (L a) (insert a P) (Q.erase a) (by omega)
        (by have := card_insert_le a P; omega) c l
      rw [show n-k = b+1 by omega,pow_succ] at u
      have d := mul_le_mul_of_nonneg_left (dyadic (k+1) (L a)) (show (0:ℝ) ≤ 2^b by positivity)
      rw [Nat.cast_add,Nat.cast_one,mul_add (2^b:ℝ) (L a:ℝ),← mul_assoc (2^b:ℝ) (2^(k+1):ℝ),← pow_add,show b+(k+1) = n by omega] at d
      rw [Nat.cast_add,Nat.cast_one] at v
      rw [pow_succ]
      linarith


def Free (Q : Finset Plan) (code : Plan → List Bool) :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ s, code a ++ s = code b → a = b

theorem kraft (Q : Finset Plan) (code : Plan → List Bool) (f : Free Q code) :
    (∑ a ∈ Q, 1/(2:ℝ)^(code a).length) ≤ 1 := by
  suffices ∀ m : ℕ, ∀ R : Finset Plan, ∀ c : Plan → List Bool, Free R c →
      (∀ a ∈ R, (c a).length ≤ m) → (∑ a ∈ R, 1/(2:ℝ)^(c a).length) ≤ 1 from
    this (Q.sup (fun a => (code a).length)) Q code f (fun _ ha => le_sup (f := fun a => (code a).length) ha)
  intro m
  induction m with
  | _ =>
    intro R c free bound
    by_cases nil : ∃ a ∈ R, c a = []
    · obtain ⟨a,ha,e⟩ := nil
      have one : R = {a} := by
        ext b
        rw [mem_singleton]
        exact ⟨fun hb => (free a ha b hb (c b) (by simp [e])).symm,fun h => h.symm ▸ ha⟩
      simp [one,e]
    push Not at nil
    have split (a) (ha : a ∈ R) : (c a).headD false :: (c a).tail = c a := by
      have z := nil a ha
      cases e : c a with
      | nil => exact (z e).elim
      | cons => rfl
    first
    | have empty : R = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        exact nil a ha (by simpa using bound a ha)
      simp [empty]
    | rename_i m ih
      have half (U : Finset Plan) (sub : U ⊆ R) (bit : Bool)
          (same : ∀ a ∈ U, (c a).headD false = bit) :
          (∑ a ∈ U, 1/(2:ℝ)^(c a).length) ≤ 1/2 := by
        have eq (a) (ha : a ∈ U) : bit :: (c a).tail = c a := by
          rw [← same a ha]; exact split a (sub ha)
        have len (a) (ha : a ∈ U) : (c a).length = (c a).tail.length + 1 :=
          (congrArg List.length (eq a ha)).symm
        have fr : Free U (fun a => (c a).tail) := by
          intro a ha b hb s e
          apply free a (sub ha) b (sub hb) s
          calc
            c a ++ s = (bit :: (c a).tail) ++ s := congrArg (fun l => l ++ s) (eq a ha).symm
            _ = bit :: (c b).tail := congrArg (List.cons bit) e
            _ = c b := eq b hb
        have b := ih U _ fr (by
          intro a ha
          have := bound a (sub ha)
          have := len a ha
          omega)
        apply le_trans _ (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2))
        rw [Finset.sum_div]
        apply le_of_eq
        apply sum_congr rfl
        intro a ha
        rw [len a ha,pow_succ,div_div]
      let test := fun a => (c a).headD false = true
      have x := half (R.filter test) (filter_subset _ _) true (fun _ ha => (mem_filter.mp ha).2)
      have y := half (R.filter (fun a => ¬ test a)) (filter_subset _ _) false (by
        intro a ha; simpa [test] using (mem_filter.mp ha).2)
      rw [← sum_filter_add_sum_filter_not R test]
      linarith

theorem converse (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (Q : Finset Plan) (cov : miss Q n p = 0)
    (code : Plan → List Bool) (free : Free Q code) :
    (2:ℝ)^(n+1) ≤ charge ∅ (fun a => (code a).length) 0 n p + 2 := by
  have a := residual p h full (fun a => (code a).length) n 0 0 ∅ Q
    (by simp) (by simp) (by simpa using cov) (by simp)
  have b := mul_le_mul_of_nonneg_left (kraft Q code free) (show (0:ℝ) ≤ 2^n by positivity)
  simp only [Nat.cast_zero] at a
  rw [pow_succ]
  linarith


-- Send a one on the first successful test. The final fallback has no terminator.
def word (M : ℕ → Finset Plan) : ℕ → Plan → List Bool
  | 0, _ => []
  | d+1, a => if a ∈ M 1 then [true] else false :: word (fun k => M (k+1)) d a

theorem uniqueWord (n : ℕ) (M : ℕ → Finset Plan) (mono : Monotone M)
    (sz : ∀ k < n, (M (k+1)).card = (M k).card + 1) (last a b : Plan)
    (ha : a ∈ insert last (M n)) (hb : b ∈ insert last (M n))
    (na : a ∉ M 0) (nb : b ∉ M 0)
    (s : List Bool) (e : word M n a ++ s = word M n b) : a = b := by
  induction n generalizing M with
  | zero => simp [na] at ha; simp [nb] at hb; exact ha.trans hb.symm
  | succ n ih =>
    rw [word,word] at e
    split_ifs at e with x y y
    · have c : (M 1 \ M 0).card = 1 := by
        rw [card_sdiff_of_subset (mono (by decide : 0 ≤ 1)),sz 0 (by omega)]; omega
      obtain ⟨v,hv⟩ := card_eq_one.mp c
      have va : a ∈ M 1 \ M 0 := mem_sdiff.mpr ⟨x,na⟩
      have vb : b ∈ M 1 \ M 0 := mem_sdiff.mpr ⟨y,nb⟩
      rw [hv,mem_singleton] at va vb
      exact va.trans vb.symm
    · simp at e
    · simp at e
    · have tail : word (fun k => M (k+1)) n a ++ s = word (fun k => M (k+1)) n b := by
        simpa using e
      -- Only growth by one per step matters once the first test is removed.
      exact ih (fun k => M (k+1)) (fun i j l => mono (Nat.add_le_add_right l 1))
        (by intro k hk; exact sz (k+1) (by omega)) ha hb x y tail

theorem lengthWord (n : ℕ) (M : ℕ → Finset Plan) (mono : Monotone M)
    (a : Plan) (na : a ∉ M 0) :
    (word M n a).length = ∑ k ∈ range n, if a ∈ M k then 0 else 1 := by
  induction n generalizing M with
  | zero => simp [word]
  | succ n ih =>
    rw [word,sum_range_succ',ite_eq_right na]
    split
    · next x =>
        have z (k : ℕ) : a ∈ M (k+1) := mono (by omega : 1 ≤ k+1) x
        simp [z]
    · next x =>
        rw [List.length_cons,ih (fun k => M (k+1)) (fun i j l => mono (Nat.add_le_add_right l 1)) x]

theorem totalWord (M : ℕ → Finset Plan) (mono : Monotone M) (empty : M 0 = ∅)
    (d : ℕ) (p : ProbeThree.Tree (n+2)) :
    charge ∅ (fun a => (word M d a).length) 0 n p =
      ∑ k ∈ range d, (miss (M k) n p : ℝ) := by
  induction n with
  | zero =>
    rw [charge,lengthWord d M mono p (by simp [empty])]
    simp [miss,Nat.cast_sum]
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [charge,ih,ih]
      simp only [miss,Nat.cast_add,sum_add_distrib]

theorem attained (full : S.card = 60+49*n) :
    ∃ (p : ProbeThree.Tree (n+2)) (Q : Finset Plan) (code : Plan → List Bool),
      Works noise p S ∧ miss Q n p = 0 ∧ Free Q code ∧
      charge ∅ (fun a => (code a).length) 0 n p + 2 = (2:ℝ)^(n+1) := by
  obtain ⟨p,M,last,h,mono,size,z,c⟩ := sharp full
  have empty := card_eq_zero.mp (size 0 (by omega)).1
  refine ⟨p,insert last (M n),word M n,h,z,?_,?_⟩
  · intro a ha b hb s e
    exact uniqueWord n M mono (fun k hk => by rw [(size (k+1) hk).1,(size k hk.le).1]) last a b ha hb
      (by simp [empty]) (by simp [empty]) s e
  · rw [totalWord M mono empty]
    unfold questions at c
    exact_mod_cast c

end DeepThought.ProbePrefix
