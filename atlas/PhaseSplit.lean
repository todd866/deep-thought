import PhaseBoundary

namespace DeepThought.PhaseSplit
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (Pattern works near)
open DeepThought.PhaseNerve (face bits)
noncomputable section
variable {n : ℕ} {y z : Reports n} {d : ℝ}

open Classical in
def faces (y : Reports n) (d : ℝ) :=
  Finset.univ.filter (fun p => face y d p)

theorem mem (p : Pattern n) : p ∈ faces y d ↔ face y d p := by
  classical
  simp [faces]

theorem size (y : Reports n) (d : ℝ) :
    (faces y d).card = Nat.card {p // face y d p} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

def merge (s : Finset (Pattern n)) : Pattern n := fun i => decide (∃ p ∈ s, p i = true)

theorem splitFace (hd : 0 < d) (h : ∀ i, |z i-y i| ≤ d)
    {p : Pattern n} (hp : face z d p) :
    ∃ s ∈ insert ∅ ((faces y d).powersetCard 2), merge s = p := by
  classical
  by_cases e : ∃ i, p i = true
  · let S := Finset.univ.filter (fun i => p i = true)
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image S y (by simpa [S,Finset.Nonempty] using e)
    have pi := (Finset.mem_filter.mp hi).2
    have span (j : Fin n) (pj : p j = true) : y i ≤ y j ∧ y j < y i + 4*d := by
      refine ⟨least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pj⟩),?_⟩
      linarith [hp i j pi pj,(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]
    let a : Pattern n := fun j => p j && decide (y j < y i + 2*d)
    let b : Pattern n := fun j => p j && decide (¬ y j < y i + 2*d)
    have ha : a ∈ faces y d := by
      rw [mem]
      intro j k u v
      simp [a] at u v
      linarith [(span j u.1).1]
    have hb : b ∈ faces y d := by
      rw [mem]
      intro j k u v
      simp [b] at u v
      linarith [(span k v.1).2]
    have ab : a ≠ b := by
      intro eq
      have := congrFun eq i
      simp [a,b,pi] at this
      linarith [this.mp hd]
    refine ⟨{a,b},Finset.mem_insert_of_mem ?_,?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption,by simp [ab]⟩
    · funext j
      rw [Bool.eq_iff_iff]
      simp only [merge,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left,a,b,Bool.and_eq_true]
      tauto
  · refine ⟨∅,Finset.mem_insert_self _ _,?_⟩
    push Not at e
    funext i
    simp [merge,e i]

theorem pairs (hd : 0 < d) (h : ∀ i, |z i-y i| ≤ d) :
    (faces z d).card ≤ (faces y d).card.choose 2 + 1 := by
  apply le_trans (Finset.card_le_card_of_surjOn merge
    (s:=insert ∅ ((faces y d).powersetCard 2)) (t:=faces z d)
    (fun p hp => splitFace hd h ((mem p).mp hp)))
  rw [Finset.card_insert_of_notMem (by simp [Finset.mem_powersetCard]),Finset.card_powersetCard]

theorem ceiling {r s : ℝ} (hy : ∀ i, |y i| ≤ r) (hz : ∀ i, |z i| ≤ r)
    (my : Monotone y) (mz : Monotone z) (hr : 0 ≤ r) (hd : 0 < d)
    (hs : r+d ≤ s) (p : r < 1/2) (q : r+(s+d) < 1)
    (h : ∀ i, |z i-y i| ≤ d) (k : ℕ) :
    (∃ E, works r s d y (k:=k+1) E) → (∃ E, works r s d z (k:=k+k+1) E) := by
  rw [bits hy my hr hd hs p q,bits hz mz hr hd hs p q,← size,← size]
  intro a
  apply le_trans (pairs hd h)
  apply le_trans (Nat.add_le_add_right (Nat.choose_le_choose 2 a) 1)
  rw [Nat.choose_two_right,pow_succ,pow_succ,pow_add]
  have u : 0 < (2:ℕ)^k := by positivity
  have v : 2^k*2-1+1 = (2:ℕ)^k*2 := by omega
  have w := congrArg (fun j : ℕ => 2^k*2*j) v
  simp only [mul_add,mul_one] at w
  rw [mul_mul_mul_comm] at w
  omega

theorem rowBound (b : ℕ) (h : ∀ i, (near z d i).card ≤ (near y d i).card + b) :
    (∑ i, 2^(near z d i).card)+1 ≤ ((∑ i, 2^(near y d i).card)+1)*2^b := by
  rw [add_mul,Finset.sum_mul,one_mul]
  apply Nat.add_le_add _ (by exact Nat.one_le_pow _ _ (by decide))
  apply Finset.sum_le_sum
  intro i _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (h i)

theorem single {r s : ℝ} (hy : ∀ i, |y i| ≤ r) (hz : ∀ i, |z i| ≤ r)
    (my : Monotone y) (mz : Monotone z) (hr : 0 ≤ r) (hd : 0 < d)
    (hs : r+d ≤ s) (p : r < 1/2) (q : r+(s+d) < 1)
    (h : ∀ i, ((near z d i) \ (near y d i)).card ≤ 1) (k : ℕ) :
    (∃ E, works r s d y (k:=k) E) → (∃ E, works r s d z (k:=k+1) E) := by
  rw [DeepThought.PhaseSpacing.bits hy my hr hd hs p q,
    DeepThought.PhaseSpacing.bits hz mz hr hd hs p q,pow_add]
  intro a
  apply le_trans _ (Nat.mul_le_mul_right _ a)
  apply rowBound
  intro i
  have t := Finset.le_card_sdiff (s:=near y d i) (t:=near z d i)
  have := h i
  omega

end
end DeepThought.PhaseSplit
