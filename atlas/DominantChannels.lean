import IndependentCube
noncomputable section
namespace DeepThought.DominantChannels
open CurvatureTable NormalBudget CapRigidity
variable {I : Type} [Fintype I] {r : ℕ} {ε L : ℝ}

def Owns (a : I → Vec r) (i : I) (k : Fin r) :=
  (∑ j, a j k) < 2 * a i k

theorem unique {a : I → Vec r} (nn : ∀ i k, 0 ≤ a i k)
    {i j : I} {k : Fin r} (p : Owns a i k) (q : Owns a j k) : i = j := by
  classical
  by_contra ne
  have le : ∑ l ∈ ({i,j} : Finset I), a l k ≤ ∑ l, a l k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => nn l k)
  simp [ne] at le
  unfold Owns at p q
  linarith

theorem majority (a : I → Vec r) (b : Vec r) (nb : ∀ k, 0 ≤ b k)
    (i : I) (hit : L - ε ≤ dot (a i) b)
    (miss : ∀ j, j ≠ i → dot (a j) b ≤ ε)
    (small : Fintype.card I * ε < L) :
    ∃ k, Owns a i k ∧ 0 < b k := by
  classical
  have upper : ∑ j, dot (a j) b ≤
      ∑ j : I, (ε + if j = i then dot (a i) b - ε else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = i
    · simp [e]
    · simpa [e] using miss j e
  rw [Finset.sum_add_distrib] at upper
  simp at upper
  by_contra no
  have low : 2 * dot (a i) b ≤ ∑ j, dot (a j) b := by
    unfold dot
    rw [Finset.mul_sum,Finset.sum_comm (s := (Finset.univ : Finset I))]
    apply Finset.sum_le_sum
    intro k _
    rw [← Finset.sum_mul,← mul_assoc]
    rcases (nb k).eq_or_lt with eq|pos
    · simp [← eq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (fun gt => no ⟨k,gt,pos⟩)) pos.le
  linarith

theorem forced {n d : ℕ} {γ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
    {h : Fin n → Word n → Vec d} (pg : 0 < γ) (ok : robust γ u v h)
    (cap : Cap (2*γ) h) (a : Fin n → Vec r) (b : Word n → Vec r)
    (na : ∀ i k, 0 ≤ a i k) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |dot (h i x) (h i x) - dot (a i) (b x)| ≤ ε)
    (small : ((n-d : ℕ) : ℝ) * ε < 2*γ) :
    ∃ S : Finset (Fin n), S.card = n-d ∧ ∃ slot : ↥S → Fin r,
      Function.Injective slot ∧ ∀ i : ↥S, Owns (fun j : ↥S => a j.val) i (slot i) := by
  obtain ⟨S,F,sz,_,_,info⟩ := IndependentCube.hidden pg ok cap
  let A := fun j : ↥S => a j.val
  have one (i : ↥S) : ∃ k, Owns A i k := by
    let w := fun j : ↥S => decide (j ≠ i)
    have err (j : ↥S) := abs_le.mp (close j.val (F w))
    have hit : 2*γ - ε ≤ dot (A i) (b (F w)) := by
      have e := (err i).2
      rw [(info w i).2] at e
      rw [ite_eq_right (by simp [w])] at e
      unfold A
      linarith
    have miss (j : ↥S) (ne : j ≠ i) : dot (A j) (b (F w)) ≤ ε := by
      have e := (err j).1
      rw [(info w j).2] at e
      rw [ite_eq_left (by simp [w,ne])] at e
      unfold A
      linarith
    obtain ⟨k,p,_⟩ := majority A _ (nb _) i hit miss (by simpa [sz] using small)
    exact ⟨k,p⟩
  choose slot owns using one
  exact ⟨S,sz,slot,fun i j eq => unique (a:=A) (fun l => na l.val)
    (eq ▸ owns i : Owns A i (slot j)) (owns j),owns⟩

end DeepThought.DominantChannels
