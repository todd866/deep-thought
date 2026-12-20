import Dissent
noncomputable section
namespace DeepThought.DirectionMargin
open PhaseRank PhaseForecast Dissent Real
variable {n m : ℕ}

def signal (a : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) :=
  if i ∈ s then -a i else a i

def cost (x y : Fin n → ℝ) := ∑ i, (x i - y i)^2

def overlap (a : Fin n → ℝ) (m : ℕ) (r : ℝ) :=
  ∃ (s t : Finset (Fin n)) (y : Fin n → ℝ), s.card ≤ m ∧ t.card ≤ m ∧
    cost (signal a s) y ≤ r ∧ cost (-signal a t) y ≤ r

theorem fromPhase (u : Torus n) (d : ℝ) (s : Finset (Fin n)) (i : Fin n) :
    future (turns d s) u i - (u i : ℂ).re * cos d =
      signal (fun j => -(u j : ℂ).im * sin d) s i := by
  by_cases h : i ∈ s <;> simp [future,turns,signal,h]

theorem necessary (a : Fin n → ℝ) (r : ℝ) (h : overlap a m r) :
    ∃ u : Finset (Fin n), n-2*m ≤ u.card ∧ ∑ i ∈ u, a i ^ 2 ≤ r := by
  obtain ⟨s,t,y,l,b,p,q⟩ := h
  let u := (s ∪ t)ᶜ
  refine ⟨u,?_,?_⟩
  · unfold u
    rw [Finset.card_compl,Fintype.card_fin]
    have k := Finset.card_union_le s t
    omega
  have lower (x : Fin n → ℝ) : ∑ i ∈ u, (x i - y i)^2 ≤ cost x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have both : ∑ i ∈ u, 2 * a i ^ 2 ≤
      ∑ i ∈ u, ((signal a s i - y i)^2 + ((-signal a t) i - y i)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    have e := Finset.mem_compl.mp hi
    have x : i ∉ s := fun w => e (Finset.mem_union.mpr (Or.inl w))
    have z : i ∉ t := fun w => e (Finset.mem_union.mpr (Or.inr w))
    simp only [Pi.neg_apply,signal,x,z,ite_false]
    nlinarith [sq_nonneg (y i)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at both
  linarith [(lower _).trans p,(lower _).trans q]

theorem collision (a : Fin n → ℝ) (r : ℝ) (u : Finset (Fin n))
    (l : n-2*m ≤ u.card) (b : ∑ i ∈ u, a i ^ 2 ≤ r) : overlap a m r := by
  let v := uᶜ
  have c : v.card ≤ 2*m := by
    unfold v
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq (min_le_left v.card m)
  let t := v \ s
  let y (i : Fin n) := if i ∈ u then 0 else signal a s i
  refine ⟨s,t,y,by omega,?_,?_,?_⟩
  · unfold t
    rw [Finset.card_sdiff_of_subset sub]
    omega
  · unfold cost
    rw [← Finset.sum_subset (Finset.subset_univ u) (by intro i _ e; simp [y,e])]
    apply le_trans _ b
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : i ∈ s <;> simp [y,hi,signal,h]
  unfold cost
  rw [← Finset.sum_subset (Finset.subset_univ u) (by
    intro i _ e
    have hi : i ∈ v := Finset.mem_compl.mpr e
    by_cases h : i ∈ s <;> simp [y,e,signal,t,hi,h])]
  apply le_trans _ b
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : i ∈ t <;> simp [y,hi,signal,h]

def readable (a : Fin n → ℝ) (m : ℕ) (r : ℝ) :=
  ∃ D : (Fin n → ℝ) → Bool, ∀ s : Finset (Fin n), s.card ≤ m → ∀ y,
    (cost (signal a s) y ≤ r → D y = true) ∧ (cost (-signal a s) y ≤ r → D y = false)

theorem threshold (a : Fin n → ℝ) (r : ℝ) :
    readable a m r ↔ ∀ u : Finset (Fin n), n-2*m ≤ u.card → r < ∑ i ∈ u, a i ^ 2 := by
  classical
  constructor
  · rintro ⟨D,h⟩ u l
    by_contra! b
    obtain ⟨s,t,y,x,z,p,q⟩ := collision a r u l b
    have e := ((h s x y).1 p).symm.trans ((h t z y).2 q)
    contradiction
  intro h
  let good (y : Fin n → ℝ) := ∃ s : Finset (Fin n), s.card ≤ m ∧ cost (signal a s) y ≤ r
  refine ⟨fun y => decide (good y),fun s l y => ⟨fun p => decide_eq_true ⟨s,l,p⟩,?_⟩⟩
  intro q
  apply decide_eq_false
  rintro ⟨t,z,p⟩
  obtain ⟨u,w,b⟩ := necessary (m:=m) a r ⟨t,s,y,z,l,p,q⟩
  exact (h u w).not_ge b

end DeepThought.DirectionMargin
