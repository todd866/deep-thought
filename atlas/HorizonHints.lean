import SharedForecast
noncomputable section
namespace DeepThought.HorizonHints
open PhaseRank PhaseFeedback PhaseForecast SharedForecast Real
variable {k n m : ℕ}

def angle (j i : Fin n) : ℝ := (π / 2 / 8^i.val) * 8^j.val

theorem hit (j : Fin n) : sin (angle j j)^2 = 1 := by
  unfold angle
  rw [div_mul_cancel₀ _ (by positivity),sin_pi_div_two,one_pow]

theorem fast (i j : Fin n) (h : i < j) : sin (angle j i) = 0 := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i.val + 1 ≤ j.val from h)
  have a : angle j i = (↑(4 * 8^d : ℕ) : ℝ) * π := by
    unfold angle
    rw [e,pow_add,pow_succ]
    push_cast
    field_simp
    ring
  rw [a,Real.sin_nat_mul_pi]

theorem slow (i j : Fin n) (h : j < i) :
    sin (angle j i)^2 ≤ (π^2/256) * (1/64:ℝ)^(i.val-j.val-1) := by
  let d := i.val-j.val-1
  have e : i.val = j.val+1+d := by unfold d; omega
  have a : angle j i = π / 16 * (1/8:ℝ)^d := by
    unfold angle
    rw [e,pow_add,pow_succ,div_pow,one_pow]
    field_simp
    ring
  have b : sin (angle j i)^2 ≤ (angle j i)^2 := sq_le_sq.mpr Real.abs_sin_le_abs
  apply b.trans
  rw [a,mul_pow,← pow_mul,mul_comm d, pow_mul]
  change (π / 16)^2 * ((1/8:ℝ)^2)^d ≤ (π^2/256) * (1/64:ℝ)^d
  norm_num [div_pow]

theorem tail (j : Fin n) (s : Finset (Fin n)) (absent : j ∉ s) :
    ∑ i ∈ s, sin (angle j i)^2 ≤ 1/25 := by
  let t := s.filter (fun i => j < i)
  let f (i : Fin n) := i.val-j.val-1
  have inj : Set.InjOn f ↑t := by
    intro x hx y hy eq
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    unfold f at eq
    omega
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64)
    (by norm_num)).sum_le_tsum (t.image f) (fun i _ => by positivity)
  rw [Finset.sum_image inj,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at g
  rw [← Finset.sum_subset (show t ⊆ s from Finset.filter_subset _ _) (by
    intro i a b
    have l : i < j := by
      have ne : i ≠ j := fun e => absent (e ▸ a)
      have no : ¬ j < i := fun e => b (Finset.mem_filter.mpr ⟨a,e⟩)
      omega
    rw [fast i j l,zero_pow (by decide : 2 ≠ 0)])]
  apply (Finset.sum_le_sum (fun i hi => slow i j (Finset.mem_filter.mp hi).2)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ π^2/256)).trans
  norm_num
  nlinarith [Real.pi_lt_d2,Real.pi_pos]

def serves (s : Finset (Fin n)) (k : ℕ) (r : ℝ) :=
  shared (fun (j : s) i => angle j.val i) k (fun _ => r)

theorem capacity (h : k ≤ n) (s : Finset (Fin n)) (r : ℝ) (lo : 1/25 ≤ r) (hi : r < 1) :
    serves s k r ↔ s.card ≤ k := by
  unfold serves
  rw [SharedForecast.exact h]
  constructor
  · rintro ⟨u,l,b⟩
    have sub : s ⊆ uᶜ := by
      intro j hj
      apply Finset.mem_compl.mpr
      intro mem
      have a := Finset.single_le_sum (f := fun i => sin (angle j i)^2)
        (fun i _ => sq_nonneg _) mem
      rw [hit] at a
      exact hi.not_ge (a.trans (b ⟨j,hj⟩))
    have q := Finset.card_le_card sub
    rw [Finset.card_compl,Fintype.card_fin] at q
    omega
  intro l
  refine ⟨sᶜ,?_,fun j => (tail j.val sᶜ (fun mem => Finset.mem_compl.mp mem j.property)).trans lo⟩
  rw [Finset.card_compl,Fintype.card_fin]
  omega

/-- The hint specifies a group of possible horizons, before any measurement. -/
def covered (n k m : ℕ) (r : ℝ) :=
  ∃ groups : Fin m → Finset (Fin n),
    (∀ j, ∃ a, j ∈ groups a) ∧ ∀ a, serves (groups a) k r

theorem tradeoff (h : k ≤ n) (r : ℝ) (lo : 1/25 ≤ r) (hi : r < 1) :
    covered n k m r ↔ n ≤ m*k := by
  constructor
  · rintro ⟨groups,c,b⟩
    have e : Finset.univ.biUnion groups = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      obtain ⟨a,l⟩ := c j
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,l⟩
    have l : (Finset.univ.biUnion groups).card ≤ ∑ _ : Fin m, k :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ =>
        (capacity h _ r lo hi).mp (b a))
    simpa [e] using l
  intro l
  have size : Fintype.card (Fin n) ≤ Fintype.card (Fin m × Fin k) := by simpa using l
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let groups (a : Fin m) := Finset.univ.filter fun j => (f j).1 = a
  refine ⟨groups,fun j => ⟨(f j).1,by simp [groups]⟩,fun a => ?_⟩
  apply (capacity h _ r lo hi).mpr
  have inj : Set.InjOn (fun j => (f j).2) ↑(groups a) := by
    intro x hx y hy e
    apply f.injective
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) e
  have q := Finset.card_le_univ ((groups a).image fun j => (f j).2)
  rwa [Finset.card_image_of_injOn inj,Fintype.card_fin] at q

theorem bits (h : k ≤ n) (b : ℕ) :
    covered n k (2^b) (1/25) ↔ n ≤ 2^b*k :=
  tradeoff h _ le_rfl (by norm_num)

theorem example1024 :
    covered 1024 32 (2^5) (1/25) ∧ ¬covered 1024 31 (2^5) (1/25) := by
  rw [bits (by decide : 32 ≤ 1024),bits (by decide : 31 ≤ 1024)]
  decide

end DeepThought.HorizonHints
