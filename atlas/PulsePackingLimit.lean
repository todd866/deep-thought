import PhaseWordLoad
namespace DeepThought.PulsePackingLimit
open DeepThought.PhaseWordLoad Real
noncomputable section
variable {M : Type}

structure Code (T : ℝ) (c r : M → ℝ) (D : ℝ → M) : Prop where
  positive : ∀ i, 0 < r i
  valid : ∀ i ε, |ε| < r i → 0 < c i + ε ∧ c i + ε < T ∧ D (c i + ε) = i

variable {T : ℝ} {c r : M → ℝ} {D : ℝ → M}

theorem inside (h : Code T c r D) (i : M) : 0 ≤ c i - r i ∧ c i + r i ≤ T := by
  obtain ⟨l,u,_⟩ := h.valid i 0 (by simpa using h.positive i)
  constructor
  · by_contra! e
    have a := h.valid i (-c i) (by rw [abs_neg,abs_of_pos (by linarith : 0 < c i)]; linarith)
    linarith [a.1]
  · by_contra! e
    have a := h.valid i (T-c i) (by rw [abs_of_pos (by linarith : 0 < T-c i)]; linarith)
    linarith [a.2.1]

theorem separate (h : Code T c r D) (i j : M) (ne : i ≠ j) (order : c i ≤ c j) :
    c i + r i ≤ c j - r j := by
  by_contra! bad
  let t := (max (c i-r i) (c j-r j) + min (c i+r i) (c j+r j))/2
  have k : max (c i-r i) (c j-r j) < min (c i+r i) (c j+r j) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith [h.positive i,h.positive j]
  have l : max (c i-r i) (c j-r j) < t := by unfold t; linarith
  have u : t < min (c i+r i) (c j+r j) := by unfold t; linarith
  rw [max_lt_iff] at l
  rw [lt_min_iff] at u
  have a := (h.valid i (t-c i) (by rw [abs_lt]; constructor <;> linarith)).2.2
  have b := (h.valid j (t-c j) (by rw [abs_lt]; constructor <;> linarith)).2.2
  rw [add_sub_cancel] at a b
  exact ne (a.symm.trans b)

theorem pack (h : Code T c r D) (s : Finset M) (l u : ℝ) (lu : l ≤ u)
    (bounds : ∀ i ∈ s, l ≤ c i-r i ∧ c i+r i ≤ u) :
    2 * (∑ i ∈ s, r i) ≤ u-l := by
  classical
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · simp [e,lu]
    obtain ⟨i,hi,first⟩ := s.exists_min_image c ne
    have a := bounds i hi
    have k := ih (s.erase i) (Finset.erase_ssubset hi) (c i+r i) a.2 (by
      intro j hj
      obtain ⟨d,m⟩ := Finset.mem_erase.mp hj
      exact ⟨separate h i j d.symm (first j m),(bounds j m).2⟩)
    rw [← Finset.add_sum_erase _ _ hi]
    linarith

theorem capacity [Fintype M] [Nonempty M] (h : Code T c r D) :
    2 * (∑ i, r i) ≤ T := by
  obtain ⟨i⟩ := ‹Nonempty M›
  simpa using pack h Finset.univ 0 T (by linarith [inside h i,h.positive i]) (fun j _ => inside h j)

abbrev Words (n : ℕ) := Fin n → Bool
def decoder (n : ℕ) (t : ℝ) : Words n := fun j => decide (cos (2^j.val*t) < 0)

theorem attain (n : ℕ) : ∃ c, Code π c (fun _ => π/2^(n+1)) (decoder n) := by
  let bits (w : Words n) (j : ℕ) := if h : j < n then w ⟨j,h⟩ else false
  choose c hc using fun w => PhaseWordLoad.select n (bits w)
  refine ⟨c,fun _ => by positivity,?_⟩
  intro i ε e
  obtain ⟨l,u,k⟩ := hc i ε e
  refine ⟨l,u,?_⟩
  funext j
  have a : Encodes (i j) (2^j.val*(c i + ε)) := by simpa [bits,j.isLt] using k j.val j.isLt
  unfold decoder
  cases b : i j <;> simp [b,Encodes] at a ⊢ <;> linarith

theorem optimal (n : ℕ) (ρ : ℝ) (c : Words n → ℝ) (D : ℝ → Words n)
    (h : Code π c (fun _ => ρ) D) : ρ ≤ π/2^(n+1) := by
  have a := capacity h
  simp [Words] at a
  rw [le_div_iff₀ (by positivity),pow_succ]
  linarith

theorem rigid [Fintype M] (h : Code T c r D) (full : 2 * (∑ j, r j) = T) (i : M) :
    c i = r i + 2 * ∑ j ∈ Finset.univ.filter (fun j => c j < c i), r j := by
  classical
  let L := Finset.univ.filter (fun j => c j < c i)
  let R := Finset.univ.filter (fun j => ¬ c j < c i)
  have m : i ∈ R := by simp [R]
  have a := pack h L 0 (c i-r i) (inside h i).1 (by
    intro j hj
    have w := (Finset.mem_filter.mp hj).2
    exact ⟨(inside h j).1,separate h j i (by intro e; subst j; exact lt_irrefl _ w) w.le⟩)
  have b := pack h (R.erase i) (c i+r i) T (inside h i).2 (by
    intro j hj
    obtain ⟨ne,q⟩ := Finset.mem_erase.mp hj
    exact ⟨separate h i j ne.symm (le_of_not_gt (Finset.mem_filter.mp q).2),(inside h j).2⟩)
  have sums : (∑ j ∈ L, r j) + (∑ j ∈ R, r j) = ∑ j, r j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← Finset.add_sum_erase _ _ m] at sums
  change c i = r i + 2 * ∑ j ∈ L, r j
  linarith

theorem grid (n : ℕ) (c : Words n → ℝ) (D : ℝ → Words n)
    (h : Code π c (fun _ => π/2^(n+1)) D) (i : Words n) :
    ∃ j : ℕ, j < 2^n ∧ c i = (2*j+1:ℝ)*(π/2^(n+1)) := by
  have f : 2 * (∑ _ : Words n, π/2^(n+1)) = π := by
    simp [Words,pow_succ]
    field_simp
  have e := rigid h f i
  let L := Finset.univ.filter (fun j => c j < c i)
  refine ⟨L.card,?_,?_⟩
  · have r : L ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,fun g => ?_⟩
      have t : i ∈ L := g (Finset.mem_univ i)
      simp [L] at t
    simpa [Words] using Finset.card_lt_card r
  · rw [Finset.sum_const,nsmul_eq_mul] at e
    unfold L
    linarith
end
end DeepThought.PulsePackingLimit
