import AnalogOverwrite

namespace DeepThought.RegisterVolume
open Filter MeasureTheory DeepThought.AnalogOverwrite
noncomputable section

def push (i : ℕ) := write (1/4) (1/32) 2 i
def pop (i : ℕ) := (reversible (by norm_num : (0:ℝ)<1/4) (1/32) 2 i).symm

def reachable : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n+1 => {x | pop 0 x ∈ reachable n} ∪ {x | pop 1 x ∈ reachable n} ∪
    {x | pop 2 x ∈ reachable n}

theorem undo (i : ℕ) (x : ℝ) : pop i (push i x) = x :=
  Equiv.symm_apply_apply (reversible (by norm_num : (0:ℝ)<1/4) (1/32) 2 i) x

theorem reachableStep {n i : ℕ} (hi : i ≤ 2) {x : ℝ} (hx : x ∈ reachable n) :
    push i x ∈ reachable (n+1) := by
  rw [reachable]
  interval_cases i
  · exact Or.inl (Or.inl (show pop 0 (push 0 x) ∈ reachable n by rwa [undo]))
  · exact Or.inl (Or.inr (show pop 1 (push 1 x) ∈ reachable n by rwa [undo]))
  · exact Or.inr (show pop 2 (push 2 x) ∈ reachable n by rwa [undo])

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def regular (μ : Measure X) (x : X → ℝ) (D r : ℝ) :=
  ∀ (j : ℕ) (a : ℝ), μ.real {s | x s ∈ Set.Icc a (a+(1/4:ℝ)^j)} ≤ D*r^j

theorem scale {x : X → ℝ} {D r : ℝ} (h : regular μ x D r) (i : ℕ) :
    regular μ (fun s => pop i (x s)) (D*r) r := by
  intro j a
  have p := h (j+1) (push i a)
  rw [pow_succ r,← mul_assoc,mul_right_comm D] at p
  refine le_trans (measureReal_mono ?_) p
  intro s hs
  change pop i (x s) ∈ Set.Icc a (a+(1/4:ℝ)^j) at hs
  have e : x s = push i (pop i (x s)) :=
    (Equiv.apply_symm_apply (reversible (by norm_num : (0:ℝ)<1/4) (1/32) 2 i) (x s)).symm
  change x s ∈ Set.Icc _ _
  rw [e,pow_succ]
  obtain ⟨a1,a2⟩ := hs
  unfold push write
  constructor <;> linarith

theorem cover (n : ℕ) {x : X → ℝ} {D r : ℝ} (h : regular μ x D r) :
    μ.real {s | x s ∈ reachable n} ≤ D*(3*r)^n := by
  induction n generalizing x D with
  | zero => simpa [reachable] using h 0 0
  | succ n ih =>
    let B (i : ℕ) := {s | pop i (x s) ∈ reachable n}
    change μ.real (B 0 ∪ B 1 ∪ B 2) ≤ _
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (ih (scale h 0)) (ih (scale h 1)))) (ih (scale h 2))).trans ?_
    rw [pow_succ]; exact le_of_eq (by ring)

def works (x : ℕ → X → ℝ) (n : ℕ) (s : X) :=
  inside (x 0 s) ∧ ∀ j < n, ∃ i ≤ 2, x (j+1) s = push i (x j s)

theorem survival (x : ℕ → X → ℝ) (n : ℕ) {D r : ℝ} (h : regular μ (x n) D r) :
    μ.real {s | works x n s} ≤ D*(3*r)^n := by
  refine (measureReal_mono ?_).trans (cover n h)
  intro s hs
  change x n s ∈ reachable n
  have aux (k : ℕ) (hk : k ≤ n) : x k s ∈ reachable k := by
    induction k with
    | zero => exact hs.1
    | succ j ih =>
      obtain ⟨i,hi,e⟩ := hs.2 j hk
      rw [e]
      exact reachableStep hi (ih (by omega))
  exact aux n le_rfl

theorem nullForever (x : ℕ → X → ℝ) {D r : ℝ} (hr : 0 ≤ r) (lt : 3*r < 1)
    (h : ∀ n, regular μ (x n) D r) : μ.real {s | ∀ n, works x n s} = 0 := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 3*r) lt).const_mul D
  rw [mul_zero] at lim
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  exact Filter.Eventually.of_forall fun n =>
    (measureReal_mono (show {s | ∀ k, works x k s} ⊆ {s | works x n s} from fun _ hs => hs n)).trans (survival x n (h n))

-- Swap on gaps. On bands, transfer one symbol from the second register.
open scoped Classical
def active (x y : ℝ) := inside x ∧ decode y ≤ 2 ∧ inside (pop (decode y) y)

def exchange (z : ℝ × ℝ) : ℝ × ℝ :=
  if active z.1 z.2 then (pop (decode z.2) z.2, push (decode z.2) z.1) else z

theorem label {i : ℕ} (hi : i ≤ 2) {x : ℝ} (hx : inside x) :
    inside (push i x) ∧ decode (push i x) = i := by
  simpa [push] using ternary i hi x 0 hx (by norm_num)

theorem transfer {i : ℕ} (hi : i ≤ 2) {x y : ℝ} (hx : inside x) (hy : inside y) :
    exchange (x,push i y) = (y,push i x) := by
  simp [exchange,active,(label hi hy).2,undo,hx,hy,hi]

theorem involution : Function.Involutive exchange := by
  rintro ⟨x,y⟩
  by_cases h : active x y
  · obtain ⟨hx,hi,hy⟩ := h
    have e : push (decode y) (pop (decode y) y) = y :=
      Equiv.apply_symm_apply (reversible (by norm_num : (0:ℝ)<1/4) (1/32) 2 (decode y)) y
    have h' := transfer hi hx hy
    rw [e] at h'
    rw [h',transfer hi hy hx,e]
  · simp [exchange,h]

def machine : Equiv.Perm (ℝ × ℝ) :=
  (show Equiv.Perm (ℝ × ℝ) from ⟨exchange,exchange,involution,involution⟩).trans
    (Equiv.prodComm _ _)

theorem bounded {x y : ℝ} (hx : inside x) (hy : inside y) :
    inside (machine (x,y)).1 ∧ inside (machine (x,y)).2 := by
  change inside (exchange (x,y)).2 ∧ inside (exchange (x,y)).1
  by_cases h : active x y
  · simp [exchange,h,(label h.2.1 hx).1,h.2.2]
  · simp [exchange,h,hy,hx]

end
end DeepThought.RegisterVolume
