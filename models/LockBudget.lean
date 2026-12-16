import LockBarrier

/-! Capability means retaining all binary patterns of a given length.
The initial bit selects the well. The feedback law is identical for
both wells and the decoder sees only the terminal phase vector. -/
namespace DeepThought.LockBudget
open Real LockBarrier
noncomputable section

def centre (b : Bool) : ℝ := if b then π else 0

def Prepared (g ε : ℝ) (b : Bool) (x : ℝ → ℝ) : Prop :=
  Flow g ε x ∧ |x 0 - centre b| ≤ π/4

theorem witnesses {g ε : ℝ} (he : 0 ≤ ε) (b : Bool) :
    Prepared g ε b (fun _ => centre b) := by
  refine ⟨fun t _ => ⟨0,hasDerivAt_const _ _,?_⟩,by simp; positivity⟩
  cases b <;> simpa [centre] using he

theorem offset {g ε : ℝ} {x : ℝ → ℝ} (law : Flow g ε x) (b : Bool) :
    Flow g ε (fun t => x t - centre b) := by
  intro t ht
  obtain ⟨v,hv,h⟩ := law t ht
  refine ⟨v,hv.sub_const _,?_⟩
  cases b <;> simpa [centre,mul_sub] using h

theorem margin {g ε : ℝ} {b : Bool} {x : ℝ → ℝ} (hg : 0 ≤ g) (good : ε ≤ g)
    (h : Prepared g ε b x) {T : ℝ} (ht : 0 ≤ T) :
    √2/2 ≤ cos (x T - centre b) := by
  have band := stays hg good (offset h.1 b) h.2 ht
  have c := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos] : π/4 ≤ π) band
  rwa [cos_pi_div_four,cos_abs] at c

theorem recover {g ε : ℝ} {b : Bool} {x : ℝ → ℝ} (hg : 0 ≤ g) (good : ε ≤ g)
    (h : Prepared g ε b x) {T : ℝ} (ht : 0 ≤ T) :
    decide (cos (x T) < 0) = b := by
  have a := margin hg good h ht
  have p : 0 < √(2:ℝ)/2 := by positivity
  cases b
  · simp [centre] at a
    exact decide_eq_false (by linarith)
  · simp [centre] at a
    exact decide_eq_true (by linarith)

variable {d : ℕ}

def Reads (g : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ decode : (Fin d → ℝ) → (Fin d → Bool),
    ∀ b : Fin d → Bool, ∀ x : Fin d → ℝ → ℝ, (∀ i, Prepared (g i) ε (b i) (x i)) →
      decode (fun i => x i T) = b

theorem one_weak {g : Fin d → ℝ} {ε : ℝ} (j : Fin d) (hg : 0 ≤ g j)
    (weak : g j < ε) : ¬ Reads g ε := by
  let T := π / (ε - g j)
  have t : 0 < T := div_pos pi_pos (sub_pos.mpr weak)
  have hit : (ε - g j) * T = π := mul_div_cancel₀ _ (sub_pos.mpr weak).ne'
  let x := fun i : Fin d => if i = j then (fun s : ℝ => (ε - g j)*s) else (fun _ => 0)
  let b := fun i : Fin d => decide (i = j)
  have ok (i : Fin d) : Prepared (g i) ε false (x i) := by
    by_cases e : i = j
    · subst i
      simp only [x,↓reduceIte]
      exact ⟨stride hg weak,by simp [centre]; positivity⟩
    · simpa [x,e,centre] using (witnesses (g := g i) (hg.trans weak.le) false)
  have eq : (fun i => x i T) = (fun i => centre (b i)) := by
    funext i
    by_cases h : i = j <;> simp [x,h,hit,centre,b]
  intro h
  obtain ⟨decode,works⟩ := h T t.le
  have a := works (fun _ => false) x ok
  have c := works b (fun i _ => centre (b i)) (fun _ => witnesses (hg.trans weak.le) _)
  rw [eq,c] at a
  have contra := congrFun a j
  simp [b] at contra

theorem all_channels {g : Fin d → ℝ} {ε : ℝ} (hg : ∀ i, 0 ≤ g i) :
    Reads g ε ↔ ∀ i, ε ≤ g i := by
  constructor
  · exact fun h i => le_of_not_gt (fun weak => one_weak i (hg i) weak h)
  · intro enough T ht
    exact ⟨fun y i => decide (cos (y i) < 0),
      fun b x h => funext fun i => recover (hg i) (enough i) (h i) ht⟩

theorem frontier (d : ℕ) (K : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    (∃ g : Fin d → ℝ, (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ K ∧ Reads g ε) ↔
    (d : ℝ)*ε ≤ K := by
  constructor
  · rintro ⟨g,hg,cost,h⟩
    have bound := (all_channels hg).mp h
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
    simpa using lower.trans cost
  · exact fun h => ⟨fun _ => ε,fun _ => he,by simpa using h,
      (all_channels (fun _ => he)).mpr (fun _ => le_rfl)⟩

theorem count (d : ℕ) : Fintype.card (Fin d → Bool) = 2^d := by
  simp

end
end DeepThought.LockBudget
