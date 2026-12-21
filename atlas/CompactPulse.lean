import PulseMemory
namespace DeepThought.CompactPulse
open DeepThought.PulseProgram
variable {S A Y : Type}

theorem closedReturn [MetricSpace S] [CompactSpace S] {f : S → S}
    (iso : Isometry f) {C : Set S} (cl : IsClosed C) (keep : Set.MapsTo f C C)
    {x : S} (h : f x ∈ C) : x ∈ C := by
  apply cl.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨_, φ, inc, lim⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => f^[n] x)
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq ε he
  have close := hn n le_rfl (n+1) (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (inc (Nat.lt_succ_self n))
  refine ⟨f^[k] (f x), keep.iterate k h, ?_⟩
  change dist (f^[φ n] x) (f^[φ (n+1)] x) < ε at close
  have it (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ m ih => exact ih.comp iso
  rw [hk, Nat.succ_add, ← Nat.add_succ, Function.iterate_add_apply,
    (it (φ n)).dist_eq, Function.iterate_succ_apply] at close
  exact close

variable (step : A → S → S) (read : S → Y)
theorem margin [MetricSpace S] [CompactSpace S] [MetricSpace Y]
    (iso : ∀ a, Isometry (step a)) (cont : Continuous read)
    (u : List A) (x y : S) (δ : ℝ) :
    (∀ w, dist (read (act step w (act step u x))) (read (act step w (act step u y))) ≤ δ) ↔
    (∀ w, dist (read (act step w x)) (read (act step w y)) ≤ δ) := by
  have isom (w : List A) : Isometry (act step w) := by
    induction w with
    | nil => exact isometry_id
    | cons a w ih => exact ih.comp (iso a)
  let C : Set (S × S) := {p | ∀ w, dist (read (act step w p.1)) (read (act step w p.2)) ≤ δ}
  have cl : IsClosed C := by
    simp only [C,Set.ofPred_forall]
    apply isClosed_iInter
    intro w
    have c := cont.comp (isom w).continuous
    exact isClosed_le ((c.comp continuous_fst).dist (c.comp continuous_snd)) continuous_const
  let f := Prod.map (act step u) (act step u)
  have keep : Set.MapsTo f C C := by
    intro p hp w
    simpa only [compose,Function.comp_apply,f,Prod.map_fst,Prod.map_snd] using hp (u ++ w)
  have fi : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    simp [f,Prod.dist_eq,(isom u).dist_eq]
  exact ⟨fun h => closedReturn fi cl keep (x := (x,y)) h, fun h => keep (x := (x,y)) h⟩

/-- An earlier experiment may be replaced by a different one.
No uniform bound on its length is assumed. -/
theorem recover [MetricSpace S] [CompactSpace S] [MetricSpace Y]
    (iso : ∀ a, Isometry (step a)) (cont : Continuous read)
    (u w : List A) (x y : S) {δ : ℝ}
    (h : δ < dist (read (act step w x)) (read (act step w y))) :
    ∃ v, δ < dist (read (act step v (act step u x))) (read (act step v (act step u y))) := by
  by_contra! bad
  exact h.not_ge ((margin step read iso cont u x y δ).mp bad w)

abbrev Tape := ℤ → Bool
def shift (_ : Unit) (z : Tape) : Tape := fun i => z (i+1)
def headBit (z : Tape) := z 0

/-- Compactness and continuous reversibility alone do not suffice. -/
theorem tapeLoss :
    CompactSpace Tape ∧ Continuous headBit ∧
    (∃ g : Tape → Tape, Continuous (shift ()) ∧ Continuous g ∧
      Function.LeftInverse g (shift ()) ∧ Function.RightInverse g (shift ())) ∧
    ∃ x y, headBit x ≠ headBit y ∧
      PulseMemory.agree shift headBit (shift () x) (shift () y) := by
  refine ⟨inferInstance, continuous_apply 0, ?_, ?_⟩
  · refine ⟨fun z i => z (i-1), continuous_pi fun i => continuous_apply (i+1),
      continuous_pi fun i => continuous_apply (i-1), ?_, ?_⟩
    · intro z; funext i; simp [shift]
    · intro z; funext i; simp [shift]
  · refine ⟨fun i => decide (i = 0), fun _ => false, by decide, ?_⟩
    have eval (w : List Unit) (z : Tape) (i : ℤ) :
        act shift w z i = z (i + w.length) := by
      induction w generalizing z with
      | nil => simp [act]
      | cons a w ih =>
        change act shift w (shift a z) i = _
        rw [ih]
        simp [shift,add_assoc]
    intro w
    unfold headBit
    rw [eval,eval]
    simp [shift]
    omega
end DeepThought.CompactPulse
