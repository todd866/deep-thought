import RecordCut

/-! Any finite adaptive record in this model leaves a countable product
of independent real coordinates, both before and after the registrations. -/
namespace DeepThought.RecordWindow
open Function Topology RecordCut
noncomputable section

abbrev Plan := List Bool → Question

def play (m : Mode) (p : Plan) (x : Carriers) : ℕ → List Bool × Carriers
  | 0 => ([],x)
  | n+1 =>
    let (log,y) := play m p x n
    let q := p log
    (answer q y :: log,after m q y)

theorem length (m : Mode) (p : Plan) (x : Carriers) (n : ℕ) :
    (play m p x n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [play,ih]

def splice (N : ℕ) (x z : Carriers) : Carriers :=
  fun i => if i < N then x i else z (i-N)

theorem embed (N : ℕ) (x : Carriers) : IsEmbedding (splice N x) := by
  let read := fun y : Carriers => fun i : ℕ => y (i+N)
  have inv : LeftInverse read (splice N x) := by
    intro z
    funext j
    simp [read,splice]
  apply IsEmbedding.of_leftInverse inv (continuous_pi fun i => continuous_apply _)
  apply continuous_pi
  intro i
  by_cases h : i < N
  · simp only [splice,h,↓reduceIte]
    exact continuous_const
  · simp only [splice,h,↓reduceIte]
    exact continuous_apply _

theorem fixed (q : Question) (N : ℕ) (x z : Carriers) (h : q.site < N) :
    answer q (splice N x z) = answer q x := by simp [answer,splice,h]

theorem passes (m : Mode) (q : Question) (N : ℕ) (x z : Carriers) (h : q.site < N) :
    after m q (splice N x z) = splice N (after m q x) z := by
  funext j
  by_cases e : j = q.site
  · subst j
    cases m <;> simp [after,splice,h,answer]
  · simp only [untouched _ _ _ _ e,splice]

theorem limit (m : Mode) (p : Plan) (x : Carriers) (n : ℕ) :
    ∃ b, ∀ N ≥ b, ∀ z, play m p (splice N x z) n =
      ((play m p x n).1, splice N (play m p x n).2 z) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    let q := p (play m p x n).1
    refine ⟨max b (q.site+1),fun N hN z => ?_⟩
    have lt : q.site < N := by omega
    rw [play,play,h N (by omega)]
    exact Prod.ext (congrArg (fun v => v :: (play m p x n).1) (fixed q _ _ _ lt))
      (passes m q _ _ _ lt)

theorem residual (m : Mode) (p : Plan) (x : Carriers) (n : ℕ) :
    ∃ f : Carriers → Carriers, IsEmbedding f ∧
      (∀ z, (play m p (f z) n).1 = (play m p x n).1) ∧
      IsEmbedding (fun z => (play m p (f z) n).2) := by
  obtain ⟨b,h⟩ := limit m p x n
  refine ⟨splice b x,embed b x,fun z => by rw [h b le_rfl],?_⟩
  simp only [h b le_rfl]
  exact embed _ _

/-- Every two distinct members of this family can be separated by a
later question, even after the erase-mode updates. -/
theorem delayed (m : Mode) (p : Plan) (x : Carriers) (n : ℕ) :
    ∃ f : Carriers → Carriers, IsEmbedding f ∧
      (∀ z, (play m p (f z) n).1 = (play m p x n).1) ∧
      ∀ z w, z ≠ w → ∃ q, answer q (play m p (f z) n).2 ≠ answer q (play m p (f w) n).2 := by
  obtain ⟨f,h,s,e⟩ := residual m p x n
  refine ⟨f,h,s,fun z w ne => ?_⟩
  by_contra! eq
  exact ne (e.injective ((separates _ _).mp eq))

end
end DeepThought.RecordWindow
