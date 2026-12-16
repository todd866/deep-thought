import KickWindow

/-! Every label value that survives the one-fault channel occurs densely.
Continuity at even one point forces a constant answer. -/
namespace DeepThought.KickDense
open Function ArrayLine KickFront KickWindow Topology Filter
variable {A : Type*} {t : ℕ}

theorem approach (t : ℕ) (x y : Space) :
    ∃ f : Finset ℤ → Space, Tendsto f atTop (𝓝 y) ∧ ∀ s, Linked (t+1) x (f s) := by
  choose f path same using patch t x y
  refine ⟨f,tendsto_pi_nhds.mpr (fun j => ?_),path⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({j} : Finset ℤ)] with s hs
  exact (same s j (hs (Finset.mem_singleton_self _))).symm

theorem along {label judge : Space → A} (ok : ∀ x z, Can t x z → judge z = label x)
    {u v : Space} (h : Linked t u v) : judge u = judge v := by
  induction h with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨x,a,b⟩ := edge
    exact ih.trans ((ok x _ a).trans (ok x _ b).symm)

theorem filled {label : Space → A} (ok : Protected (t+1) label) (x y : Space) :
    ∃ f : Finset ℤ → Space, Tendsto f atTop (𝓝 y) ∧ ∀ s, label (f s) = label x := by
  obtain ⟨judge,h⟩ := ok
  obtain ⟨g,lim,path⟩ := approach t (ArrayLine.next^[t+1] x) (ArrayLine.next^[t+1] y)
  have cont := ArrayFibre.reverse.iterate (t+1)
  have restore := (show LeftInverse prev ArrayLine.next from undo).iterate (t+1)
  have undoLast := (show LeftInverse ArrayLine.next prev from redo).iterate (t+1)
  refine ⟨prev^[t+1] ∘ g,?_,fun s => ?_⟩
  · have seen := (cont.tendsto _).comp lim
    rwa [restore y] at seen
  · exact (h _ (g s) (.inl (undoLast (g s)).symm)).symm.trans
      ((along h (path s)).symm.trans (h x _ (.inl rfl)))

theorem rigid [TopologicalSpace A] [T2Space A] {label : Space → A}
    (ok : Protected (t+1) label) {y : Space} (cont : ContinuousAt label y) (x : Space) :
    label x = label y := by
  obtain ⟨f,lim,h⟩ := filled ok x y
  have same : Tendsto (label ∘ f) atTop (𝓝 (label x)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun s => (h s).symm)
  exact tendsto_nhds_unique same (cont.tendsto.comp lim)

end DeepThought.KickDense
