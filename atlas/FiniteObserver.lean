import PeriodLimit
namespace DeepThought.FiniteObserver
open PeriodLimit

variable {X : ℕ → Type} (drop : ∀ i, X (i+1) → X i)
abbrev Tower := {x : ∀ i, X i // ∀ i, drop i (x (i+1)) = x i}

variable [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]

theorem compact (hd : ∀ i, Continuous (drop i)) : CompactSpace (Tower drop) := by
  refine (isCompact_iff_compactSpace (s := {x : ∀ i, X i | ∀ i, drop i (x (i+1)) = x i})).mp ?_
  apply IsClosed.isCompact
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq ((hd i).comp (continuous_apply _)) (continuous_apply _)

/-- Every closed collection of distinct pairs is separated at a uniform level. -/
theorem separate (hd : ∀ i, Continuous (drop i)) (bad : Set (Tower drop × Tower drop))
    (closed : IsClosed bad) (off : ∀ x, (x,x) ∉ bad) :
    ∃ i, ∀ x y : Tower drop, x.val i = y.val i → (x,y) ∉ bad := by
  let _ := compact drop hd
  let pairs (i : ℕ) := bad ∩ {p : Tower drop × Tower drop | p.1.val i = p.2.val i}
  have c (i : ℕ) : IsClosed (pairs i) :=
    closed.inter (isClosed_eq
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  have down (i : ℕ) : pairs (i+1) ⊆ pairs i := by
    rintro ⟨x,y⟩ ⟨b,e⟩
    exact ⟨b,(x.property i).symm.trans ((congrArg (drop i) e).trans (y.property i))⟩
  by_contra! fail
  have non (i : ℕ) : (pairs i).Nonempty := by
    obtain ⟨x,y,e,b⟩ := fail i
    exact ⟨(x,y),b,e⟩
  obtain ⟨⟨x,y⟩,a⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    pairs down non (c 0).isCompact c
  have b := Set.mem_iInter.mp a
  have eq : x = y := Subtype.ext (funext fun i => (b i).2)
  subst y
  exact off x (b 0).1

theorem factor (hd : ∀ i, Continuous (drop i)) {Y : Type} [TopologicalSpace Y]
    [DiscreteTopology Y] [Nonempty Y] (F : Tower drop → Y) (hf : Continuous F) :
    ∃ i, ∃ g : X i → Y, F = g ∘ (fun x : Tower drop => x.val i) := by
  let bad := {p : Y × Y | p.1 ≠ p.2}
  let obs (p : Tower drop × Tower drop) := (F p.1,F p.2)
  obtain ⟨i,e⟩ := separate drop hd (obs ⁻¹' bad)
    ((isClosed_discrete bad).preimage (by unfold obs; fun_prop)) (fun x h => h rfl)
  refine ⟨i,(Function.factorsThrough_iff F).mp ?_⟩
  intro x y h
  exact not_not.mp (e x y h)

theorem precision (hd : ∀ i, Continuous (drop i)) {Y : Type} [PseudoMetricSpace Y]
    (F : Tower drop → Y) (hf : Continuous F) (ε : ℝ) (p : 0 < ε) :
    ∃ i, ∀ x y : Tower drop, x.val i = y.val i → dist (F x) (F y) < ε := by
  obtain ⟨i,e⟩ := separate drop hd {q | ε ≤ dist (F q.1) (F q.2)}
    (isClosed_le continuous_const (by fun_prop)) (by intro x; simp [p])
  exact ⟨i,fun x y h => lt_of_not_ge (e x y h)⟩

abbrev Clock := Tower (X := fun i => Fin (2^i)) reduce
def tick : ℕ → Clock := lift (X := fun i => Fin (2^i)) reduce clock coherent

theorem periodic {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (F : Clock → Y) (hf : Continuous F) :
    ∃ i : ℕ, Function.Periodic (F ∘ tick) (2^i) := by
  obtain ⟨i,g,e⟩ := factor (X := fun i => Fin (2^i)) reduce
    (fun _ => continuous_of_discreteTopology) F hf
  rw [e]
  exact ⟨i,fun t => congrArg g (finiteClock i t)⟩

theorem approximate {Y : Type} [PseudoMetricSpace Y] (F : Clock → Y) (hf : Continuous F)
    (ε : ℝ) (p : 0 < ε) :
    ∃ i : ℕ, ∀ t, dist (F (tick (t + 2^i))) (F (tick t)) < ε := by
  obtain ⟨i,e⟩ := precision (X := fun i => Fin (2^i)) reduce
    (fun _ => continuous_of_discreteTopology) F hf ε p
  exact ⟨i,fun t => e _ _ (finiteClock i t)⟩

/-- The one-bit test for the initial state fails continuity. -/
theorem exactOrigin (F : Clock → Bool) (test : ∀ t, F (tick t) = true ↔ t = 0) :
    ¬ Continuous F := by
  intro c
  obtain ⟨i,p⟩ := periodic F c
  have e : F (tick (0 + 2^i)) = F (tick 0) := p 0
  have z := (test _).mp (e.trans ((test 0).mpr rfl))
  simp at z

theorem unique {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (F G : Clock → Y) (hf : Continuous F) (hg : Continuous G)
    (e : ∀ t, F (tick t) = G (tick t)) : F = G := by
  obtain ⟨i,g,b⟩ := factor (X := fun i => Fin (2^i)) reduce
    (fun _ => continuous_of_discreteTopology) (fun x => (F x,G x)) (hf.prodMk hg)
  funext x
  let t := (x.val i).val
  have a : (tick t).val i = x.val i := Fin.ext (Nat.mod_eq_of_lt (x.val i).isLt)
  have q : (F x,G x) = (F (tick t),G (tick t)) :=
    (congrFun b x).trans ((congrArg g a.symm).trans (congrFun b (tick t)).symm)
  exact (congrArg Prod.fst q).trans ((e t).trans (congrArg Prod.snd q).symm)

theorem classify {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (s : ℕ → Y) :
    (∃! F : Clock → Y, Continuous F ∧ ∀ t, F (tick t) = s t) ↔
      ∃ i : ℕ, Function.Periodic s (2^i) := by
  constructor
  · rintro ⟨F,⟨c,e⟩,_⟩
    have a : s = F ∘ tick := (funext e).symm
    rw [a]
    exact periodic F c
  rintro ⟨i,p⟩
  let g (a : Fin (2^i)) := s a.val
  let F (x : Clock) := g (x.val i)
  have c : Continuous F := (show Continuous g from continuous_of_discreteTopology).comp
    ((continuous_apply i).comp continuous_subtype_val)
  have e (t : ℕ) : F (tick t) = s t := by
    change s (t % 2^i) = s t
    have q := p.nat_mul (t / 2^i) (t % 2^i)
    rw [Nat.cast_id,mul_comm,Nat.mod_add_div] at q
    exact q.symm
  exact ⟨F,⟨c,e⟩,fun G h => unique G F h.1 c (fun t => (h.2 t).trans (e t).symm)⟩

end DeepThought.FiniteObserver
