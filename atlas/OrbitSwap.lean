import OrbitMemory
import OrbitGraph
namespace DeepThought.OrbitSwap
open OrbitAge OrbitLatency OrbitMemory Filter Topology
noncomputable section

-- The proposal is computed twice on the SAME snapshot. Accept only
-- if the prospective partner independently proposes the reverse change.
def reciprocal (p : ℕ → ℕ) (l : ℕ) := if p (p l) = l then p l else l

theorem reverses (p : ℕ → ℕ) : Function.Involutive (reciprocal p) := by
  intro l
  by_cases e : p (p l) = l
  · simp [reciprocal,e]
  · simp [reciprocal,e]

variable (g H : ℕ → ℕ)
def proposal (x : Tower) (l : ℕ) :=
  let t := (reader H l x).1
  Equiv.swap (g t) (g (t+1)) l

def update (x : Tower) := reciprocal (proposal g H x)
def enough := ∀ t l, g t ≤ l → t ≤ H l

theorem available (mono : Monotone g) (unbounded : ∀ l, ∃ t, l < g t) :
    ∃ h, enough g h := by
  choose h e using unbounded
  exact ⟨h,fun t l p => by
    by_contra! b
    exact (e l).not_ge ((mono b.le).trans p)⟩

theorem commit (mono : Monotone g) (ok : enough g H) (t k : ℕ) (hk : k ≤ t) :
    update g H (snap t k) (g t) = g (t+1) := by
  have l : reader H (g t) (snap t k) = (t,k) := finiteHorizon _ _ _ (ok t _ le_rfl) hk
  have r : reader H (g (t+1)) (snap t k) = (t,k) :=
    finiteHorizon _ _ _ (ok t _ (mono (Nat.le_succ t))) hk
  have p : proposal g H (snap t k) (g t) = g (t+1) := by simp [proposal,l]
  have q : proposal g H (snap t k) (g (t+1)) = g t := by simp [proposal,r]
  simp [update,reciprocal,p,q]

theorem undo (x : Tower) (l : ℕ) : update g H x (update g H x l) = l :=
  reverses _ _

abbrev Cell := ℕ × Tower

theorem readContinuous : Continuous (fun z : Cell => reader H z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have e : ∀ᶠ w : Cell in 𝓝 z, w.1 = z.1 :=
    (continuous_fst : Continuous (fun w : Cell => w.1)).continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 z.1, y = z.1 by simp [nhds_discrete])
  apply ((localRead H z.1).comp (continuous_snd (X := ℕ))).continuousAt.tendsto.congr'
  filter_upwards [e] with w eq
  simp [eq]

theorem proposalContinuous : Continuous (fun z : Cell => proposal g H z.2 z.1) := by
  let f : ℕ × ℕ → ℕ := fun z => Equiv.swap (g z.1) (g (z.1+1)) z.2
  exact (show Continuous f from continuous_of_discreteTopology).comp
    ((readContinuous H).fst.prodMk continuous_fst)

theorem updateContinuous : Continuous (fun z : Cell => update g H z.2 z.1) := by
  let f : ℕ × ℕ × ℕ → ℕ := fun z => if z.2.2 = z.1 then z.2.1 else z.1
  have p := proposalContinuous g H
  exact (show Continuous f from continuous_of_discreteTopology).comp
    (continuous_fst.prodMk (p.prodMk (p.comp (p.prodMk continuous_snd))))

-- A two-sided input supplies a closed, invertible evolution.
abbrev Tape := ℤ → Bool
abbrev World := Tape × Cell
def kick (b : Bool) : Tower := if b then drift+diagonal else drift
def move (w : World) : World :=
  (fun i => w.1 (i+1),update g H w.2.2 w.2.1,w.2.2 + kick (w.1 0))
def back (w : World) : World :=
  let x := w.2.2 - kick (w.1 (-1))
  (fun i => w.1 (i-1),update g H x w.2.1,x)

theorem left : Function.LeftInverse (back g H) (move g H) := by
  rintro ⟨u,l,x⟩
  simp [back,move,undo]

theorem right : Function.RightInverse (back g H) (move g H) := by
  rintro ⟨u,l,x⟩
  simp [back,move,undo]

theorem kickContinuous : Continuous kick := continuous_of_discreteTopology

def dynamics : World ≃ₜ World where
  toFun := move g H
  invFun := back g H
  left_inv := left g H
  right_inv := right g H
  continuous_toFun := by
    have p : Continuous (fun w : World => fun i : ℤ => w.1 (i+1)) :=
      continuous_pi fun i => (continuous_apply _).comp continuous_fst
    exact p.prodMk (((updateContinuous g H).comp continuous_snd).prodMk
      (continuous_snd.snd.add (kickContinuous.comp ((continuous_apply 0).comp continuous_fst))))
  continuous_invFun := by
    have p : Continuous (fun w : World => fun i : ℤ => w.1 (i-1)) :=
      continuous_pi fun i => (continuous_apply _).comp continuous_fst
    have q : Continuous (fun w : World => w.2.2 - kick (w.1 (-1))) :=
      continuous_snd.snd.sub (kickContinuous.comp ((continuous_apply _).comp continuous_fst))
    exact p.prodMk (((updateContinuous g H).comp (continuous_snd.fst.prodMk q)).prodMk q)

def prepared (u : Tape) : World := (u,g 0,0)

theorem follows (mono : Monotone g) (ok : enough g H) (u : Tape) (t : ℕ) :
    ∃ k ≤ t, ((move g H)^[t] (prepared g u)).2 = (g t,snap t k) := by
  induction t with
  | zero => exact ⟨0,le_rfl,by simp [prepared,snap]⟩
  | succ t ih =>
    obtain ⟨k,h,e⟩ := ih
    rw [Function.iterate_succ_apply']
    simp only [move,e,commit g H mono ok t k h,kick]
    split
    · exact ⟨k+1,by omega,Prod.ext rfl (OrbitGraph.advance t k).2⟩
    · exact ⟨k,by omega,Prod.ext rfl (OrbitGraph.advance t k).1⟩

theorem readable (mono : Monotone g) (ok : enough g H) (u : Tape) (t : ℕ) :
    let z := ((move g H)^[t] (prepared g u)).2
    (reader H z.1 z.2).1 = t := by
  obtain ⟨k,h,p⟩ := follows g H mono ok u t
  simp only [p]
  exact congrArg Prod.fst (finiteHorizon _ _ _ (ok t (g t) le_rfl) h)

theorem escapes (mono : Monotone g) (unbounded : ∀ l, ∃ t, l < g t)
    (ok : enough g H) (u : Tape) :
    Tendsto (fun t : ℕ => ((move g H)^[t] (prepared g u)).2.1) atTop atTop := by
  apply tendsto_atTop.2
  intro l
  obtain ⟨n,h⟩ := unbounded l
  filter_upwards [eventually_ge_atTop n] with t ht
  obtain ⟨k,_,p⟩ := follows g H mono ok u t
  rw [p]
  exact h.le.trans (mono ht)

open MeasureTheory
-- For any finite stationary measure, escape of a natural-valued observable
-- is a null event. Proof by recurrence on countably many last-exit sets.
theorem escapeNull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → Ω} (pres : MeasurePreserving F μ μ)
    (L : Ω → ℕ) (hl : Measurable L) :
    μ {x | Tendsto (fun t : ℕ => L (F^[t] x)) atTop atTop} = 0 := by
  let A (p : ℕ × ℕ) := {x | L x = p.1} ∩
    ⋂ i : ℕ, {x | p.1 < L (F^[p.2+1+i] x)}
  have small (p : ℕ × ℕ) : μ (A p) = 0 := by
    have m : MeasurableSet (A p) :=
      (measurableSet_eq_fun hl measurable_const).inter
        (MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const (hl.comp (pres.iterate _).measurable))
    by_contra h
    obtain ⟨x,hx,n,hn,hy⟩ := (pres.iterate (p.2+1)).conservative.exists_mem_iterate_mem
      m.nullMeasurableSet h
    have b : p.2+1 ≤ (p.2+1)*n := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le b
    have r : p.1 < L (F^[p.2+1+i] x) := Set.mem_iInter.mp hx.2 i
    have q : L (((F^[p.2+1])^[n]) x) = p.1 := hy.1
    rw [← Function.iterate_mul,hi] at q
    exact r.ne q.symm
  apply measure_mono_null _ (measure_iUnion_null small)
  intro x hx
  obtain ⟨n,h⟩ := eventually_atTop.1 ((tendsto_atTop.1 hx) (L x+1))
  exact Set.mem_iUnion.mpr ⟨(L x,n),rfl,Set.mem_iInter.mpr fun i =>
    h (n+1+i) (by omega)⟩

theorem preparedNull [MeasurableSpace World] {μ : Measure World} [IsFiniteMeasure μ]
    (pres : MeasurePreserving (move g H) μ μ) (hl : Measurable (fun w : World => w.2.1))
    (mono : Monotone g) (unbounded : ∀ l, ∃ t, l < g t) (ok : enough g H) :
    μ (Set.range (prepared g)) = 0 := by
  apply measure_mono_null _ (escapeNull pres _ hl)
  rintro _ ⟨u,rfl⟩
  exact escapes g H mono unbounded ok u

theorem reversibleClock (mono : Monotone g) (unbounded : ∀ l, ∃ t, l < g t) :
    ∃ (F : World ≃ₜ World) (clock : Cell → ℕ), Continuous clock ∧
      ∀ (u : Tape) (t : ℕ), let z := ((F : World → World)^[t] (prepared g u)).2
                            z.1 = g t ∧ clock z = t := by
  obtain ⟨h,ok⟩ := available g mono unbounded
  refine ⟨dynamics g h,fun z => (reader h z.1 z.2).1,(readContinuous h).fst,?_⟩
  intro u t
  obtain ⟨k,_,p⟩ := follows g h mono ok u t
  exact ⟨congrArg Prod.fst p,readable g h mono ok u t⟩
end
end DeepThought.OrbitSwap
