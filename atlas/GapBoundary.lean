import Mathlib
namespace DeepThought.GapBoundary
open Set
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable (T : X ≃ₜ X) (E : Set X)

-- A gap consists of consecutive registrations, separated by d steps.
def Gap (a : X) (d : ℤ) : Prop :=
  0 < d ∧ a ∈ E ∧ (T ^ d) a ∈ E ∧ ∀ j : ℤ, 0 < j → j < d → (T ^ j) a ∉ E

def Long : Prop := ∀ n : ℕ, ∃ a d, Gap T E a d ∧ (n : ℤ) < d

-- The three states are taken from one and the same excursion.
def triples (n : ℕ) : Set (X × X × X) :=
  {p | ∃ d i : ℤ, Gap T E p.1 d ∧ (n : ℤ) < i ∧ i + n < d ∧
    p.2.1 = (T ^ i) p.1 ∧ p.2.2 = (T ^ d) p.1}

theorem cluster (h : Long T E) :
    ∃ p, ∀ n : ℕ, p ∈ closure (triples T E n) := by
  have nest (n : ℕ) : triples T E (n+1) ⊆ triples T E n := by
    rintro p ⟨d,i,g,l,r,u,v⟩
    exact ⟨d,i,g,by omega,by omega,u,v⟩
  have ex (n : ℕ) : (triples T E n).Nonempty := by
    obtain ⟨a,d,g,hd⟩ := h (2*n+1)
    let i : ℤ := n+1
    exact ⟨(a,(T ^ i) a,(T ^ d) a), d,i,g,by dsimp [i]; omega,by dsimp [i]; omega,rfl,rfl⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (triples T E n)) (fun n => closure_mono (nest n))
    (fun n => (ex n).mono subset_closure) isClosed_closure.isCompact (fun _ => isClosed_closure)
  exact ⟨p,mem_iInter.mp hp⟩

def Boundary (p : X × X × X) : Prop :=
  p.1 ∈ E ∧ p.2.2 ∈ E ∧
  (∀ j : ℤ, 0 < j → (T ^ j) p.1 ∉ E) ∧
  (∀ j : ℤ, (T ^ j) p.2.1 ∉ E) ∧
  (∀ j : ℤ, j < 0 → (T ^ j) p.2.2 ∉ E)

omit [CompactSpace X] in
theorem boundary (cl : IsClopen E) {p : X × X × X}
    (hp : ∀ n, p ∈ closure (triples T E n)) : Boundary T E p := by
  have pass (n : ℕ) (f : X × X × X → X) (hf : Continuous f) (s : Set X)
      (hs : IsClosed s) (h : ∀ q ∈ triples T E n, f q ∈ s) : f p ∈ s :=
    closure_minimal (t := f ⁻¹' s) (fun q hq => h q hq) (hs.preimage hf) (hp n)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply pass 0 Prod.fst continuous_fst E cl.isClosed
    rintro q ⟨d,i,g,_⟩
    exact g.2.1
  · apply pass 0 (fun q => q.2.2) continuous_snd.snd E cl.isClosed
    rintro q ⟨d,i,g,_,_,_,v⟩
    exact v.symm ▸ g.2.2.1
  · intro j hj
    apply pass j.natAbs (fun q => (T ^ j) q.1)
      ((T ^ j).continuous.comp continuous_fst) Eᶜ cl.isOpen.isClosed_compl
    rintro q ⟨d,i,g,l,r,_⟩
    exact g.2.2.2 j hj (by omega)
  · intro j
    apply pass j.natAbs (fun q => (T ^ j) q.2.1)
      ((T ^ j).continuous.comp continuous_snd.fst) Eᶜ cl.isOpen.isClosed_compl
    rintro q ⟨d,i,g,l,r,u,_⟩
    rw [u, ← Homeomorph.mul_apply, ← zpow_add]
    exact g.2.2.2 _ (by omega) (by omega)
  · intro j hj
    apply pass j.natAbs (fun q => (T ^ j) q.2.2)
      ((T ^ j).continuous.comp continuous_snd.snd) Eᶜ cl.isOpen.isClosed_compl
    rintro q ⟨d,i,g,l,r,_,v⟩
    rw [v, ← Homeomorph.mul_apply, ← zpow_add]
    exact g.2.2.2 _ (by omega) (by omega)

def returns : Set X := {x | ∃ d, Gap T E x d}

omit [CompactSpace X] in
theorem bounded_closed (cl : IsClopen E) (h : ¬ Long T E) :
    IsClosed (returns T E) := by
  unfold Long at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  let G := fun d : ℤ => E ∩ ((T ^ d) ⁻¹' E) ∩
    (⋂ j : Set.Ioo (0 : ℤ) d, ((T ^ j.val) ⁻¹' Eᶜ))
  have eq : returns T E = ⋃ d ∈ Set.Ioc (0 : ℤ) n, G d := by
    ext x
    simp only [returns, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨d,g⟩
      exact ⟨d,⟨g.1,hn x d g⟩,⟨g.2.1,g.2.2.1⟩,
        mem_iInter.mpr (fun j => g.2.2.2 j.val j.property.1 j.property.2)⟩
    · rintro ⟨d,hd,⟨a,b⟩,c⟩
      exact ⟨d,hd.1,a,b,fun j l u => mem_iInter.mp c ⟨j,l,u⟩⟩
  rw [eq]
  apply (Set.finite_Ioc _ _).isClosed_biUnion
  intro d _
  exact (cl.isClosed.inter (cl.isClosed.preimage (T ^ d).continuous)).inter
    (isClosed_iInter (fun j => cl.isOpen.isClosed_compl.preimage (T ^ j.val).continuous))

theorem long_iff (cl : IsClopen E) :
    Long T E ↔ ¬ IsClosed (returns T E) := by
  constructor
  · intro h hc
    obtain ⟨p,hp⟩ := cluster T E h
    have b := boundary T E cl hp
    have sub : triples T E 0 ⊆ Prod.fst ⁻¹' returns T E := by
      rintro q ⟨d,i,g,_⟩
      exact ⟨d,g⟩
    have a : p.1 ∈ returns T E :=
      closure_minimal sub (hc.preimage continuous_fst) (hp 0)
    obtain ⟨d,g⟩ := a
    exact b.2.2.1 d g.1 g.2.2.1
  · exact fun h => by_contra (fun l => h (bounded_closed T E cl l))

theorem uniform (cl : IsClopen E) (every : ∀ a ∈ E, ∃ d, Gap T E a d) :
    ∃ n : ℕ, ∀ a d, Gap T E a d → d ≤ (n : ℤ) := by
  have eq : returns T E = E := by
    ext a
    exact ⟨fun ⟨_,g⟩ => g.2.1,every a⟩
  have h : ¬ Long T E := fun l => (long_iff T E cl).mp l (eq.symm ▸ cl.isClosed)
  unfold Long at h
  push Not at h
  exact h

theorem indistinguishable (cl : IsClopen E) (h : Long T E) :
    ∃ p, Boundary T E p ∧
      ∀ (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y]
      (read : X × X × X → Y), ContinuousAt read p →
      ∀ n, ∃ q ∈ triples T E n, read q = read p := by
  obtain ⟨p,hp⟩ := cluster T E h
  refine ⟨p,boundary T E cl hp,?_⟩
  intro Y _ _ read hc n
  have v : read ⁻¹' {read p} ∈ nhds p := hc (by simp [nhds_discrete])
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_nhds.mp (hp n) _ v
  exact ⟨q,ht,hq⟩

open Filter Topology

-- A detector on the compact two-sided binary shift.
abbrev Tape := ℤ → Bool
def shift : Tape ≃ₜ Tape where
  toFun w j := w (j+1)
  invFun w j := w (j-1)
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp
  continuous_toFun := continuous_pi (fun j => continuous_apply (j+1))
  continuous_invFun := continuous_pi (fun j => continuous_apply (j-1))

def event : Set Tape := {w | w 0 = true}
def comb (n : ℕ) : Tape := fun j => decide ((n : ℤ) ∣ j)

theorem detector : IsClopen event := by
  exact (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (0 : ℤ))

theorem forward (w : Tape) (d : ℤ) (hd : 0 ≤ d) (j : ℤ) :
    (shift ^ d) w j = w (j + d) := by
  lift d to ℕ using hd
  rw [zpow_natCast]
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Homeomorph.mul_apply]
    change (shift ^ d) w (j+1) = _
    rw [ih]
    congr 1
    omega

theorem periodic (n : ℕ) : (shift ^ (n : ℤ)) (comb n) = comb n := by
  funext j
  rw [forward _ _ (by omega)]
  simp [comb]

theorem exact_gap (n : ℕ) (hn : 0 < n) : Gap shift event (comb n) n := by
  have a : comb n ∈ event := by simp [comb,event]
  refine ⟨by omega,a,by rw [periodic]; exact a,?_⟩
  intro j l u
  have nd : ¬ (n : ℤ) ∣ j := fun h => (not_le.mpr u) (Int.le_of_dvd l h)
  simp [event, forward _ j l.le, comb, nd]

theorem forever_single (j : ℤ) (hj : 0 < j) : (shift ^ j) (comb 0) ∉ event := by
  simp [event, forward _ j hj.le, comb,hj.ne']

theorem periodic_limit : Tendsto comb atTop (𝓝 (comb 0)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j.natAbs] with n hn
  by_cases e : j = 0
  · simp [comb,e]
  have nd : ¬ (n : ℤ) ∣ j := by
    intro h
    have l := Nat.le_of_dvd (Int.natAbs_pos.mpr e) (Int.natAbs_dvd_natAbs.mpr h)
    simp at l
    omega
  simp [comb,nd,e]

theorem eventually_identical {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y]
    (read : Tape → Y) (hc : ContinuousAt read (comb 0)) :
    ∀ᶠ n in atTop, read (comb n) = read (comb 0) := by
  have ev : ∀ᶠ y in 𝓝 (read (comb 0)), y = read (comb 0) := by simp [nhds_discrete]
  exact (hc.tendsto.comp periodic_limit).eventually ev

end DeepThought.GapBoundary
