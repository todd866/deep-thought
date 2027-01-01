import OAI.MathematicalPhysics.NavierStokes.WholeSpace.FirstSingularities

/- See VISCOSITY_BANDS.md. Direct use of the upstream implementation.
   No comparator, placeholder or additional existence assumption. -/
open Set MeasureTheory
open scoped ContDiff
open OAI.MathematicalPhysics.NavierStokes.WholeSpace
namespace ViscosityBands

def Early (ν : ℝ) (a : H3) : Prop :=
  ∃ C > 0, ∃ e : Event, |e.1 - 1| < 1/4 ∧ ‖e.2‖ < 1/2 ∧ StrongBreakdown ν C a e

theorem exclusive {ν : ℝ} {a : H3} (b : Early ν a) (g : GlobalStrongSolution ν a) :
    False := by
  obtain ⟨C,_,e,_,_,f,hf,_,_,hfin,_⟩ := b
  obtain ⟨k,hk,q,_,hinf,_⟩ := g
  have fk : f = k := Lp.ext (hf.symm.trans hk)
  subst k
  have pos : 0 ≤ e.1 := EReal.coe_nonneg.mp hfin.positive.le
  have ht := (hfin.maximal e.1 pos q (hinf.solves e.1 pos (EReal.coe_lt_top _))).1
  exact (lt_irrefl _ ht)

def Realises (K G : Set ℝ) : Prop :=
  ∃ (v : Space → Space) (a : H3), ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
    DivergenceFree v ∧ a.val =ᵐ[volume] v ∧ ∃ r > 0, a ∈ h3Ball a r ∧
      ∀ f ∈ h3Ball a r, (∀ ν ∈ K, Early ν f) ∧ (∀ ν ∈ G, GlobalStrongSolution ν f)

theorem criterion {K G : Set ℝ} (hc : IsCompact K) (hp : K ⊆ Ioi 0)
    (hg : IsClosed G) {d : ℝ} (hd : 0 < d) (haway : G ⊆ Ici d) :
    Realises K G ↔ Disjoint K G := by
  constructor
  · rintro ⟨_,a,_,_,_,_,r,_,ha,h⟩
    exact disjoint_left.mpr fun ν hk hν => exclusive ((h a ha).1 ν hk) ((h a ha).2 ν hν)
  intro h
  -- Padding below G also covers an empty breakdown set.
  let L := insert (d/2) K
  have pos : L ⊆ Ioi 0 := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hy
    · exact show 0 < d/2 by positivity
    · exact hp hy
  have dis : Disjoint G L := by
    apply disjoint_left.mpr
    intro x hx hl
    rcases mem_insert_iff.mp hl with hxd | hk
    · have : d ≤ x := haway hx
      linarith
    · exact disjoint_left.mp h hk hx
  let z : C(L, Event) := ⟨fun _ => (1,0), continuous_const⟩
  obtain ⟨v,a,sm,co,dv,ae,r,hr,event,_,⟨C,hC,b⟩,near,_,g⟩ :=
    prescribe_first_singularities (K := L) (hc.insert _) ⟨d/2,mem_insert _ _⟩ pos
      ∅ z (fun _ => zero_lt_one) hg ⟨d,hd,haway⟩ dis (show (0:ℝ) < 1/2 by norm_num)
  have ha : a ∈ h3Ball a r := by
    refine ⟨⟨dv.locallyIntegrable.congr ae.symm, ?_⟩, by simpa using hr⟩
    intro φ hφ hs
    refine Eq.trans (integral_congr_ae ?_) (dv.tests φ hφ hs)
    filter_upwards [ae] with x hx
    rw [hx]
  refine ⟨v,a,sm,co,dv,ae,r,hr,ha,fun f hf => ⟨?_,g f hf⟩⟩
  intro ν hν
  let i : L := ⟨ν,mem_insert_of_mem _ hν⟩
  let e := event (f,i)
  have p : Real.sqrt |e.1-1| + ‖e.2 - 0‖ < 1/2 := near f hf i
  rw [sub_zero] at p
  refine ⟨C,hC,e,?_,by linarith [Real.sqrt_nonneg |e.1-1|],b f hf i⟩
  have k : Real.sqrt |e.1-1| < 1/2 := by linarith [norm_nonneg e.2]
  nlinarith [Real.sq_sqrt (abs_nonneg (e.1-1)),Real.sqrt_nonneg |e.1-1|]

variable {I : Type} [Finite I]

def group (W : I → Set ℝ) (word : I → Bool) (c : Bool) : Set ℝ :=
  ⋃ i, if word i = c then W i else ∅

omit [Finite I] in
theorem member {W : I → Set ℝ} {word : I → Bool} {c : Bool} {x : ℝ} :
    x ∈ group W word c ↔ ∃ i, word i = c ∧ x ∈ W i := by
  simp [group, Set.mem_ite_empty_right]

theorem all_words {W : I → Set ℝ} (compact : ∀ i, IsCompact (W i))
    {d : ℝ} (hd : 0 < d) (away : ∀ i, W i ⊆ Ici d) :
    (∀ w : I → Bool, Realises (group W w true) (group W w false)) ↔
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  have cc (w : I → Bool) (c : Bool) : IsCompact (group W w c) := by
    apply isCompact_iUnion
    intro i
    split
    · exact compact i
    · exact isCompact_empty
  have low (w : I → Bool) (c : Bool) : group W w c ⊆ Ici d := by
    intro x hx
    obtain ⟨i,_,hh⟩ := member.mp hx
    exact away i hh
  have eq (w : I → Bool) := criterion (cc w true)
    ((low w true).trans (Ici_subset_Ioi.mpr hd)) (cc w false).isClosed hd (low w false)
  simp_rw [eq]
  classical
  constructor
  · intro h i j hij
    apply disjoint_left.mpr
    intro x xi xj
    let w : I → Bool := fun k => decide (i = k)
    exact disjoint_left.mp (h w) (member.mpr ⟨i, by simp [w], xi⟩)
      (member.mpr ⟨j, by simp [w,hij], xj⟩)
  · intro h w
    apply disjoint_left.mpr
    intro x xt xf
    obtain ⟨i,hi,xi⟩ := member.mp xt
    obtain ⟨j,hj,xj⟩ := member.mp xf
    exact disjoint_left.mp (h (show i ≠ j by rintro rfl; simp [hi] at hj)) xi xj

noncomputable def t (i : Fin 35) : ℝ := (10203/10000:ℝ)^i.val
noncomputable def band (x : ℝ) := Icc (x*(99/100)) (x*(101/100))

theorem within (i : Fin 35) : 1 ≤ t i ∧ t i ≤ 2 := by
  unfold t
  refine ⟨one_le_pow₀ (by norm_num), ?_⟩
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10203/10000)
    (show i.val ≤ 34 by omega)) (by norm_num)

theorem separated {i j : Fin 35} (h : i < j) :
    Disjoint (band (t i)) (band (t j)) := by
  have step : t i * (10203/10000) ≤ t j := by
    unfold t
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  apply disjoint_left.mpr
  intro x hx hy
  have l : x ≤ t i * (101/100) := hx.2
  have r : t j * (99/100) ≤ x := hy.1
  linarith [(within i).1]

theorem thirty_five (w : Fin 35 → Bool) :
    Realises (group (fun i => band (t i)) w true) (group (fun i => band (t i)) w false) := by
  have low (i : Fin 35) : band (t i) ⊆ Ici (99/100) := by
    intro x hx
    have : t i * (99/100) ≤ x := hx.1
    exact show 99/100 ≤ x by linarith [(within i).1]
  apply (all_words (fun _ => isCompact_Icc) (by norm_num : (0:ℝ) < 99/100) low).mpr _ w
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact separated h
  · exact (separated h).symm

theorem no_thirty_six (x : ℕ → ℝ) (start : 1 ≤ x 0) (stop : x 35 ≤ 2)
    (inc : ∀ i < 35, x i ≤ x (i+1))
    (sep : ∀ i < 35, Disjoint (band (x i)) (band (x (i+1)))) : False := by
  have bound (i : ℕ) (hi : i ≤ 35) : (101/99:ℝ)^i ≤ x i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have prev := ih (by omega)
      have pos := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 101/99)) prev
      have ord := inc i hi
      have gap : x i * (101/100) < x (i+1) * (99/100) := by
        by_contra! hn
        have xm : x i * (101/100) ∈ band (x i) := ⟨by linarith,le_rfl⟩
        exact disjoint_left.mp (sep i hi) xm ⟨hn,by linarith⟩
      rw [pow_succ]
      linarith
  exact (by norm_num : (2:ℝ) < (101/99)^35).not_ge ((bound 35 le_rfl).trans stop)

end ViscosityBands
