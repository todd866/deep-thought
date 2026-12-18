import UniqueRow

namespace DeepThought.QuarterRetract
open DeepThought.UniqueRow

noncomputable section

abbrev Rows (n : ℕ) := Fin (n+2)
abbrev Sq (n : ℕ) := Matrix (Rows n) (Rows n) ℝ

/-- full=true forbids loss. Both determinant signs are included. -/
def Region (n : ℕ) (full : Bool) : Set (Sq n) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j ≤ 1) ∧
    (full = true → ∀ i, ∑ j, A i j = 1) ∧ 1/4 < |A.det|}

variable {n : ℕ} {full : Bool}
abbrev Domain (k : ℕ) (b : Bool) := ↥(Region k b)
local notation "X" => Domain n full

def perms (n : ℕ) (full : Bool) : Set (Region n full) :=
  {A | ∃ p : Equiv.Perm (Rows n), ∀ i, A.val i = Pi.single (p i) 1}

def orientation (A : X) := A.val.det / |A.val.det|

theorem oriented (A : X) :
    |orientation A| = 1 ∧ orientation A * A.val.det = |A.val.det| := by
  have h : 0 < |A.val.det| := by linarith [A.property.2.2.2]
  unfold orientation
  constructor
  · rw [abs_div,abs_abs,div_self h.ne']
  · rw [div_mul_eq_mul_div, div_eq_iff h.ne', ← sq, ← sq, sq_abs]

theorem chooseRow (r : Rows n) :
    ∃ f : X → Rows n, IsLocallyConstant f ∧
      ∀ A : X, 1/4 < orientation A * (A.val.updateRow r (Pi.single (f A) 1)).det := by
  have high (A : X) : 1/4 < orientation A * A.val.det := by
    rw [(oriented A).2]; exact A.property.2.2.2
  have ex (A : X) := (existsUniqueReplacement A.val r _ (oriented A).1
    A.property.1 A.property.2.1 (high A)).exists
  choose f hf using ex
  refine ⟨f,?_,hf⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hv : Continuous (fun A : X => A.val) := continuous_subtype_val
  have ho : Continuous (fun A : X => orientation A) :=
    hv.matrix_det.div hv.matrix_det.abs (fun A => by
      change |A.val.det| ≠ 0
      linarith [A.property.2.2.2])
  have h := ho.mul (hv.matrix_updateRow r (continuous_const
    (y := (Pi.single (f x) 1 : Rows n → ℝ)))).matrix_det
  have near := (isOpen_lt (continuous_const (y := (1:ℝ)/4)) h).mem_nhds (hf x)
  exact Filter.eventually_of_mem near fun y hy =>
    uniqueReplacement y.val r _ _ _ (oriented y).1 y.property.1 y.property.2.1 (hf y) hy

def blend (A : X) (r i : Rows n) (t : unitInterval) : Sq n :=
  A.val.updateRow r ((1-(t:ℝ)) • A.val r + (t:ℝ) • (Pi.single i 1 : Rows n → ℝ))

theorem stays (A : X) (r i : Rows n) (t : unitInterval)
    (good : 1/4 < orientation A * (A.val.updateRow r (Pi.single i 1)).det) :
    blend A r i t ∈ Region n full := by
  have ht := t.property.1
  have hu := t.property.2
  have h : 0 ≤ 1-(t:ℝ) := by linarith
  have mass : ∑ j, blend A r i t r j =
      (1-(t:ℝ)) * ∑ j, A.val r j + (t:ℝ) := by
    simp [blend, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum]
  refine ⟨?_,?_,?_,?_⟩
  · intro s j
    by_cases hs : s = r
    · subst s
      simp only [blend, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h (A.property.1 r j))
        (mul_nonneg ht (by simp [Pi.single_apply]; split <;> norm_num))
    simpa [blend,hs] using A.property.1 s j
  · intro s
    by_cases hs : s = r
    · rw [hs,mass]
      nlinarith [A.property.2.1 r]
    simpa [blend,hs] using A.property.2.1 s
  · intro hf s
    by_cases hs : s = r
    · rw [hs,mass,A.property.2.2.1 hf r]; ring
    simpa [blend,hs] using A.property.2.2.1 hf s
  · have high : 1/4 < orientation A * A.val.det := by
      rw [(oriented A).2]; exact A.property.2.2.2
    have upper := le_abs_self (orientation A * (blend A r i t).det)
    rw [abs_mul, (oriented A).1, one_mul] at upper
    apply lt_of_lt_of_le _ upper
    unfold blend
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self]
    rcases le_total (orientation A * A.val.det)
      (orientation A * (A.val.updateRow r (Pi.single i 1)).det) with le | le
    · linarith [mul_le_mul_of_nonneg_left le ht]
    · linarith [mul_le_mul_of_nonneg_left le h]

theorem fixed (A : X) (r i : Rows n) (t : unitInterval)
    (good : 1/4 < orientation A * (A.val.updateRow r (Pi.single i 1)).det)
    (hp : A ∈ perms n full) : blend A r i t = A.val := by
  obtain ⟨p,hp⟩ := hp
  have ok : 1/4 < orientation A * (A.val.updateRow r (Pi.single (p r) 1)).det := by
    rw [← hp r,Matrix.updateRow_eq_self,(oriented A).2]
    exact A.property.2.2.2
  have hi := uniqueReplacement A.val r _ _ _ (oriented A).1 A.property.1 A.property.2.1 good ok
  unfold blend
  rw [hi,← hp r, ← add_smul, sub_add_cancel, one_smul, Matrix.updateRow_eq_self]

theorem partialRetract (S : Finset (Rows n)) :
    ∃ g : C(X,X), Nonempty ((ContinuousMap.id X).HomotopyRel g (perms n full)) ∧
      ∀ A : X, ∀ r ∈ S, ∃ i, (g A).val r = Pi.single i 1 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousMap.id X, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, by simp⟩
  | @insert r S hr ih =>
    obtain ⟨g,⟨H⟩,hg⟩ := ih
    obtain ⟨f,loc,hf⟩ := chooseRow (full := full) r
    let slide : unitInterval × X → X := fun p =>
      ⟨blend (g p.2) r (f (g p.2)) p.1,stays _ _ _ _ (hf _)⟩
    have cs : Continuous slide := by
      apply Continuous.subtype_mk
      have hv : Continuous (fun p : unitInterval × X => (g p.2).val) :=
        continuous_subtype_val.comp (g.continuous.comp continuous_snd)
      have ht : Continuous (fun p : unitInterval × X => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have row : Continuous (fun p : unitInterval × X => (g p.2).val r) :=
        (continuous_apply r).comp hv
      have col := (loc.comp (fun i => (Pi.single i 1 : Rows n → ℝ))).continuous.comp
        (g.continuous.comp (continuous_snd : Continuous (fun p : unitInterval × X => p.2)))
      exact hv.matrix_updateRow r (((continuous_const.sub ht).smul row).add (ht.smul col))
    let h : C(X,X) := ⟨fun A => slide (1,A), cs.comp (continuous_const.prodMk continuous_id)⟩
    have T : g.HomotopyRel h (perms n full) := {
      toFun := slide
      continuous_toFun := cs
      map_zero_left := by intro A; apply Subtype.ext; simp [slide,blend]
      map_one_left := by intro A; rfl
      prop' := by
        intro t A hp
        have he : g A = A := (H.map_one_left A).symm.trans (H.eq_fst 1 hp)
        have hgA : g A ∈ perms n full := he.symm ▸ hp
        exact Subtype.ext (fixed (g A) r _ t (hf _) hgA)
    }
    refine ⟨h,⟨H.trans T⟩,?_⟩
    intro A s hs
    rcases Finset.mem_insert.mp hs with e | e
    · subst s; exact ⟨f (g A),by simp [h,slide,blend]⟩
    · have ne : s ≠ r := by rintro rfl; contradiction
      simpa [h,slide,blend,ne] using hg A s e

theorem strongRetract (k : ℕ) (b : Bool) :
    ∃ g : C(Domain k b, Domain k b),
      Nonempty ((ContinuousMap.id _).HomotopyRel g (perms k b)) ∧
      ∀ A, g A ∈ perms k b := by
  obtain ⟨g,h,hg⟩ := partialRetract (n := k) (full := b) Finset.univ
  refine ⟨g,h,?_⟩
  intro A
  choose p hp using fun r => hg A r (Finset.mem_univ r)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have z : (g A).val.det = 0 := Matrix.det_zero_of_row_eq ne (by rw [hp i,hp j,eq])
    have big := (g A).property.2.2.2
    rw [z,abs_zero] at big
    norm_num at big
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),hp⟩

theorem contracts {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (F : C(Y,X)) (y₀ : Y) :
    ∃ P ∈ perms n full, F.Homotopic (ContinuousMap.const Y P) := by
  obtain ⟨g,⟨H⟩,hg⟩ := strongRetract n full
  let h : Y → Sq n := fun y => (g (F y)).val
  have hc : Continuous h := continuous_subtype_val.comp (g.continuous.comp F.continuous)
  have fin : (Set.range h).Finite := by
    apply (Set.finite_range (fun p : Equiv.Perm (Rows n) =>
      Matrix.of (fun i => (Pi.single (p i) 1 : Rows n → ℝ)))).subset
    rintro _ ⟨y,rfl⟩
    obtain ⟨p,hp⟩ := hg (F y)
    exact ⟨p,by ext i j; simp [h,hp]⟩
  let : DiscreteTopology (Set.range h) := fin.isDiscrete.to_subtype
  have same : g.comp F = ContinuousMap.const Y (g (F y₀)) := by
    have loc : IsLocallyConstant (Set.rangeFactorization h) :=
      (IsLocallyConstant.iff_continuous _).mpr hc.rangeFactorization
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun z : Set.range h => z.val) (loc.apply_eq_of_preconnectedSpace y y₀)
  refine ⟨g (F y₀),hg _,?_⟩
  rw [← same]
  exact ⟨H.toHomotopy.comp (ContinuousMap.Homotopy.refl F)⟩

end
end DeepThought.QuarterRetract
