import CycleTower
import CycleRigidity

/-! Distinguish the partitions of input space by equality of response,
even allowing an arbitrary nonlinear homeomorphism of the entire input.
No preservation of group operations, labels or block boundaries is assumed. -/
namespace DeepThought.CycleTopology
open CycleTower CycleBlock Function
noncomputable section

/-- All paths through a single fibre have constant displacement. In fact
the source can be any connected parameter space. -/
theorem kernel_constant {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (b : Bits) (d : X → State) (hd : Continuous d) (h : ∀ x, response b (d x) = 1)
    (x y : X) : d x = d y := by
  funext k i
  have law (u : X) := (kernel (b k) (d u k)).mp (congrFun (h u) k)
  have eq : d x k 0 = d y k 0 := by
    refine CycleRigidity.constant (large k) (b k) (fun u => d u k 0)
      ((continuous_apply _).comp ((continuous_apply k).comp hd)) ?_ x y
    intro u
    rw [← size k]
    exact (law u).2
  rw [(law x).1 i, (law y).1 i, eq]

/-- A continuous transformation that leaves every response unchanged is
necessarily translation by a single element of the kernel. -/
theorem translation (b : Bits) (f : State → State) (hc : Continuous f)
    (preserves : ∀ x, response b (f x) = response b x) :
    ∃ z, response b z = 1 ∧ f = (fun x => z * x) := by
  let d : State → State := fun x => f x / x
  have hd : Continuous d := by
    unfold d
    simp only [div_eq_mul_inv]
    exact hc.mul (continuous_inv : Continuous (fun x : State => x⁻¹))
  have h (x : State) : response b (d x) = 1 := by
    apply mul_right_cancel (b := response b x)
    rw [← response_mul, one_mul, show d x * x = f x from div_mul_cancel _ _, preserves]
  refine ⟨d 1, h 1, ?_⟩
  funext x
  rw [kernel_constant b d hd h 1 x]
  exact (div_mul_cancel _ _).symm

/-- This property uses only topology, iteration and the response partition. -/
def Symmetry (b : Bits) (j : ℕ) : Prop :=
  ∃ f : State → State, Continuous f ∧ (∃ x, f x ≠ x) ∧
    (∀ x, response b (f x) = response b x) ∧
    ∀ x, f^[2 ^ length j] x = f x

private lemma iterate_translation (z x : State) (n : ℕ) :
    (fun w => z*w)^[n] x = z^n*x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ', mul_assoc]

theorem symmetry_iff (b : Bits) (j : ℕ) : Symmetry b j ↔ b j = true := by
  rw [← detect_iff]
  constructor
  · rintro ⟨f, hc, ⟨x, moved⟩, hp, iter⟩
    obtain ⟨z, hz, rfl⟩ := translation b f hc hp
    refine ⟨z, fun eq => moved (by simp [eq]), hz, ?_⟩
    simpa only [iterate_translation, mul_one] using iter 1
  · rintro ⟨z, ne, hz, pow⟩
    refine ⟨fun x => z*x, continuous_const.mul continuous_id,
      ⟨1, by simpa only [mul_one]⟩, ?_, ?_⟩
    · intro x
      rw [response_mul, hz, one_mul]
    · intro x
      rw [iterate_translation, pow]

def SameFibres (a b : Bits) : Prop :=
  ∃ h : State ≃ₜ State, ∀ u v, response a u = response a v ↔
    response b (h u) = response b (h v)

private lemma transport {a b : Bits} (h : State ≃ₜ State)
    (eq : ∀ u v, response a u = response a v → response b (h u) = response b (h v))
    {j : ℕ} (hs : Symmetry a j) : Symmetry b j := by
  obtain ⟨f, hc, ⟨x, moved⟩, hp, iter⟩ := hs
  let g := h ∘ f ∘ h.symm
  have conj : Semiconj h f g := fun y => by simp [g]
  refine ⟨g, h.continuous.comp (hc.comp h.symm.continuous), ⟨h x, ?_⟩, ?_, ?_⟩
  · rw [← conj x]
    exact h.injective.ne moved
  · intro y
    simpa only [g, comp_apply, Homeomorph.apply_symm_apply] using eq _ _ (hp (h.symm y))
  · intro y
    obtain ⟨u, rfl⟩ := h.surjective y
    rw [← conj.iterate_right _ u, iter, conj u]

/-- The countable bit string is recovered from the homeomorphism type
of the partition. Even the numerical output labels may be forgotten. -/
theorem classification (a b : Bits) : SameFibres a b ↔ a = b := by
  constructor
  · rintro ⟨h, he⟩
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [← symmetry_iff, ← symmetry_iff]
    refine ⟨transport h (fun u v => (he u v).mp), transport h.symm ?_⟩
    intro u v huv
    apply (he _ _).mpr
    simpa using huv
  · rintro rfl
    exact ⟨Homeomorph.refl _, fun _ _ => Iff.rfl⟩

end
end DeepThought.CycleTopology
