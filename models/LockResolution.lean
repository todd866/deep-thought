import LockCode

/-! At one sample the common rotation is unrestricted. Each reading
also has its own bounded angular error, including the first reading.
Exactly a quarter of a half-turn suffices to confuse any two words. -/
namespace DeepThought.LockResolution
open Real LockBudget LockCode
noncomputable section
variable {d : ℕ} {I : Type*} {e : ℝ}

def Possible (b : Word d) (e : ℝ) (p : Picture d) : Prop :=
  ∃ a : ℝ, (∃ u, |u| ≤ e ∧ p.1 = point (centre b.1 + (a + u))) ∧
    ∀ i, ∃ v, |v| ≤ e ∧ p.2 i = point (centre (b.2 i) + (a + v))

def Robust (e : ℝ) (write : I → Word d) : Prop :=
  ∃ read : Picture d → I, ∀ i p, Possible (write i) e p → read p = i

theorem exact {write : I → Word d} (he : 0 ≤ e) (h : Robust e write) :
    Recovers write := by
  obtain ⟨read,ok⟩ := h
  exact ⟨read,fun i a => ok i _ ⟨a,⟨0,by simpa using he,by simp [view]⟩,
    fun j => ⟨0,by simpa using he,by simp [view]⟩⟩⟩

theorem read {b : Word d} {p : Picture d} (he : e < π/4) (h : Possible b e p) :
    compareToFirst p = relative b := by
  obtain ⟨a,⟨u,hu,r⟩,samples⟩ := h
  funext i
  obtain ⟨v,hv,s⟩ := samples i
  have hc : 0 < cos (v-u) := cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hu).2,(abs_le.mp hv).1],
     by linarith [(abs_le.mp hu).1,(abs_le.mp hv).2]⟩
  unfold compareToFirst relative
  rw [s,r]
  simp only [point,← cos_sub]
  rw [show centre (b.2 i) + (a + v) - (centre b.1 + (a + u)) =
    (v-u) + (centre (b.2 i) - centre b.1) by ring]
  cases b.1 <;> cases b.2 i <;>
    simp [centre,cos_add, hc,not_lt.mpr hc.le]

theorem small [Nonempty I] {write : I → Word d} (h0 : 0 ≤ e) (he : e < π/4) :
    Robust e write ↔ Recovers write := by
  refine ⟨exact h0,fun h => ?_⟩
  have inj := (criterion write).mp h
  refine ⟨Function.invFun (relative ∘ write) ∘ compareToFirst,fun i p hp => ?_⟩
  rw [Function.comp_apply,read he hp]
  exact Function.leftInverse_invFun inj i

def error (b c : Bool) : ℝ := if b = c then -(π/4) else π/4

theorem size (b c : Bool) : |error b c| = π/4 := by
  have h : 0 ≤ π/4 := by positivity
  unfold error
  split <;> simp [abs_of_nonneg h]

theorem common (b c : Bool) :
    point (centre b + (π/4 + error b c)) = point (centre c + (-(π/4) + -error b c)) := by
  cases b <;> cases c <;> simp [error,centre] <;>
    simp [show π/4 + π/4 = π/2 by ring,show -(π/4) + -(π/4) = -(π/2) by ring,
      point,cos_add,sin_add]

theorem meet (he : π/4 ≤ e) (b c : Word d) :
    ∃ p, Possible b e p ∧ Possible c e p := by
  let q := fun x y => point (centre x + (π/4 + error x y))
  have h (x y : Bool) : |error x y| ≤ e := (size x y).le.trans he
  refine ⟨(q b.1 c.1,fun i => q (b.2 i) (c.2 i)),?_,?_⟩
  · exact ⟨π/4,⟨_,h _ _,rfl⟩,fun i => ⟨_,h _ _,rfl⟩⟩
  · exact ⟨-(π/4),⟨_,by rw [abs_neg]; apply h,common _ _⟩,
      fun i => ⟨_,by rw [abs_neg]; apply h,common _ _⟩⟩

theorem collapse [Nontrivial I] (he : π/4 ≤ e) (write : I → Word d) :
    ¬ Robust e write := by
  rintro ⟨f,ok⟩
  obtain ⟨i,j,h⟩ := exists_pair_ne I
  obtain ⟨p,l,r⟩ := meet he (write i) (write j)
  exact h ((ok i p l).symm.trans (ok j p r))

end
end DeepThought.LockResolution
