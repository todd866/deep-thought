import Mathlib

namespace DeepThought.PhaseIncidence
open MeasureTheory
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype E]

def point (a : V) (u : Circle) (v : V) := if a = v then u else 1

variable (s t : E → V)

def closed (P : V → Prop) := ∀ e, P (s e) ↔ P (t e)
def reaches (a b : V) := ∀ P, closed s t P → P a → P b

omit [DecidableEq V] [Fintype E] in
theorem component (a : V) : closed s t (reaches s t a) := by
  intro e
  exact ⟨fun h P hp ha => (hp e).mp (h P hp ha),
         fun h P hp ha => (hp e).mpr (h P hp ha)⟩

def flow (g : E → Circle) (v : V) :=
  ∏ e, point (s e) (g e) v / point (t e) (g e) v

def output (a : V) (z : Circle) (g : E → Circle) (v : V) :=
  point a z v * flow s t g v

theorem compose (g h : E → Circle) (v : V) :
    flow s t (g*h) v = flow s t g v * flow s t h v := by
  unfold flow
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Pi.mul_apply,point]
  split_ifs <;> simp [div_eq_mul_inv]
  ac_rfl

theorem single (e : E) (u : Circle) :
    ∃ g, ∀ v, flow s t g v = point (s e) u v / point (t e) u v := by
  classical
  refine ⟨fun i => if i = e then u else 1, fun v => ?_⟩
  unfold flow
  rw [Finset.prod_eq_single e]
  · simp
  · intro i _ h
    simp [h,point]
  · simp

theorem route (a b : V) (h : reaches s t a b) (u : Circle) :
    ∃ g, ∀ v, flow s t g v = point a u v / point b u v := by
  let P := fun i => ∃ g, ∀ v, flow s t g v = point a u v / point i u v
  have step (i j : V) (g : E → Circle)
      (hg : ∀ v, flow s t g v = point i u v / point j u v) (hi : P i) : P j := by
    obtain ⟨f,hf⟩ := hi
    exact ⟨f*g,fun v => by rw [compose,hf,hg,div_mul_div_cancel]⟩
  apply h P
  · intro e
    obtain ⟨f,hf⟩ := single s t e u
    obtain ⟨g,hg⟩ := single s t e u⁻¹
    refine ⟨step _ _ f hf,step _ _ g ?_⟩
    intro v
    rw [hg]
    simp only [point]
    split_ifs <;> simp [div_eq_mul_inv,mul_comm]
  · exact ⟨1,fun v => by simp [flow,point]⟩

theorem matchOff (a b : V) (h : reaches s t a b) (z w : Circle) :
    ∃ f, ∀ g v, v ≠ b → output s t a z g v = output s t a w (f*g) v := by
  obtain ⟨f,hf⟩ := route s t a b h (z/w)
  refine ⟨f,fun g => ?_⟩
  intro v hv
  unfold output
  rw [compose,hf,← mul_assoc]
  simp [point,Ne.symm hv]
  split <;> simp


theorem hidden (μ : Measure (E → Circle)) [μ.IsMulLeftInvariant]
    (a b : V) (h : reaches s t a b) (z w : Circle) (A : Set (V → Circle))
    (ignores : ∀ x y, (∀ v, v ≠ b → x v = y v) → (x ∈ A ↔ y ∈ A)) :
    μ (output s t a z ⁻¹' A) = μ (output s t a w ⁻¹' A) := by
  obtain ⟨f,hf⟩ := matchOff s t a b h z w
  rw [← measure_preimage_mul μ f (output s t a w ⁻¹' A)]
  apply congrArg μ
  ext g
  apply ignores (output s t a z g) (output s t a w (f*g))
  exact hf g

theorem conserved (a : V) (z : Circle) (g : E → Circle)
    (S : Finset V) (ha : a ∈ S) (hc : closed s t (· ∈ S)) :
    ∏ v ∈ S, output s t a z g v = z := by
  simp only [output,Finset.prod_mul_distrib,flow]
  rw [Finset.prod_comm (s := S) (t := Finset.univ)]
  simp [point,Finset.prod_div_distrib,Finset.prod_ite_eq,ha,show ∀ e, s e ∈ S ↔ t e ∈ S from hc]

theorem criterion [Fintype V] (a : V) (seen : Set V) :
    (∃ D : (V → Circle) → Circle,
      (∀ x y, (∀ v ∈ seen, x v = y v) → D x = D y) ∧
      ∀ z g, D (output s t a z g) = z) ↔
    ∀ v, reaches s t a v → v ∈ seen := by
  classical
  constructor
  · rintro ⟨D,hd,correct⟩ b hb
    by_contra missing
    obtain ⟨f,hf⟩ := matchOff s t a b hb 1 (-1)
    have h := hd (output s t a 1 1) (output s t a (-1) (f*1))
      (fun v hv => hf 1 v (by rintro rfl; exact missing hv))
    rw [correct,correct] at h
    have bad := congrArg (fun u : Circle => (u : ℂ)) h
    norm_num at bad
  · intro allSeen
    let S := Finset.univ.filter (reaches s t a)
    have mem (v : V) : v ∈ S ↔ reaches s t a v := by simp [S]
    refine ⟨fun x => ∏ v ∈ S, x v,fun x y h => ?_,fun z g => ?_⟩
    · exact Finset.prod_congr rfl (fun v hv => h v (allSeen v ((mem v).mp hv)))
    · apply conserved
      · exact (mem a).mpr (fun _ _ ha => ha)
      · intro e
        simpa only [mem] using (show reaches s t a (s e) ↔ reaches s t a (t e) from component s t a e)

theorem sharedRotation (a : V) (z u : Circle) (p : Equiv.Perm E)
    (balanced : ∀ e, t e = s (p e)) :
    output s t a z (fun _ => u) = point a z := by
  funext v
  unfold output flow
  rw [Finset.prod_div_distrib]
  simp only [balanced]
  have h := Equiv.prod_comp p (fun e => point (s e) u v)
  rw [h]
  simp

end
end DeepThought.PhaseIncidence
