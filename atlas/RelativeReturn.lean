import PhaseTransport

namespace DeepThought.RelativeReturn
open DeepThought.PhaseObstruction DeepThought.PhaseTransport Complex
open scoped ComplexConjugate
noncomputable section

def read (a b : ℂ) := (normSq (a+b), normSq (a-I*b))
def decode (p : ℝ × ℝ) : ℂ := ⟨(p.1-2)/2,(p.2-2)/2⟩

theorem formula (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    read a b = (2+2*(conj a*b).re,2+2*(conj a*b).im) := by
  have h (z : ℂ) (hz : ‖z‖ = 1) : z.re*z.re + z.im*z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq,hz,one_pow]
  ext <;> simp [read,normSq_apply] <;> linear_combination h a ha + h b hb

theorem recover (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    decode (read a b) = conj a*b := by
  rw [formula a b ha hb]
  apply Complex.ext <;> simp [decode]

theorem sameRead (a b c d : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    read a b = read c d ↔ ∃ g : ℂ, ‖g‖ = 1 ∧ g*a = c ∧ g*b = d := by
  have e := complete (a,b) (c,d)
  simp [invariant,rotate,ha,hb,hc,hd] at e
  rw [← e]
  constructor
  · intro h
    rw [← recover a b ha hb, h, recover c d hc hd]
  · intro h
    rw [formula a b ha hb,formula c d hc hd,h]

theorem washout (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    read a b + read a (-b) = ((4,4) : ℝ × ℝ) := by
  rw [formula a b ha hb,formula a (-b) ha (by simpa using hb)]
  ext <;> simp <;> ring

theorem blindSpot (f : ℂ → ℂ → ℝ) (hf : Continuous (f 1)) :
    ∃ z : Circle, f 1 z = f 1 (- (z : ℂ)) ∧
      decode (read 1 z) ≠ decode (read 1 (-(z : ℂ))) := by
  obtain ⟨z,h⟩ := antipode (fun w => f 1 w) (hf.comp continuous_subtype_val)
  refine ⟨z,by simpa using h,?_⟩
  rw [recover _ _ norm_one (Circle.norm_coe z),recover _ _ norm_one (by simp)]
  simp
  intro he
  have hz : (z : ℂ) = 0 := by linear_combination he / 2
  have h1 := Circle.norm_coe z
  simp [hz] at h1

def returns (u : ℂ) (e : Pair) : Prop :=
  ∃ b c d : Pair, invariant b = invariant (mid 1) ∧ invariant c = invariant south ∧
    invariant d = invariant (mid u) ∧ invariant e = invariant pole ∧
    step pole b ∧ step b c ∧ step c d ∧ step d e

theorem endpoint (u : ℂ) (hu : ‖u‖ = 1) (e : Pair) :
    returns u e ↔ e = rotate u pole := by
  constructor
  · rintro ⟨b,c,d,h,k,l,m,s,t,v,w⟩
    exact forced u hu b c d e h k l m s t v w
  · rintro rfl
    obtain ⟨_,_,_,_,_,s,t,v,w,k⟩ := loop u hu
    exact ⟨mid 1,south,mid u,rfl,rfl,rfl,k,s,t,v,w⟩

theorem joint (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (x y : Pair) (hx : returns u x) (hy : returns v y) :
    invariant x = invariant y ∧ decode (read x.1 y.1) = conj u*v := by
  rw [(endpoint u hu x).mp hx,(endpoint v hv y).mp hy]
  rw [invariantRot pole u hu,invariantRot pole v hv]
  exact ⟨rfl,by simpa [rotate,pole] using recover u v hu hv⟩

end
end DeepThought.RelativeReturn
