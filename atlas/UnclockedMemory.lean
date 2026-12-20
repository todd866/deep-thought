import PhaseMemory
noncomputable section
namespace DeepThought.UnclockedMemory
open PhaseODE GainTrace

/-- A registration rule on the measured gain alone. -/
def Events (f : ℕ → ℝ) := f 0 = 1/100 ∧ ∀ i, f (i+1) = 2*f i/(1+f i)

theorem events (f : ℕ → ℝ) : Events f ↔ f = r := by
  have step (i : ℕ) : r (i+1) = 2*r i/(1+r i) := by
    unfold r
    rw [pow_succ]
    field_simp
    ring
  constructor
  · rintro ⟨a,b⟩
    funext i
    induction i with
    | zero => rw [a]; norm_num [r]
    | succ i ih => rw [b,ih,step]
  · rintro rfl
    exact ⟨by norm_num [r],step⟩

theorem phaseEvents (ω : ℝ) : Events (PhaseMemory.gain ω) :=
  (events _).mpr (PhaseMemory.identify ω)

/-- Remove one shared most recent bit even when the two ages differ. -/
theorem peel (u v : List Bool) (n : ℕ) (hu : n ≤ u.length) (hv : n ≤ v.length)
    (b c : Bool) (x y E : ℝ) (a : Seen r (b::u) x) (d : Seen r (c::v) y)
    (close : |x-y| ≤ E) (small : 3*E + 109/100 < 2*r n) :
    b = c ∧ ∃ p q, Seen r u p ∧ Seen r v q ∧ |p-q| ≤ 3*E+6/100+2*(1-r n) := by
  obtain ⟨p,hp,f⟩ := a
  obtain ⟨q,hq,g⟩ := d
  have lu := bounded r PhaseMemory.unit PhaseMemory.grows _ _ hp
  have lv := bounded r PhaseMemory.unit PhaseMemory.grows _ _ hq
  have pu := (PhaseMemory.unit (u.length-1)).2
  have pv := (PhaseMemory.unit (v.length-1)).2
  have a₁ := PhaseMemory.grows hu
  have a₂ := PhaseMemory.grows hv
  have b₁ := (PhaseMemory.unit u.length).2
  have b₂ := (PhaseMemory.unit v.length).2
  rw [abs_le] at close f g
  have eq : b = c := by
    by_contra ne
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,↓reduceIte,not_true_eq_false] <;> linarith
  subst c
  refine ⟨rfl,p,q,hp,hq,?_⟩
  rw [abs_le]
  cases b <;> simp at f g <;> constructor <;> linarith

theorem recover (u v : List Bool) (hu : 16 ≤ u.length) (hv : 16 ≤ v.length)
    (x y : ℝ) (a : Run r u x y) (b : Run r v x y) : u.take 3 = v.take 3 := by
  have p := project _ _ _ _ a
  have q := project _ _ _ _ b
  clear a b
  rcases u with _|⟨b,_|⟨c,_|⟨f,u⟩⟩⟩ <;> simp at hu
  rcases v with _|⟨g,_|⟨h,_|⟨j,v⟩⟩⟩ <;> simp at hv
  obtain ⟨rfl,s,t,p₁,q₁,e₁⟩ := peel _ _ 15 (by simp; omega) (by simp; omega)
    _ _ _ _ 0 p q (by simp) (by norm_num [r])
  obtain ⟨rfl,l,m,p₂,q₂,e₂⟩ := peel _ _ 14 (by simp; omega) (by simp; omega)
    _ _ _ _ _ p₁ q₁ e₁ (by norm_num [r])
  have z := (peel _ _ 13 (by omega) (by omega) _ _ _ _ _ p₂ q₂ e₂ (by norm_num [r])).1
  simp [z]

def young := true::true::true::List.replicate 12 false
def old := true::true::false::List.replicate 17 true

theorem collision : ∃ x y, Run r young x y ∧ Run r old x y := by
  let a := (47/50 - PhaseMemory.path 0 young) / (3/2*(1-1/(3:ℝ)^15))
  let b := (47/50 - PhaseMemory.path 0 old) / (3/2*(1-1/(3:ℝ)^20))
  have check : |a| ≤ 1/100 ∧ |b| ≤ 1/100 ∧ PhaseMemory.path a young = PhaseMemory.path b old := by
    norm_num [a,b,young,old,List.replicate_succ,PhaseMemory.path,r,abs_le]
  refine ⟨_,_,PhaseMemory.realise a check.1 young,?_⟩
  rw [check.2.2]
  exact PhaseMemory.realise b check.2.1 old

theorem sharp (f : ℕ → ℝ) (h : Events f) (N : ℕ) :
    (∀ u v : List Bool, ∀ x y, N ≤ u.length → N ≤ v.length →
      Run f u x y → Run f v x y → u.take 3 = v.take 3) ↔ 16 ≤ N := by
  rw [(events _).mp h]
  constructor
  · intro ok
    by_contra! e
    obtain ⟨x,y,a,b⟩ := collision
    have z := ok young old x y (by simp [young]; omega) (by simp [old]; omega) a b
    simp [young,old] at z
  · intro t u v x y a b
    exact recover _ _ (t.trans a) (t.trans b) x y

open Real

def level (ω t : ℝ) := (1 - cos (plus ω t - minus ω t))/2

theorem levelFormula (ω t : ℝ) :
    level ω t = exp (log 2 * t) / (99 + exp (log 2 * t)) := by
  have a : amp t ^ 2 = exp (log 2 * t)/99 := by
    unfold amp
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 99),sq,← exp_add]
    ring_nf
  rw [level,show plus ω t - minus ω t = 2*arctan (amp t) by unfold plus minus; ring,
    cos_two_mul,cos_arctan,one_div,inv_pow,sq_sqrt (by positivity),a]
  field_simp
  ring

theorem increasing (ω : ℝ) : StrictMono (level ω) := by
  intro s t h
  rw [levelFormula,levelFormula,div_lt_div_iff₀ (by positivity) (by positivity)]
  have l := exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (log_pos (by norm_num : (1:ℝ)<2)))
  linarith

theorem trigger (ω s t : ℝ) :
    level ω t = 2*level ω s/(1+level ω s) ↔ t = s+1 := by
  have e : level ω (s+1) = 2*level ω s/(1+level ω s) := by
    rw [levelFormula,levelFormula,mul_add,mul_one,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    field_simp
    ring
  rw [← e]
  exact (increasing ω).injective.eq_iff

/-- A monotone reparameterisation changes crossing times but preserves their order. -/
theorem crossing (ω : ℝ) (warp : ℝ ≃o ℝ) (s : ℝ) :
    ∃! t, s < t ∧ level ω (warp t) = 2*level ω (warp s)/(1+level ω (warp s)) := by
  simp only [trigger]
  refine ⟨warp.symm (warp s+1),⟨?_,by simp⟩,?_⟩
  · apply warp.lt_iff_lt.mp
    simp
  · intro t h
    apply warp.injective
    simpa using h.2

/-- The three ternary places are bits, newest first. No age input. -/
def decode (x y : ℝ) : ℤ := ⌊(27*((x-y)/2)+11/20)/2⌋

def digit (b : Bool) : ℤ := if b then 1 else 0

theorem residual (b : Bool) (w : List Bool) (n : ℕ) (h : n ≤ w.length)
    (x y : ℝ) (e : |3*x-y-(if b then 2*r w.length else 0)| ≤ 3/100) :
    -(3/100)-2*(1-r n) ≤ 3*x-y-2*digit b ∧ 3*x-y-2*digit b ≤ 3/100 := by
  have a := PhaseMemory.grows h
  have c := (PhaseMemory.unit w.length).2
  rw [abs_le] at e
  cases b <;> simp [digit] at e ⊢ <;> constructor <;> linarith

theorem decoder (a b c : Bool) (w : List Bool) (late : 13 ≤ w.length)
    (x y : ℝ) (h : Run r (a::b::c::w) x y) :
    decode x y = 9*digit a + 3*digit b + digit c := by
  obtain ⟨s,⟨t,⟨u,p,g⟩,f⟩,e⟩ := project r _ _ _ h
  have A := residual a (b::c::w) 15 (by simp; omega) _ _ e
  have B := residual b (c::w) 14 (by simp; omega) _ _ f
  have C := residual c w 13 late _ _ g
  have D := bounded r PhaseMemory.unit PhaseMemory.grows w u p
  have F := (PhaseMemory.unit (w.length-1)).2
  norm_num [r] at A B C
  unfold decode
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end DeepThought.UnclockedMemory
