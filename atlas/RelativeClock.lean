import ReturnClock

namespace DeepThought.RelativeClock
open Complex DeepThought.MovingBlindSpot DeepThought.ReturnClock
noncomputable section
variable {n : ℕ} [NeZero n]

def Aligned (x : Fin n → ℂ) (a b : Fin n) :=
  x a ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ x b = q * x a

def direction (z : ℂ) := z / (‖z‖ : ℂ)

def event (x : Fin n → ℂ) (a b : Fin n) :=
  direction (x b / x a) ^ n = 1

theorem returns (x : Fin n → ℂ) (a b : Fin n) (adj : b.val = a.val+1)
    (h : Aligned x a b) (t : ℝ) :
    event (evolve t x) a b ↔ ∃ m : ℤ, t = tick x m := by
  obtain ⟨ha,q,hq,hb⟩ := h
  have ne : phase n (rate x*t) ≠ 0 := by simp [phase]
  have rel : evolve t x b / evolve t x a = q * phase n (rate x*t) := by
    unfold evolve flow
    rw [adj,pow_succ,hb]
    field_simp
  have unit : ‖phase n (rate x*t)‖ = 1 := by
    rw [phase,norm_exp]
    simp [div_natCast_re,div_natCast_im]
  have eq : direction (evolve t x b / evolve t x a) = phase n (rate x*t) := by
    rw [rel,direction,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    have nz : (q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
    field_simp
  unfold event
  rw [eq, clock]
  simp only [tick,eq_div_iff (positive x).ne',mul_comm (rate x)]

def matchTimed (x y : Fin n → ℂ) (a b : Fin n) :=
  Record x y ∧ tick x 1 = tick y 1 ∧ Aligned y a b

omit [NeZero n] in
theorem line (x : Fin n → ℂ) (a b : Fin n) (h : Aligned x a b) (d : x b ≠ x a) :
    ∃ r : ℝ, x a = r * (x b - x a) := by
  obtain ⟨_,q,_,e⟩ := h
  have hq : q ≠ 1 := by intro eq; rw [eq] at e; simp [e] at d
  refine ⟨(q-1)⁻¹, ?_⟩
  have nz : (q:ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hq
  rw [e, ofReal_inv,ofReal_sub,ofReal_one]
  field_simp

theorem parallel (x y : Fin n → ℂ) (a b : Fin n) (h : Aligned x a b)
    (d : x b ≠ x a) (m : matchTimed x y a b) :
    ∃ r : ℝ, total y = total x + r * (x b - x a) := by
  obtain ⟨c,hc⟩ := (counts x y).mp m.1
  have eq : y b - y a = x b - x a := by linear_combination hc a - hc b
  obtain ⟨u,hu⟩ := line x a b h d
  obtain ⟨v,hv⟩ := line y a b m.2.2 (sub_ne_zero.mp (eq ▸ sub_ne_zero.mpr d))
  rw [eq] at hv
  have sum : total x - total y = n * c := by
    simp [total,← Finset.sum_sub_distrib,hc]
  refine ⟨n*(v-u),?_⟩
  push_cast
  linear_combination -sum + (n:ℂ) * (hc a - hu + hv)

omit [NeZero n] in
theorem reflection (s d : ℂ) (r : ℝ) (nz : r ≠ 0)
    (h : normSq s = normSq (s + r*d)) :
    r * normSq d = -2 * (s * (starRingEnd ℂ) d).re := by
  rw [normSq_add,map_mul,map_mul,conj_ofReal,normSq_ofReal,
      show s * ((r:ℂ) * (starRingEnd ℂ) d) = (r:ℂ) * (s * (starRingEnd ℂ) d) by ring,
      re_ofReal_mul] at h
  apply mul_left_cancel₀ nz
  linear_combination -h

theorem uniqueOther (x y z : Fin n → ℂ) (a b : Fin n) (h : Aligned x a b)
    (d : x b ≠ x a) (my : matchTimed x y a b) (mz : matchTimed x z a b)
    (ny : y ≠ x) (nz : z ≠ x) : y = z := by
  obtain ⟨r,hr⟩ := parallel x y a b h d my
  obtain ⟨s,hs⟩ := parallel x z a b h d mz
  have uniq (v w : Fin n → ℂ) (hv : Record x v) (hw : Record x w)
      (e : total v = total w) : v = w :=
    (prescribed x (total w)).unique ⟨hv,e⟩ ⟨hw,rfl⟩
  have self : Record x x := fun _ _ _ => rfl
  have nr : r ≠ 0 := by
    intro e
    exact ny (uniq y x my.1 self (by simpa [e] using hr))
  have ns : s ≠ 0 := by
    intro e
    exact nz (uniq z x mz.1 self (by simpa [e] using hs))
  have py := (timed _ _ my.1).mp my.2.1
  have pz := (timed _ _ mz.1).mp mz.2.1
  rw [hr] at py
  rw [hs] at pz
  have rs : r = s := mul_right_cancel₀ (mt normSq_eq_zero.mp (sub_ne_zero.mpr d))
    ((reflection _ _ _ nr py).trans (reflection _ _ _ ns pz).symm)
  exact uniq y z my.1 mz.1 (by rw [hr,hs,rs])

theorem equalModes (x : Fin n → ℂ) (a b : Fin n) (e : x b = x a) (s : ℂ) :
    (∃ y, matchTimed x y a b ∧ total y = s) ↔
      normSq (total x) = normSq s ∧ s ≠ total x - n * x a := by
  rw [← physicalFibre]
  constructor
  · rintro ⟨y,⟨m,t,h⟩,rfl⟩
    exact ⟨y,m,t,rfl,h.1⟩
  · rintro ⟨y,m,t,rfl,ha⟩
    obtain ⟨c,hc⟩ := (counts x y).mp m
    refine ⟨y,⟨m,t,ha,1,zero_lt_one,?_⟩,rfl⟩
    rw [ofReal_one,one_mul]
    linear_combination hc a - hc b + e

theorem wholeCircle (a b : Fin n) (c : ℂ) (hc : normSq c = 1) :
    matchTimed (fun _ => 1) (fun _ => c) a b := by
  have h : Record (fun _ : Fin n => 1) (fun _ => c) :=
    (counts _ _).mpr ⟨1-c,fun _ => rfl⟩
  refine ⟨h, (timed _ _ h).mpr ?_, ?_, 1, zero_lt_one, by simp⟩
  · simp [total,map_mul,hc]
  · intro e
    simp [e] at hc

theorem both :
    let x : Fin 3 → ℂ := ![-6,1,2]
    let y : Fin 3 → ℂ := ![-4,3,4]
    Aligned x 1 2 ∧ matchTimed x y 1 2 ∧ x ≠ y := by
  intro x y
  have recd : Record x y := (counts x y).mpr ⟨-2,by
    intro k
    fin_cases k <;> norm_num [x,y]⟩
  refine ⟨⟨by norm_num [x], 2, by norm_num, by norm_num [x]⟩,
    ⟨recd,(timed x y recd).mpr ?_,by norm_num [y],4/3,by norm_num,?_⟩, ?_⟩
  · norm_num [total,Fin.sum_univ_succ,x,y,normSq_apply]
  · norm_num [y]
  · intro e
    have bad := congrFun e 0
    norm_num [x,y] at bad

end
end DeepThought.RelativeClock
