import MovingBlindSpot

namespace DeepThought.ReturnClock
open Complex DeepThought.MovingBlindSpot
noncomputable section
variable {n : ℕ}

def rate (x : Fin n → ℂ) : ℝ := 1 + ∑ k, normSq (x k)
def evolve (t : ℝ) (x : Fin n → ℂ) := flow (rate x * t) x
def tick (x : Fin n → ℂ) (m : ℤ) : ℝ := m / rate x
def total (x : Fin n → ℂ) : ℂ := ∑ k, x k

theorem positive (x : Fin n → ℂ) : 0 < rate x := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => normSq_nonneg _)

theorem conserved (x : Fin n → ℂ) (t : ℝ) : rate (evolve t x) = rate x := by
  have unit (s : ℝ) : normSq (phase n s) = 1 := by
    rw [normSq_eq_norm_sq, phase, norm_exp]
    simp [div_natCast_re,div_natCast_im]
  unfold rate
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [evolve,flow,map_mul,map_pow,unit,one_pow,mul_one]

theorem compose (x : Fin n → ℂ) (s t : ℝ) :
    evolve s (evolve t x) = evolve (s+t) x := by
  unfold evolve at *
  rw [show rate (flow (rate x*t) x) = rate x from conserved x t, group, mul_add]

theorem backwards (x : Fin n → ℂ) (t : ℝ) : evolve (-t) (evolve t x) = x := by
  rw [compose, neg_add_cancel]
  funext k
  simp [evolve,flow,phase]

theorem sampled (x : Fin n → ℂ) (m : ℤ) :
    evolve (tick x m) x = flow m x := by
  unfold evolve tick
  rw [mul_div_cancel₀ _ (positive x).ne']

theorem offsetEnergy (x y : Fin n → ℂ) (c : ℂ) (h : ∀ k, x k - y k = c) :
    n * (rate x - rate y) = normSq (total x) - normSq (total y) := by
  have a (i : Fin n) : x i = y i + c := by rw [← h i]; ring
  have sum : total x = total y + n*c := by
    simp [total,a,Finset.sum_add_distrib]
  have e : rate x = rate y + n * normSq c + 2 * (total y * (starRingEnd ℂ) c).re := by
    simp only [rate,a,normSq_add,Finset.sum_add_distrib,total,Finset.sum_mul,re_sum,
      Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [sum,e,normSq_add,map_mul,normSq_natCast,map_mul,map_natCast]
  rw [show total y * ((n:ℂ) * (starRingEnd ℂ) c) =
    (n:ℂ) * (total y * (starRingEnd ℂ) c) by ring]
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  ring

variable [NeZero n]

theorem trigger (x : Fin n → ℂ) (i : Fin n) (hi : i.val = 1) (hx : x i ≠ 0) (t : ℝ) :
    (evolve t x i / x i)^n = 1 ↔ ∃ m : ℤ, t = tick x m := by
  have e : evolve t x i / x i = phase n (rate x * t) := by
    simp [evolve,flow,hi,hx]
  rw [e,clock]
  simp only [tick,eq_div_iff (positive x).ne',mul_comm (rate x)]

def Record (x y : Fin n → ℂ) := ∀ m : ℤ, ∀ j : Fin n,
  phase n ((m:ℝ) + j.val) ≠ 1 →
  view (evolve (tick x m) x) (phase n j.val) =
  view (evolve (tick y m) y) (phase n j.val)

theorem counts (x y : Fin n → ℂ) : Record x y ↔ ∃ c : ℂ, ∀ k, x k - y k = c := by
  rw [← DeepThought.MovingBlindSpot.hidden]
  simp only [Record, Same, sampled, read]

theorem timed (x y : Fin n → ℂ) (h : Record x y) :
    tick x 1 = tick y 1 ↔ normSq (total x) = normSq (total y) := by
  obtain ⟨c,hc⟩ := (counts x y).mp h
  have e := offsetEnergy x y c hc
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [tick, Int.cast_one, one_div, inv_inj]
  rw [← sub_eq_zero (a := normSq (total x)), ← e, mul_eq_zero, or_iff_right hn,sub_eq_zero]

theorem prescribed (x : Fin n → ℂ) (z : ℂ) :
    ∃! y : Fin n → ℂ, Record x y ∧ total y = z := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let c := (total x - z) / n
  refine ⟨fun i => x i - c, ⟨(counts _ _).mpr ⟨c, fun i => by simp⟩, ?_⟩, ?_⟩
  · simp only [total,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    change total x - n * ((total x - z) / n) = z
    field_simp
    ring
  · rintro y ⟨a,b⟩
    obtain ⟨d,hd⟩ := (counts _ _).mp a
    have e : total x - total y = n * d := by
      simp [total,← Finset.sum_sub_distrib,hd]
    have dc : c = d := by
      unfold c
      rw [← b,e]
      field_simp
    funext i
    rw [dc,← hd i]
    ring

theorem timedCircle (x : Fin n → ℂ) (z : ℂ) :
    (∃ y, Record x y ∧ tick x 1 = tick y 1 ∧ total y = z) ↔
      normSq (total x) = normSq z := by
  constructor
  · rintro ⟨y,h,t,rfl⟩
    exact (timed x y h).mp t
  · intro e
    obtain ⟨y,⟨h,b⟩,_⟩ := prescribed x z
    exact ⟨y,h,(timed x y h).mpr (by rw [b,e]),b⟩

theorem validClock (x y : Fin n → ℂ) (i : Fin n) (h : Record x y) :
    y i ≠ 0 ↔ total y ≠ total x - n * x i := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨c,hc⟩ := (counts _ _).mp h
  have e : total x - total y = n * c := by
    simp [total,← Finset.sum_sub_distrib,hc]
  rw [← hc i] at e
  constructor
  · intro a b
    rw [b] at e
    apply a
    apply mul_left_cancel₀ hn
    linear_combination e
  · intro a b
    rw [b] at e
    apply a
    linear_combination -e

/-- On the event-triggered domain there is at most one excluded total. -/
theorem physicalFibre (x : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    (∃ y, Record x y ∧ tick x 1 = tick y 1 ∧ total y = z ∧ y i ≠ 0) ↔
      normSq (total x) = normSq z ∧ z ≠ total x - n * x i := by
  constructor
  · rintro ⟨y,h,t,rfl,a⟩
    exact ⟨(timed _ _ h).mp t,(validClock _ _ i h).mp a⟩
  · rintro ⟨e,a⟩
    obtain ⟨y,h,t,b⟩ := (timedCircle x z).mpr e
    exact ⟨y,h,t,b,(validClock _ _ i h).mpr (by rw [b]; exact a)⟩

theorem publicReference (x y : Fin n → ℂ) (i : Fin n) (h : Record x y)
    (e : x i = y i) : x = y := by
  obtain ⟨c,hc⟩ := (counts _ _).mp h
  have z := hc i
  rw [e, sub_self] at z
  exact funext fun k => sub_eq_zero.mp ((hc k).trans z.symm)

theorem halfway (x y : Fin n → ℂ) (h : Record x y) (j : Fin n)
    (obs : view (evolve (tick x 1 / 2) x) (phase n j.val) =
      view (evolve (tick y 1 / 2) y) (phase n j.val)) : x = y := by
  have half (u : Fin n → ℂ) : evolve (tick u 1 / 2) u = flow (1/2) u := by
    unfold evolve tick
    rw [← mul_div_assoc, mul_div_cancel₀ _ (positive u).ne', Int.cast_one]
  rw [half,half,← read,← read] at obs
  refine recover x y ((DeepThought.MovingBlindSpot.hidden _ _).mpr ((counts _ _).mp h))
    (1/2) ?_ j obs
  rintro ⟨m,e⟩
  have p : (0:ℤ) < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have q : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
  omega

end
end DeepThought.ReturnClock
