import LockBudget

/-! A compact drive can move a phase between its two wells with zero
speed at both ends. There is no change to the feedback law. -/
namespace DeepThought.LockPulse
open Set Real LockBudget
noncomputable section

def ramp (s : ℝ) : ℝ := if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3*s^2 - 2*s^3

theorem left {s : ℝ} (h : s ≤ 0) : ramp s = 0 := ite_eq_left h

theorem right {s : ℝ} (h : 1 ≤ s) : ramp s = 1 := by
  simp [ramp,not_le.mpr (show 0 < s by linarith),h]

theorem middle {s : ℝ} (h : s ∈ Icc 0 1) :
    HasDerivWithinAt ramp (6*s*(1-s)) (Icc 0 1) s := by
  have hp : HasDerivAt (fun t : ℝ => 3*t^2 - 2*t^3) (6*s*(1-s)) s := by
    convert (((hasDerivAt_id' s).pow 2).const_mul (3:ℝ)).sub
      (((hasDerivAt_id' s).pow 3).const_mul (2:ℝ)) using 1
    ring
  refine hp.hasDerivWithinAt.congr_of_mem ?_ h
  rintro x ⟨lo,hi⟩
  unfold ramp
  split_ifs with a b
  · rw [le_antisymm a lo]; norm_num
  · rw [le_antisymm hi b]; norm_num
  · rfl

theorem velocity (s : ℝ) :
    ∃ v, HasDerivAt ramp v s ∧ |v| ≤ 2 ∧ (s ≤ 0 ∨ 1 ≤ s → v = 0) := by
  have low (h : s ≤ 0) : HasDerivWithinAt ramp 0 (Iic 0) s :=
    (hasDerivAt_const s (0:ℝ)).hasDerivWithinAt.congr_of_mem (fun _ hx => left hx) h
  have high (h : 1 ≤ s) : HasDerivWithinAt ramp 0 (Ici 1) s :=
    (hasDerivAt_const s (1:ℝ)).hasDerivWithinAt.congr_of_mem (fun _ hx => right hx) h
  rcases lt_trichotomy s 0 with a|a|a
  · exact ⟨0,(low a.le).hasDerivAt (Iic_mem_nhds a),by norm_num,fun _ => rfl⟩
  · subst s
    have m : HasDerivWithinAt ramp 0 (Icc 0 1) 0 := by
      simpa using (middle (s := 0) ⟨le_rfl,zero_le_one⟩)
    refine ⟨0,((low le_rfl).union m).hasDerivAt ?_,by norm_num,fun _ => rfl⟩
    exact Filter.mem_of_superset (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))
      (fun x hx => (le_total x 0).imp id (fun e => ⟨e,hx⟩))
  rcases lt_trichotomy s 1 with b|b|b
  · refine ⟨_,(middle ⟨a.le,b.le⟩).hasDerivAt (Icc_mem_nhds a b),?_,?_⟩
    · exact abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg (2*s-1)]⟩
    · rintro (k|k) <;> linarith
  · subst s
    have m : HasDerivWithinAt ramp 0 (Icc 0 1) 1 := by
      simpa using (middle (s := 1) ⟨zero_le_one,le_rfl⟩)
    refine ⟨0,(m.union (high le_rfl)).hasDerivAt ?_,by norm_num,fun _ => rfl⟩
    exact Filter.mem_of_superset (Ici_mem_nhds (show (0:ℝ)<1 by norm_num))
      (fun x hx => (le_total x 1).imp (fun e => ⟨hx,e⟩) id)
  · exact ⟨0,(high b.le).hasDerivAt (Ici_mem_nhds b),by norm_num,fun _ => rfl⟩

/-- Channel j is assigned the time slot [j L, (j+1) L]. -/
def turn (L : ℝ) (j : ℕ) (b c : Bool) (t : ℝ) :=
  centre b + (centre c - centre b) * ramp (t/L-j)

theorem start {L : ℝ} (j : ℕ) (b c : Bool) : turn L j b c 0 = centre b := by
  unfold turn
  rw [left (by simp)]
  ring

theorem finish {L : ℝ} (h : 0 < L) {j n : ℕ} (hj : j < n) (b c : Bool) :
    turn L j b c (n*L) = centre c := by
  unfold turn
  rw [mul_div_cancel_right₀ _ h.ne',right (by
    have p : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
    linarith)]
  ring

end
end DeepThought.LockPulse
