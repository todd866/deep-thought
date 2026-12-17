import StationaryMinority
import PhaseMotion

namespace DeepThought.TraceAmbiguity
open Real PopulationGain PopulationBudget TwinWindow
noncomputable section
variable {n : ℕ}

def fits (s : Flow n) (T e : ℝ) : Prop :=
  C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
    ∀ t ∈ Set.Icc (0:ℝ) T, |C (s.a t)-speed t| ≤ e

private theorem common (hn : 0 < n) (x : ℝ) :
    C (fun _ : Fin n => x) = 1+cos x := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp [C]
  field_simp

theorem synchronized (hn : 0 < n) {T e : ℝ} (pe : 0 ≤ e) :
    ∃ s : Flow n, fits s T e ∧ spread s T = 0 ∧ ∀ i, s.a T i = angle T := by
  let s : Flow n := {
    a := fun t _ => angle t
    v := fun t _ => speed t
    da := fun t _ => (orbit t).1
    dv := by
      intro t _
      rw [common hn]
      convert (orbit t).2 using 1
      unfold PendulumReadout.accel
      rw [sin_sub,cos_neg,sin_neg]
      ring }
  have g (t : ℝ) : C (s.a t) = 1+cos (angle t) := common hn _
  have st : C (s.a 0) = 2 := by rw [g]; norm_num [angle]
  refine ⟨s,⟨st,?_,?_⟩,?_,fun _ => rfl⟩
  · rw [st]
    norm_num [s,P,speed]
  · intro t ht
    rw [g,← (TwinPolynomial.phase t ht.1).2.2,sub_self,abs_zero]
    exact pe
  · unfold spread variance
    rw [g]
    simp [s]

def gap (T : ℝ) := T^2/(1+T^2)

/-- Same size and entire reported trace. A bounded disturbance may be correlated in time. -/
theorem indistinguishable {T e : ℝ} (pt : 0 < T) (pe : 0 < e) (small : e ≤ gap T) :
    ∃ (N : ℕ) (s r : Flow N) (i : Fin N), 0 < N ∧ fits s T e ∧ fits r T e ∧
      spread s T = 0 ∧ gap T^2*e/(12*exp T) ≤ spread r T ∧
      (∀ j, s.a T j = angle T) ∧ r.a T i = 0 ∧
      cos (r.a T i)-cos (s.a T i) = 2*gap T := by
  have ep : 1 ≤ exp T := one_le_exp_iff.mpr pt.le
  have e1 : e ≤ 1 := small.trans (by
    unfold gap
    rw [div_le_iff₀ (by positivity)]
    linarith)
  let k := ⌈6*exp T/e⌉₊
  have l : 6*exp T/e ≤ k := Nat.le_ceil _
  have k2 : 2 ≤ (k:ℝ) := by
    apply le_trans _ l
    rw [le_div_iff₀ pe]
    linarith
  have p : 0 < (k:ℝ) := by linarith
  have u : (k:ℝ)*e ≤ 12*exp T := by
    have a : (k:ℝ) < 6*exp T/e+1 := Nat.ceil_lt_add_one (by positivity)
    have b : (k:ℝ)-1 < 6*exp T/e := by linarith
    rw [lt_div_iff₀ pe] at b
    linarith
  have kn : 0 < k := by exact_mod_cast p
  let i : Fin k := ⟨0,kn⟩
  obtain ⟨s,fs,sz,sa⟩ := synchronized kn (T := T) pe.le
  obtain ⟨r,z,init,h⟩ := StationaryMinority.family_trace i k2
  have err (t : ℝ) (ht : t ≤ T) : 6*exp t/k ≤ e := by
    rw [div_le_iff₀ p]
    linarith [(div_le_iff₀ pe).mp l,exp_le_exp.mpr ht]
  refine ⟨k,s,r,i,kn,fs,⟨z,init,?_⟩,sz,?_,sa,(h T pt).1,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with a|a
    · rw [← a,z]; simpa [speed] using pe.le
    unfold speed
    rw [abs_of_nonneg (sub_nonneg.mpr (PopulationWindow.population kn r init z t a.le))]
    linarith [(h t a).2,err t ht.2]
  · have eq : 2/(1+T^2)+2*gap T = 2 := by unfold gap; field_simp
    have d : gap T ≤ 2-C (r.a T) := by linarith [(h T pt).2,err T le_rfl]
    have term : (cos (r.a T i)-(C (r.a T)-1))^2 ≤ variance (r.a T) :=
      Finset.single_le_sum (f := fun j => (cos (r.a T j)-(C (r.a T)-1))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [(h T pt).1,cos_zero] at term
    have a : gap T^2 ≤ variance (r.a T) := by
      nlinarith [pow_le_pow_left₀ (pe.le.trans small) d 2]
    apply le_trans _ (div_le_div_of_nonneg_right a p.le)
    rw [div_le_div_iff₀ (by positivity) p]
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg (gap T))]
  · rw [sa,(h T pt).1,cos_zero]
    have w := (TwinPolynomial.phase T pt.le).2.2
    unfold speed at w
    unfold gap
    field_simp at w ⊢
    linarith

private theorem either_error {a b y d : ℝ} (h : 2*d ≤ b-a) :
    d ≤ |a-y| ∨ d ≤ |b-y| := by
  by_contra! q
  linarith [(abs_lt.mp q.1).1,(abs_lt.mp q.2).2]

/-- The estimator can depend on population size, label and the full common report. -/
theorem individual {T e : ℝ} (pt : 0 < T) (pe : 0 < e) (small : e ≤ gap T)
    (estimate : (N : ℕ) → Fin N → (ℝ → ℝ) → ℝ) :
    ∃ (N : ℕ) (s : Flow N) (i : Fin N), 0 < N ∧ fits s T e ∧
      gap T ≤ |cos (s.a T i)-estimate N i speed| := by
  obtain ⟨N,s,r,i,p,a,b,_,_,_,_,h⟩ := indistinguishable pt pe small
  rcases either_error (y := estimate N i speed) h.ge with l|l
  · exact ⟨N,s,i,p,a,l⟩
  · exact ⟨N,r,i,p,b,l⟩

theorem aggregate {T e : ℝ} (pt : 0 < T) (pe : 0 < e) (small : e ≤ gap T)
    (estimate : ℕ → (ℝ → ℝ) → ℝ) :
    ∃ (N : ℕ) (s : Flow N), 0 < N ∧ fits s T e ∧
      gap T^2*e/(24*exp T) ≤ |spread s T-estimate N speed| := by
  obtain ⟨N,s,r,_,p,a,b,z,h,_⟩ := indistinguishable pt pe small
  have w : 2*(gap T^2*e/(24*exp T)) ≤ spread r T-spread s T := by
    rw [z,sub_zero]
    exact le_trans (le_of_eq (by ring)) h
  rcases either_error (y := estimate N speed) w with l|l
  · exact ⟨N,s,p,a,l⟩
  · exact ⟨N,r,p,b,l⟩

theorem aggregate_upper (s : Flow n) (hn : 0 < n) {T e x : ℝ}
    (pt : 0 < T) (pe : 0 < e) (h : fits s T e) (hx : x ∈ Set.Icc (0:ℝ) T) :
    spread s x ≤ PhaseMotion.K (min T (1/32)) T * (4*T*(1+T^2)^2*e) := by
  have p : 0 < min T (1/32) := lt_min pt (by norm_num)
  apply (PhaseMotion.observation s hn h.1 h.2.1 pt hx.1 hx.2 (h.2.2 T ⟨pt.le,le_rfl⟩)).trans
  exact mul_le_mul_of_nonneg_left (StationaryMinority.cap pt pe
    (show 2/(1+T^2) ≤ speed T+e by unfold speed; linarith) le_rfl)
    (by unfold PhaseMotion.K; positivity)

/-- The ambiguity survives forgetting all labels. The largest cosine is invariant
under permutation and under independent sign changes of the angles. -/
theorem extreme {T e : ℝ} (pt : 0 < T) (pe : 0 < e) (small : e ≤ gap T)
    (estimate : ℕ → (ℝ → ℝ) → ℝ) :
    ∃ (N : ℕ) (s : Flow N) (i : Fin N), 0 < N ∧ fits s T e ∧
      (∀ j, cos (s.a T j) ≤ cos (s.a T i)) ∧
      gap T ≤ |cos (s.a T i)-estimate N speed| := by
  obtain ⟨N,s,r,i,p,a,b,_,_,hs,hr,h⟩ := indistinguishable pt pe small
  rcases either_error (y := estimate N speed) h.ge with l|l
  · exact ⟨N,s,i,p,a,fun j => by rw [hs j,hs i],l⟩
  · exact ⟨N,r,i,p,b,fun j => by rw [hr,cos_zero]; exact cos_le_one _,l⟩

/-- The midpoint attains this worst-case error even without a trace. -/
theorem extreme_upper (s : Flow n) (hn : 0 < n) {T : ℝ} (pt : 0 < T)
    (z : C (s.a 0) = 2) (init : P (s.v 0) = n*C (s.a 0)^2)
    (i : Fin n) (hi : ∀ j, cos (s.a T j) ≤ cos (s.a T i)) :
    |cos (s.a T i)-(1-gap T)| ≤ gap T := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have m : (∑ j, cos (s.a T j)) ≤ ∑ _j : Fin n, cos (s.a T i) :=
    Finset.sum_le_sum fun j _ => hi j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at m
  have l : C (s.a T) ≤ 1+cos (s.a T i) := by
    unfold C
    apply add_le_add le_rfl
    rw [div_le_iff₀ p]
    linarith
  have eq : 2/(1+T^2)+2*gap T = 2 := by unfold gap; field_simp
  exact abs_le.mpr ⟨by linarith [PopulationWindow.population hn s init z T pt.le],
    by linarith [cos_le_one (s.a T i)]⟩

end
end DeepThought.TraceAmbiguity
