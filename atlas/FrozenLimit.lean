import TraceAmbiguity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace DeepThought.FrozenLimit
open Real Finset PopulationGain
noncomputable section
variable {n : ℕ}

/-- A single entry at the maximum forces a minimum variance. -/
theorem floor_variance (i : Fin n) (a : Fin n → ℝ) (z : cos (a i) = 1) :
    (2-C a)^2 ≤ ((n:ℝ)-1)*(variance a/n) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  let d := fun j => cos (a j)-(C a-1)
  have s : ∑ j, d j = 0 := by
    unfold d C
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have u : d i = 2-C a := by unfold d; rw [z]; ring
  have v := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1:ℝ)) d
  have a1 : (∑ j ∈ univ.erase i, d j) + d i = 0 := (sum_erase_add _ _ (mem_univ i)).trans s
  have a2 : (∑ j ∈ univ.erase i, d j^2) + d i^2 = variance a :=
    sum_erase_add _ (fun j => d j^2) (mem_univ i)
  have c : (univ.erase i).card + 1 = n := by
    simpa using card_erase_add_one (s := univ) (mem_univ i)
  have cc : ((univ.erase i).card:ℝ)+1 = n := by exact_mod_cast c
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at v
  rw [show (∑ j ∈ univ.erase i, d j) = -d i by linarith,
    show (∑ j ∈ univ.erase i, d j^2) = variance a - d i^2 by linarith,
    show ((univ.erase i).card:ℝ) = n-1 by linarith,u] at v
  rw [← mul_div_assoc,le_div_iff₀ p]
  linarith

private theorem derivative {m c d v : ℝ} (mp : 0 < m) (cp : 0 < c)
    (l : (2-c)^2 ≤ m*v) (u : d^2+v*c^2 ≤ c^3*(2-c)) :
    m*((0*c-4*d)/c^2)^2 ≤ 4*(m^2-(4/c-2-m)^2) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left u mp.le,mul_le_mul_of_nonneg_right l (sq_nonneg c)]

private theorem angle_bound (f : ℝ → ℝ) {m T : ℝ} (mp : 0 < m) (pt : 0 < T)
    (start : f 0 = -m) (h : ∀ x ∈ Set.Icc (0:ℝ) T, ∃ d, HasDerivAt f d x ∧
      m*d^2 ≤ 4*(m^2-f x^2)) :
    arcsin (f T/m) ≤ -(π/2) + 2/√m*T := by
  have step (e : ℝ) (pe : 0 < e) :
      arcsin (f T/(m+e)) ≤ arcsin (f 0/(m+e))+2/√m*T := by
    let g := fun x => arcsin (f x/(m+e))
    have D (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) T) :
        ∃ b, HasDerivAt g b x ∧ b ≤ 2/√m := by
      obtain ⟨d,dx,w⟩ := h x hx
      have a : 0 < 1-(f x/(m+e))^2 := by
        rw [div_pow,sub_pos,div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg mp.le (sq_nonneg d)]
      have l : f x/(m+e) ≠ -1 := by intro eq; rw [eq] at a; norm_num at a
      have u : f x/(m+e) ≠ 1 := by intro eq; rw [eq] at a; norm_num at a
      have ad := Real.hasDerivAt_arcsin l u
      have comp := ad.comp x (dx.div_const (m+e))
      refine ⟨_,comp,?_⟩
      have p := sqrt_pos.mpr a
      have q := sqrt_pos.mpr mp
      apply le_trans (le_abs_self _)
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,div_pow,sq_sqrt a.le,div_pow (2:ℝ),sq_sqrt mp.le,
        one_pow,one_div,inv_mul_eq_div,div_le_iff₀ a]
      field_simp
      nlinarith
    have c : ContinuousOn g (Set.Icc 0 T) := fun x hx =>
      (D x hx).choose_spec.1.continuousAt.continuousWithinAt
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope g (deriv g) pt c
      (fun x hx => (D x ⟨hx.1.le,hx.2.le⟩).choose_spec.1.differentiableAt.hasDerivAt)
    obtain ⟨_,hd,b⟩ := D x ⟨hx.1.le,hx.2.le⟩
    rw [← hd.deriv,dx,sub_zero,div_le_iff₀ pt] at b
    change g T ≤ g 0+2/√m*T
    linarith
  have l : ContinuousAt (fun e => arcsin (f T/(m+e))) (0:ℝ) := by fun_prop (disch := linarith)
  have r : ContinuousAt (fun e => arcsin (f 0/(m+e))+2/√m*T) (0:ℝ) := by
    fun_prop (disch := linarith)
  have a := le_of_tendsto_of_tendsto (l.continuousWithinAt (s := Set.Ioi (0:ℝ)))
    r.continuousWithinAt (Filter.eventually_of_mem self_mem_nhdsWithin step)
  simpa [start,neg_div,mp.ne'] using a

def limit (m T : ℝ) := 2/(1+m*sin (T/√m)^2)

theorem variance_barrier (s : Flow n) (hn : 0 < n) {m : ℝ} (p : 0 < m)
    (start : C (s.a 0) = 2) (init : P (s.v 0) = n*C (s.a 0)^2)
    {T : ℝ} (pt : 0 < T) (turn : T/√m ≤ π/2)
    (floorV : ∀ t ∈ Set.Icc (0:ℝ) T, (2-C (s.a t))^2 ≤ m*(variance (s.a t)/n)) :
    limit m T ≤ C (s.a T) := by
  let f := fun t => 4/C (s.a t)-2-m
  have pos (t : ℝ) (h : 0 ≤ t) : 0 < C (s.a t) :=
    lt_of_lt_of_le (by positivity) (PopulationWindow.population hn s init start t h)
  have D (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) T) :
      ∃ d, HasDerivAt f d x ∧ m*d^2 ≤ 4*(m^2-f x^2) := by
    have c := pos x hx.1
    exact ⟨_,(((hasDerivAt_const x (4:ℝ)).div (gain_rate s x) c.ne').sub_const 2).sub_const m,
      derivative p c (floorV x hx) (critical hn s init x)⟩
  have z : f 0 = -m := by unfold f; rw [start]; ring
  have b := angle_bound f p pt z D
  obtain ⟨d,_,w⟩ := D T ⟨pt.le,le_rfl⟩
  have a := mul_nonneg p.le (sq_nonneg d)
  have l : -1 ≤ f T/m := by rw [le_div_iff₀ p]; nlinarith
  have u : f T/m ≤ 1 := by rw [div_le_iff₀ p]; nlinarith
  have e : -(π/2)+2/√m*T = 2*(T/√m)-π/2 := by ring
  rw [e] at b
  have h := sin_le_sin_of_le_of_le_pi_div_two (arcsin_mem_Icc _).1
    (show 2*(T/√m)-π/2 ≤ π/2 by linarith) b
  rw [sin_arcsin l u,sin_sub,cos_pi_div_two,sin_pi_div_two,cos_two_mul,
    div_le_iff₀ p] at h
  unfold f at h
  have c := pos T pt.le
  change 2/(1+m*sin (T/√m)^2) ≤ C (s.a T)
  rw [div_le_iff₀ (by positivity)]
  field_simp at h
  linarith [congrArg (fun y => y*m*C (s.a T)) (sin_sq_add_cos_sq (T/√m))]

theorem barrier (s : Flow n) (i : Fin n) (mp : 0 < (n:ℝ)-1)
    (start : C (s.a 0) = 2) (init : P (s.v 0) = n*C (s.a 0)^2)
    {T : ℝ} (pt : 0 < T) (turn : T/√((n:ℝ)-1) ≤ π/2)
    (fixed : ∀ t ∈ Set.Icc (0:ℝ) T, cos (s.a t i) = 1) :
    limit ((n:ℝ)-1) T ≤ C (s.a T) := by
  exact variance_barrier s ((Nat.zero_le i.val).trans_lt i.isLt) mp start init pt turn
    (fun t ht => floor_variance i _ (fixed t ht))

theorem necessary (s : Flow n) (i : Fin n) (mp : 0 < (n:ℝ)-1)
    {T e : ℝ} (pt : 0 < T) (turn : T/√((n:ℝ)-1) ≤ π/2)
    (report : TraceAmbiguity.fits s T e)
    (fixed : ∀ t ∈ Set.Icc (0:ℝ) T, cos (s.a t i) = 1) :
    limit ((n:ℝ)-1) T - TwinWindow.speed T ≤ e := by
  have h := barrier s i mp report.1 report.2.1 pt turn fixed
  linarith [(abs_le.mp (report.2.2 T ⟨pt.le,le_rfl⟩)).2]

end
end DeepThought.FrozenLimit
