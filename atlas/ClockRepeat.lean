import MasterFlow
namespace DeepThought.ClockRepeat
open MeasureTheory DeepThought.TransferPurity DeepThought.MasterFlow
noncomputable section

theorem optimize_zero (g E D L : ℝ) (hg : 0 < g) (he : 0 ≤ E)
    (bound : ∀ a : ℝ, 2*a*g*D ≤ a^2*E + g*L) : g*D^2 ≤ E*L := by
  rcases he.eq_or_lt with h | h
  · subst E
    by_cases hd : D = 0
    · simp [hd]
    have b := bound ((L+1)/(2*D))
    have e : 2*((L+1)/(2*D))*g*D = (L+1)*g := by field_simp
    rw [e] at b
    linarith
  exact optimize g E D L hg h bound

theorem travel {I : Type*} [Fintype I] (T g : ℝ) (ht : 0 ≤ T) (hg : 0 < g)
    (h z : ℝ → I → ℂ) (r : I → ℝ) (hr : ∀ i, g ≤ r i)
    (P L : ℝ → ℝ)
    (diss : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun x => -P x) (L t) t)
    (allowed : ∀ t ∈ Set.Icc 0 T, cost r (z t) ≤ L t)
    (ic : IntervalIntegrable (fun t => current (h t) (z t)) volume 0 T)
    (il : IntervalIntegrable L volume 0 T)
    (idrive : IntervalIntegrable (fun t => drive (h t)) volume 0 T) :
    g*(∫ t in (0:ℝ)..T, |current (h t) (z t)|)^2 ≤
      (∫ t in (0:ℝ)..T, drive (h t)) * (P 0 - P T) := by
  apply optimize_zero _ _ _ _ hg (intervalIntegral.integral_nonneg ht
    (fun t _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro a
  have v := intervalIntegral.integral_mono_on ht (ic.abs.const_mul (2*a*g))
    ((idrive.const_mul (a^2)).add (il.const_mul g)) (by
      intro t hT
      rcases le_total 0 (current (h t) (z t)) with u|u
      · rw [abs_of_nonneg u]
        exact instantaneous (h t) (z t) r a g (L t) hg.le hr (allowed t hT)
      · rw [abs_of_nonpos u]
        linarith only [instantaneous (h t) (z t) r (-a) g (L t) hg.le hr (allowed t hT)])
  rw [intervalIntegral.integral_add (idrive.const_mul (a^2)) (il.const_mul g),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt diss il] at v
  rw [show -P T - -P 0 = P 0 - P T by ring] at v
  exact v

theorem samples (B J : ℝ → ℝ) (T : ℝ) (n : ℕ) (τ : ℕ → ℝ)
    (ord : Monotone τ) (start : τ 0 = 0) (finish : τ n = T)
    (vel : ∀ t ∈ Set.uIcc 0 T, HasDerivAt B (J t) t)
    (ic : IntervalIntegrable J volume 0 T) :
    (∑ k ∈ Finset.range n, |B (τ (k+1)) - B (τ k)|) ≤ ∫ t in (0:ℝ)..T, |J t| := by
  have mem (k : ℕ) (h : k ≤ n) : τ k ∈ Set.uIcc 0 T := by
    rw [← start, ← finish, Set.uIcc_of_le (ord (Nat.zero_le n))]
    exact ⟨ord (Nat.zero_le k), ord h⟩
  have sub (k : ℕ) (h : k < n) : Set.uIcc (τ k) (τ (k+1)) ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (mem k h.le) (mem (k+1) h)
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := τ) (n := n)
    (fun k h => ic.abs.mono_set (sub k h))
  rw [start, finish] at e
  rw [← e]
  refine Finset.sum_le_sum fun k hk => ?_
  have s := sub k (Finset.mem_range.mp hk)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => vel t (s ht)) (ic.mono_set s)]
  exact intervalIntegral.abs_integral_le_integral_abs (ord (Nat.le_succ k))

variable {S : Type*} [Fintype S]

theorem clock_path (q : S → ℝ) (R : S → S → ℝ) (H p : ℝ → Matrix S S ℂ)
    (T g : ℝ) (ht : 0 ≤ T) (hg : 0 < g)
    (hd : ∀ i, R i i = 0) (hn : ∀ i j, 0 ≤ R i j)
    (ev : ∀ t ∈ Set.uIcc 0 T, Evolves R H p t)
    (hp : ∀ t ∈ Set.uIcc 0 T, Herm (p t))
    (hH : ∀ t ∈ Set.uIcc 0 T, Herm (H t))
    (gap : ∀ t ∈ Set.Icc 0 T, ∀ i j, coupling q (H t) (i,j) ≠ 0 → g ≤ R i j)
    (ic : IntervalIntegrable (fun t => current (coupling q (H t)) (coh q (H t) (p t))) volume 0 T)
    (il : IntervalIntegrable (fun t => loss R (p t)) volume 0 T)
    (idrive : IntervalIntegrable (fun t => drive (coupling q (H t))) volume 0 T)
    (n : ℕ) (τ : ℕ → ℝ) (ord : Monotone τ) (start : τ 0 = 0) (finish : τ n = T) :
    g*(∑ k ∈ Finset.range n, |balance q (p (τ (k+1))) - balance q (p (τ k))|)^2 ≤
      2*(∫ t in (0:ℝ)..T, drive (coupling q (H t))) * (purity (p 0) - purity (p T)) := by
  have a := travel T (g/2) ht (by positivity)
    (fun t => coupling q (H t)) (fun t => coh q (H t) (p t)) (fun _ => g/2)
    (fun _ => le_rfl) (fun t => purity (p t)) (fun t => loss R (p t))
    (fun t h => purity_deriv (ev t h) (hp t h))
    (fun t h => budget q R (H t) (p t) g (hp t (by rwa [Set.uIcc_of_le ht])) hn (gap t h))
    ic il idrive
  have b := samples (fun t => balance q (p t)) _ T n τ ord start finish
    (fun t h => balance_deriv q (ev t h) (hH t h) (hp t h) hd) ic
  have c := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) b 2) hg.le
  exact c.trans (by linarith only [a])

theorem ticks (B : ℕ → ℝ) (n : ℕ) (δ g E D : ℝ) (hg : 0 ≤ g) (hd : 0 ≤ δ)
    (resolved : ∀ k < n, δ ≤ |B (k+1) - B k|)
    (path : g*(∑ k ∈ Finset.range n, |B (k+1) - B k|)^2 ≤ E*D) :
    g*((n : ℝ)*δ)^2 ≤ E*D := by
  have a : (n : ℝ)*δ ≤ ∑ k ∈ Finset.range n, |B (k+1) - B k| := by
    simpa using Finset.sum_le_sum (s := Finset.range n)
      (fun k h => resolved k (Finset.mem_range.mp h))
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) hg) path

theorem duration (n : ℕ) (δ g E D W T : ℝ) (hw : 0 < W)
    (cap : D ≤ 1) (rate : E ≤ W*T) (he : 0 ≤ E)
    (bound : g*((n : ℝ)*δ)^2 ≤ E*D) :
    g*((n : ℝ)*δ)^2/W ≤ T := by
  rw [div_le_iff₀ hw, mul_comm T]
  exact bound.trans ((mul_le_of_le_one_right he cap).trans rate)

/-- On a single infinite run, every quadratic time envelope is eventually exceeded.
The window premise is the resolved tick estimate with a cumulative drive cap. -/
theorem superquadratic (P T : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hp : ∀ m, 0 ≤ P m) (ht : ∀ n, 0 ≤ T n)
    (window : ∀ m n : ℕ, m < n →
      c*((n : ℝ) - m)^2 ≤ T n*(P m - P n)) :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C*(n : ℝ)^2 < T n := by
  intro C hC
  have low : BddBelow (Set.range P) := ⟨0, by rintro _ ⟨m,rfl⟩; exact hp m⟩
  obtain ⟨_, ⟨m,rfl⟩, hm⟩ := exists_lt_of_csInf_lt (Set.range_nonempty P)
    (show sInf (Set.range P) < sInf (Set.range P) + c/(4*C) by
      exact lt_add_of_pos_right _ (by positivity))
  refine ⟨2*m+1, fun n hn => ?_⟩
  have ub : P m - P n < c/(4*C) := by
    linarith [csInf_le low (Set.mem_range_self n)]
  have big : 2*(m : ℝ) < n := by exact_mod_cast (show 2*m < n by omega)
  have pos : 0 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have sq : ((n : ℝ)/2)^2 ≤ ((n : ℝ) - m)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have a := (mul_le_mul_of_nonneg_left sq hc.le).trans (window m n (by omega))
  have b := a.trans (mul_le_mul_of_nonneg_left ub.le (ht n))
  by_contra! h
  have u := mul_le_mul_of_nonneg_right h (show 0 ≤ c/(4*C) by positivity)
  have e : C*(n : ℝ)^2*(c/(4*C)) = c*((n : ℝ)/2)^2 := by field_simp; ring
  have tp : 0 < T n := by
    by_contra! v
    rw [le_antisymm v (ht n), zero_mul] at b
    exact (by positivity : 0 < c*((n : ℝ)/2)^2).not_ge b
  exact (lt_irrefl _) ((a.trans_lt (mul_lt_mul_of_pos_left ub tp)).trans_le (u.trans e.le))

/-- Each resolved step consumes a share of a common purity reserve. -/
theorem reciprocal_budget (P E : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (he : ∀ k < n, 0 < E k)
    (step : ∀ k < n, c ≤ E k * (P k - P (k+1))) :
    (∑ k ∈ Finset.range n, c / E k) ≤ P 0 - P n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, -(P (k+1) - P k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h := Finset.mem_range.mp hk
      rw [div_le_iff₀ (he k h), neg_sub, mul_comm]
      exact step k h
    _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_range_sub, neg_sub]

theorem dyadic_threshold (P T : ℕ → ℝ) (c C p : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hp : ∀ m, 0 ≤ P m) (ht : ∀ n, 0 ≤ T n)
    (window : ∀ m n : ℕ, m < n →
      c*((n : ℝ) - m)^2 ≤ T n*(P m - P n))
    (deadline : ∀ j : ℕ, T (2^(j+1)) ≤ C*(2^j : ℝ)^2*((↑(j+1 : ℕ) : ℝ)^p)) :
    1 < p := by
  let Q := fun j : ℕ => P (2^j)
  have step (j : ℕ) : 1 / ((↑(j+1 : ℕ) : ℝ)^p) ≤ (C/c)*(Q j - Q (j+1)) := by
    have a := window (2^j) (2^(j+1)) (by rw [pow_succ]; have : 0 < (2:ℕ)^j := (by positivity); omega)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) j,
      show (2:ℝ)^j*2-2^j = 2^j by ring] at a
    have h : 0 ≤ P (2^j) - P (2^(j+1)) := by
      by_contra! u
      exact (not_lt_of_ge (a.trans (mul_nonpos_of_nonneg_of_nonpos (ht _) u.le)))
        (by positivity)
    have b := a.trans (mul_le_mul_of_nonneg_right (deadline j) h)
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < c*(2^j : ℝ)^2 by positivity)
    unfold Q
    convert b using 1
    · ring
    · field_simp
      <;> ring
  apply Real.summable_one_div_nat_rpow.mp
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c := (C/c)*Q 0) (fun j => by positivity)
  intro n
  refine (Finset.sum_le_sum (s := Finset.range n) (fun j _ => step j)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := Finset.sum_range_sub Q n
  rw [Finset.sum_sub_distrib] at e
  rw [Finset.sum_sub_distrib]
  linarith [show 0 ≤ Q n from hp _]

end
end DeepThought.ClockRepeat
