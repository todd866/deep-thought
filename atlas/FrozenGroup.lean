import FrozenOrbit

namespace DeepThought.FrozenGroup
open Real Finset PopulationGain FrozenOrbit FrozenLimit
noncomputable section
variable {n k : ℕ}

def ratio (n k : ℕ) : ℝ := (n:ℝ)/k-1

private theorem ratio_pos (pk : 0 < k) (lt : k < n) : 0 < ratio n k := by
  have p : 0 < (k:ℝ) := by exact_mod_cast pk
  unfold ratio
  rw [sub_pos,lt_div_iff₀ p,one_mul]
  exact_mod_cast lt

theorem group_floor (S : Finset (Fin n)) (pk : 0 < S.card) (lt : S.card < n)
    (a : Fin n → ℝ) (fixed : ∀ i ∈ S, cos (a i) = 1) :
    (2-C a)^2 ≤ ratio n S.card * (variance a/n) := by
  have p : 0 < (S.card:ℝ) := by exact_mod_cast pk
  have np : 0 < (n:ℝ) := by exact_mod_cast pk.trans lt
  let d := fun j => cos (a j)-(C a-1)
  have z : ∑ j, d j = 0 := by
    unfold d C
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have u (i) (hi : i ∈ S) : d i = 2-C a := by unfold d; rw [fixed i hi]; ring
  have j := sum_add_sum_compl S d
  have w := sum_add_sum_compl S (fun i => d i^2)
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,z] at j
  rw [sum_congr rfl (fun i hi => congrArg (fun y : ℝ => y^2) (u i hi)),
    sum_const,nsmul_eq_mul] at w
  have h := sum_mul_sq_le_sq_mul_sq Sᶜ (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_compl,
    Nat.cast_sub lt.le,Fintype.card_fin] at h
  rw [show (∑ i ∈ Sᶜ, d i) = -(S.card:ℝ)*(2-C a) by linarith,
    show (∑ i ∈ Sᶜ, d i^2) = variance a-S.card*(2-C a)^2 by
      change _ = (∑ i, d i^2)-_
      linarith] at h
  unfold ratio
  field_simp
  linarith

theorem necessary (s : Flow n) (pk : 0 < k) (lt : k < n)
    {T e : ℝ} (pt : 0 < T) (turn : T/√(ratio n k) ≤ π/2)
    (report : TraceAmbiguity.fits s T e)
    (fixed : ∀ t ∈ Set.Icc (0:ℝ) T, ∃ S : Finset (Fin n), S.card = k ∧
      ∀ i ∈ S, cos (s.a t i) = 1) :
    limit (ratio n k) T - TwinWindow.speed T ≤ e := by
  have h := variance_barrier s (pk.trans lt) (ratio_pos pk lt) report.1 report.2.1 pt turn
    (fun t ht => by
      obtain ⟨S,rfl,f⟩ := fixed t ht
      exact group_floor S pk lt _ f)
  linarith [(abs_le.mp (report.2.2 T ⟨pt.le,le_rfl⟩)).2]

def motion (S : Finset (Fin n)) (x : ℝ) (j : Fin n) := if j ∈ S then 0 else x

theorem reading (S : Finset (Fin n)) (pk : 0 < S.card) (x : ℝ) :
    C (motion S x) = weighted ((n:ℝ)/S.card) x := by
  have p : 0 < (S.card:ℝ) := by exact_mod_cast pk
  have np : 0 < (n:ℝ) := by exact_mod_cast pk.trans_le (by simpa using card_le_univ S)
  have a : (∑ j ∈ S, cos (motion S x j)) = S.card := by
    rw [sum_congr rfl (fun j hj => show cos (motion S x j) = 1 by simp [motion,hj])]
    simp
  have b : (∑ j ∈ Sᶜ, cos (motion S x j)) = ((n:ℝ)-S.card)*cos x := by
    rw [sum_congr rfl (fun j hj => show cos (motion S x j) = cos x by
      simp [motion,mem_compl.mp hj]),sum_const,nsmul_eq_mul,card_compl,
      Nat.cast_sub (card_le_univ _),Fintype.card_fin]
  unfold C weighted
  rw [← sum_add_sum_compl S,a,b]
  field_simp
  ring

theorem attain (S : Finset (Fin n)) (pk : 0 < S.card) (lt : S.card < n) :
    ∃ s : Flow n, C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      ∀ t, (∀ i ∈ S, s.a t i = 0) ∧ C (s.a t) = limit (ratio n S.card) t := by
  have kp : 0 < (S.card:ℝ) := by exact_mod_cast pk
  have np : 0 < (n:ℝ) := by exact_mod_cast pk.trans lt
  let N := (n:ℝ)/S.card
  have Pn : 0 < N := by unfold N; positivity
  have mp : 0 < N-1 := ratio_pos pk lt
  have hn : 1 < N := by linarith
  let r := √(N/(N-1))
  have p : 0 < r := by unfold r; positivity
  have e : r^2*(N-1) = N := by
    unfold r
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ mp.ne']
  have cp (x : ℝ) : 0 < weighted N x := by
    unfold weighted
    field_simp
    nlinarith [mul_nonneg mp.le (show 0 ≤ 1+cos x by linarith [neg_one_le_cos x])]
  let v := fun x => r*weighted N x
  obtain ⟨a,z,d⟩ := SparseLaunch.positive_run v (by unfold v weighted; fun_prop) r p
    (fun x => mul_pos p (cp x))
    (fun x => by
      have u : weighted N x ≤ 2 := by unfold weighted; field_simp; nlinarith [cos_le_one x]
      unfold v
      nlinarith)
  have dv (t : ℝ) : HasDerivAt (fun u => v (a u)) (-C (motion S (a t))*sin (a t)) t := by
    have f := (d t).cos
    convert ((f.const_add 1).add ((f.const_sub 1).div_const N)).const_mul r using 1
    · rfl
    rw [reading S pk]
    change -weighted N (a t)*_ = _
    unfold v
    field_simp
    linarith only [congrArg (fun y => y*weighted N (a t)*sin (a t)) e]
  let s : Flow n := {
    a := fun t => motion S (a t)
    v := fun t => motion S (v (a t))
    da := by
      intro t j
      by_cases h : j ∈ S
      · simpa [motion,h] using hasDerivAt_const t (0:ℝ)
      · simpa [motion,h] using d t
    dv := by
      intro t j
      by_cases h : j ∈ S
      · simpa [motion,h] using hasDerivAt_const t (0:ℝ)
      · simpa [motion,h] using dv t }
  have st : C (s.a 0) = 2 := by
    change C (motion S (a 0)) = _
    rw [reading S pk,z]
    norm_num [weighted]
  refine ⟨s,st,?_,fun t => ⟨fun i hi => by simp [s,motion,hi],?_⟩⟩
  · rw [st]
    unfold P
    have f (i : Fin n) (hi : i ∈ S) : s.v 0 i^2 = 0 := by simp [s,motion,hi]
    have g (i : Fin n) (hi : i ∈ Sᶜ) : s.v 0 i^2 = (r*2)^2 := by
      norm_num [s,motion,mem_compl.mp hi,v,weighted,z]
    rw [← sum_add_sum_compl S,sum_congr rfl f,sum_congr rfl g,sum_const_zero,zero_add,
      sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_fin]
    unfold N at e
    field_simp at e
    linarith
  · exact (reading S pk (a t)).trans (linear hn p e a z d (fun x => cp _) t)

theorem detection (S : Finset (Fin n)) (pk : 0 < S.card) (lt : S.card < n)
    {T e : ℝ} (pt : 0 < T) (turn : T/√(ratio n S.card) ≤ π/2) :
    (∃ s : Flow n, TraceAmbiguity.fits s T e ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, ∀ i ∈ S, cos (s.a t i) = 1) ↔
      limit (ratio n S.card) T - TwinWindow.speed T ≤ e := by
  have p := ratio_pos pk lt
  constructor
  · rintro ⟨s,report,fixed⟩
    exact necessary s pk lt pt turn report (fun t ht => ⟨S,rfl,fixed t ht⟩)
  intro h
  obtain ⟨s,z,init,g⟩ := attain S pk lt
  refine ⟨s,⟨z,init,?_⟩,fun t _ i hi => by rw [(g t).1 i hi,cos_zero]⟩
  intro t ht
  have low : TwinWindow.speed t ≤ C (s.a t) :=
    PopulationWindow.population (pk.trans lt) s init z t ht.1
  rw [abs_of_nonneg (sub_nonneg.mpr low),(g t).2]
  have eq (x : ℝ) : limit (ratio n S.card) x - TwinWindow.speed x =
      delta (ratio n S.card) (x/√(ratio n S.card)) := by
    unfold limit TwinWindow.speed delta
    rw [div_pow,sq_sqrt p.le,mul_div_cancel₀ _ p.ne']
  rw [eq] at h ⊢
  exact (increasing p (div_nonneg ht.1 (sqrt_nonneg _))
    (div_le_div_of_nonneg_right ht.2 (sqrt_nonneg _)) turn).trans h

/-- A single observation still limits the fraction after the comparison turn. -/
theorem fraction (S : Finset (Fin n)) (hn : 0 < n) (a : Fin n → ℝ) {y e : ℝ}
    (obs : |C a-y| ≤ e) (h : ∀ i ∈ S, cos (a i) = 1) :
    (S.card:ℝ)/n ≤ (y+e)/2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have a1 : (∑ i ∈ S, cos (a i)) = S.card := by
    rw [sum_congr rfl h]
    simp
  have b : (∑ _i ∈ Sᶜ, (-1:ℝ)) ≤ ∑ i ∈ Sᶜ, cos (a i) :=
    sum_le_sum fun i _ => neg_one_le_cos _
  rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_fin] at b
  have l : 2*S.card/n ≤ C a := by
    unfold C
    rw [← sum_add_sum_compl S,a1]
    field_simp
    linarith
  linarith [(abs_le.mp obs).2,show 2*(S.card:ℝ)/n = 2*(S.card/n) by ring]

end
end DeepThought.FrozenGroup
