import Mathlib

namespace DeepThought.FiniteReturn
open Module MeasureTheory Metric
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

theorem volume [FiniteDimensional ℝ X] {W : Type} [Fintype W] (x : W → X) (R : ℝ) (hR : 0 ≤ R)
    (small : ∀ i, ‖x i‖ ≤ R) (apart : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    (Fintype.card W : ℝ) ≤ (R+1) ^ finrank ℝ X := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  let μ : Measure X := Measure.addHaar
  have dis : Pairwise (Function.onFun Disjoint (fun i => ball (x i) 1)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hz hw
    have a : dist z (x i) < 1 := hz
    have b : dist z (x j) < 1 := hw
    linarith [dist_triangle (x i) z (x j), dist_comm z (x i), apart i j ne]
  have sub : (⋃ i, ball (x i) 1) ⊆ ball (0:X) (R+1) := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have a : dist z (x i) < 1 := hi
    apply mem_ball.mpr
    linarith [dist_triangle z (x i) 0, dist_zero_right (x i), small i]
  have b : μ (⋃ i, ball (x i) 1) ≤ μ (ball (0:X) (R+1)) := measure_mono sub
  rw [measure_iUnion dis (fun _ => measurableSet_ball), tsum_fintype] at b
  simp_rw [Measure.addHaar_ball_center μ _ 1] at b
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Measure.addHaar_ball_of_pos μ (0:X) (by positivity : (0:ℝ) < R+1)] at b
  have pos : 0 < μ (ball (0:X) 1) := measure_ball_pos μ _ (by norm_num)
  have fin : μ (ball (0:X) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have a := (ENNReal.mul_le_mul_iff_left pos.ne' fin).mp b
  have c := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) a
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at c
  exact c

abbrev Word (n : ℕ) := Fin n → Bool
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem capacity [FiniteDimensional ℝ X] (x : Word n → X) (r : Fin n → X → ℝ)
    (R L ε : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (he : ε < 1)
    (size : ∀ w, ‖x w‖ ≤ R)
    (gain : ∀ i w z, |r i (x w) - r i (x z)| ≤ L * dist (x w) (x z))
    (near : ∀ w i, |r i (x w) - sign (w i)| ≤ ε) :
    (2:ℝ)^n ≤ (L/(1-ε)*R+1) ^ finrank ℝ X := by
  let s := L/(1-ε)
  have pos : 0 < 1-ε := by linarith
  have hs : 0 ≤ s := div_nonneg hL pos.le
  have sep (w z : Word n) (ne : w ≠ z) : 2 ≤ dist (s • x w) (s • x z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    have g := (abs_le.mp (gain i w z))
    have a := abs_le.mp (near w i)
    have b := abs_le.mp (near z i)
    have e : 2*(1-ε) ≤ L * dist (x w) (x z) := by
      cases u : w i <;> cases v : z i <;> simp [u,v,sign] at hi a b <;> linarith
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← dist_eq_norm]
    unfold s
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    exact e
  have b := volume (fun w => s • x w) (s*R) (mul_nonneg hs hR)
    (fun w => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left (size w) hs) sep
  simpa [Word, Fintype.card_fun, s] using b

theorem lower [FiniteDimensional ℝ X] (b : ℕ) (d : ℕ) (hd : 0 < d)
    (dim : finrank ℝ X = d) (x : Word (b*d) → X) (r : Fin (b*d) → X → ℝ)
    (L ε : ℝ) (hL : 0 ≤ L) (he : ε < 1)
    (size : ∀ w, ‖x w‖ ≤ 1)
    (gain : ∀ i w z, |r i (x w) - r i (x z)| ≤ L * dist (x w) (x z))
    (near : ∀ w i, |r i (x w) - sign (w i)| ≤ ε) :
    (1-ε)*(2^b-1) ≤ L := by
  have c := capacity x r 1 L ε (by norm_num) hL he size gain near
  rw [dim, pow_mul, mul_one] at c
  have p : 0 < 1-ε := by linarith
  have e := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp c
  have u : (2:ℝ)^b - 1 ≤ L/(1-ε) := by linarith
  rw [mul_comm]
  exact (le_div_iff₀ p).mp u

variable {m d : ℕ}
abbrev Grid (m d : ℕ) := Fin d → Fin (m+1)
def point (u : Grid m d) (i : Fin d) : ℝ := (2*(u i).val - (m:ℝ))/m

theorem unit (hm : 0 < m) (u : Grid m d) : ‖point u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : ((u i).val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (u i).isLt
  rw [point, Real.norm_eq_abs, abs_le, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u i).val]

theorem apart (hm : 0 < m) (u v : Grid m d) (ne : u ≠ v) :
    2 ≤ (m:ℝ) * dist (point u) (point v) := by
  obtain ⟨i, h⟩ := Function.ne_iff.mp ne
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [dist_eq_norm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (point u - point v) i) p.le)
  rw [Pi.sub_apply, point, point, Real.norm_eq_abs, div_sub_div_same,
      abs_div, abs_of_pos p, mul_div_cancel₀ _ p.ne']
  rcases lt_or_gt_of_ne (show (u i).val ≠ (v i).val from fun e => h (Fin.ext e)) with a|a
  · have b : ((u i).val:ℝ) + 1 ≤ (v i).val := by exact_mod_cast a
    exact le_trans (by linarith) (neg_le_abs _)
  · have b : ((v i).val:ℝ) + 1 ≤ (u i).val := by exact_mod_cast a
    exact le_trans (by linarith) (le_abs_self _)

theorem extendRead (hm : 0 < m) (ε : ℝ) (he : ε < 1) (f : Grid m d → Bool) :
    ∃ r : (Fin d → ℝ) → ℝ, (∀ u, r (point u) = (1-ε)*sign (f u)) ∧
      ∀ y z, |r y-r z| ≤ (1-ε)*m * dist y z := by
  classical
  have inj : Function.Injective (point (d := d) (m := m)) := by
    intro u v h
    by_contra ne
    have e := apart hm u v ne
    norm_num [h] at e
  let g := fun x : Fin d → ℝ => (1-ε)*sign (f (Function.invFun point x))
  have val (u : Grid m d) : g (point u) = (1-ε)*sign (f u) := by
    simp only [g, Function.leftInverse_invFun inj u]
  have p : 0 < 1-ε := by linarith
  let K : NNReal := ⟨(1-ε)*m, by positivity⟩
  have lip : LipschitzOnWith K g (Set.range (point (m := m) (d := d))) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [val, val, Real.dist_eq]
    change _ ≤ (1-ε)*m*dist (point u) (point v)
    by_cases e : u = v
    · simp [e]
    have b := mul_le_mul_of_nonneg_left (apart hm u v e) p.le
    rw [abs_le]
    cases a : f u <;> cases c : f v <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  obtain ⟨r, hr, eq⟩ := lip.extend_real
  refine ⟨r, fun u => (eq (Set.mem_range_self u)).symm.trans (val u), ?_⟩
  intro y z
  rw [← Real.dist_eq]
  exact hr.dist_le_mul y z

theorem attainable (b d : ℕ) (hb : 0 < b) (ε : ℝ) (he : ε < 1) (hn : 0 ≤ ε) :
    ∃ (x : Word (b*d) → Fin d → ℝ) (r : Fin (b*d) → (Fin d → ℝ) → ℝ),
      (∀ w, ‖x w‖ ≤ 1) ∧
      (∀ i y z, |r i y - r i z| ≤ (1-ε)*(2^b-1)*dist y z) ∧
      (∀ w i, |r i (x w) - sign (w i)| ≤ ε) := by
  let m := 2^b - 1
  have h : (1:ℕ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
  have hm : 0 < m := Nat.sub_pos_of_lt h
  have eq : m+1 = 2^b := Nat.sub_add_cancel h.le
  let e : Word (b*d) ≃ Grid m d := Fintype.equivOfCardEq (by
    simp [Word, Grid, eq, pow_mul])
  choose r val lip using fun i : Fin (b*d) => extendRead hm ε he
    (fun u : Grid m d => e.symm u i)
  refine ⟨fun w => point (e w), r, fun w => unit hm _, ?_, ?_⟩
  · have c : (m:ℝ) = 2^b - 1 := by
      unfold m
      rw [Nat.cast_sub h.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    intro i y z
    rw [← c]
    exact lip i y z
  · intro w i
    rw [val, Equiv.symm_apply_apply]
    rw [abs_le]
    cases w i <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

theorem tolerance [FiniteDimensional ℝ X] (x : Word n → X) (decode : X → Word n)
    (ρ : ℝ) (pos : 0 < ρ) (size : ∀ w, ‖x w‖ ≤ 1)
    (safe : ∀ w z, dist z (x w) < ρ → decode z = w) :
    (2:ℝ)^n ≤ (ρ⁻¹+1) ^ finrank ℝ X := by
  have sep (w v : Word n) (ne : w ≠ v) : 2 ≤ dist (ρ⁻¹ • x w) (ρ⁻¹ • x v) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm, inv_mul_eq_div, le_div_iff₀ pos]
    by_contra! h
    let z := midpoint ℝ (x w) (x v)
    have a : dist z (x w) < ρ := by
      unfold z
      norm_num [dist_midpoint_left, Real.norm_eq_abs]
      linarith
    have b : dist z (x v) < ρ := by
      unfold z
      norm_num [dist_midpoint_right, Real.norm_eq_abs]
      linarith
    exact ne ((safe w z a).symm.trans (safe v z b))
  have b := volume (fun w => ρ⁻¹ • x w) ρ⁻¹ (by positivity)
    (fun w => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)]
      exact mul_le_of_le_one_right (by positivity) (size w)) sep
  simpa [Word, Fintype.card_fun] using b

theorem gridSafe (hm : 0 < m) :
    ∃ decode : (Fin d → ℝ) → Grid m d,
      ∀ u z, dist z (point u) < (m:ℝ)⁻¹ → decode z = u := by
  classical
  let fits := fun (z : Fin d → ℝ) (u : Grid m d) => dist z (point u) < (m:ℝ)⁻¹
  refine ⟨fun z => if h : ∃ u, fits z u then h.choose else fun _ => 0, ?_⟩
  intro u z hu
  have e : ∃ v, fits z v := ⟨u, hu⟩
  simp only [dite_eq_left e]
  by_contra ne
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have h : dist z (point e.choose) < (m:ℝ)⁻¹ := e.choose_spec
  have b := apart hm _ _ ne
  have t := dist_triangle (point e.choose) z (point u)
  rw [dist_comm (point e.choose) z] at t
  rw [← one_div, lt_div_iff₀ p] at h hu
  nlinarith [mul_le_mul_of_nonneg_left t p.le]

theorem radius [FiniteDimensional ℝ X] (b : ℕ) (hd : 0 < d) (dim : finrank ℝ X = d)
    (x : Word (b*d) → X) (decode : X → Word (b*d))
    (ρ : ℝ) (pos : 0 < ρ) (size : ∀ w, ‖x w‖ ≤ 1)
    (safe : ∀ w z, dist z (x w) < ρ → decode z = w) :
    ρ * (2^b-1) ≤ 1 := by
  have c := tolerance x decode ρ pos size safe
  rw [dim, pow_mul] at c
  have e := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp c
  have a : (2:ℝ)^b - 1 ≤ 1/ρ := by rw [one_div]; linarith
  rw [mul_comm]
  exact (le_div_iff₀ pos).mp a

end
end DeepThought.FiniteReturn
