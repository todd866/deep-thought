import QuarterInterpolate

namespace DeepThought.QuarterExact
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterSchedule
open DeepThought.QuarterPair DeepThought.QuarterSample DeepThought.QuarterInterpolate
open DeepThought.QuarterLift Real
noncomputable section
variable {r V d : ℝ} {N D : ℕ} {τ : ℕ → unitInterval}

def lengths (r V : ℝ) (τ : ℕ → unitInterval) (N i : ℕ) : ℝ :=
  if i < N then gap V (r^2) τ i / π else 0

def possible (hr : 0 < r) (small : r ≤ 1/2) (A : X (r^2))
    (V d : ℝ) (τ : ℕ → unitInterval) (N : ℕ) (Y : ℕ → M) (w : ℤ) :=
  ∃ (γ : Path A A) (B : ℝ → M), Trace γ N τ Y V (d*π) B ∧
    (turns (pow_pos hr 2) (by nlinarith) A (.of (.mk γ))).toAdd = w

def capacity (r V d : ℝ) (τ : ℕ → unitInterval) (N : ℕ) : ℤ :=
  let L := lengths r V τ N
  min ⌊reach d L N⌋ (2*⌊travelSum L N / 2⌋)

theorem truncation (r V d : ℝ) (τ : ℕ → unitInterval) (N : ℕ) :
    reach d (fun i => gap V (r^2) τ i / π) N = reach d (lengths r V τ N) N := by
  suffices ∀ n ≤ N, reach d (fun i => gap V (r^2) τ i / π) n =
      reach d (lengths r V τ N) n from this N le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [reach,reach,ih (by omega),show lengths r V τ N i = _ from ite_eq_left hn]

theorem bound {hr : 0 < r} {small : r ≤ 1/2} {A : X (r^2)} {Y : ℕ → M} {a b : ℤ}
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1)
    (pa : possible hr small A V d τ N Y a) (pb : possible hr small A V d τ N Y b) :
    b-a ≤ capacity r V d τ N := by
  obtain ⟨γ,B,h,rfl⟩ := pa
  obtain ⟨η,C,g,rfl⟩ := pb
  have p := samples (pow_pos hr 2) (by nlinarith : r^2 ≤ 1/4) hv γ h
  have q := samples (pow_pos hr 2) (by nlinarith : r^2 ≤ 1/4) hv η g
  apply le_min
  · have s := scheduleBound (pow_pos hr 2) (mul_nonneg hd pi_pos.le)
      (by linarith [mul_lt_mul_of_pos_right cap pi_pos]) q p
    rw [mul_div_cancel_right₀ _ pi_pos.ne',truncation] at s
    apply Int.le_floor.mpr
    rw [Int.cast_sub]
    exact s
  · have e : travelSum (lengths r V τ N) N / 2 =
        (∑ i ∈ Finset.range N, gap V (r^2) τ i) / (2*π) := by
      have f : travelSum (lengths r V τ N) N =
          ∑ i ∈ Finset.range N, gap V (r^2) τ i / π :=
        Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
      rw [f,← Finset.sum_div]
      ring
    rw [e]
    have x := (abs_le.mp (turnLimit p)).1
    have y := (abs_le.mp (turnLimit q)).2
    omega

theorem lengthsNonneg (hv : 0 ≤ V) (order : ∀ i < N, τ i < τ (i+1)) (i : ℕ) :
    0 ≤ lengths r V τ N i := by
  unfold lengths
  split
  · rename_i hi
    have h := sub_pos.mpr (show (τ i:ℝ) < τ (i+1) from order i hi)
    unfold gap
    positivity
  · exact le_rfl

theorem exactSpan (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1)
    (first : τ 0 = 0) (last : τ N = 1) (order : ∀ i < N, τ i < τ (i+1)) :
    (∃ (A : X (r^2)) (Y : ℕ → M) (a b : ℤ), b-a = D ∧
      ∀ w : ℤ, a ≤ w → w ≤ b → possible hr small A V d τ N Y w) ↔
      (D:ℤ) ≤ capacity r V d τ N := by
  constructor
  · rintro ⟨A,Y,a,b,e,h⟩
    have ab : a ≤ b := by omega
    rw [← e]
    exact bound hv hd cap (h a le_rfl ab) (h b ab le_rfl)
  · intro ok
    let L := lengths r V τ N
    have nn := lengthsNonneg (r := r) hv order
    have size (i : ℕ) (hi : i < N) : L i*π ≤ gap V (r^2) τ i := by
      simp [L,lengths,hi,pi_pos.ne']
    obtain ⟨p,q⟩ := le_min_iff.mp ok
    have h : (D:ℝ) ≤ reach d L N := by simpa using Int.le_floor.mp p
    obtain ⟨Y,a,b,e,f⟩ := commonRecord hr small first last order size hd cap nn h q
    exact ⟨state hr small 0,Y,a,b,e,f⟩

theorem maximalRecord (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1)
    (first : τ 0 = 0) (last : τ N = 1) (order : ∀ i < N, τ i < τ (i+1)) :
    ∃ (A : X (r^2)) (Y : ℕ → M) (a b : ℤ), b-a = capacity r V d τ N ∧
      ∀ w : ℤ, possible hr small A V d τ N Y w ↔ a ≤ w ∧ w ≤ b := by
  let L := lengths r V τ N
  have nn := lengthsNonneg (r := r) hv order
  have z : (0:ℤ) ≤ capacity r V d τ N := by
    apply le_min
    · apply Int.le_floor.mpr
      rw [Int.cast_zero]
      exact envelope (h := fun _ => 0) rfl (fun i _ => ⟨0,by simp [hd]⟩)
        (fun i _ => by simpa using nn i)
    · have p : 0 ≤ travelSum L N := Finset.sum_nonneg (fun i _ => nn i)
      exact mul_nonneg (by norm_num) (Int.floor_nonneg.mpr (by positivity))
  obtain ⟨A,Y,a,b,e,h⟩ := (exactSpan (D := (capacity r V d τ N).toNat)
    hr small hv hd cap first last order).mpr (Int.toNat_of_nonneg z).le
  rw [Int.toNat_of_nonneg z] at e
  have ab : a ≤ b := by omega
  refine ⟨A,Y,a,b,e,fun w => ⟨fun p => ?_,fun q => h w q.1 q.2⟩⟩
  have x := bound hv hd cap p (h b ab le_rfl)
  have y := bound hv hd cap (h a le_rfl ab) p
  omega

end
end DeepThought.QuarterExact
