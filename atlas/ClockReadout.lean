import ClockCluster
namespace DeepThought.ClockReadout
open DeepThought.ClockStarts DeepThought.ClockCluster MeasureTheory
noncomputable section
variable {X : Type} (F : X → X) (C : X → ℕ) (N e : ℕ)

def clip (v : ℕ) := min (N-2*e) (v-e)
def ramp (j : ℕ) := min (N-2*e) (j-2*e)

theorem forced (x : X) (run : ∀ k < width e, F^[k] x ∈ good F C N e)
    (j : ℕ) (hj : j < length N e) :
    clip N e (C (F^[j] x)) = ramp N e j := by
  unfold length width at hj
  have age (k : ℕ) (hk : k ≤ 2*e) (a : k ≤ j) (b : j ≤ k+N) :
      C (F^[j] x) ≤ j-k+e ∧ j-k ≤ C (F^[j] x)+e := by
    have z := run k (by unfold width; omega) (j-k) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel a] at z
    exact z
  have u := age (min j (2*e)) (by omega) (by omega) (by omega)
  have l := age (j-N) (by omega) (by omega) (by omega)
  unfold clip ramp
  omega

def shift (i t : ℕ) := if i+t < length N e then i+t else i+t-length N e

theorem separate (h : width e < N) (i j : ℕ) (ij : i < j) (hj : j < length N e) :
    ∃ t < width e, ramp N e (shift N e i t) ≠ ramp N e (shift N e j t) := by
  unfold length width at hj
  unfold width at h
  by_cases low : j ≤ 2*e
  · refine ⟨2*e+1-j,by unfold width; omega,?_⟩
    unfold ramp shift length width
    split_ifs <;> omega
  by_cases high : N ≤ i
  · refine ⟨length N e-j,by unfold length width; omega,?_⟩
    unfold ramp shift length width
    split_ifs <;> omega
  refine ⟨0,by unfold width; omega,?_⟩
  unfold ramp shift length width
  split_ifs <;> omega

theorem uniquePhase (h : width e < N) (v : ℕ → ℕ) (i j : Fin (length N e))
    (a : ∀ t < width e, clip N e (v t) = ramp N e (shift N e i.val t))
    (b : ∀ t < width e, clip N e (v t) = ramp N e (shift N e j.val t)) : i = j := by
  ext
  rcases lt_trichotomy i.val j.val with l|l|l
  · obtain ⟨t,ht,d⟩ := separate N e h _ _ l j.isLt
    exact (d ((a t ht).symm.trans (b t ht))).elim
  · exact l
  · obtain ⟨t,ht,d⟩ := separate N e h _ _ l i.isLt
    exact (d ((b t ht).symm.trans (a t ht))).elim

def flat (x : ZMod (length N e)) := e + ramp N e x.val

theorem attains (h : width e < N) (x : ZMod (length N e)) :
    x ∈ good (rot N e) (flat N e) N e ↔ x.val < width e := by
  unfold width at h
  constructor
  · intro q
    have b := (q 0 (by omega)).1
    rw [Function.iterate_zero_apply] at b
    unfold flat ramp at b
    unfold width
    omega
  intro l i hi
  have : NeZero (length N e) := ⟨by unfold length width; omega⟩
  have eq : x + (i : ZMod (length N e)) = ((x.val + i : ℕ) : ZMod (length N e)) := by simp
  rw [ClockStarts.rotation,eq]
  unfold flat ramp
  have lt : x.val+i < length N e := (Nat.add_lt_add_of_lt_of_le l hi).trans_eq (Nat.add_comm _ _)
  rw [ZMod.val_natCast_of_lt lt]
  unfold width at l
  constructor <;> omega

theorem ambiguous (h : width e < N) :
    ∃ x y : ZMod (length N e), x ≠ y ∧ ∀ t < 2*e,
      flat N e ((rot N e)^[t] x) = flat N e ((rot N e)^[t] y) := by
  have : NeZero (length N e) := ⟨by unfold length width; omega⟩
  unfold width at h
  have val (i : ℕ) (hi : i ≤ 2*e) : flat N e (i : ZMod (length N e)) = e := by
    unfold flat ramp
    rw [ZMod.val_natCast_of_lt (show i < length N e by unfold length width; omega)]
    omega
  refine ⟨0,1,?_,?_⟩
  · have a := ZMod.val_natCast_of_lt (show 1 < length N e by unfold length width; omega)
    intro eq
    simp [← eq] at a
  intro t ht
  rw [ClockStarts.rotation,ClockStarts.rotation,zero_add,show (1 : ZMod (length N e)) + t = ((1+t : ℕ) : ZMod (length N e)) by simp,
    val t (by omega),val (1+t) (by omega)]

def Run (x : X) := ∀ k < width e, F^[k] x ∈ good F C N e

theorem windowMatch (x : X) (a : Run F C N e x) (b : Run F C N e (F^[length N e] x))
    (i : Fin (length N e)) (t : ℕ) (ht : t < width e) :
    clip N e (C (F^[t] (F^[i.val] x))) = ramp N e (shift N e i.val t) := by
  rw [← Function.iterate_add_apply,Nat.add_comm t]
  unfold shift
  split
  · exact forced F C N e x a _ (by assumption)
  · have u := i.isLt
    have z : i.val+t-length N e < length N e := by unfold length at *; omega
    have y := forced F C N e _ b _ z
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at y
    exact y

theorem decode (h : width e < N) (x : X) (a : Run F C N e x)
    (b : Run F C N e (F^[length N e] x)) (i : Fin (length N e)) :
    ∃! j : Fin (length N e), ∀ t < width e,
      clip N e (C (F^[t] (F^[i.val] x))) = ramp N e (shift N e j.val t) := by
  have m := windowMatch F C N e x a b i
  exact ⟨i,m,fun j hj => uniquePhase N e h (fun t => C (F^[t] (F^[i.val] x))) j i hj m⟩

theorem repeats [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : width e < N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e))
    (sat : length N e * μ.real (good F C N e) = width e) :
    ∀ᵐ x ∂μ, ∃ s : ℕ, ∀ m : ℕ, Run F C N e (F^[m*length N e+s] x) := by
  have all : ∀ᵐ x ∂μ, ∀ j : ℕ, hit F C N e (F^[j] x) =
      hit F C N e (F^[length N e] (F^[j] x)) := by
    apply ae_all_iff.mpr
    intro j
    exact (pres.iterate j).quasiMeasurePreserving.ae
      (ClockStarts.periodic F C N e h.le pres meas sat)
  filter_upwards [all,law F C N e h pres meas sat] with x same block
  have advance (i : ℕ) (a : F^[i] x ∈ good F C N e) :
      F^[length N e+i] x ∈ good F C N e := by
    rw [Function.iterate_add_apply]
    by_contra bad
    have z := same i
    simp [hit,a,bad] at z
  obtain ⟨t,p⟩ := block
  refine ⟨N+1+t,?_⟩
  intro m k hk
  rw [← Function.iterate_add_apply]
  induction m with
  | zero =>
    simp only [zero_mul,zero_add]
    by_cases z : k+N+1 = length N e
    · rw [show k+(N+1+t) = length N e+t by omega]
      exact advance t ((p 0 (by unfold length width;omega)).mpr (Or.inl rfl))
    rw [show k+(N+1+t) = k+N+1+t by omega,Function.iterate_add_apply]
    exact (p _ (by unfold length at *;omega)).mpr (Or.inr (by omega))
  | succ m =>
    rename_i ih
    rw [Nat.succ_mul,show k+(m*length N e+length N e+(N+1+t)) =
      length N e+(k+(m*length N e+(N+1+t))) by omega]
    exact advance _ ih
end
end DeepThought.ClockReadout
