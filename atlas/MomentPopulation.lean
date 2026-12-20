import MomentDrift
noncomputable section
namespace DeepThought.MomentPopulation
open MomentDrift Finset

abbrev Row (N : ℕ) := Fin N → ℝ
variable {N : ℕ}

def avg (v : Row N) := (∑ i, v i) / N
def flat (N : ℕ) (x : ℝ) : Row N := fun _ => x

-- A common offset plus a residual vector with bounded squared norm.
def Noise (β B : ℝ) (e : Row N) :=
  ∃ b : ℝ, |b| ≤ β ∧ ∑ i, (e i - b)^2 ≤ B

theorem avgFlat (hn : 0 < N) (x : ℝ) : avg (flat N x) = x := by
  simp [avg,flat]; field_simp

theorem avgSub (v w : Row N) :
    avg (fun i => v i - w i) = avg v - avg w := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

theorem variance (hn : 0 < N) (v : Row N) (b : ℝ) :
    (∑ i, (v i - b)^2) = (∑ i, (v i - avg v)^2) + N*(avg v-b)^2 := by
  have h : ∑ i, v i = N*avg v := by unfold avg; field_simp
  have e (i : Fin N) : (v i - b)^2 = (v i - avg v)^2 +
      ((2*(avg v-b))*v i + (b^2-(avg v)^2)) := by ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [h]; ring

theorem project (hn : 0 < N) {β r : ℝ} (hr : 0 ≤ r) {e : Row N}
    (noise : Noise β (N*r^2) e) : |avg e| ≤ β+r := by
  obtain ⟨b,hb,h⟩ := noise
  rw [variance hn] at h
  have p : 0 ≤ ∑ i, (e i - avg e)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have q : (avg e-b)^2 ≤ r^2 :=
    (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < N)).mp (by linarith)
  have a := abs_le.mp hb
  rw [abs_le]; constructor <;> nlinarith

theorem liftFlat (N : ℕ) {β r x : ℝ} (hb : 0 ≤ β) (hr : 0 ≤ r) (hx : |x| ≤ β+r) :
    Noise β (N*r^2) (flat N x) := by
  let b := min β (max (-β) x)
  have u := abs_le.mp hx
  have h : |b| ≤ β ∧ |x-b| ≤ r := by
    unfold b
    rcases le_total x (-β) with a|a
    · rw [max_eq_left a,min_eq_right (by linarith),abs_le,abs_le]
      constructor <;> constructor <;> linarith
    rw [max_eq_right a]
    rcases le_total x β with d|d
    · rw [min_eq_right d,abs_le,abs_le]
      constructor <;> constructor <;> linarith
    rw [min_eq_left d,abs_le,abs_le]
    constructor <;> constructor <;> linarith
  refine ⟨b,h.1,?_⟩
  simp only [flat,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith [h.2,sq_abs (x-b),abs_nonneg (x-b)])
    (Nat.cast_nonneg N)

-- The deterministic coupling may evolve differences arbitrarily if it has
-- the correct mean and maps uniform populations to uniform populations.
structure Coupling (N : ℕ) where
  update : Row N → Row N
  meanLaw : ∀ v, avg (update v) = F (avg v)
  diagonal : ∀ x, update (flat N x) = flat N (F x)

def dynamics (hn : 0 < N) (factor : ℝ) : Coupling N where
  update v i := F (avg v) + factor * (v i - avg v)
  meanLaw v := by
    unfold avg
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  diagonal x := by
    funext i
    rw [avgFlat hn]
    simp [flat]

abbrev History (N : ℕ) := ℕ → Row N
def means (v : History N) := fun n => avg (v n)
def broadcast (N : ℕ) (u : ℕ → ℝ) : History N := fun n => flat N (u n)

def Admissible (C : Coupling N) (σ β B η : ℝ) (v y : History N) :=
  Allowed σ (means v) ∧
  (∀ n, Noise β B (fun i => v (n+1) i - C.update (v n) i)) ∧
  (∀ n i, |y n i - v n i| ≤ η)

def Full (C : Coupling N) (σ β B η : ℝ) :=
  ∃ D : History N → Prop, ∀ v y, Admissible C σ β B η v y →
    (D y ↔ 0 < avg (v 0))

def One (C : Coupling N) (σ β B η : ℝ) :=
  ∃ n : ℕ, ∀ v y, Admissible C σ β B η v y → (0 < avg (y n) ↔ 0 < avg (v 0))

theorem scalar (hn : 0 < N) (C : Coupling N) {σ β r η : ℝ} (hb : 0 ≤ β) (hr : 0 ≤ r)
    (full : Full C σ β (N*r^2) η) : Reliable σ (β+r) η := by
  obtain ⟨D,h⟩ := full
  refine ⟨fun y => D (broadcast N y),?_⟩
  intro u y start path obs
  have e : means (broadcast N u) = u := funext (fun n => avgFlat hn _)
  have a : Admissible C σ β (N*r^2) η (broadcast N u) (broadcast N y) := by
    refine ⟨by rwa [e],?_,fun n _ => obs n⟩
    intro n
    unfold broadcast
    rw [C.diagonal]
    exact liftFlat N hb hr (path n)
  simpa only [broadcast,avgFlat hn] using h _ _ a

theorem meanRead (hn : 0 < N) (C : Coupling N) {σ β r η : ℝ} (hr : 0 ≤ r)
    (d : Deadline σ (β+r) η) : One C σ β (N*r^2) η := by
  obtain ⟨k,h⟩ := d
  refine ⟨k,?_⟩
  rintro v y ⟨start,run,obs⟩
  apply h (means v) (means y) start
  · intro n
    have e := project hn hr (run n)
    rw [avgSub,C.meanLaw] at e
    exact e
  · intro n
    unfold means
    rw [← avgSub,avg,abs_div,abs_of_pos (by positivity : (0:ℝ)<N),
      div_le_iff₀ (by positivity : (0:ℝ)<N)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => obs n i)
    simpa [mul_comm] using e

theorem complete (hn : 0 < N) (C : Coupling N) {σ β r η : ℝ}
    (hs : 0 < σ) (hb : 0 ≤ β) (hr : 0 ≤ r) (he : η ≤ 1) :
    (Full C σ β (N*r^2) η ↔ η < σ ∨ β+r < min (gain σ) (gain η)) ∧
    (Full C σ β (N*r^2) η ↔ One C σ β (N*r^2) η) := by
  have a := criterion (ρ:=β+r) hs he
  have b := scalar hn C (σ:=σ) (η:=η) hb hr
  have c := meanRead hn C (σ:=σ) (η:=η) (β:=β) hr
  have d : One C σ β (N*r^2) η → Full C σ β (N*r^2) η := by
    rintro ⟨n,h⟩
    exact ⟨fun y => 0 < avg (y n),h⟩
  exact ⟨⟨a.1.mp ∘ b,d ∘ c ∘ a.2.mp ∘ a.1.mpr⟩,⟨c ∘ a.2.mp ∘ b,d⟩⟩

theorem populationSize (hn : 0 < N) (C : Coupling N) {σ β B η : ℝ}
    (hs : 0 < σ) (hb : 0 ≤ β) (hB : 0 ≤ B) (he : η ≤ 1) (hidden : σ ≤ η) :
    Full C σ β B η ↔ β < min (gain σ) (gain η) ∧
      B < N * (min (gain σ) (gain η) - β)^2 := by
  let r := Real.sqrt (B/N)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e : N*r^2 = B := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h := (complete hn C hs hb hr he).1
  rw [e,or_iff_right (not_lt.mpr hidden)] at h
  rw [h,← e,mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<N)]
  constructor
  · intro p
    exact ⟨by linarith,pow_lt_pow_left₀ (by linarith) hr (by decide)⟩
  rintro ⟨p,q⟩
  by_contra! h
  exact (not_le.mpr q) (pow_le_pow_left₀ (by linarith) (by linarith) 2)

theorem eleven (hn : 0 < N) (C : Coupling N) :
    Full C (1/10) (1/50) (1/25) (1/2) ↔ 11 ≤ N := by
  rw [populationSize hn C (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [gain,F,min_def]
  constructor
  · intro h
    by_contra! e
    have u : (N:ℝ) ≤ 10 := by exact_mod_cast (show N ≤ 10 by omega)
    linarith
  intro h
  have u : (11:ℝ) ≤ N := by exact_mod_cast h
  linarith

end DeepThought.MomentPopulation
