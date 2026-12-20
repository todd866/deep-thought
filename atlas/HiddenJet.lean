import Mathlib
noncomputable section
namespace DeepThought.HiddenJet
open Polynomial
abbrev Poly := Polynomial ℝ

def mask (xs : List ℝ) : Poly :=
  (xs.map (fun x => X - C x)).prod

theorem factor {xs : List ℝ} {a : ℝ} (ha : a ∈ xs) : X - C a ∣ mask xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [show mask (x::xs) = (X-C x)*mask xs by simp [mask]]
    rcases List.mem_cons.mp ha with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem away {xs : List ℝ} {L : ℝ} (h : L ∉ xs) : (mask xs).eval L ≠ 0 := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [show mask (x::xs) = (X-C x)*mask xs by simp [mask]]
    simpa using mul_ne_zero (sub_ne_zero.mpr h.1) (ih h.2)

def jet : ℕ → Poly → Poly
  | 0, p => p
  | n+1, p => jet n (derivative p)

theorem drops (a : ℝ) (k : ℕ) (p : Poly) (h : (X-C a)^(k+1) ∣ p) :
    (X-C a)^k ∣ derivative p := by
  obtain ⟨q,rfl⟩ := h
  rw [derivative_mul,derivative_pow, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem vanish (a : ℝ) (i k : ℕ) (p : Poly) (lt : i < k) (h : (X-C a)^k ∣ p) :
    (jet i p).eval a = 0 := by
  induction i generalizing k p with
  | zero =>
    obtain ⟨q,rfl⟩ := h
    simp [jet,zero_pow (by omega : k ≠ 0)]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => exact ih k (derivative p) (by omega) (drops a k p h)

def hidden (xs : List ℝ) (k : ℕ) (L : ℝ) : Poly :=
  (X-C L) * ((mask xs)^k * C (((mask xs).eval L ^ k)⁻¹))

theorem sample (xs : List ℝ) (k : ℕ) (L a : ℝ) (ha : a ∈ xs)
    (i : ℕ) (lt : i < k) : (jet i (hidden xs k L)).eval a = 0 := by
  apply vanish a i k _ lt
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (factor ha) k) _) _

theorem target (xs : List ℝ) (k : ℕ) (L : ℝ) (free : L ∉ xs) :
    (hidden xs k L).eval L = 0 ∧ (derivative (hidden xs k L)).eval L = 1 := by
  have nz := pow_ne_zero k (away free)
  unfold hidden
  constructor
  · simp
  · rw [derivative_mul]
    simp [nz]

/-- Metric on the x,y graph after ignoring an independent flat coordinate z. -/
def metric (p : Poly) (x y u v : ℝ) :=
  u^2 + v^2 + (x*u+y*v)^2 + (y*(derivative p).eval x*u+p.eval x*v)^2

theorem equalSample (xs : List ℝ) (k : ℕ) (L a : ℝ) (ha : a ∈ xs) (hk : 2 ≤ k)
    (y u v : ℝ) : metric (hidden xs k L) a y u v = metric 0 a y u v := by
  have b : (hidden xs k L).eval a = 0 := sample xs k L a ha 0 (by omega)
  have d : (derivative (hidden xs k L)).eval a = 0 := sample xs k L a ha 1 (by omega)
  simp [metric,b,d]

theorem equalTarget (xs : List ℝ) (k : ℕ) (L : ℝ) (free : L ∉ xs)
    (u v : ℝ) : metric (hidden xs k L) L 0 u v = metric 0 L 0 u v := by
  simp [metric,(target xs k L free).1]


theorem actualDerivative (p : Poly) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) ((derivative p).eval x) x := by
  exact p.hasDerivAt x

/-- Squared length of the projected vertical basis vector of the paraboloid.
    At (L,0) the first tangent is (1,0,L,0) and the second is (0,1,0,0)
    whenever P(L)=0. The additional z direction is orthogonal throughout. -/
def projected (L : ℝ) :=
  (0-L/(1+L^2))^2 + (1-L/(1+L^2)*L)^2

theorem normalProjection (L : ℝ) :
    (0-L/(1+L^2)) + L*(1-L/(1+L^2)*L) = 0 ∧ projected L = 1/(1+L^2) := by
  have h : 0 < 1+L^2 := by positivity
  unfold projected
  constructor <;> field_simp <;> ring

/-- Gauss expression restricted to points (L,0) with P(L)=0. -/
def atRoot (p : Poly) (L : ℝ) (_root : p.eval L = 0) :=
  (projected L - ((derivative p).eval L)^2)/(1+L^2)

theorem opposite (xs : List ℝ) (k : ℕ) (L : ℝ) (free : L ∉ xs) (nz : L ≠ 0) :
    0 < atRoot 0 L (by simp) ∧
    atRoot (hidden xs k L) L (target xs k L free).1 < 0 := by
  have h : 0 < 1+L^2 := by positivity
  have a : 0 < L^2 := by positivity
  simp only [atRoot,(normalProjection L).2,(target xs k L free).2,
    derivative_zero,eval_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow]
  constructor
  · positivity
  · rw [div_lt_iff₀ h,zero_mul,sub_neg,div_lt_iff₀ h]
    linarith

theorem nearby (xs : List ℝ) (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (small : 0 < ε) :
    ∃ (p : Poly) (L : ℝ) (root : p.eval L = 0),
      0 < L ∧ L < ε ∧
      (∀ a ∈ xs, ∀ i < k, (jet i p).eval a = 0) ∧
      (∀ a ∈ xs, ∀ y u v, metric p a y u v = metric 0 a y u v) ∧
      (∀ u v, metric p L 0 u v = metric 0 L 0 u v) ∧
      0 < atRoot 0 L (by simp) ∧ atRoot p L root < 0 := by
  obtain ⟨L,hL,miss⟩ := (Set.Ioo_infinite small).exists_notMem_finset xs.toFinset
  have free : L ∉ xs := by simpa using miss
  exact ⟨hidden xs k L,L,(target xs k L free).1,hL.1,hL.2,
    fun a ha => sample xs k L a ha,
    fun a ha => equalSample xs k L a ha hk,
    equalTarget xs k L free,opposite xs k L free hL.1.ne'⟩


theorem scaleJet (p : Poly) (m : ℝ) (i : ℕ) :
    jet i (C m * p) = C m * jet i p := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => rw [jet,derivative_C_mul,ih,jet]

theorem deep (xs : List ℝ) (k : ℕ) (hk : 2 ≤ k) (ε M : ℝ)
    (small : 0 < ε) (size : 0 < M) :
    ∃ (p : Poly) (L : ℝ) (root : p.eval L = 0),
      0 < L ∧ L < ε ∧
      (∀ a ∈ xs, ∀ i < k, (jet i p).eval a = 0) ∧
      (∀ a ∈ xs, ∀ y u v, metric p a y u v = metric 0 a y u v) ∧
      (∀ u v, metric p L 0 u v = metric 0 L 0 u v) ∧
      0 < atRoot 0 L (by simp) ∧ atRoot p L root < -M := by
  obtain ⟨L,hL,miss⟩ := (Set.Ioo_infinite small).exists_notMem_finset xs.toFinset
  have free : L ∉ xs := by simpa using miss
  let m := Real.sqrt (2+M*(1+L^2))
  let p := C m * hidden xs k L
  have root : p.eval L = 0 := by simp [p,(target xs k L free).1]
  have zero (a : ℝ) (ha : a ∈ xs) (i : ℕ) (lt : i < k) : (jet i p).eval a = 0 := by
    unfold p
    rw [scaleJet,eval_mul,sample xs k L a ha i lt,mul_zero]
  refine ⟨p,L,root,hL.1,hL.2,zero,?_,?_,(opposite xs k L free hL.1.ne').1,?_⟩
  · intro a ha y u v
    have z : p.eval a = 0 := zero a ha 0 (by omega)
    have d : (derivative p).eval a = 0 := zero a ha 1 (by omega)
    simp [metric,z,d]
  · intro u v
    simp [metric,root]
  · have d : (derivative p).eval L = m := by
      simp [p,(target xs k L free).2]
    have sq : m^2 = 2+M*(1+L^2) := Real.sq_sqrt (by positivity)
    have pos : 0 < 1+L^2 := by positivity
    have b : 1/(1+L^2) ≤ 1 := (div_le_iff₀ pos).mpr (by nlinarith)
    rw [atRoot,d,sq,(normalProjection L).2,div_lt_iff₀ pos]
    linarith

end DeepThought.HiddenJet
