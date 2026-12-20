import RingNoise
namespace DeepThought.RingSparse
open DeepThought.RingRelax DeepThought.RingDelay DeepThought.RingNoise DeepThought.RingPack
noncomputable section

/-- Exact samples through a finite horizon recover a triangular region. -/
theorem cone (x y g : Profile) (n : ℕ)
    (h : ∀ t ≤ n, ∃ z : ℤ, diff (phases x g t) (phases y g t) 0 = 2*z)
    (i t : ℕ) (ht : i+t ≤ n) :
    ∃ z : ℤ, diff (phases x g t) (phases y g t) i = 2*z := by
  induction i generalizing t with
  | zero => exact h t (by omega)
  | succ i ih =>
    obtain ⟨a,ha⟩ := ih t (by omega)
    obtain ⟨b,hb⟩ := ih (t+1) (by omega)
    rw [phases,phases,movement,edge] at hb
    refine ⟨2*b-a,?_⟩
    push_cast
    linarith

/-- Observational equality at the first site propagates to the right. -/
theorem oneSite (x y g : Profile)
    (h : ∀ t, ∃ z : ℤ, diff (phases x g t) (phases y g t) 0 = 2*z) :
    ∀ t, same (phases x g t) (phases y g t) := by
  intro t i
  exact cone x y g (i+t) (fun u _ => h u) i t le_rfl

def high (f : Profile) : Profile := fun i => (f i - f (i+1))/2
def encode (f : Profile) : ℕ → Profile
  | 0 => f
  | k+1 => high (encode f k)

theorem commute (f : Profile) (t : ℕ) : flow (high f) t = high (flow f t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flow,ih,flow]
    funext i
    simp only [step,high]
    ring

theorem decay (f : Profile) (b : ∀ i, |f i| ≤ 1) (k i : ℕ) :
    |flow (encode f k) k i| ≤ (1/2:ℝ)^k := by
  induction k generalizing i with
  | zero => simpa [flow,encode] using b i
  | succ k ih =>
    rw [flow,encode,commute,pow_succ]
    simp only [step,high,abs_le]
    constructor <;> linarith [abs_le.mp (ih i),abs_le.mp (ih (i+2))]

theorem amplitude (f : Profile) (b : ∀ i, |f i| ≤ 1) (k i : ℕ) :
    |encode f k i| ≤ 1 := by
  induction k generalizing i with
  | zero => exact b i
  | succ k ih =>
    rw [encode,high,abs_le]
    constructor <;> linarith [abs_le.mp (ih i),abs_le.mp (ih (i+1))]

theorem quiet {f : Profile} {N : ℕ} (h : ∀ i < N, f i = 0)
    (k t i : ℕ) (safe : i+t+k < N) : flow (encode f k) t i = 0 := by
  induction t generalizing i with
  | zero =>
    rw [flow]
    induction k generalizing i with
    | zero => exact h i (by omega)
    | succ k ih =>
      rw [encode,high,ih i (by omega),ih (i+1) (by omega)]
      norm_num
  | succ t ih =>
    rw [flow,step,ih i (by omega),ih (i+1) (by omega)]
    norm_num

theorem preserveBit (f : Profile) (k i : ℕ) (v : ℝ)
    (h : ∀ j ≤ k, f (i+j) = (-1)^j * v) : encode f k i = v := by
  induction k generalizing i v with
  | zero => simpa [encode] using h 0 le_rfl
  | succ k ih =>
    have l := ih i v (fun j hj => h j (by omega))
    have r := ih (i+1) (-v) (by
      intro j hj
      rw [show i+1+j=i+(j+1) by omega,h _ (by omega),pow_succ]
      ring)
    rw [encode,high,l,r]
    ring

def seed (N k : ℕ) (bits : ℕ → Bool) : Profile := fun i =>
  if i < N then 0 else
  (-1:ℝ)^((i-N)%(k+1)) * (if bits ((i-N)/(k+1)) then 1 else 0)

theorem seedBound (N k : ℕ) (bits : ℕ → Bool) (i : ℕ) :
    |seed N k bits i| ≤ 1 := by
  unfold seed
  split
  · norm_num
  · rw [abs_mul,abs_pow]
    split <;> norm_num

theorem readBit (N k : ℕ) (bits : ℕ → Bool) (j : ℕ) :
    encode (seed N k bits) k (N+j*(k+1)) = if bits j then 1 else 0 := by
  apply preserveBit
  intro u hu
  unfold seed
  rw [ite_eq_right (by omega : ¬ N+j*(k+1)+u < N),
    show N+j*(k+1)+u-N=u+j*(k+1) by omega,Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega),zero_add]

def signal (N k : ℕ) (bits : ℕ → Bool) := encode (seed N k bits) k

theorem late (N k : ℕ) (bits : ℕ → Bool) {t : ℕ} (after : k ≤ t) (i : ℕ) :
    |flow (signal N k bits) t i| ≤ (1/2:ℝ)^k := by
  induction t,after using Nat.le_induction generalizing i with
  | base => exact decay _ (seedBound N k bits) k i
  | succ t _ ih =>
    rw [flow,step,abs_le]
    constructor <;> linarith [abs_le.mp (ih i),abs_le.mp (ih (i+1))]

theorem early (sites : ℕ → Finset ℕ) (k : ℕ) :
    ∃ N : ℕ, ∀ bits t, t < k → ∀ i ∈ sites t, flow (signal N k bits) t i = 0 := by
  let L := (Finset.range k).sup (fun t => (sites t).sup id)
  refine ⟨L + 2*k + 1,fun bits t ht i hi => ?_⟩
  have le : i ≤ L := le_trans (Finset.le_sup (f := id) hi)
    (Finset.le_sup (f := fun u => (sites u).sup id) (Finset.mem_range.mpr ht))
  apply quiet (N := L+2*k+1) _ k t i (by omega)
  intro j hj
  simp [seed,hj]

def addSignal (x : Profile) (N k : ℕ) (bits : ℕ → Bool) : Profile :=
  fun i => x i + signal N k bits i

/-- The same reference trajectory fits all hidden streams. The early
    sensor positions may change at each step. Later even full coverage works. -/
theorem hidden (x g : Profile) (sites : ℕ → Finset ℕ) (k : ℕ)
    {r : ℝ} (small : (1/2:ℝ)^k < r) :
    ∃ N : ℕ, ∀ bits : ℕ → Bool,
      (∀ i, |addSignal x N k bits i - x i| ≤ 1) ∧
      (∀ j, addSignal x N k bits (N+j*(k+1)) - x (N+j*(k+1)) =
        if bits j then 1 else 0) ∧
      ∀ t i, i ∈ sites t ∨ k ≤ t →
        fits r (phases (addSignal x N k bits) g t i) (phases x g t i) := by
  obtain ⟨N,hN⟩ := early sites k
  refine ⟨N,fun bits => ⟨?_,?_,?_⟩⟩
  · intro i
    simpa [addSignal,signal] using amplitude _ (seedBound N k bits) k i
  · intro j
    simpa [addSignal,signal] using readBit N k bits j
  · intro t i hi
    have d : diff (addSignal x N k bits) x = signal N k bits := by
      funext a
      simp [diff,addSignal]
    refine ⟨0,?_⟩
    rw [Int.cast_zero,mul_zero,sub_zero]
    change |diff (phases (addSignal x N k bits) g t) (phases x g t) i| ≤ r
    rw [difference,d]
    by_cases h : k ≤ t
    · exact (late N k bits h i).trans small.le
    · rw [hN bits t (by omega) i (hi.resolve_right h),abs_zero]
      exact (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k).trans small.le

theorem arbitraryPrecision (x g : Profile) (sites : ℕ → Finset ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ k N : ℕ, ∀ bits : ℕ → Bool,
      (∀ i, |addSignal x N k bits i - x i| ≤ 1) ∧
      (∀ j, addSignal x N k bits (N+j*(k+1)) - x (N+j*(k+1)) =
        if bits j then 1 else 0) ∧
      ∀ t i, i ∈ sites t ∨ k ≤ t →
        fits r (phases (addSignal x N k bits) g t i) (phases x g t i) := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ) < 1)
  exact ⟨k,hidden x g sites k h⟩

/-- Finite messages also give finite support. -/
theorem finiteTail (N k L : ℕ) (bits : ℕ → Bool) (stop : ∀ j ≥ L, bits j = false)
    (i : ℕ) (hi : N + L*(k+1) ≤ i) : signal N k bits i = 0 := by
  have vanish (j : ℕ) (hj : N + L*(k+1) ≤ j) : seed N k bits j = 0 := by
    have z : L ≤ (j-N)/(k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    simp [seed,stop _ z]
  have tail (t j : ℕ) (hj : N + L*(k+1) ≤ j) : encode (seed N k bits) t j = 0 := by
    induction t generalizing j with
    | zero => exact vanish j hj
    | succ t ih =>
      rw [encode,high,ih j hj,ih (j+1) (by omega)]
      norm_num
  exact tail k i hi

theorem support (N k L : ℕ) (bits : ℕ → Bool) (stop : ∀ j ≥ L, bits j = false)
    (i : ℕ) (nz : signal N k bits i ≠ 0) :
    N ≤ i+k ∧ i < N + L*(k+1) := by
  constructor
  · by_contra! h
    apply nz
    exact quiet (f := seed N k bits) (N := N) (fun j hj => by simp [seed,hj]) k 0 i h
  · exact lt_of_not_ge (fun hi => nz (finiteTail N k L bits stop i hi))


end
end DeepThought.RingSparse
