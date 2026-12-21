import SlipSpacing
namespace DeepThought.SlipDrag
open SlipSpacing PhaseTravel Finset
noncomputable section
variable {a b : ℝ}

def site (a b : ℝ) (p : Motion) (i : ℕ) :=
  a * (Travel p i)^2 + b * (winding p i)^2

def low (a b : ℝ) := a/9+b
def pair (a b : ℝ) := 5*a/18+b/2

private theorem square (p : Motion) (i : ℕ) :
    1/9 ≤ Travel p i ^ 2 := by
  nlinarith [minimum p i,sq_abs (Travel p i)]

theorem local_bound (p : Motion) (i : ℕ) :
    4/3 ≤ 3 * Travel p i ^ 2 + winding p i ^ 2 ∧
    |winding p i| ≤ winding p i ^ 2 := by
  by_cases h : winding p i = 0
  · have e := sub_eq_zero.mp h
    rw [e,h,abs_zero]
    constructor <;> nlinarith [square p (i+1)]
  · obtain ⟨k,e⟩ := integer_turn p i
    have kn : k ≠ 0 := by intro z; apply h; rw [← e,z]; simp
    have g : (1:ℝ) ≤ |winding p i| := by rw [← e]; exact_mod_cast Int.one_le_abs kn
    constructor <;> nlinarith [square p i,sq_abs (winding p i)]

theorem independent (ha : 3*b ≤ a) (hb : 0 ≤ b) (p : Motion) (i : ℕ) :
    low a b ≤ site a b p i := by
  unfold low site
  linarith [mul_le_mul_of_nonneg_left (square p i) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left (local_bound p i).1 hb]

theorem collective (ha : 0 ≤ a) (hb : a ≤ 3*b) (p : Motion) (i : ℕ) :
    pair a b + (3*b-a)/2 * (|Travel p (i+1)| - |Travel p i|) ≤ site a b p i := by
  unfold pair site
  have l := (turns_bound p i).trans (mul_le_mul_of_nonneg_left
    (local_bound p i).2 (by norm_num : (0:ℝ) ≤ 2))
  linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (local_bound p i).1 ha]

theorem finite (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Motion) (n : ℕ) :
    n * min (low a b) (pair a b) + max (3*b-a) 0/2 * (|Travel p n| - |Travel p 0|) ≤
      ∑ i ∈ range n, site a b p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    rcases le_total (3*b) a with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)] at ih ⊢
      linarith [independent h hb p n,min_le_left (low a b) (pair a b)]
    · rw [max_eq_left (sub_nonneg.mpr h)] at ih ⊢
      linarith [collective ha h p n,min_le_right (low a b) (pair a b)]

def delta (p : Motion) (i : ℕ) (t : unitInterval) :=
  p.f i t - 2 * p.f (i+1) t

def step (a b : ℝ) (p : Motion) (i : ℕ) (s t : unitInterval) : ℝ :=
  (a * (p.f i t - p.f i s)^2 + b * (delta p i t - delta p i s)^2) /
    ((t:ℝ) - s)

/-- Every finite time partition of the unit interval must fit in E. -/
def Budget (a b : ℝ) (p : Motion) (n : ℕ) (E : ℝ) :=
  ∀ (m : ℕ) (t : ℕ → unitInterval), Monotone t → t 0 = 0 → t m = 1 →
    (∑ i ∈ range n, ∑ k ∈ range m, step a b p i (t k) (t (k+1))) ≤ E

theorem endpoints (p : Motion) (n : ℕ) {E : ℝ} (h : Budget a b p n E) :
    (∑ i ∈ range n, site a b p i) ≤ E := by
  let t : ℕ → unitInterval := fun i => if i = 0 then 0 else 1
  have mono : Monotone t := by
    intro i j le
    by_cases e : i = 0
    · simp [t,e]
    · simp [t,e,show j ≠ 0 by omega]
  have w := h 1 t mono rfl rfl
  simpa [t,step,delta,p.start,site,winding,Travel] using w


def turn (w : ℕ → Bool) (i : ℕ) : ℝ := if w i then -2 * offset i else offset i

private theorem triple (i : ℕ) : (↑(turn (fun _ => true) i) : HarmonicGrid.C) = ↑(offset i) := by
  simp only [turn,ite_true]
  induction i with
  | zero =>
    rw [← sub_eq_zero,← AddCircle.coe_sub]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨-1,by norm_num [offset,zsmul_eq_mul]⟩
  | succ i ih =>
    rw [offset,mul_neg,AddCircle.coe_neg,ih,AddCircle.coe_neg]

def drive (w : ℕ → Bool) : Motion where
  f i := ⟨fun t => t.val * turn w i,continuous_subtype_val.mul continuous_const⟩
  start i := by change (0:ℝ)*turn w i = 0; rw [zero_mul]
  finish i := by
    change (↑((1:ℝ)*turn w i) : HarmonicGrid.C) = _
    rw [one_mul]
    by_cases h : w i = true
    · simpa [turn,h] using triple i
    · simp [turn,h]

theorem encoded (w : ℕ → Bool) (i : ℕ) :
    site a b (drive w) i = low a b +
      (if w i then a/3-b else 0) + (if w i && w (i+1) then 4*b else 0) := by
  have val (j) : Travel (drive w) j = turn w j := by
    change (1:ℝ)*turn w j = _; rw [one_mul]
  have sq : offset i ^ 2 = 1/9 := by rw [← sq_abs,size]; norm_num
  unfold site winding low
  rw [val,val]
  unfold turn
  rw [offset]
  cases w i <;> cases w (i+1) <;> simp only [Bool.false_eq_true,↓reduceIte,
    Bool.and_false,Bool.and_true] <;> ring_nf <;> rw [sq] <;> ring

def Allowed (w : ℕ → Bool) := ∀ i, w i = true → w (i+1) = false


private theorem straight (r : ℕ → Bool) (i : ℕ) (s t : unitInterval) :
    step a b (drive r) i s t = ((t:ℝ)-s) * site a b (drive r) i := by
  have val (j) (u : unitInterval) : (drive r).f j u = (u:ℝ) * turn r j := rfl
  by_cases h : (t:ℝ) = s
  · have e : t = s := Subtype.ext h
    simp [e,step]
  · unfold step site delta winding Travel
    simp only [val,Set.Icc.coe_one,one_mul]
    rw [div_eq_iff (sub_ne_zero.mpr h)]
    ring

theorem linear_budget (r : ℕ → Bool) (n : ℕ) :
    Budget a b (drive r) n (∑ i ∈ range n, site a b (drive r) i) := by
  intro m t _ start finish
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp only [straight,← sum_mul]
  have tel : (∑ k ∈ range m, ((t (k+1):ℝ)-t k)) = 1 := by
    rw [sum_range_sub (fun k => (t k:ℝ)),start,finish]
    norm_num
  rw [tel,one_mul]

theorem critical (hb : 0 < b) (w : ℕ → Bool) :
    (∀ n, Budget (3*b) b (drive w) n (n * low (3*b) b)) ↔ Allowed w := by
  have form (i) : site (3*b) b (drive w) i =
      low (3*b) b + (if w i && w (i+1) then 4*b else 0) := by
    rw [encoded,show 3*b/3-b=0 by ring]; simp
  constructor
  · intro h i hi
    have u := endpoints _ _ (h (i+1))
    have l := finite (by positivity : 0 ≤ 3*b) hb.le (drive w) i
    rw [show pair (3*b) b = low (3*b) b by unfold pair low; ring,min_self,
      sub_self,max_self] at l
    rw [sum_range_succ,form,hi,Bool.true_and,Nat.cast_succ] at u
    cases e : w (i+1)
    · rfl
    · rw [e,ite_eq_left rfl] at u
      linarith
  · intro ok n
    have eq : (∑ i ∈ range n, site (3*b) b (drive w) i) = n * low (3*b) b := by
      have h (i) : site (3*b) b (drive w) i = low (3*b) b := by
        rw [form]
        cases e : w i
        · simp
        · simp [ok i e]
      simp [h]
    rw [← eq]
    exact linear_budget w n

def alternate (i : ℕ) : Bool := decide (i % 2 = 0)

theorem full_rate (n : ℕ) :
    Budget a b (drive (fun _ => false)) n (n * low a b) := by
  have h := linear_budget (a:=a) (b:=b) (fun _ => false) n
  simpa [encoded] using h

theorem paired_rate (n : ℕ) :
    Budget a b (drive alternate) (2*n) (↑(2*n:ℕ) * pair a b) := by
  have eq (k : ℕ) : (∑ i ∈ range (2*k), site a b (drive alternate) i) =
      ↑(2*k:ℕ) * pair a b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,encoded,encoded]
      have e : alternate (2*k) = true := by simp [alternate]
      have f : alternate (2*k+1) = false := by simp [alternate,Nat.add_mod]
      simp [e,f,low,pair]
      ring
  rw [← eq]
  exact linear_budget alternate _

theorem floor_rate (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Motion)
    (q : ℝ) (lt : q < min (low a b) (pair a b)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ E, Budget a b p n E → q*n < E := by
  let c := max (3*b-a) 0 / 2
  have pos := sub_pos.mpr lt
  obtain ⟨N,h⟩ := exists_nat_gt (c*|Travel p 0| / (min (low a b) (pair a b)-q))
  refine ⟨N,fun n hn E budget => ?_⟩
  have l := (div_lt_iff₀ pos).mp (h.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ n))
  have z : 0 ≤ c*|Travel p n| := mul_nonneg
    (div_nonneg (le_max_right _ _) (by norm_num)) (abs_nonneg _)
  unfold c at z l
  linarith [finite ha hb p n,endpoints p n budget]

def word (bits : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then bits (i/2) else false

theorem code (hb : 0 < b) (bits : ℕ → Bool) :
    (∀ n, Budget (3*b) b (drive (word bits)) n (n * low (3*b) b)) ∧
    (∀ i, winding (drive (word bits)) (2*i) = 0 ↔ bits i = true) ∧
    (∀ i, winding (drive (word bits)) (2*i+1) ≠ 0) := by
  have ok : Allowed (word bits) := by
    intro i hi
    unfold word at hi ⊢
    split at hi
    · rw [ite_eq_right (by omega)]
    · contradiction
  have readBit (i) : winding (drive (word bits)) i = 0 ↔ word bits i = true := by
    have val (j) : Travel (drive (word bits)) j = turn (word bits) j := by
      change (1:ℝ)*turn (word bits) j = _; rw [one_mul]
    have nz : offset i ≠ 0 := by
      intro e
      have s := size i
      rw [e,abs_zero] at s
      norm_num at s
    unfold winding
    rw [val,val]
    unfold turn
    rw [offset]
    cases e : word bits i
    · cases word bits (i+1) <;> simp <;> intro h <;> apply nz <;> linarith
    · simp [ok i e]
  refine ⟨(critical hb _).mpr ok,fun i => ?_,fun i => ?_⟩
  · rw [readBit]
    simp [word]
  · rw [Ne,readBit]
    simp [word,Nat.add_mod]

theorem recover (bits other : ℕ → Bool)
    (eq : ∀ i, winding (drive (word bits)) (2*i) = winding (drive (word other)) (2*i)) :
    bits = other := by
  funext i
  have h := (code (b:=1) (by norm_num) bits).2.1 i
  rw [eq,(code (b:=1) (by norm_num) other).2.1] at h
  exact Bool.eq_iff_iff.mpr h.symm

def mid : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

theorem snapshot (bits : ℕ → Bool) (i : ℕ) :
    ‖record (drive (word bits)) (2*i) mid‖ = if bits i then 0 else 1/2 := by
  have a : word bits (2*i) = bits i := by simp [word]
  have c : word bits (2*i+1) = false := by simp [word,Nat.add_mod]
  let r := (1:ℝ)/2 * turn (word bits) (2*i) - 2*(1/2 * turn (word bits) (2*i+1))
  have e : |r| = if bits i then 0 else 1/2 := by
    unfold r turn
    rw [a,c,offset]
    cases bits i
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [show (1:ℝ)/2 * offset (2*i) - 2*(1/2 * -offset (2*i)) =
        3/2*offset (2*i) by ring,abs_mul,size]
      norm_num
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [show (1:ℝ)/2 * (-2*offset (2*i)) - 2*(1/2 * -offset (2*i)) = 0 by ring,abs_zero]
  change ‖(↑r : HarmonicGrid.C)‖ = _
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,e]
  rw [e,abs_one]
  split <;> norm_num

end
end DeepThought.SlipDrag
