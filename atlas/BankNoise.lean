import SuffixNoise
noncomputable section
namespace DeepThought.BankNoise
open ScalarMemory SuffixNoise

/-- n independent additive disturbances, each of absolute value at most e. -/
def drift (e : ℝ) : ℕ → ℝ → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, drift e n y ∧ |x-y| ≤ e

theorem driftBound (e : ℝ) (n : ℕ) (x : ℝ) (h : drift e n x) :
    |x| ≤ n*e := by
  induction n generalizing x with
  | zero => change x = 0 at h; simp [h]
  | succ n ih =>
    obtain ⟨y,a,b⟩ := h
    have c := ih y a
    rw [abs_le] at b c ⊢
    push_cast
    constructor <;> linarith

theorem constant (e t : ℝ) (h : |t| ≤ e) (n : ℕ) : drift e n (n*t) := by
  induction n with
  | zero => change (0:ℕ) * t = 0; simp
  | succ n ih =>
    refine ⟨_,ih,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
    exact h

/-- i disturbances before the write and j+1 after, including the write tick. -/
def lane (i j : ℕ) (e : ℝ) : List Bool → ℝ → Prop
  | [], y => y = 0
  | b::w, y => ∃ x a c, lane i j e w x ∧ drift e i a ∧ drift e (j+1) c ∧
      y = write b (x+a) + c

def weight (i j : ℕ) : ℝ := i/3 + (j:ℝ) + 1

theorem reduce (i j : ℕ) (e : ℝ) (w : List Bool) (y : ℝ) :
    lane i j e w y ↔ reaches (weight i j * e) w y := by
  induction w generalizing y with
  | nil => rfl
  | cons b w ih =>
    constructor
    · rintro ⟨x,a,c,h,f,g,rfl⟩
      refine ⟨x,(ih x).mp h,?_⟩
      have u := driftBound _ _ _ f
      have v := driftBound _ _ _ g
      rw [abs_le] at u v ⊢
      rw [Nat.cast_succ] at v
      simp only [weight,write,Equiv.coe_fn_mk]
      constructor <;> linarith
    · rintro ⟨x,h,r⟩
      have p : 0 < weight i j := by unfold weight; positivity
      let t := (y - write b x) / weight i j
      have a : |t| ≤ e := by
        unfold t
        rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm e]
        exact r
      refine ⟨x,_,_,(ih x).mpr h,constant e t a i,constant e t a (j+1),?_⟩
      have v : weight i j * t = y - write b x := mul_div_cancel₀ _ p.ne'
      simp only [write,Equiv.coe_fn_mk,weight,Nat.cast_succ] at v ⊢
      linarith

/-- d+1 lanes, one write per tick. Sample at the end of a whole round. -/
def Protected (d k m : ℕ) (e : ℝ) :=
  ∀ i : Fin (d+1), ∀ u v : List Bool, ∀ y, u.length = k+m → v.length = k+m →
    lane i.val (d-i.val) e u y → lane i.val (d-i.val) e v y → u.take k = v.take k

theorem worst (d k m : ℕ) (e : ℝ) (he : 0 ≤ e) :
    Protected d (k+1) m e ↔ Safe (k+1) m (((d:ℝ)+1)*e) := by
  constructor
  · intro h u v y a b c f
    apply h 0 u v y a b
    · rw [reduce]; simpa [weight] using c
    · rw [reduce]; simpa [weight] using f
  · intro h i u v y a b c f
    rw [reduce] at c f
    have l : weight i.val (d-i.val) ≤ (d:ℝ)+1 := by
      unfold weight
      rw [Nat.cast_sub (by omega : i.val ≤ d)]
      linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    have p : 0 ≤ gain (k+1+m) := by
      unfold gain
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=k+1+m)]
    exact recover _ _ _ _ _ _ a b c f (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l he) (by positivity)) ((sharp _ _ _).mp h))

theorem depth (d k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∀ m, Protected d (k+1) m e) ↔ ((d:ℝ)+1)*e ≤ 1/3^(k+1+1) := by
  simp only [worst d k _ e he]
  exact uniform k _ (by positivity)

/-- This lane must retain the newest k+1 local writes at every finite horizon. -/
def Local (i j k : ℕ) (e : ℝ) :=
  ∀ m, ∀ u v : List Bool, ∀ y, u.length = k+1+m → v.length = k+1+m →
    lane i j e u y → lane i j e v y → u.take (k+1) = v.take (k+1)

theorem localDepth (i j k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    Local i j k e ↔ weight i j * e ≤ 1/3^(k+1+1) := by
  have p : 0 ≤ weight i j * e := by unfold weight; positivity
  simpa only [Local,reduce,Safe] using (uniform k _ p)

def age (i j k : ℕ) := k*(i+j+1)+j+1

theorem ageBound (i j k : ℕ) :
    (age i j k : ℝ) ≤ weight i j * 3^k := by
  have a : (0:ℝ) ≤ i := by positivity
  have b : (0:ℝ) ≤ j := by positivity
  cases k with
  | zero =>
    unfold age weight
    push_cast
    linarith
  | succ k =>
    induction k with
    | zero =>
      unfold age weight
      push_cast
      linarith
    | succ k ih =>
      have step : age i j (k+1+1) = age i j (k+1) + (i+j+1) := by
        unfold age
        rw [Nat.succ_mul]
        omega
      have p : i+j+1 ≤ age i j (k+1) := by
        unfold age
        rw [Nat.succ_mul]
        omega
      have q : ((i+j+1 : ℕ) : ℝ) ≤ age i j (k+1) := by exact_mod_cast p
      rw [step,Nat.cast_add,pow_succ (3:ℝ) (k+1)]
      linarith

/-- The age counts all global writes from the oldest requested bit through
the end of the round. A single round of this width is always sufficient
whenever any interleaving protects the required local suffix. -/
theorem flatten (i j k : ℕ) (e : ℝ) (he : 0 ≤ e) (h : Local i j k e) :
    ∀ m, Protected (age i j k - 1) 1 m e := by
  apply (depth _ 0 _ he).mpr
  have z : 1 ≤ age i j k := by unfold age; omega
  rw [Nat.cast_sub z,Nat.cast_one,sub_add_cancel]
  have l := (localDepth _ _ _ _ he).mp h
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 3^(k+1+1)),pow_succ,pow_succ] at l
  have p := mul_le_mul_of_nonneg_right (ageBound i j k) he
  norm_num
  linarith

/-- All local prefixes of newest-first words required by the last L ticks. -/
def Window (D L : ℕ) (e : ℝ) :=
  ∀ i j k, i+j+1 = D → age i j k ≤ L → Local i j k e

theorem optimum (L : ℕ) (p : 0 < L) (e : ℝ) (he : 0 ≤ e) :
    (∃ D, 0 < D ∧ Window D L e) ↔ (L:ℝ)*e ≤ 1/9 := by
  constructor
  · rintro ⟨D,d,h⟩
    let j := (L-1)%D
    let k := (L-1)/D
    let i := D-1-j
    have r : j < D := Nat.mod_lt _ d
    have a : i+j+1 = D := by unfold i; omega
    have b : age i j k = L := by
      unfold age
      rw [a,show k*D+j = L-1 from Nat.div_add_mod' (L-1) D]
      omega
    have z := flatten i j k e he (h i j k a b.le)
    rw [b] at z
    have u := (depth (L-1) 0 e he).mp z
    rw [Nat.cast_sub p,Nat.cast_one,sub_add_cancel] at u
    norm_num at u
    exact u
  · intro h
    refine ⟨L,p,?_⟩
    intro i j k a b
    have c : k = 0 := by
      unfold age at b
      rw [a] at b
      by_contra ne
      have := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero ne)
      omega
    subst k
    apply (localDepth i j 0 e he).mpr
    have l : weight i j ≤ (L:ℝ) := by
      rw [← a]
      unfold weight
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    norm_num
    exact (mul_le_mul_of_nonneg_right l he).trans h

end DeepThought.BankNoise
