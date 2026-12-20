import Mathlib

namespace DeepThought.CyclicBroadcast
noncomputable section

/-- A periodic, ordered subsequence of legal labels. Consecutive gaps
are 1 modulo P, including the gap across the cut. -/
structure Chain (M P : ℤ) (ok : ℤ → Prop) where
  f : ℤ → ℤ
  inc : StrictMono f
  cycle : ∀ i t, f (i+(P-1)*t) = f i + M*t
  gaps : ∀ i j, ∃ t, f i - f j = i-j + P*t
  good : ∀ i, ok (f i)

variable {M P : ℤ} {ok : ℤ → Prop}

theorem cut (c : Chain M P ok) (m : 0 < M) (x : ℤ) :
    ∃ i, x ≤ c.f i ∧ c.f (i-1) < x := by
  let t := (x-c.f 0)/M
  have l := Int.emod_nonneg (x-c.f 0) m.ne'
  have u := Int.emod_lt_of_pos (x-c.f 0) m
  have a : (x-c.f 0)%M + M*t = x-c.f 0 := Int.emod_add_mul_ediv _ _
  have h : c.f (0+(P-1)*(t-1)) < x := by rw [c.cycle]; linarith
  have b : x ≤ c.f (0+(P-1)*(t+1)) := by rw [c.cycle]; linarith
  obtain ⟨i,r,s⟩ := Int.exists_least_of_bdd (P := fun j => x ≤ c.f j)
    ⟨_,fun j hj => (c.inc.lt_iff_lt.mp (lt_of_lt_of_le h hj)).le⟩ ⟨_,b⟩
  exact ⟨i,r,lt_of_not_ge (fun e => (by omega : ¬ i ≤ i-1) (s _ e))⟩

private def extendChain (p : 2 ≤ P) (m : 0 < M) (div : P ∣ M+1)
    (g : ℤ → ℤ) (lo : ℤ)
    (band : ∀ i, 0 ≤ i → i < P-1 → lo ≤ g i ∧ g i < lo+M)
    (inc : StrictMono g) (gap : ∀ i j, ∃ t, g i-g j = i-j+P*t)
    (leg : ∀ i, 0 ≤ i → i < P-1 → ∀ t, ok (g i+M*t)) :
    Chain M P ok := by
  let D := P-1
  have d : 0 < D := by unfold D; omega
  have B (i : ℤ) := band (i%D) (Int.emod_nonneg _ d.ne') (Int.emod_lt_of_pos _ d)
  refine ⟨fun i => g (i%D)+M*(i/D),?_,?_,?_,?_⟩
  · intro i j h
    dsimp only
    have I := Int.emod_add_mul_ediv i D
    have J := Int.emod_add_mul_ediv j D
    rcases (Int.ediv_le_ediv d h.le).eq_or_lt with e|e
    · rw [e] at I ⊢
      exact add_lt_add_left (inc (by linarith)) _
    · have w := mul_le_mul_of_nonneg_left (show i/D+1 ≤ j/D by omega) m.le
      linarith [B i,B j]
  · intro i t
    change g ((i+D*t)%D)+M*((i+D*t)/D) = _
    have q : (i+D*t)/D = i/D+t := by
      rw [Int.add_ediv_of_dvd_right (dvd_mul_right D t),Int.mul_ediv_cancel_left _ d.ne']
    have r : (i+D*t)%D = i%D := by
      have H := Int.emod_add_mul_ediv (i+D*t) D
      rw [q] at H
      linarith [Int.emod_add_mul_ediv i D]
    rw [r,q]
    ring
  · intro i j
    obtain ⟨a,h⟩ := gap (i%D) (j%D)
    obtain ⟨b,hb⟩ := div
    refine ⟨a+(b-1)*(i/D-j/D),?_⟩
    have I := Int.emod_add_mul_ediv i D
    have J := Int.emod_add_mul_ediv j D
    have e : D = P-1 := rfl
    linear_combination h + I - J + (i/D-j/D)*hb - (i/D-j/D)*e
  · intro i
    exact leg _ (Int.emod_nonneg _ d.ne') (Int.emod_lt_of_pos _ d) _

def fits (M b x : ℤ) := ∃ t : ℤ, 0 ≤ b-x-M*t ∧ 2*(b-x-M*t) < M-1

theorem fitsShift {b x : ℤ} (h : fits M b x) (s : ℤ) : fits M b (x+M*s) := by
  obtain ⟨t,l,u⟩ := h
  exact ⟨t-s,by linarith,by linarith⟩

/-- Pull a valid suffix back through doubling. From 2P−1 consecutive
points in one period, keep the first P−1 even points. -/
theorem halve (p : 2 ≤ P) (m : 0 < M) (div : P ∣ M+1)
    (odd : ∃ r : ℤ, M = 2*r+1) (per : ∀ x t, ok x → ok (x+M*t))
    (c : Chain M (2*P) ok) (b : ℤ) :
    Nonempty (Chain M P (fun x => fits M b x ∧ ok (2*x))) := by
  obtain ⟨r,R⟩ := odd
  let L := b-r+1
  obtain ⟨i,l,h⟩ := cut c m (2*L)
  have top : c.f (i-1+(2*P-1)*1) < 2*L+M := by rw [c.cycle]; linarith
  obtain ⟨a,A⟩ := c.gaps (i+1) i
  obtain ⟨j,jl,ju,v,hv⟩ : ∃ j : ℤ, i ≤ j ∧ j ≤ i+1 ∧ ∃ v : ℤ, c.f j = 2*v := by
    by_cases E : c.f i % 2 = 0
    · exact ⟨i,le_rfl,by omega,c.f i / 2,by omega⟩
    · exact ⟨i+1,by omega,le_rfl,c.f i / 2 + 1 + P*a,by
        have t : c.f i = 2*(c.f i / 2)+1 := by omega
        linarith⟩
  let g := fun k : ℤ => c.f (j+2*k) / 2
  have G (k : ℤ) : c.f (j+2*k) = 2*g k := by
    obtain ⟨t,e⟩ := c.gaps (j+2*k) j
    have B : c.f (j+2*k) = 2*(v+k+P*t) := by linarith
    unfold g
    omega
  have inc : StrictMono g := by
    intro k q lt
    have e := c.inc (show j+2*k < j+2*q by omega)
    linarith [G k,G q]
  have B (k : ℤ) (kl : 0 ≤ k) (ku : k < P-1) : L ≤ g k ∧ g k ≤ b := by
    have u := c.inc (show j+2*k < i-1+(2*P-1)*1 by omega)
    have t := c.inc.monotone (show i ≤ j+2*k by omega)
    have z := G k
    unfold L at *
    omega
  refine ⟨extendChain p m div g L ?_ inc ?_ ?_⟩
  · intro k kl ku
    have t := B k kl ku
    unfold L at *
    omega
  · intro k q
    obtain ⟨t,e⟩ := c.gaps (j+2*k) (j+2*q)
    exact ⟨t,by linarith [G k,G q]⟩
  · intro k kl ku t
    have w := B k kl ku
    have y : fits M b (g k) := by
      unfold L at w
      exact ⟨0,by linarith,by linarith⟩
    refine ⟨fitsShift y t,?_⟩
    rw [show 2*(g k+M*t) = c.f (j+2*k)+M*(2*t) by linarith [G k]]
    exact per _ _ (c.good _)

def legal {n : ℕ} (M : ℤ) (b : Fin n → ℤ) (x : ℤ) :=
  ∀ i, fits M (b i) (2^i.val*x)

theorem legalShift {n : ℕ} (b : Fin n → ℤ) (x t : ℤ) (h : legal M b x) :
    legal M b (x+M*t) := by
  intro i
  rw [show (2:ℤ)^i.val*(x+M*t) = 2^i.val*x+M*(2^i.val*t) by ring]
  exact fitsShift (h i) _

theorem build (n : ℕ) (b : Fin n → ℤ) (p : 2 ≤ P) (m : 0 < M)
    (e : M+1 = 2^n*P) : Nonempty (Chain M P (legal M b)) := by
  induction n generalizing P with
  | zero =>
    norm_num at e
    refine ⟨⟨id,strictMono_id,?_,?_,?_⟩⟩
    · intro i t; simp only [id]; rw [← e]; ring
    · intro i j; exact ⟨0,by simp⟩
    · intro i j; exact Fin.elim0 j
  | succ n ih =>
    rw [pow_succ] at e
    let tail := fun i : Fin n => b i.succ
    obtain ⟨c⟩ := ih tail (P := 2*P) (by omega) (by linarith)
    obtain ⟨d⟩ := halve p m ⟨2^n*2,by linarith⟩ ⟨2^n*P-1,by linarith⟩
      (legalShift tail) c (b 0)
    refine ⟨⟨d.f,d.inc,d.cycle,d.gaps,?_⟩⟩
    intro j i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using (d.good j).1
    · simp only [Fin.val_succ,pow_succ,mul_assoc]
      exact (d.good j).2 k

def count (n : ℕ) : ℕ := 2^(n+1)-1

theorem countEq (n : ℕ) : (count n : ℤ)+1 = 2^n*2 := by
  have h : 1 ≤ (2:ℕ)^(n+1) := by exact Nat.one_le_pow _ _ (by decide)
  unfold count
  rw [Nat.cast_sub h,pow_succ]
  push_cast
  ring

theorem countPos (n : ℕ) : 0 < (count n : ℤ) := by
  have h : (1:ℤ) ≤ 2^n := one_le_pow₀ (by norm_num)
  linarith [countEq n]

theorem commonLabel (n : ℕ) (b : Fin n → ℤ) :
    ∃ k : Fin (count n), legal (count n) b k.val := by
  obtain ⟨c⟩ := build n b (P := 2) le_rfl (countPos n) (countEq n)
  obtain ⟨j,l,h⟩ := cut c (countPos n) 0
  have u : c.f j < count n := by
    have t := c.cycle (j-1) 1
    norm_num at t
    omega
  refine ⟨⟨(c.f j).toNat,by omega⟩,?_⟩
  simpa [Int.toNat_of_nonneg l] using c.good j

def radius (n : ℕ) : ℝ := 1/(2*(count n : ℝ))
def bins {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℤ := ⌊(count n:ℝ)*v i/2⌋
def encode {n : ℕ} (v : Fin n → ℝ) := Classical.choose (commonLabel n (bins v))
def decode {n : ℕ} (i : Fin n) (z : ℝ) (k : Fin (count n)) : Bool :=
  decide (⌊z + radius n - 2*((2:ℤ)^i.val * k.val:ℤ)/(count n:ℝ)⌋ % 2 ≠ 0)

theorem radiusPos (n : ℕ) : 0 < radius n := by
  have h : 0 < (count n:ℝ) := by exact_mod_cast countPos n
  unfold radius
  positivity

theorem decodeWindow (n : ℕ) (v z : ℝ) (a : ℤ) (bit : Bool)
    (h : fits (count n) ⌊(count n:ℝ)*v/2⌋ a)
    (e : |z-(v + if bit then 1 else 0)| < radius n) :
    decide (⌊z+radius n-2*a/(count n:ℝ)⌋ % 2 ≠ 0) = bit := by
  let m : ℝ := count n
  have p : 0 < m := by unfold m; exact_mod_cast countPos n
  let b := ⌊m*v/2⌋
  have L : (b:ℝ) ≤ m*v/2 := Int.floor_le _
  have U : m*v/2 < (b:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨t,l,u⟩ := h
  have A : 0 ≤ (b:ℝ)-a-m*t := by unfold b m; exact_mod_cast l
  have lo : 2*(t:ℝ) ≤ v - 2*a/m := by
    rw [le_sub_comm,div_le_iff₀ p]
    linarith
  have R : v - 2*a/m < 2*(t:ℝ)+1-2*radius n := by
    have parity : ∃ j : ℤ, (count n:ℤ) = 2*j+1 :=
      ⟨2^n-1,by linarith [countEq n]⟩
    obtain ⟨j,J⟩ := parity
    have G : 2*(b-a-(count n:ℤ)*t) ≤ (count n:ℤ)-3 := by
      change 2*(b-a-(count n:ℤ)*t) < (count n:ℤ)-1 at u
      omega
    have g : 2*((b:ℝ)-a-m*t) ≤ m-3 := by unfold m; exact_mod_cast G
    have r : 2*radius n = 1/m := by unfold radius m; ring
    rw [r]
    field_simp
    linarith
  rw [abs_lt] at e
  have H : v - 2*a/(count n:ℝ) < 2*(t:ℝ)+1-2*radius n := R
  unfold m at lo
  cases bit
  · simp only [Bool.false_eq_true,ite_false] at e
    have f : ⌊z+radius n-2*a/(count n:ℝ)⌋ = 2*t := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [f]
    simp
  · simp only [ite_true] at e
    have f : ⌊z+radius n-2*a/(count n:ℝ)⌋ = 2*t+1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [f]
    simp

theorem broadcast (n : ℕ) (v : Fin n → ℝ) (i : Fin n) (z : ℝ) (b : Bool)
    (e : |z-(v i + if b then 1 else 0)| < radius n) :
    decode i z (encode v) = b :=
  decodeWindow n (v i) z _ b (Classical.choose_spec (commonLabel n (bins v)) i) e

/- Each site filters a set of candidate labels using only its own input.
No site needs to know the other offsets. -/
variable {n : ℕ}

def accepts (i : Fin n) (x : ℝ) (k : Fin (count n)) : Prop :=
  fits (count n) ⌊(count n:ℝ)*x/2⌋ ((2:ℤ)^i.val*k.val)

def filterSites (v : Fin n → ℝ) (path : List (Fin n)) : Finset (Fin (count n)) := by
  classical
  exact path.foldl (fun A i => A.filter (accepts i (v i))) Finset.univ

theorem survivor (v : Fin n → ℝ) (path : List (Fin n)) (k : Fin (count n)) :
    k ∈ filterSites v path ↔ ∀ i ∈ path, accepts i (v i) k := by
  classical
  induction path using List.reverseRecOn with
  | nil => simp [filterSites]
  | append_singleton xs i ih =>
    have e : filterSites v (xs ++ [i]) = (filterSites v xs).filter (accepts i (v i)) := by
      simp [filterSites]
    rw [e,Finset.mem_filter,ih]
    simp [or_imp,forall_and]

theorem neverEmpty (v : Fin n → ℝ) (path : List (Fin n)) :
    (filterSites v path).Nonempty := by
  obtain ⟨k,h⟩ := commonLabel n (bins v)
  exact ⟨k,(survivor v path k).mpr (fun i _ => h i)⟩

def chosen (v : Fin n → ℝ) (path : List (Fin n)) :=
  (filterSites v path).min' (neverEmpty v path)

theorem orderIndependent (v : Fin n → ℝ) (a b : List (Fin n))
    (visits : ∀ i, i ∈ a ↔ i ∈ b) : chosen v a = chosen v b := by
  have h : filterSites v a = filterSites v b := by
    ext k
    simp only [survivor,visits]
  unfold chosen
  simp only [h]

theorem localBroadcast (v : Fin n → ℝ) (path : List (Fin n))
    (i : Fin n) (visited : i ∈ path) (z : ℝ) (b : Bool)
    (e : |z-(v i + if b then 1 else 0)| < radius n) :
    decode i z (chosen v path) = b := by
  have m : chosen v path ∈ filterSites v path := Finset.min'_mem _ _
  exact decodeWindow n (v i) z _ b ((survivor v path _).mp m i visited) e

end
end DeepThought.CyclicBroadcast
