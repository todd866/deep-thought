import ObserverEntropy

noncomputable section
namespace DeepThought.ObserverArchive
open ObserverCube
open ObserverNoiseless (sample samplePos)
abbrev Stream := ℕ → Bool
def agrees (x y : Stream) (n : ℕ) := ∀ i < n, x i = y i
def finiteWord (x : Stream) := ∃ n, ∀ i ≥ n, x i = false

-- Adapted from 42-private 9331ed8, TaskArchive.dense_class.
-- Only finite extendibility is required, including inside the induction.
variable {R : Type}

theorem cylinder (f : Stream → R) (pool : Finset R) (u : Stream) (n : ℕ)
    (cover : ∀ x, finiteWord x → agrees x u n → f x ∈ pool) :
    ∃ r v m, ∀ y, agrees y v m → ∀ k : ℕ,
      ∃ x, finiteWord x ∧ f x = r ∧ agrees x y k := by
  classical
  induction pool using Finset.induction_on generalizing u n with
  | empty =>
    let x : Stream := fun i => if i < n then u i else false
    have a : finiteWord x := ⟨n,fun i hi => by simp [x,not_lt.mpr hi]⟩
    exact False.elim (by simpa using cover x a (fun i hi => by simp [x,hi]))
  | @insert a pool _ ih =>
    by_cases dense : ∀ y, agrees y u n → ∀ k : ℕ,
        ∃ x, finiteWord x ∧ f x = a ∧ agrees x y k
    · exact ⟨a,u,n,dense⟩
    push Not at dense
    obtain ⟨y,hy,k,hole⟩ := dense
    apply ih y (max n k)
    intro x fin hx
    have old : agrees x u n := fun i hi => (hx i (by omega)).trans (hy i hi)
    rcases Finset.mem_insert.mp (cover x fin old) with eq|mem
    · exact False.elim (hole x fin eq (fun i hi => hx i (by omega)))
    · exact mem

def encode (x : Stream) : Code := fun i =>
  ⟨if x i then 1 else 0, by split <;> norm_num⟩

def cutoff (x : Stream) (n : ℕ) : Stream := fun j => if j < n then x j else false

-- Threshold uses only earlier bits. A bit is read by comparing amplitudes.
def threshold (x : Stream) (n : ℕ) :=
  trace (encode (cutoff x n)) n + Real.sin (sample n)*(1/4:ℝ)^n/2

theorem readBit (x : Stream) (n : ℕ) :
    threshold x n < trace (encode x) n ↔ x n = true := by
  have h := contrast n (encode x) (encode (cutoff x n)) (by
    intro j hj; simp [encode,cutoff,hj])
  have p : 0 < Real.sin (sample n)*(1/4:ℝ)^n := mul_pos (samplePos n) (by positivity)
  unfold threshold trace
  rw [one_div, inv_pow] at p
  cases v : x n <;> simp [digit,encode,cutoff,v] at h ⊢ <;> linarith

theorem finiteSupport (x : Stream) (hx : finiteWord x) :
    ∃ n, ∀ i ≥ n, ∀ t : ℝ, term (encode x) t i = 0 := by
  obtain ⟨n,h⟩ := hx
  exact ⟨n,fun i hi t => by simp [term, digit, encode,h i hi]⟩

theorem causal (x y : Stream) (n : ℕ) (h : agrees x y n) :
    threshold x n = threshold y n := by
  have z : cutoff x n = cutoff y n := by
    funext i
    unfold cutoff
    split
    · exact h i (by assumption)
    · rfl
  unfold threshold
  rw [z]

theorem near (x y : Stream) (n : ℕ) (h : agrees x y n) (t : ℝ) :
    |signal (encode x) t - signal (encode y) t| ≤ (1/4:ℝ)^n * (8/3) := by
  unfold signal
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
  have p := ObserverEntropy.approximation (encode x) (encode y) n t 0
    (by intro i hi; simp [encode,h i hi])
  simpa using p

theorem localBlocks [Fintype R] (archive : (ℝ → ℝ) → R) :
    ∃ z : Stream, finiteWord z ∧ ∃ m : ℕ, ∀ n ≥ m, ∀ k : ℕ, ∀ b : Fin k → Bool,
      ∃ x : Stream, finiteWord x ∧ archive (signal (encode x)) = archive (signal (encode z)) ∧
        (∀ j < n, trace (encode x) j = trace (encode z) j) ∧
        (∀ t, |signal (encode x) t - signal (encode z) t| ≤ (1/4:ℝ)^n * (8/3)) ∧
        ∀ i : Fin k, (threshold x (n+i.val) < trace (encode x) (n+i.val) ↔ b i = true) := by
  classical
  let f := fun x => archive (signal (encode x))
  obtain ⟨r,v,m,h⟩ := cylinder f Finset.univ (fun _ => false) 0
    (fun x _ _ => Finset.mem_univ _)
  obtain ⟨z,hz,rz,az⟩ := h v (fun _ _ => rfl) m
  refine ⟨z,hz,m,?_⟩
  intro n hn k b
  let y : Stream := fun j => if j < n then z j else
    if e : j-n < k then b ⟨j-n,e⟩ else false
  obtain ⟨x,hx,rx,ax⟩ := h y (by
    intro i hi
    have a : i < n := by omega
    simpa [y,a] using az i hi) (n+k)
  have agree : agrees x z n := by
    intro i hi
    rw [ax i (by omega)]
    simp [y,hi]
  refine ⟨x,hx,rx.trans rz.symm,(finitePrefix _ _ n).mpr ?_,near x z n agree,?_⟩
  · intro i hi; simp [encode,agree i hi]
  · intro i
    rw [readBit,ax _ (by omega)]
    simp [y,i.isLt]

-- One common perturbed reading can stand in for every member of the block.
theorem masks (x z : Stream) (n : ℕ)
    (close : ∀ t, |signal (encode x) t - signal (encode z) t| ≤ (1/4:ℝ)^n * (8/3))
    (t h : ℝ) : ∃ drift : ℝ, |drift| ≤ (1/4:ℝ)^n * (8/3) ∧
      signal (encode x) t - (h+drift) = signal (encode z) t - h := by
  exact ⟨_, close t, by ring⟩

end DeepThought.ObserverArchive
