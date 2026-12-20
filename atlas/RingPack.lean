import RingBlind
namespace DeepThought.RingPack
open DeepThought.RingRelax DeepThought.RingDelay DeepThought.RingBlind
noncomputable section

/-- Arbitrary scalar readings modulo two half turns. Rotate the first
    reading to zero. A repeated bin or the last bin gives the close pair. -/
theorem circle {K : ℕ} (hk : 0 < K) (f : Fin (K+1) → ℝ) :
    ∃ i j, i ≠ j ∧ ∃ k : ℤ, |f i - f j - 2*k| ≤ 2/((K:ℝ)+1) := by
  let N : ℝ := (K:ℝ)+1
  have pos : 0 < N := by unfold N; positivity
  let u (i : Fin (K+1)) := (f i - f 0)/2
  let z (i : Fin (K+1)) := N * Int.fract (u i)
  have lo (i) : 0 ≤ z i := mul_nonneg pos.le (Int.fract_nonneg _)
  have hi (i) : z i < N := by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (u i)) pos
  let bin (i : Fin (K+1)) : Fin (K+1) :=
    ⟨⌊z i⌋₊, (Nat.floor_lt (lo i)).mpr (by simpa [N] using hi i)⟩
  have b (i) : ((bin i).val:ℝ) ≤ z i ∧ z i < (bin i).val + (1:ℝ) :=
    ⟨Nat.floor_le (lo i), Nat.lt_floor_add_one _⟩
  have near (i j : Fin (K+1)) (s : ℤ)
      (hs : |z i - z j - N*s| ≤ 1) :
      ∃ k : ℤ, |f i - f j - 2*k| ≤ 2/((K:ℝ)+1) := by
    refine ⟨⌊u i⌋ - ⌊u j⌋ + s,?_⟩
    rw [le_div_iff₀ pos,← abs_of_pos pos,← abs_mul]
    have e : (f i - f j - 2*((⌊u i⌋ - ⌊u j⌋ + s : ℤ):ℝ))*N =
        2*(z i-z j-N*s) := by
      unfold z Int.fract u
      push_cast
      ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  by_cases inj : Function.Injective bin
  · obtain ⟨i,bi⟩ := Finite.surjective_of_injective inj (Fin.last K)
    have last : (bin i).val = K := by rw [bi]; rfl
    have hz : z 0 = 0 := by simp [z,u]
    have bot := (b i).1
    rw [last] at bot
    have kp : (0:ℝ) < K := by exact_mod_cast hk
    refine ⟨i,0,fun eq => ?_,near i 0 1 ?_⟩
    · rw [eq,hz] at bot; linarith
    · rw [hz,Int.cast_one,abs_le]
      have top := hi i
      unfold N at top ⊢
      constructor <;> linarith
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,eq,ne⟩ := inj
    have a := b i
    rw [eq] at a
    refine ⟨i,j,ne,near i j 0 ?_⟩
    rw [Int.cast_zero,abs_le]
    constructor <;> linarith [b j]

/-- Competing states with an identical exact record and bounded discrepancy
    across the measured edge. A global relabelling of turns does not count. -/
def pair (m K : ℕ) (g x y : Profile) :=
  cyclic m (diff x y) ∧ (∀ n, traceEq x y g n) ∧
  |edge x y 0| ≤ 4*(K:ℝ) ∧ ¬ ∃ u : ℤ, ∀ i, diff x y i = 2*u

theorem family (j K : ℕ) (g : Profile) (a b : Fin (K+1)) (ne : a ≠ b) :
    pair (2*(j+1)) K g (alt a.val) (alt b.val) := by
  have cyc (q : ℤ) : cyclic (2*(j+1)) (alt q) := by
    intro i
    unfold alt
    rw [(evenLoss g j).1 i]
  have erase (q : ℤ) : adjust (alt q) g = adjust (fun _ => 0) g := by
    funext i
    simp only [adjust,RingRelax.residual,alt,stripeStep]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold diff
    rw [cyc _ i,cyc _ i]
  · rintro n (_|t) _ i
    · simp only [phases,diff,alt,stripe]
      split
      · exact ⟨(a.val:ℤ)-b.val,by push_cast; ring⟩
      · exact ⟨(b.val:ℤ)-a.val,by push_cast; ring⟩
    · rw [restart,restart,erase,erase]
      exact ⟨0,by simp [diff]⟩
  · have ha : (a.val:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    have hb : (b.val:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ b.isLt
    norm_num [edge,diff,alt,stripe,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val,Nat.cast_nonneg (α := ℝ) b.val]
  · rintro ⟨u,hu⟩
    have e := (hu 0).trans (hu 1).symm
    norm_num [diff,alt,stripe] at e
    apply ne
    apply Fin.ext
    have t : (a.val:ℝ) = b.val := by linarith
    exact_mod_cast t

theorem ceiling (j : ℕ) {K : ℕ} (hk : 0 < K) (g : Profile) (read : Profile → ℝ) :
    ∃ x y, pair (2*(j+1)) K g x y ∧
      ∃ k : ℤ, |read x - read y - 2*k| ≤ 2/((K:ℝ)+1) := by
  obtain ⟨a,b,ne,h⟩ := circle hk (fun i => read (alt i.val))
  exact ⟨_,_,family j K g a b ne,h⟩

def best (K : ℕ) (x : Profile) := probe x (1/(2*((K:ℝ)+1)))

theorem attain {m K : ℕ} (hm : 0 < m) {g x y : Profile}
    (h : pair m K g x y) (k : ℤ) :
    2/((K:ℝ)+1) ≤ |best K x - best K y - 2*k| := by
  by_contra! lt
  exact h.2.2.2 (boundedProbe hm h.1 g h.2.1 K h.2.2.1 ⟨k,lt⟩)

def fits (r v z : ℝ) := ∃ i : ℤ, |v - z - 2*i| ≤ r

theorem collision (j : ℕ) {K : ℕ} (hk : 0 < K) (g : Profile) (read : Profile → ℝ) :
    ∃ x y, pair (2*(j+1)) K g x y ∧ ∃ z,
      fits (1/((K:ℝ)+1)) (read x) z ∧ fits (1/((K:ℝ)+1)) (read y) z := by
  obtain ⟨x,y,h,k,le⟩ := ceiling j hk g read
  rw [abs_le] at le
  refine ⟨x,y,h,(read x + read y - 2*k)/2,⟨k,?_⟩,0,?_⟩
  all_goals
    rw [abs_le]
    push_cast
    constructor <;> linarith [show 2/((K:ℝ)+1) = 2*(1/((K:ℝ)+1)) by ring]

theorem separate {m K : ℕ} (hm : 0 < m) {g x y : Profile} (h : pair m K g x y)
    {r : ℝ} (small : r < 1/((K:ℝ)+1)) (z : ℝ) :
    ¬ (fits r (best K x) z ∧ fits r (best K y) z) := by
  rintro ⟨⟨a,ha⟩,b,hb⟩
  have le := attain hm h (a-b)
  rw [Int.cast_sub] at le
  rw [abs_le] at ha hb
  apply le.not_gt
  rw [abs_lt]
  constructor <;> linarith [show 2/((K:ℝ)+1) = 2*(1/((K:ℝ)+1)) by ring]

def finitePair (m K : ℕ) (g x y : Profile) :=
  cyclic m (diff x y) ∧ (∃ c, ∀ i, |offset x y c i| ≤ 2*(K:ℝ)) ∧
  traceEq x y g (m*K^2+1) ∧ ¬ ∃ u : ℤ, ∀ i, diff x y i = 2*u

theorem sufficient {m K : ℕ} (hm : 0 < m) {g x y : Profile}
    (h : finitePair m K g x y) : pair m K g x y := by
  obtain ⟨cyc,⟨c,b⟩,obs,ne⟩ := h
  have le : energy m (offset x y c) ≤ (m:ℝ) * (2*(K:ℝ))^2 := by
    unfold energy total
    have t := Finset.sum_le_sum (s := Finset.range m)
      (f := fun i => (offset x y c i)^2) (g := fun _ => (2*(K:ℝ))^2)
      (fun i _ => by nlinarith [b i,sq_abs (offset x y c i),abs_nonneg (offset x y c i)])
    simpa using t
  have lt : energy m (offset x y c) < 4*((m*K^2+1 : ℕ):ℝ) := by
    push_cast
    linarith
  refine ⟨cyc,cutoff hm cyc g c _ lt obs,?_,ne⟩
  have a := abs_le.mp (b 0)
  have d := abs_le.mp (b 1)
  unfold offset at a d
  rw [edge,abs_le]
  constructor <;> linarith

theorem finiteFamily (j K : ℕ) (g : Profile) (a b : Fin (K+1)) (ne : a ≠ b) :
    finitePair (2*(j+1)) K g (alt a.val) (alt b.val) := by
  obtain ⟨cyc,all,_,different⟩ := family j K g a b ne
  refine ⟨cyc,⟨0,fun i => ?_⟩,all _,different⟩
  have ha : (a.val:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have hb : (b.val:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  simp only [offset,diff,alt,stripe,abs_le]
  push_cast
  split <;> constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) a.val,Nat.cast_nonneg (α := ℝ) b.val]

/-- The boundary is exclusive, even for arbitrary nonlinear circular readouts. -/
theorem optimal (j : ℕ) {K : ℕ} (hk : 0 < K) (g : Profile) (r : ℝ) :
    (∃ read : Profile → ℝ, ∀ x y, finitePair (2*(j+1)) K g x y →
      ∀ z, ¬ (fits r (read x) z ∧ fits r (read y) z)) ↔ r < 1/((K:ℝ)+1) := by
  constructor
  · rintro ⟨read,ok⟩
    by_contra! big
    obtain ⟨a,b,ne,k,le⟩ := circle hk (fun i => read (alt i.val))
    rw [abs_le] at le
    apply ok _ _ (finiteFamily j K g a b ne)
      ((read (alt a.val) + read (alt b.val) - 2*k)/2)
    refine ⟨⟨k,?_⟩,0,?_⟩
    all_goals
      rw [abs_le]
      push_cast
      constructor <;> linarith [show 2/((K:ℝ)+1) = 2*(1/((K:ℝ)+1)) by ring]
  · intro small
    exact ⟨best K,fun _ _ h => separate (by positivity) (sufficient (by positivity) h) small⟩

end
end DeepThought.RingPack
