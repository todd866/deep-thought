import Std
import ChainMemory
namespace DeepThought.ChainBoundary
open DeepThought.ParityChain DeepThought.ChainMemory

abbrev Bits (m : Nat) := Fin m → Bool
def record (m : Nat) (x : Row) : Bits m := fun i => trace x i.val
def assemble (m : Nat) (b : Bits m) (y : Row) : Row :=
  trace (fun t => if h : t < m then b ⟨t,h⟩ else trace y (t-m))

private theorem plus (m t : Nat) (x : Row) : run (m+t) x = run t (run m x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,run,ih,run]

theorem shift (m : Nat) (x : Row) (t : Nat) : trace (run m x) t = trace x (m+t) := by
  unfold trace
  rw [plus]

theorem recover (m : Nat) (x : Row) : assemble m (record m x) (run m x) = x := by
  have e : (fun t => if h : t < m then record m x ⟨t,h⟩ else trace (run m x) (t-m)) = trace x := by
    funext t
    split
    · rfl
    · rw [shift,Nat.add_sub_of_le (by omega)]
  unfold assemble
  rw [e,involution]

theorem realisePast (m : Nat) (b : Bits m) (y : Row) :
    record m (assemble m b y) = b ∧ run m (assemble m b y) = y := by
  constructor
  · funext i
    unfold record assemble
    rw [involution]
    simp [i.isLt]
  · have e : trace (run m (assemble m b y)) = trace y := by
      funext t
      rw [shift]
      unfold assemble
      rw [involution]
      simp [show ¬m+t < m by omega]
    exact (involution _).symm.trans ((congrArg trace e).trans (involution _))

theorem uniquePast (m : Nat) (b : Bits m) (y : Row) (x : Row) :
    record m x = b ∧ run m x = y ↔ x = assemble m b y := by
  constructor
  · rintro ⟨rfl,rfl⟩; exact (recover m x).symm
  · rintro rfl; exact realisePast m b y

-- No reversible extension can identify two different lost records.
theorem storage {A : Type} (m : Nat) (save : Row → A) (read : Row → A → Row)
    (exactly : ∀ x, read (run m x) (save x) = x) (y : Row) (b c : Bits m)
    (same : save (assemble m b y) = save (assemble m c y)) : b = c := by
  have a := exactly (assemble m b y)
  have d := exactly (assemble m c y)
  rw [(realisePast m b y).2,same] at a
  rw [(realisePast m c y).2] at d
  exact (realisePast m b y).1.symm.trans
    ((congrArg (record m) (a.symm.trans d)).trans (realisePast m c y).1)

def clip (n : Nat) (x : Row) : Row := fun i => if i < n then x i else false

theorem finite (n : Nat) (x : Row) : sized n (clip n x) := by
  intro i h; simp [clip,show ¬ i < n by omega]

theorem cone (n : Nat) (x : Row) (i t : Nat) (h : i+t < n) :
    run t (clip n x) i = run t x i := by
  apply locality
  intro j _ hj; simp [clip,show j < n by omega]

-- Any bounded spacetime rectangle has an exact periodic realisation.
theorem movie (x : Row) (width duration : Nat) :
    ∃ y, sized (width+duration) y ∧ run (2^(width+duration)) y = y ∧
      ∀ i < width, ∀ t ≤ duration, run t y i = run t x i := by
  refine ⟨clip _ x,finite _ _,cycle (Nat.le_of_lt Nat.lt_two_pow_self) (finite _ _),?_⟩
  intro i hi t ht
  exact cone _ _ _ _ (by omega)

def edge (n m : Nat) (y : Row) : Bits m := fun i => y (n-m+i.val)

private theorem cancelFinite (n m : Nat) (le : m ≤ n) (x y : Row)
    (hx : sized n x) (hy : sized n y) (e : run m x = run m y) : x = y := by
  have p : n < 2^n := Nat.lt_two_pow_self
  have a := congrArg (run (2^n-m)) e
  rw [← plus,← plus,Nat.add_sub_of_le (by omega : m ≤ 2^n),
      cycle (Nat.le_of_lt p) hx,cycle (Nat.le_of_lt p) hy] at a
  exact a

def boundary (n m : Nat) (y : Row) (b : Bits m) :=
  edge n m (run m (clip n (assemble m b y)))

theorem separate (n m : Nat) (le : m ≤ n) (y : Row) (b c : Bits m)
    (eq : boundary n m y b = boundary n m y c) : b = c := by
  have a : clip n (assemble m b y) = clip n (assemble m c y) := by
    apply cancelFinite n m le _ _ (finite _ _) (finite _ _)
    funext i
    by_cases lo : i+m < n
    · rw [cone _ _ _ _ lo,cone _ _ _ _ lo,(realisePast m b y).2,(realisePast m c y).2]
    by_cases hi : n ≤ i
    · rw [stays (finite n _) m i hi,stays (finite n _) m i hi]
    have z := congrFun eq ⟨i-(n-m),by omega⟩
    unfold boundary edge at z
    simp only [show n-m+(i-(n-m))=i by omega] at z
    exact z
  have r (x : Row) : record m (clip n x) = record m x := by
    funext i
    exact cone n x 0 i.val (by omega)
  have z := congrArg (record m) a
  rwa [r,r,(realisePast m b y).1,(realisePast m c y).1] at z

-- Every possible right edge can be realised without changing the
-- infinite successor. This supplies the inverse without counting.
theorem onto (n m : Nat) (le : m ≤ n) (y : Row) (v : Bits m) :
    ∃ b, boundary n m y b = v := by
  let z : Row := fun i => if h : i < n then
    if _hlo : i < n-m then y i else v ⟨i-(n-m),by omega⟩ else false
  have hz : sized n z := by intro i hi; simp [z,show ¬i<n by omega]
  have p : n < 2^n := Nat.lt_two_pow_self
  let u := run (2^n-m) z
  have hu : sized n u := stays hz _
  have a : run m u = z := by
    unfold u
    rw [← plus,Nat.sub_add_cancel (by omega : m ≤ 2^n),cycle (Nat.le_of_lt p) hz]
  let b := record m u
  let x := assemble m b y
  have agree : ∀ t < n, trace x t = trace u t := by
    intro t ht
    by_cases e : t < m
    · exact congrFun (realisePast m b y).1 ⟨t,e⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [← shift,← shift m u,a,show run m x = y from (realisePast m b y).2]
    apply locality
    intro i _ hi
    simp [z,show i < n by omega,show i < n-m by omega]
  have eq : clip n x = u := by
    funext i
    by_cases hi : i < n
    · simpa [clip,hi] using history n 0 (x:=x) (y:=u) agree i hi
    · simp [clip,hi,hu i (by omega)]
  refine ⟨b,?_⟩
  change edge n m (run m (clip n x)) = v
  rw [eq,a]
  funext i
  simp [edge,z,show n-m+i.val < n by omega,show ¬ n-m+i.val < n-m by omega]

theorem edgeCode (n m : Nat) (le : m ≤ n) (y : Row) (v : Bits m) :
    ∃ b, boundary n m y b = v ∧ ∀ c, boundary n m y c = v → c = b := by
  obtain ⟨b,h⟩ := onto n m le y v
  exact ⟨b,h,fun c hc => separate n m le y c b (hc.trans h.symm)⟩
end DeepThought.ChainBoundary
