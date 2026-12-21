import ReuseEntropy
namespace DeepThought.TransitionErrors
open DeepThought.ReuseEntropy
noncomputable section
abbrev Tape (n : ℕ) := Fin n → Bool
variable {M : Type}
structure Reader (M : Type) where
  step : Bool → Equiv.Perm M
  guess : M → Bool → Bool

variable (r : Reader M)
-- Both tapes are newest first. b is the fixed terminal observation.
def run : (n : ℕ) → Bool → Tape n × M → Tape n × M
  | 0, _, z => z
  | n+1, b, (x,m) =>
    let a := x 0
    let old := run n a (Fin.tail x,m)
    let y := r.step a old.2
    (Fin.cons ((a ^^ b) ^^ r.guess y b) old.1,y)

theorem recover (n : ℕ) (b : Bool) : Function.Injective (run r n b) := by
  induction n generalizing b with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    rintro ⟨x,m⟩ ⟨y,k⟩ h
    simp only [run,Prod.mk.injEq] at h
    obtain ⟨e,f⟩ := h
    have a := congrFun e 0
    simp only [Fin.cons_zero,f] at a
    have same : x 0 = y 0 := by
      generalize r.guess _ b = g at a
      revert a
      cases x 0 <;> cases y 0 <;> cases b <;> cases g <;> decide
    rw [same] at f e
    have u := congrArg (Fin.tail (α := fun _ : Fin (n+1) => Bool)) e
    simp only [Fin.tail_cons] at u
    have v := ih (y 0) (Prod.ext u ((r.step (y 0)).injective f))
    have eq : m = k := congrArg Prod.snd v
    refine Prod.ext ?_ eq
    change x = y
    exact funext (Fin.cases same (fun i => congrFun (congrArg Prod.fst v) i))

variable [Fintype M]
def encode (n : ℕ) (b : Bool) : Equiv.Perm (Tape n × M) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (recover r n b))

def law (n : ℕ) (b : Bool) (p : M → ℝ) := output p (encode r n b).symm

theorem tradeoff [DecidableEq M] (n : ℕ) (b : Bool) (p : M → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    (∑ i, deficit (marginal (law r n b p) (block i))) +
      deficit (marginal (law r n b p) Prod.snd) ≤ deficit p := by
  classical
  exact budget p (encode r n b).symm hp one

theorem noGain (n : ℕ) (b : Bool) (p : M → ℝ) [DecidableEq M]
    (back : marginal (law r n b p) Prod.snd = p) (e : Tape n) (m : M) :
    law r n b p (e,m) = p m / 2^n := by
  simpa [law,Tape,Fintype.card_fun] using unchanged p (encode r n b).symm back (e,m)

theorem capacity (n : ℕ) (b : Bool) (m : M) (h : ∀ x : Tape n,
    (run r n b (x,m)).1 = fun _ => false) : 2^n ≤ Fintype.card M := by
  have inj : Function.Injective (fun x : Tape n => (run r n b (x,m)).2) := by
    intro x y e
    exact congrArg Prod.fst (recover r n b (Prod.ext ((h x).trans (h y).symm) e))
  simpa [Tape,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

def shift (k : ℕ) (a : Bool) : Equiv.Perm (Tape (k+1)) where
  toFun x := Fin.cons (x (Fin.last k) ^^ a) (Fin.init x)
  invFun y := Fin.snoc (Fin.tail y) (y 0 ^^ a)
  left_inv x := by simp
  right_inv y := by simp

def buffer (k : ℕ) : Reader (Tape (k+1)) :=
  ⟨shift k, fun m b => m 0 ^^ b⟩

theorem accurate (k n : ℕ) (h : n ≤ k+1) (b : Bool) (x : Tape n) :
    let z := run (buffer k) n b (x,fun _ => false)
    z.1 = (fun _ => false) ∧ ∀ i : Fin (k+1), n ≤ i.val → z.2 i = false := by
  induction n generalizing b with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,z⟩ := ih (by omega) (x 0) (Fin.tail x)
    have last := z (Fin.last k) (by simp; omega)
    simp only [run,buffer,shift,Equiv.coe_fn_mk,Fin.cons_zero] at e last ⊢
    constructor
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [last]
      · simp [e]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · intro hj
        rw [Fin.cons_succ]
        exact z j.castSucc (by simp at *; omega)

theorem attain (k : ℕ) (b : Bool) (x : Tape (k+1)) :
    (run (buffer k) (k+1) b (x,fun _ => false)).1 = (fun _ => false) ∧
      Fintype.card (Tape (k+1)) = 2^(k+1) :=
  ⟨(accurate k (k+1) le_rfl b x).1, by simp [Tape]⟩

omit [Fintype M] in
theorem packing (n : ℕ) (b : Bool) (S E : Finset (Tape n)) (A F : Finset M)
    (ok : ∀ x ∈ S, ∀ m ∈ A, (run r n b (x,m)).1 ∈ E ∧ (run r n b (x,m)).2 ∈ F) :
    S.card * A.card ≤ E.card * F.card := by
  classical
  have sub : (S ×ˢ A).image (run r n b) ⊆ E ×ˢ F := by
    intro y hy
    obtain ⟨⟨x,m⟩,h,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx,hm⟩ := Finset.mem_product.mp h
    exact Finset.mem_product.mpr (ok x hx m hm)
  simpa [Finset.card_image_of_injective _ (recover r n b)] using Finset.card_le_card sub

-- Specialise to a fixed hidden drive, where only two histories are possible
-- for each terminal bit. The joint sensor-memory state is itself reversible.
def live (d : Bool) : Equiv.Perm (Bool × M) where
  toFun z := (z.1 ^^ d, r.step z.1 z.2)
  invFun z := (z.1 ^^ d, (r.step (z.1 ^^ d)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def read (z : Bool × M) := r.guess z.2 z.1

theorem commonReturn (N : ℕ) :
    ∃ t > N, ∀ d : Bool, live r d ^ t = 1 := by
  let a := orderOf (live r false)
  let b := orderOf (live r true)
  have ha : 0 < a := orderOf_pos _
  have hb : 0 < b := orderOf_pos _
  refine ⟨a * b * (N+1),Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by positivity)),?_⟩
  intro d
  cases d
  · rw [pow_mul,pow_mul,show live r false ^ a = 1 from pow_orderOf_eq_one _,one_pow,one_pow]
  · rw [Nat.mul_comm a b,pow_mul,pow_mul,show live r true ^ b = 1 from pow_orderOf_eq_one _,one_pow,one_pow]

theorem recurringError (start : Bool × M) :
    ∃ d : Bool, ∀ N : ℕ, ∃ t > N, read r ((live r d ^ t) start) ≠ d := by
  refine ⟨!(read r start),fun N => ?_⟩
  obtain ⟨t,h,back⟩ := commonReturn r N
  refine ⟨t,h,?_⟩
  rw [back]
  change read r start ≠ !(read r start)
  cases read r start <;> decide
end
end DeepThought.TransitionErrors
