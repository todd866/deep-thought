import Mathlib
namespace DeepThought.PeriodLimit

/- A tower of adjacent observations. Its limit consists of coherent records. -/
variable {X : ℕ → Type} (drop : ∀ i, X (i+1) → X i)
def Limit := {x : ∀ i, X i // ∀ i, drop i (x (i+1)) = x i}

def lift {Y : Type} (f : ∀ i, Y → X i) (h : ∀ i y, drop i (f (i+1) y) = f i y) :
    Y → Limit drop := fun y => ⟨fun i => f i y,fun i => h i y⟩

theorem universal {Y : Type} (f : ∀ i, Y → X i) (h : ∀ i y, drop i (f (i+1) y) = f i y) :
    ∃! g : Y → Limit drop, ∀ i y, (g y).val i = f i y := by
  refine ⟨lift drop f h,fun _ _ => rfl,?_⟩
  intro g e
  funext y
  exact Subtype.ext (funext fun i => e i y)

variable (f : ∀ i, ℕ → X i) (h : ∀ i y, drop i (f (i+1) y) = f i y)

theorem periods (d : ℕ) : Function.Periodic (lift drop f h) d ↔
    ∀ i, Function.Periodic (f i) d := by
  constructor
  · exact fun a i y => congrArg (fun z : Limit drop => z.val i) (a y)
  exact fun a y => Subtype.ext (funext fun i => a i y)

theorem unbounded (p : ℕ → ℕ) (pos : ∀ i, 0 < p i)
    (least : ∀ i d, Function.Periodic (f i) d ↔ p i ∣ d) :
    (∀ b, ∃ i, b < p i) ↔ ¬ ∃ d, 0 < d ∧ Function.Periodic (lift drop f h) d := by
  constructor
  · rintro big ⟨d,hd,e⟩
    obtain ⟨i,hi⟩ := big d
    exact hi.not_ge (Nat.le_of_dvd hd ((least i d).mp ((periods drop f h d).mp e i)))
  intro no
  by_contra! bounded
  obtain ⟨b,bound⟩ := bounded
  exact no ⟨b.factorial,Nat.factorial_pos b,(periods drop f h _).mpr fun i =>
    (least i _).mpr (Nat.dvd_factorial (pos i) (bound i))⟩

def clock (i t : ℕ) : Fin (2^i) := ⟨t % 2^i,Nat.mod_lt _ (by positivity)⟩
def reduce (i : ℕ) (x : Fin (2^(i+1))) := clock i x.val

theorem coherent (i t : ℕ) : reduce i (clock (i+1) t) = clock i t := by
  apply Fin.ext
  exact Nat.mod_mod_of_dvd t (pow_dvd_pow 2 (Nat.le_succ i))

theorem finiteClock (i : ℕ) : Function.Periodic (clock i) (2^i) := by
  intro t
  apply Fin.ext
  exact Nat.add_mod_right t (2^i)

theorem noRepeat : Function.Injective (lift (X := fun i => Fin (2^i)) reduce clock coherent) := by
  intro x y eq
  let i := x+y
  have l := Nat.lt_two_pow_self (n := i)
  have a : x < 2^i := lt_of_le_of_lt (Nat.le_add_right _ _) l
  have b : y < 2^i := lt_of_le_of_lt (Nat.le_add_left _ _) l
  have q := congrArg (fun z : Limit (X := fun j => Fin (2^j)) reduce => (z.val i).val) eq
  change x % 2^i = y % 2^i at q
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at q

end DeepThought.PeriodLimit
