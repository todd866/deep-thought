import PrimeFolds
namespace DeepThought.ClockChain
open Function DeepThought.PrimeFolds
variable {I : Type} (r : ℕ → I → Fin 3)

def view (J : Set I) (n : ℕ) : J → Fin 3 := fun i => r n i.val

def closed (J : Set I) := ∃ f : (J → Fin 3) → (J → Fin 3),
  ∀ n, view r J (n+1) = f (view r J n)

theorem refinement (onto : Surjective r) (A B : Set I)
    (h : ∀ i j, view r A i = view r A j → view r B i = view r B j) :
    B ⊆ A := by
  classical
  intro x hx
  by_contra miss
  obtain ⟨i,hi⟩ := onto (fun _ => 0)
  obtain ⟨j,hj⟩ := onto (fun y => if y = x then 1 else 0)
  have same : view r A i = view r A j := by
    funext y
    have ne : y.val ≠ x := by intro e; exact miss (e ▸ y.property)
    simp [view,hi,hj,ne]
  have bad := congrFun (h i j same) ⟨x,hx⟩
  simp [view,hi,hj] at bad

theorem exponent {k : ℕ} (cyc : ∀ i j, Nat.ModEq (3^k) i j → r i = r j)
    {A : Set I} (a : closed r A) : ∃ m ≤ k, Exact (view r A) (3^m) := by
  have t : Between (view r A) 1 (3^k) := by
    refine ⟨a,?_,?_⟩
    · intro i j e
      funext x
      exact congrFun (cyc i j e) x.val
    · intro i j _
      unfold Nat.ModEq; omega
  obtain ⟨d,_,dv,e⟩ := classify _ (by positivity) t
  obtain ⟨m,h,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
  exact ⟨m,h,e⟩

theorem chain {k : ℕ} (onto : Surjective r)
    (cyc : ∀ i j, Nat.ModEq (3^k) i j → r i = r j)
    {A B : Set I} (a : closed r A) (b : closed r B) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨m,_,x⟩ := exponent r cyc a
  obtain ⟨n,_,y⟩ := exponent r cyc b
  rcases le_total m n with l|l
  · left
    exact refinement r onto B A fun i j h =>
      (x i j).mpr (((y i j).mp h).of_dvd (Nat.pow_dvd_pow 3 l))
  · right
    exact refinement r onto A B fun i j h =>
      (y i j).mpr (((x i j).mp h).of_dvd (Nat.pow_dvd_pow 3 l))

end DeepThought.ClockChain
