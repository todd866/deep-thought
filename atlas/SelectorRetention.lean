import SelectorStream
namespace DeepThought.SelectorRetention
open Finset DeepThought.SelectorReuse DeepThought.SelectorStream
open scoped Classical
noncomputable section
variable {C : Type} [Fintype C] (mem : List W → C)

def reach (n : ℕ) := univ.filter fun c => ∃ x : List W, x.length = n ∧ mem x = c

theorem member (x : List W) (n : ℕ) (h : x.length = n) : mem x ∈ reach mem n :=
  mem_filter.mpr ⟨mem_univ _, x,h,rfl⟩

/-- A fixed input that settles the answer must carry every prior state
forward if its update is injective. -/
theorem increment (n k : ℕ) (carry : C → C) (inj : Function.Injective carry)
    (update : ∀ x, mem (x ++ [0]) = carry (mem x))
    (live : Fin k → C) (unique : Function.Injective live)
    (inside : ∀ i, live i ∈ reach mem (n+1))
    (apart : ∀ i (x : List W), x.length = n → live i ≠ mem (x ++ [0])) :
    (reach mem n).card + k ≤ (reach mem (n+1)).card := by
  let A := (reach mem n).image carry
  let B := univ.image live
  have a : A ⊆ reach mem (n+1) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hz).2
    rw [← update]
    exact member mem _ _ (by simp [hx])
  have b : B ⊆ reach mem (n+1) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact inside i
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro y ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,e⟩ := mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hz).2
    exact apart i x hx ((update x).trans e).symm
  have e := card_le_card (union_subset a b)
  rw [card_union_of_disjoint d] at e
  simpa [A,B,card_image_of_injective _ inj,card_image_of_injective _ unique] using e

theorem histogram (d N : ℕ) (carry : C → C) (inj : Function.Injective carry)
    (update : ∀ x, mem (x ++ [0]) = carry (mem x))
    (many : ∀ n < N, ∃ live : Fin ((n+1+d).choose d) → C,
      Function.Injective live ∧ (∀ i, live i ∈ reach mem (n+1)) ∧
      (∀ i (x : List W), x.length = n → live i ≠ mem (x ++ [0]))) :
    (N+(d+1)).choose (d+1) ≤ (reach mem N).card := by
  induction N with
  | zero =>
    simp only [zero_add,Nat.choose_self]
    exact card_pos.mpr ⟨_,member mem [] 0 rfl⟩
  | succ n ih =>
    obtain ⟨live,u,v,w⟩ := many n (by omega)
    have e := increment mem n _ carry inj update live u v w
    specialize ih (fun i hi => many i (by omega))
    rw [show n+1+(d+1) = (n+1+d)+1 by omega,Nat.choose_succ_succ,
      show n+1+d = n+(d+1) by omega]
    rw [show n+1+d = n+(d+1) by omega] at e
    rw [add_comm]
    exact (Nat.add_le_add_right ih _).trans e

theorem settled (x y : List W) : SelectorReuse.choose (x ++ [0] ++ y) = true := by
  have pos (z : List W) : 0 < score A z := by
    induction z with
    | nil => decide
    | cons a z ih =>
      have p : ∀ i, 0 < A i := by decide
      exact Nat.mul_pos (p a) ih
  have e : score B (x ++ [0] ++ y) = 0 := by simp [score,show B 0 = 0 by rfl]
  unfold SelectorReuse.choose
  rw [e,decide_eq_true_eq]
  exact pos _

theorem bounded (N : ℕ) (carry : C → C) (inj : Function.Injective carry)
    (update : ∀ x, mem (x ++ [0]) = carry (mem x))
    (ok : ∀ n ≤ N, Enough n mem) :
    (N+2).choose 2 ≤ (reach mem N).card := by
  apply histogram mem 1 N carry inj update
  intro n hn
  rw [show (n+1+1).choose 1 = n+1+1 by simp]
  refine ⟨_,distinct (n+1) mem (ok _ hn),?_,?_⟩
  · intro i
    exact member mem _ _ (SelectorStream.length _ _ (by omega))
  intro i x hx eq
  have hi : i.val ≤ n+1 := by omega
  have h := ok (n+1) hn _ _ (SelectorStream.length _ _ hi) (by simp [hx]) eq
    (block (2*(n+1)) 0) (SelectorStream.length _ _ (by omega))
  rw [settled,rule _ _ _ hi (by omega),decide_eq_true_eq] at h
  obtain ⟨k,lo,_,test⟩ := threshold (n+1) (by omega)
  rw [test] at h
  omega

theorem machineBound (N : ℕ) (start : C) (step : C → W → C) (answer : C → Bool)
    (inj : Function.Injective (fun c => step c 0))
    (ok : ∀ xs : List W, xs.length ≤ 3*N →
      answer (xs.foldl step start) = SelectorReuse.choose xs) :
    (N+2).choose 2 ≤ Fintype.card C := by
  let f := fun xs : List W => xs.foldl step start
  have e : ∀ n ≤ N, Enough n f := by
    intro n hn x y lx ly eq z lz
    rw [← ok _ (by rw [List.length_append,lx,lz]; omega),
        ← ok _ (by rw [List.length_append,ly,lz]; omega),List.foldl_append,List.foldl_append]
    exact congrArg (fun c => answer (z.foldl step c)) eq
  exact (bounded f N _ inj (by intro xs; simp [f]) e).trans (card_le_univ _)
end
end DeepThought.SelectorRetention
