import PeakCapacity
namespace DeepThought.PeakStarts
open DeepThought.PeakMemory DeepThought.PeakCapacity

variable {S : Type} [DecidableEq S] (u d : S → S) (A : Set S)

def top (n : ℕ) : Set S := {x | ∃ s ∈ A, x ∈ (reach u d s n).1}
def dip (n : ℕ) : Set S := {x | ∃ s ∈ A, x ∈ (reach u d s n).2}

theorem next_top (n : ℕ) :
    top u d A (n+1) = u '' (top u d A n ∪ dip u d A n) := by
  ext x
  simp only [top,dip,Set.mem_ofPred_eq,reach,Finset.mem_image,Finset.mem_union,
    Set.mem_image,Set.mem_union]
  grind

theorem next_dip (n : ℕ) : dip u d A (n+1) = d '' top u d A n := by
  ext x
  simp only [top,dip,Set.mem_ofPred_eq,reach,Finset.mem_image,Set.mem_image]
  grind

variable {u d A} {p : S → Bool} {N : ℕ}

theorem across (h : ∀ s ∈ A, Exact u d s p N) {n : ℕ} (hn : n ≤ N) :
    Disjoint (top u d A n) (dip u d A n) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,a,b⟩ ⟨t,c,e⟩
  have f := (h s a n hn).1 x b
  rw [(h t c n hn).2 x e] at f
  contradiction

-- Only invariance and disjoint additivity on the indicated sets are needed.
theorem mass {R : Type} [Semiring R] (m : Set S → R)
    (h : ∀ s ∈ A, Exact u d s p N)
    (zero : m ∅ = 0)
    (plus : ∀ n < N, m (u '' (top u d A n ∪ dip u d A n)) =
      m (top u d A n ∪ dip u d A n))
    (minus : ∀ n < N, m (d '' top u d A n) = m (top u d A n))
    (add : ∀ n ≤ N, Disjoint (top u d A n) (dip u d A n) →
      m (top u d A n ∪ dip u d A n) = m (top u d A n) + m (dip u d A n)) :
    m (top u d A N ∪ dip u d A N) = (Nat.fib (N+2) : R) * m A := by
  have pair (n : ℕ) (hn : n ≤ N) :
      m (top u d A n) = (Nat.fib (n+1) : R) * m A ∧
      m (dip u d A n) = (Nat.fib n : R) * m A := by
    induction n with
    | zero =>
      have t : top u d A 0 = A := by ext; simp [top,reach]
      have b : dip u d A 0 = ∅ := by ext; simp [dip,reach]
      simp [t,b,zero]
    | succ n ih =>
      obtain ⟨t,b⟩ := ih (by omega)
      constructor
      · rw [next_top,plus n hn,add n (by omega) (across h (by omega)),t,b,
          Nat.fib_add_two,Nat.cast_add,add_mul,add_comm]
      · rw [next_dip,minus n hn,t]
  obtain ⟨t,b⟩ := pair N le_rfl
  rw [add N le_rfl (across h le_rfl),t,b,Nat.fib_add_two,Nat.cast_add,add_mul,add_comm]

theorem packing [Fintype S] (h : ∀ s ∈ A, Exact u d s p N)
    (hu : Function.Injective u) (hd : Function.Injective d) :
    Nat.fib (N+2) * A.ncard ≤ Fintype.card S := by
  have e := mass (R := ℕ) Set.ncard h (Set.ncard_empty S)
    (fun _ _ => Set.ncard_image_of_injective _ hu)
    (fun _ _ => Set.ncard_image_of_injective _ hd)
    (fun _ _ h' => Set.ncard_union_eq h')
  simp only [Nat.cast_id] at e
  rw [← e]
  simpa using Set.ncard_le_ncard (Set.subset_univ (top u d A N ∪ dip u d A N))

theorem sharp (N : ℕ) : ∃ (T : Finset ℕ) (U D : Equiv.Perm ↥T) (q : ↥T → Bool),
    T.card = Nat.fib (N+2) ∧ {s | Exact U D s q N}.ncard = 1 := by
  obtain ⟨T,sz,U,D,x,q,h⟩ := attained N
  let B : Set ↥T := {s | Exact U D s q N}
  have k := packing (A := B) (N := N) (p := q) (fun _ hx => hx) U.injective D.injective
  rw [Fintype.card_coe,sz] at k
  have pos : 0 < Nat.fib (N+2) := Nat.fib_pos.mpr (by omega)
  have hi : B.ncard ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using k :
    Nat.fib (N+2)*B.ncard ≤ Nat.fib (N+2)*1) pos
  have lo : 1 ≤ B.ncard := by
    have inc : ({x} : Set ↥T) ⊆ B := Set.singleton_subset_iff.mpr h
    simpa using Set.ncard_le_ncard inc
  exact ⟨T,U,D,q,sz,le_antisymm hi lo⟩

end DeepThought.PeakStarts
