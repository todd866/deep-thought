import Mathlib
namespace DeepThought.HiddenBeat
noncomputable section
open Finset

def read (x : ℕ → Bool) (i : ℕ) := x i ^^ x (i+1)
def window (y : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => window y i n ^^ y (i+n)

theorem telescope (x : ℕ → Bool) (i n : ℕ) :
    window (read x) i n = (x i ^^ x (i+n)) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [window,ih,read,Nat.add_succ]
    cases x i <;> cases x (i+n) <;> cases x (i+n+1) <;> rfl

theorem passes (x : ℕ → Bool) (i n m : ℕ) :
    (∀ j < m, window (read x) (i+j*n) n = false) ↔
    (∀ j ≤ m, x (i+j*n) = x i) := by
  have xor0 (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [telescope,xor0]
  constructor
  · intro h j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← h j hj]
      exact ih (by omega)
  · intro h j hj
    rw [h j (by omega),Nat.add_assoc,← Nat.succ_mul]
    exact (h (j+1) hj).symm

abbrev Column (m : ℕ) := Fin (m+1) → Bool
def constant {m : ℕ} (v : Column m) := ∀ i, v i = v 0
open Classical in
theorem rejected (m : ℕ) :
    Fintype.card {v : Column m // ¬ constant v} = 2^(m+1)-2 := by
  let e : {v : Column m // constant v} ≃ Bool :=
    { toFun := fun v => v.val 0
      invFun := fun b => ⟨fun _ => b, fun _ => rfl⟩
      left_inv := fun v => Subtype.ext (funext fun i => (v.property i).symm)
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e]
  simp [Column]

open Classical in
theorem uniqueCount (m r : ℕ) :
    Fintype.card (Fin r → {v : Column m // ¬ constant v}) = (2^(m+1)-2)^r ∧
    Fintype.card (Fin r → Column m) = (2^(m+1))^r := by
  constructor
  · rw [Fintype.card_fun,rejected,Fintype.card_fin]
  · simp [Column]


def pulse (a b j : ℕ) := decide (a < j) ^^ decide (b < j)

private theorem delta (a j : ℕ) :
    (decide (a < j) ^^ decide (a < j+1)) = decide (a = j) := by
  rcases lt_trichotomy a j with e|e|e
  · simp [e,show a < j+1 by omega,show a ≠ j by omega]
  · simp [e]
  · simp [show ¬a < j by omega,show ¬a < j+1 by omega,show a ≠ j by omega]

theorem endpoints (a b j : ℕ) :
    read (pulse a b) j = (decide (a = j) ^^ decide (b = j)) := by
  rw [← delta,← delta]
  unfold read pulse
  cases decide (a < j) <;> cases decide (b < j) <;>
    cases decide (a < j+1) <;> cases decide (b < j+1) <;> rfl

theorem invisible {n : ℕ} (s : Finset ℕ) (small : s.card < n) (a : ℕ) :
    ∃ f : ℕ → Bool, (∀ j, n ∣ j → f j = false) ∧
      ∀ j ∈ s, read f j = decide (a = j) := by
  let l := n*(a/n)
  have hn : 0 < n := by omega
  have m : a%n+l = a := Nat.mod_add_div a n
  have z := Nat.mod_lt a hn
  have missing : ∃ b ∈ Ico l (l+n), b ∉ s := by
    by_contra! h
    have sub : Ico l (l+n) ⊆ s := fun j hj => h j hj
    have := card_le_card sub
    rw [Nat.card_Ico] at this
    omega
  obtain ⟨b,hb,absent⟩ := missing
  rw [mem_Ico] at hb
  refine ⟨pulse a b,?_,?_⟩
  · intro j hj
    have d : n ∣ l := dvd_mul_right n _
    have gap : j ≤ l ∨ l+n ≤ j := by
      by_cases e : j ≤ l
      · exact Or.inl e
      have t := Nat.le_of_dvd (show 0 < j-l by omega) (Nat.dvd_sub hj d)
      omega
    have e : (a < j) ↔ (b < j) := by omega
    simp [pulse,e]
  · intro j hj
    have e : b ≠ j := by rintro rfl; exact absent hj
    simp [endpoints,e]

private theorem linear (x y : ℕ → Bool) (j : ℕ) :
    read (fun i => x i ^^ y i) j = (read x j ^^ read y j) := by
  simp only [read]
  cases x j <;> cases y j <;> cases x (j+1) <;> cases y (j+1) <;> rfl

theorem mask {n : ℕ} (s : Finset ℕ) (small : s.card < n) (v : ℕ → Bool) :
    ∃ f : ℕ → Bool, (∀ j, n ∣ j → f j = false) ∧ ∀ j ∈ s, read f j = v j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨g,hg,t⟩ := ih (by rw [card_insert_of_notMem ha] at small; omega)
    by_cases e : read g a = v a
    · exact ⟨g,hg,by simp [e]; exact t⟩
    obtain ⟨f,hf,u⟩ := invisible _ small a
    refine ⟨fun i => g i ^^ f i,fun j h => by simp [hg j h,hf j h],?_⟩
    intro j hj
    rw [linear,u j hj]
    rcases mem_insert.mp hj with rfl|h
    · simp; grind
    · have ne : a ≠ j := by rintro rfl; contradiction
      simp [ne,t j h]

def tape {N : ℕ} (n : ℕ) (x : Fin N → Bool) (j : ℕ) : Bool :=
  if h : j < N then if n ∣ j then false else x ⟨j,h⟩ else false

def matchesAt {N : ℕ} (n : ℕ) (s : Finset ℕ) (v : ℕ → Bool) (x : Fin N → Bool) :=
  ∀ j ∈ s, read (tape n x) j = v j

open Classical in
theorem equalCounts {N n : ℕ} (s : Finset ℕ) (small : s.card < n)
    (inside : ∀ j ∈ s, j+1 < N) (v w : ℕ → Bool) :
    Fintype.card {x : Fin N → Bool // matchesAt n s v x} =
    Fintype.card {x : Fin N → Bool // matchesAt n s w x} := by
  obtain ⟨f,hf,u⟩ := mask s small (fun j => v j ^^ w j)
  let flip := fun (x : Fin N → Bool) (i : Fin N) => x i ^^ f i.val
  have twice (x : Fin N → Bool) : flip (flip x) = x := by
    funext i; unfold flip; simp
  have act (x : Fin N → Bool) (j : ℕ) (hj : j < N) :
      tape n (flip x) j = (tape n x j ^^ f j) := by
    by_cases h : n ∣ j
    · simp [tape,hj,h,hf j h]
    · simp [tape,hj,h,flip]
  have iff (x : Fin N → Bool) : matchesAt n s v x ↔ matchesAt n s w (flip x) := by
    unfold matchesAt
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have a := inside j hj
    have e : read (tape n (flip x)) j = (read (tape n x) j ^^ read f j) := by
      rw [← linear]; unfold read
      rw [act _ _ (by omega),act _ _ a]
    rw [e,u j hj]
    cases read (tape n x) j <;> cases v j <;> cases w j <;> decide
  exact Fintype.card_congr {
    toFun := fun x => ⟨flip x.val,(iff x.val).mp x.property⟩
    invFun := fun x => ⟨flip x.val,(iff _).mpr (by rw [twice]; exact x.property)⟩
    left_inv := fun x => Subtype.ext (twice x.val)
    right_inv := fun x => Subtype.ext (twice x.val) }

end
end DeepThought.HiddenBeat
