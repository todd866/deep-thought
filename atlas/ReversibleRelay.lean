import Mathlib
namespace DeepThought.ReversibleRelay
open Finset
open scoped Classical
noncomputable section

/-- Each excursion starts and ends in the dead band. Its peak determines
whether to set, clear or hold. -/
def command (u : ℝ) : Option Bool :=
  if u ≥ 1 then some true else if u ≤ -1 then some false else none

def drive {S : Type} (step : Bool → S → S) (u : ℝ) (x : S) :=
  match command u with
  | none => x
  | some b => step b x

theorem hold {S : Type} (step : Bool → S → S) {u : ℝ} (a : -1 < u) (b : u < 1)
    (x : S) : drive step u x = x := by
  simp [drive,command,not_le.mpr a,not_le.mpr b]

theorem loop {S : Type} (step : Bool → S → S) (read : S → Bool) (x : S)
    (ok : ∀ b, read (step b x) = b) :
    read (drive step 0 (drive step 1 x)) = true ∧
    read (drive step 0 (drive step (-1) x)) = false := by
  norm_num [drive,command,ok]

variable {S : Type}
def reached (step : Bool → S → S) (x : S) : ℕ → Finset S
  | 0 => {x}
  | k+1 => (reached step x k).image (step false) ∪ (reached step x k).image (step true)

def correct (step : Bool → S → S) (read : S → Bool) (x : S) (n : ℕ) :=
  ∀ k < n, ∀ y ∈ reached step x k, ∀ b, read (step b y) = b

theorem count (step : Bool → S → S) (read : S → Bool) (x : S) (n : ℕ)
    (rev : ∀ b, Function.Injective (step b)) (ok : correct step read x n) :
    (reached step x n).card = 2^n := by
  induction n with
  | zero => simp [reached]
  | succ n ih =>
    have d : Disjoint ((reached step x n).image (step false))
        ((reached step x n).image (step true)) := by
      apply disjoint_left.mpr
      intro z h k
      obtain ⟨u,hu,eu⟩ := mem_image.mp h
      obtain ⟨v,hv,ev⟩ := mem_image.mp k
      have e := congrArg read (eu.trans ev.symm)
      rw [ok n n.lt_succ_self u hu,ok n n.lt_succ_self v hv] at e
      contradiction
    have prev : correct step read x n := fun k h => ok k (by omega)
    rw [reached,card_union_of_disjoint d,card_image_of_injective _ (rev false),
        card_image_of_injective _ (rev true),ih prev,pow_succ]
    omega

theorem capacity [Fintype S] (step : Bool → S → S) (read : S → Bool)
    (x : S) (n : ℕ) (rev : ∀ b, Function.Injective (step b))
    (ok : correct step read x n) : 2^n ≤ Fintype.card S := by
  rw [← count step read x n rev ok]; exact card_le_univ _

/-- A circular tape. The newest bit XORs into the oldest slot. -/
abbrev Tape (n : ℕ) := Fin (n+1) → Bool
variable {n : ℕ}

def push (b : Bool) (x : Tape n) : Tape n :=
  Fin.cons (xor b (x (Fin.last n))) (fun j : Fin n => x j.castSucc)

def pop (b : Bool) (x : Tape n) : Tape n :=
  Fin.snoc (fun j : Fin n => x j.succ) (xor b (x 0))

theorem undo (b : Bool) (x : Tape n) : pop b (push b x) = x := by
  funext i
  induction i using Fin.lastCases with
  | last => cases b <;> simp [pop,push]
  | cast j => simp [pop,push]

theorem redo (b : Bool) (x : Tape n) : push b (pop b x) = x := by
  funext i
  induction i using Fin.cases with
  | zero => cases b <;> simp [push,pop]
  | succ j => simp [push,pop]

private theorem prior (step : Bool → S → S) (z x : S) (k : ℕ)
    (h : x ∈ reached step z (k+1)) : ∃ b y, y ∈ reached step z k ∧ step b y = x := by
  rw [reached] at h
  rcases mem_union.mp h with a|a
  · exact ⟨false,mem_image.mp a⟩
  · exact ⟨true,mem_image.mp a⟩

theorem unused (k : ℕ) (x : Tape n)
    (h : x ∈ reached push (fun _ => false) k) (i : Fin (n+1)) (hi : k ≤ i.val) :
    x i = false := by
  induction k generalizing x i with
  | zero => simp [reached] at h; rw [h]
  | succ k ih =>
    induction i using Fin.cases with
    | zero => simp at hi
    | succ j =>
      obtain ⟨b,y,hy,rfl⟩ := prior _ _ _ _ h
      simpa [push] using ih y hy j.castSucc (by simpa using hi)

theorem achieve (n : ℕ) :
    correct (push (n:=n)) (fun x => x 0) (fun _ => false) (n+1) := by
  intro k hk y hy b
  have z := unused k y hy (Fin.last n) (by simp; omega)
  simp [push,z]

theorem sharp (n : ℕ) :
    Fintype.card (Tape n) = 2^(n+1) ∧
    ∀ b, Function.Bijective (push (n:=n) b) := by
  refine ⟨by simp [Tape],fun b => ?_⟩
  exact ⟨(show Function.LeftInverse (pop b) (push (n:=n) b) from undo b).injective,
    fun x => ⟨pop b x,redo b x⟩⟩

/-- Every injective continuation, including an arbitrary common input
suffix, leaves at least half of a full-capacity ensemble on each side. -/
theorem saturation [Fintype S] (step : Bool → S → S) (read : S → Bool)
    (z : S) (m : ℕ) (rev : ∀ b, Function.Injective (step b))
    (ok : correct step read z (m+1)) (size : Fintype.card S = 2^(m+1))
    (f : S → S) (inj : Function.Injective f) (b : Bool) :
    ((reached step z (m+1)).filter fun s => read (f s) = b).card = 2^m := by
  have c := count step read z (m+1) rev ok
  have all : reached step z (m+1) = univ := eq_univ_of_card _ (c.trans size.symm)
  have prev : correct step read z m := fun k h => ok k (by omega)
  have low (u : Bool) : 2^m ≤ (univ.filter fun s => read s = u).card := by
    rw [← count step read z m rev prev,← card_image_of_injective _ (rev u)]
    apply card_le_card
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,ok m m.lt_succ_self w hw u⟩
  have part := card_filter_add_card_filter_not (s := (univ : Finset S)) (fun s => read s = b)
  have ne : (univ.filter fun s => ¬ read s = b) = univ.filter fun s => read s = !b := by
    ext s; simp only [mem_filter]; cases read s <;> cases b <;> simp
  rw [ne,card_univ,size,pow_succ] at part
  have onto := Finite.surjective_of_injective inj
  rw [all,← card_image_of_injective _ inj]
  have e : (univ.filter fun s => read (f s) = b).image f =
      univ.filter fun s => read s = b := by
    ext v
    obtain ⟨w,rfl⟩ := onto v
    simp [inj.eq_iff]
  rw [e]
  have x := low b
  have y := low (!b)
  omega
end
end DeepThought.ReversibleRelay
