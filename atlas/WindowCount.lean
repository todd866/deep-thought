import ParityEnds
namespace DeepThought.WindowCount
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.ParityEnds
open Finset Real
open scoped Classical
noncomputable section
variable {M : Type} [Fintype M] (r : Reader M)

def cell (i n : ℕ) (s : M) : Finset M :=
  univ.filter fun t => ∀ j : ℕ, i ≤ j → j < i+n → bit r j t = bit r j s

theorem mem (i n : ℕ) (s t : M) : t ∈ cell r i n s ↔
    ∀ j : ℕ, i ≤ j → j < i+n → bit r j t = bit r j s := by simp [cell]

theorem pos (i n : ℕ) (s : M) : 0 < (cell r i n s).card :=
  card_pos.mpr ⟨s,(mem r i n s s).mpr fun _ _ _ => rfl⟩

theorem sub {i j n m : ℕ} (s : M) (a : i ≤ j) (b : j+m ≤ i+n) :
    cell r i n s ⊆ cell r j m s := by
  intro t ht
  rw [mem] at ht ⊢
  exact fun l lo hi => ht l (by omega) (by omega)

theorem separated (i n j : ℕ) (s t : M) (lo : i ≤ j) (hi : j < i+n)
    (ne : bit r j s ≠ bit r j t) : Disjoint (cell r i n s) (cell r i n t) := by
  apply disjoint_left.mpr
  intro x a b
  exact ne (((mem r _ _ _ _).mp a j lo hi).symm.trans ((mem r _ _ _ _).mp b j lo hi))

def logSize (i n : ℕ) (s : M) := log (cell r i n s).card
def total (n : ℕ) := ∑ s, logSize r 0 n s

theorem emptyWindow (i : ℕ) (s : M) : cell r i 0 s = univ := by
  ext t
  rw [mem]
  exact iff_of_true (fun j _ _ => by omega) (mem_univ _)

theorem atOffset (i n : ℕ) : ∑ s, logSize r i n s = total r n := by
  let P := r.step false ^ i
  have changeBit (t : M) (j : ℕ) : bit r j (P t) = bit r (j+i) t := by
    unfold bit P
    rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_add_apply]
  have eq (s : M) : (cell r i n s).image P = cell r 0 n (P s) := by
    ext t
    obtain ⟨x,rfl⟩ := P.surjective t
    simp only [mem_image,P.injective.eq_iff,exists_eq_right]
    rw [mem,mem]
    constructor
    · intro h j lo hi
      rw [changeBit,changeBit]
      exact h _ (by omega) (by omega)
    · intro h j lo hi
      have q := h (j-i) (by omega) (by omega)
      rwa [changeBit,changeBit,Nat.sub_add_cancel lo] at q
  have a (s : M) : logSize r i n s = logSize r 0 n (P s) := by
    unfold logSize
    rw [← eq,card_image_of_injective _ P.injective]
  simp_rw [a]
  exact Equiv.sum_comp P (logSize r 0 n)

omit [Fintype M] in
theorem halfLog {A B C : Finset M} (pa : 0 < A.card) (pb : 0 < B.card)
    (ha : A ⊆ C) (hb : B ⊆ C) (dis : Disjoint A B) :
    2 * log 2 + log A.card + log B.card ≤ 2 * log C.card := by
  have sum := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint dis] at sum
  have a : (0:ℝ) < A.card := by exact_mod_cast pa
  have b : (0:ℝ) < B.card := by exact_mod_cast pb
  have s : (A.card : ℝ) + B.card ≤ C.card := by exact_mod_cast sum
  have c : (0:ℝ) < C.card := by linarith
  have prod : (2:ℝ)^2 * A.card * B.card ≤ (C.card : ℝ)^2 := by
    nlinarith [sq_nonneg ((A.card : ℝ) - B.card),pow_le_pow_left₀ (by positivity) s 2]
  have h := log_le_log (by positivity) prod
  rw [log_mul (by positivity) b.ne',log_mul (by positivity) a.ne',log_pow,log_pow] at h
  norm_num at h
  exact h

variable {k : ℕ} {L : M → Bool} (h : EndZero r (k+2) L)
include h

theorem different (s : M) :
    (bit r 0 s ≠ bit r 0 (swap r s)) ∨ (bit r (k+1) s ≠ bit r (k+1) (swap r s)) := by
  by_contra! a
  have z := (symmetry r k L h s).2
  rw [← a.1,← a.2] at z
  revert z
  cases (bit r 0 s ^^ bit r (k+1) s) <;> decide

theorem inside {i n : ℕ} (s : M) (lo : 0 < i) (hi : i+n ≤ k+1) :
    cell r i n (swap r s) = cell r i n s := by
  ext t
  rw [mem,mem]
  exact forall_congr' fun j => forall_congr' fun a => forall_congr' fun b => by
    rw [(symmetry r k L h s).1 j (by omega) (by omega)]

theorem varied (i : ℕ) (s : M) : logSize r i 1 s < logSize r i 0 s := by
  have ne : ∃ t, bit r i t ≠ bit r i s := by
    by_contra! same
    have all (x : M) (j : ℕ) : bit r j x = bit r i s := by
      obtain ⟨t,ht⟩ := ((r.step false)^i).surjective ((r.step false)^[j] x)
      rw [← Equiv.Perm.iterate_eq_pow] at ht
      have a := same t
      unfold bit at *
      rwa [ht] at a
    rcases different r h s with q|q <;> exact q ((all _ _).trans (all _ _).symm)
  obtain ⟨t,ht⟩ := ne
  have lt : cell r i 1 s ⊂ cell r i 0 s := by
    refine ⟨sub r s le_rfl (by omega),fun w => ht ?_⟩
    have a : t ∈ cell r i 0 s := (mem r _ _ _ _).mpr fun _ _ _ => by omega
    exact (mem r _ _ _ _).mp (w a) i le_rfl (by omega)
  exact log_lt_log (by exact_mod_cast pos r i 1 s) (by exact_mod_cast card_lt_card lt)

def loss (i n j m : ℕ) (s : M) :=
  2 * logSize r j m s - logSize r i n s - logSize r i n (swap r s)

theorem basic {i j n m : ℕ} (s : M) (a : i ≤ j) (b : j+m ≤ i+n)
    (lo : 0 < j) (hi : j+m ≤ k+1) :
    0 ≤ loss r i n j m s ∧ (m = 0 → n = 1 → 0 < loss r i n j m s) := by
  have l (x : M) : logSize r i n x ≤ logSize r j m x :=
    log_le_log (by exact_mod_cast pos r i n x) (by exact_mod_cast card_le_card (sub r x a b))
  have eq : logSize r j m (swap r s) = logSize r j m s := by
    unfold logSize
    rw [inside r h s lo hi]
  unfold loss
  constructor
  · linarith [l s,l (swap r s)]
  rintro rfl rfl
  have e : logSize r i 0 s = logSize r j 0 s := by simp [logSize,emptyWindow]
  linarith [varied r h i s,l (swap r s)]

theorem splitLoss {i j n m t : ℕ} (s : M) (a : i ≤ j) (b : j+m ≤ i+n)
    (lo : 0 < j) (hi : j+m ≤ k+1) (u : i ≤ t) (v : t < i+n)
    (d : bit r t s ≠ bit r t (swap r s)) :
    2 * log 2 ≤ loss r i n j m s := by
  have sub2 := sub r (swap r s) a b
  rw [inside r h s lo hi] at sub2
  have z := halfLog (pos r i n s) (pos r i n (swap r s)) (sub r s a b) sub2
    (separated r i n t s _ u v d)
  unfold loss logSize
  linarith

theorem paired (s : M) (j : ℕ) (hj : j ≤ k) :
    let x := loss r 0 (j+1) 1 j s + loss r (k+1-j) (j+1) (k+1-j) j s
    2 * log 2 ≤ x ∧ (j = 0 → 2 * log 2 < x) := by
  have a := basic r h (i := 0) (n := j+1) (j := 1) (m := j) s (by omega) (by omega) (by omega) (by omega)
  have b := basic r h (i := k+1-j) (n := j+1) (j := k+1-j) (m := j) s le_rfl (by omega) (by omega) (by omega)
  dsimp only
  rcases different r h s with q|q
  · have z := splitLoss r h (i := 0) (n := j+1) (j := 1) (m := j) s (by omega) (by omega)
      (by omega) (by omega) le_rfl (by omega) q
    exact ⟨by linarith [b.1],fun e => by linarith [b.2 e (by omega)]⟩
  · have z := splitLoss r h (i := k+1-j) (n := j+1) (j := k+1-j) (m := j) s le_rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) q
    exact ⟨by linarith [a.1],fun e => by linarith [a.2 e (by omega)]⟩
end
end DeepThought.WindowCount
