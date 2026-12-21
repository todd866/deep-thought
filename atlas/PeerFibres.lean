import PeerClock
namespace DeepThought.PeerFibres
open DeepThought.PeerClock DeepThought.PhaseCrossing DeepThought.SineClock Real
noncomputable section
variable {s u : Finset ℕ}

def size (s : Finset ℕ) := ∏ p ∈ s, p
def labels (s : Finset ℕ) (n : ℕ) (i : ↥s) := i.val - n % i.val

/-- All wrapped pair messages, plus the complete lifted trajectories
of the selected channels. The other sectors are inaccessible. -/
def agrees (v w : ↥s → ℝ) (u : Finset ℕ) (a b : ℕ) :=
  let X := path v w (labels s a)
  let Y := path v w (labels s b)
  (∀ t ≥ 0, ∀ i j, wrap (X t j - X t i) = wrap (Y t j - Y t i)) ∧
  (∀ t ≥ 0, ∀ i : ↥s, i.val ∈ u → X t i = Y t i)

theorem traceCriterion (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (k l : ℕ) :
    agrees v w u k l ↔ k ≡ l [MOD size u] := by
  unfold size
  rw [← pack (fun p h => hs p (hu h))]
  constructor
  · intro obs p hp
    have eq := obs.2 0 le_rfl ⟨p,hu hp⟩ hp
    simp only [path,labels,add_left_inj,add_right_inj] at eq
    have z := mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) eq
    have e : p - k%p = p - l%p := by exact_mod_cast z
    have pos := (hs p (hu hp)).pos
    have t := Nat.mod_lt k pos
    have r := Nat.mod_lt l pos
    unfold Nat.ModEq
    omega
  · intro h
    refine ⟨fun _ ht => sameMessages a d _ _ ht,?_⟩
    intro t _ i hi
    have eq : k % i.val = l % i.val := h i.val hi
    simp only [path,labels,eq]

def candidates (v w : ↥s → ℝ) (u : Finset ℕ) (k : ℕ) :=
  {l : Fin (size s) // agrees v w u l.val k}

theorem positive (hs : ∀ p ∈ s, Nat.Prime p) : 0 < size s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

def fibreEquiv (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (k : ℕ) :
    candidates v w u k ≃ Fin (size (s \ u)) := by
  have pos : 0 < size u := positive (fun p h => hs p (hu h))
  have fac : size (s \ u) * size u = size s := Finset.prod_sdiff hu
  let Q := size u
  have bound (j : Fin (size (s \ u))) : k % Q + Q*j.val < size s := by
    have r := Nat.mod_lt k pos
    have z := Nat.mul_le_mul_left Q j.isLt
    rw [Nat.mul_succ,mul_comm Q (size _)] at z
    change size (s \ u) * Q = size s at fac
    change k % Q < Q at r
    omega
  refine {
    toFun := fun l => ⟨l.val.val / Q,(Nat.div_lt_iff_lt_mul pos).mpr (fac.symm ▸ l.val.isLt)⟩
    invFun := fun j => ⟨⟨_,bound j⟩,(traceCriterion hs hu a d _ _).mpr ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · unfold Nat.ModEq
    change (k % Q + Q*j.val) % Q = k % Q
    simp
  · intro l
    apply Subtype.ext
    apply Fin.ext
    have e : l.val.val % Q = k % Q := (traceCriterion hs hu a d _ _).mp l.property
    change k % Q + Q*(l.val.val / Q) = l.val.val
    rw [← e,Nat.mod_add_div]
  · intro j
    apply Fin.ext
    change (k % Q + Q*j.val) / Q = j.val
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt k pos),zero_add]

theorem count (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (k : ℕ) :
    Nat.card (candidates v w u k) = size (s \ u) := by
  rw [Nat.card_congr (fibreEquiv hs hu a d k),Nat.card_fin]

theorem bitBudget (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (k bits : ℕ) :
    Nonempty (candidates v w u k ↪ (Fin bits → Bool)) ↔ size (s \ u) ≤ 2^bits := by
  let e := fibreEquiv hs hu a d k
  let _ := Fintype.ofEquiv _ e.symm
  rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_congr e]
  simp

variable [Nonempty ↥s]

def fires (v w : ↥s → ℝ) (k n : Fin (size s)) :=
  ∀ i : ↥s, home i.val (path v w (labels s k.val) (n.val*(2*π)/mean w) i)

theorem oneSlot (hs : ∀ p ∈ s, Nat.Prime p)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (pos : 0 < mean w)
    (k n : Fin (size s)) : fires v w k n ↔ n = k := by
  change (∀ i : ↥s, home i.val (path v w (labels s k.val) (n.val*(2*π)/mean w) i)) ↔ _
  have h : fires v w k n ↔ n.val ≡ k.val [MOD size s] := peerProgram hs a d pos k n
  exact h.trans (by rw [Nat.ModEq,Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt k.isLt,Fin.ext_iff])

def resolves (v w : ↥s → ℝ) (u : Finset ℕ) (L : ℕ) :=
  ∀ k l : Fin (size s), agrees v w u k.val l.val →
    (∀ n : Fin (size s), n.val < L → (fires v w k n ↔ fires v w l n)) → k = l

/-- A passive observer sees the designated trajectories and all coupling
messages for free, and gets the collective event bit at crossings 0 to L-1. -/
theorem waiting (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (pos : 0 < mean w) (L : ℕ) :
    resolves v w u L ↔ size s - size u ≤ L := by
  have qp : 0 < size u := positive (fun p h => hs p (hu h))
  constructor
  · intro ok
    by_contra! short
    let k : Fin (size s) := ⟨size s - size u - 1,by omega⟩
    let l : Fin (size s) := ⟨size s - 1,by omega⟩
    have eq : l.val = k.val + size u := by simp only [k,l]; omega
    have same : agrees v w u k.val l.val := by
      rw [traceCriterion hs hu a d,eq,Nat.ModEq,Nat.add_mod_right]
    have bad := ok k l same (by
      intro n hn
      rw [oneSlot hs a d pos,oneSlot hs a d pos]
      have nk : n ≠ k := by simp only [ne_eq,Fin.ext_iff,k]; omega
      have nl : n ≠ l := by simp only [ne_eq,Fin.ext_iff,l]; omega
      simp [nk,nl])
    omega
  · intro budget k l same seen
    by_cases x : k.val < L
    · simpa only [oneSlot hs a d pos] using (seen k x).mp ((oneSlot hs a d pos k k).mpr rfl)
    by_cases y : l.val < L
    · exact ((oneSlot hs a d pos k l).mp ((seen l y).mpr ((oneSlot hs a d pos l l).mpr rfl))).symm
    have eq := (traceCriterion hs hu a d _ _).mp same
    have uniq (i j : Fin (size s)) (hi : ¬ i.val < L) (lt : i.val < j.val)
        (h : i.val ≡ j.val [MOD size u]) : False := by
      have dv := (Nat.modEq_iff_dvd' lt.le).mp h
      have := Nat.le_of_dvd (by omega : 0 < j.val-i.val) dv
      omega
    rcases lt_trichotomy k.val l.val with h|h|h
    · exact (uniq k l x h eq).elim
    · exact Fin.ext h
    · exact (uniq l k y h eq.symm).elim
end
end DeepThought.PeerFibres
