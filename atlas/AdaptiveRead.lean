import GainSensor
noncomputable section
namespace DeepThought.AdaptiveRead
open PhaseODE GainTrace GainSensor

def bit (b : Bool) (x : ℝ) := if b then x else 0
def rank (a b c : Bool) : ℕ := 4*a.toNat + 2*b.toNat + c.toNat
def base (t : ℕ) (a b c : Bool) :=
  bit a (18*r (t+2)) + bit b (6*r (t+1)) + bit c (2*r t)
def low (i j : ℕ) := base (8+i) (decide (4 ≤ j)) (decide (j%4 ≥ 2)) (decide (j%2 = 1)) - 405/1000

theorem bitMono (b : Bool) {x y : ℝ} (h : x ≤ y) : bit b x ≤ bit b y := by
  cases b <;> simp [bit,h]

theorem mono (j : ℕ) : Monotone (fun i => low i j) := by
  intro i k h
  unfold low base
  apply sub_le_sub _ le_rfl
  apply add_le_add
  · apply add_le_add
    · exact bitMono _ (mul_le_mul_of_nonneg_left (PhaseMemory.grows (by omega)) (by norm_num))
    · exact bitMono _ (mul_le_mul_of_nonneg_left (PhaseMemory.grows (by omega)) (by norm_num))
  · exact bitMono _ (mul_le_mul_of_nonneg_left (PhaseMemory.grows (by omega)) (by norm_num))

def upper (i : ℕ) (a b c : Bool) :=
  if i = 5 then bit a 18 + bit b 6 + bit c 2 + 1 + 405/1000
  else let t := if i = 4 then 14 else 8+i
       base t a b c + r (t-1) + 405/1000

theorem baseMono (a b c : Bool) : Monotone (fun n => base n a b c) := by
  intro i k h
  unfold base
  refine add_le_add (add_le_add (bitMono _ ?_) (bitMono _ ?_)) (bitMono _ ?_) <;>
    apply mul_le_mul_of_nonneg_left (PhaseMemory.grows (by omega)) <;> norm_num

theorem envelope (a b c : Bool) (w : List Bool) (z t : ℝ)
    (h : Seen r (a::b::c::w) z) (late : 8 ≤ w.length)
    (err : |t - r (w.length+3)| < limit) :
    low (bin t).val (rank a b c) ≤ 27*z ∧ 27*z ≤ upper (bin t).val a b c := by
  obtain ⟨p,⟨q,⟨v,hv,f⟩,g⟩,d⟩ := h
  have u := bounded r PhaseMemory.unit PhaseMemory.grows _ _ hv
  have cl := classify _ (by omega) t err
  have i := (bin t).isLt
  simp only [abs_le,List.length_cons] at f g d
  have near : base w.length a b c - 405/1000 ≤ 27*z ∧
      27*z ≤ base w.length a b c + r (w.length-1) + 405/1000 := by
    unfold base
    cases a <;> cases b <;> cases c <;>
      simp [bit] at f g d ⊢ <;> constructor <;> linarith
  constructor
  · have id : low (bin t).val (rank a b c) = base (8+(bin t).val) a b c - 405/1000 := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [id]
    exact le_trans (sub_le_sub (baseMono a b c (by omega : 8+(bin t).val ≤ w.length)) le_rfl) near.1
  · unfold upper
    split
    · have l : base w.length a b c ≤ bit a 18 + bit b 6 + bit c 2 := by
        unfold base
        refine add_le_add (add_le_add (bitMono _ ?_) (bitMono _ ?_)) (bitMono _ ?_) <;>
          apply mul_le_of_le_one_right (by norm_num) (PhaseMemory.unit _).2
      linarith [(PhaseMemory.unit (w.length-1)).2]
    · have l : w.length ≤ (if (bin t).val = 4 then 14 else 8+(bin t).val) := by split <;> omega
      exact near.2.trans (add_le_add (add_le_add (baseMono a b c l)
        (PhaseMemory.grows (Nat.sub_le_sub_right l 1))) le_rfl)

set_option maxHeartbeats 4000000 in
theorem gaps (a b c : Bool) (i : Fin 6) :
    (rank a b c < 7 → upper i.val a b c < low i.val (rank a b c + 1)) ∧
    (rank a b c < 6 → upper i.val a b c < low 0 (rank a b c + 2)) := by
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    norm_num [rank,upper,base,low,bit,r]

theorem ordered (j : ℕ) (h : j < 7) : low 0 j ≤ low 0 (j+1) := by
  interval_cases j <;> norm_num [low,base,bit,r]

theorem orderedTo (j k : ℕ) (h : j ≤ k) (l : k ≤ 7) : low 0 j ≤ low 0 k := by
  induction k,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (ordered k (by omega))

def candidates (z : ℝ) := (Finset.range 8).filter (fun j => low 0 j ≤ z)
def guess (z : ℝ) := (candidates z).sup id

theorem two (a b c : Bool) (z : ℝ) (i : Fin 6)
    (lo : low i.val (rank a b c) ≤ z) (hi : z ≤ upper i.val a b c) :
    rank a b c ≤ guess z ∧ guess z ≤ rank a b c + 1 := by
  have p : rank a b c < 8 := by cases a <;> cases b <;> cases c <;> decide
  constructor
  · exact Finset.le_sup (f:=id) (show rank a b c ∈ candidates z from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p,(mono _ (Nat.zero_le i.val)).trans lo⟩)
  · apply Finset.sup_le
    intro j hj
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hj
    have q := Finset.mem_range.mp u
    change j ≤ rank a b c + 1
    by_contra! e
    exact ((gaps a b c i).2 (by omega)).not_ge
      ((orderedTo _ j (by omega) (by omega)).trans (v.trans hi))

/-- The question depends on the register pair through z. -/
def ask (z g : ℝ) : Bool := decide (low (bin g).val (guess z) ≤ z)

def decode (z : ℝ) (answer : Bool) := if answer then guess z else guess z - 1

theorem decodeRank (a b c : Bool) (w : List Bool) (z g : ℝ)
    (h : Seen r (a::b::c::w) z) (late : 8 ≤ w.length)
    (err : |g - r (w.length+3)| < limit) :
    decode (27*z) (ask (27*z) g) = rank a b c := by
  obtain ⟨lo,hi⟩ := envelope a b c w z g h late err
  have p := two a b c (27*z) (bin g) lo hi
  have q : guess (27*z) ≤ 7 := by
    apply Finset.sup_le
    intro j hj
    have t := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    change j ≤ 7
    omega
  by_cases e : guess (27*z) = rank a b c
  · simp [decode,ask,e,lo]
  have eq : guess (27*z) = rank a b c + 1 := by omega
  have lt := hi.trans_lt ((gaps a b c (bin g)).1 (by omega))
  simp [decode,ask,eq,lt.not_ge]


def edge (i : ℕ) := (r (10+i) + r (if i = 5 then 18 else 11+i))/2

theorem cut (i : ℕ) (p : 1 ≤ i) (q : i ≤ 5) (g : ℝ) :
    (bin g).val < i ↔ g < edge i := by
  interval_cases i <;> norm_num [bin,edge,r] <;> split_ifs <;> norm_num <;> linarith

theorem oneComparison (z : ℝ) :
    (∃ b, ∀ g, ask z g = b) ∨
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ ∀ g, ask z g = decide (g < edge i) := by
  by_cases e : ∃ i : ℕ, z < low i (guess z)
  · let i := Nat.find e
    have eq (g : ℝ) : ask z g = true ↔ (bin g).val < i := by
      rw [ask,decide_eq_true_eq]
      constructor
      · intro h
        by_contra! l
        exact (Nat.find_spec e).not_ge ((mono _ l).trans h)
      · intro l
        exact le_of_not_gt (Nat.find_min e l)
    by_cases p : i = 0
    · left
      exact ⟨false,fun g => by simpa [p] using eq g⟩
    by_cases q : i ≤ 5
    · refine Or.inr ⟨i,by omega,q,fun g => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [eq,cut _ (by omega) q,decide_eq_true_eq]
    left
    exact ⟨true,fun g => (eq g).mpr (by omega)⟩
  push Not at e
  exact Or.inl ⟨true,fun g => decide_eq_true (e (bin g).val)⟩

theorem readPair (a b c : Bool) (w : List Bool) (x y g : ℝ)
    (h : Run r (a::b::c::w) x y) (late : 8 ≤ w.length)
    (err : |g - r (w.length+3)| < limit) :
    let z := 27*((x-y)/2)
    decode z (ask z g) = rank a b c :=
  decodeRank a b c w _ g (project r _ _ _ h) late err

end DeepThought.AdaptiveRead
