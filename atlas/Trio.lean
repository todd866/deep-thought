import SlipSchedule

namespace DeepThought.Trio
open DeepThought.SlipSchedule
noncomputable section

/-- On 5k+2 equally spaced rows, one label can occur in at most 2k+1.
Use the first occupied row to fold the two allowable intervals together. -/
theorem occupancy (k : ℕ) (A : Finset ℕ) (bounds : A ⊆ Finset.range (5*k+2))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i+2*k+1 ≤ j → j ≤ i+3*k+1 → False) :
    A.card ≤ 2*k+1 := by
  by_cases ne : A.Nonempty
  · let a := A.min' ne
    let f (i : ℕ) := if i ≤ a+2*k then i-a else i-a-(3*k+1)
    have row (i : ℕ) (h : i ∈ A) : a ≤ i ∧ i < 5*k+2 ∧
        (i ≤ a+2*k ∨ a+3*k+1 < i) := by
      have b := Finset.mem_range.mp (bounds h)
      have p : a ≤ i := Finset.min'_le _ i h
      refine ⟨p,b,?_⟩
      by_contra! bad
      exact sep a (A.min'_mem ne) i h (by omega) (by omega)
    have M : A.image f ⊆ Finset.range (2*k+1) := by
      intro j hj
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hj
      have b := row i h
      rw [Finset.mem_range]
      unfold f
      split <;> omega
    have inj : Set.InjOn f ↑A := by
      intro i hi j hj h
      have b := row i hi
      have c := row j hj
      have d : ¬ (i+2*k+1 ≤ j ∧ j ≤ i+3*k+1) := fun t => sep i hi j hj t.1 t.2
      have e : ¬ (j+2*k+1 ≤ i ∧ i ≤ j+3*k+1) := fun t => sep j hj i hi t.1 t.2
      unfold f at h
      split_ifs at h <;> omega
    simpa [Finset.card_image_of_injOn inj] using Finset.card_le_card M
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem rowCost {C : Type} [Fintype C] (k : ℕ) (S : ℝ → Finset C)
    (lo : ∀ u, k ≤ (S u).card)
    (sep : ∀ u v, |u+1-v| < 1/5 → Disjoint (S u) (S v)) :
    5*k ≤ 2*Fintype.card C := by
  classical
  let r (i : ℕ) := 2*(i:ℝ)/(5*k+2)
  let I := Finset.range (5*k+2)
  let A (c : C) := I.filter (fun i => c ∈ S (r i))
  have cap (c : C) : (A c).card ≤ 2*k+1 := by
    apply occupancy k _ (Finset.filter_subset _ _)
    intro i hi j hj l h
    have L : (i:ℝ)+2*k+1 ≤ j := by exact_mod_cast l
    have H : (j:ℝ) ≤ i+3*(k:ℝ)+1 := by exact_mod_cast h
    have b : |r i+1-r j| < 1/5 := by
      rw [abs_lt]
      unfold r
      constructor <;> field_simp <;> linarith
    exact Finset.disjoint_left.mp (sep _ _ b) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2
  have total : ∑ i ∈ I, (S (r i)).card = ∑ c : C, (A c).card := by
    have e (i : ℕ) : (S (r i)).card = ∑ c : C, if c ∈ S (r i) then 1 else 0 := by simp
    simp_rw [e]
    rw [Finset.sum_comm]
    simp [A,Finset.sum_boole]
  have b : (5*k+2)*k ≤ Fintype.card C*(2*k+1) := by
    have h := Finset.sum_le_sum (s := I) (fun i _ => lo (r i))
    rw [total] at h
    simpa [I] using h.trans (Finset.sum_le_sum (s := Finset.univ) (fun c _ => cap c))
  by_contra! lt
  nlinarith [Nat.mul_le_mul_right (2*k+1) (show 2*Fintype.card C+1 ≤ 5*k by omega)]

def lower : ℕ → ℕ
  | 0 => 1
  | n+1 => (5*lower n + 1)/2

theorem fixedTenth (n : ℕ) {C : Type} [Fintype C]
    (enc : (Fin n → ℝ) → C) (dec : Fin n → ℝ → C → Bool)
    (H : localRead (1/10) enc dec) : lower n ≤ Fintype.card C := by
  classical
  induction n generalizing C with
  | zero =>
    have : Nonempty C := ⟨enc (fun _ => 0)⟩
    exact Fintype.card_pos
  | succ n ih =>
    let S (x : ℝ) := Finset.univ.filter (fun c : C =>
      ∃ v : Fin n → ℝ, enc (Fin.cons x v) = c)
    have lo (x : ℝ) : lower n ≤ (S x).card := by
      let E : (Fin n → ℝ) → ↥(S x) := fun v =>
        ⟨enc (Fin.cons x v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl⟩⟩
      let D : Fin n → ℝ → ↥(S x) → Bool := fun i z c => dec i.succ z c.val
      have R : localRead (1/10) E D := by
        intro v i z b h
        exact H (Fin.cons x v) i.succ z b (by simpa using h)
      simpa using ih E D R
    have sep (u v : ℝ) (h : |u+1-v| < 1/5) : Disjoint (S u) (S v) := by
      apply Finset.disjoint_left.mpr
      intro t ht jt
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨y,hy⟩ := (Finset.mem_filter.mp jt).2
      rw [abs_lt] at h
      have A := H (Fin.cons u x) 0 ((u+1+v)/2) true (by
        simp only [Fin.cons_zero,ite_true,abs_lt]; constructor <;> linarith)
      have B := H (Fin.cons v y) 0 ((u+1+v)/2) false (by
        simp only [Fin.cons_zero,Bool.false_eq_true,ite_false,abs_lt]; constructor <;> linarith)
      rw [hx,← hy,B] at A
      contradiction
    have h := rowCost (lower n) S lo sep
    rw [lower]
    omega

abbrev Label := Fin 5 × Fin 4
def anchor (k : Label) (i : Fin 3) : ℤ :=
  k.1.val + (if i = 0 then 0 else if k.2 = 3 then 3
    else if (i = 1 ∧ k.2 = 2) ∨ (i = 2 ∧ k.2 = 1) then 2 else 0 : ℤ)

def hit (b : Fin 5) (a : ℤ) := ((b.val:ℤ)-a)%5 < 2
instance (b : Fin 5) (a : ℤ) : Decidable (hit b a) := by unfold hit; infer_instance

set_option maxHeartbeats 2000000 in
theorem grid (x y z : Fin 5) : ∃ k : Label,
    hit x (anchor k 0) ∧ hit y (anchor k 1) ∧ hit z (anchor k 2) := by
  revert x y z
  decide

def bin (x : ℝ) := residue 5 (by decide) x
def read (a : ℤ) (z : ℝ) := !(stripe (z+1/10-2*a/5))

theorem readBin {x z : ℝ} {a : ℤ} (h : hit (bin x) a)
    (b : Bool) (e : |z-(x+if b then 1 else 0)| < 1/10) : read a z = b := by
  let i := ⌊5*x/2⌋
  let t := (i-a)/5
  have L : (i:ℝ) ≤ 5*x/2 := Int.floor_le _
  have U : 5*x/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
  unfold hit bin residue at h
  simp only [Nat.cast_ofNat,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (5:ℤ) ≠ 0))] at h
  have lo : 5*t+a ≤ i := by unfold t i; omega
  have hi : i ≤ 5*t+a+1 := by unfold t i; omega
  have l : 5*(t:ℝ)+a ≤ (i:ℝ) := by exact_mod_cast lo
  have r : (i:ℝ) ≤ 5*(t:ℝ)+a+1 := by exact_mod_cast hi
  rw [abs_lt] at e
  unfold read stripe
  cases b
  · simp only [Bool.false_eq_true,ite_false] at e
    have f : ⌊z+1/10-2*a/5⌋ = 2*t := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [f]
    simp
  · simp only [ite_true] at e
    have f : ⌊z+1/10-2*a/5⌋ = 2*t+1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [f]
    simp

def broadcast (v : Fin 3 → ℝ) :=
  Classical.choose (grid (bin (v 0)) (bin (v 1)) (bin (v 2)))
def receiver (i : Fin 3) (z : ℝ) (k : Label) := read (anchor k i) z

theorem twenty : localRead (1/10) broadcast receiver := by
  intro v i z b e
  have g := Classical.choose_spec (grid (bin (v 0)) (bin (v 1)) (bin (v 2)))
  apply readBin _ b e
  fin_cases i
  · exact g.1
  · exact g.2.1
  · exact g.2.2

theorem optimalTrio {C : Type} [Fintype C]
    (enc : (Fin 3 → ℝ) → C) (dec : Fin 3 → ℝ → C → Bool)
    (H : localRead (1/10) enc dec) : Fintype.card Label ≤ Fintype.card C := by
  have h := fixedTenth 3 enc dec H
  simpa [lower,Label] using h

/-- Any larger open radius rules out twenty, by the five-row cycle. -/
theorem trioLimit {δ : ℝ} {C : Type} [Fintype C] (size : Fintype.card C ≤ 20)
    (enc : (Fin 3 → ℝ) → C) (dec : Fin 3 → ℝ → C → Bool)
    (H : localRead δ enc dec) : δ ≤ 1/10 := by
  by_contra! h
  have t := fixedLower (q := 2) (by decide) (by norm_num; linarith) 3 enc dec H
  have u : 21 ≤ Fintype.card C := t
  omega

abbrev PairLabel := Fin 2 × Fin 4
def liftPair (k : PairLabel) : Label := (if k.1 = 0 then 0 else 4,k.2)

theorem pairGrid (x y : Fin 5) : ∃ k : PairLabel,
    hit x (anchor (liftPair k) 1) ∧ hit y (anchor (liftPair k) 2) := by
  revert x y
  decide

theorem eight : ∃ enc : (Fin 2 → ℝ) → PairLabel, ∃ dec : Fin 2 → ℝ → PairLabel → Bool,
    localRead (1/10) enc dec := by
  refine ⟨fun v => Classical.choose (pairGrid (bin (v 0)) (bin (v 1))),
    fun i z k => receiver i.succ z (liftPair k),?_⟩
  intro v i z b e
  have g := Classical.choose_spec (pairGrid (bin (v 0)) (bin (v 1)))
  unfold receiver
  apply readBin _ b e
  fin_cases i
  · exact g.1
  · exact g.2

theorem splitCost {C D : Type} [Fintype C] [Fintype D]
    (E : (Fin 2 → ℝ) → C) (R : Fin 2 → ℝ → C → Bool)
    (F : (Fin 1 → ℝ) → D) (S : Fin 1 → ℝ → D → Bool)
    (a : localRead (1/10) E R) (b : localRead (1/10) F S) :
    24 ≤ Fintype.card (C × D) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (fixedTenth 2 E R a) (fixedTenth 1 F S b)

theorem tenAtTenth {C : Type} [Fintype C]
    (enc : (Fin 10 → ℝ) → C) (dec : Fin 10 → ℝ → C → Bool)
    (H : localRead (1/10) enc dec) : 12238 ≤ Fintype.card C :=
  fixedTenth 10 enc dec H

/-- Three independent trios, with a single packed broadcast. -/
abbrev Packed := Fin 3 → Label

def index9 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

def send9 (v : Fin 9 → ℝ) : Packed :=
  fun g => broadcast (fun i => v (index9 (g,i)))

def read9 (i : Fin 9) (z : ℝ) (c : Packed) :=
  receiver (index9.symm i).2 z (c (index9.symm i).1)

theorem nineReaders : localRead (1/10) send9 read9 := by
  intro v i z b e
  unfold read9 send9
  apply twenty
  simpa using e

theorem thirteenBits :
    Fintype.card Packed ≤ 2^13 ∧
      ∀ (C : Type) [Fintype C] (enc : (Fin 9 → ℝ) → C)
        (dec : Fin 9 → ℝ → C → Bool), localRead (1/10) enc dec → 2^12 < Fintype.card C := by
  constructor
  · simp [Packed,Label]
  · intro C inst enc dec H
    have h : 4895 ≤ Fintype.card C := fixedTenth 9 enc dec H
    omega

end
end DeepThought.Trio
