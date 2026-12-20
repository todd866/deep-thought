import PhaseCube

namespace DeepThought.PhaseCorners
open DeepThought.PhaseCube
noncomputable section
variable {m q : ℕ} {d δ : ℝ}

abbrev Labels (q m : ℕ) := Corner q × Fin m
def cube (q m : ℕ) (a : ℝ) : Field (Labels q m) q :=
  fun i j => if i.1 j then a else -a

theorem separate (_hd : 0 < d) (p : Mask (cube q m d) d)
    (u v : Labels q m) (hu : p.val u = true) (hv : p.val v = true) : u.1 = v.1 := by
  obtain ⟨c,h⟩ := p.property
  funext j
  have a := h u hu j
  have b := h v hv j
  cases h₁ : u.1 j <;> cases h₂ : v.1 j <;> simp [cube,h₁,h₂] at a b ⊢ <;> linarith

def patch (b : Corner q) (w : Fin m → Bool) : Labels q m → Bool :=
  fun i => if i.1 = b then w i.2 else false

theorem patchFits (hd : 0 < d) (b : Corner q) (w : Fin m → Bool) :
    fits (cube q m d) d (patch b w) := by
  refine ⟨fun j => if b j then d else -d,?_⟩
  rintro ⟨a,i⟩ hi j
  by_cases h : a = b
  · subst a
    simp [cube,hd,hd.le]
  · simp [patch,h] at hi

abbrev Code (q m : ℕ) := Option (Corner q × {w : Fin m → Bool // w ≠ fun _ => false})

def decode (hd : 0 < d) : Code q m → Mask (cube q m d) d
  | none => ⟨fun _ => false, ⟨fun _ => 0,by simp⟩⟩
  | some (b,w) => ⟨patch b w.val,patchFits hd b w.val⟩
theorem present (w : {w : Fin m → Bool // w ≠ fun _ => false}) : ∃ i, w.val i = true := by
  by_contra! h
  exact w.property (funext fun i => by simpa using h i)

theorem bijective (hd : 0 < d) : Function.Bijective (decode (q:=q) (m:=m) hd) := by
  constructor
  · rintro (_ | ⟨b,w⟩) (_ | ⟨c,v⟩) h
    · rfl
    · obtain ⟨i,hi⟩ := present v
      have := congrFun (congrArg Subtype.val h) (c,i)
      simp [decode,patch,hi] at this
    · obtain ⟨i,hi⟩ := present w
      have := congrFun (congrArg Subtype.val h) (b,i)
      simp [decode,patch,hi] at this
    · have e := congrArg Subtype.val h
      obtain ⟨i,hi⟩ := present w
      have bc : b = c := by
        by_contra ne
        have := congrFun e (b,i)
        simp [decode,patch,hi,ne] at this
      subst c
      have eq : w = v := by
        apply Subtype.ext
        funext j
        simpa [decode,patch] using congrFun e (b,j)
      rw [eq]
  · intro p
    by_cases h : ∃ i, p.val i = true
    · obtain ⟨⟨b,i⟩,hi⟩ := h
      have ne : (fun j => p.val (b,j)) ≠ fun _ => false := by
        intro e
        simpa [hi] using congrFun e i
      refine ⟨some (b,⟨_,ne⟩),Subtype.ext ?_⟩
      funext ⟨c,j⟩
      by_cases e : c = b
      · simp [decode,patch,e]
      · have t : p.val (c,j) ≠ true := fun u => e (separate hd p _ _ u hi)
        simp [decode,patch,e,t]
    · push Not at h
      refine ⟨none,Subtype.ext ?_⟩
      funext i
      simp [decode,h i]

theorem before (hd : 0 < d) :
    Nat.card (Mask (cube q m d) d) = 2^q*(2^m-1)+1 := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective hd)),Nat.card_eq_fintype_card]
  simp [Code,Corner]

theorem after (lo : 0 < δ) (hi : δ ≤ d) :
    Nat.card (Mask (cube q m (d-δ)) d) = 2^(2^q*m) := by
  classical
  have h (p : Labels q m → Bool) : fits (cube q m (d-δ)) d p := by
    refine ⟨fun _ => 0,?_⟩
    intro i _ j
    unfold cube
    split <;> constructor <;> linarith
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [h,Labels,Corner]

theorem moved (lo : 0 < δ) (i : Labels q m) (j : Fin q) :
    |cube q m (d-δ) i j - cube q m d i j| = δ := by
  unfold cube
  split <;> ring_nf <;> simp [abs_of_pos lo]

theorem exactCosts (q m : ℕ) (lo : 0 < δ) (hi : δ ≤ d) (k : ℕ) :
    (stores (cube q (m+1) d) d k ↔ q+m+1 ≤ k) ∧
    (stores (cube q (m+1) (d-δ)) d k ↔ 2^q*(m+1) ≤ k) := by
  rw [capacity,capacity,before (lo.trans_le hi),after lo hi]
  constructor
  · have h : 2^m ≤ (2:ℕ)^(m+1)-1 := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^m := by positivity
      omega
    constructor
    · intro a
      by_contra! b
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ q+m by omega)
      rw [pow_add] at u
      have t := Nat.mul_le_mul_left ((2:ℕ)^q) h
      omega
    · intro a
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) a)
      rw [Nat.add_assoc,pow_add (2:ℕ) q (m+1)]
      have p : 0 < (2:ℕ)^(m+1) := by positivity
      have t : 0 < (2:ℕ)^q := by positivity
      rw [Nat.mul_sub,mul_one]
      have u : 2^q ≤ (2:ℕ)^q*2^(m+1) := Nat.le_mul_of_pos_right _ p
      omega
  · exact pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)

end
end DeepThought.PhaseCorners
