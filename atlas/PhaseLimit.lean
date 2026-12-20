import PhaseCorners

namespace DeepThought.PhaseLimit
open DeepThought.PhaseCube
noncomputable section
variable {α : Type} {q k : ℕ} {d δ : ℝ}

open Classical in
def one (y : Field α q) (hd : 0 < d) : Option α → Mask y d
  | none => ⟨fun _ => false,⟨fun _ => 0,by simp⟩⟩
  | some i => ⟨fun j => decide (j = i),⟨y i,by
      intro j h t
      simp only [decide_eq_true_eq] at h
      subst j
      simp [hd,hd.le]⟩⟩

theorem singleton (y : Field α q) (hd : 0 < d) : Function.Injective (one y hd) := by
  classical
  rintro (_|i) (_|j) e
  · rfl
  · have := congrFun (congrArg Subtype.val e) j
    simp [one] at this
  · have := congrFun (congrArg Subtype.val e) i
    simp [one] at this
  · have := congrFun (congrArg Subtype.val e) i
    simpa [one] using this

theorem absolute [Fintype α] (y z : Field α q) (hd : 0 < d)
    (h : stores y d k) : stores z d (2^k-1) := by
  classical
  obtain ⟨enc⟩ := h
  have b := Fintype.card_le_of_injective (enc ∘ one y hd) (enc.injective.comp (singleton y hd))
  simp at b
  have u : Fintype.card α ≤ 2^k-1 := by omega
  have e : Fintype.card (α → Bool) ≤ Fintype.card (Fin (2^k-1) → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) u
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨(⟨Subtype.val,Subtype.val_injective⟩ : Mask z d ↪ _).trans pack⟩

def vertices (b : α ↪ Corner q) (a : ℝ) : Field α q :=
  fun i j => if b i j then a else -a

theorem sparse [Fintype α] (b : α ↪ Corner q) (hd : 0 < d) :
    Nat.card (Mask (vertices b d) d) = Fintype.card α + 1 := by
  classical
  have s : Function.Surjective (one (vertices b d) hd) := by
    intro p
    by_cases e : ∃ i, p.val i = true
    · obtain ⟨i,hi⟩ := e
      obtain ⟨c,w⟩ := p.property
      refine ⟨some i,Subtype.ext ?_⟩
      funext u
      rw [Bool.eq_iff_iff]
      simp only [one,decide_eq_true_eq]
      constructor
      · rintro rfl; exact hi
      · intro hu
        apply b.injective
        funext j
        have f := w i hi j
        have g := w u hu j
        cases a₁ : b i j <;> cases a₂ : b u j <;>
          simp [vertices,a₁,a₂] at f g ⊢ <;> linarith
    · push Not at e
      refine ⟨none,Subtype.ext ?_⟩
      funext i
      simp [one,e i]
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨singleton _ hd,s⟩)]
  simp

theorem dense [Fintype α] (b : α ↪ Corner q) (lo : 0 < δ) (hi : δ ≤ d) :
    Nat.card (Mask (vertices b (d-δ)) d) = 2^Fintype.card α := by
  classical
  have h (p : α → Bool) : fits (vertices b (d-δ)) d p := by
    refine ⟨fun _ => 0,?_⟩
    intro i _ j
    unfold vertices
    split <;> constructor <;> linarith
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [h]

theorem attain (k : ℕ) (lo : 0 < δ) (hi : δ ≤ d) :
    ∃ y z : Field (Fin (2^k-1)) k, (∀ i j, |z i j-y i j| = δ) ∧
      (∀ r, stores y d r ↔ k ≤ r) ∧ (∀ r, stores z d r ↔ 2^k-1 ≤ r) := by
  have bound : Fintype.card (Fin (2^k-1)) ≤ Fintype.card (Corner k) := by simp [Corner]
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨vertices b d,vertices b (d-δ),?_,?_,?_⟩
  · intro i j
    unfold vertices
    split <;> ring_nf <;> simp [abs_of_pos lo]
  · intro r
    rw [capacity,sparse b (lo.trans_le hi),Fintype.card_fin,Nat.sub_add_cancel (by
      exact Nat.one_le_pow _ _ (by decide))]
    exact pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)
  · intro r
    rw [capacity,dense b lo hi,Fintype.card_fin]
    exact pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)

end
end DeepThought.PhaseLimit
