import PulsePackingLimit
namespace DeepThought.PulseBox
open DeepThought.PulsePackingLimit Real
noncomputable section
variable {M : Type} {m : ℕ} {T r : ℝ}

abbrev Times (m : ℕ) := Fin m → ℝ

structure Robust (T r : ℝ) (c : M → Times m) (D : Times m → M) : Prop where
  positive : 0 < r
  inside : ∀ a i, r ≤ c a i ∧ c a i + r ≤ T
  read : ∀ a t, (∀ i, |t i - c a i| < r) → D t = a

theorem capacity [Fintype M] {c : M → Times m} {D : Times m → M}
    (h : Robust T r c D) (q : ℕ) (small : T < 2*r*(q+1)) :
    Fintype.card M ≤ q^m := by
  have hr := h.positive
  let w := T / (q+1:ℝ)
  have eq : w * (q+1:ℝ) = T := div_mul_cancel₀ _ (by positivity)
  have cell (a : M) (i : Fin m) :
      ∃ j : Fin q, |w*(j.val+1:ℝ) - c a i| < r := by
    obtain ⟨l,u⟩ := h.inside a i
    have hw : 0 < w := div_pos (by linarith) (by positivity)
    have tiny : w < 2*r := (div_lt_iff₀ (by positivity : 0 < (q:ℝ)+1)).mpr small
    let x := (c a i-r)/w
    have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
    have lo := (le_div_iff₀ (by positivity : 0 < w)).mp (Nat.floor_le hx)
    have hi := (div_lt_iff₀ (by positivity : 0 < w)).mp (Nat.lt_floor_add_one x)
    have bound : ⌊x⌋₊ < q := by
      by_contra! bad
      have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad : (q:ℝ) ≤ ⌊x⌋₊) (by positivity : 0 ≤ w)
      linarith
    -- The first grid point strictly above the lower endpoint lies inside.
    exact ⟨⟨⌊x⌋₊,bound⟩, by simp only [abs_lt]; constructor <;> linarith⟩
  choose f hf using cell
  have inj : Function.Injective f := by
    intro a b e
    exact (h.read a _ (hf a)).symm.trans (by rw [e]; exact h.read b _ (hf b))
  simpa using Fintype.card_le_of_injective f inj

theorem parallel (m n : ℕ) :
    ∃ c : (Fin m → Words n) → Times m,
      Robust π (π/2^(n+1)) c (fun t i => decoder n (t i)) := by
  obtain ⟨s,h⟩ := attain n
  refine ⟨fun a i => s (a i), h.positive (fun _ => false), ?_, ?_⟩
  · intro a i
    obtain ⟨l,u⟩ := inside h (a i)
    exact ⟨sub_nonneg.mp l,u⟩
  · intro a t ht
    funext i
    have z := (h.valid (a i) _ (ht i)).2.2
    simpa using z

theorem gridCode [Nonempty M] (hT : 0 < T) (q : ℕ) (hq : 0 < q)
    (f : M → Fin m → Fin q) (hf : Function.Injective f) :
    ∃ c : M → Times m, ∃ D, Robust T (T/(2*q)) c D := by
  classical
  let s := T / (2*q)
  have hs : 0 < s := by unfold s; positivity
  have eq : s * (2*q) = T := div_mul_cancel₀ _ (by positivity)
  let c (a : M) (i : Fin m) := s * (2*(f a i).val + 1)
  let read (t : Times m) (a : M) := ∀ i, |t i - c a i| < s
  have unique (t : Times m) (a b : M) (ha : read t a) (hb : read t b) : a = b := by
    apply hf
    funext i
    have step (u v : M) (hu : read t u) (hv : read t v) : (f u i).val ≤ (f v i).val := by
      by_contra! e
      have g : ((f v i).val:ℝ)+1 ≤ (f u i).val := by exact_mod_cast e
      have l := (abs_lt.mp (hu i)).1
      have r' := (abs_lt.mp (hv i)).2
      unfold c at l r'
      linarith [mul_le_mul_of_nonneg_left g hs.le]
    exact Fin.ext (le_antisymm (step a b ha hb) (step b a hb ha))
  refine ⟨c, fun t => if e : ∃ a, read t a then e.choose else Classical.arbitrary M, hs, ?_, ?_⟩
  · intro a i
    have b : ((f a i).val:ℝ)+1 ≤ q := by exact_mod_cast (f a i).isLt
    unfold c
    constructor
    · nlinarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) (f a i).val)]
    · linarith [mul_le_mul_of_nonneg_left b hs.le]
  · intro a t ht
    have e : ∃ b, read t b := ⟨a,ht⟩
    rw [dite_eq_left e]
    exact unique t _ _ e.choose_spec ht

theorem twoInputs :
    (∃ c : Words 7 → Times 2, ∃ D, Robust π (π/24) c D) ∧
    (∀ (r : ℝ) (c : Words 7 → Times 2) D, Robust π r c D → r ≤ π/24) := by
  constructor
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Words 7) ≤ Fintype.card (Fin 2 → Fin 12) by norm_num [Words])
    have z := gridCode pi_pos 12 (by decide) f f.injective
    norm_num at z
    exact z
  · intro r c D h
    by_contra! e
    have u := capacity h 11 (by push_cast; linarith)
    norm_num [Words] at u

end
end DeepThought.PulseBox
