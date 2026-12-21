import SlipWarm
namespace DeepThought.SlipEvents
open SlipWire SlipWarm Finset
open SlipReturn (Wire)
noncomputable section
variable {N : ℕ}

def beforePair (b : Fin 2) (x : Log N) (i : Fin N) : Fin 2 :=
  if h : i.val = 0 then b else (x ⟨i.val-1,by omega⟩).2

def edges (b : Fin 2) (x : Log N) : Finset (Fin N × Bool) :=
  univ.filter fun p => if p.2 then (x p.1).2 ≠ (x p.1).1
    else (x p.1).1 ≠ beforePair b x p.1

theorem binary (a x y : Fin 2) (h : (x ≠ a ↔ y ≠ a)) : x=y := by omega

theorem reconstruct (b : Fin 2) : Function.Injective (edges (N:=N) b) := by
  cases N with
  | zero => exact fun x y _ => funext fun i => Fin.elim0 i
  | succ n =>
    intro x y e
    funext i
    induction i using Fin.induction with
    | zero =>
      have l := Finset.ext_iff.mp e (0,false)
      have r := Finset.ext_iff.mp e (0,true)
      simp [edges,beforePair] at l r
      have a := binary b _ _ l
      rw [a] at r
      exact Prod.ext a (binary _ _ _ r)
    | succ i ih =>
      have l := Finset.ext_iff.mp e (i.succ,false)
      have r := Finset.ext_iff.mp e (i.succ,true)
      simp [edges,beforePair] at l r
      change ((x i.succ).1 ≠ (x i.castSucc).2 ↔ (y i.succ).1 ≠ (y i.castSucc).2) at l
      rw [ih] at l
      have a := binary _ _ _ l
      rw [a] at r
      exact Prod.ext a (binary _ _ _ r)

variable [NeZero N]
def events (u : Wire N) (a : Prep N) :=
  edges (u (Fin.last (2*N))) (capture (a,u)).2

theorem complete (u : Wire N) : Function.Bijective (events u) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Prep,pow_mul]; rw [← pow_mul,mul_comm N, pow_mul]; rfl⟩
  intro a b h
  have e : capture (a,u) = capture (b,u) := by
    apply Prod.ext
    · exact (observed _ (prepared a) u).trans (observed _ (prepared b) u).symm
    · exact reconstruct _ h
  exact (Prod.mk.inj ((SlipWarm.exact N).1 e)).1

theorem multiplicity (u : Wire N) (k : ℕ) :
    (univ.filter fun a => (events u a).card = k).card = Nat.choose (2*N) k := by
  let s := (univ : Finset (Fin N × Bool)).powersetCard k
  have eq : (univ.filter fun a => (events u a).card = k).image (events u) = s := by
    ext t
    simp only [mem_image,mem_filter,mem_univ,true_and,s,mem_powersetCard,subset_univ]
    constructor
    · rintro ⟨a,h,rfl⟩
      exact h
    · intro h
      obtain ⟨a,rfl⟩ := (complete u).2 t
      exact ⟨a,h,rfl⟩
  rw [← card_image_of_injective _ (complete u).1,eq]
  simp [s,card_powersetCard,mul_comm]
theorem side_bits (u : Wire N) (k m : ℕ) :
    Nonempty (↥(univ.filter fun a => (events u a).card = k) ↪ (Fin m → Bool)) ↔
      Nat.choose (2*N) k ≤ 2^m := by
  rw [← multiplicity u k, ← Fintype.card_coe,
      show 2^m = Fintype.card (Fin m → Bool) by simp]
  exact ⟨fun ⟨f⟩ => Fintype.card_le_of_injective f f.injective,
    Function.Embedding.nonempty_of_card_le⟩

theorem hundred (u : Wire 100) (m : ℕ) :
    Nonempty (↥(univ.filter fun a => (events u a).card = 100) ↪ (Fin m → Bool)) ↔
      196 ≤ m := by
  rw [side_bits]
  have lo : 2^195 < Nat.choose (2*100) 100 := by norm_num [Nat.choose_eq_factorial_div_factorial]
  have hi : Nat.choose (2*100) 100 ≤ 2^196 := by norm_num [Nat.choose_eq_factorial_div_factorial]
  constructor
  · intro h
    by_contra! lt
    exact (not_lt_of_ge (h.trans (Nat.pow_le_pow_right (by decide) (show m ≤ 195 by omega)))) lo
  · intro h
    exact hi.trans (Nat.pow_le_pow_right (by decide) h)
end
end DeepThought.SlipEvents
