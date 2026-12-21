import RankParity
namespace DeepThought.ParityEnergy
open DeepThought.RankParity
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable {C : Finset (I → Bool)}

theorem balance (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (E : (I → Bool) → ℝ) (i : I) (omitBit : ∀ x, E (RankParity.flip i x) = E x) :
    ∑ x ∈ C, E x = ∑ x ∈ Cᶜ, E x := by
  obtain ⟨s,e⟩ := injectComplement h i
  have a : C.image (RankParity.flip i) = Cᶜ := Finset.eq_of_subset_of_card_le s (by
    rw [e,Finset.card_compl]; omega)
  rw [← a,Finset.sum_image (twice i).injective.injOn]
  simp only [omitBit]

theorem sumBalance (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (E : J → (I → Bool) → ℝ) (miss : ∀ j, ∃ i, ∀ x, E j (RankParity.flip i x) = E j x) :
    ∑ x ∈ C, ∑ j, E j x = ∑ x ∈ Cᶜ, ∑ j, E j x := by
  rw [Finset.sum_comm,Finset.sum_comm (s := Cᶜ)]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i,w⟩ := miss j
  exact balance h full (E j) i w

theorem noGap (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (E : J → (I → Bool) → ℝ) (miss : ∀ j, ∃ i, ∀ x, E j (RankParity.flip i x) = E j x)
    (ground : ∀ x ∈ C, ∑ j, E j x = 0) (excited : ∀ x ∉ C, 0 < ∑ j, E j x) : False := by
  have eq := sumBalance h full E miss
  have z := Finset.sum_eq_zero ground
  have ne : (Cᶜ : Finset (I → Bool)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl]
    have p := Fintype.card_pos (α := I → Bool)
    omega
  have u := Finset.sum_pos (s := Cᶜ) (fun x hx => excited x (Finset.mem_compl.mp hx)) ne
  linarith

def Supported (S : Finset I) (f : (I → Bool) → ℝ) :=
  ∀ i ∉ S, ∀ x, f (RankParity.flip i x) = f x

-- A hidden bit selects one of two additive energy functions.
theorem needsCover (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (E : Bool → J → (I → Bool) → ℝ) (S : Bool → J → Finset I)
    (locality : ∀ b j, Supported (S b j) (E b j))
    (ground : ∀ x ∈ C, ∃ b, ∑ j, E b j x = 0)
    (excited : ∀ x ∉ C, ∀ b, 0 < ∑ j, E b j x) :
    ∃ j k, S false j ∪ S true k = Finset.univ := by
  by_contra! bad
  let F := fun p : J × J => fun x => E false p.1 x * E true p.2 x
  have m (p : J × J) : ∃ i, ∀ x, F p (RankParity.flip i x) = F p x := by
    have missing : ∃ i, i ∉ S false p.1 ∪ S true p.2 := by
      by_contra! allIn
      exact bad p.1 p.2 (Finset.eq_univ_of_forall allIn)
    obtain ⟨i,hi⟩ := missing
    simp only [Finset.mem_union,not_or] at hi
    exact ⟨i,fun x => by unfold F; rw [locality false _ i hi.1,locality true _ i hi.2]⟩
  have factor (x : I → Bool) : ∑ p, F p x = (∑ j, E false j x)*(∑ j, E true j x) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [F,Finset.mul_sum]
  apply noGap h full F m
  · intro x hx
    obtain ⟨b,w⟩ := ground x hx
    rw [factor]
    cases b <;> simp [w]
  · intro x hx
    rw [factor]
    exact mul_pos (excited x hx _) (excited x hx _)

theorem lower (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (E : Bool → J → (I → Bool) → ℝ) (S : Bool → J → Finset I)
    (locality : ∀ b j, Supported (S b j) (E b j))
    (ground : ∀ x ∈ C, ∃ b, ∑ j, E b j x = 0)
    (excited : ∀ x ∉ C, ∀ b, 0 < ∑ j, E b j x)
    (k : ℕ) (small : ∀ b j, (S b j).card ≤ k) : Fintype.card I ≤ 2*k := by
  obtain ⟨j,l,e⟩ := needsCover h full E S locality ground excited
  have w := Finset.card_union_le (S false j) (S true l)
  rw [e,Finset.card_univ] at w
  exact w.trans (by have := small false j; have := small true l; omega)

def part (A : Finset I) (x : I → Bool) (i : I) := if i ∈ A then x i else false

theorem splitRule (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (x : I → Bool) :
    x ∈ C ↔ (part Aᶜ x ∈ C ↔ (A.filter (fun i => x i = true)).card % 2 = 0) := by
  have e : mask (A.filter (fun i => x i = true)) (part Aᶜ x) = x := by
    funext i
    by_cases m : i ∈ A <;> cases z : x i <;> simp [part,mask,m,z]
  simpa only [e] using parity h full (A.filter (fun i => x i = true)) (part Aᶜ x)

def cost (C : Finset (I → Bool)) (A : Finset I) (b side : Bool) (x : I → Bool) : ℝ :=
  if side then
    if b = decide (part Aᶜ x ∈ C) then 0 else 1
  else
    if b = decide ((A.filter (fun i => x i = true)).card % 2 = 0) then 0 else 1

theorem localCost (A : Finset I) (b side : Bool) :
    Supported (if side then Aᶜ else A) (cost C A b side) := by
  intro i hi x
  cases side
  · simp only [Bool.false_eq_true,ite_false] at hi
    have e : A.filter (fun j => RankParity.flip i x j = true) = A.filter (fun j => x j = true) := by
      ext j
      by_cases z : j = i <;> simp [RankParity.flip,z,hi]
    simp [cost,e]
  · simp at hi
    have e : part Aᶜ (RankParity.flip i x) = part Aᶜ x := by
      funext j
      by_cases z : j = i <;> simp [part,RankParity.flip,z,hi]
    simp [cost,e]

theorem minimum (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (x : I → Bool) :
    min (∑ j, cost C A false j x) (∑ j, cost C A true j x) =
      if x ∈ C then 0 else 1 := by
  simp only [splitRule h full A x]
  by_cases a : part Aᶜ x ∈ C <;>
    by_cases b : (A.filter (fun i => x i = true)).card % 2 = 0 <;>
    norm_num [Fintype.sum_bool,cost,a,b]

noncomputable def weight (C : Finset (I → Bool)) (A : Finset I) (x : I → Bool) (β : ℝ) :=
  ∑ b, Real.exp (-β * ∑ j, cost C A b j x)

theorem thermal (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (x : I → Bool) (β : ℝ) :
    weight C A x β = if x ∈ C then 1 + Real.exp (-β)^2 else 2*Real.exp (-β) := by
  simp only [splitRule h full A x]
  have e : Real.exp (-(β * 2)) = Real.exp (-β)^2 := by
    rw [← neg_mul,mul_two,Real.exp_add,pow_two]
  by_cases a : part Aᶜ x ∈ C <;>
    by_cases b : (A.filter (fun i => x i = true)).card % 2 = 0 <;>
    norm_num [weight,Fintype.sum_bool,cost,a,b,e] <;> ring

theorem advantage (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (x y : I → Bool) (hx : x ∈ C) (hy : y ∉ C) (β : ℝ) :
    weight C A x β - weight C A y β = (1-Real.exp (-β))^2 := by
  rw [thermal h full,thermal h full,ite_eq_left hx,ite_eq_right hy]
  ring
end DeepThought.ParityEnergy
