import CollectiveGap
namespace DeepThought.TriangleVote
open DeepThought.CollectiveGap
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
abbrev Member (G : Type) := Fin 3 × G
abbrev Input (G : Type) := View (Member G)

def edge (p : (G × G) × Fin 3) : Member G × Member G :=
  let ((i,j),k) := p
  match k.val with
  | 0 => ((0,i),(1,j))
  | 1 => ((1,j),(2,i+j))
  | _ => ((2,i+j),(0,i))

def decode (e : Member G × Member G) : (G × G) × Fin 3 :=
  let ((k,a),(_,b)) := e
  match k.val with
  | 0 => ((a,b),0)
  | 1 => ((b-a,a),1)
  | _ => ((b,a-b),2)

omit [DecidableEq G] [Fintype G] in
theorem belongsOnce (p : (G × G) × Fin 3) : decode (edge p) = p := by
  rcases p with ⟨⟨i,j⟩,k⟩
  fin_cases k <;> simp [edge,decode]

def network (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] : Net (Member G) :=
  Finset.univ.image edge

theorem size : (network G).card = 3 * Fintype.card G ^ 2 := by
  unfold network
  rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective belongsOnce)]
  simp [pow_two,mul_comm]

theorem cross (k : Fin 3) (i j : G) :
    ((k,i),(k+1,j)) ∈ network G := by
  apply Finset.mem_image.mpr
  refine ⟨decode ((k,i),(k+1,j)),Finset.mem_univ _,?_⟩
  fin_cases k <;> simp [edge,decode,add_comm]

def vote (y : Input G) (p : G × G) :=
  y (edge (p,0)) ^^ y (edge (p,1)) ^^ y (edge (p,2))

omit [DecidableEq G] [Fintype G] in
theorem clean (c : Bool) (x : Member G → Bool) (p : G × G) : vote (labels c x) p = c := by
  have k : ∀ a b d e : Bool, ((a ^^ b ^^ d) ^^ (a ^^ d ^^ e) ^^ (a ^^ e ^^ b)) = a :=
    by decide
  exact k c (x (0,p.1)) (x (1,p.2)) (x (2,p.1+p.2))

def bad (y : Input G) (c : Bool) := Finset.univ.filter (fun p => vote y p ≠ c)
def read (y : Input G) := decide (2 * (bad y false).card > Fintype.card G ^ 2)

theorem bounded (c : Bool) (x : Member G → Bool) (y : Input G) :
    (bad y c).card ≤ (defects (network G) (labels c x) y).card := by
  apply le_trans _ (Finset.card_image_le (f := fun e => (decode e).1)
    (s := defects (network G) (labels c x) y))
  apply Finset.card_le_card
  intro p hp
  have wrong := (Finset.mem_filter.mp hp).2
  have existsBad : ∃ j, labels c x (edge (p,j)) ≠ y (edge (p,j)) := by
    by_contra! h
    apply wrong
    rw [← clean c x p]
    unfold vote
    rw [h,h,h]
  obtain ⟨j,hj⟩ := existsBad
  exact Finset.mem_image.mpr ⟨edge (p,j),Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(p,j),Finset.mem_univ _,rfl⟩,hj⟩, by rw [belongsOnce]⟩

theorem majority (t : ℕ) (safe : 2*t < Fintype.card G ^ 2)
    (c : Bool) (x : Member G → Bool) (y : Input G)
    (h : close (network G) t (labels c x) y) : read y = c := by
  have a := (bounded c x y).trans h
  have s : (bad y false).card + (bad y true).card = Fintype.card G ^ 2 := by
    simpa [bad,pow_two] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun p => vote y p ≠ false)
  unfold read
  cases c <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega

def colour (u : Member G) : Bool := decide (u.1 = 2)

theorem obstruction : (mono (network G) colour).card ≤ Fintype.card G ^ 2 := by
  have inc : mono (network G) colour ⊆
      Finset.univ.image (fun p : G × G => edge (p,0)) := by
    intro e h
    obtain ⟨m,d⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨p,k⟩,_,rfl⟩ := Finset.mem_image.mp m
    fin_cases k
    · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    · contradiction
    · contradiction
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp [pow_two]))

theorem optimal (t : ℕ) : remembers (network G) t ↔ 2*t < Fintype.card G ^ 2 := by
  constructor
  · intro h
    exact lt_of_lt_of_le ((exactThreshold _ _).mp h colour) obstruction
  · intro h
    exact ⟨read,majority t h⟩

/-- The vote channel admits any pattern of failed triangles. Flip just
the AB link of each chosen triangle. -/
def disturb (y : Input G) (s : Finset (G × G)) : Input G :=
  fun e => if (decode e).1 ∈ s ∧ (decode e).2 = 0 then !(y e) else y e

theorem flips (c : Bool) (x : Member G → Bool) (s : Finset (G × G)) :
    bad (disturb (labels c x) s) c = s := by
  ext p
  have t := clean c x p
  simp only [vote] at t
  have neg : ∀ a b d : Bool, ((!a) ^^ b ^^ d) ≠ (a ^^ b ^^ d) := by decide
  by_cases h : p ∈ s
  · have d := ne_of_ne_of_eq (neg (labels c x (edge (p,0)))
      (labels c x (edge (p,1))) (labels c x (edge (p,2)))) t
    simpa [bad,vote,disturb,belongsOnce,h] using d
  · simpa [bad,vote,disturb,belongsOnce,h] using t

theorem cost (y : Input G) (s : Finset (G × G)) :
    close (network G) s.card y (disturb y s) := by
  have sub : defects (network G) y (disturb y s) ⊆ s.image (fun p => edge (p,0)) := by
    intro e h
    obtain ⟨m,d⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨p,k⟩,_,rfl⟩ := Finset.mem_image.mp m
    have cond : p ∈ s ∧ k = 0 := by
      by_contra ne
      exact d (by simp [disturb,belongsOnce,ne])
    exact Finset.mem_image.mpr ⟨p,cond.1,by rw [cond.2]⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- A row of q binary votes sends one message before seeing the rest.
The final reader receives even the exact count of all other positive votes. -/
def countsCorrectly {A : Type} (q m : ℕ) (send : Fin (q+1) → A)
    (finish : A → ℕ → Bool) :=
  ∀ i k, k + q ≤ 2*m+1 → finish (send i) k = decide (m < i.val + k)

theorem keepMargin {q m : ℕ} (small : q ≤ m+1) {A : Type}
    (send : Fin (q+1) → A) (finish : A → ℕ → Bool)
    (h : countsCorrectly q m send finish) : Function.Injective send := by
  have reject (i j : Fin (q+1)) (lt : i.val < j.val) (eq : send i = send j) : False := by
    let k := m - i.val
    have bound : k + q ≤ 2*m+1 := by unfold k; omega
    have a := h i k bound
    rw [eq,h j k bound] at a
    have l : m < j.val + k := by unfold k; omega
    have r : ¬m < i.val + k := by unfold k; omega
    simp [l,r] at a
  intro i j e
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact (reject i j a e).elim
  · exact Fin.ext a
  · exact (reject j i a e.symm).elim

theorem rowBudget (q m b : ℕ) (small : q ≤ m+1) :
    (∃ (send : Fin (q+1) → (Fin b → Bool)), ∃ finish, countsCorrectly q m send finish)
      ↔ q+1 ≤ 2^b := by
  constructor
  · rintro ⟨send,finish,h⟩
    simpa using Fintype.card_le_of_injective send (keepMargin small send finish h)
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (q+1)) ≤ Fintype.card (Fin b → Bool) by simpa using h)
    refine ⟨f,fun a k => decide (m < (Function.invFun f a).val + k),?_⟩
    intro i k _
    simp [Function.leftInverse_invFun f.injective i]
end
end DeepThought.TriangleVote
