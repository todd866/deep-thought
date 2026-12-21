import Mathlib
namespace DeepThought.SelectorReuse
open Finset
variable {X C : Type}
def Keeps (code : X → C) (d : X → X → Bool) :=
  ∀ x y u v, code x = code u → code y = code v → d x y = d u v

theorem rows (code : X → C) (d : X → X → Bool) (sym : ∀ x y, d x y = d y x) :
    Keeps code d ↔ ∀ x u, code x = code u → d x = d u := by
  constructor
  · intro h x u e
    funext y
    exact h x y u y e rfl
  intro h x y u v a b
  rw [h x u a,sym u y,h y v b,sym v u]

theorem capacity [DecidableEq (X → Bool)] [Fintype X] [Fintype C] (code : X → C) (d : X → X → Bool)
    (h : Keeps code d) : (univ.image d).card ≤ Fintype.card C := by
  classical
  by_cases ne : Nonempty X
  · let g := Function.invFun code
    have sub : univ.image d ⊆ univ.image (fun c => d (g c)) := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨code x,mem_univ _,?_⟩
      funext z
      exact h _ _ _ _ (Function.invFun_eq ⟨x,rfl⟩) rfl
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have : IsEmpty X := not_nonempty_iff.mp ne
  simp

abbrev W := Fin 8
def A : W → ℕ := ![1,1,3,3,1,5,3,7]
def B : W → ℕ := ![0,2,2,4,2,4,4,6]
def agree : W → Bool := ![true,false,true,false,false,true,false,true]
def pick (x y : W) := decide (A x * A y > B x * B y)
def five : W → Fin 5 := ![0,1,2,3,1,4,3,4]
def six : W → Fin 6 := ![0,1,2,3,1,4,3,5]
def score (f : W → ℕ) (xs : List W) := (xs.map f).prod
def choose (xs : List W) := decide (score A xs > score B xs)

theorem single : ∀ x, agree x = decide (A x > B x) := by decide

theorem conflict : agree 0 = agree 2 ∧ pick 0 1 ≠ pick 2 1 := by decide

theorem fiveWorks : Keeps five pick := by
  apply (rows five pick (by intro x y; unfold pick; rw [mul_comm (A x),mul_comm (B x)])).mpr
  have e : ∀ x u, five x = five u → ∀ y, pick x y = pick u y := by decide
  exact fun x u a => funext (e x u a)

def reps : Fin 5 → W := ![0,1,2,3,5]
theorem fiveNeeded [Fintype C] (code : W → C) (h : Keeps code pick) :
    5 ≤ Fintype.card C := by
  have sep : ∀ i j, (∀ y, pick (reps i) y = pick (reps j) y) → i = j := by decide
  have inj : Function.Injective (fun i => code (reps i)) :=
    fun i j e => sep i j fun y => h _ y _ y e rfl
  simpa using Fintype.card_le_of_injective _ inj

def reusable (code : W → C) :=
  ∀ xs ys : List W, xs.map code = ys.map code → choose xs = choose ys

theorem sixWorks : reusable six := by
  have eq : ∀ x y, six x = six y → A x = A y ∧ B x = B y := by decide
  have aux (xs ys : List W) (h : xs.map six = ys.map six) :
      score A xs = score A ys ∧ score B xs = score B ys := by
    induction xs generalizing ys with
    | nil => simp_all [score]
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at h
        obtain ⟨a,b⟩ := eq x y h.1
        obtain ⟨c,d⟩ := ih ys h.2
        unfold score at *
        simp [a,b,c,d]
  intro xs ys e
  unfold choose
  rw [(aux xs ys e).1,(aux xs ys e).2]

def reps6 : Fin 6 → W := ![0,1,2,3,5,7]
def tests : Fin 9 → List W := ![[0],[1],[2],[3],[4],[5],[6],[7],[2,3,3]]
theorem sixNeeded [Fintype C] (code : W → C) (h : reusable code) :
    6 ≤ Fintype.card C := by
  have sep : ∀ i j, (∀ y, choose (reps6 i :: tests y) =
      choose (reps6 j :: tests y)) → i = j := by decide
  have inj : Function.Injective (fun i => code (reps6 i)) := by
    intro i j e
    apply sep
    intro y
    exact h _ _ (by simp only [List.map_cons]; rw [show code (reps6 i) = code (reps6 j) from e])
  simpa using Fintype.card_le_of_injective _ inj

/-- Count equally weighted noise strings giving y when the forced ones are x. -/
def ways (x y : W) : ℕ :=
  ∑ z : W, if x.val ||| z.val = y.val then 1 else 0

theorem counts : ∀ y : W, A y = ways 0 y + ways 5 y + ways 2 y ∧
    B y = ways 4 y + ways 2 y + ways 1 y := by
  simp only [ways,Fin.sum_univ_succ]
  decide

theorem noTie (xs : List W) (h : xs ≠ []) : score A xs ≠ score B xs := by
  have e : ∀ x, A x % 2 = 1 ∧ B x % 2 = 0 := by decide
  have u (ys : List W) : score A ys % 2 = 1 := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      change A x * score A ys % 2 = 1
      rw [Nat.mul_mod,(e x).1,ih]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have v : score B (x :: xs) % 2 = 0 := by
      change B x * score B xs % 2 = 0
      rw [Nat.mul_mod,(e x).2,zero_mul]; rfl
    intro eq
    have a := u (x::xs)
    rw [eq,v] at a
    contradiction

theorem fourth : five 5 = five 7 ∧ choose [5,2,3,3] ≠ choose [7,2,3,3] := by decide

def grouped (f : W → ℕ) (b : Bool) := ∑ x, if agree x = b then f x else 0

theorem totals :
    (∑ x, ∑ y, max (A x * A y) (B x * B y)) = 708 ∧
    (∑ i, ∑ j, max (grouped A i * grouped A j) (grouped B i * grouped B j)) = 688 := by
  simp only [grouped,Fintype.sum_bool,Fin.sum_univ_succ]
  decide
theorem threeWorks : ∀ x y z a b c : W, five x = five a → five y = five b →
    five z = five c → choose [x,y,z] = choose [a,b,c] := by
  have one : ∀ x a y z : W, five x = five a → choose [x,y,z] = choose [a,y,z] := by
    decide +kernel
  have flip (x y z : W) : choose [x,y,z] = choose [y,z,x] := by
    simp only [choose,score,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show A x * (A y * (A z * 1)) = A y * (A z * (A x * 1)) by ring,
      show B x * (B y * (B z * 1)) = B y * (B z * (B x * 1)) by ring]
  intro x y z a b c hx hy hz
  rw [one x a y z hx,flip a y z,one y b z a hy,flip b z a,one z c a b hz,flip c a b]
end DeepThought.SelectorReuse
