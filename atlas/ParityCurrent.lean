import HiddenCurrent
namespace DeepThought.ParityCurrent
open Finset Real DeepThought.HiddenCurrent
noncomputable section
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
def parity (w : Word n) := decide ((∑ j, if w j then 1 else 0 : ℕ) % 2 = 1)
def flip (i : Fin n) (w : Word n) := Function.update w i (!w i)

theorem twice (i : Fin n) : Function.Involutive (flip i) := by
  intro w; funext j; by_cases h : j = i <;> simp [flip,h]

theorem opposite (i : Fin n) (w : Word n) : parity (flip i w) = !(parity w) := by
  have eq : (∑ j ∈ univ.erase i, if flip i w j then 1 else 0 : ℕ) =
      ∑ j ∈ univ.erase i, if w j then 1 else 0 := by
    apply sum_congr rfl; intro j h; simp [flip,(mem_erase.mp h).1]
  unfold parity
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => if w j then 1 else 0) (mem_univ i),eq]
  generalize (∑ j ∈ univ.erase i, if w j then 1 else 0 : ℕ) = k
  have a : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have b : (k+1)%2 = 1 - k%2 := by omega
  rw [show flip i w i = !w i by simp [flip]]
  cases h : w i <;> rcases a with z|z <;> simp [b,z]

/-- Any score invariant under one coordinate flip sees exactly the
average of the two route weights, independently of the route bias. -/
theorem cancel (i : Fin n) (g : Word n → ℝ) (h : ∀ w, g (flip i w) = g w)
    (f : Bool → ℝ) :
    (∑ w, g w * f (parity w)) = (∑ w, g w) * (f false + f true) / 2 := by
  have e := Equiv.sum_comp (twice i).toPerm (fun w => g w * f (parity w))
  change (∑ w, g (flip i w) * f (parity (flip i w))) = _ at e
  have d : (∑ w, g (flip i w) * f (parity (flip i w))) +
      (∑ w, g w * f (parity w)) = (∑ w, g w) * (f false + f true) := by
    rw [← sum_add_distrib,sum_mul]
    apply sum_congr rfl; intro w _
    rw [h,opposite]; cases parity w <;> simp <;> ring
  rw [e] at d; linarith

def prob (t : ℝ) (x y : Bool) (w : Word n) :=
  2 * route t x y (parity w) / (2:ℝ)^n

theorem observe (i : Fin n) (g : Word n → ℝ) (h : ∀ w, g (flip i w) = g w)
    (t : ℝ) (x y : Bool) :
    (∑ w, g w * prob t x y w) = (∑ w, g w) * visible x y / (2:ℝ)^n := by
  unfold prob
  rw [cancel i g h (fun k => 2 * route t x y k / (2:ℝ)^n),← marginal t x y]
  ring

theorem total (i : Fin n) (t : ℝ) (x y : Bool) :
    (∑ w : Word n, prob t x y w) = visible x y := by
  have h := observe i (fun _ => 1) (fun _ => rfl) t x y
  simp [Word] at h
  rw [h]

def contribution (t : ℝ) (w : Word n) :=
  let a := pi0 true * prob t true false w
  let b := pi0 false * prob t false true w
  (a-b) * log (a/b)

theorem resolved (i : Fin n) (t : ℝ) :
    (∑ w : Word n, contribution t w) = production t := by
  have term (w : Word n) : contribution t w = 2 * cost t (parity w) / (2:ℝ)^n := by
    have a : pi0 true * prob t true false w = 2*fwd t (parity w)/(2:ℝ)^n := by
      unfold prob fwd; ring
    have b : pi0 false * prob t false true w = 2*rev t (parity w)/(2:ℝ)^n := by
      unfold prob rev; ring
    unfold contribution; dsimp only
    rw [a,b,div_div_div_cancel_right₀ (by positivity : (2:ℝ)^n ≠ 0),
        mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    unfold cost; ring
  have c := cancel i (fun _ => 1) (fun _ => rfl) (cost t)
  simp [Word] at c
  simp_rw [term]
  rw [← sum_div,← mul_sum,c]
  unfold production
  field_simp
  ring

theorem blindSpot (i : Fin n) (M : ℝ) :
    ∃ t : ℝ, M < ∑ w : Word n, contribution t w ∧
      ∀ (j : Fin n) (g : Word n → ℝ), (∀ w, g (flip j w) = g w) →
      ∀ x y : Bool, (∑ w, g w * prob t x y w) = ∑ w, g w * prob 0 x y w := by
  obtain ⟨t,ht,_⟩ := noCeiling M
  refine ⟨t,by rwa [resolved i],?_⟩
  intro j g h x y
  rw [observe j g h,observe j g h]
theorem recover (i : Fin n) (t : ℝ) (x y k : Bool) :
    (∑ w : Word n, if parity w = k then prob t x y w else 0) = route t x y k := by
  have c := cancel i (fun _ => 1)
    (fun _ => rfl) (fun z => if z = k then 2 * route t x y z / (2:ℝ)^n else 0)
  simp only [one_mul] at c
  unfold prob
  rw [c]
  cases k <;> simp [Word] <;> field_simp <;> ring

def merged (n : ℕ) (t : ℝ) (x y k : Bool) :=
  ∑ w : Word n, if parity w = k then prob t x y w else 0

theorem sufficient (i : Fin n) (t : ℝ) :
    (∑ k : Bool,
      let a := pi0 true * merged n t true false k
      let b := pi0 false * merged n t false true k
      (a-b)*log (a/b)) = ∑ w : Word n, contribution t w := by
  rw [resolved i,Fintype.sum_bool]
  unfold merged
  simp only [recover i]
  rfl

/-- One path in an observation tree. Each event can ignore a different
coordinate. Its choice may depend on the transcript up to that node. -/
structure Event (n : ℕ) where
  nextState : Bool
  score : Word n → ℝ
  missing : Fin n
  unchanged : ∀ w, score (flip missing w) = score w

def history (t : ℝ) (x : Bool) : List (Event n) → ℝ
  | [] => 1
  | e :: es => (∑ w, e.score w * prob t x e.nextState w) * history t e.nextState es

theorem allTimes (t u : ℝ) (x : Bool) (es : List (Event n)) :
    history t x es = history u x es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [history,history,observe e.missing _ e.unchanged,
        observe e.missing _ e.unchanged,ih]

end
end DeepThought.ParityCurrent
