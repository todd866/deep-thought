import SelectorRing
namespace DeepThought.SelectorTolerance
open Finset DeepThought.SelectorHistory DeepThought.SelectorRing
noncomputable section
variable {t : ℕ} {X : Type} [Fintype X]
def recovered (P : X → ℝ) (f : X → Track t) (r : Track t) :=
  ∑ x, if f x = r then P x else 0
def Close (P : X → ℝ) (f : X → Track t) (q : Bool → ℝ) (δ : ℝ) :=
  ∀ r, |recovered P f r - mass q r| ≤ δ * mass q r

variable (P : X → ℝ) (q : Bool → ℝ) (δ : ℝ)

theorem decoding (f : X → Track t) (h : Close P f q δ) (pos : ∀ b, 0 < q b)
    (small : δ < 1) (size : Fintype.card X ≤ 2^t) :
    Function.Bijective f ∧ ∀ x, |P x - mass q (f x)| ≤ δ * mass q (f x) := by
  have on : Function.Surjective f := by
    intro r
    by_contra! no
    have a := h r
    have v : 0 < mass q r := prod_pos fun i _ => pos _
    simp [recovered,no,abs_of_pos v] at a
    nlinarith
  have b := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨on, le_antisymm (by simpa [Track] using size) (Fintype.card_le_of_surjective f on)⟩
  refine ⟨b,fun x => ?_⟩
  have u := h (f x)
  unfold recovered at u
  rw [sum_eq_single x] at u
  · simpa using u
  · intro y _ ne
    exact ite_eq_right (fun e => ne (b.1 e))
  simp

theorem separated {a b u v z : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (norm : a+b = 1) (gap : δ < |a-b|) (link : u*b = a*v)
    (first : |z-u| ≤ δ*u) (second : |z-v| ≤ δ*v) : False := by
  have L := abs_le.mp first
  have R := abs_le.mp second
  have d : |u-v| ≤ δ*(u+v) := by rw [abs_le]; constructor <;> nlinarith
  have hv : 0 < v := pos_of_mul_pos_right (link ▸ mul_pos hu hb) ha.le
  have e : (a-b)*(u+v) = u-v := by nlinarith
  rw [← e,abs_mul,abs_of_pos (add_pos hu hv)] at d
  exact (mul_lt_mul_of_pos_right gap (add_pos hu hv)).not_ge d

variable (F : X → X) (read : X → Bool)
theorem repeatRead (pos : ∀ b, 0 < q b) (norm : q true + q false = 1)
    (gap : δ < |q true - q false|) (inv : ∀ x, P (F x) = P x)
    (size : Fintype.card X ≤ 2^(t+1))
    (h : Close P (history (t := t+1) F read) q δ) (x : X) :
    read (F^[t+1] x) = read x := by
  have small : δ < 1 := gap.trans (abs_lt.mpr (by constructor <;> linarith [pos true,pos false]))
  obtain ⟨_,d⟩ := decoding P q δ _ h pos small size
  have e := shiftProduct (t := t) q F read x
  have k := d (F x)
  rw [inv] at k
  have u : 0 < mass q (history (t := t+1) F read x) := prod_pos fun i _ => pos _
  by_contra ne
  apply separated δ (pos (read x)) (pos (read (F^[t+1] x))) u _ _ e (d x) k
  · cases a : read x <;> cases b : read (F^[t+1] x) <;> rw [a,b] at ne <;> (first | contradiction | linarith)
  cases a : read x <;> cases b : read (F^[t+1] x) <;> rw [a,b] at ne <;> try contradiction
  · rwa [abs_sub_comm]
  exact gap

theorem repeatState (pos : ∀ b, 0 < q b) (norm : q true + q false = 1)
    (gap : δ < |q true - q false|) (inv : ∀ x, P (F x) = P x)
    (size : Fintype.card X ≤ 2^(t+1))
    (h : Close P (history (t := t+1) F read) q δ) (x : X) : F^[t+1] x = x := by
  have small : δ < 1 := gap.trans (abs_lt.mpr (by constructor <;> linarith [pos true,pos false]))
  apply (decoding P q δ _ h pos small size).1.1
  funext j
  unfold history
  rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  exact repeatRead P q δ F read pos norm gap inv size h _

def score (r y : Track t) := ∏ i, (probe (r i) (y i) : ℝ)

theorem errorIdentity (f : X → Track t) (r : Track t) :
    (recovered P f r - mass q r) * 2^t =
    ∑ y, (law P f y - law (mass q) id y) * score r y := by
  unfold recovered score
  simp_rw [sub_mul,sum_sub_distrib]
  rw [extract,extract]
  simp

theorem fromVisible (f : X → Track t)
    (err : ∀ r : Track t, ∑ y, |law P f y - law (mass q) id y| * |score r y| ≤
        δ * mass q r * 2^t) : Close P f q δ := by
  intro r
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^t),← abs_mul,errorIdentity,
    abs_of_pos (by positivity : (0:ℝ) < 2^t)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  exact err r

theorem observedReturn (pos : ∀ b, 0 < q b) (norm : q true + q false = 1)
    (gap : δ < |q true - q false|) (inv : ∀ x, P (F x) = P x)
    (size : Fintype.card X ≤ 2^(t+1))
    (err : ∀ r : Track (t+1), ∑ y, |law P (history (t := t+1) F read) y -
        law (mass q) id y| * |score r y| ≤ δ * mass q r * 2^(t+1)) (x : X) :
    F^[t+1] x = x :=
  repeatState P q δ F read pos norm gap inv size (fromVisible P q δ _ err) x
end
end DeepThought.SelectorTolerance
