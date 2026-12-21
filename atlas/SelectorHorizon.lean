import SelectorRing
namespace DeepThought.SelectorHorizon
open Finset DeepThought.SelectorHistory DeepThought.SelectorRing
noncomputable section
variable {X : Type} [Fintype X] (F : X → X) (r : X → Bool)
def traceAt (n : ℕ) (x : X) : Track n := history F r x
def words (n : ℕ) := univ.image (traceAt F r n)
def dropLast {n : ℕ} (u : Track (n+1)) : Track n := fun i => u i.castSucc

omit [Fintype X] in
theorem truncate {n m : ℕ} (le : n ≤ m) {x y : X}
    (h : traceAt F r m x = traceAt F r m y) : traceAt F r n x = traceAt F r n y := by
  funext i
  exact congrFun h (i.castLE le)

theorem projection (n : ℕ) : (words F r (n+1)).image dropLast = words F r n := by
  rw [words,image_image]
  rfl

def Stable (n : ℕ) := ∀ x y, traceAt F r n x = traceAt F r n y →
    traceAt F r (n+1) x = traceAt F r (n+1) y

theorem growth (n : ℕ) (h : ¬ Stable F r n) :
    (words F r n).card < (words F r (n+1)).card := by
  rw [← projection F r n]
  apply lt_of_le_of_ne card_image_le
  intro e
  have inj := card_image_iff.mp e
  apply h
  intro x y a
  exact inj (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y)) a

omit [Fintype X] in
theorem permanent {n : ℕ} (h : Stable F r n) (m : ℕ) {x y : X}
    (a : traceAt F r n x = traceAt F r n y) :
    traceAt F r m x = traceAt F r m y := by
  have s (k : ℕ) : traceAt F r n (F^[k] x) = traceAt F r n (F^[k] y) := by
    induction k with
    | zero => exact a
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      funext i
      have b := congrFun (h _ _ ih) i.succ
      simpa only [traceAt,history,Fin.val_succ,Function.iterate_succ_apply] using b
  funext i
  exact congrFun (h _ _ (s i.val)) 0

variable (P Q : X → ℝ)
def same (n : ℕ) := ∀ y, law P (traceAt F r n) y = law Q (traceAt F r n) y

theorem fiber {n : ℕ} (h : same F r P Q n) (u : Track n) :
    (∑ x, if traceAt F r n x = u then P x else 0) =
      ∑ x, if traceAt F r n x = u then Q x else 0 := by
  have e := extract P (traceAt F r n) u
  rw [show law P (traceAt F r n) = law Q (traceAt F r n) from funext h,extract] at e
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) e.symm

theorem integrate {n : ℕ} (h : same F r P Q n) (g : X → ℝ)
    (fixed : ∀ x y, traceAt F r n x = traceAt F r n y → g x = g y) :
    ∑ x, P x * g x = ∑ x, Q x * g x := by
  let f := traceAt F r n
  classical
  let G := fun u => if e : ∃ x, f x = u then g e.choose else 0
  have agree (x : X) : G (f x) = g x := by
    have e : ∃ z, f z = f x := ⟨x,rfl⟩
    unfold G
    rw [dif_pos e]
    exact fixed _ _ e.choose_spec
  have split (R : X → ℝ) : (∑ x, R x * g x) =
      ∑ u : Track n, (∑ x, if f x = u then R x else 0) * G u := by
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [ite_mul,agree]
  rw [split P,split Q]
  apply sum_congr rfl
  intro u _
  rw [show (∑ x, if f x = u then P x else 0) = ∑ x, if f x = u then Q x else 0 from
    fiber F r P Q h u]

theorem forever {n k : ℕ} (h : same F r P Q n) (le : k ≤ n) (s : Stable F r k)
    (m : ℕ) : same F r P Q m := by
  intro y
  apply integrate F r P Q h (fun x => ∏ i, (weight (traceAt F r m x i) (y i) : ℝ))
  intro x z a
  rw [permanent F r s m (truncate F r le a)]

theorem horizon {n t m : ℕ} (le : t ≤ n) (h : same F r P Q n)
    (diff : ¬ same F r P Q m) :
    (words F r t).card + (n-t) ≤ (words F r n).card := by
  have more (k : ℕ) (hk : k < n) : (words F r k).card < (words F r (k+1)).card :=
    growth F r k fun s => diff (forever F r P Q h hk.le s m)
  suffices ∀ k, t ≤ k → k ≤ n → (words F r t).card + (k-t) ≤ (words F r k).card from
    this n le le_rfl
  intro k a
  induction k, a using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro b
    have := more k b
    specialize ih (by omega)
    omega
def support (R : X → ℝ) := univ.filter (fun x => R x ≠ 0)

theorem supported {n : ℕ} (h : same F r P Q n)
    (right : ∀ x, 0 ≤ Q x) (full : ∀ x, 0 < P x + Q x) :
    (words F r n).card ≤ (support P).card := by
  have sub : words F r n ⊆ (support P).image (traceAt F r n) := by
    intro u hu
    obtain ⟨x,_,hx⟩ := mem_image.mp hu
    by_contra no
    have z : (∑ y, if traceAt F r n y = u then P y else 0) = 0 := by
      apply sum_eq_zero
      intro y _
      split
      next e =>
        by_contra ne
        exact no (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,ne⟩,e⟩)
      rfl
    have missing : P x = 0 := by
      by_contra ne
      exact no (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,ne⟩,hx⟩)
    rw [fiber F r P Q h u] at z
    have a : 0 < ∑ y, if traceAt F r n y = u then Q y else 0 := by
      apply sum_pos'
      · intro y _
        split <;> linarith [right y]
      exact ⟨x,mem_univ x,by simpa [hx,missing] using full x⟩
    exact a.ne' z
  exact (card_le_card sub).trans card_image_le

theorem cost {n t m : ℕ} (le : t ≤ n) (h : same F r P Q n)
    (diff : ¬ same F r P Q m) (left : ∀ x, 0 ≤ P x) (right : ∀ x, 0 ≤ Q x)
    (full : ∀ x, 0 < P x + Q x) (rich : Function.Surjective (traceAt F r t)) :
    2^t + (n-t) ≤ min (support P).card (support Q).card := by
  have a := horizon F r P Q le h diff
  have u : words F r t = univ := by
    ext w
    obtain ⟨x,hx⟩ := rich w
    exact iff_of_true (mem_image.mpr ⟨x,mem_univ x,hx⟩) (mem_univ w)
  rw [u,card_univ] at a
  simp only [Track,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at a
  exact a.trans (le_min (supported F r P Q h right full)
    (supported F r Q P (fun y => (h y).symm) left (fun x => by rw [add_comm];exact full x)))
end
end DeepThought.SelectorHorizon
