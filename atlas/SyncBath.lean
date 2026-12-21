import SyncCounter
namespace DeepThought.SyncBath
open Finset Real SyncBudget
open scoped Classical
noncomputable section
variable {M B : Type} {w L K : ℕ} {sig : ℕ → ℕ}
  (R : Reader M w L K sig) (i : Fin L)

def live (a : Fin K) := R.mem (w+a.val) i.val

theorem ages (hw : 0 < w) : Function.Injective (live R i) := by
  intro a b eq
  rcases lt_trichotomy a.val b.val with l|l|l
  · exact (late R (w+a.val) (w+b.val) i.val (by omega) (by omega) (by omega) i.isLt hw eq).elim
  · exact Fin.ext l
  · exact (late R (w+b.val) (w+a.val) i.val (by omega) (by omega) (by omega) i.isLt hw eq.symm).elim

variable (P : Equiv.Perm (M × B)) (blank : M)
def post (x : Fin K × B) := P (live R i x.1,x.2)

theorem uniqueBath (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank) :
    Set.InjOn (fun x => (post R i P x).2) s := by
  intro x hx y hy eq
  have z : post R i P x = post R i P y :=
    Prod.ext ((ok x hx).trans (ok y hy).symm) eq
  have a := P.injective z
  exact Prod.ext (ages R i hw (congrArg Prod.fst a)) (congrArg (fun u : M × B => u.2) a)

variable [Fintype B] (g : B → ℝ)
def mass (s : Finset (Fin K × B)) : ℝ := ∑ x ∈ s, g x.2

theorem weighted (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank) (f : B → ℝ) (pos : ∀ b, 0 ≤ f b) :
    (∑ x ∈ s, f (post R i P x).2) ≤ ∑ b, f b := by
  rw [← sum_image (uniqueBath R i P blank hw s ok)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => pos b)

theorem energy (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank)
    (E : B → ℝ) (β Q Z : ℝ) (hb : 0 ≤ β) (hz : 0 < Z)
    (law : ∀ b, g b = exp (-β * E b) / Z) (one : ∑ b, g b = 1)
    (cap : ∀ x ∈ s, E (post R i P x).2 - E x.2 ≤ Q) :
    mass g s ≤ exp (β*Q) := by
  have p (b : B) : 0 ≤ g b := by rw [law]; positivity
  calc
    _ ≤ ∑ x ∈ s, exp (β*Q) * g (post R i P x).2 := by
      apply sum_le_sum
      intro x hx
      rw [law,law,← mul_div_assoc,← exp_add]
      apply div_le_div_of_nonneg_right _ hz.le
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (cap x hx) hb]
    _ = exp (β*Q) * ∑ x ∈ s, g (post R i P x).2 := by rw [mul_sum]
    _ ≤ exp (β*Q) * ∑ b, g b :=
      mul_le_mul_of_nonneg_left (weighted R i P blank hw s ok g p) (exp_pos _).le
    _ = _ := by rw [one,mul_one]

theorem floorBound (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank)
    (one : ∑ b, g b = 1) (m : ℝ) (hm : 0 ≤ m) (floor : ∀ b, m ≤ g b) :
    mass g s ≤ K - (K-1 : ℝ) * Fintype.card B * m := by
  have card : (s.card : ℝ) ≤ Fintype.card B := by
    have z := weighted R i P blank hw s ok (fun _ => 1) (by simp)
    simpa using z
  have a : (∑ x ∈ s, (g x.2 - m)) ≤ ∑ x : Fin K × B, (g x.2 - m) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => sub_nonneg.mpr (floor b.2))
  rw [sum_sub_distrib,sum_sub_distrib,Fintype.sum_prod_type] at a
  simp [one] at a
  unfold mass
  nlinarith [mul_le_mul_of_nonneg_right card hm]

theorem implement [Finite M] (hw : 0 < w) (pick : B ↪ Fin K × B) :
    ∃ T : Equiv.Perm (M × B), ∀ b, post R i T (pick b) = (blank,b) := by
  let f (b : B) := (live R i (pick b).1,(pick b).2)
  let d (b : B) := (blank,b)
  have law (a b : B) : f a = f b ↔ d a = d b := by
    constructor
    · intro eq
      have z : pick a = pick b := Prod.ext
        (ages R i hw (congrArg Prod.fst eq)) (congrArg (fun u : M × B => u.2) eq)
      rw [pick.injective z]
    · intro eq
      have z : a = b := congrArg (fun u : M × B => u.2) eq
      rw [z]
  exact SyncCounter.extend f d law

theorem sharp [Finite M] (hw : 0 < w) (pick : B ↪ Fin K × B)
    (one : ∑ b, g b = 1) (m : ℝ)
    (rest : ∀ x : Fin K × B, x ∉ Set.range pick → g x.2 = m) :
    ∃ T : Equiv.Perm (M × B),
      (∀ b, post R i T (pick b) = (blank,b)) ∧
      (∀ x, (post R i T x).1 = blank ↔ x ∈ Set.range pick) ∧
      mass g (univ.image pick) = K - (K-1 : ℝ) * Fintype.card B * m := by
  obtain ⟨T,ok⟩ := implement R i blank hw pick
  refine ⟨T,ok,?_,?_⟩
  · intro x
    constructor
    · intro a
      let b := (post R i T x).2
      have z : post R i T (pick b) = post R i T x := (ok b).trans (Prod.ext a.symm rfl)
      have eq := T.injective z
      exact ⟨b,Prod.ext (ages R i hw (congrArg Prod.fst eq))
        (congrArg (fun u : M × B => u.2) eq)⟩
    · rintro ⟨b,rfl⟩
      rw [ok]
  · have z : (∑ x ∈ univ.image pick, (g x.2 - m)) = ∑ x : Fin K × B, (g x.2 - m) := by
      apply sum_subset (subset_univ _)
      intro x _ hx
      exact sub_eq_zero.mpr (rest x (by simpa using hx))
    rw [sum_sub_distrib,sum_sub_distrib,Fintype.sum_prod_type] at z
    simp [one,card_image_of_injective _ pick.injective] at z
    unfold mass
    linarith

/-- Energies are dimensionless, shifted to have minimum zero. -/
theorem rangeBound (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank)
    (E : B → ℝ) (D Z : ℝ) (hk : 0 < K) (hz : 0 < Z)
    (bounds : ∀ b, 0 ≤ E b ∧ E b ≤ D)
    (law : ∀ b, g b = exp (-E b) / Z) (one : ∑ b, g b = 1)
    (cap : ∀ x ∈ s, E (post R i P x).2 - E x.2 ≤ log K) :
    (K - mass g s) * (1+D+log K) ≥ (K : ℝ) * log K := by
  let f (b : B) := g b * (1+E b)
  have gp (b : B) : 0 ≤ g b := by rw [law]; positivity
  have fp (b : B) : 0 ≤ f b := mul_nonneg (gp b) (by linarith [(bounds b).1])
  have localBound (x : Fin K × B) (hx : x ∈ s) :
      g x.2 * (1+E x.2+log K) ≤ K * f (post R i P x).2 := by
    let y := (post R i P x).2
    let d := E x.2 + log K - E y
    have non : 0 ≤ d := by unfold d y; linarith [cap x hx]
    have e : exp d * g x.2 = K * g y := by
      rw [law,law,← mul_div_assoc,← exp_add,← mul_div_assoc]
      rw [show d + -E x.2 = log K + -E y by unfold d;ring,exp_add,exp_log (by positivity)]
    change _ ≤ K * (g y * (1+E y))
    rw [← mul_assoc,← e]
    have le : 1+E x.2+log K ≤ exp d * (1+E y) := by
      have z := mul_le_mul_of_nonneg_right (add_one_le_exp d) (show 0 ≤ 1+E y by linarith [(bounds y).1])
      have t := mul_nonneg non (bounds y).1
      unfold d at *
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left le (gp x.2)]
  have a := sum_le_sum localBound
  rw [← mul_sum] at a
  have u := a.trans (mul_le_mul_of_nonneg_left (weighted R i P blank hw s ok f fp) (by positivity))
  have v : (∑ x ∈ s, g x.2 * (D-E x.2)) ≤ ∑ x : Fin K × B, g x.2 * (D-E x.2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => mul_nonneg (gp x.2) (sub_nonneg.mpr (bounds x.2).2))
  have total : (∑ b, f b) + (∑ b, g b * (D-E b)) = 1+D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ b, g b * (1+D) := by apply sum_congr rfl; intro b _; unfold f; ring
      _ = _ := by rw [← sum_mul,one,one_mul]
  rw [Fintype.sum_prod_type] at v
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  have z := add_le_add u v
  rw [← mul_add,total,← sum_add_distrib] at z
  have same (x : Fin K × B) :
      g x.2 * (1+E x.2+log K) + g x.2 * (D-E x.2) = g x.2 * (1+D+log K) := by ring
  simp_rw [same] at z
  rw [← sum_mul] at z
  unfold mass
  linarith
end
end DeepThought.SyncBath
