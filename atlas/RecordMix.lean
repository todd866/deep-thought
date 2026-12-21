import RecordExchange
namespace DeepThought.RecordMix
open DeepThought.CollectiveRecord
noncomputable section
variable {V G B : Type} [Fintype V] [DecidableEq V] [AddCommGroup G]

def shift (e : V × V) (g : G) := pulse e.1 g - pulse e.2 g

def Fixed (f : (V → G) → B) (e : V × V) :=
  ∀ x g, f (x + shift e g) = f x

-- Edges may be traversed in either direction.
def Connected (l : List (V × V)) :=
  ∀ i j, Relation.ReflTransGen (fun a b => (a,b) ∈ l ∨ (b,a) ∈ l) i j

theorem conserved (e : V × V) (g : G) (x : V → G) : total (x + shift e g) = total x := by
  simp [total,shift,pulse,Finset.sum_add_distrib,Finset.sum_sub_distrib]

omit [Fintype V] in
theorem propagate (l : List (V × V)) (conn : Connected l) (f : (V → G) → B)
    (h : ∀ e ∈ l, Fixed f e) (i j : V) : Fixed f (i,j) := by
  have rev (a b : V) (v : Fixed f (a,b)) : Fixed f (b,a) := by
    intro x g
    have t := v (x+shift (b,a) g) g
    rw [show x+shift (b,a) g+shift (a,b) g = x by simp [shift]; abel] at t
    exact t.symm
  induction conn i j with
  | refl => intro x g; simp [shift]
  | @tail a b _ edge ih =>
    have s : Fixed f (a,b) := edge.elim (h _) (fun e => rev _ _ (h _ e))
    intro x g
    rw [show x+shift (i,b) g = x+shift (i,a) g+shift (a,b) g by simp [shift]; abel,
      s _ _,ih _ _]

theorem complete (l : List (V × V)) (conn : Connected l) (root : V) (f : (V → G) → B)
    (h : ∀ e ∈ l, Fixed f e) (x y : V → G) (same : total x = total y) : f x = f y := by
  let v := x-y
  have zero : total v = 0 := by simp [v,total,Finset.sum_sub_distrib,show ∑ i, x i = ∑ i, y i from same]
  have build (s : Finset V) : f (y + ∑ i ∈ s, shift (i,root) (v i)) = f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm (shift _ _),← add_assoc,propagate l conn f h i root _ _,ih]
  have eq : ∑ i, shift (i,root) (v i) = v := by
    funext j
    by_cases a : j = root
    · subst j; simp [shift,Finset.sum_apply,Finset.sum_sub_distrib,pulse,
        show ∑ i, v i = 0 from zero]
    simp [shift,Finset.sum_apply,pulse,a]
  have t := build Finset.univ
  rw [eq,show y+v = x by unfold v; abel] at t
  exact t

variable [Fintype G]
def average (e : V × V) (f : (V → G) → ℝ) (x : V → G) :=
  (∑ g : G, f (x+shift e g)) / Fintype.card G

def sweep : List (V × V) → ((V → G) → ℝ) → (V → G) → ℝ
  | [], f => f
  | e::l, f => average e (sweep l f)

omit [Fintype V] in
theorem averaged (e : V × V) (f : (V → G) → ℝ) : Fixed (average e f) e := by
  intro x g
  unfold average
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft g) (fun a => f (x+shift e a))]
  apply Finset.sum_congr rfl
  intro a _
  change f (x+shift e g+shift e a) = f (x+shift e (g+a))
  congr 1
  funext i
  have add (j : V) : pulse j (g+a) i = pulse j g i + pulse j a i := by
    unfold pulse; split <;> simp
  simp only [shift,Pi.add_apply,Pi.sub_apply,add]
  abel

omit [Fintype V] in
theorem allFixed (l : List (V × V)) (f : (V → G) → ℝ) :
    ∀ e ∈ l, Fixed (sweep l f) e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact averaged _ _
    intro x g
    rw [sweep]
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [add_right_comm,ih e h _ _]

variable [DecidableEq G]
theorem invariant (a : G) (l : List (V × V)) (f : (V → G) → ℝ) :
    ∑ x, row a x * sweep l f x = ∑ x, row a x * f x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have keep (g : G) : ∑ x, row a x * sweep l f (x+shift e g) = ∑ x, row a x * sweep l f x := by
      rw [← Equiv.sum_comp (Equiv.addRight (shift e g)) (fun x => row a x * sweep l f x)]
      apply Finset.sum_congr rfl
      intro x _
      simp [row,flat,conserved]
    simp only [sweep,average,← mul_div_assoc,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm]
    simp_rw [keep,ih]
    simp

theorem onePass (root : V) (l : List (V × V)) (conn : Connected l)
    (f : (V → G) → ℝ) (x : V → G) :
    sweep l f x = ∑ y, row (total x) y * f y := by
  let _ : Nonempty V := ⟨root⟩
  rw [← invariant (total x) l f]
  have h (y : V → G) : row (total x) y * sweep l f y =
      row (total x) y * sweep l f x := by
    by_cases e : total y = total x
    · rw [complete l conn root _ (allFixed l f) y x e]
    simp [row,e]
  simp_rw [h]
  rw [← Finset.sum_mul,normalized,one_mul]

theorem invisible (i : V) (l : List (V × V)) (conn : Connected l)
    (f : (V → G) → ℝ) (skip : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) (x : V → G) :
    sweep l f x = ∑ y, flat y * f y := by
  rw [onePass i l conn,blind i _ _ skip]

open DeepThought.RecordExchange DeepThought.RecordDivergence
def law (P : (V → G) → ℝ) (a : G) := ∑ x with total x = a, P x

private theorem collect (P : (V → G) → ℝ) (f : G → ℝ) :
    ∑ a, law P a * f a = ∑ x, P x * f (total x) := by
  simp only [law,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem distribution (root : V) (l : List (V × V)) (conn : Connected l)
    (P f : (V → G) → ℝ) :
    ∑ x, P x * sweep l f x = ∑ y, collective (law P) y * f y := by
  simp_rw [onePass root l conn,← collect P (fun a => ∑ y, row a y * f y)]
  simp_rw [DeepThought.RecordExchange.mix,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem uniformLaw [Nonempty V] (a : G) :
    law (flat : (V → G) → ℝ) a = uniform a := by
  have h := normalized (V := V) a
  have e : (Fintype.card G:ℝ) * law (flat : (V → G) → ℝ) a = 1 := by
    rw [← h,law,Finset.mul_sum,Finset.sum_filter]
    rfl
  unfold uniform
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans e)

theorem least [Nonempty V] (P : (V → G) → ℝ) (hp : ∀ x, 0 ≤ P x) :
    KL (collective (law P) : (V → G) → ℝ) flat ≤ KL P flat := by
  rw [divergence]
  unfold KL
  have h (a : G) : term (law P a) (uniform a) ≤
      ∑ x with total x = a, term (P x) (flat x) := by
    rw [← uniformLaw (V := V) a]
    exact aggregate _ _ _ hp (fun x => by unfold flat; positivity)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem minimumFree [Nonempty V] (P : (V → G) → ℝ) (hp : ∀ x, 0 ≤ P x)
    (norm : ∑ x, P x = 1) (τ : ℝ) (ht : 0 ≤ τ) :
    free (collective (law P) : (V → G) → ℝ) (fun _ => 0) τ ≤ free P (fun _ => 0) τ := by
  have a (x : V → G) : 0 ≤ collective (law P) x := by
    unfold collective law flat
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hp i) (by positivity)
  have b : ∑ x : V → G, collective (law P) x = 1 := by
    rw [mass]
    simpa [norm] using collect P (fun _ => 1)
  have e (Q : (V → G) → ℝ) (hq : ∀ x, 0 ≤ Q x) (q : ∑ x, Q x = 1) :=
    gibbs Q flat (fun _ => 0) τ (τ * Real.log (1/(Fintype.card (V → G):ℝ))) hq
      (fun x => by unfold flat; positivity) q (by simp [flat]) (fun x => by simp [flat])
  exact (sub_le_sub_iff_right (free (flat : (V → G) → ℝ) (fun _ => 0) τ)).mp (by
    rw [e _ a b,e P hp norm]
    exact mul_le_mul_of_nonneg_left (least P hp) ht)

end
end DeepThought.RecordMix
