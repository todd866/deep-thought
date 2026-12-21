import CollectiveRecord
namespace DeepThought.RecordExchange
open DeepThought.RecordDivergence DeepThought.CollectiveRecord Real
noncomputable section
variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def exchange (i : V) (z : G × (V → G)) : G × (V → G) :=
  (total z.2,write i (z.1-total z.2) z.2)

omit [Fintype G] [DecidableEq G] in
theorem installs (i : V) (z : G × (V → G)) : total (exchange i z).2 = z.1 := by
  simp [exchange,readout]

omit [Fintype G] [DecidableEq G] in
theorem undo (i : V) : Function.Involutive (exchange (G := G) i) := by
  intro z
  apply Prod.ext
  · exact installs i z
  · change write i ((exchange i z).1 - total (exchange i z).2) (exchange i z).2 = z.2
    rw [installs]
    funext j
    change z.2 j + pulse i (z.1-total z.2) j + pulse i (total z.2-z.1) j = _
    by_cases h : j = i <;> simp [pulse,h]; abel

def uniform (_ : G) : ℝ := 1 / (Fintype.card G : ℝ)
def collective (p : G → ℝ) (x : V → G) := p (total x) * ((Fintype.card G:ℝ)*flat x)

omit [DecidableEq G] in
theorem transfer (i : V) (p q : G → ℝ) (z : G × (V → G)) :
    p (exchange i z).1 * collective q (exchange i z).2 = q z.1 * collective p z.2 := by
  unfold collective
  rw [installs]
  change p (total z.2) * (q z.1 * _) = _
  unfold flat
  ring

omit [DecidableEq G] in
theorem blank (x : V → G) : collective uniform x = flat x := by
  unfold collective uniform
  field_simp

theorem mix (p : G → ℝ) (x : V → G) :
    collective p x = ∑ a, p a * row a x := by simp [row,collective]

theorem hidden (i : V) (p : G → ℝ) (hp : ∑ a, p a = 1) (A : (V → G) → ℝ)
    (skip : ∀ x y, (∀ j, j ≠ i → x j = y j) → A x = A y) :
    ∑ x, collective p x * A x = ∑ x, flat x * A x := by
  simp_rw [mix,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,blind i _ A skip]
  rw [← Finset.sum_mul,hp,one_mul]

theorem mass [Nonempty V] (p : G → ℝ) :
    ∑ x : V → G, collective p x = ∑ a, p a := by
  simp_rw [mix]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,normalized,mul_one]

theorem divergence [Nonempty V] (p : G → ℝ) :
    KL (collective p : (V → G) → ℝ) flat = KL p uniform := by
  have h (x : V → G) : term (collective p x) (flat x) =
      collective (fun a => term (p a) (uniform a)) x := by
    have e : collective p x / flat x = p (total x) / uniform (total x) := by
      unfold collective uniform flat
      field_simp
    unfold term
    rw [e]
    unfold collective
    ring
  unfold KL
  simp_rw [h]
  exact mass _

theorem balance [Nonempty V] (p : G → ℝ) (hp : ∀ a, 0 ≤ p a)
    (one : ∑ a, p a = 1) (τ : ℝ) :
    free (collective p : (V → G) → ℝ) (fun _ => 0) τ - free (flat : (V → G) → ℝ) (fun _ => 0) τ =
    free p (fun _ => 0) τ - free (uniform : G → ℝ) (fun _ => 0) τ := by
  have np (x : V → G) : 0 ≤ collective p x := by
    unfold collective flat
    exact mul_nonneg (hp _) (by positivity)
  rw [gibbs _ _ _ τ (τ * log (1/(Fintype.card (V → G):ℝ))) np
    (fun x => by unfold flat; positivity) ((mass p).trans one) (by simp [flat])
    (fun x => by simp [flat]),divergence]
  exact (gibbs p uniform _ τ (τ * log (1/(Fintype.card G:ℝ))) hp
    (fun x => by unfold uniform; positivity) one (by simp [uniform])
    (fun x => by simp [uniform])).symm

-- For each target, the unused information has exactly the size of one symbol.
omit [Fintype G] [DecidableEq G] in
theorem split (i : V) (a : G) :
    ∃ e : (V → G) ≃ G × {x : V → G // total x = a},
      ∀ x, (e x).1 = total x ∧ (e x).2.val = (exchange i (a,x)).2 := by
  let f : (V → G) → G × {x : V → G // total x = a} :=
    fun x => (total x,⟨(exchange i (a,x)).2,installs i (a,x)⟩)
  let g : G × {x : V → G // total x = a} → (V → G) :=
    fun z => (exchange i (z.1,z.2.val)).2
  have left : Function.LeftInverse g f := fun x => congrArg Prod.snd (undo i (a,x))
  have right : Function.RightInverse g f := by
    rintro ⟨b,⟨y,hy⟩⟩
    apply Prod.ext
    · exact installs i (b,y)
    · apply Subtype.ext
      change (exchange i (a,(exchange i (b,y)).2)).2 = y
      rw [← hy]
      exact congrArg Prod.snd (undo i (b,y))
  exact ⟨⟨f,g,left,right⟩,fun x => ⟨rfl,rfl⟩⟩

theorem necessary {R : Type} [Fintype R] (i : V) (a : G)
    (record : (V → G) → R) (act : R → Equiv.Perm (V → G))
    (goal : ∀ x, total (act (record x) x) = a) : Fintype.card G ≤ Fintype.card R := by
  let T := {x : V → G // total x = a}
  let f : (V → G) → R × T := fun x => (record x,⟨act (record x) x,goal x⟩)
  have inj : Function.Injective f := by
    intro x y e
    have h : record x = record y := congrArg Prod.fst e
    have v : act (record x) x = act (record y) y := congrArg (fun z : R × T => z.2.val) e
    rw [h] at v
    exact (act _).injective v
  obtain ⟨e,_⟩ := split i a
  have bound := Fintype.card_le_of_injective _ inj
  have eq : Fintype.card (V → G) = Fintype.card (G × T) := Fintype.card_congr e
  rw [eq,Fintype.card_prod,Fintype.card_prod] at bound
  let _ : Nonempty T := ⟨(f 0).2⟩
  exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos

end
end DeepThought.RecordExchange
