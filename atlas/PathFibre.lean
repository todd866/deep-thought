import FourthBlind
namespace DeepThought.PathFibre
open DeepThought.PairSensor DeepThought.TripleSensor DeepThought.FourthBlind DeepThought.Selector
noncomputable section
variable {n b : ℕ} {r : Bits n → Bits b} {alarm : Bits b → (Fin n → Tag) → Bool}
abbrev Fibre (r : Bits n → Bits b) (v : Bits b) := {x // r x = v}

theorem reverseAround (x : Bits n) (p : Fin n) (u : Bool × Fin n) :
    around (around x p u) p u = x := by
  rcases u with ⟨a,i⟩
  cases a <;> simp only [around,Bool.false_eq_true,↓reduceIte,undo]
  rw [commute _ i p,undo,undo]

theorem count (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (v : Bits b) : Fintype.card (Fibre r v) * 2^b = 2^n := by
  have hn : 0 < n := by
    have : 0 < (2:ℕ)^b := by positivity
    omega
  let p : Fin n := ⟨0,hn⟩
  let f : Fibre r v × (Bool × Fin n) → Bits n := fun z => around z.1.val p z.2
  have inv (z : Fibre r v × (Bool × Fin n)) : around (f z) p z.2 = z.1.val :=
    reverseAround _ _ _
  have bij : Function.Bijective f := by
    constructor
    · intro a d e
      have k : a.2 = d.2 := by
        apply (cover h sat (f a) p).1
        change r (around (f a) p a.2) = r (around (f a) p d.2)
        rw [inv,e,inv,a.1.property,d.1.property]
      apply Prod.ext _ k
      apply Subtype.ext
      exact (inv a).symm.trans (by rw [e,k,inv])
    · intro x
      obtain ⟨u,hu⟩ := (cover h sat x p).2 v
      exact ⟨(⟨around x p u,hu⟩,u), reverseAround x p u⟩
  have eq := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,sat,
    Bits,Fintype.card_fun,ZMod.card] using eq

theorem connected (P : Bits n → Prop) (x y : Bits n) (init : P x)
    (stepP : ∀ z i, P z → P (tip z i)) : P y := by
  let mix (s : Finset (Fin n)) : Bits n := fun j => if j ∈ s then y j else x j
  have all (s : Finset (Fin n)) : P (mix s) := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using init
    | @insert i s hi ih =>
      by_cases e : x i = y i
      · have a : mix (insert i s) = mix s := by
          funext j
          by_cases t : j = i
          · subst j; simp [mix,hi,e]
          · simp [mix,t]
        rwa [a]
      · have a : mix (insert i s) = tip (mix s) i := by
          funext j
          by_cases t : j = i
          · subst j
            have flip : ∀ a d : ZMod 2, a ≠ d → d = a + 1 := by decide
            simpa [mix,tip,unitAt,step,hi] using flip _ _ e
          · simp [mix,t,tip,unitAt,step]
        rw [a]
        exact stepP _ _ ih
  simpa [mix] using all Finset.univ

theorem sameOptions (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x y : Bits n) (eq : r x = r y) (v : Bits b) :
    near r x v ↔ near r y v := by
  have stable (a d : Bits b) (e : near r x a ↔ near r x d) :
      near r y a ↔ near r y d := by
    refine connected (fun z => near r z a ↔ near r z d) x y e ?_
    intro z i ih
    rw [alternate h sat,alternate h sat,ih]
  have off (z : Bits n) : ¬ near r z (r z) := by
    intro e
    have a := (parity h sat z []).mp e
    contradiction
  by_cases a : near r x v
  · have st := connected (fun z => near r z v ↔ ¬ near r z (r x)) x y
      (by simp [a,off]) (by
        intro z i ih
        rw [alternate h sat,alternate h sat,ih])
    rw [eq] at st
    simp [a,st,off]
  · have st := stable v (r x) (by simp [a,off])
    rw [eq] at st
    simp [a,st,off]

def legal (x : ℕ → Bits n) := ∀ t, ∃ i, x (t+1) = tip (x t) i
abbrev Histories (r : Bits n → Bits b) (v : ℕ → Bits b) :=
  {x : ℕ → Bits n // legal x ∧ r ∘ x = v}

def initial {v : ℕ → Bits b} (p : Histories r v) : Fibre r (v 0) :=
  ⟨p.val 0, congrFun p.property.2 0⟩

theorem lifts (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (v : ℕ → Bits b) (possible : Nonempty (Histories r v)) :
    Function.Bijective (initial (r := r) (v := v)) := by
  constructor
  · intro p q eq
    apply Subtype.ext
    funext t
    induction t with
    | zero => exact congrArg Subtype.val eq
    | succ t ih =>
      obtain ⟨i,hi⟩ := p.property.1 t
      obtain ⟨j,hj⟩ := q.property.1 t
      have e := congrFun (p.property.2.trans q.property.2.symm) (t+1)
      simp only [Function.comp_apply,hi,hj,ih] at e
      rw [hi,hj,ih,uniqueSite h (q.val t) e]
  · obtain ⟨p⟩ := possible
    have next (t : ℕ) (u : Fibre r (v t)) : near r u.val (v (t+1)) := by
      apply (sameOptions h sat (p.val t) u.val
        ((congrFun p.property.2 t).trans u.property.symm) _).mp
      obtain ⟨i,hi⟩ := p.property.1 t
      exact ⟨i, by rw [← hi]; exact congrFun p.property.2 (t+1)⟩
    intro a
    let path : (t : ℕ) → Fibre r (v t) := Nat.rec a (fun t u =>
      ⟨tip u.val (next t u).choose, (next t u).choose_spec⟩)
    have ok : legal (fun t => (path t).val) := fun t => ⟨(next t (path t)).choose,rfl⟩
    exact ⟨⟨_,ok,funext (fun t => (path t).property)⟩,rfl⟩

theorem historyCount (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (v : ℕ → Bits b) (possible : Nonempty (Histories r v)) :
    Nat.card (Histories r v) * 2^b = 2^n := by
  rw [Nat.card_congr (Equiv.ofBijective _ (lifts h sat v possible)),Nat.card_eq_fintype_card]
  exact count h sat _

def stateAt {v : ℕ → Bits b} (t : ℕ) (p : Histories r v) : Fibre r (v t) :=
  ⟨p.val t, congrFun p.property.2 t⟩

theorem noMerging (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (v : ℕ → Bits b) (possible : Nonempty (Histories r v)) (t : ℕ) :
    Function.Bijective (stateAt (r := r) (v := v) t) := by
  let e := Equiv.ofBijective _ (lifts h sat v possible)
  let : Fintype (Histories r v) := Fintype.ofEquiv _ e.symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · induction t with
    | zero => exact (lifts h sat v possible).1
    | succ t ih =>
      intro p q eq
      have a : p.val (t+1) = q.val (t+1) := congrArg Subtype.val eq
      obtain ⟨i,hi⟩ := p.property.1 t
      obtain ⟨j,hj⟩ := q.property.1 t
      have pi : tip (q.val (t+1)) i = p.val t := by rw [← a,hi,undo]
      have qj : tip (q.val (t+1)) j = q.val t := by rw [hj,undo]
      have k : i = j := by
        apply uniqueSite h (q.val (t+1))
        simp only [pi,qj]
        exact congrFun (p.property.2.trans q.property.2.symm) t
      apply ih
      exact Subtype.ext (pi.symm.trans (by rw [k,qj]; rfl))
  · rw [Fintype.card_congr e]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^b)
      ((count h sat (v 0)).trans (count h sat (v t)).symm)

/-- Even a summary computed from the entire hidden history needs n-b bits
to separate the paths left by a fixed infinite record. -/
theorem extraBits (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (v : ℕ → Bits b) (possible : Nonempty (Histories r v)) (k : ℕ) :
    Nonempty (Histories r v ↪ Bits k) ↔ n ≤ k + b := by
  let e := Equiv.ofBijective _ (lifts h sat v possible)
  let : Fintype (Histories r v) := Fintype.ofEquiv _ e.symm
  have c := historyCount h sat v possible
  rw [Nat.card_eq_fintype_card] at c
  rw [Function.Embedding.nonempty_iff_card_le]
  have t : Fintype.card (Bits k) = 2^k := by simp [Bits,ZMod.card]
  rw [t,← Nat.mul_le_mul_right_iff (by positivity : 0 < (2:ℕ)^b), c, ← pow_add]
  exact pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))
end
end DeepThought.PathFibre
