import SlipFront
namespace DeepThought.SlipRelays
open SlipRotor SlipCoupled SlipCascade SlipParity SlipFront
open scoped Classical
noncomputable section
variable {N m : ℕ}

def near (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1

theorem necessary {B : Type} (place : B → ℕ) (i : Fin N) (far : 1 < i.val)
    (A : Type) (aux : Start N → ℕ → B → A)
    (law : Chain N → (B → A) → Chain N)
    (radius : ∀ (x y : Chain N) (c d : B → A), (∀ j : Fin N, near i.val j.val → x j = y j) →
      (∀ j, near i.val (place j) → c j = d j) → law x c i = law y d i)
    (ok : ∀ (x : Start N) (t : ℕ), t < 2 →
      law (sweep x.val t) (aux x t) i = sweep x.val (t+1) i) :
    ∃ j, near i.val (place j) := by
  by_contra! none
  let x : Start N := ⟨load (fun _ => false) (fun _ => false), (calibrated _ _).1⟩
  let b := sweep x.val 1
  have hb : ready 1 b := stage x.property 1
  let a : Chain N := fun j => if j.val=0 then x.val j else b j
  have ha : ready 0 a := by
    constructor
    · intro j _
      dsimp [a]
      split
      · exact x.property.1 j (by omega)
      · exact hb.1 j (by omega)
    · intro j h; omega
  have eq : ∀ j : Fin N, 0 < j.val → a j = b j := fun j hj => ite_eq_right (by omega)
  let y : Start N := ⟨a,ha⟩
  have e := radius a b (aux y 0) (aux x 1)
    (fun j h => eq j (by unfold near at h; omega)) (fun j h => (none j h).elim)
  change law (sweep y.val 0) _ i = law (sweep x.val 1) _ i at e
  rw [ok y 0 (by decide),ok x 1 (by decide)] at e
  change a i + kick (wave N 0 true) a i = b i + kick (wave N 1 true) b i at e
  rw [eq i (by omega),add_right_inj,front_kick 0 a ha i (by omega),
    front_kick 1 b hb i (by omega)] at e
  split_ifs at e <;> first | omega | contradiction

theorem packing {B : Type} [Fintype B] (place : B → ℕ)
    (covers : ∀ i : Fin (3*m+2), 1 < i.val → ∃ j, near i.val (place j)) :
    m ≤ Fintype.card B := by
  have h (i : Fin m) : ∃ j, near (3*i.val+3) (place j) :=
    covers ⟨3*i.val+3,by omega⟩ (by simp)
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j e
    have a := hf i
    have b := hf j
    rw [e] at a
    unfold near at *
    omega
  simpa using Fintype.card_le_of_injective f inj

def patch (p : Fin N → ℕ) (x : Chain N) : Chain N :=
  fun i => step (wave N (p i) true) x i

theorem dependency (p q : Fin N → ℕ) (x y : Chain N) (i : Fin N) (same : p i = q i)
    (left : ∀ j : Fin N, j.val+1=i.val → x j=y j) :
    kick (wave N (p i) true) x i = kick (wave N (q i) true) y i := by
  rw [same]
  by_cases h : i.val=0
  · simp only [kick,wave,h,dite_eq_left]
  · have a := left ⟨i.val-1,by omega⟩ (by simp; omega)
    simp only [kick,wave,dite_eq_right h,drivers,obs,a]
    congr!

theorem invertible (p : Fin N → ℕ) : Function.Bijective (patch p) := by
  apply Finite.injective_iff_bijective.mp
  intro x y e
  have h (n : ℕ) (i : Fin N) (hi : i.val < n) : x i = y i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      have a := congrFun e i
      change x i + kick (wave N (p i) true) x i = y i + kick (wave N (p i) true) y i at a
      rw [dependency p p x y i rfl (fun j hj => ih j (by omega)),add_left_inj] at a
      exact a
  exact funext fun i => h N i i.isLt

abbrev Timers (m : ℕ) := Fin (6*m+4) × (Fin m → Fin 2)

def phase (c : Timers m) (i : Fin (3*m+2)) : ℕ :=
  if h : i.val < 2 then c.1.val else (c.2 ⟨(i.val-2)/3,by omega⟩).val

def tick (m : ℕ) : Equiv.Perm (Timers m) :=
  Equiv.addRight (1,fun _ => 1)

def machine (m : ℕ) : Equiv.Perm (Chain (3*m+2) × Timers m) where
  toFun z := (patch (phase z.2) z.1,tick m z.2)
  invFun z := ((Equiv.ofBijective _ (invertible (phase ((tick m).symm z.2)))).symm z.1,
    (tick m).symm z.2)
  left_inv := by
    rintro ⟨x,c⟩
    simp
  right_inv := by
    rintro ⟨x,c⟩
    simp
    exact (Equiv.ofBijective _ (invertible (phase ((tick m).symm c)))).apply_symm_apply x

theorem radius_one (i : Fin (3*m+2)) (x y : Chain (3*m+2)) (c d : Timers m)
    (rotors : ∀ j : Fin (3*m+2), near i.val j.val → x j = y j)
    (boundary : near i.val 0 → c.1 = d.1)
    (bits : ∀ j : Fin m, near i.val (3*j.val+3) → c.2 j = d.2 j) :
    (machine m (x,c)).1 i = (machine m (y,d)).1 i := by
  have h : phase c i = phase d i := by
    unfold phase
    split
    · rw [boundary (by unfold near; omega)]
    · rw [bits _ (by unfold near; simp; omega)]
  change x i + kick (wave _ (phase c i) true) x i =
    y i + kick (wave _ (phase d i) true) y i
  rw [rotors i (by unfold near; omega),dependency _ _ _ _ _ h (fun j hj =>
    rotors j (by unfold near; omega))]

def synced (m t : ℕ) : Timers m := (Fin.ofNat _ t,fun _ => Fin.ofNat _ t)

theorem advances (t : ℕ) : tick m (synced m t) = synced m (t+1) := by
  apply Prod.ext
  · change Fin.ofNat (6*m+4) t + 1 = Fin.ofNat _ (t+1)
    apply Fin.ext
    simp [Fin.val_add,Fin.ofNat,Nat.mod_add_mod]
  · funext j
    change Fin.ofNat 2 t + 1 = Fin.ofNat _ (t+1)
    apply Fin.ext
    simp [Fin.val_add,Fin.ofNat,Nat.mod_add_mod]

theorem match_step (t : ℕ) (ht : t < 6*m+4) (x : Chain (3*m+2)) :
    machine m (x,synced m t) = (step (wave _ t true) x,synced m (t+1)) := by
  refine Prod.ext ?_ (advances t)
  funext i
  change x i + kick (wave _ (phase (synced m t) i) true) x i =
    x i + kick (wave _ t true) x i
  unfold phase
  split
  · simp [synced,Fin.ofNat,Nat.mod_eq_of_lt ht]
  · rename_i h
    have ne : i.val ≠ 0 := by omega
    simp only [synced,Fin.ofNat,kick,wave,dite_eq_right ne,drivers,Nat.mod_mod]
    congr!

theorem reproduction (t : ℕ) (ht : t ≤ 6*m+4) (x : Chain (3*m+2)) :
    (machine m)^[t] (x,synced m 0) = (sweep x t,synced m t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact match_step t (by omega) _
end
end DeepThought.SlipRelays
