import ObserverFreePhase

noncomputable section
namespace DeepThought.ObserverSix

-- Three relative phase labels, with a common offset subtracted.
abbrev Off := {u : Fin 4 × Fin 4 × Fin 4 × Fin 4 //
  u.1 = 0 ∨ u.2.1 = 0 ∨ u.2.2.1 = 0 ∨ u.2.2.2 = 0}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem count : Fintype.card Off = 175 := by decide

def delta (u : Off) : Fin 3 → ℤ :=
  ![(u.val.2.1.val : ℤ) - u.val.1.val, (u.val.2.2.1.val : ℤ) - u.val.1.val,
    (u.val.2.2.2.val : ℤ) - u.val.1.val]

def tag (x : ℝ) (d : ℤ) : Fin 24 :=
  ⟨((⌊24*x⌋ + d) % 24).toNat, by omega⟩

theorem same (x : Fin 3 → ℝ) (u v : Off)
    (h : ∀ i, tag (x i) (delta u i) = tag (x i) (delta v i)) : u = v := by
  have eq (i : Fin 3) : delta u i = delta v i := by
    have a := congrArg Fin.val (h i)
    simp only [tag] at a
    have small (w : Off) : -3 ≤ delta w i ∧ delta w i ≤ 3 := by
      fin_cases i <;> simp [delta] <;> omega
    have b := small u
    have c := small v
    omega
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  simp [delta] at h0 h1 h2
  have a := u.property
  have b := v.property
  apply Subtype.ext
  simp only [Prod.ext_iff]
  omega

theorem packing (t : Fin 3 → ℝ) :
    ∃ m n : Fin 80, n < m ∧ ∃ u v : Off, ∀ i,
      tag (m.val*t i) (delta u i) = tag (n.val*t i) (delta v i) := by
  let f := fun p : Fin 80 × Off => fun i => tag (p.1.val*t i) (delta p.2 i)
  obtain ⟨⟨m,u⟩,⟨n,v⟩,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp [Fintype.card_prod, count])
  rcases lt_trichotomy n m with l|e|l
  · exact ⟨m,n,l,u,v,congrFun h⟩
  · subst n
    have z := same (fun i => m.val*t i) u v (congrFun h)
    exact (ne (by rw [z])).elim
  · exact ⟨n,m,l,v,u,congrFun h.symm⟩

theorem arc (x y : ℝ) (a b c d : Fin 4)
    (h : tag x ((a.val:ℤ)-c.val) = tag y ((b.val:ℤ)-d.val)) :
    ∃ j : ℤ, |x-y + ((d.val:ℝ)-c.val)/24 - j| ≤ 1/6 := by
  have e := congrArg Fin.val h
  simp only [tag] at e
  let j := (⌊24*x⌋ + ((a.val:ℤ)-c.val))/24 - (⌊24*y⌋ + ((b.val:ℤ)-d.val))/24
  have z : ⌊24*x⌋ + ((a.val:ℤ)-c.val) - (⌊24*y⌋ + ((b.val:ℤ)-d.val)) = 24*j := by
    unfold j
    omega
  have r := congrArg (fun k : ℤ => (k:ℝ)) z
  push_cast at r
  have sm (w : Fin 4) : (w.val:ℝ) ≤ 3 := by exact_mod_cast (show w.val ≤ 3 by omega)
  refine ⟨j,?_⟩
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (24*x), Int.lt_floor_add_one (24*x),
    Int.floor_le (24*y), Int.lt_floor_add_one (24*y), sm a, sm b,
    Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]

end DeepThought.ObserverSix
