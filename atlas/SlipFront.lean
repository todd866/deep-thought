import SlipParity
namespace DeepThought.SlipFront
open SlipRotor SlipCoupled SlipCascade SlipParity
open scoped Classical
noncomputable section
variable {N : ℕ}

def sweep (x : Chain N) : ℕ → Chain N
  | 0 => x
  | t+1 => step (wave N t true) (sweep x t)

theorem stage {x : Chain N} (h : ready 0 x) (t : ℕ) : ready t (sweep x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact propagate t _ ih

def clock (x : Chain N) :=
  Finset.univ.sup fun j : Fin N => if neutral (height (x j)) then 0 else j.val+1

theorem internal {x : Chain N} {t : ℕ} (ht : t ≤ N) (h : ready t x) : clock x = t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    split
    · omega
    · rename_i hn
      have := mt (h.1 i) hn
      omega
  · cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      let j : Fin N := ⟨t,by omega⟩
      have e := Finset.le_sup (s:=Finset.univ)
        (f:=fun i : Fin N => if neutral (height (x i)) then 0 else i.val+1) (Finset.mem_univ j)
      rw [if_neg (h.2 j rfl)] at e
      exact e

theorem backwards (t : ℕ) : Function.Injective (fun x : Chain N => sweep x t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih => exact (step (wave N t true)).injective.comp ih

abbrev Start (N : ℕ) := {x : Chain N // ready 0 x}
def encode (z : Start N × Fin (N+1)) : Chain N := sweep z.1.val z.2.val

theorem unique : Function.Injective (encode (N:=N)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  change sweep x.val i.val = sweep y.val j.val at h
  have ij : i=j := Fin.ext (by
    rw [← internal (Nat.le_of_lt_succ i.isLt) (stage x.property i.val),h]
    exact internal (Nat.le_of_lt_succ j.isLt) (stage y.property j.val))
  subst j
  exact Prod.ext (Subtype.ext (backwards _ h)) rfl

def turn (N : ℕ) : Equiv.Perm (Start N × Fin (N+1)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

def autonomous (N : ℕ) : Equiv.Perm (Chain N) :=
  (turn N).extendDomain (Equiv.ofInjective encode unique)

theorem run (z : Start N × Fin (N+1)) :
    autonomous N (encode z) = encode (turn N z) := by
  let E := Equiv.ofInjective (encode (N:=N)) unique
  change (turn N).extendDomain E (E z).val = (E (turn N z)).val
  simp

theorem follows (x : Start N) (t : ℕ) (ht : t < N) :
    autonomous N (sweep x.val t) = step (wave N t true) (sweep x.val t) := by
  let i : Fin (N+1) := ⟨t,by omega⟩
  have e : (i+1).val = t+1 := by
    rw [Fin.val_add_one]
    split <;> simp [i,Fin.ext_iff] at * <;> omega
  change autonomous N (encode (x,i)) = sweep x.val (t+1)
  rw [run]
  change sweep x.val (i+1).val = _
  rw [e]

def feedback (x : Chain N) := step (wave N (clock x) true) x

theorem state_only (x : Start N) (t : ℕ) (ht : t < N) :
    autonomous N (sweep x.val t) = feedback (sweep x.val t) := by
  rw [follows x t ht,feedback,internal ht.le (stage x.property t)]

theorem wraps (x : Start N) : autonomous N (sweep x.val N) = x.val := by
  change autonomous N (encode (x,Fin.last N)) = _
  rw [run]
  change sweep x.val (Fin.last N + 1).val = _
  rw [Fin.last_add_one]
  rfl

-- No time-independent rule on the bare rotors can ignore site zero at
-- any other output site, even if it only has to agree for two updates.
theorem distant (i : Fin N) (hi : 0 < i.val) (F : Chain N → Chain N)
    (ok : ∀ (x : Start N) (t : ℕ), t < 2 → F (sweep x.val t) = sweep x.val (t+1)) :
    ∃ a b : Chain N, (∀ j : Fin N, 0 < j.val → a j = b j) ∧ F a i ≠ F b i := by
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
  have eq : ∀ j : Fin N, 0 < j.val → a j = b j := fun j hj => if_neg (by omega)
  refine ⟨a,b,eq,?_⟩
  have ea : F a = step (wave N 0 true) a := ok ⟨a,ha⟩ 0 (by decide)
  have eb : F b = step (wave N 1 true) b := ok x 1 (by decide)
  rw [ea,eb]
  change a i + kick (wave N 0 true) a i ≠ b i + kick (wave N 1 true) b i
  rw [eq i hi,ne_eq,add_right_inj,front_kick 0 a ha i (by omega),front_kick 1 b hb i hi]
  split_ifs <;> first | omega | decide

end
end DeepThought.SlipFront
