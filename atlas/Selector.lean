import Relay
namespace DeepThought.Selector
open DeepThought.Relay DeepThought.Trio
noncomputable section

abbrev Cell := Fin 5 × Fin 5
abbrev Tag := Fin 8

/-- The specification fixes eight boxes independently of the selector. -/
def row : Tag → ℤ := ![0,1,1,2,3,3,4,4]
def col : Tag → ℤ := ![4,1,3,0,2,4,1,2]

def base (p : Cell) : Tag :=
  (![![0,6,6,7,0],![0,1,1,2,0],![3,1,1,2,2],![3,3,4,4,5],![5,6,4,7,5]] p.1) p.2

def probe : Cell := (4,2)
def west : Cell := (0,2)
def east : Cell := (4,3)

def move (s : Fin 3) : Equiv.Perm Cell :=
  if s = 0 then Equiv.refl _
  else if s = 1 then Equiv.swap probe east
  else (Equiv.swap probe west).trans (Equiv.swap probe east)

def emit (s : Fin 3) (p : Cell) := base (move s p)

set_option maxHeartbeats 2000000 in
theorem valid (s : Fin 3) (x y : Fin 5) :
    hit x (row (emit s (x,y))) ∧ hit y (col (emit s (x,y))) := by
  revert s x y
  decide

def code (s : Fin 3) : RelayCode (Fin 5) (Fin 5) Tag where
  l := bin
  r := bin
  join x y := emit s (x,y)
  d z t := read (row t) z
  e z t := read (col t) z
  first x y _z b p := readBin (valid s (bin x) (bin y)).1 b p
  second x y _z b p := readBin (valid s (bin x) (bin y)).2 b p

theorem optimal (s : Fin 3) {A B C : Type} [Fintype C] (P : RelayCode A B C) :
    Fintype.card Tag ≤ Fintype.card C ∧ Nonempty (RelayCode (Fin 5) (Fin 5) Tag) :=
  ⟨by simpa [Tag] using outputMin P,⟨code s⟩⟩

theorem diagnostic (s t : Fin 3) : emit s probe = emit t probe ↔ s = t := by
  revert s t
  decide

theorem physicalProbe (s t : Fin 3) :
    (code s).join ((code s).l (9/5)) ((code s).r 1) =
    (code t).join ((code t).l (9/5)) ((code t).r 1) ↔ s = t := by
  have h : (bin (9/5), bin 1) = probe := by
    apply Prod.ext <;> apply Fin.ext <;> norm_num [probe,bin,SlipSchedule.residue]
  change emit s (bin (9/5), bin 1) = emit t (bin (9/5), bin 1) ↔ _
  rw [h,diagnostic]

theorem unchanged (s : Fin 3) (p : Cell) (a : p ≠ probe) (b : p ≠ west) (c : p ≠ east) :
    emit s p = base p := by
  have h : move s p = p := by
    unfold move
    split
    · rfl
    split
    · exact Equiv.swap_apply_of_ne_of_ne a c
    · simp only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne a c]
  exact congrArg base h

def batch {n : ℕ} (s : Fin n → Fin 3) (v : Fin n → Cell) := fun i => emit (s i) (v i)

theorem identifiable (n : ℕ) :
    Function.Injective (fun s : Fin n → Fin 3 => batch s (fun _ => probe)) := by
  intro s t h
  funext i
  exact (diagnostic _ _).mp (congrFun h i)

def shuffle {n : ℕ} (s : Fin n → Fin 3) : Equiv.Perm (Fin n → Cell) where
  toFun v i := move (s i) (v i)
  invFun v i := (move (s i)).symm (v i)
  left_inv _v := funext (fun _ => Equiv.symm_apply_apply _ _)
  right_inv _v := funext (fun _ => Equiv.apply_symm_apply _ _)

/-- All aggregate statistics on a full uniform grid agree, even joint ones. -/
theorem totals {n : ℕ} (s t : Fin n → Fin 3) (f : (Fin n → Tag) → ℕ) :
    ∑ v, f (batch s v) = ∑ v, f (batch t v) := by
  let g := fun v : Fin n → Cell => f (fun i => base (v i))
  exact (Equiv.sum_comp (shuffle s) g).trans (Equiv.sum_comp (shuffle t) g).symm

theorem distinctCount (n : ℕ) :
    Fintype.card (Set.range (@batch n)) = 3^n := by
  have inj : Function.Injective (@batch n) := by
    intro s t h
    exact identifiable n (congrFun h (fun _ => probe))
  rw [Fintype.card_congr (Equiv.ofInjective _ inj).symm]
  simp

theorem histogram {n : ℕ} (s t : Fin n → Fin 3) (z : Fin n → Tag) :
    (Finset.univ.filter (fun v => batch s v = z)).card =
    (Finset.univ.filter (fun v => batch t v = z)).card := by
  simpa [Finset.sum_boole] using totals s t (fun u => if u = z then 1 else 0)

end
end DeepThought.Selector
