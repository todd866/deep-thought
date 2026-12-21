import RankTree
namespace DeepThought.RankJoint
open DeepThought.RankSearch Real
noncomputable section

-- Four blocks on each axis. The low three bits select a cell other than (2,2).
def row (a : Fin 128) : Fin 12 :=
  ⟨3*(a.val/32) + (if a.val%8 ≥ 6 then 2 else if a.val%8 ≥ 4 then a.val%2 else (a.val%4)/2), by split_ifs <;> omega⟩
def col (a : Fin 128) : Fin 12 :=
  ⟨3*(a.val/8%4) + (if a.val%8 ≥ 4 ∧ a.val%8 < 6 then 2 else a.val%2), by split_ifs <;> omega⟩

abbrev Ask := ℕ → Fin 11 → Bool
abbrev Pair := Bool × Bool
abbrev Record7 := Pair × Pair × Bool × Bool × Bool

def block (Q : Ask) : Pair :=
  let high := Q 0 5
  (high,Q 1 (if high then 8 else 2))

def value (p : Pair) := 2*p.1.toNat + p.2.toNat

def cut (p : Pair) (upper : Bool) : Fin 11 :=
  ⟨3*value p + upper.toNat,by
    have b : ∀ u : Bool, u.toNat ≤ 1 := by decide
    unfold value
    have := b p.1
    have := b p.2
    have := b upper
    omega⟩

def record (X Y : Ask) : Record7 :=
  let u := block X
  let v := block Y
  let outer := X 2 (cut u true) || Y 2 (cut v true)
  let high := X 3 (cut u outer)
  let low := if outer && !high then X 4 (cut u false) else Y 4 (cut v false)
  (u,v,outer,high,low)

def decode (r : Record7) : ℕ :=
  32*value r.1 + 8*value r.2.1 + 4*r.2.2.1.toNat +
    2*r.2.2.2.1.toNat + r.2.2.2.2.toNat

def ideal (j : Fin 12) : Ask := fun _ i => decide (i.val < j.val)

theorem table : ∀ a : Fin 128, decode (record (ideal (row a)) (ideal (col a))) = a.val := by
  decide +kernel

theorem reads {R : Reader} {j : Fin 12} {G d : ℝ}
    (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24) (r : Valid R j G d (G*sin d)) :
    answer R = ideal j := by
  funext n i
  exact Bool.eq_iff_iff.mpr (by simpa [ideal] using reliable hG hd hu r n i)

theorem seven {G d : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24)
    (a : Fin 128) (R S : Reader)
    (r : Valid R (row a) G d (G*sin d)) (s : Valid S (col a) G d (G*sin d)) :
    decode (record (answer R) (answer S)) = a.val := by
  rw [reads hG hd hu r,reads hG hd hu s,table]

theorem bijective : Function.Bijective (fun a => record (ideal (row a)) (ideal (col a))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b e
    exact Fin.ext ((table a).symm.trans ((congrArg decode e).trans (table b)))
  · simp [Record7,Pair]

theorem separation {x : ℕ} (t : DeepThought.RankTree.Tree 7 12 12 x) :
    x + 16 ≤ Fintype.card Record7 := by
  have h := DeepThought.RankTree.seven t
  simp [Record7,Pair]
  omega

theorem noSpareRecord (a : Fin 128) (r : Record7)
    (changed : r ≠ record (ideal (row a)) (ideal (col a))) :
    ∃ b : Fin 128, b ≠ a ∧ r = record (ideal (row b)) (ideal (col b)) ∧
      decode r = b.val := by
  obtain ⟨b,h⟩ := bijective.2 r
  subst r
  exact ⟨b,fun e => changed (by rw [e]),rfl,table b⟩
end
end DeepThought.RankJoint
