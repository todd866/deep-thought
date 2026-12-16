import KickSpread

/-! A positive control. Specify a redundant family of preparations in
advance and obtain a continuous reader, even with an interior fault. -/
namespace DeepThought.KickCode
open ArrayLine ArrayIntegral KickSpread
variable {t : ℕ}

def site (t k r : ℕ) : ℤ :=
  ↑(k % (t+1) + (t+1) * (3 * (k / (t+1)) + r))

def source (t : ℕ) (j : ℤ) : ℕ :=
  j.toNat % (t+1) + (t+1) * (j.toNat / (t+1) / 3)

theorem address (t k r : ℕ) (hr : r < 3) : source t (site t k r) = k := by
  have small := Nat.mod_lt k (Nat.succ_pos t)
  simp only [source,site,Int.toNat_natCast,Nat.add_mul_mod_self_left,Nat.mod_mod,
    Nat.add_mul_div_left _ _ (Nat.succ_pos t),Nat.div_eq_of_lt small,zero_add]
  rw [show (3*(k / (t+1))+r)/3 = k / (t+1) by omega,Nat.mod_add_div]

theorem spacing (t k r : ℕ) : site t k r + t < site t k (r+1) := by
  unfold site
  rw [← add_assoc (3*(k/(t+1))) r 1,Nat.mul_succ]
  omega

def Carries (t : ℕ) (x : Space) (u : Bits) :=
  ∀ k r : ℕ, r < 3 → (x (site t k r)).1 = u k

def write (t : ℕ) (u : Bits) (extra : ℤ → Bool) : Space :=
  fun j => (u (source t j),extra j)

theorem stored (t : ℕ) (u : Bits) (extra : ℤ → Bool) : Carries t (write t u extra) u := by
  intro k r hr
  simp [write,address t k r hr]

def vote (p : Bool × Bool × Bool) := if p.1 = p.2.1 then p.1 else p.2.2

def read (t : ℕ) (z : Space) : Bits := fun k =>
  let f := fun r => (prev^[t] z (site t k r)).1
  vote (f 0,f 1,f 2)

theorem majority (a b c d : Bool)
    (h : (a = d ∧ b = d) ∨ (a = d ∧ c = d) ∨ (b = d ∧ c = d)) :
    vote (a,b,c) = d := by
  revert h
  revert a b c d
  decide

theorem correct {x z : Space} {u : Bits} (code : Carries t x u)
    (h : During t x z) : read t z = u := by
  funext k
  have hit := two_clean x z h _ _ _ (spacing t k 0) (spacing t k 1)
  dsimp only at hit
  apply majority
  rcases hit with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨(congrArg Prod.fst a).trans (code k 0 (by decide)),
      (congrArg Prod.fst b).trans (code k 1 (by decide))⟩
  · exact .inr (.inl ⟨(congrArg Prod.fst a).trans (code k 0 (by decide)),
      (congrArg Prod.fst b).trans (code k 2 (by decide))⟩)
  · exact .inr (.inr ⟨(congrArg Prod.fst a).trans (code k 1 (by decide)),
      (congrArg Prod.fst b).trans (code k 2 (by decide))⟩)

theorem continuous (t : ℕ) : Continuous (read t) := by
  apply continuous_pi
  intro k
  have cell (r : ℕ) : Continuous (fun z : Space => (prev^[t] z (site t k r)).1) :=
    ((continuous_apply _).comp (ArrayFibre.reverse.iterate t)).fst
  exact (continuous_of_discreteTopology (f := vote)).comp
    ((cell 0).prodMk ((cell 1).prodMk (cell 2)))

end DeepThought.KickCode
