import AutonomousTick
namespace DeepThought.UnorientedTick
open AutonomousTick
noncomputable section
variable {X : Type} (F : Equiv.Perm X)

/-- A labelling of the vertices of an n-gon, represented by periodic
coordinates. Either orientation is permitted independently on each edge. -/
structure Fits (n : ℕ) (c : ℕ → X) : Prop where
  close : ∀ i, c (i+n) = c i
  edge : ∀ i, F (c i) = c (i+1) ∨ F (c (i+1)) = c i
  distinct : ∀ i, c i ≠ c (i+2)

def orbit (x : X) (i : ℕ) := F^[i] x

variable {F} {n : ℕ} {c : ℕ → X}

theorem reverse_rule (h : Fits F n c) : Fits F.symm n c := by
  refine ⟨h.close,?_,h.distinct⟩
  intro i
  rcases h.edge i with e|e
  · exact Or.inr (by rw [← e,Equiv.symm_apply_apply])
  · exact Or.inl (by rw [← e,Equiv.symm_apply_apply])

theorem propagate (h : Fits F n c) (e : F (c 0) = c 1) :
    c = orbit F (c 0) := by
  have all (i : ℕ) : F (c i) = c (i+1) := by
    induction i with
    | zero => exact e
    | succ i ih =>
      rcases h.edge (i+1) with a|a
      · exact a
      · exact (h.distinct i (F.injective (ih.trans a.symm))).elim
  funext i
  unfold orbit
  induction i with
  | zero => rfl
  | succ i ih => rw [← all i,ih,Function.iterate_succ_apply']

theorem coherent (h : Fits F n c) :
    c = orbit F (c 0) ∨ c = orbit F.symm (c 0) := by
  rcases h.edge 0 with e|e
  · exact Or.inl (propagate h e)
  · exact Or.inr (propagate (reverse_rule h) (by rw [← e,Equiv.symm_apply_apply]))

variable (F) (x : X)
theorem invert (m : ℕ) : F.symm^[m] x = x ↔ F^[m] x = x := by
  have l : Function.LeftInverse F F.symm := F.apply_symm_apply
  have r : Function.LeftInverse F.symm F := F.symm_apply_apply
  constructor
  · intro h
    simpa only [h] using l.iterate m x
  · intro h
    simpa only [h] using r.iterate m x

theorem realise (close : F^[n] x = x) (nonfold : F^[2] x ≠ x) :
    Fits F n (orbit F x) := by
  constructor
  · intro i; unfold orbit; rw [Function.iterate_add_apply,close]
  · intro i; left; unfold orbit; rw [Function.iterate_succ_apply']
  · intro i e
    unfold orbit at e
    rw [Function.iterate_add_apply] at e
    exact nonfold ((F.injective.iterate i) e.symm)

theorem opposite (nonfold : F^[2] x ≠ x) :
    orbit F x ≠ orbit F.symm x := by
  intro h
  have eq : F x = F.symm x := congrFun h 1
  apply nonfold
  change F (F x) = x
  rw [eq,F.apply_symm_apply]

theorem classify (nonfold : F^[2] x ≠ x) (n : ℕ) :
    (∃ c, Fits F n c ∧ c 0 = x) ↔ F^[n] x = x := by
  constructor
  · rintro ⟨c,h,rfl⟩
    have e := h.close 0
    rw [zero_add] at e
    rcases coherent h with a|a
    · exact (congrFun a n).symm.trans e
    · exact (invert F (c 0) n).mp ((congrFun a n).symm.trans e)
  · intro close
    exact ⟨_,realise F x close nonfold,rfl⟩

theorem both (nonfold : F^[2] x ≠ x) (close : F^[n] x = x) :
    Fits F n (orbit F x) ∧ Fits F n (orbit F.symm x) ∧ orbit F x ≠ orbit F.symm x := by
  have h := realise F.symm x ((invert F x n).mpr close) (mt (invert F x 2).mp nonfold)
  exact ⟨realise F x close nonfold,reverse_rule h,opposite F x nonfold⟩

variable {N : ℕ} [NeZero N] (z : ZMod N)

theorem returns (m : ℕ) :
    (step z)^[m] (0,true) = (0,true) ↔ addOrderOf z + 1 ∣ m := by
  let p := addOrderOf z + 1
  have loops (k : ℕ) : (step z)^[p*k] (0,true) = (0,true) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,show (step z)^[p] (0,true) = (0,true) from restart z,ih]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    change m % p = 0
    by_contra bad
    have e : (step z)^[m % p + p * (m/p)] (0,true) = (0,true) := by rwa [Nat.mod_add_div]
    rw [Function.iterate_add_apply,loops] at e
    exact first z _ (Nat.pos_of_ne_zero bad) (Nat.mod_lt m (Nat.succ_pos _)) e
  · rintro ⟨k,rfl⟩
    exact loops k

theorem ring (hp : 1 < addOrderOf z) (m : ℕ) :
    (∃ c, Fits (step z) m c ∧ c 0 = (0,true)) ↔ addOrderOf z + 1 ∣ m :=
  (classify (step z) (0,true) (first z 2 (by decide) (by omega)) m).trans (returns z m)


/-- The current vertex plus one orientation bit supports both traversals. -/
def walk : Equiv.Perm (X × Bool) where
  toFun s := (if s.2 then F s.1 else F.symm s.1, s.2)
  invFun s := (if s.2 then F.symm s.1 else F s.1, s.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

theorem implement (h : Fits F n c) :
    ∃ b : Bool, ∀ i, walk F (c i,b) = (c (i+1),b) := by
  rcases coherent h with a|a
  · refine ⟨true,?_⟩
    intro i
    rw [congrFun a (i+1),congrFun a i]
    simp [walk,orbit,Function.iterate_succ_apply']
  · refine ⟨false,?_⟩
    intro i
    rw [congrFun a (i+1),congrFun a i]
    simp [walk,orbit,Function.iterate_succ_apply']

theorem bit_needed (nonfold : F^[2] x ≠ x) (close : F^[n] x = x)
    {M : Type} (predict : X → M → X)
    (works : ∀ w, Fits F n w → w 0 = x → ∃ m, predict x m = w 1) :
    Nonempty (Bool ↪ M) := by
  obtain ⟨p,q,_⟩ := both F x nonfold close
  obtain ⟨a,ha⟩ := works _ p rfl
  obtain ⟨b,hb⟩ := works _ q rfl
  have ne : a ≠ b := by
    intro e
    have h : F x = F.symm x := ha.symm.trans ((congrArg (predict x) e).trans hb)
    apply nonfold
    change F (F x) = x
    rw [h,F.apply_symm_apply]
  refine ⟨⟨fun i => if i then a else b,?_⟩⟩
  intro i j
  cases i <;> cases j <;> simp [ne,Ne.symm ne]

omit [NeZero N] in
def preview (bits : Bool × Bool) : ZMod N × ZMod N :=
  let s := walk (step z) ((0,bits.1),bits.2)
  (s.1.1,(walk (step z) s).1.1)

omit [NeZero N] in
theorem separate (hz : z ≠ 0) (asym : z ≠ -z) :
    Function.Injective (preview z) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [preview,walk,step,bump,AutonomousTick.flip,hz,Ne.symm hz,asym,Ne.symm asym] at h ⊢

omit [NeZero N] in
theorem joint_memory (hz : z ≠ 0) (asym : z ≠ -z) {M : Type}
    (read : M → ZMod N × ZMod N) (cover : ∀ bits, ∃ m, read m = preview z bits) :
    Nonempty ((Bool × Bool) ↪ M) := by
  choose encode he using cover
  refine ⟨⟨encode,?_⟩⟩
  intro i j e
  exact separate z hz asym ((he i).symm.trans ((congrArg read e).trans (he j)))

end
end DeepThought.UnorientedTick
