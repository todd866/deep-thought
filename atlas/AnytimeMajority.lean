import ReversibleMajority
namespace DeepThought.AnytimeMajority
variable {S : Type} {N : ℕ} {state : List Bool → S} {read : S → Bool}

/-- The same continuation acts injectively, even across different start times. -/
def autonomous (s : List Bool → S) :=
  ∀ x y t, s (x ++ t) = s (y ++ t) ↔ s x = s y

/-- No constraint at a tie, including the empty history. -/
def anytime (N : ℕ) (s : List Bool → S) (f : S → Bool) :=
  ∀ l : List Bool, l.length ≤ N → ∀ v : Bool, l.count (!v) < l.count v → f (s l) = v

theorem counts (v : Bool) (k : ℕ) : (List.replicate k v).count (!v) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => cases v <;> simp [List.replicate_succ] at ih ⊢ <;> exact ih

theorem pureRead (h : anytime N state read) (v : Bool) (i : ℕ) (lo : 0 < i) (hi : i ≤ N) :
    read (state (List.replicate i v)) = v := by
  apply h _ (by simpa using hi)
  simp [counts,lo]

theorem noEarlyReturn (r : autonomous state) (h : anytime N state read) (cap : 3 ≤ N)
    (v : Bool) (i : ℕ) (lo : 0 < i) (hi : i < N) :
    state (List.replicate i v) ≠ state [] := by
  have large (k : ℕ) (a : 2 ≤ k) (b : k < N)
      (e : state (List.replicate k v) = state []) : False := by
    have d := congrArg read ((r _ _ [!v]).mpr e)
    have p : read (state (List.replicate k v ++ [!v])) = v := by
      apply h _ (by simp; omega)
      rw [List.count_append,List.count_append,counts]
      cases v <;> simp <;> omega
    rw [p] at d
    have q := pureRead h (!v) 1 (by decide) (by omega)
    have ne : v ≠ !v := by cases v <;> decide
    exact ne (d.trans q)
  intro e
  by_cases a : 2 ≤ i
  · exact large i a hi e
  have : i = 1 := by omega
  subst i
  exact large 2 (by decide) cap (((r _ _ [v]).mpr e).trans e)

def sample (s : List Bool → S) (p : Bool × Fin N) :=
  s (List.replicate (p.2.val+1) p.1)

theorem inject (r : autonomous state) (h : anytime N state read) (cap : 3 ≤ N) :
    Function.Injective (sample (N := N) state) := by
  have apart (v : Bool) (i j : Fin N) (lt : i.val < j.val)
      (e : state (List.replicate (i.val+1) v) = state (List.replicate (j.val+1) v)) :
      False := by
    apply noEarlyReturn r h cap v (j.val-i.val) (by omega) (by omega)
    apply (r _ _ (List.replicate (i.val+1) v)).mp
    rw [← List.replicate_add,show j.val-i.val+(i.val+1) = j.val+1 by omega,List.nil_append]
    exact e.symm
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  change state (List.replicate (i.val+1) a) = state (List.replicate (j.val+1) b) at e
  have u := congrArg read e
  rw [pureRead h _ _ (by omega) (by omega),pureRead h _ _ (by omega) (by omega)] at u
  subst b
  rcases lt_trichotomy i.val j.val with p|p|p
  · exact (apart a i j p e).elim
  · rw [Fin.ext p]
  · exact (apart a j i p e.symm).elim

theorem extra (r : autonomous state) (h : anytime N state read) (cap : 3 ≤ N) :
    ¬ Function.Surjective (sample (N := N) state) := by
  intro all
  obtain ⟨⟨v,i⟩,e⟩ := all (state [])
  change state (List.replicate (i.val+1) v) = state [] at e
  have z : read (state []) = v := e ▸ pureRead h v (i.val+1) (by omega) (by omega)
  have back (x : List Bool) (k : read (state (x ++ [v])) = v) : read (state x) = v := by
    obtain ⟨⟨w,j⟩,d⟩ := all (state (x ++ [v]))
    change state (List.replicate (j.val+1) w) = state (x ++ [v]) at d
    have a := congrArg read d
    rw [pureRead h _ _ (by omega) (by omega),k] at a
    subst w
    rw [List.replicate_add] at d
    have m := (r _ _ [v]).mp d
    rw [← m]
    by_cases p : j.val = 0
    · rw [p]; exact z
    · exact pureRead h v _ (by omega) (by omega)
  have t := back [!v] (back [!v,v] (h _ (by simpa using cap) v (by cases v <;> decide)))
  have u := pureRead h (!v) 1 (by decide) (by omega)
  have ne : v ≠ !v := by cases v <;> decide
  exact ne (t.symm.trans u)

theorem lower [Fintype S] (r : autonomous state) (h : anytime N state read) (cap : 3 ≤ N) :
    2*N+1 ≤ Fintype.card S := by
  have a := Fintype.card_le_of_injective _ (inject r h cap)
  have b : Fintype.card (Bool × Fin N) ≠ Fintype.card S := by
    intro e
    exact extra r h cap (((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inject r h cap,e⟩).2)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at a b
  omega

abbrev Dial (N : ℕ) := ZMod (2*N+1)

def margin (N : ℕ) (x : List Bool) : Dial N :=
  (x.count true : Dial N) - (x.count false : Dial N)

def positive (N : ℕ) (z : Dial N) := decide (z.val ≤ N)

theorem rotate (N : ℕ) (x y : List Bool) :
    margin N (x ++ y) = margin N x + margin N y := by
  simp only [margin,List.count_append,Nat.cast_add]
  abel

theorem clockFree (N : ℕ) : autonomous (margin N) := by
  intro x y t
  rw [rotate,rotate,add_left_inj]

theorem residue (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) (ne : a ≠ b) :
    positive N ((a : Dial N) - b) = decide (b < a) := by
  unfold positive
  rcases lt_or_gt_of_ne ne with small|large
  · have step : ((a : Dial N) - b) = ((2*N+1+a-b : ℕ) : Dial N) := by
      rw [Nat.cast_sub (by omega : b ≤ 2*N+1+a),Nat.cast_add,
        ZMod.natCast_self,zero_add]
    rw [step,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    simp [show ¬2*N+1+a-b ≤ N by omega,show ¬b < a by omega]
  · rw [← Nat.cast_sub large.le,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    simp [large,show a-b ≤ N by omega]

theorem ready (N : ℕ) : anytime N (margin N) (positive N) := by
  intro x len v h
  have a := (List.count_le_length (a := true) (l := x)).trans len
  have b := (List.count_le_length (a := false) (l := x)).trans len
  unfold margin
  cases v
  · change x.count true < x.count false at h
    rw [residue _ _ _ a b h.ne,decide_eq_false (by omega)]
  · change x.count false < x.count true at h
    rw [residue _ _ _ a b h.ne',decide_eq_true h]

theorem attained (N : ℕ) :
    Fintype.card (Dial N) = 2*N+1 ∧ autonomous (margin N) ∧ anytime N (margin N) (positive N) :=
  ⟨ZMod.card _,clockFree N,ready N⟩

theorem finiteLimit [Fintype S] (r : autonomous state) :
    ¬ ∀ n, anytime n state read := by
  intro h
  have a := lower r (h (Fintype.card S+3)) (by omega)
  omega

def timed (N : ℕ) (s : List Bool → S) (f : ℕ → S → Bool) :=
  ∀ l : List Bool, l.length ≤ N → ∀ v : Bool, l.count (!v) < l.count v →
    f l.length (s l) = v

theorem split (x : List Bool) : x.count true + x.count false = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp <;> omega

theorem timedLower [Fintype S] {f : ℕ → S → Bool} (m : ℕ) (r : autonomous state)
    (h : timed (2*m+1) state f) : 2*m+2 ≤ Fintype.card S := by
  apply ReversibleMajority.capacity (m := m) (read := f (2*m+1))
      (state := state) (fun x y _ t => r x y t)
  intro l len
  have eq := split l
  have k := h l len.le
  rw [len] at k
  unfold ReversibleMajority.yes
  by_cases a : m < l.count true
  · rw [decide_eq_true a]
    exact k true (by simp; omega)
  · rw [decide_eq_false a]
    exact k false (by simp; omega)

def counter (N : ℕ) (x : List Bool) : ZMod (N+1) := x.count true
def inspect (N t : ℕ) (z : ZMod (N+1)) := decide (t < 2*z.val)

theorem timedUpper (N : ℕ) :
    Fintype.card (ZMod (N+1)) = N+1 ∧ autonomous (counter N) ∧
    timed N (counter N) (inspect N) := by
  refine ⟨ZMod.card _,?_,?_⟩
  · intro x y t
    simp only [counter,List.count_append,Nat.cast_add,add_left_inj]
  · intro x len v h
    have a := split x
    unfold inspect counter
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    cases v <;> simp at h ⊢ <;> omega
end DeepThought.AnytimeMajority
