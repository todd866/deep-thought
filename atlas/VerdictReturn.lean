import VerdictDepth

/-! Restore the starting configuration using only forward blocks and
visible blank returns. Different apparent blanks are allowed. -/
namespace DeepThought.VerdictReturn
open Function DeepThought.FirstVerdict DeepThought.VerdictDepth
open scoped Classical
noncomputable section

variable {Q A : Type}

-- On any finite reversible orbit, a full return needs at most |Q| steps.
theorem period [Fintype Q] (F : Q → Q) (inj : Injective F) (x : Q) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card Q ∧ F^[n] x = x := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card Q+1) => F^[i.val] x) (by simp)
  have diff (v w : Fin (Fintype.card Q+1)) (lt : v < w) (h : F^[v.val] x = F^[w.val] x) :
      ∃ n, 0 < n ∧ n ≤ Fintype.card Q ∧ F^[n] x = x := by
    refine ⟨w.val-v.val,Nat.sub_pos_of_lt lt,by omega,?_⟩
    apply inj.iterate v.val
    rw [← iterate_add_apply,Nat.add_sub_of_le lt.le]
    exact h.symm
  exact (lt_or_gt_of_ne ne).elim (fun h => diff i j h eq) (fun h => diff j i h eq.symm)

def visits : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (visits n) (n+1)

theorem visits_pos (n : ℕ) : 0 < visits n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.lcm_pos ih (Nat.zero_lt_succ _)

theorem divides {n m : ℕ} (pos : 0 < m) (le : m ≤ n) : m ∣ visits n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [visits]
    rcases le.eq_or_lt with eq|lt
    · rw [eq]; exact Nat.dvd_lcm_right _ _
    exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem least {n t : ℕ} (h : ∀ m, 0 < m → m ≤ n → m ∣ t) : visits n ∣ t := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    exact Nat.lcm_dvd (ih fun m hm le => h m hm (by omega)) (h _ (by omega) le_rfl)

variable [Fintype Q] (F : Equiv.Perm Q) (B : Q → Prop)

theorem returns (x : Subtype B) : ∃ n, 0 < n ∧ B (F^[n] x.val) := by
  obtain ⟨n,p,_,eq⟩ := period F F.injective x.val
  exact ⟨n,p,eq.symm ▸ x.property⟩

def waitFor (x : Subtype B) := Nat.find (returns F B x)

theorem wait_spec (x : Subtype B) :
    0 < waitFor F B x ∧ B (F^[waitFor F B x] x.val) := Nat.find_spec (returns F B x)

theorem wait_bound (x : Subtype B) : waitFor F B x ≤ Fintype.card Q := by
  obtain ⟨n,p,le,eq⟩ := period F F.injective x.val
  exact (Nat.find_min' (returns F B x) (show 0 < n ∧ B (F^[n] x.val) from
    ⟨p,eq.symm ▸ x.property⟩)).trans le

def next (x : Subtype B) : Subtype B :=
  ⟨_,(wait_spec F B x).2⟩

theorem first (x : Subtype B) {j : ℕ} (pos : 0 < j) (lt : j < waitFor F B x) :
    ¬ B (F^[j] x.val) := fun h =>
  (not_le_of_gt lt) (Nat.find_min' (returns F B x) ⟨pos,h⟩)

theorem next_inj : Injective (next F B) := by
  have tie (x y : Subtype B) (le : waitFor F B x ≤ waitFor F B y)
      (e : next F B x = next F B y) : x = y := by
    have eq : F^[waitFor F B x] x.val = F^[waitFor F B y] y.val := congrArg Subtype.val e
    have same : x.val = F^[waitFor F B y - waitFor F B x] y.val := by
      apply F.injective.iterate (waitFor F B x)
      rw [← iterate_add_apply,Nat.add_sub_of_le le]
      exact eq
    rcases le.eq_or_lt with eq'|lt
    · apply Subtype.ext
      simpa [eq'] using same
    have p := (wait_spec F B x).1
    exact (first F B y (Nat.sub_pos_of_lt lt) (by omega) (same ▸ x.property)).elim
  intro x y e
  rcases le_total (waitFor F B x) (waitFor F B y) with le|le
  · exact tie x y le e
  · exact (tie y x le e.symm).symm

theorem restore {n : ℕ} (small : Nat.card (Subtype B) ≤ n) (x : Subtype B) :
    (next F B)^[visits n] x = x := by
  rw [Nat.card_eq_fintype_card] at small
  obtain ⟨k,p,le,back⟩ := period _ (next_inj F B) x
  obtain ⟨t,eq⟩ := divides p (le.trans small)
  rw [eq,iterate_mul]
  exact iterate_fixed back t

-- Only the output at each block boundary determines the next return.
abbrev Word (A : Type) := List (Option A × Option A)

variable (u : Driver A Q) (out : Q → Option A)

def block : Word A → Equiv.Perm Q
  | [] => Equiv.refl _
  | h::w => (u h.1).trans (block w)

def passes (x : Q) : Word A → Prop
  | [] => True
  | h::w => out (u h.1 x) = h.2 ∧ passes (u h.1 x) w

abbrev Ready (out : Q → Option A) := {q : Q // out q = none}

def after (s : ℕ) (x : Ready out) (w : Word A) : Ready out :=
  (next (block u w) (fun q => out q = none))^[visits (s+1)] x

def series (echo : Bool) (s : ℕ) (x : Ready out) : List (Word A) → Prop
  | [] => True
  | w::ws => passes u out x.val w ∧
      series echo s (if echo then after u out s (after u out s x w) w else after u out s x w) ws

theorem restart (echo : Bool) {s : ℕ} (bound : Nat.card (Ready out) ≤ s+1)
    (x : Ready out) (ws : List (Word A)) :
    series u out echo s x ws ↔ ∀ w ∈ ws, passes u out x.val w := by
  induction ws with
  | nil => simp [series]
  | cons w ws ih =>
    have h : after u out s x w = x := restore (block u w) _
      bound x
    simp [series,h,ih]

theorem individual (echo : Bool) (s : ℕ) (x : Ready out) (ws : List (Word A)) :
    series u out echo s x ws → ∀ w ∈ ws, ∃ y : Ready out, passes u out y.val w := by
  induction ws generalizing x with
  | nil => simp
  | cons w ws ih =>
    intro h v hv
    rcases List.mem_cons.mp hv with rfl|hw
    · exact ⟨x,h.1⟩
    · exact ih _ h.2 v hw


-- A word stores both the physical inputs and the expected post-readings.
inductive Plan (a : A) : ℕ → ℕ → Word A → Prop
| start : Plan a 0 0 []
| hit {i j : ℕ} {w : Word A} : Plan a i j w →
    Plan a (i+1) j (w ++ [(some a,some a)])
| gap {i j : ℕ} {w : Word A} (c : Option A) : c ≠ some a → (i = 0 → c = none) →
    Plan a i j w → Plan a i (j+1) (w ++ [(c,expected a i)])

variable {a : A} {i j s : ℕ} {w : Word A} {r : A → ℕ} {ws : List (Word A)}

structure Suite (r : A → ℕ) (s : ℕ) (ws : List (Word A)) : Prop where
  legal : ∀ w ∈ ws, ∃ a i j, Plan a i j w ∧ i ≤ r a ∧ j ≤ s+1
  cover : ∀ a i j w, Plan a i j w → i ≤ r a → j ≤ s+1 → ∃ v, w ++ v ∈ ws

section Words
omit [Fintype Q]
theorem concat (w v : Word A) (x : Q) :
    block u (w++v) x = block u v (block u w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih => exact ih (u t.1 x)

theorem split_test (w v : Word A) (x : Q) :
    passes u out x (w++v) ↔ passes u out x w ∧ passes u out (block u w x) v := by
  induction w generalizing x with
  | nil => simp [passes,block]
  | cons t w ih => simp [passes,block,ih,and_assoc]

theorem execute (p : Plan a i j w) (x : Q) :
    Run u x a i j (block u w x) := by
  induction p with
  | start => exact Run.start
  | hit _ ih => rw [concat]; exact ih.hit
  | gap c ne leg _ ih => rw [concat]; exact ih.gap c ne leg

theorem realise {x q : Q} (t : Run u x a i j q) :
    ∃ w, Plan a i j w ∧ block u w x = q := by
  induction t with
  | start => exact ⟨[],Plan.start,rfl⟩
  | hit _ ih =>
    obtain ⟨v,p,rfl⟩ := ih
    exact ⟨_,p.hit,by rw [concat];rfl⟩
  | gap c ne legal _ ih =>
    obtain ⟨v,p,rfl⟩ := ih
    exact ⟨_,p.gap c ne legal,by rw [concat];rfl⟩

theorem finish_read (x : Ready out) (p : Plan a i j w) (h : passes u out x.val w) :
    out (block u w x.val) = expected a i := by
  cases p with
  | start => exact x.property
  | hit p => rw [concat]; exact ((split_test u out _ _ _).mp h).2.1
  | gap _ _ _ _ => rw [concat]; exact ((split_test u out _ _ _).mp h).2.1

theorem run_check (x : Q) (t : Tested r u x out (s+1)) (p : Plan a i j w)
    (hi : i ≤ r a) (hj : j ≤ s+1) : passes u out x w := by
  induction p with
  | start => exact True.intro
  | hit p ih =>
    refine (split_test u out _ _ _).mpr ⟨ih (by omega) hj,?_,True.intro⟩
    exact t _ _ _ _ (execute u p x).hit hi hj
  | gap c ne legal p ih =>
    refine (split_test u out _ _ _).mpr ⟨ih hi (by omega),?_,True.intro⟩
    exact t _ _ _ _ ((execute u p x).gap c ne legal) hi hj

theorem sweep (spec : Suite r s ws) (x : Ready out) :
    (∀ w ∈ ws, passes u out x.val w) ↔ Tested r u x.val out (s+1) := by
  constructor
  · intro h a i j q t hi hj
    obtain ⟨v,p,rfl⟩ := realise u t
    obtain ⟨l,m⟩ := spec.cover _ _ _ _ p hi hj
    exact finish_read u out x p ((split_test u out v l _).mp (h _ m)).1
  · intro h v m
    obtain ⟨a,i,j,p,hi,hj⟩ := spec.legal _ m
    exact run_check u out _ h p hi hj

def copies (a : A) (n : ℕ) : Word A := List.replicate n (some a,some a)

theorem straight (a : A) (n : ℕ) : Plan a n 0 (copies a n) := by
  induction n with
  | zero => exact Plan.start
  | succ n ih =>
    simpa [copies,List.replicate_succ',List.replicate_add] using ih.hit

theorem check_row (x : Q) (n : ℕ) (h : passes u out x (copies a n)) :
    ∀ i < n, out (stage u x a i) = some a := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    change out (u (some a) x) = some a ∧ passes u out (u (some a) x) (copies a n) at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      unfold stage
      rw [iterate_succ_apply]
      exact ih _ h.2 i (by omega)

-- Each successful pure row reserves its states even if it began at
-- a different hidden blank. No restoration assumption enters the count.
def Rows (r : A → ℕ) (u : Driver A Q) (out : Q → Option A) :=
  ∀ a, ∃ x : Ready out, ∀ i < r a, out (stage u x.val a i) = some a

theorem rows (spec : Suite r s ws)
    (h : ∀ w ∈ ws, ∃ x : Ready out, passes u out x.val w) : Rows r u out := by
  intro a
  obtain ⟨v,m⟩ := spec.cover _ _ _ _ (straight a (r a)) le_rfl (Nat.zero_le _)
  obtain ⟨x,hx⟩ := h _ m
  exact ⟨x,check_row u out _ _ ((split_test u out _ _ _).mp hx).1⟩

theorem different (x : Ready out) {n : ℕ}
    (h : ∀ i < n, out (stage u x.val a i) = some a) {i j : ℕ}
    (lt : i < j) (le : j < n) : stage u x.val a i ≠ stage u x.val a j := by
  intro eq
  unfold stage at eq
  rw [show j+1 = i+1+(j-i) by omega,iterate_add_apply _ (i+1) (j-i)] at eq
  have e := ((u (some a)).injective.iterate (i+1)) eq
  have p := h (j-i-1) (by omega)
  unfold stage at p
  rw [show j-i-1+1 = j-i by omega,← e,x.property] at p
  contradiction

end Words
variable [Fintype A] (room : Fintype.card Q ≤ (∑ a, r a) + 1 + s)
include room

theorem blank_count (observed : Rows r u out) : Nat.card (Ready out) ≤ s+1 := by
  choose x hx using observed
  let enc : Ready out ⊕ (Σ a, Fin (r a)) → Q := Sum.elim Subtype.val
    (fun p => stage u (x p.1).val p.1 p.2.val)
  have inj : Injective enc := by
    rintro (y|⟨a,i⟩) (z|⟨c,j⟩) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · have a1 : y.val = stage u (x c).val c j.val := eq
      have h := congrArg out a1
      rw [y.property,hx c _ j.isLt] at h
      contradiction
    · have a1 : stage u (x a).val a i.val = z.val := eq
      have h := congrArg out a1
      rw [z.property,hx a _ i.isLt] at h
      contradiction
    · change stage u (x a).val a i.val = stage u (x c).val c j.val at eq
      have h := congrArg out eq
      rw [hx a _ i.isLt,hx c _ j.isLt] at h
      cases Option.some.inj h
      have h1 : i = j := by
        rcases lt_trichotomy i.val j.val with lt|lt|lt
        · exact (different u out _ (hx a) lt j.isLt eq).elim
        · exact Fin.ext lt
        · exact (different u out _ (hx a) lt i.isLt eq.symm).elim
      rw [h1]
  have n := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at n
  rw [Nat.card_eq_fintype_card]
  omega

theorem exact_return (echo : Bool) (x : Ready out) (spec : Suite r s ws) (h : series u out echo s x ws)
    (y : Ready out) (w : Word A) : after u out s y w = y :=
  restore (block u w) _ (blank_count u out room (rows u out spec (individual u out echo s x ws h))) y

theorem one_preparation [Nonempty A] (echo : Bool) (x : Ready out) (spec : Suite r s ws) :
    series u out echo s x ws ↔ Keeps r u x.val out := by
  have link := (sweep u out spec x).trans (certification room)
  constructor
  · intro h
    have bound := blank_count u out room (rows u out spec (individual u out echo s x ws h))
    exact link.mp ((restart u out echo bound x ws).mp h)
  · intro h
    have pass := link.mpr h
    have bound := blank_count u out room (rows u out spec (fun w m => ⟨x,pass w m⟩))
    exact (restart u out echo bound x ws).mpr pass


-- One forward step of the joint experiment. The controller picks the input
-- first. The new display selects the controller permutation, so both stages
-- are invertible even on states outside the intended run.
omit room
section Circuit
omit [Fintype Q] [Fintype A]
variable {C : Type}

def joint (choose : C → Option A) (react : Option A → Equiv.Perm C) :
    Equiv.Perm (Q × C) where
  toFun p := let y := u (choose p.2) p.1
             (y,react (out y) p.2)
  invFun p := let c := (react (out p.1)).symm p.2
              ((u (choose c)).symm p.1,c)
  left_inv p := by simp
  right_inv p := by simp

-- A register updated by a fixed translation on each control position can
-- be recovered by first reversing the control permutation.
def accumulate {R : Type} [AddGroup R] (turn : Equiv.Perm C) (delta : C → R) :
    Equiv.Perm (C × R) where
  toFun p := (turn p.1,p.2 + delta p.1)
  invFun p := (turn.symm p.1,p.2 - delta (turn.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

end Circuit

-- The first return distance can be subtracted on the second traversal.
-- Before its first return, a counter modulo D identifies the first copy.
omit [Fintype A] in
theorem timing {D : ℕ} (limit : Fintype.card Q ≤ D) (s : ℕ)
    (small : Nat.card (Ready out) ≤ s+1) (x : Ready out) (w : Word A) :
    let gap := waitFor (block u w) (fun q => out q = none)
    (∀ j < gap x, ((j : ℕ) : ZMod D) = 0 ↔ j = 0) ∧
    ((gap x : ZMod D) - gap (after u out s x w)) = 0 := by
  have hx : after u out s x w = x := restore (block u w) _ small x
  dsimp only
  refine ⟨?_,by rw [hx,sub_self]⟩
  intro j hj
  have h := hj.trans_le ((wait_bound _ _ _).trans limit)
  constructor
  · intro eq
    have e := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt h,ZMod.val_zero] at e
  · rintro rfl
    simp

end
end DeepThought.VerdictReturn
