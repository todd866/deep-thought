import Mathlib
namespace DeepThought.RecordKnot
open Finset Function

-- The root marks a choice of address. Every vertex has four neighbours.
inductive Site where
  | root
  | branch (i : Fin 4) (path : List (Fin 3))
  deriving DecidableEq
open Site
abbrev Field := Site → Bool
abbrev World := Field × Field

def depth : Site → ℕ
  | root => 0
  | branch _ w => w.length + 1

def parent (i : Fin 4) : List (Fin 3) → Site
  | [] => root
  | _ :: w => branch i w

def parity (a b c d : Bool) := xor (xor a b) (xor c d)
def near (x : Field) : Field
  | root => parity (x (branch 0 [])) (x (branch 1 [])) (x (branch 2 [])) (x (branch 3 []))
  | branch i w => parity (x (parent i w)) (x (branch i (0::w)))
                     (x (branch i (1::w))) (x (branch i (2::w)))
def add (x y : Field) : Field := fun i => xor (x i) (y i)

theorem cancel (x y : Field) : add (add x y) y = x := by
  funext i
  simp [add]

def step : Equiv.Perm World where
  toFun z := (z.2, add z.1 (near z.2))
  invFun z := (add z.2 (near z.1), z.1)
  left_inv z := by simp only [cancel,Prod.mk.eta]
  right_inv z := by simp only [cancel,Prod.mk.eta]

theorem mirror (z : World) : step.symm z.swap = (step z).swap := rfl

theorem symmetric (x : Field) (n : ℕ) :
    (step.symm^[n]) (x,x) = ((step^[n]) (x,x)).swap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,mirror]

def ball (n : ℕ) : Field := fun v => decide (depth v ≤ n)
def seed : World := (ball 0, ball 0)
def seen (z : World) : Field := fun v => z.1 v || z.2 v

theorem parent_depth (i : Fin 4) (w : List (Fin 3)) :
    depth (parent i w) = w.length := by cases w <;> rfl

theorem split_xor (p q : Prop) [Decidable p] [Decidable q] :
    xor (decide p) (decide q) = true ↔ (p ∧ ¬q) ∨ (¬p ∧ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [a,b]

theorem shell (n : ℕ) (v : Site) :
    near (ball n) v = decide (depth v ≠ 0 ∧ depth v ≤ n+1 ∧ n ≤ depth v) := by
  cases v with
  | root => simp [near,parity,ball,depth]
  | branch i w =>
    have same : ∀ a b, parity a b b b = xor a b := by
      intro a b; cases a <;> cases b <;> rfl
    have child (j : Fin 3) :
        ball n (branch i (j::w)) = decide (w.length+2 ≤ n) := rfl
    rw [near,child,child,child,same,ball,parent_depth]
    apply Bool.eq_iff_iff.mpr
    rw [split_xor,decide_eq_true_eq,depth]
    omega

theorem first : step seed = (ball 0,ball 1) := by
  refine Prod.ext rfl ?_
  change add (ball 0) (near (ball 0)) = ball 1
  funext v
  rw [add,shell]
  apply Bool.eq_iff_iff.mpr
  unfold ball
  rw [split_xor,decide_eq_true_eq]
  omega

theorem expand (n : ℕ) : step (ball n,ball (n+1)) = (ball (n+1),ball (n+2)) := by
  refine Prod.ext rfl ?_
  change add (ball n) (near (ball (n+1))) = ball (n+2)
  funext v
  rw [add,shell]
  apply Bool.eq_iff_iff.mpr
  unfold ball
  rw [split_xor,decide_eq_true_eq]
  omega

theorem layers (n : ℕ) : (step^[n+1]) seed = (ball n,ball (n+1)) := by
  induction n with
  | zero => exact first
  | succ n ih => rw [iterate_succ_apply' _ (n+1),ih,expand]

theorem forward (n : ℕ) : seen ((step^[n]) seed) = ball n := by
  funext v
  cases n with
  | zero => simp [seed,seen]
  | succ n =>
    rw [layers]
    apply Bool.eq_iff_iff.mpr
    simp [seen,ball]
    omega

theorem backward (n : ℕ) : seen ((step.symm^[n]) seed) = ball n := by
  rw [seed,symmetric,← forward n,seed]
  funext v
  exact Bool.or_comm _ _

def words : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => ((univ : Finset (Fin 3)) ×ˢ words n).image (fun p => p.1 :: p.2)

theorem word_spec (n : ℕ) (w : List (Fin 3)) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words,ih]

theorem word_count (n : ℕ) : (words n).card = 3^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj : Injective (fun p : Fin 3 × List (Fin 3) => p.1 :: p.2) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ e
      simpa using e
    rw [words,card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin,ih,pow_succ']

def ringAt (n : ℕ) : Finset Site :=
  ((univ : Finset (Fin 4)) ×ˢ words n).image fun p => branch p.1 p.2

theorem ring_spec (n : ℕ) (v : Site) : v ∈ ringAt n ↔ depth v = n+1 := by
  cases v <;> simp [ringAt,word_spec,depth]

theorem ring_count (n : ℕ) : (ringAt n).card = 4 * 3^n := by
  have inj : Injective (fun p : Fin 4 × List (Fin 3) => branch p.1 p.2) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  rw [ringAt,card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin,word_count]

def sites : ℕ → Finset Site
  | 0 => {root}
  | n+1 => sites n ∪ ringAt n

theorem sites_spec (n : ℕ) (v : Site) : v ∈ sites n ↔ depth v ≤ n := by
  induction n with
  | zero => cases v <;> simp [sites,depth]
  | succ n ih =>
    rw [sites,mem_union,ih,ring_spec]
    omega

theorem sites_count (n : ℕ) : (sites n).card + 1 = 2 * 3^n := by
  induction n with
  | zero => simp [sites]
  | succ n ih =>
    have disj : Disjoint (sites n) (ringAt n) := by
      rw [disjoint_left]
      intro v h e
      rw [sites_spec] at h
      rw [ring_spec] at e
      omega
    rw [sites,card_union_of_disjoint disj,ring_count,pow_succ]
    omega

-- Any intervention that restores the preceding visible record must
-- affect every site on the new ring. Global reversal remains possible.
theorem undo (n : ℕ) (touched : Finset Site) (out : Field)
    (locality : ∀ v ∉ touched, out v = seen ((step^[n+1]) seed) v)
    (restored : out = seen ((step^[n]) seed)) : 4 * 3^n ≤ touched.card := by
  rw [← ring_count]
  apply card_le_card
  intro v hv
  by_contra h
  have e := locality v h
  rw [restored,forward,forward] at e
  rw [ring_spec] at hv
  simp [ball,hv] at e

-- Record inclusion reconstructs distance from the exceptional seed,
-- identifying the two directions. It cannot specify which way to update.
def inside (x y : Field) := ∀ v, x v = true → y v = true

theorem at_depth (n : ℕ) : ∃ v, depth v = n := by
  cases n with
  | zero => exact ⟨root,rfl⟩
  | succ n => exact ⟨branch 0 (List.replicate n 0), by simp [depth]⟩

theorem order (n k : ℕ) : inside (ball n) (ball k) ↔ n ≤ k := by
  obtain ⟨v,h⟩ := at_depth n
  constructor
  · intro e
    have t := e v (by simp [ball,h])
    simpa [ball,h] using t
  · intro le i hi
    simp only [ball,decide_eq_true_eq] at *
    exact hi.trans le

theorem age (n k : ℕ) :
    seen ((step^[n]) seed) = seen ((step.symm^[k]) seed) ↔ n = k := by
  rw [forward,backward]
  constructor
  · intro e
    exact Nat.le_antisymm ((order n k).mp (fun _ h => e ▸ h))
      ((order k n).mp (fun _ h => e.symm ▸ h))
  · intro e; rw [e]

theorem ambiguity (n : ℕ) :
    let x := (step^[n+1]) seed
    let y := (step.symm^[n+1]) seed
    seen x = seen y ∧ seen (step x) = ball (n+2) ∧ seen (step y) = ball n ∧
      seen (step x) ≠ seen (step y) := by
  have a : seen (step ((step^[n+1]) seed)) = ball (n+2) := by
    rw [← iterate_succ_apply' step (n+1) seed,forward]
  have b : seen (step ((step.symm^[n+1]) seed)) = ball n := by
    rw [iterate_succ_apply',Equiv.apply_symm_apply,backward]
  refine ⟨(age _ _).mpr rfl,a,b,?_⟩
  rw [a,b]
  intro e
  have impossible := (order (n+2) n).mp (fun _ h => e ▸ h)
  omega

-- Even a perfectly occupied background carries the same *difference*
-- between two preparations. It need not show the same legible pattern.
def combine (a b : World) : World := (add a.1 b.1,add a.2 b.2)

theorem interchange : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

theorem linear_near (x y : Field) : near (add x y) = add (near x) (near y) := by
  have q : ∀ a b c d e f g h : Bool,
      parity (xor a e) (xor b f) (xor c g) (xor d h) =
        xor (parity a b c d) (parity e f g h) := by
    intro a b c d e f g h
    unfold parity
    rw [interchange a e b f,interchange c g d h,interchange]
  funext v
  cases v <;> exact q _ _ _ _ _ _ _ _

theorem linear (x y : World) : step (combine x y) = combine (step x) (step y) := by
  refine Prod.ext rfl ?_
  change add (add x.1 y.1) (near (add x.2 y.2)) = add (add x.1 (near x.2)) (add y.1 (near y.2))
  rw [linear_near]
  funext v
  exact interchange _ _ _ _

theorem difference (x : World) (n : ℕ) :
    (step^[n+1]) (combine x seed) = combine ((step^[n+1]) x) (ball n,ball (n+1)) := by
  have l (k : ℕ) : (step^[k]) (combine x seed) = combine ((step^[k]) x) ((step^[k]) seed) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply',ih,linear]
  rw [l,layers]

-- Under the same automorphism a single bit at each occupied site may
-- instead be constant. The global rule alone selects no growing seed.
theorem constant (b : Bool) : step ((fun _ => b),(fun _ => b)) =
    ((fun _ => b),(fun _ => b)) := by
  refine Prod.ext rfl ?_
  funext v
  change xor b (near (fun _ => b) v) = b
  cases v <;> simp [near,parity]


-- A change strictly behind the outgoing front can never catch it.
def outside (n : ℕ) (x y : World) :=
  ∀ v, n ≤ depth v → x.1 v = y.1 v ∧ x.2 v = y.2 v

theorem causal (n : ℕ) (x y : World) (h : outside n x y) :
    outside (n+1) (step x) (step y) := by
  intro v hv
  obtain ⟨a,b⟩ := h v (by omega)
  have eq : near x.2 v = near y.2 v := by
    cases v with
    | root => simp [depth] at hv
    | branch i w =>
      rw [depth] at hv
      have pa := (h (parent i w) (by rw [parent_depth]; omega)).2
      have ch (d : Fin 3) := (h (branch i (d::w)) (by
        rw [depth,List.length_cons]; omega)).2
      rw [near,near,pa,ch,ch,ch]
  refine ⟨b,?_⟩
  change xor (x.1 v) (near x.2 v) = xor (y.1 v) (near y.2 v)
  rw [a,eq]

-- No assumption of invertibility on the interventions. They can replace
-- both layers at every interior vertex after *each* step.
def pursued (z : ℕ → World) :=
  z 0 = seed ∧ ∀ n, outside (n+1) (z (n+1)) (step (z n))

theorem escape (z : ℕ → World) (h : pursued z) (n : ℕ) :
    outside n (z n) ((step^[n]) seed) := by
  induction n with
  | zero => rw [h.1]; exact fun _ _ => ⟨rfl,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    intro v hv
    obtain ⟨a,b⟩ := h.2 n v hv
    obtain ⟨c,d⟩ := causal _ _ _ ih v hv
    exact ⟨a.trans c,b.trans d⟩

theorem frontier (z : ℕ → World) (h : pursued z) (n : ℕ) (v : Site) (hv : n ≤ depth v) :
    seen (z n) v = true ↔ depth v = n := by
  obtain ⟨a,b⟩ := escape z h n v hv
  have e : seen (z n) v = seen ((step^[n]) seed) v := by simp only [seen,a,b]
  rw [e,forward,ball,decide_eq_true_eq]
  omega

theorem forced_count (z : ℕ → World) (h : pursued z) (n : ℕ) :
    ((ringAt n).filter (fun v => seen (z (n+1)) v = true)).card = 4 * 3^n := by
  rw [filter_true_of_mem,ring_count]
  intro v hv
  have e := (ring_spec n v).mp hv
  exact (frontier z h _ _ e.ge).mpr e

theorem recover_age (z : ℕ → World) (h : pursued z) (n k : ℕ) :
    seen (z n) = seen (z k) ↔ n = k := by
  have le (i j : ℕ) (e : seen (z i) = seen (z j)) : i ≤ j := by
    by_contra gt
    obtain ⟨v,u⟩ := at_depth i
    have a := (frontier z h i v u.ge).mpr u
    rw [e] at a
    have b := (frontier z h j v (by omega)).mp a
    omega
  exact ⟨fun e => le_antisymm (le n k e) (le k n e.symm),fun e => by rw [e]⟩

-- Every fixed finite inspection region eventually agrees exactly with
-- the all-one fixed point in both layers of the undisturbed run.
theorem local_limit (s : Finset Site) :
    ∃ N, ∀ n ≥ N, ∀ v ∈ s, ((step^[n]) seed).1 v = true ∧ ((step^[n]) seed).2 v = true := by
  refine ⟨s.sup depth + 1,?_⟩
  intro n hn v hv
  have l : depth v ≤ s.sup depth := le_sup hv
  cases n with
  | zero => omega
  | succ n =>
    rw [layers]
    exact ⟨decide_eq_true (by omega : depth v ≤ n),decide_eq_true (by omega : depth v ≤ n+1)⟩

end DeepThought.RecordKnot
