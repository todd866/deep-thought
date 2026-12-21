import RecordExchange
namespace DeepThought.RecordReuse
open DeepThought.CollectiveRecord
variable {V G R : Type} [Fintype V] [DecidableEq V] [AddCommGroup G]

-- A fixed list of read-only cell probes, each permuting the controller.
abbrev Probe (V G R : Type) := V × (G → Equiv.Perm R)
def run (x : V → G) : List (Probe V G R) → Equiv.Perm R
  | [] => Equiv.refl _
  | (i,g)::l => (g (x i)).trans (run x l)

def Exact (load clear : List (Probe V G R)) (blank : R) (decode : R → G) :=
  ∀ x, decode (run x load blank) = total x ∧ run x clear (run x load blank) = blank

omit [Fintype V] [DecidableEq V] [AddCommGroup G] in
theorem untouched (x y : V → G) (l : List (Probe V G R))
    (eq : ∀ i ∈ l.map Prod.fst, x i = y i) : run x l = run y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,g⟩
    rw [run,run,eq i (by simp),ih (fun j h => eq j (by simp [h]))]

omit [DecidableEq V] in
theorem stale (load clear : List (Probe V G R)) (blank : R) (decode : R → G)
    (ok : Exact load clear blank decode) (x y : V → G) :
    run y clear (run x load blank) = blank ↔ run x load blank = run y load blank := by
  constructor
  · exact fun e => (run y clear).injective (e.trans (ok y).2.symm)
  · intro h
    rw [h,(ok y).2]

omit [DecidableEq V] in
theorem changed (load clear : List (Probe V G R)) (blank : R) (decode : R → G)
    (ok : Exact load clear blank decode) (x y : V → G) (ne : total x ≠ total y) :
    run y clear (run x load blank) ≠ blank := by
  intro h
  apply ne
  rw [← (ok x).1,← (ok y).1,(stale _ _ _ _ ok x y).mp h]

omit [DecidableEq V] [AddCommGroup G] in
private theorem cover (l : List (Probe V G R)) (all : ∀ i, i ∈ l.map Prod.fst) :
    Fintype.card V ≤ l.length := by
  classical
  have sub : Finset.univ ⊆ (l.map Prod.fst).toFinset := fun i _ => List.mem_toFinset.mpr (all i)
  simpa using (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem needed [Nontrivial G] (load clear : List (Probe V G R)) (blank : R) (decode : R → G)
    (ok : Exact load clear blank decode) :
    Fintype.card V ≤ load.length ∧ Fintype.card V ≤ clear.length := by
  obtain ⟨a,ha⟩ := exists_ne (0 : G)
  have diff (i : V) : total (write i a 0) ≠ total (0 : V → G) := by
    rw [readout]
    exact fun h => ha (add_left_cancel (h.trans (add_zero _).symm))
  have same (i j : V) (h : j ≠ i) : write i a 0 j = 0 := by
    change (0:G) + pulse i a j = 0
    simp [pulse,h]
  constructor
  · apply cover
    intro i
    by_contra no
    have e := untouched (write i a 0) 0 load (fun j h => same i j (by rintro rfl; contradiction))
    apply diff i
    rw [← (ok _).1,← (ok _).1,e]
  · apply cover
    intro i
    by_contra no
    have e := untouched (write i a 0) 0 clear (fun j h => same i j (by rintro rfl; contradiction))
    apply changed _ _ _ _ ok _ _ (diff i)
    rw [← e,(ok _).2]

theorem minimal [Fintype G] [Fintype R] (i : V)
    (load clear : List (Probe V G R)) (blank : R) (decode : R → G)
    (ok : Exact load clear blank decode) (tight : Fintype.card R ≤ Fintype.card G) (x y : V → G) :
    run y clear (run x load blank) = blank ↔ total x = total y := by
  have sur : Function.Surjective decode := by
    intro a
    let z := write i (a-total (0 : V → G)) 0
    exact ⟨run z load blank,by rw [(ok z).1]; simp [z,readout]⟩
  have eq := le_antisymm tight (Fintype.card_le_of_surjective _ sur)
  have inj := ((Fintype.bijective_iff_surjective_and_card decode).mpr ⟨sur,eq⟩).1
  rw [stale _ _ _ _ ok,← inj.eq_iff,(ok _).1,(ok _).1]

omit [Fintype V] in
private theorem sweep (S : Finset V) (g : G → G) :
    ∃ l : List (Probe V G G), l.length = S.card ∧
      ∀ (x : V → G) r, run x l r = r + ∑ i ∈ S, g (x i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],rfl,fun x r => by simp [run]⟩
  | @insert i S hi ih =>
    obtain ⟨l,len,h⟩ := ih
    refine ⟨(i,fun a => Equiv.addRight (g a))::l,by simp [len,hi],?_⟩
    intro x r
    change run x l (r+g (x i)) = _
    rw [h,Finset.sum_insert hi,add_assoc]

theorem attain :
    ∃ load clear : List (Probe V G G),
      load.length = Fintype.card V ∧ clear.length = Fintype.card V ∧
      Exact load clear 0 id ∧
      ∀ x y, run y clear (run x load 0) = total x - total y := by
  obtain ⟨l,len,h⟩ := sweep (Finset.univ : Finset V) (id : G → G)
  obtain ⟨c,clen,k⟩ := sweep (Finset.univ : Finset V) (fun g : G => -g)
  exact ⟨l,c,len,clen,fun x => by simp [h,k,total,Finset.sum_neg_distrib],
    fun x y => by simp [h,k,total,Finset.sum_neg_distrib,sub_eq_add_neg]⟩

def Stable (F : G → Equiv.Perm (V → G)) :=
  ∀ x, total (F (total x) x) = total x

def feedback (F : G → Equiv.Perm (V → G)) (x : V → G) := F (total x) x

theorem reversible [Fintype G] (F : G → Equiv.Perm (V → G)) (h : Stable F) :
    Function.Bijective (feedback F) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y e
  have t : total x = total y := (h x).symm.trans ((congrArg total e).trans (h y))
  unfold feedback at e
  rw [t] at e
  exact (F _).injective e

theorem reuse [Fintype G] [Fintype R] (i : V)
    (load clear : List (Probe V G R)) (blank : R) (decode : R → G)
    (ok : Exact load clear blank decode) (tight : Fintype.card R ≤ Fintype.card G)
    (F : G → Equiv.Perm (V → G)) (h : Stable F) (x : V → G) (k : ℕ) :
    (F (decode (run x load blank)))^[k] x = (feedback F)^[k] x ∧
    run ((feedback F)^[k] x) clear (run x load blank) = blank := by
  have fixed (n : ℕ) : total ((feedback F)^[n] x) = total x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (h _).trans ih
  refine ⟨?_,(minimal i _ _ _ _ ok tight _ _).mpr (fixed k).symm⟩
  rw [(ok x).1]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (feedback F),ih]
    exact congrArg (fun a => F a ((feedback F)^[k] x)) (fixed k).symm

-- Cell access is priced per probe. Common work cancels.
theorem cheaper (k n : ℕ) (probe hold : ℝ) :
    2*n*probe + k*hold < k*(2*n*probe) ↔
    k*hold < (k-1:ℝ)*(2*n*probe) := by
  constructor <;> intro h <;> linarith

-- A sum-biased ensemble is unchanged, including when the feedback moves
-- individual cells. In particular its free-energy functional is unchanged.
open DeepThought.RecordExchange DeepThought.RecordDivergence
theorem preserved [Fintype G] (F : G → Equiv.Perm (V → G)) (h : Stable F)
    (k : ℕ) (p : G → ℝ) (x : V → G) :
    collective p ((feedback F)^[k] x) = collective p x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply Eq.trans _ ih
    unfold collective flat
    rw [show total (feedback F ((feedback F)^[k] x)) = total ((feedback F)^[k] x) from h _]

theorem unchanged [Fintype G] (F : G → Equiv.Perm (V → G)) (h : Stable F)
    (k : ℕ) (p : G → ℝ) (A : (V → G) → ℝ) :
    ∑ x, collective p x * A ((feedback F)^[k] x) = ∑ x, collective p x * A x := by
  let e := Equiv.ofBijective ((feedback F)^[k]) ((reversible F h).iterate k)
  rw [← Equiv.sum_comp e (fun x => collective p x * A x)]
  apply Finset.sum_congr rfl
  intro x _
  change _ = collective p ((feedback F)^[k] x) * _
  rw [preserved F h]
  rfl

end DeepThought.RecordReuse
