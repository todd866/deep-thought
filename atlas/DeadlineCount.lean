import RecordSchedule
namespace DeepThought.DeadlineCount
open DeepThought.RecordSchedule Finset
open scoped Classical
noncomputable section
variable {I G : Type} [Zero G] {P : ℕ} [NeZero P] (d : I → ℕ)
def held (t : ℕ) (i : I) := 0 < t ∧ t ≤ d i
def mask (t : ℕ) (x : I → G) : I → G := fun i => if held d t i then 0 else x i
def trace (x : {a : I → G // a ≠ 0}) (t : ZMod P) := mask d t.val x.val

omit [NeZero P] in
theorem initial (x : {a : I → G // a ≠ 0}) : trace d x (0 : ZMod P) = x.val := by
  funext i; simp [trace,mask,held]

theorem marker (period : 1 < P) (pos : ∀ i, 0 < d i)
    (x : {a : I → G // a ≠ 0}) (t : ZMod P) :
    (trace d x t ≠ 0 ∧ trace d x (t+1) = 0) ↔ t = 0 := by
  have : Fact (1 < P) := ⟨period⟩
  constructor
  · rintro ⟨a,b⟩
    by_contra ne
    apply a
    have h := t.val_lt
    have z : t.val ≠ 0 := mt (ZMod.val_eq_zero t).mp ne
    funext i
    have v := congrFun b i
    simp only [trace,mask,held,Pi.zero_apply,ZMod.val_add,ZMod.val_one] at v ⊢
    by_cases lt : t.val+1 < P
    · rw [Nat.mod_eq_of_lt lt] at v
      by_cases a : 0 < t.val ∧ t.val ≤ d i
      · simp [a]
      have b : ¬ (0 < t.val+1 ∧ t.val+1 ≤ d i) := by omega
      simp only [ite_eq_right b] at v
      simp [v]
    rw [show t.val+1=P by omega,Nat.mod_self] at v
    simp at v
    simp [v]
  rintro rfl
  refine ⟨by rw [initial]; exact x.property,?_⟩
  funext i
  simp [trace,mask,held,ZMod.val_one]
  exact fun e => False.elim ((pos i).ne' e)

variable [Fintype I] [DecidableEq I] [Fintype G]
def count (t : ℕ) := (univ.filter (held d t)).card
def fits (t : ℕ) (v : I → G) := ∀ i, held d t i → v i = 0

theorem allWords (t : ℕ) (v : I → G) :
    (∑ x : I → G, if mask d t x = v then 1 else 0) =
      if fits d t v then Fintype.card G ^ count d t else 0 := by
  by_cases e : fits d t v
  · rw [ite_eq_left e]
    let u (i : I) (a : G) : ℕ := if held d t i then 1 else if a = v i then 1 else 0
    have row (x : I → G) : (if mask d t x = v then 1 else 0) = ∏ i, u i (x i) := by
      by_cases h : mask d t x = v
      · rw [ite_eq_left h]
        symm
        apply prod_eq_one
        intro i _
        by_cases a : held d t i
        · simp [u,a]
        have eq := congrFun h i
        simp [mask,a] at eq
        simp [u,a,eq]
      rw [ite_eq_right h]
      obtain ⟨i,ne⟩ := Function.ne_iff.mp h
      have a : ¬ held d t i := fun b => ne (by simp [mask,b,e i b])
      simp [mask,a] at ne
      exact (prod_eq_zero (mem_univ i) (by simp [u,a,ne])).symm
    have s (i : I) : ∑ a, u i a = if held d t i then Fintype.card G else 1 := by
      by_cases b : held d t i <;> simp [u,b]
    simp_rw [row]
    rw [← Fintype.prod_sum (κ := fun _ : I => G) u]
    simp_rw [s]
    rw [Finset.prod_ite]
    simp [count]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro x _
  have ne : mask d t x ≠ v := by
    rintro rfl
    exact e (fun i h => by simp [mask,h])
  simp [ne]

def loadAt (t : ℕ) (v : I → G) :=
  (if fits d t v then Fintype.card G ^ count d t else 0) - (if v = 0 then 1 else 0)

theorem nonzeroWords (t : ℕ) (v : I → G) :
    (∑ x : {a : I → G // a ≠ 0}, if mask d t x.val = v then 1 else 0) = loadAt d t v := by
  let : Fintype {x : I → G // x = 0} := Subtype.fintype (fun x : I → G => x = 0)
  let f (x : I → G) := if mask d t x = v then 1 else 0
  have h : (∑ x : {a : I → G // a = 0}, f x.val) +
      (∑ x : {a : I → G // a ≠ 0}, f x.val) = ∑ x, f x :=
    Fintype.sum_subtype_add_sum_subtype (fun x : I → G => x = 0) f
  have one : ∑ x : {a : I → G // a = 0}, f x.val = f 0 := by
    rw [sum_eq_single (⟨0,rfl⟩ : {a : I → G // a = 0})]
    · intro x _ ne; exact False.elim (ne (Subtype.ext x.property))
    · exact fun hn => False.elim (hn (mem_univ _))
  have z : mask d t (0 : I → G) = 0 := by funext i; simp [mask]
  rw [one] at h
  unfold f at h
  rw [allWords,z] at h
  unfold loadAt
  have eq : (0 : I → G) = v ↔ v = 0 := eq_comm
  simp only [eq] at h
  rw [← h,Nat.add_sub_cancel_left]

def load (v : I → G) (P : ℕ) [NeZero P] :=
  (if v = 0 then 1 else 0) + ∑ t : ZMod P, loadAt d t.val v

theorem fibre (v : I → G) :
    Fintype.card {s : Trace (I → G) P // showAt (trace d) s = v} = load d v P := by
  rw [Fintype.card_subtype]
  have sumCard {B : Type} [Fintype B] (p : B → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ b, if p b then 1 else 0 := by rw [sum_boole]; simp
  rw [sumCard]
  unfold Trace
  rw [Fintype.sum_option,Fintype.sum_prod_type_right]
  unfold load
  congr 1
  · simp only [showAt,eq_comm (a := (0 : I → G)) (b := v)]
  apply sum_congr rfl
  intro t _
  exact nonzeroWords d t.val v

def spike (i : I) (a : G) : I → G := fun j => if j = i then a else 0

theorem largest (i : I) (first : ∀ j, d i ≤ d j) (a : G) (ha : a ≠ 0)
    (v : I → G) (hv : v ≠ 0) : load d v P ≤ load d (spike i a) P := by
  have ne : spike i a ≠ 0 := fun e => ha (by simpa [spike] using congrFun e i)
  simp only [load,hv,ne,ite_false,zero_add]
  apply sum_le_sum
  intro t _
  have imp : fits d t.val v → fits d t.val (spike i a) := by
    intro ok j hj
    by_cases e : j = i
    · subst j
      exact False.elim (hv (funext fun k => ok k ⟨hj.1,hj.2.trans (first k)⟩))
    simp [spike,e]
  unfold loadAt
  by_cases e : fits d t.val v
  · simp [e,imp e,hv,ne]
  simp [e]

theorem cardAny {B : Type} [h : Fintype B] {n : ℕ} (e : Fintype.card B = n)
    (g : Fintype B) : @Fintype.card B g = n := by
  rw [Subsingleton.elim g h]
  exact e

theorem exactSize {H : Type} [Fintype H] (blank : H) (period : 1 < P) (pos : ∀ j, 0 < d j)
    (i : I) (first : ∀ j, d i ≤ d j) (a : G) (ha : a ≠ 0) :
    (∃ F : Equiv.Perm ((I → G) × H), Realizes turn (showAt (trace d (P := P))) beginAt blank F) ↔
    max (load d (0 : I → G) P) (load d (spike i a) P) ≤ Fintype.card H := by
  rw [periodic blank _ (initial d) (marker d period pos)]
  suffices eq : (∀ v : I → G, load d v P ≤ Fintype.card H) ↔
      max (load d (0 : I → G) P) (load d (spike i a) P) ≤ Fintype.card H by
    rw [← eq]
    apply forall_congr'
    intro v
    exact iff_of_eq (congrArg (fun n => n ≤ Fintype.card H) (cardAny (fibre (P := P) d v) _))
  constructor
  · intro b; exact max_le (b _) (b _)
  intro b v
  rcases max_le_iff.mp b with ⟨left,right⟩
  by_cases e : v = 0
  · rwa [e]
  exact (largest d i first a ha v e).trans right

end
end DeepThought.DeadlineCount
