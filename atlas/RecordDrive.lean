import RecordRing
import BlockMemory
namespace DeepThought.RecordDrive
open DeepThought.CollectiveRecord DeepThought.RecordRing DeepThought.RecordMix DeepThought.BlockMemory
variable {V G H Y : Type} [DecidableEq V] [AddCommGroup G] [AddCommGroup H]

def Reach (l : List (V × V)) := Relation.ReflTransGen
  (fun x y : V → G => ∃ e ∈ l, ∃ g, y = x + pair e g)

def Classifies (l : List (V × V)) (C : (V → G) →+ H) :=
  ∀ x y, Reach l x y ↔ C x = C y

theorem predicate (l : List (V × V)) (x : V → G) : Keeps l (Reach l x) := by
  intro e mem y g
  apply propext
  constructor
  · intro h
    have neg : pair e (-g) = -pair e g := by
      have a (i : V) : pulse i (-g) = -pulse i g := by
        funext j; by_cases t : j = i <;> simp [pulse,t]
      rw [pair,a,a,pair,neg_add]
    exact .tail h ⟨e,mem,-g,by rw [neg]; abel⟩
  exact fun h => .tail h ⟨e,mem,g,rfl⟩

theorem classes (l : List (V × V)) (C : (V → G) →+ H)
    (test : ∀ f : (V → G) → Prop, Keeps l f ↔ ∀ x y, C x = C y → f x = f y) :
    Classifies l C := by
  intro x y
  constructor
  · intro h
    have k : Keeps l (fun z => C x = C z) := (test _).mpr (by intro a b e; simp [e])
    induction h with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨a,mem,g,rfl⟩ := e
      exact (k a mem _ g).mpr ih
  intro e
  have u := (test _).mp (predicate l x) x y e
  exact u.mp Relation.ReflTransGen.refl

variable [Fintype V]
def signedSum (c : V → Bool) : (V → G) →+ G where
  toFun x := total (RecordRing.gauge c x)
  map_zero' := by simp [total,RecordRing.gauge,signed]
  map_add' x y := by
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a : c i <;> simp [RecordRing.gauge,signed,a,add_comm]

theorem bipartite (l : List (V × V)) (conn : Connected l) (root : V)
    (c : V → Bool) (paint : Paint l c) : Classifies l (signedSum (G := G) c) :=
  classes l _ (painted l conn root c paint)

def parity (m : ℕ) (dvd : 2 ∣ m) : (V → ZMod m) →+ ZMod 2 where
  toFun x := ZMod.castHom dvd (ZMod 2) (total x)
  map_zero' := by simp [total]
  map_add' x y := by simp only [total,Pi.add_apply,Finset.sum_add_distrib,map_add]

theorem even (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) [NeZero m] (dvd : 2 ∣ m) :
    Classifies l (parity m dvd) := classes l _ (evenAlphabet l conn root no m dvd)

theorem odd (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) (hm : Odd m) :
    Classifies l (0 : (V → ZMod m) →+ ZMod 2) := by
  apply classes
  intro f
  exact ⟨fun h x y _ => oddAlphabet l conn root no m hm f h x y,fun h e _ x g => h _ _ rfl⟩

omit [Fintype V] in
theorem phase (a : H) (i j : ℕ) :
    i • a = j • a ↔ i ≡ j [MOD addOrderOf a] := by
  wlog le : i ≤ j generalizing i j
  · rw [eq_comm,Nat.ModEq.comm]; exact this j i (by omega)
  rw [Nat.modEq_iff_dvd' le,addOrderOf_dvd_iff_nsmul_eq_zero,sub_nsmul a le,← sub_eq_add_neg,sub_eq_zero,eq_comm]

def Path (l : List (V × V)) (v : V → G) (u : ℕ → V → G) :=
  u 0 = 0 ∧ ∀ t, Reach l (u t + v) (u (t+1))

def Robust (l : List (V × V)) (v : V → G) (q : ℕ) (y : ℕ → Y) :=
  ∃ (R : Fin q → (V → G) → Fin q × Y) (init : Fin q),
    ∀ u, Path l v u → ∃ s : ℕ → Fin q, s 0 = init ∧
      ∀ t, R (s t) (u t) = (s (t+1),y t)

omit [Fintype V] in
theorem visible {l : List (V × V)} {C : (V → G) →+ H} (hc : Classifies l C)
    {v : V → G} {u : ℕ → V → G} (p : Path l v u) (t : ℕ) : C (u t) = t • C v := by
  induction t with
  | zero => rw [p.1,map_zero,zero_smul]
  | succ t ih => rw [← (hc _ _).mp (p.2 t),map_add,ih,succ_nsmul]

omit [Fintype V] in
theorem repeatable {l : List (V × V)} {C : (V → G) →+ H} (hc : Classifies l C)
    (v : V → G) : Path l v (fun t => (t % addOrderOf (C v)) • v) := by
  have e (i : ℕ) : C ((i % addOrderOf (C v)) • v) = i • C v := by
    rw [map_nsmul,phase]
    exact Nat.mod_mod _ _
  refine ⟨by simp,fun t => (hc _ _).mpr ?_⟩
  rw [map_add,e,e,succ_nsmul]

omit [Fintype V] in
theorem equivalence {l : List (V × V)} {C : (V → G) →+ H} (hc : Classifies l C)
    (v : V → G) (q : ℕ) (y : ℕ → Y) :
    Robust l v q y ↔ runs (addOrderOf (C v)) q y := by
  constructor
  · rintro ⟨R,init,all⟩
    obtain ⟨s,_,e⟩ := all _ (repeatable hc v)
    exact ⟨fun a t => R a (t • v),s,e⟩
  rintro ⟨R,s,e⟩
  have f : Function.FactorsThrough (fun t => t % addOrderOf (C v)) (fun t : ℕ => t • C v) :=
    fun _ _ eq => (phase (C v) _ _).mp eq
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp f
  refine ⟨fun a x => R a (g (C x)),s 0,fun u p => ⟨s,rfl,fun t => ?_⟩⟩
  dsimp only
  rw [visible hc p,show g (t • C v) = t % addOrderOf (C v) from (congrFun hg t).symm]
  exact e t

omit [Fintype V] in
theorem budget [Fintype H] {l : List (V × V)} {C : (V → G) →+ H} (hc : Classifies l C)
    (v : V → G) (q : ℕ) (y : ℕ → Y) (T P : ℕ) (p : 0 < P)
    (shape : ∀ t r, 0 < r → (loop y t r ↔ T ≤ t ∧ P ∣ r)) :
    Robust l v q y ↔ blocks T (addOrderOf (C v)) + cycles P (addOrderOf (C v)) ≤ q := by
  rw [equivalence hc]
  exact exactCost (addOrderOf_pos _) y T P p shape

omit [Fintype V] in
theorem clock [Fintype H] {l : List (V × V)} {C : (V → G) →+ H} (hc : Classifies l C)
    (v : V → G) (q m : ℕ) (p : 0 < m) :
    Robust l v q (fun t => t%m) ↔ cycles m (addOrderOf (C v)) ≤ q := by
  have shape : ∀ t r, 0 < r → (loop (fun i => i%m) t r ↔ 0 ≤ t ∧ m ∣ r) := by
    intro t r _
    constructor
    · intro h
      have a : t+r ≡ t+0 [MOD m] := by simpa only [Nat.ModEq,Nat.add_zero] using h 0
      exact ⟨Nat.zero_le _,Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' t a)⟩
    · rintro ⟨_,v⟩ i
      exact (Nat.ModEq.refl (t+i)).add (Nat.modEq_zero_iff_dvd.mpr v)
  have b : blocks 0 (addOrderOf (C v)) = 0 :=
    Nat.eq_zero_of_le_zero ((ceiling (addOrderOf_pos _) 0 0).mpr (Nat.zero_le _))
  rw [budget hc v q _ 0 m p shape,b,zero_add]

abbrev Four := Fin 4
def chain : List (Four × Four) := [(0,1),(1,2),(2,3)]
def star : List (Four × Four) := [(0,1),(0,2),(0,3)]
def drive : Four → ZMod 8 := fun _ => 1

private theorem via (l : List (Four × Four))
    (h : ∀ i : Four, Relation.ReflTransGen (fun a b => (a,b) ∈ l ∨ (b,a) ∈ l) 0 i) :
    Connected l := by
  intro i j
  have back : Relation.ReflTransGen (fun a b => (a,b) ∈ l ∨ (b,a) ∈ l) i 0 := by
    induction h i with
    | refl => exact .refl
    | tail _ e ih => exact .head e.symm ih
  exact back.trans (h j)

theorem chainCost (q : ℕ) : Robust chain drive q (fun t => t%8) ↔ 8 ≤ q := by
  have conn : Connected chain := by
    apply via
    intro i
    fin_cases i
    · exact .refl
    · exact .single (by decide)
    · exact .tail (.single (b := (1:Four)) (by decide)) (by decide)
    · exact .tail (b := (2:Four)) (.tail (.single (b := (1:Four)) (by decide)) (by decide)) (by decide)
  let c : Four → Bool := fun i => decide (i.val%2=1)
  have paint : Paint chain c := by unfold Paint; decide
  have z : signedSum c drive = 0 := by
    simp [signedSum,total,Fin.sum_univ_succ,RecordRing.gauge,signed,c,drive,Four]
  rw [clock (bipartite chain conn 0 c paint) _ _ _ (by decide),z,addOrderOf_zero]
  simp [cycles]

theorem starCost (q : ℕ) : Robust star drive q (fun t => t%8) ↔ 2 ≤ q := by
  have conn : Connected star := by
    apply via
    intro i
    fin_cases i
    · exact .refl
    all_goals exact .single (by decide)
  let c : Four → Bool := fun i => decide (i = 0)
  have paint : Paint star c := by unfold Paint; decide
  have z : signedSum c drive = 2 := by
    simp [signedSum,total,Fin.sum_univ_succ,RecordRing.gauge,signed,c,drive,Four]
    decide
  have ord : addOrderOf (2 : ZMod 8) = 4 := by
    have v : addOrderOf (2 : ZMod 8) ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by decide)
    have a : ¬addOrderOf (2 : ZMod 8) ∣ 2 := by rw [addOrderOf_dvd_iff_nsmul_eq_zero]; decide
    have b := Nat.le_of_dvd (by decide : 0 < 4) v
    generalize addOrderOf (2 : ZMod 8) = k at *
    interval_cases k <;> norm_num at *
  rw [clock (bipartite star conn 0 c paint) _ _ _ (by decide),z,ord]
  exact Iff.rfl

end DeepThought.RecordDrive
