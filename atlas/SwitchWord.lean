import PairProgram
namespace DeepThought.SwitchWord
open DeepThought.PortPairs
open scoped Classical
noncomputable section
variable {X C : Type*} {B : X → X} {U : C → X → X} {x : ℕ → X} {w : ℕ → C} {n : ℕ}

/-- The word occupies indices 0 through n. The values after n are irrelevant. -/
def Run (B : X → X) (U : C → X → X) (w : ℕ → C) (n : ℕ) (x : ℕ → X) :=
  ∀ i ≤ n, x (i+1) = B (U (w i) (x i))

def Pal (w : ℕ → C) (n : ℕ) := ∀ i ≤ n, w i = w (n-i)

theorem folding (p : ∀ c, Pairs B (U c)) (run : Run B U w n x)
    (pal : Pal w n) (hit : x (n+1) = B (x 0)) (i : ℕ) (h : i ≤ n+1) :
    x (n+1-i) = B (x i) := by
  induction i with
  | zero => exact hit
  | succ i ih =>
    have l : i ≤ n := by omega
    have v := ih (by omega)
    rw [show n+1-i = n-i+1 by omega,run _ (by omega),← pal i l] at v
    have u := (p (w i)).site.injective v
    have z := congrArg (U (w i)) u
    rw [(p (w i)).link _] at z
    rw [show n+1-(i+1) = n-i by omega,run i l,(p (w i)).site _,z]

theorem obstruction (p : ∀ c, Pairs B (U c)) (run : Run B U w n x)
    (pal : Pal w n) : x (n+1) ≠ B (x 0) := by
  intro hit
  let i := (n+1)/2
  have f := folding p run pal hit i (by unfold i; omega)
  rcases show n+1-i = i ∨ n+1-i = i+1 by unfold i; omega with h|h
  · rw [h] at f
    exact (p (w i)).distinct _ f.symm
  · rw [h,run i (by omega)] at f
    exact (p (w i)).across _ ((p (w i)).site.injective f)

abbrev Cell (n : ℕ) := Bool × Fin (n+1)
def base (z : Cell n) : Cell n :=
  if h : z.2.val = 0 then (!z.1,0) else (!z.1,⟨n+1-z.2.val,by omega⟩)

def mark (a : ℕ) (key : C) (c : C) (i : Fin (n+1)) :=
  c = key ∧ (i.val = a ∨ i.rev.val = a)

def wire (a : ℕ) (key : C) (c : C) (z : Cell n) : Cell n :=
  (if mark a key c z.2 then z.1 else !z.1,z.2.rev)

theorem network (a : ℕ) (ha : a ≤ n) (ne : a ≠ n-a) (key c : C) :
    Pairs (base (n := n)) (wire a key c) := by
  constructor
  · rintro ⟨b,i⟩
    by_cases h : i.val = 0
    · have q : i = 0 := Fin.ext h
      subst i
      simp [base]
    · have u : n+1-i.val ≠ 0 := by omega
      simp [base,h,u,Fin.ext_iff]
      omega
  · rintro ⟨b,i⟩
    have m : mark a key c i.rev ↔ mark a key c i := by simp [mark,or_comm]
    simp [wire,m]
    split <;> simp
  · rintro ⟨b,i⟩ h
    have e := congrArg Prod.fst h
    cases b <;> simp [base] at e <;> split at e <;> contradiction
  · rintro ⟨b,i⟩ h
    have e : i.rev = i := congrArg Prod.snd h
    have r : i.rev.val = n-i.val := by simp [Fin.rev]
    have notm : ¬ mark a key c i := by
      rintro ⟨_,u⟩
      rw [e] at r u
      omega
    have q := congrArg Prod.fst h
    cases b <;> simp [wire,notm] at q

def path (n a j : ℕ) : Cell n :=
  (decide (a < j), if h : j ≤ n then ⟨j,by omega⟩ else 0)

theorem follows (a : ℕ) (ha : a ≤ n) (diff : w a ≠ w (n-a)) :
    Run base (wire a (w a)) w n (path n a) := by
  intro i hi
  let k : Fin (n+1) := ⟨i,by omega⟩
  have v : k.rev.val = n-i := by simp [k,Fin.rev]
  have m : mark a (w a) (w i) k ↔ i = a := by
    change (w i = w a ∧ (i = a ∨ k.rev.val = a)) ↔ _
    rw [v]
    constructor
    · rintro ⟨e,h|h⟩
      · exact h
      · exact (diff (e.symm.trans (congrArg w (show i = n-a by omega)))).elim
    · rintro rfl
      exact ⟨rfl,Or.inl rfl⟩
  have q : path n a i = (decide (a < i),k) := by simp [path,hi,k]
  rw [q]
  have bit : (!(if mark a (w a) (w i) k then decide (a < i) else !decide (a < i))) =
      decide (a < i+1) := by
    by_cases eq : i = a
    · rw [ite_eq_left (m.mpr eq)]; simp [eq]
    · simp [m,eq,show a < i+1 ↔ a < i by omega]
  by_cases z : k.rev.val = 0
  · have h : ¬ i+1 ≤ n := by omega
    simp only [path,wire,base,z,dite_eq_right h,dite_true,bit]
  · have h : i+1 ≤ n := by omega
    simp only [path,wire,base,dite_eq_right z,dite_eq_left h,bit,Prod.mk.injEq,
      true_and,Fin.ext_iff]
    omega

theorem realize (h : ¬ Pal w n) :
    ∃ V : C → Cell n → Cell n, ∃ y : ℕ → Cell n,
      (∀ c, Pairs base (V c)) ∧ Run base V w n y ∧ y (n+1) = base (y 0) := by
  unfold Pal at h
  push Not at h
  obtain ⟨a,ha,diff⟩ := h
  refine ⟨wire a (w a),path n a,network a ha (fun e => diff (congrArg w e)) (w a),
    follows a ha diff,?_⟩
  simp [path,base,show a < n+1 by omega]

def exec (B : X → X) (U : C → X → X) : List C → X → X
  | [], y => y
  | c :: cs, y => exec B U cs (B (U c y))

theorem join (B : X → X) (U : C → X → X) (u v : List C) (y : X) :
    exec B U (u ++ v) y = exec B U v (exec B U u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons c cs ih => exact ih _

def reach (B : X → X) (U : C → X → X) (y : X) :=
  {z | ∃ u, exec B U u y = z}

theorem repeat_one (B : X → X) (U : C → X → X) (c : C) (j : ℕ) (y : X) :
    exec B U (List.replicate j c) y = (B ∘ U c)^[j] y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,exec,ih,Function.iterate_succ_apply]
    rfl

section Finite
variable [Fintype X]

theorem reach_step (p : ∀ c, Pairs B (U c)) (y : X) (c : C) :
    reach B U (B (U c y)) = reach B U y := by
  ext z
  constructor
  · rintro ⟨u,h⟩
    exact ⟨c::u,h⟩
  · rintro ⟨u,h⟩
    let P := PairProgram.prog B (U c) (p c)
    refine ⟨List.replicate (orderOf P - 1) c ++ u,?_⟩
    rw [join,repeat_one]
    have v : (B ∘ U c)^[orderOf P-1] (B (U c y)) = y := by
      change P^[orderOf P-1] (P y) = y
      rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ orderOf P from orderOf_pos P),
        Equiv.Perm.iterate_eq_pow,pow_orderOf_eq_one]
      rfl
    rwa [v]

/-- A conserved orientation common to all the available switch settings. -/
def Shared (B : X → X) (U : C → X → X) :=
  ∃ tag : X → Bool, (∀ y, tag (B y) = !(tag y)) ∧
    (∀ c y, tag (B (U c y)) = tag y)

theorem criterion (p : ∀ c, Pairs B (U c))
    (inv : Function.Involutive B) :
    Shared B U ↔ ∀ y u, exec B U u y ≠ B y := by
  constructor
  · rintro ⟨tag,flip,stable⟩ y u hit
    have h (v : List C) (z : X) : tag (exec B U v z) = tag z := by
      induction v generalizing z with
      | nil => rfl
      | cons c cs ih => rw [exec,ih,stable]
    have e := h u y
    rw [hit,flip] at e
    cases tag y <;> simp_all
  intro no
  let t := reach B U
  let pick : Set (Set X) → Set X := fun v => if h : v.Nonempty then h.choose else ∅
  let tag := fun y => decide (pick {t y,t (B y)} = t y)
  refine ⟨tag,?_,?_⟩
  · intro y
    have ne : t y ≠ t (B y) := by
      intro e
      have h : B y ∈ t y := by rw [e]; exact ⟨[],rfl⟩
      obtain ⟨u,v⟩ := h
      exact no y u v
    have hn : ({t y,t (B y)} : Set (Set X)).Nonempty := ⟨_,Set.mem_insert ..⟩
    have mem : pick {t y,t (B y)} ∈ ({t y,t (B y)} : Set (Set X)) := by
      simp only [pick,dite_eq_left hn]
      exact hn.choose_spec
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    unfold tag
    rw [inv y, Set.pair_comm (t (B y)) (t y)]
    rcases mem with h|h <;> simp [h,ne,Ne.symm ne]
  · intro c y
    have h : t (U c y) = t (B y) := by
      have e := reach_step p (U c y) c
      rw [(p c).link _] at e
      exact e.symm
    unfold tag
    rw [inv _,h,show t (B (U c y)) = t y from reach_step p y c]

end Finite
section Lift
open DeepThought.PairProgram DeepThought.PortTour
variable {V : X → X} (p : Pairs B V) {L : ℕ}

def renameArm (V : X → X) (z : Grid X L) : Grid X L :=
  (if z.2.val ≤ L then z.1 else V z.1,z.2)

def changed (B V : X → X) (z : Grid X L) :=
  renameArm V (link B V (renameArm V z))

include p

theorem twice : Function.Involutive (renameArm (L := L) V) := by
  rintro ⟨a,i⟩
  by_cases h : i.val ≤ L <;> simp [renameArm,h,p.link a]

theorem stable_site (z : Grid X L) :
    site B id (renameArm V z) = renameArm V (site B V z) := by
  obtain ⟨a,i⟩ := z
  by_cases h : i.val = 0
  · simp [site,renameArm,h]
  by_cases l : i.val ≤ L
  · have q : ¬ 2*L+1-i.val ≤ L := by omega
    simp [site,renameArm,h,l,q,p.link a]
  · have q : 2*L+1-i.val ≤ L := by omega
    simp [site,renameArm,h,l,q]

theorem stable_links (hl : 0 < L) :
    Pairs (site (N := L) B id) (changed B V) := by
  have old := realization p hl
  have inv := twice (L := L) p
  have t (z : Grid X L) : changed B V (renameArm V z) = renameArm V (link B V z) := by
    unfold changed
    rw [inv z]
  constructor
  · intro x
    obtain ⟨z,rfl⟩ := inv.surjective x
    rw [stable_site p,stable_site p,old.site z]
  · intro x
    obtain ⟨z,rfl⟩ := inv.surjective x
    rw [t,t,old.link z]
  · intro x
    obtain ⟨z,rfl⟩ := inv.surjective x
    rw [stable_site p]
    exact inv.injective.ne (old.distinct z)
  · intro x
    obtain ⟨z,rfl⟩ := inv.surjective x
    rw [t]
    exact inv.injective.ne (old.across z)

theorem transfer (hl : 0 < L) (a : X) (i : ℕ) :
    (changed B V ∘ site B id)^[i] (a,(0 : Fin (2*L+1))) =
      renameArm V ((advance (prog B V p))^[i] (a,0)) := by
  induction i with
  | zero => simp [renameArm]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (advance _)]
    simp only [Function.comp_apply, stable_site p,changed,twice p _]
    exact congrArg (renameArm V) (congrFun (action p hl) _)

theorem hardware (hl : 0 < L) :
    Store (changed B V ∘ site B id) (fun a => (a,(0 : Fin (2*L+1)))) pointer L ∧
    (∀ z : Grid X L, pointer (site B id z) = pointer z) ∧
    (∀ a, (changed B V ∘ site B id)^[2*L+1] (a,(0 : Fin (2*L+1))) = (B (V a),0)) := by
  have v := stable_links p hl
  refine ⟨⟨v.link.injective.comp v.site.injective,fun _ _ e => congrArg Prod.fst e,
    fun _ => rfl,?_⟩,?_,?_⟩
  · intro a i hi le
    rw [transfer p hl,stage _ _ _ (by omega)]
    simp [pointer,renameArm,le,hi.ne']
  · rintro ⟨a,i⟩
    by_cases z : i.val = 0
    · simp [pointer,site,z]
    · have e : 2*L+1-i.val ≠ 0 := by omega
      simp [pointer,site,z,e]
  · intro a
    rw [transfer p hl,wrap]
    simp [renameArm,prog]

end Lift
end
end DeepThought.SwitchWord
