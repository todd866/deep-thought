import DeadlineCount
namespace DeepThought.RecordChanges
open DeepThought.DeadlineCount
open scoped Classical
noncomputable section
variable {A : Type} [DecidableEq A] (w : ℕ → A)
def Segment := ∀ i j k, i ≤ j → j ≤ k → w i = w k → w j = w i

def cycle : ℕ → Equiv.Perm A
  | 0 => Equiv.refl _
  | n+1 => (Equiv.swap (w n) (w (n+1))).trans (cycle n)

theorem close (n : ℕ) : cycle w n (w n) = w 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cycle,Equiv.trans_apply,Equiv.swap_apply_right,ih]

theorem unused (n : ℕ) (x : A) (h : ∀ i ≤ n, x ≠ w i) : cycle w n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycle,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (h n (by omega)) (h _ le_rfl)]
    exact ih (fun i e => h i (by omega))

theorem next (seg : Segment w) (n i : ℕ) (hi : i < n) (change : w i ≠ w (i+1)) :
    cycle w n (w i) = w (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cycle,Equiv.trans_apply]
    by_cases e : i = n
    · subst n
      rw [Equiv.swap_apply_left]
      apply unused
      intro j hj eq
      exact change (seg j i (i+1) hj (by omega) eq.symm |>.trans eq.symm)
    have later (j : ℕ) (hj : i < j) : w i ≠ w j :=
      fun eq => change (seg i (i+1) j (by omega) hj eq).symm
    rw [Equiv.swap_apply_of_ne_of_ne (later n (by omega)) (later _ hi)]
    exact ih (by omega)

variable {I G : Type} [Zero G] (d : I → ℕ)
def word (a : I → G) (n : ℕ) := mask d (n+1) a

theorem monotone (a : I → G) : Segment (word d a) := by
  intro i j k h g e
  funext t
  have c := congrFun e t
  simp only [word,mask] at c ⊢
  by_cases mid : held d (j+1) t
  · have early : held d (i+1) t := ⟨by omega,(Nat.add_le_add_right h 1).trans mid.2⟩
    rw [ite_eq_left mid,ite_eq_left early]
  have after : ¬ held d (k+1) t :=
    fun ok => mid ⟨by omega,(Nat.add_le_add_right g 1).trans ok.2⟩
  rw [ite_eq_right after] at c
  rw [ite_eq_right mid]
  exact c.symm

theorem first (pos : ∀ i, 0 < d i) (a : I → G) : word d a 0 = 0 := by
  funext i
  exact ite_eq_left (show held d (0+1) i from ⟨by omega,pos i⟩)

theorem last (D : ℕ) (bounded : ∀ i, d i ≤ D) (a : I → G) : word d a D = a := by
  funext i
  have := bounded i
  simp [word,mask,held,show ¬ D+1 ≤ d i by omega]

variable [Fintype I] [DecidableEq G] {H : Type} (blank : H)

def events (a : I → G) : ℕ → ℕ
  | 0 => 0
  | j+1 => events a j + if word d a j = word d a (j+1) then 0 else 1

def Plays (D : ℕ) (F : Equiv.Perm ((I → G) × H)) :=
  (∀ a j, j ≤ D → (F^[events d a j + 1] (a,blank)).1 = word d a j) ∧
  ∀ a, F^[events d a D + 1] (a,blank) = (a,blank)

def step (D : ℕ) : Equiv.Perm ((I → G) × (I → G)) where
  toFun x := (x.1,cycle (word d x.1) D x.2)
  invFun x := (x.1,(cycle (word d x.1) D).symm x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem construct (D : ℕ) (bounded : ∀ i, d i ≤ D)
    (tag : (I → G) ↪ H) : ∃ F, Plays (G := G) d blank D F := by
  classical
  let enc := fun x : (I → G) × (I → G) => (x.2,Equiv.swap (tag x.2) blank (tag x.1))
  have inj : Function.Injective enc := by
    rintro ⟨a,v⟩ ⟨b,u⟩ e
    have vu : v = u := congrArg Prod.fst e
    subst u
    have ab := tag.injective ((Equiv.swap (tag v) blank).injective (congrArg Prod.snd e))
    change a = b at ab
    rw [ab]
  let E := Equiv.ofInjective enc inj
  let F := (step (G := G) d D).extendDomain E
  have tick (a v : I → G) : F (enc (a,v)) = enc (a,cycle (word d a) D v) := by
    change (step d D).extendDomain E (E (a,v)).val = (E (step d D (a,v))).val
    simp
  have init (a : I → G) : enc (a,a) = (a,blank) := by simp [enc]
  have run (a : I → G) (j : ℕ) (hj : j ≤ D) :
      F^[events d a j + 1] (a,blank) = enc (a,word d a j) := by
    induction j with
    | zero =>
      rw [← init,events,zero_add,Function.iterate_one,tick]
      have e := close (word d a) D
      rw [last d D bounded] at e
      rw [e]
    | succ j ih =>
      rw [events]
      by_cases z : word d a j = word d a (j+1)
      · rw [ite_eq_left z,add_zero,ih (by omega),z]
      rw [ite_eq_right z,Function.iterate_succ_apply',ih (by omega),tick,
        next _ (monotone d a) _ _ hj z]
  exact ⟨F,fun a j hj => congrArg Prod.fst (run a j hj),
    fun a => by rw [run a D le_rfl,last d D bounded,init]⟩

theorem exactSize [Fintype G] [Fintype H] (D : ℕ) (pos : ∀ i, 0 < d i)
    (bounded : ∀ i, d i ≤ D) :
    (∃ F, Plays (G := G) d blank D F) ↔ Fintype.card G ^ Fintype.card I ≤ Fintype.card H := by
  rw [← Fintype.card_fun]
  constructor
  · rintro ⟨F,ok⟩
    have e (a : I → G) : (F (a,blank)).1 = 0 := by
      simpa [events,first d pos] using ok.1 a 0 (Nat.zero_le D)
    apply Fintype.card_le_of_injective (fun a => (F (a,blank)).2)
    intro a b h
    exact congrArg Prod.fst (F.injective (Prod.ext ((e a).trans (e b).symm) h))
  intro h
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le h
  exact construct d blank D bounded tag

def Seen (a v : I → G) := ∃ n, word d a n = v

omit [Fintype I] [DecidableEq G] in
theorem visible (a : I → G) (n : ℕ) (i : I) :
    word d a n i = if d i ≤ n then a i else 0 := by
  by_cases h : d i ≤ n
  · simp [word,mask,held,h,show ¬ n < d i by omega]
  simp [word,mask,held,h,show n < d i by omega]

omit [DecidableEq G] in
theorem transfer (e : I → ℕ) (pos : ∀ i, 0 < e i)
    (order : ∀ i j, d i ≤ d j ↔ e i ≤ e j) (a v : I → G) (h : Seen d a v) :
    Seen e a v := by
  obtain ⟨n,rfl⟩ := h
  let B := Finset.univ.filter (fun i => d i ≤ n)
  refine ⟨B.sup e,?_⟩
  funext i
  have iff : e i ≤ B.sup e ↔ d i ≤ n := by
    constructor
    · intro hi
      by_contra b
      have lt : B.sup e < e i := by
        apply (Finset.sup_lt_iff (pos i)).mpr
        intro j hj
        have a := (Finset.mem_filter.mp hj).2
        exact lt_of_not_ge (fun bad => b (((order i j).mpr bad).trans a))
      omega
    intro hi
    exact Finset.le_sup (f := e) (show i ∈ B by simp [B,hi])
  rw [visible,visible]
  simp only [iff]

omit [Fintype I] [DecidableEq G] in
theorem compareAt (a : G) (ha : a ≠ 0) (i j : I) :
    d i ≤ d j ↔ ∀ v, Seen d (fun _ => a) v → v j ≠ 0 → v i ≠ 0 := by
  constructor
  · rintro le _ ⟨n,rfl⟩ h
    rw [visible] at h ⊢
    split_ifs at * <;> first | assumption | omega
  intro h
  have v := h _ ⟨d j,rfl⟩ (by simp [visible,ha])
  by_contra bad
  exact v (by simp [visible,bad])

omit [DecidableEq G] in
theorem identifiable (e : I → ℕ) (pd : ∀ i, 0 < d i) (pe : ∀ i, 0 < e i)
    (a : G) (ha : a ≠ 0) :
    (∀ v, Seen d (fun _ => a) v ↔ Seen e (fun _ => a) v) ↔
    (∀ i j, d i ≤ d j ↔ e i ≤ e j) := by
  constructor
  · intro same i j
    rw [compareAt d a ha,compareAt e a ha]
    simp_rw [same]
  intro order v
  exact ⟨transfer d e pe order _ _,transfer e d pd (fun i j => (order i j).symm) _ _⟩

end
end DeepThought.RecordChanges
