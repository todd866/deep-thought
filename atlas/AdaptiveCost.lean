import MessageCost
namespace DeepThought.AdaptiveCost
open Finset MessageCost
open scoped Classical
noncomputable section
variable {d : ℕ} {A Q α : Type} [Fintype A] [Fintype Q]
variable (X : Q → A → Fin d → α) (ask : List α → Fin d)

def trace (x : Fin d → α) : ℕ → List α
  | 0 => []
  | n+1 => x (ask (trace x n)) :: trace x n

def Fresh := ∀ (x : Fin d → α) (i j : ℕ), i < j → j < d →
  ask (trace ask x i) ≠ ask (trace ask x j)

def logs (n : ℕ) := univ.image fun p : Q × A => trace ask (X p.1 p.2) n

variable {X ask}

theorem preserve (x y : Fin d → α) (n : ℕ)
    (agree : ∀ i < n, x (ask (trace ask x i)) = y (ask (trace ask x i))) :
    trace ask x n = trace ask y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace,trace,← ih (fun i hi => agree i (by omega)),agree n (by omega)]

theorem extendLog (h : Hidden X) (u : Fresh ask) (n : ℕ) (hn : n < d) :
    ∃ f : ↥(logs X ask n) × Q → A, ∀ r k,
      trace ask (X k (f (r,k))) n = r.val ∧
      ∀ l, X k (f (r,k)) (ask r.val) = X l (f (r,l)) (ask r.val) → k = l := by
  have pick (r : ↥(logs X ask n)) :
      ∃ p : Q × A, trace ask (X p.1 p.2) n = r.val :=
    (mem_image.mp r.property).imp fun _ h => h.2
  choose p hp using pick
  choose b hb using fun (r : ↥(logs X ask n)) k =>
    h.replace (p r).1 (p r).2 (ask r.val) k
  refine ⟨fun t => b t.1 t.2,fun r k => ⟨?_,?_⟩⟩
  · refine Eq.trans (preserve _ _ _ ?_).symm (hp r)
    intro i hi
    exact hb r k _ (by rw [← hp r]; exact u _ i n hi hn)
  · intro l e
    apply h.read k l (b r k) (b r l)
    funext j
    by_cases t : j = ask r.val
    · rw [t]; exact e
    exact (hb r k _ t).symm.trans (hb r l _ t)

theorem branching (h : Hidden X) (u : Fresh ask) (n : ℕ) (hn : n < d) :
    (logs X ask n).card * Fintype.card Q ≤ (logs X ask (n+1)).card := by
  obtain ⟨f,v⟩ := extendLog h u n hn
  let g : ↥(logs X ask n) × Q → ↥(logs X ask (n+1)) :=
    fun z => ⟨trace ask (X z.2 (f z)) (n+1),mem_image.mpr ⟨(z.2,f z),mem_univ _,rfl⟩⟩
  have inj : Function.Injective g := by
    rintro ⟨r,k⟩ ⟨s,l⟩ e
    have eq : trace ask (X k (f (r,k))) (n+1) = trace ask (X l (f (s,l))) (n+1) :=
      congrArg Subtype.val e
    rw [trace,trace,(v r k).1,(v s l).1,List.cons.injEq] at eq
    have a := Subtype.ext eq.2
    subst s
    exact Prod.ext rfl ((v r k).2 l eq.1)
  simpa using Fintype.card_le_of_injective g inj

theorem many [Nonempty A] [Nonempty Q] (h : Hidden X) (u : Fresh ask) (n : ℕ) (hn : n ≤ d) :
    Fintype.card Q ^ n ≤ (logs X ask n).card := by
  induction n with
  | zero =>
    obtain ⟨p⟩ := (inferInstance : Nonempty (Q × A))
    rw [pow_zero]
    exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ p)⟩
  | succ n ih =>
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (branching h u _ hn)

def mistakes (X : Q → A → Fin d → α) (ask : List α → Fin d) (n : ℕ)
    (guess : List α → Q) :=
  univ.filter fun p : Q × A => guess (trace ask (X p.1 p.2) n) ≠ p.1

theorem errorFloor [Nonempty A] [Nonempty Q] (h : Hidden X) (u : Fresh ask)
    (n : ℕ) (hn : n < d) (guess : List α → Q) :
    Fintype.card Q ^ n * (Fintype.card Q - 1) ≤ (mistakes X ask n guess).card := by
  obtain ⟨f,v⟩ := extendLog h u n hn
  let T := ↥(logs X ask n)
  let bad := univ.filter fun z : T × Q => guess z.1.val ≠ z.2
  let g : T × Q → Q × A := fun z => (z.2,f z)
  have inj : Function.Injective g := by
    rintro ⟨r,k⟩ ⟨s,l⟩ e
    change (k,f (r,k)) = (l,f (s,l)) at e
    obtain ⟨rfl,t⟩ := Prod.mk.inj e
    have a := (v r k).1
    rw [t,(v s k).1] at a
    exact Prod.ext (Subtype.ext a.symm) rfl
  have sub : bad.image g ⊆ mistakes X ask n guess := by
    intro p hp
    obtain ⟨⟨r,k⟩,hu,rfl⟩ := mem_image.mp hp
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change guess (trace ask (X k (f (r,k))) n) ≠ k
    rw [(v r k).1]
    exact (mem_filter.mp hu).2
  have count : bad.card = (logs X ask n).card * (Fintype.card Q - 1) := by
    have eq : badᶜ = univ.image (fun r : T => (r,guess r.val)) := by
      ext z
      rcases z with ⟨r,k⟩
      simp [bad]
    have c := congrArg Finset.card eq
    rw [card_compl,card_image_of_injective _ (by intro i j e; exact congrArg Prod.fst e),
        card_univ,Fintype.card_prod] at c
    have t : Fintype.card T = (logs X ask n).card := Fintype.card_coe _
    have l := card_le_univ bad
    rw [Fintype.card_prod,t] at l
    rw [t] at c
    rw [Nat.mul_sub,mul_one]
    omega
  have z := card_le_card sub
  rw [card_image_of_injective _ inj,count] at z
  exact (Nat.mul_le_mul_right _ (many h u n hn.le)).trans z

theorem length (ask : List α → Fin d) (x : Fin d → α) (n : ℕ) :
    (trace ask x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trace,ih]

variable {G : Type} [Fintype G] [AddCommGroup G] {n k : ℕ}

abbrev Pool (G : Type) (n k : ℕ) := (Fin (n+1) → G) ⊕ Fin k

def source (m : G) : Pool G n k → Fin (n+1) → G :=
  Sum.elim id (fun _ _ => m)

def table (m : G) (a : Pool G n k) := checkRow m (source m a)

theorem valid : Hidden (table (G := G) (n := n) (k := k)) := by
  constructor
  · intro m l a b e
    exact (MessageCost.sharp (G := G) (n := n+1)).1.read m l
      (source m a) (source l b) (funext fun i => congrArg tone (congrFun e i))
  · intro m a i l
    obtain ⟨b,h⟩ := (MessageCost.sharp (G := G) (n := n+1)).1.replace m (source m a) i l
    refine ⟨.inl b,fun j ne => ?_⟩
    exact (Fintype.equivFin G).injective (Fin.ext (Alphabet.distinctWaves (h j ne)))

def order (n : ℕ) (xs : List α) : Fin (n+2) :=
  ⟨if xs.length < n+1 then xs.length+1 else 0,by split <;> omega⟩

theorem freshOrder : Fresh (order (α := α) n) := by
  intro x i j lt hj eq
  have h := congrArg Fin.val eq
  simp only [order,length] at h
  split_ifs at h <;> omega

def predict (xs : List G) := xs.headD 0

omit [Fintype G] in
theorem lastRead (m : G) (a : Pool G n k) :
    predict (trace (order n) (table m a) (n+1)) = source m a (Fin.last n) := by
  rw [trace]
  change table m a (order n (trace (order n) (table m a) n)) = _
  have e : order n (trace (order n) (table m a) n) = (Fin.last n).succ := by
    apply Fin.ext
    simp [order,length]
  rw [e]
  simp [table,checkRow]

theorem attained :
    (mistakes (table (G := G) (n := n) (k := k)) (order n) (n+1) predict).card =
      Fintype.card G ^ (n+1) * (Fintype.card G - 1) := by
  unfold mistakes
  have cnt {U : Type} [Fintype U] (p : U → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ x, if p x then 1 else 0 := by rw [sum_boole]; simp
  rw [cnt, Fintype.sum_prod_type]
  simp only [lastRead,Fintype.sum_sum_type,source,Sum.elim_inl,Sum.elim_inr,id_eq,
    ne_eq,not_true_eq_false,ite_false,sum_const_zero,add_zero]
  rw [sum_comm]
  have c (x : Fin (n+1) → G) :
      (∑ m : G, if x (Fin.last n) ≠ m then 1 else 0 : ℕ) = Fintype.card G - 1 := by
    rw [← cnt]
    have eq : univ.filter (fun m => x (Fin.last n) ≠ m) = univ.erase (x (Fin.last n)) := by
      ext m; simp [ne_comm]
    rw [eq,card_erase_of_mem (mem_univ _),card_univ]
  trans ∑ _x : Fin (n+1) → G, (Fintype.card G - 1)
  · exact sum_congr rfl (fun x _ => c x)
  simp

end
end DeepThought.AdaptiveCost
