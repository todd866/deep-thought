import HiddenOrder
namespace DeepThought.OrderDepth
open scoped Classical
open Finset HiddenOrder OrderMemory
noncomputable section
variable {A G : Type} [Group G]

theorem balance {k : ℕ} {u v x y : List A} (h : same k u v) (f : same k x y)
    {p : List A} (hp : p.length ≤ k+1) :
    count p (u ++ x) + count p v + count p y =
    count p (v ++ y) + count p u + count p x := by
  cases p with
  | nil => simp [count]
  | cons b t =>
    rw [cut,cut,sum_range_succ,sum_range_succ]
    rw [List.length_cons, sum_range_succ', sum_range_succ']
    have inner : ∀ i ∈ range t.length,
        count ((b::t).take (i+1)) u * count ((b::t).drop (i+1)) x =
        count ((b::t).take (i+1)) v * count ((b::t).drop (i+1)) y := by
      intro i hi
      simp only [List.length_cons] at hp
      rw [mem_range] at hi
      rw [h _ (by simp; omega),f _ (by simp; omega)]
    rw [sum_congr rfl inner]
    simp [count,add_comm,add_left_comm]

theorem exchange {k : ℕ} {u v : List A} (h : same k u v) (t : List A) :
    same (k+1) ((u ++ t) ++ v) ((v ++ t) ++ u) := by
  intro p hp
  have r : same k t t := fun _ _ => rfl
  have a := balance h r hp
  have b := balance (HiddenOrder.append h r) (show same k v u from fun q hq => (h q hq).symm) hp
  omega

variable (letter : A → G)
def invisible (k : ℕ) (g : G) : Prop :=
  ∃ u v, same k u v ∧ run letter u = g ∧ run letter v = 1

variable (gen : Function.Surjective (run letter))

include gen in
theorem lower (k : ℕ) (g : G) (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    invisible letter k g := by
  induction k generalizing g with
  | zero =>
    obtain ⟨w,rfl⟩ := gen g
    refine ⟨w,[],?_,rfl,rfl⟩
    intro p hp
    cases p with
    | nil => simp [count]
    | cons => simp at hp
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_def] at hg
    induction hg using Subgroup.closure_induction with
    | one => exact ⟨[],[],fun _ _ => rfl,rfl,rfl⟩
    | mem z hz =>
      obtain ⟨x,hx,y,_,rfl⟩ := hz
      obtain ⟨u,v,h,a,b⟩ := ih x hx
      obtain ⟨t,c⟩ := gen y
      obtain ⟨s,d⟩ := gen (x⁻¹ * y⁻¹)
      refine ⟨_,_,HiddenOrder.append (exchange h t) (show same (k+1) s s from fun _ _ => rfl),?_,?_⟩
      · simp only [OrderMemory.join,a,b,c,d,commutatorElement_def]; group
      · simp only [OrderMemory.join,a,b,c,d]; group
    | mul x y _ _ ix iy =>
      obtain ⟨u,v,h,a,b⟩ := ix
      obtain ⟨w,t,f,c,d⟩ := iy
      exact ⟨_,_,HiddenOrder.append h f,by rw [OrderMemory.join,a,c],by rw [OrderMemory.join,b,d,one_mul]⟩
    | inv x _ ix =>
      obtain ⟨u,v,h,a,b⟩ := ix
      obtain ⟨s,c⟩ := gen x⁻¹
      have r : same (k+1) v u := fun p hp => (h p hp).symm
      exact ⟨_,_,HiddenOrder.append r (show same (k+1) s s from fun _ _ => rfl),
        by rw [OrderMemory.join,b,c,one_mul],by rw [OrderMemory.join,a,c,mul_inv_cancel]⟩

include gen in
theorem together (k : ℕ) (S : Finset ((⊤ : Subgroup G).lowerCentralSeries k)) :
    ∃ b, run letter b = 1 ∧ ∀ g ∈ S, ∃ u, same k u b ∧ run letter u = g.val := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],rfl,by simp⟩
  | insert x s _ ih =>
    obtain ⟨u,v,h,a,b⟩ := lower letter gen k x.val x.property
    obtain ⟨w,c,all⟩ := ih
    refine ⟨v ++ w,by rw [OrderMemory.join,b,c,one_mul],?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | mem
    · exact ⟨u ++ w,HiddenOrder.append h (fun _ _ => rfl),by rw [OrderMemory.join,a,c,mul_one]⟩
    · obtain ⟨t,f,d⟩ := all g mem
      exact ⟨v ++ t,HiddenOrder.append (fun _ _ => rfl) f,by rw [OrderMemory.join,b,d,one_mul]⟩

include gen in
theorem memory [Finite G] {M R : Type} (k : ℕ) (record : List A → R)
    (blind : ∀ u v, same k u v → record u = record v)
    (store : List A → M) (read : R → M → G)
    (correct : ∀ w, read (record w) (store w) = run letter w) :
    Nonempty ((⊤ : Subgroup G).lowerCentralSeries k ↪ M) := by
  let _ := Fintype.ofFinite ((⊤ : Subgroup G).lowerCentralSeries k)
  obtain ⟨b,_,all⟩ := together letter gen k univ
  choose word eq val using fun g => all g (mem_univ _)
  have dec (g : (⊤ : Subgroup G).lowerCentralSeries k) :
      read (record b) (store (word g)) = g.val := by
    rw [← blind _ _ (eq g),correct,val]
  refine ⟨⟨fun g => store (word g),?_⟩⟩
  intro i j h
  exact Subtype.ext ((dec i).symm.trans ((congrArg (read (record b)) h).trans (dec j)))

include gen in
theorem necessary (k : ℕ) (complete : ∀ u v, same k u v → run letter u = run letter v) :
    (⊤ : Subgroup G).lowerCentralSeries k = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨u,v,h,a,b⟩ := lower letter gen k g hg
  exact Subgroup.mem_bot.mpr (a.symm.trans ((complete u v h).trans b))


/- The classical Magnus implication is an explicit hypothesis here. -/
def sound (k : ℕ) : Prop := ∀ u v, same k u v →
    run letter u * (run letter v)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries k

theorem upper {k : ℕ} (h : sound letter k) (b : List A) :
    Nonempty ({g : G // ∃ w, same k w b ∧ run letter w = g} ↪
      (⊤ : Subgroup G).lowerCentralSeries k) := by
  have mem (g : {g : G // ∃ w, same k w b ∧ run letter w = g}) :
      g.val * (run letter b)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
    obtain ⟨w,p,e⟩ := g.property
    rw [← e]
    exact h _ _ p
  refine ⟨⟨fun g => ⟨_,mem g⟩,?_⟩⟩
  intro x y e
  exact Subtype.ext (mul_right_cancel (congrArg Subtype.val e))

include gen in
theorem criterion {k : ℕ} (h : sound letter k) :
    (∀ u v, same k u v → run letter u = run letter v) ↔
    (⊤ : Subgroup G).lowerCentralSeries k = ⊥ := by
  refine ⟨necessary letter gen k,?_⟩
  intro bot u v eq
  have m := h _ _ eq
  rw [bot,Subgroup.mem_bot,mul_inv_eq_one] at m
  exact m

end
end DeepThought.OrderDepth
