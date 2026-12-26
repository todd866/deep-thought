import CircularOrder
namespace DeepThought.TimeDirection
open DeepThought.CircularOrder Interleaving

def ring (a b : List Bool) := ∃ n, a.rotate n = b
def mirror (a : List Bool) := a.reverse.map Bool.not
def backwards (x y : List Bool) := ring (mask (plan x)).reverse (mask (plan y))

theorem opposite {a b : List Bool} (h : ring a b) : ring b a := by
  obtain ⟨n,rfl⟩ := h
  by_cases z : a = []
  · exact ⟨0,by simp [z]⟩
  have pos : 0 < a.length := List.length_pos_iff.mpr z
  refine ⟨a.length - n % a.length, ?_⟩
  rw [← List.rotate_mod a n,List.rotate_rotate,Nat.add_sub_of_le (Nat.mod_lt _ pos).le,
    List.rotate_length]

theorem compose {a b c : List Bool} (h : ring a b) (g : ring b c) : ring a c := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,(List.rotate_rotate _ _ _).symm⟩

theorem replace {a b c d : List Bool} (l : ring a b) (r : ring c d) :
    ring a c ↔ ring b d :=
  ⟨fun h => compose (compose (opposite l) h) r, fun h => compose (compose l h) (opposite r)⟩

theorem reflect (a : List Bool) : (encode a).reverse = encode (mirror a) := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change (b::false::(!b)::encode a).reverse = _
    rw [show mirror (b::a) = mirror a ++ [!b] by simp [mirror],CircularOrder.append]
    simp [ih,encode]

theorem reduce (x y : List Bool) :
    backwards x y ↔ ring (encode (mirror (frame x))) (encode (frame y)) := by
  rw [backwards,physical,physical,← reflect]
  apply replace
  · apply opposite
    let a := encode (frame x)
    have p : 1 < a.length := by simp [a,CircularOrder.size,frame]; omega
    refine ⟨a.length-1,?_⟩
    change a.reverse.rotate (a.length-1) = (a.rotate 1).reverse
    rw [List.rotate_reverse,Nat.mod_eq_of_lt (by omega),show a.length-(a.length-1)=1 by omega]
  · exact opposite ⟨1,rfl⟩

theorem lift (a b : List Bool) (h : ring a b) : ring (encode a) (encode b) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨3*n,align a n⟩

theorem mixed (x y : List Bool) (h : false ∈ frame x) :
    backwards x y ↔ ring (mirror (frame x)) (frame y) := by
  rw [reduce]
  refine ⟨?_,lift _ _⟩
  intro e
  have p : true ∈ mirror (frame x) := List.mem_map.mpr ⟨false,List.mem_reverse.mpr h,rfl⟩
  obtain ⟨z,k,eq,_⟩ := all_frames _ p
  have r : ring (mirror (frame x)) (frame z) := ⟨k,eq⟩
  obtain ⟨t,ht⟩ := compose (opposite (lift _ _ r)) e
  obtain ⟨n,rfl⟩ := phase z y t ht
  rw [align] at ht
  exact compose r ⟨n,faithful ht⟩

theorem ambiguity (x : List Bool) (h : false ∈ frame x) :
    ∃ y, backwards x y ∧ y.length = x.length := by
  have p : true ∈ mirror (frame x) := List.mem_map.mpr ⟨false,List.mem_reverse.mpr h,rfl⟩
  obtain ⟨z,k,eq,l⟩ := all_frames _ p
  exact ⟨z,(mixed x z h).mpr ⟨k,eq⟩,by simpa [mirror,frame] using l⟩

theorem flat (x : List Bool) (h : false ∉ frame x) : backwards x x := by
  have eq : frame x = List.replicate (frame x).length true := by
    apply List.eq_replicate_of_mem
    intro b hb
    cases b
    · exact (h hb).elim
    · rfl
  have aux (n : Nat) : encode (List.replicate n true) ++ [true] =
      true :: encode (List.replicate n false) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,encode,encode]
      simp only [List.cons_append,ih]
      rfl
  rw [reduce,eq]
  apply opposite
  generalize (frame x).length = n
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n =>
    have e : mirror (List.replicate (n+1) true) = List.replicate (n+1) false := by
      simp [mirror]
    refine ⟨1,?_⟩
    rw [e,List.replicate_succ,List.replicate_succ,encode,List.rotate_cons_succ,List.rotate_zero]
    simp only [List.cons_append,aux]
    rfl

theorem no_intrinsic_direction (x : List Bool) :
    ∃ y, backwards x y ∧ y.length = x.length := by
  by_cases h : false ∈ frame x
  · exact ambiguity x h
  · exact ⟨x,flat x h,rfl⟩

theorem exchange (x y : List Bool) (h : false ∈ frame x) (e : backwards x y) (b : Bool) :
    (frame y).count b = (frame x).count (!b) := by
  obtain ⟨n,eq⟩ := (mixed x y h).mp e
  rw [← eq,(List.rotate_perm _ _).count_eq]
  have aux (w : List Bool) : (w.map Bool.not).count b = w.count (!b) := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> cases b <;> simp_all
  rw [mirror,aux,List.count_reverse]

def majority (x : List Bool) := false ∈ frame x ∧ (frame x).count false < (frame x).count true

theorem oriented (x y : List Bool) (hx : majority x) (hy : majority y) : ¬ backwards x y := by
  intro e
  have he := hy.2
  rw [exchange x y hx.1 e false,exchange x y hx.1 e true] at he
  exact Nat.lt_asymm hx.2 he

theorem balanced (x : List Bool) (h : false ∈ frame x) (e : backwards x x) :
    (frame x).count true = (frame x).count false := exchange x x h e true

theorem flat_unique (x y : List Bool) (h : false ∉ frame x) (e : backwards x y) :
    x = y := by
  have eq : frame x = List.replicate (frame x).length true := by
    apply List.eq_replicate_of_mem
    intro b hb
    cases b
    · exact (h hb).elim
    · rfl
  obtain ⟨t,ht⟩ := compose (opposite (flat x h)) e
  obtain ⟨k,_,hk⟩ := (classify x y t).mp ht
  rw [eq,List.rotate_replicate,← eq] at hk
  simpa [frame] using hk

section Code
open Finset
variable {α : Type} [LinearOrder α] (rev : α → α) (S : Finset α)
  (inv : Function.Involutive rev) (closed : ∀ x ∈ S, rev x ∈ S)
include inv closed

-- S consists of already distinct circular readings. A direction code
-- may use at most one member of each pair and no fixed point.
theorem optimum (C : Finset α) (sub : C ⊆ S) (ok : ∀ x ∈ C, rev x ∉ C) :
    2*C.card ≤ (S.filter (fun x => x ≠ rev x)).card := by
  have dis : Disjoint C (C.image rev) := by
    rw [disjoint_left]
    intro x hx e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    exact ok y hy hx
  have h : C ∪ C.image rev ⊆ S.filter (fun x => x ≠ rev x) := by
    intro x hx
    rw [mem_filter]
    rcases mem_union.mp hx with a | a
    · exact ⟨sub a,fun e => ok x a (e ▸ a)⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp a
      exact ⟨closed y (sub hy),fun e => ok y hy (by rw [e,inv y]; exact hy)⟩
  have g := card_le_card h
  rwa [card_union_of_disjoint dis,card_image_of_injective _ inv.injective,← two_mul] at g

theorem attain :
    let C := S.filter (fun x => x < rev x)
    (∀ x ∈ C, rev x ∉ C) ∧ 2*C.card = (S.filter (fun x => x ≠ rev x)).card := by
  let C := S.filter (fun x => x < rev x)
  have ok : ∀ x ∈ C, rev x ∉ C := by
    intro x hx e
    have p := (mem_filter.mp e).2
    rw [inv x] at p
    exact lt_asymm (mem_filter.mp hx).2 p
  have dis : Disjoint C (C.image rev) := by
    rw [disjoint_left]
    intro x hx e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    exact ok y hy hx
  refine ⟨ok,le_antisymm (optimum rev S inv closed C (filter_subset _ _) ok) ?_⟩
  have sub : S.filter (fun x => x ≠ rev x) ⊆ C ∪ C.image rev := by
    intro x hx
    obtain ⟨hs,ne⟩ := mem_filter.mp hx
    rcases lt_or_gt_of_ne ne with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨rev x,
        mem_filter.mpr ⟨closed x hs,by rw [inv x]; exact h⟩,inv x⟩)
  have g := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inv.injective,← two_mul] at g
  exact g
end Code

end DeepThought.TimeDirection
