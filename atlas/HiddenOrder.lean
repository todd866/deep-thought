import OrderMemory

namespace DeepThought.HiddenOrder
open Finset OrderMemory
open scoped Classical
noncomputable section
variable {A G : Type} [Group G]

/-- Occurrences at strictly increasing positions, gaps allowed. -/
def count : List A → List A → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: t, a :: u => count (b :: t) u + if b = a then count t u else 0

def same (k : ℕ) (u v : List A) := ∀ p : List A, p.length ≤ k → count p u = count p v

theorem cut (u v p : List A) :
    count p (u ++ v) = ∑ i ∈ range (p.length + 1), count (p.take i) u * count (p.drop i) v := by
  induction u generalizing p with
  | nil =>
    cases p with
    | nil => simp [count]
    | cons b t => rw [sum_range_succ']; simp [count]
  | cons a u ih =>
    cases p with
    | nil => simp [count]
    | cons b t =>
      rw [List.cons_append,count,ih (b :: t),ih t]
      rw [sum_range_succ' _ (b :: t).length, sum_range_succ' _ (b :: t).length]
      by_cases h : b = a
      · simp only [List.length_cons,List.take_succ_cons,List.drop_succ_cons,count,h,ite_true,
          add_mul,sum_add_distrib,List.take_zero,List.drop_zero]
        ac_rfl
      · simp [count,h]

theorem append {k : ℕ} {u v x y : List A} (h : same k u v) (e : same k x y) :
    same k (u ++ x) (v ++ y) := by
  intro p hp
  rw [cut,cut]
  apply sum_congr rfl
  intro i _
  rw [h _ (by simp; omega),e _ (by simp; omega)]

theorem swap {k : ℕ} {u v : List A} (h : same k u v) :
    same (k+1) (u ++ v) (v ++ u) := by
  intro p hp
  cases p with
  | nil => simp [count]
  | cons b t =>
    rw [cut,cut,sum_range_succ,sum_range_succ]
    rw [List.length_cons, sum_range_succ', sum_range_succ']
    have inner : ∀ i ∈ range t.length,
        count ((b::t).take (i+1)) u * count ((b::t).drop (i+1)) v =
        count ((b::t).take (i+1)) v * count ((b::t).drop (i+1)) u := by
      intro i hi
      simp only [List.length_cons] at hp
      rw [mem_range] at hi
      rw [h _ (by simp; omega),h ((b::t).drop (i+1)) (by simp; omega)]
    rw [sum_congr rfl inner]
    simp [count,add_comm,add_left_comm]

theorem blocks {k : ℕ} (block : A → List A) (h : ∀ a b, same k (block a) (block b))
    {u v : List A} (perm : u.Perm v) :
    same (k+1) (u.flatMap block) (v.flatMap block) := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | cons x _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact append (fun _ _ => rfl) ih
  | swap x y w =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact append (swap (h y x)) (fun _ _ => rfl)
  | trans _ _ ih jh => exact fun p hp => (ih p hp).trans (jh p hp)

variable (letter : A → G)

theorem substitute (block : A → List A) (ok : ∀ a, run letter (block a) = letter a)
    (w : List A) : run letter (w.flatMap block) = run letter w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,OrderMemory.join,ok,ih]
    simp [run]

theorem uniform (block : A → List A) (n : ℕ) (len : ∀ a, (block a).length = n)
    (w : List A) : (w.flatMap block).length = w.length * n := by
  induction w with
  | nil => simp
  | cons a u ih => simp only [List.flatMap_cons,List.length_append,len,ih,List.length_cons]; ring

theorem hidden (b : List A) (full : ∀ g : G, g ∈ outputs letter b) (k : ℕ) :
    ∃ code : G → List A, (∀ g, run letter (code g) = g) ∧
      (∀ g, (code g).length = b.length ^ (k+1)) ∧
      ∀ g h, same (k+1) (code g) (code h) := by
  have recipe : ∀ g : G, ∃ w, w.Perm b ∧ run letter w = g := full
  choose word perm value using recipe
  induction k with
  | zero =>
    refine ⟨word,value,fun g => by simpa using (perm g).length_eq,?_⟩
    intro g h
    have eq : ∀ a b : A, same 0 [a] [b] := by
      intro a b p hp
      cases p with
      | nil => rfl
      | cons => simp at hp
    simpa using blocks (fun a => [a]) eq ((perm g).trans (perm h).symm)
  | succ k ih =>
    obtain ⟨code,ok,len,eq⟩ := ih
    let f := fun a => code (letter a)
    refine ⟨fun g => (word g).flatMap f,?_,?_,?_⟩
    · intro g
      exact (substitute letter f (fun a => ok (letter a)) (word g)).trans (value g)
    · intro g
      rw [uniform f _ (fun a => len (letter a)),(perm g).length_eq,pow_succ' b.length (k+1)]
    · intro g h
      exact blocks f (fun a c => eq _ _) ((perm g).trans (perm h).symm)

theorem perfect [Finite G] (gen : Function.Surjective (run letter))
    (perfectGroup : commutator G = ⊤) :
    ∃ b : List A, ∀ g : G, g ∈ outputs letter b := by
  obtain ⟨b,hb⟩ := sharp letter gen
  exact ⟨b,by simp [hb,perfectGroup]⟩

omit [Group G] in
theorem frames {k : ℕ} (code : G → List A) (eq : ∀ g h, same k (code g) (code h))
    (u v : List G) (len : u.length = v.length) :
    same k (u.flatMap code) (v.flatMap code) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ _ => rfl
    | cons => simp at len
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [List.flatMap_cons]
      exact append (eq a b) (ih v (by simpa using len))

theorem private_memory {M R : Type} (b : List A) (full : ∀ g : G, g ∈ outputs letter b)
    (k : ℕ) (record : List A → R)
    (blind : ∀ u v, same (k+1) u v → record u = record v)
    (store : List A → M) (read : R → M → G)
    (correct : ∀ w, read (record w) (store w) = run letter w) :
    Nonempty (G ↪ M) := by
  obtain ⟨code,ok,_,eq⟩ := hidden letter b full k
  refine ⟨⟨fun g => store (code g),?_⟩⟩
  intro x y h
  have hx := correct (code x)
  change store (code x) = store (code y) at h
  rw [blind _ _ (eq x y),h,correct,ok,ok] at hx
  exact hx.symm

end
end DeepThought.HiddenOrder
