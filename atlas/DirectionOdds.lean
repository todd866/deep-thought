import TimeDirection
namespace DeepThought.DirectionOdds
open DeepThought.CircularOrder Interleaving TimeDirection Finset
open scoped Classical
noncomputable section

def valid (v : List Bool) := ∃ x, v = mask (plan x)
def hits (v : List Bool) := ((range v.length).filter fun t => valid (v.rotate t)).card

theorem stationary (v : List Bool) (k : Nat) : hits (v.rotate k) = hits v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, ← ih]
    generalize v.rotate k = w
    let f := fun i => if valid (w.rotate i) then (1 : Nat) else 0
    have e := Finset.sum_range_succ' f w.length
    rw [Finset.sum_range_succ] at e
    have same : f w.length = f 0 := by simp [f]
    rw [same] at e
    have q := Nat.add_right_cancel e
    unfold hits
    simp only [List.length_rotate,List.rotate_rotate, Nat.add_comm 1]
    simpa [f,Finset.sum_boole] using q.symm

theorem root (w : List Bool) (k : Fin w.length) :
    (∃ y, w.rotate k.val = frame y) ↔ w.get k = true := by
  have he := List.head?_rotate k.isLt
  rw [List.getElem?_eq_getElem k.isLt] at he
  change _ ↔ w[k.val] = true
  rw [← Option.some.injEq, ← he]
  cases w.rotate k.val with
  | nil => simp [frame]
  | cons b u =>
    constructor
    · rintro ⟨y,h⟩
      rw [h]; rfl
    · intro h
      simp at h
      exact ⟨u.reverse,by simp [frame,h]⟩

theorem one_message (v : List Bool) (x y : List Bool)
    (a : v = mask (plan x)) (b : v = mask (plan y)) : x = y := by
  have e := a.symm.trans b
  rw [physical,physical,cancel_one] at e
  simpa [frame] using faithful e

theorem marked (x : List Bool) : hits (mask (plan x)) = (frame x).count true := by
  have len : (mask (plan x)).length = 3*(frame x).length := by
    rw [physical,List.length_rotate,CircularOrder.size]
  unfold hits
  have c := List.count_ofFn (frame x).get true
  rw [List.ofFn_get] at c
  rw [c,eq_comm]
  apply Finset.card_bij (fun k _ => 3*k.val)
  · intro k hk
    obtain ⟨y,hy⟩ := (root _ k).mpr (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega),
      y,(classify x y _).mpr ⟨k.val,rfl,hy⟩⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro t ht
    obtain ⟨l,y,hy⟩ := mem_filter.mp ht
    obtain ⟨k,rfl,hk⟩ := (classify x y _).mp hy
    rw [mem_range,len] at l
    let i : Fin (frame x).length := ⟨k,by omega⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(root _ i).mp ⟨y,hk⟩⟩,rfl⟩

theorem across {v w : List Bool} (e : ring v w) : hits v = hits w := by
  obtain ⟨k,rfl⟩ := e
  exact (stationary v k).symm

theorem counts (x : List Bool) (h : false ∈ frame x) :
    hits (mask (plan x)) = (frame x).count true ∧
    hits (mask (plan x)).reverse = (frame x).count false := by
  obtain ⟨y,e,_⟩ := TimeDirection.ambiguity x h
  exact ⟨marked x, (across e).trans ((marked y).trans (exchange x y h e true))⟩

theorem constant_tie (x : List Bool) (h : false ∉ frame x) :
    hits (mask (plan x)).reverse = hits (mask (plan x)) := across (flat x h)

theorem total (x : List Bool) (h : false ∈ frame x) :
    hits (mask (plan x)) + hits (mask (plan x)).reverse = x.length + 1 := by
  have aux (w : List Bool) : w.count true + w.count false = w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  rw [(counts x h).1,(counts x h).2,aux]
  simp [frame]

-- Likelihood before the common normalising factors for message and offset.
def score (f : Nat → ℚ) (v : List Bool) :=
  ∑ t ∈ range v.length, if h : valid (v.rotate t) then
    f ((frame (Classical.choose h)).count true) else 0

theorem likelihood (f : Nat → ℚ) (v : List Bool) :
    score f v = (hits v : ℚ) * f (hits v) := by
  unfold score
  calc
    _ = ∑ t ∈ range v.length, if valid (v.rotate t) then f (hits v) else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases h : valid (v.rotate t)
      · rw [dite_eq_left h,ite_eq_left h,← marked,← Classical.choose_spec h,stationary]
      · rw [dite_eq_right h,ite_eq_right h]
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl

theorem positive (x : List Bool) : 0 < hits (mask (plan x)) := by
  rw [marked,frame,List.count_cons]
  simp

theorem neutral (v : List Bool) (h : 0 < hits v) :
    score (fun n => (n : ℚ)⁻¹) v = 1 := by
  rw [likelihood]
  exact mul_inv_cancel₀ (by exact_mod_cast h.ne')

theorem erase_bias (x : List Bool) :
    score (fun n => (n : ℚ)⁻¹) (mask (plan x)) =
    score (fun n => (n : ℚ)⁻¹) (mask (plan x)).reverse := by
  obtain ⟨y,e,_⟩ := no_intrinsic_direction x
  rw [neutral _ (positive x),neutral _ (by rw [across e]; exact positive y)]

theorem rotated_score (f : Nat → ℚ) (v : List Bool) (k : Nat) :
    score f (v.rotate k) = score f v ∧ score f (v.rotate k).reverse = score f v.reverse := by
  have opp : ring (v.rotate k).reverse v.reverse := by
    refine ⟨k,?_⟩
    rw [List.rotate_reverse,List.rotate_rotate]
    simp only [List.length_rotate]
    by_cases hv : v = []
    · simp [hv]
    have p := Nat.mod_lt k (List.length_pos_iff.mpr hv)
    rw [show k + (v.length-k%v.length) = v.length + k/v.length*v.length by
      have e := Nat.mod_add_div k v.length
      rw [Nat.mul_comm (k/v.length)]; omega, ← List.rotate_rotate,List.rotate_length,
      ← List.rotate_mod,Nat.mul_mod_left,List.rotate_zero]
  simp only [likelihood,stationary,across opp,and_self]

def posterior (v : List Bool) : ℚ :=
  score (fun _ => 1) v / (score (fun _ => 1) v + score (fun _ => 1) v.reverse)

theorem posterior_exact (x : List Bool) (h : false ∈ frame x) (k : Nat) :
    posterior ((mask (plan x)).rotate k) =
      ((frame x).count true : ℚ) / (x.length+1 : ℚ) := by
  obtain ⟨a,b⟩ := rotated_score (fun _ => 1) (mask (plan x)) k
  rw [posterior,a,b,likelihood,likelihood,mul_one,mul_one,← Nat.cast_add,
    total x h,(counts x h).1,Nat.cast_add,Nat.cast_one]

theorem unbiased_iff (x : List Bool) (h : false ∈ frame x) (f : Nat → ℚ) (k : Nat) :
    score f ((mask (plan x)).rotate k) = score f ((mask (plan x)).rotate k).reverse ↔
    ((frame x).count true : ℚ) * f ((frame x).count true) =
    ((frame x).count false : ℚ) * f ((frame x).count false) := by
  obtain ⟨a,b⟩ := rotated_score f (mask (plan x)) k
  rw [a,b,likelihood,likelihood,(counts x h).1,(counts x h).2]

end
end DeepThought.DirectionOdds
