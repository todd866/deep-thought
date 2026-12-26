import OrderDepth
namespace DeepThought.AffineDepth
open HiddenOrder Finset
noncomputable section
variable {R : Type} [CommRing R] (r : R)

def act : List Bool → R → R
  | [], x => x
  | false :: w, x => act w x + 1
  | true :: w, x => r * act w x

theorem join (u v : List Bool) (x : R) :
    act r (u ++ v) x = act r u (act r v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [act,ih]

theorem linear (w : List Bool) (x : R) :
    act r w x = act r w 0 + r ^ count [true] w * x := by
  induction w with
  | nil => simp [act,count]
  | cons a w ih =>
    cases a <;> simp [act,count,ih,pow_succ] <;> ring

def pat (j : ℕ) := List.replicate j true ++ [false]
def approx (d : ℕ) (w : List Bool) :=
  ∑ j ∈ range d, (r-1)^j * (count (pat j) w : R)

theorem reflect (d : ℕ) (w : List Bool) :
    approx r (d+1) (true::w) = approx r (d+1) w + (r-1) * approx r d w := by
  unfold approx
  rw [sum_range_succ',sum_range_succ' (fun j => (r-1)^j * (count (pat j) w : R)) d]
  simp only [pat,List.replicate_succ,List.cons_append,List.replicate_zero,List.nil_append,
    count, Bool.false_eq_true,ite_false,ite_true,add_zero,Nat.cast_add,pow_succ',mul_add]
  rw [sum_add_distrib,mul_sum]
  simp only [mul_assoc]
  ring

theorem translate (d : ℕ) (w : List Bool) :
    approx r (d+1) (false::w) = approx r (d+1) w + 1 := by
  unfold approx
  rw [sum_range_succ',sum_range_succ' (fun j => (r-1)^j * (count (pat j) w : R)) d]
  simp [pat,List.replicate_succ,count,add_assoc]

theorem error (d : ℕ) (w : List Bool) :
    (r-1)^d ∣ act r w 0 - approx r d w := by
  induction w generalizing d with
  | nil =>
    have h (j : ℕ) : count (pat j) [] = 0 := by
      cases j <;> simp [pat,List.replicate_succ,count]
    simp [approx,act,h]
  | cons a w ih =>
    cases d with
    | zero => simp
    | succ d =>
      cases a with
      | false =>
        rw [act,translate,add_sub_add_right_eq_sub]
        exact ih _
      | true =>
        rw [act,reflect]
        obtain ⟨x,hx⟩ := ih (d+1)
        obtain ⟨y,hy⟩ := ih d
        refine ⟨x+y,?_⟩
        linear_combination hx + (r-1) * hy

theorem controls {d : ℕ} {u v : List Bool} (h : same (d+1) u v) (x : R) :
    (r-1)^(d+1) ∣ act r u x - act r v x := by
  have a : approx r (d+1) u = approx r (d+1) v := by
    apply sum_congr rfl
    intro i hi
    rw [h (pat i) (by simp [pat]; rw [mem_range] at hi; omega)]
  have e := error r (d+1) u
  rw [a] at e
  rw [linear,linear r v,h [true] (by simp),add_sub_add_right_eq_sub]
  simpa using dvd_sub e (error r (d+1) v)

theorem powers (n : ℕ) (x : R) :
    act r (List.replicate n true) x = r^n * x := by
  induction n with
  | zero => simp [act]
  | succ n ih => rw [List.replicate_succ,act,ih,pow_succ',mul_assoc]

variable (n : ℕ) (period : r^(n+1) = 1)

include period in
theorem witness (d : ℕ) :
    ∃ u v : List Bool, ∃ a b : R, same d u v ∧
      (∀ x, act r u x = x+a) ∧ (∀ x, act r v x = x+b) ∧ a-b = (r-1)^d := by
  induction d with
  | zero =>
    refine ⟨[false],[],1,0,?_,fun x => rfl,fun x => by simp [act],by simp⟩
    intro p hp
    cases p with
    | nil => simp [count]
    | cons => simp at hp
  | succ d ih =>
    obtain ⟨u,v,a,b,h,hu,hv,e⟩ := ih
    have rev : same d v u := fun p hp => (h p hp).symm
    let tail := List.replicate n true
    have undo (x : R) : r * act r tail x = x := by
      unfold tail
      rw [powers,← mul_assoc,← pow_succ',period,one_mul]
    refine ⟨_,_,r*a+b,r*b+a,HiddenOrder.append (OrderDepth.exchange rev [true])
      (show same (d+1) tail tail from fun _ _ => rfl),?_,?_,?_⟩
    · intro x
      rw [join,join,join,hv,hu,act,act,mul_add,undo,add_assoc]
    · intro x
      rw [join,join,join,hu,hv,act,act,mul_add,undo,add_assoc]
    · rw [pow_succ,← e]
      ring

include period in
theorem criterion (d : ℕ) :
    (∀ u v : List Bool, same (d+1) u v → act r u = act r v) ↔ (r-1)^(d+1) = 0 := by
  constructor
  · intro all
    obtain ⟨u,v,a,b,h,hu,hv,e⟩ := witness r n period (d+1)
    have z := congrFun (all u v h) 0
    rw [hu,hv,zero_add,zero_add] at z
    rw [← e,z,sub_self]
  · intro zero u v h
    funext x
    have p := controls r h x
    rwa [zero,zero_dvd_iff,sub_eq_zero] at p

include period in
theorem family (d m : ℕ) :
    ∃ base : List Bool, ∀ i : ℕ, i ≤ m → ∃ w, same d w base ∧
      ∀ x, act r w x = act r base x + (i : R) * (r-1)^d := by
  obtain ⟨u,v,a,b,h,hu,hv,e⟩ := witness r n period d
  induction m with
  | zero =>
    refine ⟨[],fun i hi => ⟨[],fun _ _ => rfl,?_⟩⟩
    simp [Nat.eq_zero_of_le_zero hi]
  | succ m ih =>
    obtain ⟨base,all⟩ := ih
    refine ⟨v ++ base,?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨_,fun _ _ => rfl,by simp⟩
    | succ j =>
      obtain ⟨w,f,p⟩ := all j (by omega)
      refine ⟨u ++ w,HiddenOrder.append h f,?_⟩
      intro x
      rw [join,join,hu,hv,p,Nat.cast_succ,← e]
      ring

theorem exact_range {N : ℕ} [NeZero N] (s : ZMod N) (q : ℕ) (hq : s^(q+1) = 1) (d : ℕ) :
    ∃ b : List Bool, ∀ z : ZMod N,
      (∃ w, same (d+1) w b ∧ ∀ x, act s w x = act s b x + z) ↔ (s-1)^(d+1) ∣ z := by
  obtain ⟨b,all⟩ := family s q hq (d+1) N
  refine ⟨b,?_⟩
  intro z
  constructor
  · rintro ⟨w,h,p⟩
    have a := controls s h 0
    rwa [p,add_sub_cancel_left] at a
  · rintro ⟨c,rfl⟩
    obtain ⟨w,h,p⟩ := all c.val (le_of_lt c.val_lt)
    refine ⟨w,h,?_⟩
    intro x
    rw [p,ZMod.natCast_zmod_val,mul_comm c]

theorem count_offsets {N : ℕ} [NeZero N] (a q : ℕ)
    (hq : ((a : ZMod N)+1)^(q+1) = 1) (d : ℕ) :
    ∃ b : List Bool, Nat.card {z : ZMod N // ∃ w, same (d+1) w b ∧
      ∀ x, act ((a : ZMod N)+1) w x = act ((a : ZMod N)+1) b x + z} =
      N / N.gcd (a^(d+1)) := by
  obtain ⟨b,h⟩ := exact_range ((a : ZMod N)+1) q hq d
  refine ⟨b,?_⟩
  rw [← ZMod.addOrderOf_coe (a^(d+1)) (NeZero.ne N),← Nat.card_zmultiples]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  rw [h,add_sub_cancel_right,AddSubgroup.mem_zmultiples_iff,Nat.cast_pow]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨(c.val : ℤ),?_⟩
    rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm]
  · rintro ⟨k,rfl⟩
    rw [zsmul_eq_mul]
    exact dvd_mul_left _ _

end
end DeepThought.AffineDepth
