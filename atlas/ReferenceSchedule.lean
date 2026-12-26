import Mathlib

namespace DeepThought.ReferenceSchedule
open Finset
noncomputable section

variable {m : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Group (m : ℕ) := Finset (Fin m)

def front (n k : ℕ) : Group n := univ.filter (fun i => i.val < k)
def top (v : Vec m) (k : ℕ) := ∑ i ∈ front m k, v i

theorem mem_front (i : Fin m) (k : ℕ) : i ∈ front m k ↔ i.val < k := by simp [front]

theorem add_front (k : ℕ) (h : k < m) :
    front m (k+1) = insert ⟨k,h⟩ (front m k) := by
  ext i
  simp only [mem_insert,mem_front,Fin.ext_iff]
  omega

theorem front_size (k : ℕ) (h : k ≤ m) : (front m k).card = k := by
  induction k with
  | zero => simp [front]
  | succ k ih =>
    rw [add_front k h,card_insert_of_notMem (by simp [mem_front]),ih (by omega)]

theorem add_top (v : Vec m) (k : ℕ) (h : k < m) :
    top v (k+1) = v ⟨k,h⟩ + top v k := by
  unfold top
  rw [add_front k h,sum_insert (by simp [mem_front])]

theorem size_le (s : Group m) : s.card ≤ m := by
  simpa using card_le_univ s

theorem parts (v : Vec m) (s t : Group m) :
    (∑ i ∈ s \ t, v i) + (∑ i ∈ s ∩ t, v i) = ∑ i ∈ s, v i := by
  have eq : s \ (s ∩ t) = s \ t := by ext i; simp
  rw [← eq,sum_sdiff inter_subset_left]

theorem max_front (v : Vec m) (h : Antitone v) (s : Group m) :
    (∑ i ∈ s, v i) ≤ top v s.card := by
  let t := front m s.card
  have eq : t.card = s.card := front_size _ (size_le s)
  have a := parts v s t
  have b := parts v t s
  rw [inter_comm t s] at b
  have c : (s \ t).card = (t \ s).card := by
    have x := card_sdiff_add_card_inter s t
    have y := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at y
    omega
  have u : (∑ i ∈ s \ t, v i) ≤ ∑ i ∈ t \ s, v i := by
    by_cases hs : s.card < m
    · let j : Fin m := ⟨s.card,hs⟩
      calc
        _ ≤ ∑ _i ∈ s \ t, v j := sum_le_sum fun i hi => h
          (Nat.le_of_not_lt (mt (mem_front i _).mpr (mem_sdiff.mp hi).2))
        _ = ∑ _i ∈ t \ s, v j := by simp only [sum_const,c]
        _ ≤ _ := sum_le_sum fun i hi => h
          (Nat.le_of_lt ((mem_front i _).mp (mem_sdiff.mp hi).1))
    · have all : t = univ := by
        ext i
        exact iff_of_true ((mem_front i _).mpr (by omega)) (mem_univ _)
      have z : (t \ s).card = 0 := by rw [← c,all]; simp
      rw [card_eq_zero.mp (c.trans z),card_eq_zero.mp z]
  change _ ≤ ∑ i ∈ t, v i
  linarith

def rank (v : Vec m) : Perm m := Tuple.sort (fun i => -v i)

theorem rank_max (v : Vec m) (s : Group m) :
    (∑ i ∈ s, v i) ≤ top (v ∘ rank v) s.card := by
  have h : Antitone (v ∘ rank v) := by
    intro i j le
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) le)
  have z := max_front _ h (s.image (rank v).symm)
  rw [card_image_of_injective _ (rank v).symm.injective,
      sum_image (rank v).symm.injective.injOn] at z
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using z

-- r is expected immediate signed credit for input zero at a destination.
-- For input one its value is negated. The conditional laws are fair.
def stage (v r : Vec m) (A B : Perm m) : Vec m :=
  fun i => ((v (A i) + r (A i)) + (v (B i) - r (B i))) / 2

def pair (v r : Vec m) (s t : Group m) :=
  ((∑ i ∈ s, (v i + r i)) + (∑ i ∈ t, (v i - r i))) / 2

theorem images (v r : Vec m) (A B : Perm m) (s : Group m) :
    ∑ i ∈ s, stage v r A B i = pair v r (s.image A) (s.image B) := by
  unfold stage pair
  rw [sum_image A.injective.injOn,sum_image B.injective.injOn,← sum_div,
      sum_add_distrib]

theorem split_pair (v r : Vec m) (s t : Group m) :
    2 * pair v r s t = (∑ i ∈ s ∪ t, v i) + (∑ i ∈ s ∩ t, v i) +
      (∑ i ∈ s \ t, r i) - (∑ i ∈ t \ s, r i) := by
  unfold pair
  rw [sum_add_distrib,sum_sub_distrib,sum_union_inter]
  have e := parts r t s
  rw [inter_comm t s] at e
  linarith [parts r s t]

theorem upper (v r : Vec m) (bound : ∀ i, |r i| ≤ 1) (s t : Group m)
    (eq : s.card = t.card) :
    ∃ d : ℕ, d ≤ s.card ∧ s.card + d ≤ m ∧
      pair v r s t ≤ (d:ℝ) + ((∑ i ∈ s ∩ t, v i) + (∑ i ∈ s ∪ t, v i)) / 2 ∧
      (s ∩ t).card = s.card - d ∧ (s ∪ t).card = s.card + d := by
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at b
  have u := card_union_add_card_inter s t
  have h := size_le (s ∪ t)
  refine ⟨(s \ t).card,by omega,by omega,?_,by omega,by omega⟩
  have l : (∑ i ∈ s \ t, r i) ≤ ∑ _i ∈ s \ t, (1:ℝ) :=
    sum_le_sum fun i _ => (abs_le.mp (bound i)).2
  have f : (∑ _i ∈ t \ s, (-1:ℝ)) ≤ ∑ i ∈ t \ s, r i :=
    sum_le_sum fun i _ => (abs_le.mp (bound i)).1
  have same : (t \ s).card = (s \ t).card := by omega
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_neg,same] at l f
  linarith [split_pair v r s t]

def stripe (i : Fin m) : ℝ := if i.val % 2 = 0 then 1 else -1

theorem stripe_bound (i : Fin m) : |stripe i| ≤ 1 := by
  unfold stripe
  split <;> norm_num

-- A shared prefix cancels. Allocate each subsequent pair one slot per bit.
theorem allocation (v : Vec m) (a d : ℕ) (room : a + 2*d ≤ m) :
    ∃ s t : Group m, s.card = a+d ∧ t.card = a+d ∧
      s ⊆ front m (a+2*d) ∧ t ⊆ front m (a+2*d) ∧
      pair v stripe s t = (d:ℝ) + (top v a + top v (a+2*d)) / 2 := by
  induction d with
  | zero =>
    refine ⟨front m a,front m a,?_,?_,?_,?_,?_⟩
    · simpa using front_size a (show a ≤ m by omega)
    · simpa using front_size a (show a ≤ m by omega)
    · simp
    · simp
    · simp only [pair,sum_add_distrib,sum_sub_distrib,top,Nat.cast_zero,mul_zero,add_zero]
      ring
  | succ d ih =>
    obtain ⟨s,t,hs,ht,ls,lt,e⟩ := ih (by omega)
    let k := a+2*d
    have hk : k+1 < m := by unfold k; omega
    let i : Fin m := ⟨k,by omega⟩
    let j : Fin m := ⟨k+1,hk⟩
    have add : a+2*(d+1) = k+1+1 := by unfold k; omega
    have p : top v (a+2*(d+1)) = v j + (v i + top v k) := by
      rw [add,add_top _ _ hk,add_top _ k (by omega)]
    have grow (x y : Fin m) (hx : k ≤ x.val) (hy : k ≤ y.val)
        (ux : x.val ≤ k+1) (uy : y.val ≤ k+1) (sx : stripe x = 1) (sy : stripe y = -1)
        (tot : v x + v y = v i + v j) :
        (insert x s).card = a+(d+1) ∧ (insert y t).card = a+(d+1) ∧
        insert x s ⊆ front m (a+2*(d+1)) ∧ insert y t ⊆ front m (a+2*(d+1)) ∧
        pair v stripe (insert x s) (insert y t) =
          ((d+1:ℕ):ℝ) + (top v a + top v (a+2*(d+1))) / 2 := by
      have ns : x ∉ s := fun z => (not_lt.mpr hx) ((mem_front x _).mp (ls z))
      have nt : y ∉ t := fun z => (not_lt.mpr hy) ((mem_front y _).mp (lt z))
      have mono : front m (a+2*d) ⊆ front m (a+2*(d+1)) := by
        intro z hz
        rw [mem_front] at hz ⊢
        omega
      refine ⟨by rw [card_insert_of_notMem ns,hs]; omega,
        by rw [card_insert_of_notMem nt,ht]; omega,
        insert_subset ((mem_front x _).mpr (by omega)) (ls.trans mono),
        insert_subset ((mem_front y _).mpr (by omega)) (lt.trans mono),?_⟩
      unfold pair at e ⊢
      rw [sum_insert ns,sum_insert nt,sx,sy,p,Nat.cast_succ]
      change _ = _ + (top v a + top v k) / 2 at e
      linarith
    by_cases u : k % 2 = 0
    · exact ⟨insert i s,insert j t,grow i j le_rfl (by simp [j]) (by simp [i]) le_rfl
        (by simp [stripe,i,u]) (by simp [stripe,j,show (k+1)%2 ≠ 0 by omega]) rfl⟩
    · exact ⟨insert j s,insert i t,grow j i (by simp [j]) le_rfl le_rfl (by simp [i])
        (by simp [stripe,j,show (k+1)%2 = 0 by omega]) (by simp [stripe,i,u]) (add_comm _ _)⟩

def chooseA (v : Vec m) := rank fun i => v i + stripe i
def chooseB (v : Vec m) := rank fun i => v i - stripe i
def next (v : Vec m) := stage v stripe (chooseA v) (chooseB v)

theorem ranks (v : Vec m) (s t : Group m) (eq : s.card = t.card) :
    pair v stripe s t ≤ top (next v) s.card := by
  have a := rank_max (fun i => v i + stripe i) s
  have b := rank_max (fun i => v i - stripe i) t
  rw [← eq] at b
  unfold next top stage
  rw [← sum_div,sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add a b) (by norm_num)

theorem reach (v : Vec m) (k d : ℕ) (lo : d ≤ k) (hi : k+d ≤ m) :
    (d:ℝ) + (top v (k-d) + top v (k+d)) / 2 ≤ top (next v) k := by
  obtain ⟨s,t,hs,ht,_,_,e⟩ := allocation v (k-d) d (by omega)
  have z := ranks v s t (hs.trans ht.symm)
  rwa [e,hs,show k-d+d=k by omega,show k-d+2*d=k+d by omega] at z

structure Tick (n : ℕ) where
  A : Perm n
  B : Perm n
  r : Vec n
  bounded : ∀ i, |r i| ≤ 1

def play : List (Tick m) → Vec m
  | [] => fun _ => 0
  | u :: w => stage (play w) u.r u.A u.B

def best (n : ℕ) : ℕ → Vec n
  | 0 => fun _ => 0
  | h+1 => next (best n h)

def schedule (n : ℕ) : ℕ → List (Tick n)
  | 0 => []
  | h+1 => ⟨chooseA (best n h),chooseB (best n h),stripe,stripe_bound⟩ :: schedule n h

def value (n h k : ℕ) := top (best n h) k

theorem attain (n h : ℕ) :
    (schedule n h).length = h ∧ play (schedule n h) = best n h ∧
    ∀ u ∈ schedule n h, u.r = stripe := by
  induction h with
  | zero => simp [schedule,play,best]
  | succ h ih =>
    obtain ⟨l,p,q⟩ := ih
    simp [schedule,play,best,next,l,p]
    exact q

theorem jump (v : Vec m) (u : Tick m) (s : Group m) (h : ℕ)
    (ih : ∀ t : Group m, (∑ i ∈ t, v i) ≤ value m h t.card) :
    ∃ d : ℕ, d ≤ s.card ∧ s.card+d ≤ m ∧
      (∑ i ∈ s, stage v u.r u.A u.B i) ≤
        (d:ℝ) + (value m h (s.card-d) + value m h (s.card+d)) / 2 := by
  rw [images]
  let x := s.image u.A
  let y := s.image u.B
  have cx : x.card = s.card := card_image_of_injective _ u.A.injective
  have cy : y.card = s.card := card_image_of_injective _ u.B.injective
  obtain ⟨d,a,b,ineq,i,j⟩ := upper v u.r u.bounded x y (cx.trans cy.symm)
  have l := ih (x ∩ y)
  have r := ih (x ∪ y)
  rw [i,cx] at l
  rw [j,cx] at r
  rw [cx] at a b
  exact ⟨d,a,b,ineq.trans (by linarith)⟩

theorem optimal (w : List (Tick m)) (s : Group m) :
    (∑ i ∈ s, play w i) ≤ value m w.length s.card := by
  induction w generalizing s with
  | nil => simp [play,value,best,top]
  | cons u w ih =>
    obtain ⟨d,l,r,e⟩ := jump (play w) u s w.length ih
    rw [play,List.length_cons]
    exact e.trans (reach _ s.card d l r)

-- A finite maximum specified without assuming a particular tie break.
theorem bellman (m h k : ℕ) (hk : k ≤ m) :
    (∀ d : ℕ, d ≤ k → k+d ≤ m →
      (d:ℝ) + (value m h (k-d) + value m h (k+d)) / 2 ≤ value m (h+1) k) ∧
    (∃ d : ℕ, d ≤ k ∧ k+d ≤ m ∧
      value m (h+1) k = (d:ℝ) + (value m h (k-d) + value m h (k+d)) / 2) := by
  refine ⟨fun d l r => reach _ k d l r,?_⟩
  let u : Tick m := ⟨chooseA (best m h),chooseB (best m h),stripe,stripe_bound⟩
  obtain ⟨len,eq,_⟩ := attain m h
  have ih (s : Group m) : (∑ i ∈ s, best m h i) ≤ value m h s.card := by
    simpa only [eq,len] using optimal (schedule m h) s
  obtain ⟨d,l,r,e⟩ := jump (best m h) u (front m k) h ih
  rw [front_size _ hk] at l r e
  exact ⟨d,l,r,le_antisymm e (reach _ k d l r)⟩

-- Nonnegative mixtures of initial segments cover all decreasing priors.
theorem weighted (w : List (Tick m)) (p : Vec m) (weights : ℕ → ℝ)
    (nn : ∀ k ≤ m, 0 ≤ weights k)
    (law : ∀ i, p i = ∑ k ∈ range (m+1), if i.val < k then weights k else 0) :
    (∑ i, p i * play w i) ≤ ∑ i, p i * play (schedule m w.length) i := by
  have identity (v : Vec m) :
      (∑ i, p i * v i) = ∑ k ∈ range (m+1), weights k * top v k := by
    simp_rw [law,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    unfold top front
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp
  rw [identity,identity,(attain m w.length).2.1]
  apply sum_le_sum
  intro k hk
  have l : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have b := optimal w (front m k)
  rw [front_size _ l] at b
  exact mul_le_mul_of_nonneg_left b (nn k l)

-- An internal observer stores a reference by reversible moves. Its answer
-- may inspect the following observation before that sample's own update.
structure Reader (n : ℕ) where
  move : Bool → Perm n
  report : Fin n → Bool → Bool

def point (guess a b : Bool) : ℝ := if guess = xor a b then 1 else -1

def given : List (Reader m) → Bool → Fin m → ℝ
  | [], _, _ => 0
  | u :: w, a, i =>
    let j := u.move a i
    ((point (u.report j false) a false + given w false j) +
     (point (u.report j true) a true + given w true j)) / 2

def observe (w : List (Reader m)) (i : Fin m) :=
  (given w false i + given w true i) / 2

def collapse (u : Reader m) : Tick m where
  A := u.move false
  B := u.move true
  r := fun j => (point (u.report j false) false false + point (u.report j true) false true) / 2
  bounded := by
    intro i
    cases a : u.report i false <;> cases b : u.report i true <;>
      norm_num [point,a,b,Bool.xor]

theorem opposite (guess b : Bool) :
    point guess true b = -point guess false b := by
  cases guess <;> cases b <;> norm_num [point,Bool.xor]

theorem reduction (w : List (Reader m)) : observe w = play (w.map collapse) := by
  induction w with
  | nil => funext i; simp [observe,given,play]
  | cons u w ih =>
    funext i
    rw [List.map_cons,play,← ih]
    simp only [observe,given,opposite,stage,collapse]
    ring

def implement (t : Tick m) : Reader m where
  move b := if b then t.B else t.A
  report i b := if i.val % 2 = 0 then b else !b

theorem fixed_display (t : Tick m) (h : t.r = stripe) : collapse (implement t) = t := by
  cases t with
  | mk A B r bound =>
    change r = stripe at h
    subst r
    have q : (fun i : Fin m =>
        (point ((implement ⟨A,B,stripe,bound⟩).report i false) false false +
          point ((implement ⟨A,B,stripe,bound⟩).report i true) false true) / 2) = stripe := by
      funext i
      by_cases e : i.val % 2 = 0 <;> norm_num [implement,point,Bool.xor,e,stripe]
    simp only [collapse,q]
    rfl

theorem observer_attain (n h : ℕ) :
    let w := (schedule n h).map implement
    w.length = h ∧ observe w = best n h := by
  obtain ⟨a,b,c⟩ := attain n h
  dsimp only
  rw [List.length_map,a,reduction,List.map_map]
  have e : (schedule n h).map (collapse ∘ implement) = schedule n h := by
    suffices (schedule n h).map (collapse ∘ implement) = (schedule n h).map id by simpa using this
    exact List.map_congr_left (fun t ht => fixed_display t (c t ht))
  exact ⟨rfl,by rw [e,b]⟩

theorem observer_bound (w : List (Reader m)) (s : Group m) :
    (∑ i ∈ s, observe w i) ≤ value m w.length s.card := by
  rw [reduction]
  simpa only [List.length_map] using optimal (w.map collapse) s

-- Internalise any finite schedule. Each sample advances the phase exactly
-- once. The display uses only the updated joint state and the new sample.
abbrev Joint (w : List (Reader m)) := Fin w.length × Fin m

def rotor (w : List (Reader m)) (a : Bool) : Equiv.Perm (Joint w) where
  toFun s := (finRotate w.length s.1, (w.get s.1).move a s.2)
  invFun s :=
    let c := (finRotate w.length).symm s.1
    (c, ((w.get c).move a).symm s.2)
  left_inv s := by simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv s := by simp only [Equiv.apply_symm_apply,Prod.mk.eta]

def display (w : List (Reader m)) (s : Joint w) (b : Bool) :=
  (w.get ((finRotate w.length).symm s.1)).report s.2 b

def internal (w : List (Reader m)) : ℕ → Bool → Joint w → ℝ
  | 0, _, _ => 0
  | n+1, a, s =>
    let t := rotor w a s
    ((point (display w t false) a false + internal w n false t) +
     (point (display w t true) a true + internal w n true t)) / 2

theorem rotor_size (w : List (Reader m)) : Fintype.card (Joint w) = w.length * m := by
  simp [Joint]

theorem advances {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply,Fin.val_add_one]
    split <;> simp only [Fin.ext_iff,Fin.val_last] at *; omega

theorem simulate (w tail : List (Reader m)) (pre : List (Reader m))
    (cut : w = pre ++ tail) (c : Fin w.length)
    (aligned : tail ≠ [] → c.val = pre.length) (a : Bool) (i : Fin m) :
    internal w tail.length a (c,i) = given tail a i := by
  induction tail generalizing pre c a i with
  | nil => rfl
  | cons u tail ih =>
    have start := aligned (by simp)
    have here : w.get c = u := by
      rw [List.get_eq_getElem]
      simp only [cut,start,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
    have cut' : w = (pre ++ [u]) ++ tail := by simpa using cut
    have nextPhase : tail ≠ [] → (finRotate w.length c).val = (pre ++ [u]).length := by
      intro nonempty
      have len : w.length = pre.length + (tail.length + 1) := by simp [cut]
      have pos : 0 < tail.length := List.length_pos_iff.mpr nonempty
      rw [advances c (by omega),start]
      simp
    rw [List.length_cons,internal,given]
    simp only [rotor,Equiv.coe_fn_mk,display,Equiv.symm_apply_apply,here]
    rw [ih _ cut' _ nextPhase false,ih _ cut' _ nextPhase true]

theorem start_clock (w : List (Reader m)) (pos : 0 < w.length) (i : Fin m) :
    (internal w w.length false (⟨0,pos⟩,i) + internal w w.length true (⟨0,pos⟩,i)) / 2 =
      observe w i := by
  have e (b : Bool) := simulate w w [] rfl ⟨0,pos⟩ (fun _ => rfl) b i
  rw [e false,e true,observe]

end
end DeepThought.ReferenceSchedule
