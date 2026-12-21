import SlipParity
namespace DeepThought.SlipReturn
open SlipRotor SlipCoupled SlipCascade SlipParity
open scoped Classical
noncomputable section
variable {N : ℕ}

abbrev Wire (N : ℕ) := Fin (2*N+1) → Fin 2

def tap (x : Chain N) (j : Fin (2*N+1)) : Fin 2 :=
  if h : j.val<N then light (x ⟨j.val,h⟩) else 0

def send (x : Chain N) (b : Wire N) : Wire N := fun j => b (j+1) + tap x j
def takeBack (x : Chain N) (b : Wire N) : Wire N := fun j => b (j-1) - tap x (j-1)

def machine (N t : ℕ) : Equiv.Perm (Chain N × Wire N) where
  toFun z := (SlipParity.next t z.1,send (SlipParity.next t z.1) z.2)
  invFun z := ((step (wave N t true)).symm z.1,takeBack z.1 z.2)
  left_inv := by
    rintro ⟨x,b⟩
    simp [SlipParity.next]
    funext j; simp [takeBack,send]
  right_inv := by
    rintro ⟨x,b⟩
    simp [SlipParity.next]
    funext j; simp [takeBack,send]

def run (x : Chain N) : ℕ → Chain N × Wire N
  | 0 => (x,0)
  | t+1 => machine N t (run x t)

def port (x : Chain N) (t : ℕ) := (run x t).2 0

theorem ready_at (x : Chain N) (h : ready 0 x) (t : ℕ) : ready t (run x t).1 := by
  induction t with
  | zero => exact h
  | succ t ih => exact propagate t _ ih

theorem local_kick (t : ℕ) {x y : Chain N} {i : Fin N} (pre : agree i.val x y) :
    kick (wave N t true) x i = kick (wave N t true) y i := by
  unfold kick
  split
  · let z := drivers (wave N t true) x
    let w := drivers (wave N t true) y
    change (wave N t true).field z i = (wave N t true).field w i
    simp only [wave]
    split
    · rfl
    rename_i h
    let j : Fin N := ⟨i.val-1,by omega⟩
    have e : neutral (z j) ↔ neutral (w j) := by
      unfold z w drivers obs
      split
      · rfl
      exact (invariant (pre j (by simp only [j]; omega))).1
    exact if_congr e rfl rfl
  · rfl

theorem upstream {x y : Chain N} {d : ℕ} (pre : agree d x y) (t : ℕ) :
    agree d (run x t).1 (run y t).1 := by
  induction t with
  | zero => exact pre
  | succ t ih =>
    intro i hi
    let a := (run x t).1
    let b := (run y t).1
    change same (a i + kick (wave N t true) a i) (b i + kick (wave N t true) b i)
    have p : agree i.val a b := fun j hj => ih j (by omega)
    rw [local_kick t p,common]
    exact ih i hi

theorem branch {x y : Chain N} {i : Fin N} (pre : agree i.val x y) (t : ℕ) :
    same ((run x t).1 i) ((run y t).1 i) ↔ same (x i) (y i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let a := (run x t).1
    let b := (run y t).1
    change same (a i + kick (wave N t true) a i) (b i + kick (wave N t true) b i) ↔ _
    have p : agree i.val a b := upstream pre t
    rw [local_kick t p,common]
    exact ih

theorem wire_step (x : Chain N) (t : ℕ) (j : Fin (2*N+1)) :
    (run x (t+1)).2 j = (run x t).2 (j+1) + tap (run x (t+1)).1 j := rfl

theorem tap_equal {x y : Chain N} {d : ℕ} (pre : agree d x y)
    (t : ℕ) (j : Fin (2*N+1)) (l : j.val < d) :
    tap (run x t).1 j = tap (run y t).1 j := by
  unfold tap
  split
  · exact (invariant (upstream pre t _ l)).2
  · rfl

variable [NeZero N] {x y : Chain N} {i : Fin N}

private theorem one_val : (1 : Fin (2*N+1)).val = 1 := by
  have h : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  change 1 % (2*N+1) = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem early (hx : ready 0 x) (hy : ready 0 y) {d : ℕ} (pre : agree d x y)
    (t : ℕ) (j : Fin (2*N+1)) (bound : j.val+t ≤ 2*d) :
    (run x t).2 j = (run y t).2 j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have a : (j+1).val ≤ j.val+1 := by
      rw [Fin.val_add,one_val]; exact Nat.mod_le _ _
    rw [wire_step,wire_step,ih (j+1) (by omega)]
    by_cases l : j.val<d
    · rw [tap_equal pre _ _ l]
    unfold tap
    split
    · rename_i m
      let u : Fin N := ⟨j.val,m⟩
      have h : t+1 ≤ u.val := by simp only [u]; omega
      rw [unlit _ ((ready_at x hx _).1 u h),unlit _ ((ready_at y hy _).1 u h)]
    · rfl

omit [NeZero N] in
theorem first_flash (hx : ready 0 x) (hy : ready 0 y) (pre : agree i.val x y) :
    light ((run x (i.val+1)).1 i) = light ((run y (i.val+1)).1 i) ↔ same (x i) (y i) := by
  have e (z : Chain N) (hz : ready 0 z) :
      (run z (i.val+1)).1 i = (run z i.val).1 i + 1 := by
    change (run z i.val).1 i + kick (wave N i.val true) (run z i.val).1 i = _
    rw [front_kick _ _ (ready_at z hz _) i le_rfl,ite_eq_left rfl]
  rw [e x hx,e y hy,flash _ _ ((ready_at x hx _).1 i le_rfl)
    ((ready_at y hy _).1 i le_rfl),branch pre]

theorem arrival (hx : ready 0 x) (hy : ready 0 y) (pre : agree i.val x y)
    (k : ℕ) (j : Fin (2*N+1)) (eq : j.val+k=i.val) :
    (run x (i.val+1+k)).2 j = (run y (i.val+1+k)).2 j ↔ same (x i) (y i) := by
  induction k generalizing j with
  | zero =>
    have e : j.val=i.val := by omega
    have quiet (z : Chain N) (hz : ready 0 z) : (run z i.val).2 (j+1) = 0 := by
      have all (t : ℕ) (p : Fin (2*N+1)) (h : t ≤ p.val) (b : p.val+t ≤ 2*N) :
          (run z t).2 p = 0 := by
        induction t generalizing p with
        | zero => rfl
        | succ t ih =>
          have a : (p+1).val = p.val+1 := by
            rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
          rw [wire_step,ih _ (by rw [a]; omega) (by rw [a]; omega),zero_add]
          unfold tap
          split
          · exact unlit _ ((ready_at z hz _).1 _ h)
          · rfl
      have a : (j+1).val = j.val+1 := by
        rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
      exact all _ _ (by omega) (by omega)
    rw [Nat.add_zero,wire_step,wire_step,quiet x hx,quiet y hy,zero_add,zero_add]
    have l : j.val<N := by omega
    simp only [tap,dite_eq_left l,show (⟨j.val,l⟩ : Fin N)=i from Fin.ext e]
    exact first_flash hx hy pre
  | succ k ih =>
    have a : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    rw [← Nat.add_assoc,wire_step,wire_step,tap_equal pre _ j (by omega),add_left_inj]
    exact ih (j+1) (by omega)

theorem detector (hx : ready 0 x) (hy : ready 0 y) (pre : agree i.val x y) :
    port x (2*i.val+1) = port y (2*i.val+1) ↔ same (x i) (y i) := by
  rw [port,port,show 2*i.val+1=i.val+1+i.val by omega]
  exact arrival hx hy pre i.val 0 (by simp)

theorem exact_prefix (hx : ready 0 x) (hy : ready 0 y) (d : ℕ) :
    (∀ j : Fin N, j.val < d → port x (2*j.val+1) = port y (2*j.val+1)) ↔ agree d x y := by
  constructor
  · intro h
    induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      have p := ih (fun j hj => h j (by omega))
      intro j hj
      by_cases e : j.val=d
      · have prev : agree j.val x y := by rw [e]; exact p
        exact (detector hx hy prev).mp (h j hj)
      exact p j (by omega)
  · intro a j hj
    exact early hx hy a _ 0 (by simp; omega)

theorem record_by_time (hx : ready 0 x) (hy : ready 0 y) (t : ℕ) :
    (∀ k, k ≤ t → port x k = port y k) ↔ agree ((t+1)/2) x y := by
  constructor
  · intro h
    apply (exact_prefix hx hy _).mp
    exact fun j hj => h _ (by omega)
  · intro a k hk
    exact early hx hy a _ 0 (by simp; omega)

def word (u b : Fin N → Bool) (j : Fin N) := port (load u b) (2*j.val+1)

theorem word_eq (u v b c : Fin N → Bool) : word u b = word v c ↔ b = c := by
  have e := exact_prefix (calibrated u b).1 (calibrated v c).1 N
  have tr : word u b = word v c ↔ agree N (load u b) (load v c) :=
    Iff.trans ⟨fun h j _ => congrFun h j,fun h => funext fun j => h j j.isLt⟩ e
  rw [tr,funext_iff]
  apply forall_congr'
  intro j
  rw [show (j.val<N) = True by simp]
  simp only [true_implies,load,same]
  cases u j <;> cases v j <;> cases b j <;> cases c j <;> decide

theorem full_rate (u : Fin N → Bool) : Function.Bijective (word u) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun b c e => (word_eq u u b c).mp e,by simp⟩

omit [NeZero N] in
theorem held (x : Chain N) (t : ℕ) (j : Fin (2*N+1)) (odd : (j.val+t)%2=1) :
    tap (run x (t+1)).1 j = tap (run x t).1 j := by
  unfold tap
  split
  · rename_i l
    have f : (wave N t true).move ⟨j.val,l⟩ = false := by
      simp [wave]; omega
    exact congrArg light (fixed_site (run x t).1 f)
  · rfl

theorem repeat_lane (hx : ready 0 x) (t : ℕ) (j : Fin (2*N+1))
    (odd : (j.val+t)%2=1) (limit : j.val+t < 2*N) :
    (run x (t+1)).2 j = (run x t).2 j := by
  induction t generalizing j with
  | zero =>
    rw [wire_step,held x _ j odd]
    change 0 + tap x j = 0
    rw [zero_add]
    unfold tap
    split
    · exact unlit _ (hx.1 _ (Nat.zero_le _))
    · rfl
  | succ t ih =>
    have eq : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    rw [wire_step,held x (t+1) j odd,ih (j+1) (by omega) (by omega)]
    exact (wire_step x t j).symm

theorem duplicate (hx : ready 0 x) (j : Fin N) :
    port x (2*j.val+2) = port x (2*j.val+1) :=
  repeat_lane hx _ 0 (by simp) (by simp; omega)

theorem detects (hx : ready 0 x) (hy : ready 0 y) (j : Fin N) :
    port x (2*j.val+1) ≠ port y (2*j.val+1) ↔
    port x (2*j.val+2) ≠ port y (2*j.val+2) := by
  rw [duplicate hx,duplicate hy]
end
end DeepThought.SlipReturn
