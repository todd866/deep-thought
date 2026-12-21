import SlipReturn
namespace DeepThought.SlipDuplex
open SlipRotor SlipCoupled SlipCascade SlipParity
open SlipReturn (Wire run ready_at local_kick)
open scoped Classical
noncomputable section
variable {N : ℕ}

def second (p : P) : Fin 2 := if height p=4 ∨ height p=6 then 1 else 0

theorem identify (p q : P) (hp : neutral (height p)) (hq : neutral (height q)) :
    (light (p+1), second (p+1)) = (light (q+1), second (q+1)) ↔ p=q := by
  have all : ∀ a b : Fin 14, (height (n:=3) a=2 ∨ height (n:=3) a=5) →
      (height (n:=3) b=2 ∨ height (n:=3) b=5) →
      ((light (a+1),second (a+1)) = (light (b+1),second (b+1)) ↔ a=b) := by
    decide +kernel
  exact all p q hp hq

def sensor (t : ℕ) (x : Chain N) (j : Fin (2*N+1)) : Fin 2 :=
  if h : j.val<N then
    if j.val%2=t%2 then light (x ⟨j.val,h⟩) else second (x ⟨j.val,h⟩)
  else 0

def send (t : ℕ) (x : Chain N) (b : Wire N) : Wire N := fun j => b (j+1) + sensor t x j
def back (t : ℕ) (x : Chain N) (b : Wire N) : Wire N := fun j => b (j-1) - sensor t x (j-1)

def machine (N t : ℕ) : Equiv.Perm (Chain N × Wire N) where
  toFun z := (SlipParity.next t z.1, send t (SlipParity.next t z.1) z.2)
  invFun z := ((step (wave N t true)).symm z.1,back t z.1 z.2)
  left_inv := by
    rintro ⟨x,b⟩
    simp [SlipParity.next]
    funext j; simp [back,send]
  right_inv := by
    rintro ⟨x,b⟩
    simp [SlipParity.next]
    funext j; simp [back,send]

def wire (x : Chain N) : ℕ → Wire N
  | 0 => 0
  | t+1 => send t (run x (t+1)).1 (wire x t)

theorem implementation (x : Chain N) (t : ℕ) :
    machine N t ((run x t).1,wire x t) = ((run x (t+1)).1,wire x (t+1)) := rfl

def prefixEq (d : ℕ) (x y : Chain N) := ∀ j : Fin N, j.val<d → x j = y j
variable {x y : Chain N} {i : Fin N}

theorem ahead {d : ℕ} (pre : prefixEq d x y) (t : ℕ) :
    prefixEq d (run x t).1 (run y t).1 := by
  induction t with
  | zero => exact pre
  | succ t ih =>
    intro j hj
    let a := (run x t).1
    let b := (run y t).1
    have p : agree j.val a b := fun k hk => Or.inl (ih k (by omega)).symm
    change a j + kick (wave N t true) a j = b j + kick (wave N t true) b j
    rw [local_kick t p,show a j = b j from ih j hj]

theorem retained (pre : prefixEq i.val x y) (t : ℕ) :
    (run x t).1 i = (run y t).1 i ↔ x i = y i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let a := (run x t).1
    let b := (run y t).1
    have p : agree i.val a b := fun k hk => Or.inl (ahead pre t k hk).symm
    change a i + kick (wave N t true) a i = b i + kick (wave N t true) b i ↔ _
    rw [local_kick t p,add_left_inj]
    exact ih

theorem wire_step (x : Chain N) (t : ℕ) (j : Fin (2*N+1)) :
    wire x (t+1) j = wire x t (j+1) + sensor t (run x (t+1)).1 j := rfl

theorem tap_equal {d : ℕ} (pre : prefixEq d x y) (t : ℕ)
    (j : Fin (2*N+1)) (l : j.val<d) :
    sensor t (run x (t+1)).1 j = sensor t (run y (t+1)).1 j := by
  unfold sensor
  split
  · rw [ahead pre _ _ l]
  · rfl

variable [NeZero N]
private theorem one_val : (1 : Fin (2*N+1)).val = 1 := by
  have h : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  change 1 % (2*N+1) = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem quiet (hx : ready 0 x) (t : ℕ) (j : Fin (2*N+1))
    (h : t ≤ j.val) (b : j.val+t ≤ 2*N) : wire x t j = 0 := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have a : (j+1).val = j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    rw [wire_step,ih _ (by omega) (by omega),zero_add]
    unfold sensor
    split
    · rename_i l
      have z := (ready_at x hx (t+1)).1 ⟨j.val,l⟩ h
      split
      · exact unlit _ z
      · unfold second; unfold neutral at z; split <;> omega
    · rfl

def packet (x : Chain N) (t : ℕ) (j : Fin (2*N+1)) :=
  (wire x t j,wire x (t+1) j)

theorem launch (hx : ready 0 x) (j : Fin (2*N+1)) (e : j.val=i.val) :
    let p := (run x i.val).1 i
    packet x (i.val+1) j = (light (p+1),second (p+1)) := by
  have a : (j+1).val = j.val+1 := by
    rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
  have first : (run x (i.val+1)).1 i = (run x i.val).1 i + 1 := by
    change (run x i.val).1 i + kick (wave N i.val true) (run x i.val).1 i = _
    rw [front_kick _ _ (ready_at x hx _) i le_rfl,ite_eq_left rfl]
  have held : (run x (i.val+1+1)).1 i = (run x (i.val+1)).1 i := by
    have f : (wave N (i.val+1) true).move i = false := by simp [wave]; omega
    exact fixed_site (run x (i.val+1)).1 f
  have l : j.val<N := by omega
  rw [packet,wire_step,wire_step x (i.val+1),
    quiet hx i.val (j+1) (by omega) (by omega),
    quiet hx (i.val+1) (j+1) (by omega) (by omega),zero_add,zero_add]
  have ne : j.val%2 ≠ (i.val+1)%2 := by omega
  simp only [sensor,dite_eq_left l,show (⟨j.val,l⟩ : Fin N)=i from Fin.ext e,
    ite_eq_right ne,ite_eq_left (show j.val%2=i.val%2 by omega),held,first]

theorem arrival (hx : ready 0 x) (hy : ready 0 y) (pre : prefixEq i.val x y)
    (k : ℕ) (j : Fin (2*N+1)) (e : j.val+k=i.val) :
    packet x (i.val+1+k) j = packet y (i.val+1+k) j ↔ x i = y i := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero,launch hx j (i:=i) (by omega),launch hy j (i:=i) (by omega),
      identify _ _ ((ready_at x hx _).1 i le_rfl) ((ready_at y hy _).1 i le_rfl),retained pre]
  | succ k ih =>
    have a : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    let t := i.val+1+k
    rw [← Nat.add_assoc,packet,packet,Prod.mk.injEq,wire_step x t,wire_step y t,
      wire_step x (t+1),wire_step y (t+1),tap_equal pre t j (by omega),
      tap_equal pre (t+1) j (by omega),add_left_inj,add_left_inj,← Prod.mk.injEq]
    exact ih (j+1) (by omega)

def record (x : Chain N) (j : Fin N) := packet x (2*j.val+1) 0

theorem detector (hx : ready 0 x) (hy : ready 0 y) (pre : prefixEq i.val x y) :
    record x i = record y i ↔ x i = y i := by
  rw [record,record,show 2*i.val+1=i.val+1+i.val by omega]
  exact arrival hx hy pre i.val 0 (by simp)

theorem recover (hx : ready 0 x) (hy : ready 0 y) (e : record x = record y) : x=y := by
  have aux (t : ℕ) : prefixEq t x y := by
    induction t with
    | zero => intro j hj; omega
    | succ t ih =>
      intro j hj
      by_cases hit : j.val=t
      · have h : prefixEq j.val x y := by rw [hit]; exact ih
        exact (detector hx hy h).mp (congrFun e j)
      exact ih j (by omega)
  exact funext fun j => aux N j j.isLt

def encode (a : Fin N → Bool × Bool) := record (load (fun j => (a j).1) (fun j => (a j).2))

theorem bijective (N : ℕ) [NeZero N] : Function.Bijective (encode (N:=N)) := by
  have inj : Function.Injective (encode (N:=N)) := by
    intro a b e
    have h := recover (calibrated _ _).1 (calibrated _ _).1 e
    funext j
    have z := congrFun h j
    simp only [load] at z
    revert z
    rcases a j with ⟨u,v⟩
    rcases b j with ⟨w,r⟩
    cases u <;> cases v <;> cases w <;> cases r <;> decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp⟩

omit [NeZero N] in
theorem minimum {k : ℕ} (f : (Fin N → Bool × Bool) → Fin k → Fin 2)
    (h : Function.Injective f) : 2*N ≤ k := by
  have b := Fintype.card_le_of_injective f h
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at b
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  rw [pow_mul]; exact b

-- Comparison class: arbitrary fixed site-specific functions of the full local phase.
def fixedTap (f : Fin N → P → Fin 2) (x : Chain N) (j : Fin (2*N+1)) : Fin 2 :=
  if h : j.val<N then f ⟨j.val,h⟩ (x ⟨j.val,h⟩) else 0

def fixedWire (f : Fin N → P → Fin 2) (x : Chain N) : ℕ → Wire N
  | 0 => 0
  | t+1 => fun j => fixedWire f x t (j+1) + fixedTap f (run x (t+1)).1 j

theorem repeats (f : Fin N → P → Fin 2) (x : Chain N) (t : ℕ) (j : Fin (2*N+1))
    (odd : (j.val+t)%2=1) (lo : N ≤ j.val+t) (hi : j.val+t < 2*N) :
    fixedWire f x (t+1) j = fixedWire f x t j := by
  induction t generalizing j with
  | zero =>
    simp [fixedWire,fixedTap,show ¬j.val<N by omega]
  | succ t ih =>
    have a : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    have held : fixedTap f (run x (t+1+1)).1 j = fixedTap f (run x (t+1)).1 j := by
      unfold fixedTap
      split
      · rename_i l
        have h : (wave N (t+1) true).move ⟨j.val,l⟩ = false := by
          simp [wave]; omega
        exact congrArg (f ⟨j.val,l⟩) (fixed_site (run x (t+1)).1 h)
      · rfl
    change fixedWire f x (t+1) (j+1) + fixedTap f (run x (t+1+1)).1 j = _
    rw [held,ih (j+1) (by omega) (by omega) (by omega)]
    rfl

def fixedRecord (f : Fin N → P → Fin 2) (a : Fin N → Bool × Bool) (i : Fin (2*N)) :=
  fixedWire f (load (fun j => (a j).1) (fun j => (a j).2)) (i.val+1) 0

theorem static_loss (f : Fin N → P → Fin 2) : ¬ Function.Injective (fixedRecord f) := by
  intro inj
  have np : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have bij := (Fintype.bijective_iff_injective_and_card (fixedRecord f)).mpr
    ⟨inj, by
      simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      rw [pow_mul]
      rfl⟩
  let u : Fin (2*N) := ⟨2*N-2,by omega⟩
  let v : Fin (2*N) := ⟨2*N-1,by omega⟩
  obtain ⟨a,e⟩ := bij.2 (fun i => if i=v then 1 else 0)
  have h : fixedRecord f a v = fixedRecord f a u := by
    unfold fixedRecord
    rw [show v.val+1 = u.val+1+1 by simp only [u,v]; omega]
    apply repeats <;> simp only [Fin.val_zero,u] <;> omega
  have ne : u ≠ v := by
    intro eq; have t := congrArg Fin.val eq; simp only [u,v] at t; omega
  rw [e] at h
  simp [ne] at h
end
end DeepThought.SlipDuplex
