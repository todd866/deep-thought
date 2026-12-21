import SlipDuplex
namespace DeepThought.SlipCapacity
open SlipRotor SlipCoupled SlipCascade SlipParity
open SlipReturn (run ready_at)
open SlipDuplex (fixedWire fixedTap prefixEq ahead repeats)
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev Sensor (N : ℕ) := Fin N → P → Fin 2
abbrev Raw (N : ℕ) := Fin (2*N) → Fin 2
abbrev Kept (N : ℕ) := (Fin N → Fin 2) × (Fin (N/2) → Fin 2)
def logBits (f : Sensor N) (x : Chain N) : Raw N :=
  fun j => fixedWire f x (j.val+1) 0
def pack (r : Raw N) : Kept N :=
  (fun i => r ⟨2*i.val,by omega⟩,fun i => r ⟨2*i.val+1,by omega⟩)

theorem lossless (f : Sensor N) (x y : Chain N)
    (e : pack (logBits f x) = pack (logBits f y)) : logBits f x = logBits f y := by
  have ev (i : Fin N) : logBits f x ⟨2*i.val,by omega⟩ = logBits f y ⟨2*i.val,by omega⟩ :=
    congrFun (congrArg Prod.fst e) i
  funext j
  let i : Fin N := ⟨j.val/2,by omega⟩
  by_cases h : j.val%2=0
  · rw [show j=⟨2*i.val,by omega⟩ from Fin.ext (by simp only [i]; omega)]
    exact ev i
  by_cases b : j.val<N
  · let k : Fin (N/2) := ⟨j.val/2,by omega⟩
    rw [show j=⟨2*k.val+1,by omega⟩ from Fin.ext (by simp only [k]; omega)]
    exact congrFun (congrArg Prod.snd e) k
  have r (z : Chain N) : logBits f z j = logBits f z ⟨2*i.val,by omega⟩ := by
    change fixedWire f z (j.val+1) 0 = fixedWire f z (2*i.val+1) 0
    rw [show 2*i.val+1=j.val by simp only [i]; omega]
    apply repeats <;> simp only [Fin.val_zero] <;> omega
  rw [r x,r y]; exact ev i

omit [NeZero N] in
theorem kept_size (N : ℕ) : Fintype.card (Kept N) = 2^(N+N/2) := by
  simp [Kept,pow_add]

theorem upper (f : Sensor N) :
    Fintype.card (Set.range (logBits f)) ≤ 2^(N+N/2) := by
  rw [← kept_size]
  apply Fintype.card_le_of_injective (fun z : Set.range (logBits f) => pack z.val)
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
  exact Subtype.ext (lossless f x y e)

private theorem one_val : (1 : Fin (2*N+1)).val = 1 := by
  have h : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  change 1 % (2*N+1) = 1
  exact Nat.mod_eq_of_lt (by omega)

-- At odd sites the extra bit enters the moving wire on its first update.
theorem difference (f : Sensor N) (x : Chain N) (t : ℕ) (j : Fin (2*N+1))
    (odd : (j.val+t)%2=1) (lo : j.val+t<N) :
    fixedWire f x (t+1) j = fixedWire f x t j + f ⟨j.val+t,lo⟩ (x ⟨j.val+t,lo⟩) := by
  induction t generalizing j with
  | zero =>
    have l : j.val<N := by omega
    have h : (wave N 0 true).move ⟨j.val,l⟩ = false := by simp [wave]; omega
    have held : (run x 1).1 ⟨j.val,l⟩ = x ⟨j.val,l⟩ := fixed_site x h
    simp only [fixedWire,fixedTap,dite_eq_left l,held,Nat.add_zero,Pi.zero_apply]
  | succ t ih =>
    have a : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    have held : fixedTap f (run x (t+1+1)).1 j = fixedTap f (run x (t+1)).1 j := by
      unfold fixedTap
      split
      · rename_i l
        have h : (wave N (t+1) true).move ⟨j.val,l⟩ = false := by simp [wave]; omega
        exact congrArg (f ⟨j.val,l⟩) (fixed_site (run x (t+1)).1 h)
      · rfl
    change fixedWire f x (t+1) (j+1) + fixedTap f (run x (t+1+1)).1 j = _
    rw [held,ih (j+1) (by omega) (by omega),add_right_comm]
    rw [show (⟨(j+1).val+t,by omega⟩ : Fin N) = ⟨j.val+(t+1),lo⟩ from Fin.ext (by simp; omega)]
    rfl

def best (N : ℕ) : Sensor N := fun _ p => if height p=5 then 1 else light p

variable {x y : Chain N}

omit [NeZero N] in
theorem half_turn (p q : P) (e : height p = height q) :
    height (p+7) = height (q+7) := by
  by_cases h : p=q
  · rw [h]
  exact (SlipDelay.collision h e).mpr (by unfold SlipDelay.blind; decide)

omit [NeZero N] in
theorem before (hx : ready 0 x) (hy : ready 0 y) (e : obs x = obs y)
    (t : ℕ) (i : Fin N) (h : t ≤ i.val) :
    height ((run x t).1 i) = height ((run y t).1 i) := by
  induction t with
  | zero => exact congrFun e i
  | succ t ih =>
    let a := (run x t).1
    let b := (run y t).1
    change height (a i + kick (wave N t true) a i) = height (b i + kick (wave N t true) b i)
    rw [front_kick _ _ (ready_at x hx t) i (by omega),
        front_kick _ _ (ready_at y hy t) i (by omega),ite_eq_right (by omega : t≠i.val)]
    split
    · exact half_turn _ _ (ih (by omega))
    · rw [add_zero,add_zero]; exact ih (by omega)

theorem pending (hx : ready 0 x) (hy : ready 0 y) (e : obs x = obs y)
    (t : ℕ) (j : Fin (2*N+1)) (l : t ≤ j.val) (b : j.val+t ≤ 2*N) :
    fixedWire (best N) x t j = fixedWire (best N) y t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have a : (j+1).val=j.val+1 := by
      rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
    change fixedWire (best N) x t (j+1) + fixedTap (best N) (run x (t+1)).1 j =
      fixedWire (best N) y t (j+1) + fixedTap (best N) (run y (t+1)).1 j
    rw [ih _ (by omega) (by omega)]
    unfold fixedTap
    split
    · rename_i hj
      simp only [best,light,before hx hy e _ ⟨j.val,hj⟩ l]
    · rfl

theorem relay (hx : ready 0 x) (hy : ready 0 y) (e : obs x = obs y)
    {i : Fin N} (pre : prefixEq i.val x y)
    (k : ℕ) (j : Fin (2*N+1)) (eq : j.val+k=i.val) :
    fixedWire (best N) x (i.val+1+k) j = fixedWire (best N) y (i.val+1+k) j ↔
      same (x i) (y i) := by
  have a : (j+1).val=j.val+1 := by
    rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]
  induction k generalizing j with
  | zero =>
    have hit (z : Chain N) (hz : ready 0 z) :
        fixedTap (best N) (run z (i.val+1)).1 j = light ((run z (i.val+1)).1 i) := by
      have h := (ready_at z hz (i.val+1)).2 i rfl
      unfold neutral at h
      have ne : height ((run z (i.val+1)).1 i) ≠ 5 := by omega
      have hj : j.val<N := by omega
      simp only [fixedTap,dite_eq_left hj,show (⟨j.val,hj⟩ : Fin N)=i from Fin.ext (by omega),
        best,ite_eq_right ne]
    change fixedWire (best N) x i.val (j+1) + fixedTap (best N) (run x (i.val+1)).1 j =
      fixedWire (best N) y i.val (j+1) + fixedTap (best N) (run y (i.val+1)).1 j ↔ _
    rw [pending hx hy e _ _ (by omega) (by omega),hit x hx,hit y hy,add_right_inj]
    exact SlipReturn.first_flash hx hy (fun u hu => Or.inl (pre u hu).symm)
  | succ k ih =>
    let t := i.val+1+k
    have h : fixedTap (best N) (run x (t+1)).1 j = fixedTap (best N) (run y (t+1)).1 j := by
      unfold fixedTap
      split
      · rename_i hj
        rw [ahead pre _ ⟨j.val,hj⟩ (by simp; omega)]
      · rfl
    change fixedWire (best N) x t (j+1) + fixedTap (best N) (run x (t+1)).1 j =
      fixedWire (best N) y t (j+1) + fixedTap (best N) (run y (t+1)).1 j ↔ _
    rw [h,add_left_inj]
    apply ih <;> try omega
    rw [Fin.val_add,one_val,Nat.mod_eq_of_lt (by omega)]

theorem odd_level (u v b c : Fin N → Bool)
    (e : logBits (best N) (load u b) = logBits (best N) (load v c))
    (i : Fin N) (odd : i.val%2=1) : u i = v i := by
  have formula (a z : Fin N → Bool) :
      fixedWire (best N) (load a z) (i.val+1) 0 =
      fixedWire (best N) (load a z) i.val 0 + (if a i then 1 else 0) := by
    rw [difference _ _ _ 0 (by simpa using odd) (by simp)]
    have h : (⟨(0 : Fin (2*N+1)).val+i.val,by simp⟩ : Fin N)=i := Fin.ext (by simp)
    rw [h]
    have l := (calibrated a z).1.1 i (Nat.zero_le _)
    rw [best,unlit _ l,(calibrated a z).2 i]
    cases a i <;> simp
  have now := congrFun e ⟨i.val,by omega⟩
  have prev := congrFun e ⟨i.val-1,by omega⟩
  simp only [logBits,show i.val-1+1=i.val by omega] at prev now
  rw [formula,formula,prev,add_right_inj] at now
  revert now
  cases u i <;> cases v i <;> decide

theorem read_branches (u b c : Fin N → Bool)
    (e : logBits (best N) (load u b) = logBits (best N) (load u c)) : b=c := by
  have hx := (calibrated u b).1
  have hy := (calibrated u c).1
  have he : obs (load u b) = obs (load u c) := by
    funext i
    exact ((calibrated u b).2 i).trans ((calibrated u c).2 i).symm
  have aux (d : ℕ) : ∀ i : Fin N, i.val<d → b i=c i := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      by_cases eq : i.val=d
      · have pre : prefixEq i.val (load u b) (load u c) := by
          intro j hj
          simp only [load,ih j (by omega)]
        have pair := relay hx hy he pre i.val 0 (by simp)
        rw [show i.val+1+i.val=2*i.val+1 by omega] at pair
        have h := pair.mp (congrFun e ⟨2*i.val,by omega⟩)
        unfold same load at h
        revert h
        cases u i <;> cases b i <;> cases c i <;> decide
      exact ih i (by omega)
  exact funext fun i => aux N i i.isLt

abbrev Message (N : ℕ) := (Fin N → Bool) × (Fin (N/2) → Bool)
def weave (u : Fin N → Bool) (z : Fin (N/2) → Bool) (i : Fin N) :=
  if h : i.val%2=1 then z ⟨i.val/2,by omega⟩ else u i
def prepared (u : Fin N → Bool) (a : Message N) := load (weave u a.2) a.1
def code (u : Fin N → Bool) (a : Message N) := pack (logBits (best N) (prepared u a))

theorem optimal (u : Fin N → Bool) : Function.Bijective (code u) := by
  have inj : Function.Injective (code u) := by
    rintro ⟨b,x⟩ ⟨c,y⟩ e
    have l := lossless (best N) (load (weave u x) b) (load (weave u y) c) e
    have z : x=y := by
      funext j
      let i : Fin N := ⟨2*j.val+1,by omega⟩
      have o : i.val%2=1 := by simp only [i]; omega
      have h := odd_level _ _ _ _ l i o
      simp only [weave,dite_eq_left o] at h
      rw [show (⟨i.val/2,by simp only [i]; omega⟩ : Fin (N/2))=j from
        Fin.ext (by simp only [i]; omega)] at h
      exact h
    subst y
    rw [read_branches _ _ _ l]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [Message,Kept]⟩

theorem attained (N : ℕ) [NeZero N] :
    Fintype.card (Set.range (logBits (best N))) = 2^(N+N/2) := by
  apply le_antisymm (upper _)
  rw [← kept_size]
  let g : Set.range (logBits (best N)) → Kept N := fun z => pack z.val
  apply Fintype.card_le_of_surjective g
  intro z
  obtain ⟨a,h⟩ := (optimal (fun _ : Fin N => false)).2 z
  exact ⟨⟨_,prepared (fun _ => false) a,rfl⟩,h⟩
end
end DeepThought.SlipCapacity
