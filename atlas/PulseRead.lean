import PhaseSupply
namespace DeepThought.PulseRead
open DeepThought.PhaseSupply DeepThought.BlockMemory

def pulse (D t : ℕ) : Bool := decide (D ∣ t+1)

def advance {q : ℕ} (a : Bool) (y : ZMod q) := if a then y+1 else y

def emit {q : ℕ} [NeZero q] (a : Bool) (y : ZMod q) : Bool :=
  a && decide (advance a y = 0)

def count (D q t : ℕ) : ZMod q := ↑(t/D)

theorem reversible (q : ℕ) (a : Bool) : Function.Bijective (@advance q a) := by
  cases a
  · exact Function.bijective_id
  · exact (Equiv.addRight (1 : ZMod q)).bijective

theorem update (D q t : ℕ) :
    count D q (t+1) = advance (pulse D t) (count D q t) := by
  by_cases h : D ∣ t+1 <;> simp [count,advance,pulse,Nat.succ_div,h]

theorem output (D q t : ℕ) [NeZero q] (hd : 0 < D) :
    emit (pulse D t) (count D q t) = pulse (q*D) t := by
  unfold emit
  rw [← update D q t]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,pulse,decide_eq_true_eq,count,ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨e,⟨k,h⟩⟩
    exact ⟨k,by rw [mul_comm q D,mul_assoc,← h,Nat.mul_div_cancel' e]⟩
  · rintro ⟨k,h⟩
    rw [h,mul_comm q D,mul_assoc,Nat.mul_div_cancel_left _ hd]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem supply (S : Set ℕ) (D : ℕ) (mem : D ∈ S) (hd : 0 < D) :
    Supplied S (pulse D) := by
  refine fun _ => ⟨D,mem,hd,fun a h _ => ?_⟩
  simp [pulse,add_assoc,Nat.dvd_add_right (dvd_mul_left D a)]

def Window {B : Type*} (r : ℕ → B) (m d w : ℕ) :=
  ∀ i ≥ d, ∀ j ≥ d, (∀ h < w, r (i+h) = r (j+h)) → i ≡ j [MOD m]

theorem locate (L i j w : ℕ) (hl : 0 < L)
    (eq : ∀ h < w, pulse L (i+h) = pulse L (j+h)) (late : L-w ≤ i%L) : i ≡ j [MOD L] := by
  have hit (x y : ℕ) (e : ∀ h < w, pulse L (x+h) = pulse L (y+h))
      (pos : L-w ≤ x%L) : x ≡ y [MOD L] := by
    let h := L-1-x%L
    have small := Nat.mod_lt x hl
    have hx : L ∣ x+(h+1) := by
      refine ⟨x/L+1,?_⟩
      rw [mul_add,mul_one]
      have := Nat.mod_add_div x L
      unfold h
      omega
    have hy := e h (by unfold h; omega)
    simp only [pulse,add_assoc,hx,decide_true,Bool.true_eq,decide_eq_true_eq] at hy
    exact Nat.ModEq.add_right_cancel' (h+1)
      ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
  exact hit i j eq late

theorem decode (L i j : ℕ) (hl : 0 < L)
    (eq : ∀ h < L-1, pulse L (i+h) = pulse L (j+h)) : i ≡ j [MOD L] := by
  by_cases a : 0 < i%L
  · exact locate L i j _ hl eq (by omega)
  by_cases b : 0 < j%L
  · exact (locate L j i (L-1) hl (fun h l => (eq h l).symm) (by omega)).symm
  unfold Nat.ModEq
  omega

theorem attain (m D d : ℕ) (hm : 0 < m) (hd : 0 < D) :
    ∃ (Y : Type) (_ : Fintype Y) (s : ℕ → Y) (f : Bool → Y → Y)
      (read : Bool → Y → Bool),
      Fintype.card Y = cycles m D ∧ (∀ a, Function.Bijective (f a)) ∧
      (∀ i, s (i+1) = f (pulse D i) (s i)) ∧
      Window (fun i => read (pulse D i) (s i)) m d (m.lcm D - 1) := by
  have pos : 0 < cycles m D * D := by rw [multiple hd]; exact Nat.lcm_pos hm hd
  let _ : NeZero (cycles m D) := ⟨(Nat.pos_of_mul_pos_right pos).ne'⟩
  refine ⟨ZMod (cycles m D),inferInstance,count D (cycles m D),advance,emit,
    ZMod.card _,reversible _,fun i => update _ _ i,?_⟩
  intro i _ j _ eq
  apply Nat.ModEq.of_dvd (Nat.dvd_lcm_left m D)
  apply decode _ _ _ (Nat.lcm_pos hm hd)
  intro h l
  simpa only [output D _ _ hd,multiple hd] using eq h l

theorem silence (a r D : ℕ) (lt : r+1 < D) : pulse D (a*D+r) = false := by
  have n : ¬ D ∣ r+1 := Nat.not_dvd_of_pos_of_lt (by omega) lt
  simp [pulse,add_assoc,Nat.dvd_add_right (dvd_mul_left D a),n]

theorem price {Y B : Type*} [Fintype Y] (s : ℕ → Y) (f : Bool → Y → Y)
    (read : Bool → Y → B) (m D d w : ℕ) (hd : 0 < D)
    (step : ∀ i, s (i+1) = f (pulse D i) (s i))
    (dec : Window (fun i => read (pulse D i) (s i)) m d w) :
    min (m.gcd D) (D-w) * cycles m D ≤ Fintype.card Y := by
  let X := Fin (min (m.gcd D) (D-w)) × Fin (cycles m D)
  let t (x : X) := (d+x.2.val)*D+x.1.val
  have late (x : X) : d ≤ t x := by
    have := Nat.le_mul_of_pos_right (d+x.2.val) hd
    unfold t
    omega
  have quiet (x : X) (h : ℕ) (l : h < w) : pulse D (t x+h) = false := by
    unfold t
    rw [Nat.add_assoc]
    apply silence
    have := x.1.isLt
    omega
  have residue (x : X) : t x ≡ x.1.val [MOD m.gcd D] := by
    have v := Nat.ModEq.add_right x.1.val (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m D) (d+x.2.val)))
    simpa only [zero_add] using v
  have inj : Function.Injective (fun x => s (t x)) := by
    intro x y e
    have same (h : ℕ) (l : h ≤ w) : s (t x+h) = s (t y+h) := by
      induction h with
      | zero => exact e
      | succ h ih =>
        rw [← Nat.add_assoc,← Nat.add_assoc (t y),step,step,quiet x h l,quiet y h l,ih (by omega)]
    have eq := dec _ (late x) _ (late y) (fun h l => by
      dsimp only
      rw [quiet x h l,quiet y h l,same h l.le])
    have z := (residue x).symm.trans ((eq.of_dvd (Nat.gcd_dvd_left m D)).trans (residue y))
    have first : x.1.val = y.1.val := by
      have a := lt_of_lt_of_le x.1.isLt (min_le_left _ _)
      have b := lt_of_lt_of_le y.1.isLt (min_le_left _ _)
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using z
    refine Prod.ext (Fin.ext first) (apart (i := d*D+y.1.val) hd _ _ ?_)
    unfold t at eq
    rw [first,add_mul,add_mul d y.2.val] at eq
    simpa only [add_assoc,add_left_comm,add_comm] using eq
  simpa [X] using Fintype.card_le_of_injective _ inj

def Fits (m D d w r : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (s : ℕ → Y) (f : Bool → Y → Y),
    Fintype.card Y = r ∧ (∀ a, Function.Bijective (f a)) ∧
    (∀ i, s (i+1) = f (pulse D i) (s i)) ∧
    Window (fun i => (pulse D i,s i)) m d w

theorem fast (m D d w : ℕ) (hm : 0 < m) (hd : 0 < D) (hw : 0 < w) :
    Fits m D d w (max 1 (D-w) * cycles m D) := by
  let H := max 1 (D-w)
  let Q := cycles m D
  have pos : 0 < Q * D := by unfold Q; rw [multiple hd]; exact Nat.lcm_pos hm hd
  let _ : NeZero Q := ⟨(Nat.pos_of_mul_pos_right pos).ne'⟩
  let _ : NeZero H := ⟨by unfold H; omega⟩
  let Y := ZMod H × ZMod Q
  let s : ℕ → Y := fun i => (↑(i%D),count D Q i)
  let delta : Bool → Y := fun a => if a then (1-(D : ZMod H),1) else (1,0)
  refine ⟨Y,inferInstance,s,fun a y => y+delta a,by simp [Y,ZMod.card,H,Q],
    fun a => (Equiv.addRight (delta a)).bijective,?_,?_⟩
  · intro i
    apply Prod.ext
    · have r (x : ℕ) : (↑(x%D) : ZMod H) = x - (D : ZMod H) * ↑(x/D) := by
        apply eq_sub_iff_add_eq.mpr
        rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
      change (↑((i+1)%D) : ZMod H) = ↑(i%D) + (delta (pulse D i)).1
      rw [r,r]
      by_cases e : D ∣ i+1 <;> simp [delta,pulse,Nat.succ_div,e] <;> ring
    · change count D Q (i+1) = count D Q i + (delta (pulse D i)).2
      rw [update]
      cases pulse D i <;> simp [advance,delta]
  intro i _ j _ eq
  have a : s i = s j := congrArg Prod.snd (eq 0 hw)
  have e (h) (l : h < w) : pulse D (i+h) = pulse D (j+h) := congrArg Prod.fst (eq h l)
  have r : i%D = j%D := by
    by_cases b : D-w ≤ i%D
    · exact locate D i j w hd e b
    by_cases c : D-w ≤ j%D
    · exact (locate D j i w hd (fun h l => (e h l).symm) c).symm
    have v := (ZMod.natCast_eq_natCast_iff (i%D) (j%D) H).mp (congrArg Prod.fst a)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show i%D < H by unfold H; omega),
      Nat.mod_eq_of_lt (show j%D < H by unfold H; omega)] using v
  have z := (ZMod.natCast_eq_natCast_iff (i/D) (j/D) Q).mp (congrArg Prod.snd a)
  have y : i%D + D*(i/D) ≡ j%D + D*(j/D) [MOD Q*D] := by
    rw [r,mul_comm Q D]
    exact Nat.ModEq.add_left _ (z.mul_left' D)
  rw [Nat.mod_add_div,Nat.mod_add_div] at y
  apply y.of_dvd
  unfold Q
  rw [multiple hd]
  exact Nat.dvd_lcm_left _ _

def cost (m D w : ℕ) := min (m.gcd D) (max 1 (D-w)) * cycles m D

theorem lower {Y B : Type*} [Fintype Y] (s : ℕ → Y) (f : Bool → Y → Y)
    (read : Bool → Y → B) (m D d w : ℕ) (hm : 0 < m) (hd : 0 < D)
    (step : ∀ i, s (i+1) = f (pulse D i) (s i))
    (dec : Window (fun i => read (pulse D i) (s i)) m d w) :
    cost m D w ≤ Fintype.card Y := by
  unfold cost
  by_cases l : 1 ≤ D-w
  · rw [max_eq_right l]
    exact price s f read m D d w hd step dec
  have a : Adaptive (fun i => read (pulse D i) (s i)) m d := by
    intro i di
    exact ⟨w,fun j dj e => dec i di j dj (fun h b => e h b.le)⟩
  obtain ⟨v,hv,_,bound⟩ := necessaryGrid _ s f read step {D}
    (supply _ D (Set.mem_singleton D) hd) m d hm a
  have h : v = D := hv
  subst v
  rw [max_eq_left (by omega : D-w ≤ 1),min_eq_right (Nat.gcd_pos_of_pos_left D hm),one_mul]
  exact bound

theorem optimal (m D d w : ℕ) (hm : 0 < m) (hd : 0 < D) (hw : 0 < w) :
    Fits m D d w (cost m D w) := by
  unfold cost
  by_cases h : max 1 (D-w) ≤ m.gcd D
  · rw [min_eq_right h]
    exact fast m D d w hm hd hw
  rw [min_eq_left (le_of_not_ge h),cycles,Nat.mul_div_cancel' (Nat.gcd_dvd_left m D)]
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨ZMod m,inferInstance,fun i => i,fun _ y => y+1,ZMod.card _,
    fun _ => (Equiv.addRight (1 : ZMod m)).bijective,fun i => by simp,?_⟩
  intro i _ j _ eq
  exact (ZMod.natCast_eq_natCast_iff i j m).mp (congrArg Prod.snd (eq 0 hw))

end DeepThought.PulseRead
