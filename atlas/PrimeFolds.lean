import FiniteRigidity
namespace DeepThought.PrimeFolds
open DeepThought.AutoMirror Function
noncomputable section
variable {Y : Type*} {m p N : ℕ}

/-- The readout predicts its own next state with no fresh input. -/
def Exact (r : ℕ → Y) (a : ℕ) := ∀ i j, r i = r j ↔ Nat.ModEq a i j

def Between (r : ℕ → Y) (m N : ℕ) :=
  (∃ f : Y → Y, ∀ i, r (i+1) = f (r i)) ∧
  (∀ i j, Nat.ModEq N i j → r i = r j) ∧
  (∀ i j, r i = r j → Nat.ModEq m i j)

theorem classify (r : ℕ → Y) (pos : 0 < N) (h : Between r m N) :
    ∃ a, m ∣ a ∧ a ∣ N ∧ Exact r a := by
  obtain ⟨⟨f,step⟩,fine,coarse⟩ := h
  let a := minimalPeriod f (r 0)
  have walk (i t : ℕ) : r (i+t) = f^[t] (r i) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [← Nat.add_assoc,step,ih,iterate_succ_apply']
  have same (i j t : ℕ) (e : r i = r j) : r (i+t) = r (j+t) := by
    rw [walk,walk,e]
  have ret (t : ℕ) : r 0 = r t ↔ a ∣ t := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    change _ ↔ f^[t] (r 0) = r 0
    rw [← walk,zero_add,eq_comm]
  have div : a ∣ N := (ret N).mp (fine 0 N (by simp [Nat.ModEq]))
  have low := coarse 0 a ((ret a).mpr (dvd_refl a))
  rw [Nat.modEq_iff_dvd' (Nat.zero_le a),Nat.sub_zero] at low
  refine ⟨a,low,div,?_⟩
  have forward (i j : ℕ) (le : i ≤ j) : r i = r j ↔ Nat.ModEq a i j := by
    rw [Nat.modEq_iff_dvd' le,← ret]
    constructor
    · intro e
      have b : i ≤ i*N := Nat.le_mul_of_pos_right i pos
      have pad := same i j (i*N-i) e
      rw [Nat.add_sub_of_le b,show j+(i*N-i) = j-i+i*N by omega] at pad
      have wrap (u : ℕ) : r (u+i*N) = r u := fine _ _ (by simp [Nat.ModEq])
      rw [wrap,show r (i*N) = r 0 by simpa using wrap 0] at pad
      exact pad
    · intro e
      simpa only [zero_add,Nat.sub_add_cancel le] using same _ _ i e
  intro i j
  rcases le_total i j with l|l
  · exact forward i j l
  · rw [eq_comm,Nat.ModEq.comm]; exact forward j i l

theorem prime_layer (hm : 0 < m) (pr : Nat.Prime p) (r : ℕ → Y)
    (h : Between r m (m*p)) : Exact r m ∨ Exact r (m*p) := by
  obtain ⟨a,⟨q,e⟩,div,label⟩ := classify r (Nat.mul_pos hm pr.pos) h
  subst a
  rcases (Nat.prime_def.mp pr).2 q (Nat.dvd_of_mul_dvd_mul_left hm div) with eq|eq
  · left; simpa [eq] using label
  · right; simpa [eq] using label

theorem indivisible (hm : 0 < m) (hp : 2 ≤ p) :
    Nat.Prime p ↔ ∀ r : ℕ → ℕ, Between r m (m*p) → Exact r m ∨ Exact r (m*p) := by
  constructor
  · exact fun pr r h => prime_layer hm pr r h
  · intro all
    refine Nat.prime_def.mpr ⟨hp,fun q div => ?_⟩
    let a := m*q
    have small : m ∣ a := Nat.dvd_mul_right _ _
    have large : a ∣ m*p := Nat.mul_dvd_mul_left m div
    have h : Between (fun i => i%a) m (m*p) := by
      refine ⟨⟨fun x => (x+1)%a,fun i => ?_⟩,fun _ _ e => e.of_dvd large,
        fun _ _ e => Nat.ModEq.of_dvd small e⟩
      simp [Nat.add_mod]
    have unique (u : ℕ) (e : Exact (fun i => i%a) u) : a = u := by
      have t (v : ℕ) : a ∣ v ↔ u ∣ v := by
        have z : Nat.ModEq a 0 v ↔ Nat.ModEq u 0 v := e 0 v
        simpa only [Nat.modEq_iff_dvd' (Nat.zero_le v),Nat.sub_zero] using z
      exact Nat.dvd_antisymm ((t u).mpr (dvd_refl _)) ((t a).mp (dvd_refl _))
    rcases all _ h with l|l
    · left; exact Nat.eq_of_mul_eq_mul_left hm (by simpa [a] using unique _ l)
    · right; exact Nat.eq_of_mul_eq_mul_left hm (unique _ l)

theorem combined (a b : ℕ) :
    Exact (fun i => (i%a,i%b)) (Nat.lcm a b) := by
  have f (i j : ℕ) (h : i ≤ j) :
      Nat.ModEq a i j ∧ Nat.ModEq b i j ↔ Nat.ModEq (Nat.lcm a b) i j := by
    simp only [Nat.modEq_iff_dvd' h,Nat.lcm_dvd_iff]
  intro i j
  rw [Prod.mk.injEq]
  change Nat.ModEq a i j ∧ Nat.ModEq b i j ↔ _
  rcases le_total i j with l|l
  · exact f _ _ l
  · rw [Nat.ModEq.comm (n := a),Nat.ModEq.comm (n := b),Nat.ModEq.comm (n := Nat.lcm a b)]
    exact f _ _ l

theorem trade (a b : ℕ) : Nat.gcd a b * Nat.lcm a b = a*b := Nat.gcd_mul_lcm a b

variable {C : Type*} (s : ZMod N → C)
def Axis := ∃ a, ∀ i, s (a-i) = s i
def Realizes (d : Controller Y C) (z : ZMod N → Y) :=
  Injective z ∧ (∀ i, tick d (z i) = z (i+1)) ∧ ∀ i, d.emit (z i) = s i

def folded (a : ZMod N) (h : ∀ i, s (a-i) = s i) : Controller (ZMod N) C where
  emit := s
  K i := a-i
  J i := a+1-i
  j i := by change a+1-(a+1-i) = i; ring
  k i := by change a-(a-i) = i; ring
  same := h

theorem single (a : ZMod N) (h : ∀ i, s (a-i) = s i) :
    Realizes s (folded s a h) id := by
  refine ⟨injective_id,fun i => ?_,fun _ => rfl⟩
  change a+1-(a-i) = i+1
  abel

def paired : Controller (Bool × ZMod N) C where
  emit z := s z.2
  K z := (!z.1,z.2)
  J z := (!z.1,if z.1 then z.2+1 else z.2-1)
  j := by rintro ⟨(_|_),i⟩ <;> simp
  k := by rintro ⟨b,i⟩; simp
  same _ := rfl

theorem double_cycle : Realizes s (paired s) (fun i => (false,i)) :=
  ⟨fun _ _ h => congrArg Prod.snd h,fun _ => rfl,fun _ => rfl⟩

variable [NeZero N] (d : Controller Y C) (z : ZMod N → Y)
theorem intersection (h : Realizes s d z) (i j : ZMod N) (e : d.K (z i) = z j) :
    Axis s := by
  have path (t : ℕ) : d.K (z (i+t)) = z (j-t) := by
    induction t with
    | zero => simpa using e
    | succ t ih =>
      rw [Nat.cast_succ,← add_assoc,← h.2.1]
      have b := h.2.1 (j-((t : ZMod N)+1))
      rw [show j-((t : ZMod N)+1)+1 = j-t by abel,← ih] at b
      apply (d.j.injective.comp d.k.injective)
      change tick d _ = tick d _
      rw [b]
      simp only [tick,comp_apply,d.k _,d.j _]
  refine ⟨j+i,fun u => ?_⟩
  have a := path (u-i).val
  rw [ZMod.natCast_zmod_val,show i+(u-i) = u by abel,
      show j-(u-i) = j+i-u by abel] at a
  rw [← h.2.2,← a,d.same,h.2.2]

theorem direction_cost [Fintype Y] (h : Realizes s d z) (no : ¬ Axis s) :
    2*N ≤ Fintype.card Y := by
  let f : Bool × ZMod N → Y := fun x => if x.1 then d.K (z x.2) else z x.2
  have inj : Injective f := by
    rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ e
    · exact Prod.ext rfl (h.1 e)
    · exact (no (intersection s d z h j i e.symm)).elim
    · exact (no (intersection s d z h i j e)).elim
    · exact Prod.ext rfl (h.1 (d.k.injective e))
  simpa only [Fintype.card_prod,Fintype.card_bool,ZMod.card] using
    Fintype.card_le_of_injective f inj

omit [NeZero N] in
theorem repeated_axis [NeZero m] (v : ZMod m → C) (h : m ∣ N) :
    Axis (v ∘ (ZMod.castHom h (ZMod m) : ZMod N →+* ZMod m)) ↔ Axis v := by
  let f := (ZMod.castHom h (ZMod m) : ZMod N →+* ZMod m)
  have onto : Surjective f := by
    intro i
    exact ⟨(i.val : ZMod N),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  change Axis (v ∘ f) ↔ Axis v
  constructor
  · rintro ⟨a,e⟩
    refine ⟨f a,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := onto i
    simpa only [comp_apply,map_sub] using e j
  · rintro ⟨a,e⟩
    obtain ⟨j,rfl⟩ := onto a
    exact ⟨j,fun i => by simp only [comp_apply,map_sub,e]⟩

omit [NeZero N] in
theorem prime_gain (a : ℕ) (pr : Nat.Prime p) :
    Nat.lcm a p = if p ∣ a then a else a*p := by
  split
  · rename_i h
    exact Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl _) h) (Nat.dvd_lcm_left _ _)
  · rename_i h
    have cop := (pr.coprime_iff_not_dvd.mpr h).symm
    simpa only [cop.gcd_eq_one,one_mul] using Nat.gcd_mul_lcm a p

end
end DeepThought.PrimeFolds
