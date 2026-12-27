import Mathlib

/-! How much memory for one divisibility lamp over many independent planes?
The walker returns home in the integer lattice. Only area is read modulo m.
Finite character orthogonality works even when m is composite. -/
namespace DeepThought.AreaPlanes
open Function Finset
open scoped Classical
noncomputable section

abbrev Vec (I : Type) (m : ℕ) := I → ZMod m
abbrev Space (I : Type) (m : ℕ) := Vec I m × Vec I m
abbrev Grid (I : Type) := (I → ℤ) × (I → ℤ)

variable {I : Type} [Fintype I] {m : ℕ}

def pairing (x y : Vec I m) : ZMod m := ∑ i, x i * y i

def skew (u v : Space I m) := pairing u.1 v.2 - pairing v.1 u.2

theorem left_add (u v w : Space I m) : skew (u+v) w = skew u w + skew v w := by
  simp [skew,pairing,add_mul,mul_add,sum_add_distrib]
  ring

theorem right_add (u v w : Space I m) : skew u (v+w) = skew u v + skew u w := by
  simp [skew,pairing,add_mul,mul_add,sum_add_distrib]
  ring

theorem separates (u : Space I m) : (∀ v, skew u v = 0) ↔ u = 0 := by
  constructor
  · intro e
    apply Prod.ext
    · funext i
      simpa [skew,pairing,mul_ite] using e (0,fun j => if j=i then 1 else 0)
    · funext i
      simpa [skew,pairing,ite_mul] using e (fun j => if j=i then 1 else 0,0)
  · rintro rfl v
    simp [skew,pairing]

section Counting
variable [NeZero m]
local notation "χ" => ZMod.stdAddChar (N:=m)

theorem character_sum {G : Type} [AddCommGroup G] [Fintype G] (f : G → ZMod m)
    (add : ∀ x y, f (x+y) = f x + f y) :
    ∑ x, χ (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℂ) else 0 := by
  split
  · next h => simp [h,AddChar.map_zero_eq_one]
  · next h =>
      obtain ⟨a,ha⟩ := not_forall.mp h
      let S := ∑ t, χ (f t)
      have e : S * χ (f a) = S := by
        simpa [S,add,AddChar.map_add_eq_mul,sum_mul] using
          Equiv.sum_comp (Equiv.addRight a) (fun t => χ (f t))
      have ne : χ (f a) ≠ 1 :=
        fun k => ha (ZMod.injective_stdAddChar (k.trans (AddChar.map_zero_eq_one χ).symm))
      exact (mul_eq_zero.mp (show S * (χ (f a) - 1) = 0 by
        rw [mul_sub,mul_one,e,sub_self])).resolve_right (sub_ne_zero.mpr ne)

-- Sum the same characters in two orders. Only the zero vector pairs
-- trivially with the entire space, even over a ring with zero divisors.
theorem orthogonal_count (H : AddSubgroup (Space I m)) :
    (univ.filter (fun v => ∀ u : H, skew u.val v = 0)).card * Fintype.card H =
      Fintype.card (Space I m) := by
  have eq : (∑ v, ∑ u : H, χ (skew u.val v)) = (Fintype.card (Space I m) : ℂ) := by
    rw [sum_comm]
    have one (u : H) : ∑ v, χ (skew u.val v) =
        if u = 0 then (Fintype.card (Space I m) : ℂ) else 0 := by
      rw [character_sum (skew u.val) (right_add u.val)]
      simp only [separates]
      simp
    simp [one]
  have inner (v : Space I m) : ∑ u : H, χ (skew u.val v) =
      if ∀ u : H, skew u.val v = 0 then (Fintype.card H : ℂ) else 0 :=
    character_sum (fun u : H => skew u.val v) (fun x y => left_add x.val y.val v)
  simp only [inner,← sum_filter,sum_const,nsmul_eq_mul] at eq
  exact_mod_cast eq

theorem quotient_bound (H : AddSubgroup (Space I m))
    (iso : ∀ u v : H, skew u.val v.val = 0) :
    m ^ Fintype.card I ≤ Fintype.card (Space I m ⧸ H) := by
  let K := univ.filter (fun v => ∀ u : H, skew u.val v = 0)
  have sub : Fintype.card H ≤ K.card := by
    let g : H → K := fun v => ⟨v.val,mem_filter.mpr ⟨mem_univ _,fun u => iso u v⟩⟩
    simpa using Fintype.card_le_of_injective g
      (fun _ _ e => Subtype.ext (congrArg (fun t : K => t.val) e))
  have eq : K.card * Fintype.card H = Fintype.card (Space I m) := orthogonal_count H
  have size : Fintype.card (Space I m) = m^Fintype.card I * m^Fintype.card I := by
    simp [Space,Vec,ZMod.card]
  have hc : Fintype.card H ≤ m^Fintype.card I := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [← size,← eq]
    exact Nat.mul_le_mul_right _ sub
  have count := H.card_eq_card_quotient_mul_card_addSubgroup
  simp only [Nat.card_eq_fintype_card,size] at count
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^Fintype.card I from pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _)
  rw [count]
  exact Nat.mul_le_mul_left _ hc

end Counting

def red (m : ℕ) (x : I → ℤ) : Vec I m := fun i => x i
def reduce (m : ℕ) (d : Grid I) : Space I m := (red m d.1, red m d.2)

omit [Fintype I] in
theorem red_add (m : ℕ) (x y : I → ℤ) : red m (x+y) = red m x + red m y := by
  ext; simp [red]

omit [Fintype I] in
theorem reduces [NeZero m] (u : Space I m) : ∃ d : Grid I, reduce m d = u := by
  refine ⟨(fun i => (u.1 i).val,fun i => (u.2 i).val),?_⟩
  ext <;> simp [reduce,red]

-- A block is an arbitrary integer move on the horizontal axes alone
-- or the vertical axes alone. Opposite blocks can have unrelated updates.
structure Reader (I Q : Type) where
  hor : (I → ℤ) → Q → Q
  ver : (I → ℤ) → Q → Q

variable {Q : Type} {U : Reader I Q} {b p q t : Q} {d e : Grid I} {a c : ZMod m}

inductive Walk (m : ℕ) (U : Reader I Q) : Q → Q → Grid I → ZMod m → Prop
| idle (p : Q) : Walk m U p p 0 0
| hor (p : Q) (x : I → ℤ) : Walk m U p (U.hor x p) (x,0) 0
| ver (p : Q) (y : I → ℤ) : Walk m U p (U.ver y p) (0,y) 0
| join {p q r : Q} {d e : Grid I} {a c : ZMod m} :
    Walk m U p q d a → Walk m U q r e c →
    Walk m U p r (d+e) (a+c+pairing (red m d.1) (red m e.2))

theorem rectangle (U : Reader I Q) (p : Q) (x y : I → ℤ) :
    Walk m U p (U.ver (-y) (U.hor (-x) (U.ver y (U.hor x p)))) 0
      (pairing (red m x) (red m y)) := by
  have u := (((Walk.hor (m:=m) (U:=U) p x).join (Walk.ver _ y)).join
    (Walk.hor _ (-x))).join (Walk.ver _ (-y))
  simpa [Prod.mk_add_mk,show red m (0 : I → ℤ) = 0 by ext; simp [red],
    show (0 : Grid I) = (0,0) from rfl,show ∀ v : Vec I m, pairing v 0 = 0 by simp [pairing],
    show ∀ v : Vec I m, pairing 0 v = 0 by simp [pairing]] using u

theorem route [Nonempty I] [NeZero m] (U : Reader I Q) (p : Q) (d : Grid I) (a : ZMod m) :
    ∃ q, Walk m U p q d a := by
  let i := Classical.arbitrary I
  let x : I → ℤ := fun j => if j=i then a.val else 0
  let y : I → ℤ := fun j => if j=i then 1 else 0
  have area : pairing (red m x) (red m y) = a := by
    simp [pairing,red,x,y,mul_ite]
  have loop : Walk m U p (U.ver (-y) (U.hor (-x) (U.ver y (U.hor x p)))) 0 a := by
    rw [← area]
    exact rectangle U p x y
  obtain ⟨s,hs⟩ : ∃ s, Walk m U p s 0 a := ⟨_,loop⟩
  exact ⟨_,by simpa [Prod.mk_add_mk,pairing,red] using
    (hs.join (Walk.ver _ d.2)).join (Walk.hor _ d.1)⟩

def Detects (m : ℕ) (U : Reader I Q) (b : Q) (light : Q → Prop) : Prop :=
  ∀ q a, Walk m U b q 0 a → (light q ↔ a = 0)

def Stable (m : ℕ) (U : Reader I Q) (b : Q) : Prop :=
  ∀ q, Walk m U b q 0 0 → Walk m U q b 0 0

theorem neutral (h : Walk m U p q 0 0) (g : Walk m U q t 0 0) : Walk m U p t 0 0 := by
  simpa [red,pairing] using h.join g

theorem stable_start [Fintype Q] (m : ℕ) (U : Reader I Q) (b : Q) :
    ∃ z, Walk m U b z 0 0 ∧ Stable m U z := by
  let R := fun t => univ.filter (fun q => Walk m U t q 0 0)
  have mem (t q : Q) : q ∈ R t ↔ Walk m U t q 0 0 := by simp [R]
  obtain ⟨z,hz,low⟩ := exists_min_image (R b) (fun t => (R t).card)
    ⟨b,(mem b b).mpr (Walk.idle b)⟩
  have bz := (mem _ _).mp hz
  refine ⟨z,bz,?_⟩
  intro r h
  have sub : R r ⊆ R z := fun w hw => (mem _ _).mpr (neutral h ((mem _ _).mp hw))
  have eq := eq_of_subset_of_card_le sub (low r ((mem _ _).mpr (neutral bz h)))
  exact (mem _ _).mp (eq.symm ▸ (mem z z).mpr (Walk.idle z))

variable {light : Q → Prop}
theorem inherit_light (good : Detects m U b light) (h : Walk m U b p 0 0) :
    Detects m U p light := by
  intro r f g
  exact good r f (by simpa [red,pairing] using h.join g)

variable [Nonempty I] [NeZero m]

-- Use the same completion from a shared device state. Neither trajectory
-- need be microscopically reversible.
theorem difference (st : Stable m U b) (h : Walk m U b q d a) (g : Walk m U b q e c) :
    Walk m U b b (d-e) (a-c-pairing (red m e.1) (red m (-e).2) +
      pairing (red m d.1) (red m (-e).2)) := by
  obtain ⟨r,t⟩ := route U q (-e) (-c-pairing (red m e.1) (red m (-e).2))
  have zero : Walk m U b r 0 0 := by
    convert g.join t using 1 <;> simp; ring
  convert (h.join t).join (st _ zero) using 1
  · simp [sub_eq_add_neg]
  · simp [pairing,red]; ring

theorem same_place (st : Stable m U b) (good : Detects m U b light)
    (h : Walk m U b q d a) (g : Walk m U b q d c) : a = c := by
  have lit := (good b 0 (Walk.idle b)).mpr rfl
  apply sub_eq_zero.mp
  exact (good b (a-c) (by simpa using difference st h g)).mp lit


-- Returning to a register state is different from returning home.
def periods (st : Stable m U b) : AddSubgroup (Space I m) where
  carrier := {u | ∃ d a, Walk m U b b d a ∧ reduce m d = u}
  zero_mem' := ⟨0,0,Walk.idle b,by ext <;> simp [reduce,red]⟩
  add_mem' := by
    rintro _ _ ⟨d,a,h,rfl⟩ ⟨e,c,g,rfl⟩
    exact ⟨_,_,h.join g,by ext <;> simp [reduce,red]⟩
  neg_mem' := by
    rintro _ ⟨d,a,h,rfl⟩
    exact ⟨_,_,difference st (Walk.idle b) h,by ext <;> simp [reduce,red]⟩

theorem isotropic (st : Stable m U b) (good : Detects m U b light) :
    ∀ u v : periods st, skew u.val v.val = 0 := by
  rintro ⟨_,d,a,h,rfl⟩ ⟨_,e,c,g,rfl⟩
  have rev := g.join h
  rw [add_comm e d,add_comm c a] at rev
  exact sub_eq_zero.mpr (add_left_cancel (same_place st good (h.join g) rev))

abbrev Labels (st : Stable m U b) := Space I m ⧸ periods st

theorem labels (st : Stable m U b) (good : Detects m U b light) :
    m^Fintype.card I ≤ Fintype.card (Labels st) :=
  quotient_bound _ (isotropic st good)

theorem representatives (st : Stable m U b) :
    ∃ r : Labels st → Grid I, ∀ i, (↑(reduce m (r i)) : Labels st) = i := by
  have one (i : Labels st) : ∃ d : Grid I, (↑(reduce m d) : Labels st) = i := by
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective i
    obtain ⟨d,rfl⟩ := reduces v
    exact ⟨d,hv⟩
  exact Classical.axiomOfChoice one

-- A record reached at two different places forces the difference into
-- the period subgroup. Use a single exact integer lift per coset.
theorem distinguish (st : Stable m U b) (good : Detects m U b light)
    {r : Labels st → Grid I} (rep : ∀ i, (↑(reduce m (r i)) : Labels st) = i)
    {i j : Labels st} (h : Walk m U b q (r i) a) (g : Walk m U b q (r j) c) :
    i = j ∧ a = c := by
  have eq : (↑(reduce m (r i)) : Labels st) = ↑(reduce m (r j)) := by
    apply QuotientAddGroup.eq.mpr
    exact ⟨_,_,difference st g h,by ext <;> simp [reduce,red,sub_eq_neg_add]⟩
  rw [rep,rep] at eq
  subst j
  exact ⟨rfl,same_place st good h g⟩

theorem pack (st : Stable m U b) (good : Detects m U b light) :
    ∃ f : Labels st × ZMod m → Q, Injective f ∧
      ∀ i j a, Walk m U (f i) (f j) 0 a → i.1 = j.1 ∧ i.2 + a = j.2 := by
  obtain ⟨r,rep⟩ := representatives st
  choose f hf using fun i : Labels st × ZMod m => route U b (r i.1) i.2
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have p := hf i
    rw [eq] at p
    exact Prod.ext (distinguish st good rep p (hf j)).1 (distinguish st good rep p (hf j)).2
  · intro i j a h
    have p : Walk m U b (f j) (r i.1) (i.2+a) := by
      simpa [pairing,red] using (hf i).join h
    exact distinguish st good rep p (hf j)

theorem capacity (st : Stable m U b) (good : Detects m U b light) :
    m^(Fintype.card I+1) ≤ Fintype.card (Labels st × ZMod m) := by
  rw [pow_succ,Fintype.card_prod,ZMod.card]
  exact Nat.mul_le_mul_right _ (labels st good)

theorem minimum [Fintype Q] (good : Detects m U b light) :
    m^(Fintype.card I+1) ≤ Fintype.card Q := by
  obtain ⟨z,hz,st⟩ := stable_start m U b
  have h := inherit_light good hz
  obtain ⟨f,inj,_⟩ := pack st h
  exact (capacity st h).trans (Fintype.card_le_of_injective f inj)


-- Attainment. Each plane needs its own horizontal residue. All planes
-- contribute to the same area counter.
abbrev Cell (I : Type) (m : ℕ) := Vec I m × ZMod m

def meter (I : Type) [Fintype I] (m : ℕ) : Reader I (Cell I m) where
  hor x p := (p.1 + red m x,p.2)
  ver y p := (p.1,p.2 + pairing p.1 (red m y))

omit [Nonempty I] [NeZero m] in
theorem transport {s t : Cell I m} (h : Walk m (meter I m) s t d a) :
    t.1 = s.1 + red m d.1 ∧ t.2 = s.2 + a + pairing s.1 (red m d.2) := by
  have z : red m (0 : I → ℤ) = 0 := by ext; simp [red]
  induction h with
  | idle | hor | ver => simp [meter,z,pairing]
  | join _ _ ih ig =>
    rw [ig.1,ig.2,ih.1,ih.2]
    simp [red_add,pairing,add_mul,mul_add,sum_add_distrib,add_assoc]
    abel

omit [Nonempty I] [NeZero m] in
theorem achieves (I : Type) [Fintype I] (m : ℕ) :
    Detects m (meter I m) (0,0) (fun r => r.2 = 0) := by
  intro r a h
  simp [(transport h).2,pairing]

omit [Nonempty I] in
theorem size : Fintype.card (Cell I m) = m^(Fintype.card I+1) := by
  simp [Cell,Vec,ZMod.card,pow_succ]

section Tight
variable [Fintype Q] (good : Detects m U b light)
  (tight : Fintype.card Q = m^(Fintype.card I+1))
include good tight

-- At equality every state is in the packing. For all starting states,
-- any closed excursion preserves the coset and rotates the same phase.
theorem phase :
    ∃ (z : Q) (st : Stable m U z) (f : Labels st × ZMod m ≃ Q),
      ∀ i j a, Walk m U (f i) (f j) 0 a → i.1 = j.1 ∧ i.2 + a = j.2 := by
  obtain ⟨z,hz,st⟩ := stable_start m U b
  have h := inherit_light good hz
  obtain ⟨f,inj,law⟩ := pack st h
  have eq := le_antisymm (Fintype.card_le_of_injective f inj) (tight ▸ capacity st h :
    Fintype.card Q ≤ Fintype.card (Labels st × ZMod m))
  exact ⟨z,st,Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,eq⟩),law⟩

theorem returns (h : Walk m U p q 0 a) : q = p ↔ a = 0 := by
  obtain ⟨z,st,f,law⟩ := phase good tight
  obtain ⟨i,rfl⟩ := f.surjective p
  obtain ⟨j,rfl⟩ := f.surjective q
  obtain ⟨x,y⟩ := law i j a h
  constructor
  · intro e
    rw [f.injective e] at y
    exact add_eq_left.mp y
  · intro e
    rw [e,add_zero] at y
    exact congrArg f (Prod.ext x y).symm

theorem forced_reversal (v : I → ℤ) :
    LeftInverse (U.hor (-v)) (U.hor v) ∧ LeftInverse (U.ver (-v)) (U.ver v) := by
  have back (r s : Q) (w : Walk m U r s 0 0) : s = r := (returns good tight w).mpr rfl
  constructor <;> intro r <;> apply back
  · simpa [Prod.mk_add_mk,red,pairing,show (0 : Grid I) = (0,0) from rfl] using
      (Walk.hor (m:=m) (U:=U) r v).join (Walk.hor _ (-v))
  · simpa [Prod.mk_add_mk,red,pairing,show (0 : Grid I) = (0,0) from rfl] using
      (Walk.ver (m:=m) (U:=U) r v).join (Walk.ver _ (-v))

-- The stronger law also compares open histories, with equal *integer*
-- displacements. A common closing trip cancels one of the two areas.
theorem compare (h : Walk m U p q d a) (g : Walk m U p t d c) : q = t ↔ a = c := by
  obtain ⟨r,k⟩ := route U q (-d) (-a-pairing (red m d.1) (red m (-d).2))
  have closed : Walk m U p r 0 0 := by
    convert h.join k using 1 <;> simp; ring
  obtain rfl := (returns good tight closed).mpr rfl
  constructor
  · rintro rfl
    have w : Walk m U r r 0 (c-a) := by
      convert g.join k using 1 <;> simp; ring
    exact (sub_eq_zero.mp ((returns good tight w).mp rfl)).symm
  · rintro rfl
    have w : Walk m U q t 0 0 := by
      convert k.join g using 1
      · simp
      · simp [pairing,red]
    exact ((returns good tight w).mpr rfl).symm

theorem clock (lap : Q → Q) (one : ∀ r, Walk m U r (lap r) 0 1) (r : Q) (n : ℕ) :
    lap^[n] r = r ↔ m ∣ n := by
  have path : Walk m U r (lap^[n] r) 0 (n : ZMod m) := by
    induction n with
    | zero => simpa using Walk.idle (m:=m) (U:=U) r
    | succ n ih =>
      rw [iterate_succ_apply']
      simpa [pairing,red] using ih.join (one _)
  rw [returns good tight path,ZMod.natCast_eq_zero_iff]

end Tight


def axis (i : I) : I → ℤ := fun j => if j=i then 1 else 0

def square (U : Reader I Q) (i : I) (r : Q) : Q :=
  U.ver (-(axis i)) (U.hor (-(axis i)) (U.ver (axis i) (U.hor (axis i) r)))

omit [Nonempty I] [NeZero m] in
theorem square_path (U : Reader I Q) (i : I) (r : Q) :
    Walk m U r (square U i r) 0 1 := by
  let v := axis i
  have unit : pairing (red m v) (red m v) = 1 := by
    simp [v,axis,pairing,red,mul_ite]
  rw [← unit]
  exact rectangle U r v v

section Cross
variable [Fintype Q] (good : Detects m U b light)
  (tight : Fintype.card Q = m^(Fintype.card I+1))
include good tight

theorem shared_clock (i j : I) : square U i = square U j := by
  funext r
  exact (compare good tight (square_path U i r) (square_path U j r)).mpr rfl

theorem period (i : I) (r : Q) (n : ℕ) : (square U i)^[n] r = r ↔ m ∣ n :=
  clock good tight _ (square_path U i) r n

theorem commute_iff (x y : I → ℤ) (r : Q) :
    U.ver y (U.hor x r) = U.hor x (U.ver y r) ↔ pairing (red m x) (red m y) = 0 := by
  have f : Walk m U r (U.ver y (U.hor x r)) (x,y) (pairing (red m x) (red m y)) := by
    simpa [Prod.mk_add_mk] using (Walk.hor (m:=m) (U:=U) r x).join (Walk.ver _ y)
  have g : Walk m U r (U.hor x (U.ver y r)) (x,y) 0 := by
    simpa [Prod.mk_add_mk,red,pairing] using (Walk.ver (m:=m) (U:=U) r y).join (Walk.hor _ x)
  exact compare good tight f g

end Cross

end
end DeepThought.AreaPlanes
