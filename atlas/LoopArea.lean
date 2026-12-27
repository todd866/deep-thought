import Mathlib

/-! Recording signed area with no coordinate or clock input. The lower bound
allows arbitrary deterministic updates, even for opposite directions. -/
namespace DeepThought.LoopArea
open Function Finset
open scoped Classical
noncomputable section

structure Reader (Q : Type) where
  east : Q → Q
  west : Q → Q
  north : Q → Q
  south : Q → Q

variable {Q : Type} {U : Reader Q} {b p q t : Q} {x y a u v c : ℤ} {m : ℕ}

-- A path carries displacement and the integral of x dy measured from its
-- own origin. Translating a second path adds x times its vertical travel.
inductive Walk (U : Reader Q) : Q → Q → ℤ → ℤ → ℤ → Prop
| idle (p : Q) : Walk U p p 0 0 0
| e (p : Q) : Walk U p (U.east p) 1 0 0
| w (p : Q) : Walk U p (U.west p) (-1) 0 0
| n (p : Q) : Walk U p (U.north p) 0 1 0
| s (p : Q) : Walk U p (U.south p) 0 (-1) 0
| join {p q t : Q} {x y a u v c : ℤ} :
    Walk U p q x y a → Walk U q t u v c → Walk U p t (x+u) (y+v) (a+c+x*v)

-- Reversing a geometric path need not reverse its register transition.
theorem backwards (h : Walk U p q x y a) (r : Q) :
    ∃ z, Walk U r z (-x) (-y) (x*y-a) := by
  induction h generalizing r with
  | idle => exact ⟨_,by simpa using Walk.idle (U:=U) r⟩
  | e => exact ⟨_,by simpa using Walk.w (U:=U) r⟩
  | w => exact ⟨_,by simpa using Walk.e (U:=U) r⟩
  | n => exact ⟨_,by simpa using Walk.s (U:=U) r⟩
  | s => exact ⟨_,by simpa using Walk.n (U:=U) r⟩
  | join _ _ left right =>
    obtain ⟨z,hz⟩ := right r
    obtain ⟨w,hw⟩ := left z
    exact ⟨w,by convert hz.join hw using 1 <;> ring⟩

theorem horizontal (U : Reader Q) (p : Q) (n : ℕ) :
    ∃ q, Walk U p q (n : ℤ) 0 0 := by
  induction n with
  | zero => exact ⟨p,by simpa using Walk.idle (U:=U) p⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨U.east r,by simpa using h.join (Walk.e r)⟩

theorem vertical (U : Reader Q) (p : Q) (n : ℕ) :
    ∃ q, Walk U p q 0 (n : ℤ) 0 := by
  induction n with
  | zero => exact ⟨p,by simpa using Walk.idle (U:=U) p⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨U.north r,by simpa using h.join (Walk.n r)⟩

theorem route (U : Reader Q) (p : Q) (i j k : ℕ) :
    ∃ q, Walk U p q (i : ℤ) (j : ℤ) (k : ℤ) := by
  obtain ⟨r,h⟩ := horizontal U p k
  obtain ⟨z,hz⟩ := backwards h (U.north r)
  have area : Walk U p (U.south z) 0 0 k := by
    convert ((h.join (Walk.n r)).join hz).join (Walk.s z) using 1 <;> ring
  obtain ⟨f,hf⟩ := vertical U (U.south z) j
  obtain ⟨g,hg⟩ := horizontal U f i
  exact ⟨g,by simpa using (area.join hf).join hg⟩

-- Only the predicate "zero modulo m" is demanded on returns home.
def Detects (m : ℕ) (U : Reader Q) (b : Q) (light : Q → Prop) : Prop :=
  ∀ q a, Walk U b q 0 0 a → (light q ↔ (m : ℤ) ∣ a)

def Stable (U : Reader Q) (b : Q) : Prop :=
  ∀ q, Walk U b q 0 0 0 → Walk U q b 0 0 0

theorem neutral (h : Walk U p q 0 0 0) (g : Walk U q t 0 0 0) : Walk U p t 0 0 0 := by
  simpa using h.join g

-- Move to a minimal reachable class of zero-area returns. This removes
-- any transient erasure without presuming that a gate can be inverted.
theorem stable_start [Fintype Q] (U : Reader Q) (b : Q) :
    ∃ z, Walk U b z 0 0 0 ∧ Stable U z := by
  let R := fun t => univ.filter (fun q => Walk U t q 0 0 0)
  have mem (t q : Q) : q ∈ R t ↔ Walk U t q 0 0 0 := by simp [R]
  obtain ⟨z,hz,low⟩ := exists_min_image (R b) (fun t => (R t).card)
    ⟨b,(mem b b).mpr (Walk.idle b)⟩
  have bz := (mem _ _).mp hz
  refine ⟨z,bz,?_⟩
  intro r h
  have sub : R r ⊆ R z := fun w hw => (mem _ _).mpr (neutral h ((mem _ _).mp hw))
  have eq := eq_of_subset_of_card_le sub (low r ((mem _ _).mpr (neutral bz h)))
  exact (mem _ _).mp (eq.symm ▸ (mem z z).mpr (Walk.idle z))

theorem inherit_light {light : Q → Prop} (good : Detects m U b light)
    (h : Walk U b p 0 0 0) : Detects m U p light := by
  intro r d g
  exact good r d (by simpa using h.join g)

-- The suffix taking the second history home also works after the first.
theorem difference (st : Stable U b) (h : Walk U b q x y a) (g : Walk U b q u v c) :
    Walk U b b (x-u) (y-v) (a-c+(u-x)*v) := by
  obtain ⟨r,t⟩ := backwards g q
  have e : Walk U b r 0 0 0 := by convert g.join t using 1 <;> ring
  convert (h.join t).join (st _ e) using 1 <;> ring

variable {light : Q → Prop}
theorem same_place (st : Stable U b) (good : Detects m U b light)
    (h : Walk U b q x y a) (g : Walk U b q x y c) : (m : ℤ) ∣ a-c := by
  have p := (good b 0 (Walk.idle b)).mpr (dvd_zero _)
  exact (good b (a-c) (by simpa using difference st h g)).mp p

theorem determinant (st : Stable U b) (good : Detects m U b light)
    (h : Walk U b b x y a) (g : Walk U b b u v c) : (m : ℤ) ∣ x*v-u*y := by
  have rev : Walk U b b (x+u) (y+v) (c+a+u*y) := by
    convert g.join h using 1 <;> ring
  convert same_place st good (h.join g) rev using 1
  ring


-- A horizontal period shorter than m restricts all vertical returns.
-- At the fallback k=m only row zero will be used.
structure Width (m : ℕ) (U : Reader Q) (b : Q) (k : ℕ) : Prop where
  pos : 0 < k
  wide : ∀ n : ℕ, 0 < n → ∀ d : ℤ, Walk U b b n 0 d → k ≤ n
  vertical : ∀ r s d : ℤ, Walk U b b r s d → (m : ℤ) ∣ (k : ℤ)*s

theorem width (pos : 0 < m) (st : Stable U b) (good : Detects m U b light) :
    ∃ k, Width m U b k := by
  have ex : ∃ n : ℕ, 0 < n ∧ (n = m ∨ ∃ d, Walk U b b n 0 d) :=
    ⟨m,pos,Or.inl rfl⟩
  obtain ⟨hk,hor⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hk,fun n p d h => Nat.find_min' ex ⟨p,Or.inr ⟨d,h⟩⟩,?_⟩
  intro r s d h
  rcases hor with eq|⟨a,horiz⟩
  · rw [eq]; exact dvd_mul_right _ _
  · simpa using determinant st good horiz h

theorem small_diff {i j : ℕ} (hi : i < m) (hj : j < m) (h : (m : ℤ) ∣ (i : ℤ)-j) :
    i = j := by
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

theorem same_row {k i j : ℕ} (bound : Width m U b k)
    (hi : i < m) (hj : j < m)
    (h : Walk U b b x ((↑(i/k) : ℤ) - ↑(j/k)) a) : i/k = j/k := by
  have d := bound.vertical _ _ _ h
  rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul] at d
  exact Nat.eq_of_mul_eq_mul_left bound.pos
    (small_diff ((Nat.mul_div_le i k).trans_lt hi) ((Nat.mul_div_le j k).trans_lt hj) d)

theorem no_short {k i j : ℕ} (bound : Width m U b k) (hi : i < k)
    (h : Walk U b b ((i : ℤ)-j) 0 a) : i ≤ j := by
  by_contra! lt
  rw [← Nat.cast_sub lt.le] at h
  have := bound.wide (i-j) (by omega) a h
  omega

-- Pack m different displacements in a k-wide strip. For each one, m
-- possible area residues are realised by preceding the trip with a loop.
theorem location {k : ℕ} (st : Stable U b) (good : Detects m U b light)
    (bound : Width m U b k) (i j : Fin m × Fin m)
    (h : Walk U b q (↑(i.1.val%k)) (↑(i.1.val/k)) a)
    (g : Walk U b q (↑(j.1.val%k)) (↑(j.1.val/k)) c) :
    i.1 = j.1 ∧ (m : ℤ) ∣ a-c := by
  have left := difference st h g
  have right := difference st g h
  have row := same_row bound i.1.isLt j.1.isLt left
  rw [row,sub_self] at left right
  have col := le_antisymm (no_short bound (Nat.mod_lt _ bound.pos) left)
    (no_short bound (Nat.mod_lt _ bound.pos) right)
  have coord : i.1 = j.1 := by
    apply Fin.ext
    have u := Nat.div_add_mod i.1.val k
    rw [row,col,Nat.div_add_mod] at u
    exact u.symm
  rw [coord] at h
  exact ⟨coord,same_place st good h g⟩

theorem minimum [Fintype Q] (pos : 0 < m) (good : Detects m U b light) :
    m^2 ≤ Fintype.card Q := by
  obtain ⟨z,hz,st⟩ := stable_start U b
  have h := inherit_light good hz
  obtain ⟨k,bound⟩ := width pos st h
  choose f hf using fun i : Fin m × Fin m => route U z (i.1.val%k) (i.1.val/k) i.2.val
  have inj : Injective f := by
    intro i j eq
    have p := hf i
    rw [eq] at p
    obtain ⟨a1,a2⟩ := location st h bound i j p (hf j)
    exact Prod.ext a1 (Fin.ext (small_diff i.2.isLt j.2.isLt a2))
  simpa [pow_two] using Fintype.card_le_of_injective _ inj

-- Reversible attainment with one horizontal coordinate and an area counter.
abbrev Cell (m : ℕ) := ZMod m × ZMod m

def meter (m : ℕ) : Reader (Cell m) where
  east p := (p.1+1,p.2)
  west p := (p.1-1,p.2)
  north p := (p.1,p.2+p.1)
  south p := (p.1,p.2-p.1)

theorem reversible (m : ℕ) :
    LeftInverse (meter m).east (meter m).west ∧ LeftInverse (meter m).west (meter m).east ∧
    LeftInverse (meter m).north (meter m).south ∧ LeftInverse (meter m).south (meter m).north := by
  simp [LeftInverse,meter]

theorem transport {s t : Cell m} (h : Walk (meter m) s t x y a) :
    t.1 = s.1 + x ∧ t.2 = s.2 + a + s.1*y := by
  induction h with
  | idle | e | w | n | s => simp [meter,sub_eq_add_neg]
  | join _ _ ih ig =>
    rw [ig.1,ig.2,ih.1,ih.2]
    push_cast
    constructor <;> ring

theorem home {s t : Cell m} (h : Walk (meter m) s t 0 0 a) :
    t = (s.1,s.2+a) := by
  apply Prod.ext <;> simp_all [transport h]

theorem achieves (m : ℕ) :
    Detects m (meter m) (0,0) (fun p => p.2 = 0) := by
  intro q d h
  rw [home h]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem size (pos : 0 < m) : Nat.card (Cell m) = m^2 := by
  let : NeZero m := ⟨pos.ne'⟩
  simp [Cell,Nat.card_eq_fintype_card,ZMod.card,pow_two]


-- At the minimum the packing exhausts the machine. From any initial state,
-- a closed walk fixes the strip label and adds its area to a hidden phase.
def PhaseLaw (m : ℕ) (U : Reader Q) (f : Fin m × Fin m ≃ Q) : Prop :=
  ∀ i j : Fin m × Fin m, ∀ d : ℤ, Walk U (f i) (f j) 0 0 d →
    i.1 = j.1 ∧ (m : ℤ) ∣ (i.2.val : ℤ) + d - j.2.val

variable [Fintype Q] (pos : 0 < m) (good : Detects m U b light)
  (tight : Fintype.card Q = m^2)
include pos good tight

theorem phase : ∃ f : Fin m × Fin m ≃ Q, PhaseLaw m U f := by
  obtain ⟨z,hz,st⟩ := stable_start U b
  have h := inherit_light good hz
  obtain ⟨k,bound⟩ := width pos st h
  choose f hf using fun i : Fin m × Fin m => route U z (i.1.val%k) (i.1.val/k) i.2.val
  have inj : Injective f := by
    intro i j eq
    have p := hf i
    rw [eq] at p
    obtain ⟨a1,a2⟩ := location st h bound i j p (hf j)
    exact Prod.ext a1 (Fin.ext (small_diff i.2.isLt j.2.isLt a2))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [tight,pow_two]⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro i j d path
  change Walk U (f i) (f j) 0 0 d at path
  have p := (hf i).join path
  simp only [add_zero,mul_zero] at p
  exact location st h bound i j p (hf j)

theorem compare (h : Walk U p q 0 0 a) (g : Walk U p t 0 0 c) :
    q = t ↔ (m : ℤ) ∣ a-c := by
  obtain ⟨f,law⟩ := phase pos good tight
  obtain ⟨i,rfl⟩ := f.surjective p
  obtain ⟨j,rfl⟩ := f.surjective q
  obtain ⟨l,rfl⟩ := f.surjective t
  obtain ⟨j1,j2⟩ := law i j a h
  obtain ⟨l1,l2⟩ := law i l c g
  constructor
  · intro e
    have eq := f.injective e
    subst l
    convert dvd_sub j2 l2 using 1
    ring
  intro d
  have e : (m : ℤ) ∣ (j.2.val : ℤ) - l.2.val := by
    convert dvd_sub d (dvd_sub j2 l2) using 1
    ring
  exact congrArg f (Prod.ext (j1.symm.trans l1) (Fin.ext (small_diff j.2.isLt l.2.isLt e)))

theorem returns (h : Walk U p q 0 0 a) : q = p ↔ (m : ℤ) ∣ a := by
  simpa using compare pos good tight h (Walk.idle p)

theorem forced_reversal :
    LeftInverse U.east U.west ∧ LeftInverse U.west U.east ∧
    LeftInverse U.north U.south ∧ LeftInverse U.south U.north := by
  have back (r z : Q) (t : Walk U r z 0 0 0) : z = r :=
    (returns pos good tight t).mpr (dvd_zero _)
  exact ⟨fun r => back _ _ (by simpa using (Walk.w (U:=U) r).join (Walk.e _)),
    fun r => back _ _ (by simpa using (Walk.e (U:=U) r).join (Walk.w _)),
    fun r => back _ _ (by simpa using (Walk.s (U:=U) r).join (Walk.n _)),
    fun r => back _ _ (by simpa using (Walk.n (U:=U) r).join (Walk.s _))⟩

-- These states can be distinguished by a further closed walk from home,
-- even if the current yes/no outputs agree.
theorem probe (h : Walk U b q 0 0 a) (g : Walk U b t 0 0 c) (ne : q ≠ t)
    (back : Walk U t p 0 0 (-a)) : ¬ light p := by
  intro lit
  have d := (good p (c + -a) (by simpa using g.join back)).mp lit
  have e : (m : ℤ) ∣ c-a := by simpa [sub_eq_add_neg] using d
  exact ne ((compare pos good tight g h).mpr e).symm


omit pos good tight

-- With no modulus, even the single question "is the signed area exactly
-- zero?" has no finite deterministic solution.
theorem no_exact_zero : ¬ Detects 0 U b light := by
  intro h
  obtain ⟨z,hz,st⟩ := stable_start U b
  have t := inherit_light h hz
  choose f hf using fun i : Fin (Fintype.card Q+1) => route U z 0 0 i.val
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have p := hf i
  rw [eq] at p
  have d := same_place st t p (hf j)
  simp only [Nat.cast_zero,zero_dvd_iff] at d
  exact ne (Fin.ext (by omega))

-- One extra reachable state invalidates forced microscopic reversibility.
-- It is a second encoding of the origin, used only at preparation.
def forget (x : Option (Cell m)) : Cell m := x.getD (0,0)

def spare (m : ℕ) : Reader (Option (Cell m)) where
  east x := some ((meter m).east (forget x))
  west x := some ((meter m).west (forget x))
  north x := some ((meter m).north (forget x))
  south x := some ((meter m).south (forget x))

theorem project {s t : Option (Cell m)} (h : Walk (spare m) s t x y a) :
    Walk (meter m) (forget s) (forget t) x y a := by
  induction h with
  | idle => exact Walk.idle _
  | e => exact Walk.e _
  | w => exact Walk.w _
  | n => exact Walk.n _
  | s => exact Walk.s _
  | join _ _ ih ig => exact ih.join ig

theorem spare_correct (m : ℕ) :
    Detects m (spare m) none (fun p => (forget p).2 = 0) := by
  intro q d h
  exact achieves m (forget q) d (project h)

theorem spare_merges (pos : 0 < m) :
    Nat.card (Option (Cell m)) = m^2+1 ∧
    Walk (spare m) none (some (0,0)) 0 0 0 ∧ ¬ Injective (spare m).east := by
  let : NeZero m := ⟨pos.ne'⟩
  refine ⟨by simp [Nat.card_eq_fintype_card,Cell,ZMod.card,pow_two],?_,?_⟩
  · simpa [spare,meter,forget] using
      (Walk.e (U:=spare m) none).join (Walk.w _)
  · intro inj
    have h : (none : Option (Cell m)) = some (0,0) := inj rfl
    contradiction


-- Following the same unit square repeatedly supplies a clock, even if
-- the visible interface is just the divisibility lamp at home.
def lap (U : Reader Q) (p : Q) := U.south (U.west (U.north (U.east p)))

omit [Fintype Q] in
theorem lap_path (U : Reader Q) (p : Q) (n : ℕ) :
    Walk U p ((lap U)^[n] p) 0 0 (n : ℤ) := by
  induction n with
  | zero => simpa using Walk.idle (U:=U) p
  | succ n ih =>
    have one (z : Q) : Walk U z (lap U z) 0 0 1 := by
      simpa [lap] using (((Walk.e (U:=U) z).join (Walk.n _)).join (Walk.w _)).join (Walk.s _)
    rw [iterate_succ_apply']
    simpa using ih.join (one _)

include pos good tight in
theorem lap_clock (p : Q) (n : ℕ) : (lap U)^[n] p = p ↔ m ∣ n := by
  exact_mod_cast returns pos good tight (lap_path U p n)

include pos good tight in
theorem direction (h : Walk U p q 0 0 a) (g : Walk U p t 0 0 (-a)) :
    q = t ↔ (m : ℤ) ∣ 2*a := by
  rw [compare pos good tight h g,sub_neg_eq_add,two_mul]

end
end DeepThought.LoopArea
