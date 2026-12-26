import RepairEntry

/-! Access to a reversible clock from an arbitrary full configuration. -/
namespace DeepThought.RepairAccess
open Finset Function DeepThought.RepairArchive DeepThought.RepairClock DeepThought.RepairEntry
open scoped Classical
noncomputable section

variable {H : Type} {N L r s t : ℕ} {U : Gate H} {c : H → ℕ}
variable {x y : Bool × H} {h : H} {w v : Finset ℕ}

def capacity (N L r : ℕ) := cost N L r + (N-L+1).choose (r+1)

-- The inverse record recovers the starting register as well as the
-- script. At a shorter, fully spent history it reveals an extra one
-- if an earlier start tries to use the same endpoint.
theorem apart (le : L ≤ N)
    (a : x ∈ startsHere U c N L r) (d : y ∈ startsHere U c N L r)
    (i : (s,w) ∈ bill N L r) (j : (t,v) ∈ bill N L r)
    (p : Run U s w x.2 h) (q : Run U t v y.2 h) (lt : s < t) : False := by
  obtain ⟨si,wi,e⟩ := (in_bill le).mp i
  obtain ⟨tj,vj,_⟩ := (in_bill le).mp j
  have eq : w.card = r := by
    rcases e with late|used
    · have matchPhase := (prev_phase a.2.1 p si wi).symm.trans (prev_phase d.2.1 q tj vj)
      rw [Nat.mod_eq_of_lt (show N-s < L by omega),Nat.mod_eq_of_lt (show N-t < L by omega)]
        at matchPhase
      omega
    exact used
  have sub : w ⊆ v := by
    intro k hk
    have ks := (legal.mp wi).1 k hk
    exact ((inverse_path q).2 k (by omega)).mp (((inverse_path p).2 k ks).mpr hk)
  have same := eq_of_subset_of_card_le sub ((legal.mp vj).2.trans eq.ge)
  have mem : s ∈ v := by
    apply ((inverse_path q).2 s lt).mp
    rw [(inverse_path p).1]
    exact a.2.2
  rw [← same] at mem
  exact (lt_irrefl s) ((legal.mp wi).1 s mem)

theorem distinguish_starts (le : L ≤ N)
    (a : x ∈ startsHere U c N L r) (d : y ∈ startsHere U c N L r)
    (i : (s,w) ∈ bill N L r) (j : (t,v) ∈ bill N L r)
    (p : Run U s w x.2 h) (q : Run U t v y.2 h) :
    x = y ∧ (s,w) = (t,v) := by
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (apart le a d i j p q lt).elim
  · subst t
    have sx := (inverse_path p).1.symm.trans (inverse_path q).1
    have sw := (recover p ((in_bill le).mp i).2.1).symm.trans
      (recover q ((in_bill le).mp j).2.1)
    exact ⟨Prod.ext (a.1.trans d.1.symm) sx,Prod.ext rfl sw⟩
  exact (apart le d a j i q p gt).elim

def ready (U : Gate H) (c : H → ℕ) (N L r : ℕ) [Fintype H] :=
  univ.filter fun x => x ∈ startsHere U c N L r

theorem is_ready [Fintype H] : x ∈ ready U c N L r ↔ x ∈ startsHere U c N L r := by
  simp [ready]

theorem multi [Fintype H] (le : L ≤ N) (U : Gate H) (c : H → ℕ) (r : ℕ) :
    (ready U c N L r).card * capacity N L r ≤ Fintype.card H := by
  let S := ready U c N L r
  let W := bill N L r
  have can (z : ↥S × ↥W) :
      ∃ u, Run U z.2.val.1 z.2.val.2 z.1.val.2 u := by
    obtain ⟨lo,hw,_⟩ := (in_bill le).mp z.2.property
    obtain ⟨u,p,_⟩ := (is_ready.mp z.1.property).2.1 _ lo _ hw
    exact ⟨u,p⟩
  choose f hf using can
  have inj : Injective f := by
    intro z z' eq
    have p := hf z
    rw [eq] at p
    obtain ⟨a,d⟩ := distinguish_starts le (is_ready.mp z.1.property)
      (is_ready.mp z'.1.property) z.2.property z'.2.property p (hf z')
    exact Prod.ext (Subtype.ext a) (Subtype.ext d)
  simpa only [S,W,Fintype.card_prod,Fintype.card_coe,bill_count le,capacity] using
    Fintype.card_le_of_injective _ inj

-- An observation window includes its initial instant.
def access [Fintype H] (U : Gate H) (c : H → ℕ) (N L r k : ℕ) :=
  (range k).biUnion fun i => (ready U c N L r).image (U.symm^[i])

theorem window_bound [Fintype H] (N L : ℕ) (U : Gate H) (c : H → ℕ) (r k : ℕ) :
    (access U c N L r k).card ≤ k * (ready U c N L r).card := by
  unfold access
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range k, (ready U c N L r).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem uniform_bound [Fintype H] (le : L ≤ N) (U : Gate H) (c : H → ℕ) (r k : ℕ) :
    (access U c N L r k).card * (2 * capacity N L r) ≤
      k * Fintype.card (Bool × H) := by
  have bd := Nat.mul_le_mul_right (capacity N L r) (window_bound N L U c r k)
  rw [Nat.mul_assoc] at bd
  have e := bd.trans (Nat.mul_le_mul_left k (multi le U c r))
  rw [Fintype.card_prod,Fintype.card_bool]
  calc
    _ = 2 * ((access U c N L r k).card * capacity N L r) := by ring
    _ ≤ 2 * (k * Fintype.card H) := Nat.mul_le_mul_left 2 e
    _ = _ := by ring

-- Finite orbits of a permutation are closed under going backwards.
section Orbits
variable {A : Type} [Fintype A]

def cycle (F : Equiv.Perm A) (a : A) :=
  univ.filter fun z => ∃ i : ℕ, F^[i] a = z

theorem visit {F : Equiv.Perm A} {a z : A} :
    z ∈ cycle F a ↔ ∃ i : ℕ, F^[i] a = z := by simp [cycle]

theorem home (F : Equiv.Perm A) (a : A) : a ∈ cycle F a :=
  visit.mpr ⟨0,rfl⟩

theorem forward {F : Equiv.Perm A} {a z : A} (m : z ∈ cycle F a) :
    F z ∈ cycle F a := by
  obtain ⟨i,rfl⟩ := visit.mp m
  exact visit.mpr ⟨i+1,iterate_succ_apply' F i a⟩

theorem backward {F : Equiv.Perm A} {a z : A} (m : z ∈ cycle F a) :
    F.symm z ∈ cycle F a := by
  have incl : (cycle F a).image F ⊆ cycle F a := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact forward hy
  have e := eq_of_subset_of_card_le incl (by rw [card_image_of_injective _ F.injective])
  rw [← e] at m
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  rwa [Equiv.symm_apply_apply]

-- Swap the incoming edges of two marks in disjoint cycles. This keeps
-- all old visits from the first mark and adds at least the other mark.
theorem splice [DecidableEq A] (F : Equiv.Perm A) (a b : A)
    (outside : b ∉ cycle F a) :
    cycle F a ⊂ cycle (F.trans (Equiv.swap a b)) a := by
  let G := F.trans (Equiv.swap a b)
  have incl : cycle F a ⊆ cycle G a := by
    intro z hz
    obtain ⟨i,rfl⟩ := visit.mp hz
    clear hz
    induction i with
    | zero => exact home G a
    | succ i ih =>
      rw [iterate_succ_apply']
      by_cases e : F (F^[i] a) = a
      · rw [e]
        exact home G a
      have ne : F (F^[i] a) ≠ b := fun q =>
        outside (q ▸ forward (visit.mpr ⟨i,rfl⟩ : F^[i] a ∈ cycle F a))
      have m := forward ih
      change Equiv.swap a b (F (F^[i] a)) ∈ cycle G a at m
      rwa [Equiv.swap_apply_of_ne_of_ne e ne] at m
  refine ⟨incl,fun rev => outside (rev ?_)⟩
  have m := forward (incl (backward (home F a)))
  change Equiv.swap a b (F (F.symm a)) ∈ cycle G a at m
  rwa [Equiv.apply_symm_apply,Equiv.swap_apply_left] at m

theorem reverse_all (F : Equiv.Perm A) (a z : A) (all : ∀ y, y ∈ cycle F a) :
    ∀ y, y ∈ cycle F.symm z := by
  obtain ⟨i,e⟩ := visit.mp (all z)
  have back (j : ℕ) (x : A) (m : F^[j] x ∈ cycle F.symm z) :
      x ∈ cycle F.symm z := by
    induction j with
    | zero => exact m
    | succ j ih =>
      rw [iterate_succ_apply'] at m
      apply ih
      simpa using forward m
  have start := back i a (by rw [e]; exact home _ _)
  intro y
  obtain ⟨j,rfl⟩ := visit.mp (all y)
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [iterate_succ_apply']
    exact backward ih

-- A repeated state before the entire cycle has been seen would close
-- a smaller forward-invariant set.
theorem distinct_prefix (F : Equiv.Perm A) (a : A) (all : ∀ y, y ∈ cycle F a)
    {i j : ℕ} (lt : i < j) (bound : j < Fintype.card A) :
    F^[i] a ≠ F^[j] a := by
  intro rep
  let S := (range j).image fun k => F^[k] a
  have cover (k : ℕ) : F^[k] a ∈ S := by
    induction k with
    | zero => exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    | succ k ih =>
      obtain ⟨m,hm,e⟩ := mem_image.mp ih
      rw [mem_range] at hm
      rw [iterate_succ_apply',← e,← iterate_succ_apply' F m a]
      by_cases top : m.succ = j
      · exact mem_image.mpr ⟨i,mem_range.mpr lt,by rw [top]; exact rep⟩
      exact mem_image.mpr ⟨m+1,mem_range.mpr (by omega),rfl⟩
  have incl : univ ⊆ S := by
    intro z _
    obtain ⟨m,rfl⟩ := visit.mp (all z)
    exact cover m
  have d := (card_le_card incl).trans card_image_le
  rw [card_univ,card_range] at d
  omega

end Orbits

-- No cycle of the reduced-word construction can consist entirely of
-- corrected states. Each inverse step along clear inputs decreases the
-- stored length, and the inverse at the root exposes a mismatch.
theorem find_mark {V : Gate (Node N L r)} (le : L ≤ N)
    (rule : ∀ z, V.symm (false,z) = edgeIn le z) (a : Bool × Node N L r)
    (y : Bool × Node N L r) (outside : y ∉ cycle V a) :
    ∃ z, (true,z) ∉ cycle V a := by
  by_contra! cover
  have good (z : Node N L r) : (false,z) ∈ cycle V a := by
    induction z using WellFounded.induction
        (measure (fun z : Node N L r => z.val.1)).wf with
    | h z ih =>
      have back : V.symm (false,z) ∈ cycle V a := by
        rw [rule,edgeIn]
        split
        · rename_i pos
          cases flag : decide (0 ∈ z.val.2) with
          | true => exact cover _
          | false =>
            apply ih
            change z.val.1-1 < z.val.1
            omega
        · exact cover _
      simpa using forward back
  rcases y with ⟨_|_,z⟩
  · exact outside (good z)
  exact outside (cover z)

theorem single_cycle (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ V : Gate (Node N L r), (∀ z, V.symm (false,z) = edgeIn le z) ∧
      ∀ y, y ∈ cycle V.symm (false,base N L r) := by
  let a := (true,lead r le)
  let S := univ.filter (fun V : Gate (Node N L r) => ∀ z, V.symm (false,z) = edgeIn le z)
  have inhabited : S.Nonempty := by
    obtain ⟨V,rule⟩ := make_gate r pos le
    exact ⟨V,mem_filter.mpr ⟨mem_univ _,rule⟩⟩
  obtain ⟨V,hv,best⟩ := exists_max_image S (fun V => (cycle V a).card) inhabited
  have rule := (mem_filter.mp hv).2
  refine ⟨V,rule,reverse_all V a (false,base N L r) ?_⟩
  intro y
  by_contra outside
  obtain ⟨z,out⟩ := find_mark le rule a y outside
  let W := V.trans (Equiv.swap a (true,z))
  have mem : W ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
    change V.symm ((Equiv.swap a (true,z)).symm (false,x)) = _
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne (by simp [a]) (by simp),rule]
  exact (not_lt_of_ge (best W mem)) (card_lt_card (splice V a (true,z) out))

theorem first_visits [Fintype H] {a : Bool × H} (ha : a ∈ ready U c N L r)
    (all : ∀ y, y ∈ cycle U.symm a) (k : ℕ) :
    min k (Fintype.card (Bool × H)) ≤ (access U c N L r k).card := by
  let n := min k (Fintype.card (Bool × H))
  let f := fun i : ℕ => U.symm^[i] a
  have inj : Set.InjOn f ↑(range n) := by
    intro i hi j hj e
    rw [mem_coe,mem_range] at hi hj
    dsimp only [n] at hi hj
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (distinct_prefix U.symm a all lt (by omega) e).elim
    · exact eq
    exact (distinct_prefix U.symm a all gt (by omega) e.symm).elim
  have sub : (range n).image f ⊆ access U c N L r k := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi)
      (min_le_left _ _)),mem_image.mpr ⟨a,ha,rfl⟩⟩
  have d := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at d

-- The very same gate attains the access bound for every window size.
theorem universal_access (r : ℕ) (pos : 0 < L) (le : L ≤ N) :
    ∃ (V : Gate (Node N L r)) (d : Node N L r → ℕ),
      (false,base N L r) ∈ startsHere V d N L r ∧
      Fintype.card (Node N L r) = capacity N L r ∧
      ∀ k, (access V d N L r k).card = min k (2 * capacity N L r) := by
  obtain ⟨V,rule,all⟩ := single_cycle r pos le
  let d := fun x : Node N L r => (N-x.val.1)%L
  have entry : (false,base N L r) ∈ startsHere V d N L r := by
    refine ⟨rfl,ready_tree pos le rule,?_⟩
    change label V (base N L r) = true
    rw [label,rule]
    rfl
  obtain ⟨_,_,_,_,_,size⟩ := attain_entry r pos le
  change Fintype.card (Node N L r) = capacity N L r at size
  have nonzero : 0 < capacity N L r := by
    rw [← size]
    exact Fintype.card_pos_iff.mpr ⟨base N L r⟩
  have count := multi le V d r
  rw [size] at count
  have one : (ready V d N L r).card ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ nonzero
    rwa [one_mul]
  refine ⟨V,d,entry,size,fun k => le_antisymm (le_min ?_ ?_) ?_⟩
  · exact (window_bound N L V d r k).trans
      ((Nat.mul_le_mul_left k one).trans (by simp))
  · have bd := card_le_univ (access V d N L r k)
    rwa [Fintype.card_prod,Fintype.card_bool,size] at bd
  · have lo := first_visits (is_ready.mpr entry) all k
    rwa [Fintype.card_prod,Fintype.card_bool,size] at lo


theorem access_iff [Fintype H] {k : ℕ} :
    x ∈ access U c N L r k ↔ ∃ i < k, U^[i] x ∈ startsHere U c N L r := by
  have undo (i : ℕ) (y : Bool × H) : U^[i] (U.symm^[i] y) = y :=
    (show LeftInverse U U.symm from U.apply_symm_apply).iterate i y
  constructor
  · intro e
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,by rw [undo]; exact is_ready.mp hy⟩
  · rintro ⟨i,hi,a⟩
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr
      ⟨_,is_ready.mpr a,(U.injective.iterate i) (undo _ _)⟩⟩

-- Relative elapsed time. A single phase display advances by one. The
-- observer may compare with the phase seen when the trial began.
def Relative (U : Gate H) (phase : H → ZMod L) (N r : ℕ) (x : Bool × H) :=
  x.1 = false ∧ label U x.2 = true ∧
  ∀ t ≤ N, ∀ w ∈ scripts t r, ∃ h, Run U t w x.2 h ∧ phase h = phase x.2 + t

def relativeAccess [Fintype H] (U : Gate H) (phase : H → ZMod L) (N r k : ℕ) :=
  univ.filter fun x => ∃ i < k, Relative U phase N r (U^[i] x)

theorem relative_bound [Fintype H] (pos : 0 < N) (U : Gate H)
    (phase : H → ZMod L) (r k : ℕ) :
    (relativeAccess U phase N r k).card * (2 * capacity N 1 r) ≤
      k * Fintype.card (Bool × H) := by
  have sub : relativeAccess U phase N r k ⊆ access U (fun _ => 0) N 1 r k := by
    intro x hx
    obtain ⟨i,hi,clear,mark,p⟩ := (mem_filter.mp hx).2
    apply access_iff.mpr
    refine ⟨i,hi,clear,?_,mark⟩
    intro t ht w hw
    obtain ⟨h,path,_⟩ := p t ht w hw
    exact ⟨h,path,(Nat.mod_one _).symm⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (uniform_bound pos U _ r k)

-- A product clock supplies the observed phase independently of the
-- repair computation. All phases above the base blank are ready.
def addDial (U : Gate H) (L : ℕ) : Gate (H × ZMod L) where
  toFun x := let y := U (x.1,x.2.1); (y.1,y.2,x.2.2+1)
  invFun y := let x := U.symm (y.1,y.2.1); (x.1,x.2,y.2.2-1)
  left_inv := by rintro ⟨a,b,p⟩; simp
  right_inv := by rintro ⟨a,b,p⟩; simp

def attach (x : Bool × H) (p : ZMod L) := (x.1,x.2,p)

theorem dial_steps (U : Gate H) (x : Bool × H) (p : ZMod L) (i : ℕ) :
    (addDial U L)^[i] (attach x p) = attach (U^[i] x) (p+(i : ZMod L)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    simp [addDial,attach,add_assoc]

theorem dial_ready (start : x ∈ startsHere U c N 1 r) (p : ZMod L) :
    Relative (addDial U L) Prod.snd N r (attach x p) := by
  refine ⟨start.1,start.2.2,?_⟩
  intro t ht w hw
  obtain ⟨h,⟨a,hi,lo,updates⟩,_⟩ := start.2.1 t ht w hw
  refine ⟨(h,p+t),⟨fun i => (a i,p+((t-i : ℕ) : ZMod L)),?_,?_,?_⟩,rfl⟩
  · simp [hi,attach]
  · simp [lo]
  · intro i lt
    have e : ((t-(i+1) : ℕ) : ZMod L) + 1 = ((t-i : ℕ) : ZMod L) := by
      rw [← Nat.cast_add_one,show t-(i+1)+1=t-i by omega]
    simp [addDial,updates i lt,add_assoc,e]

theorem all_phases [Fintype H] [NeZero L] (U : Gate H) (d : H → ℕ) (N r k : ℕ) :
    (access U d N 1 r k).card * L ≤
      (relativeAccess (addDial U L) Prod.snd N r k).card := by
  let S := access U d N 1 r k
  let f : (Bool × H) × ZMod L → Bool × (H × ZMod L) := fun z => attach z.1 z.2
  have inj : Injective f := by
    rintro ⟨⟨a,b⟩,p⟩ ⟨⟨x,y⟩,q⟩ e
    simpa [f,attach,and_assoc] using e
  have sub : (S ×ˢ (univ : Finset (ZMod L))).image f ⊆
      relativeAccess (addDial U L) Prod.snd N r k := by
    intro y hy
    obtain ⟨⟨x,p⟩,m,rfl⟩ := mem_image.mp hy
    obtain ⟨i,lt,a⟩ := access_iff.mp (mem_product.mp m).1
    apply mem_filter.mpr
    refine ⟨mem_univ _,i,lt,?_⟩
    change Relative _ _ _ _ ((addDial U L)^[i] (attach x p))
    rw [dial_steps]
    exact dial_ready a _
  have bound := card_le_card sub
  rwa [card_image_of_injective _ inj,card_product,card_univ,ZMod.card] at bound

theorem relative_price (pos : 0 < N) (r : ℕ) : capacity N 1 r = price N (r+1) := by
  have eq : N-1+1 = N := by omega
  rw [capacity,eq,cost,Fin.sum_univ_one]
  simp only [Fin.val_zero,Nat.sub_zero,price]
  rw [sum_range_succ _ (r+1)]

theorem relative_sharp [NeZero L] (pos : 0 < N) (r : ℕ) :
    ∃ W : Gate (Node N 1 r × ZMod L),
      Fintype.card (Node N 1 r × ZMod L) = price N (r+1) * L ∧
      ∀ k, (relativeAccess W Prod.snd N r k).card =
        min k (2 * price N (r+1)) * L := by
  obtain ⟨V,d,_,size,windows⟩ := universal_access r (show 0 < 1 by omega) pos
  refine ⟨addDial V L,?_,fun k => le_antisymm ?_ ?_⟩
  · rw [Fintype.card_prod,ZMod.card,size,relative_price pos]
  · have nonzero : 0 < capacity N 1 r := by
      rw [← size]
      exact Fintype.card_pos_iff.mpr ⟨base N 1 r⟩
    rw [← relative_price pos]
    rcases le_total k (2 * capacity N 1 r) with small|large
    · rw [min_eq_left small]
      have bd := relative_bound pos (addDial V L) Prod.snd r k
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,ZMod.card,size] at bd
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * capacity N 1 r by omega)
      exact bd.trans (le_of_eq (by ring))
    · rw [min_eq_right large]
      have bd := card_le_univ (relativeAccess (addDial V L) Prod.snd N r k)
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,ZMod.card,size] at bd
      exact bd.trans (le_of_eq (by ring))
  · have lo := all_phases (L := L) V d N r k
    rwa [windows,relative_price pos] at lo

end
end DeepThought.RepairAccess
