import AreaPlanes

/-! Can one fixed geometric excursion remove path memory left over after
recording area? Every action here is a common word in the original gates.
No state measurement, feedback gate or external reset is supplied. -/
namespace DeepThought.AreaReset
open DeepThought.AreaPlanes Function Finset
open scoped Classical
noncomputable section

variable {I Q : Type} [Fintype I] {m : ℕ} {U : Reader I Q}
  {p q t b : Q} {d e : Grid I} {a c : ZMod m} {F G : Q → Q}

def parallel (U : Reader I Q) : Reader I (Q → Q) where
  hor x f := U.hor x ∘ f
  ver y f := U.ver y ∘ f

abbrev Action (m : ℕ) (U : Reader I Q) (F : Q → Q) (d : Grid I) (a : ZMod m) :=
  Walk m (parallel U) id F d a

theorem evaluate (h : Walk m (parallel U) F G d a) (r : Q) :
    Walk m U (F r) (G r) d a := by
  induction h with
  | idle => exact Walk.idle _
  | hor => exact Walk.hor _ _
  | ver => exact Walk.ver _ _
  | join _ _ ih ig => exact ih.join ig

theorem post (h : Walk m (parallel U) F G d a) (k : Q → Q) :
    Walk m (parallel U) (F ∘ k) (G ∘ k) d a := by
  induction h with
  | idle => exact Walk.idle _
  | hor => exact Walk.hor _ _
  | ver => exact Walk.ver _ _
  | join _ _ ih ig => exact ih.join ig

theorem sequence (h : Action m U F d a) (g : Action m U G e c) :
    Action m U (G ∘ F) (d+e) (a+c+pairing (red m d.1) (red m e.2)) :=
  h.join (post g F)

theorem realize (h : Walk m U p q d a) : ∃ f, Action m U f d a ∧ f p = q := by
  induction h with
  | idle => exact ⟨id,Walk.idle _,rfl⟩
  | hor p x => exact ⟨U.hor x,Walk.hor id x,rfl⟩
  | ver p x => exact ⟨U.ver x,Walk.ver id x,rfl⟩
  | join _ _ ih ig =>
    obtain ⟨f,hf,h⟩ := ih
    obtain ⟨g,hg,k⟩ := ig
    exact ⟨_,sequence hf hg,by simp [h,k]⟩

abbrev Quiet (m : ℕ) (U : Reader I Q) (F : Q → Q) := Action m U F 0 0

theorem compose (h : Quiet m U F) (g : Quiet m U G) : Quiet m U (G ∘ F) := by
  simpa [pairing,red] using sequence h g

theorem repeat_quiet (h : Quiet m U F) (n : ℕ) : Quiet m U F^[n] := by
  induction n with
  | zero => exact Walk.idle _
  | succ n ih => rw [iterate_succ]; exact compose h ih

section Rank
variable [Fintype Q]

def Low (m : ℕ) (U : Reader I Q) (F : Q → Q) : Prop :=
  Quiet m U F ∧ ∀ g, Quiet m U g → (univ.image F).card ≤ (univ.image g).card

theorem lowest (m : ℕ) (U : Reader I Q) : ∃ f, Low m U f := by
  let words := univ.filter (Quiet m U)
  obtain ⟨f,h,low⟩ := exists_min_image words (fun g => (univ.image g).card)
    ⟨id,mem_filter.mpr ⟨mem_univ _,Walk.idle _⟩⟩
  exact ⟨f,(mem_filter.mp h).2,fun g hg => low g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

theorem preserves (low : Low m U F) (h : Quiet m U G) :
    Set.InjOn G ↑(univ.image F) := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  rw [image_image]
  exact low.2 _ (compose low.1 h)

-- Every neutral word, followed by a minimum-image word, permutes its
-- finite image. One positive power is the identity there.
theorem cycle (low : Low m U F) (h : Quiet m U G) :
    ∃ n : ℕ, ∀ x ∈ univ.image F, (F ∘ G)^[n+1] x = x := by
  let S : Set Q := ↑(univ.image F)
  let f := F ∘ G
  have inj : Set.InjOn f S := preserves low (compose h low.1)
  have into : Set.MapsTo f S S := fun x _ => mem_image_of_mem F (mem_univ (G x))
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card (Q → Q)+1) => f^[i.val]) (by simp)
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] = f^[j] := by
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact ⟨_,_,hlt,eq⟩
    · exact ⟨_,_,hgt,eq.symm⟩
  obtain ⟨s,t,lt,same⟩ := rep
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc,iterate_add] at same
  refine ⟨n,fun x hx => ?_⟩
  exact inj.iterate into s (into.iterate (n+1) hx) hx (congrFun same.symm x)

theorem stable_image (low : Low m U F) (x : Q) : Stable m U (F x) := by
  intro y path
  obtain ⟨g,hg,rfl⟩ := realize path
  obtain ⟨n,hn⟩ := cycle low hg
  have e := hn (F x) (mem_image_of_mem F (mem_univ _))
  rw [iterate_succ_apply] at e
  have back := evaluate (compose low.1 (repeat_quiet (compose hg low.1) n)) (g (F x))
  change Walk m U (g (F x)) ((F ∘ g)^[n] ((F ∘ g) (F x))) 0 0 at back
  rw [e] at back
  exact back

theorem retract (m : ℕ) (U : Reader I Q) :
    ∃ f, Low m U f ∧ ∀ x, f (f x) = f x := by
  obtain ⟨f,h⟩ := lowest m U
  obtain ⟨n,k⟩ := cycle h (show Quiet m U id from Walk.idle _)
  simp only [comp_id] at k
  refine ⟨f^[n+1],⟨repeat_quiet h.1 _,?_⟩,?_⟩
  · intro g hg
    apply le_trans _ (h.2 g hg)
    rw [iterate_succ,← image_image]
    exact card_image_le
  · intro x
    apply k
    rw [iterate_succ_apply']
    exact mem_image_of_mem _ (mem_univ _)

end Rank

section Bound
variable [Fintype Q] [Nonempty I] [NeZero m] {light : Q → Prop}

-- Any fixed gate word can be completed to a neutral word, so even
-- non-neutral continuations must separate the states in this image.
theorem unmergeable (low : Low m U F) (h : Action m U G d a) :
    Set.InjOn G ↑(univ.image F) := by
  obtain ⟨k,hk⟩ := route (parallel U) id (-d) (-a-pairing (red m d.1) (red m (-d).2))
  have quiet : Quiet m U (k ∘ G) := by
    convert sequence h hk using 1 <;> simp; ring
  intro x hx y hy e
  exact preserves low quiet hx hy (congrArg k e)

omit [Fintype Q] in
theorem shift (U : Reader I Q) (d e : Grid I) (a c : ZMod m) :
    ∃ f, Action m U f (e-d) (c-a-pairing (red m d.1) (red m (e-d).2)) ∧
      ∀ p q, Walk m U p q d a → Walk m U p (f q) e c := by
  obtain ⟨f,hf⟩ := route (parallel U) id (e-d) (c-a-pairing (red m d.1) (red m (e-d).2))
  refine ⟨f,hf,fun p q h => ?_⟩
  convert h.join (evaluate hf q) using 1 <;> simp; abel

-- Extra distinctions at a single displacement and phase must be paid
-- for at every packed label, even if the hardware can erase elsewhere.
theorem multiplicity {J : Type} [Fintype J] (st : Stable m U b)
    (good : Detects m U b light) (low : Low m U F) (w : J → Q)
    (paths : ∀ i, Walk m U b (F (w i)) d a) (sep : Injective (F ∘ w)) :
    Fintype.card J * m^(Fintype.card I+1) ≤ Fintype.card Q := by
  obtain ⟨r,rep⟩ := representatives st
  choose f actions moves using fun i : Labels st × ZMod m => shift U d (r i.1) a i.2
  let g := fun u : J × (Labels st × ZMod m) => f u.2 (F (w u.1))
  have inj : Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    change f i (F (w x)) = f j (F (w y)) at eq
    have h := moves i _ _ (paths x)
    rw [eq] at h
    obtain ⟨e1,e2⟩ := distinguish st good rep h (moves j _ _ (paths y))
    have ij : i = j := Prod.ext e1 e2
    subst j
    have xy : x = y := sep (unmergeable low (actions i)
      (mem_image_of_mem F (mem_univ (w x))) (mem_image_of_mem F (mem_univ (w y))) eq)
    rw [xy]
  apply le_trans (Nat.mul_le_mul_left _ (capacity st good))
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective g inj

theorem erase (st : Stable m U b) (good : Detects m U b light) (low : Low m U F)
    (small : Fintype.card Q < 2 * m^(Fintype.card I+1))
    (h : Walk m U b q d a) (g : Walk m U b t d a) : F q = F t := by
  by_contra ne
  let w : Bool → Q := fun k => if k then t else q
  have paths : ∀ i, Walk m U b (F (w i)) d a := by
    intro i
    have pre : Walk m U b (w i) d a := by cases i <;> simp [w,h,g]
    simpa [red,pairing] using pre.join (evaluate low.1 (w i))
  have sep : Injective (F ∘ w) := by
    intro i j
    cases i <;> cases j <;> simp [w,ne,Ne.symm ne]
  exact small.not_ge (by simpa using multiplicity st good low w paths sep)

def Normalizes (m : ℕ) (U : Reader I Q) (b : Q) (F : Q → Q) : Prop :=
  ∀ {q t : Q} {d : Grid I} {a c : ZMod m}, Walk m U (F b) q d a →
    Walk m U (F b) t d c → (F q = F t ↔ a = c)

-- One word is used on both sides of either history. It is fixed before
-- any input arrives and is safe to repeat.
theorem synchronize (good : Detects m U b light)
    (small : Fintype.card Q < 2 * m^(Fintype.card I+1)) :
    ∃ f, Quiet m U f ∧ (∀ x, f (f x) = f x) ∧ Normalizes m U b f := by
  obtain ⟨f,low,idem⟩ := retract m U
  have st := stable_image low b
  have lit := inherit_light good (evaluate low.1 b)
  refine ⟨f,low.1,idem,?_⟩
  intro q t d a c h g
  constructor
  · intro eq
    have x : Walk m U (f b) (f q) d a := by
      simpa [pairing,red] using h.join (evaluate low.1 q)
    have y : Walk m U (f b) (f t) d c := by
      simpa [pairing,red] using g.join (evaluate low.1 t)
    rw [eq] at x
    exact same_place st lit x y
  · rintro rfl
    exact erase st lit low small h g

end Bound


-- The clock is restored after any reachable prefix, including open ones.
theorem common_tick (norm : Normalizes m U b F)
    (h : Walk m U (F b) q d a) (i j : I) :
    F (square U i q) = F (square U j q) :=
  (norm (h.join (square_path U i q)) (h.join (square_path U j q))).mpr rfl

theorem readback [NeZero m] (norm : Normalizes m U b F)
    (h : Walk m U (F b) q d a) (i : I) (n : ℕ) :
    F ((square U i)^[n] q) = F q ↔ m ∣ n := by
  have loop : Walk m U q ((square U i)^[n] q) 0 (n : ZMod m) := by
    induction n with
    | zero => simpa using Walk.idle (m:=m) (U:=U) q
    | succ n ih =>
      rw [iterate_succ_apply']
      simpa [pairing,red] using ih.join (square_path U i _)
  have path : Walk m U (F b) ((square U i)^[n] q) d (a+n) := by
    simpa [pairing,red] using h.join loop
  rw [norm path h,add_eq_left,ZMod.natCast_eq_zero_iff]

-- A private register means k possible neutral histories which stay
-- distinguishable internally under every common future word.
def Retains (k m : ℕ) (U : Reader I Q) (b : Q) : Prop :=
  ∃ w : Fin k → Q, (∀ j, Walk m U b (w j) 0 0) ∧
    ∀ {f d a}, Action m U f d a → Injective (f ∘ w)

theorem retained_cost [Fintype Q] [Nonempty I] [NeZero m] {k : ℕ} {light : Q → Prop}
    (st : Stable m U b) (good : Detects m U b light) (mem : Retains k m U b) :
    k * m^(Fintype.card I+1) ≤ Fintype.card Q := by
  obtain ⟨f,low⟩ := lowest m U
  obtain ⟨w,paths,sep⟩ := mem
  have changed (j : Fin k) := neutral (paths j) (evaluate low.1 (w j))
  simpa using multiplicity st good low w changed (sep low.1)

section Tagged
variable {k : ℕ}
abbrev Tagged (I : Type) (m k : ℕ) := Cell I m × ZMod k

-- Store the number of positive horizontal unit steps on one chosen
-- axis. For block moves take the positive part of that coordinate.
def counted (m k : ℕ) (i : I) : Reader I (Tagged I m k) where
  hor x s := ((meter I m).hor x s.1,s.2 + (x i).toNat)
  ver y s := ((meter I m).ver y s.1,s.2)

theorem projection {i : I} {s r : Tagged I m k} (h : Walk m (counted m k i) s r d a) :
    Walk m (meter I m) s.1 r.1 d a := by
  induction h with
  | idle => exact Walk.idle _
  | hor => exact Walk.hor _ _
  | ver => exact Walk.ver _ _
  | join _ _ ih ig => exact ih.join ig

theorem counted_correct (m k : ℕ) (i : I) :
    Detects m (counted m k i) ((0,0),0) (fun r => r.1.2 = 0) := by
  intro r a h
  exact achieves I m _ _ (projection h)

theorem counted_size [NeZero m] [NeZero k] :
    Fintype.card (Tagged I m k) = k * m^(Fintype.card I+1) := by
  rw [Fintype.card_prod,size,ZMod.card,mul_comm]

theorem faithful {i : I} {f g : Tagged I m k → Tagged I m k}
    (h : Walk m (parallel (counted m k i)) f g d a) (hf : Injective f) :
    Injective g := by
  induction h with
  | idle => exact hf
  | hor p x =>
    change Injective ((counted m k i).hor x ∘ p)
    apply Injective.comp _ hf
    rintro ⟨⟨u,v⟩,w⟩ ⟨⟨x',y⟩,z⟩
    simp [counted,meter]
  | ver p y =>
    change Injective ((counted m k i).ver y ∘ p)
    apply Injective.comp _ hf
    rintro ⟨⟨u,v⟩,w⟩ ⟨⟨x',y'⟩,z⟩
    simp [counted,meter]
    rintro ⟨⟨rfl,h⟩,rfl⟩
    simp_all
  | join _ _ ih ig => exact ig (ih hf)

theorem private_write (i : I) (s : Tagged I m k) (n : ℕ) :
    Walk m (counted m k i) s (s.1,s.2+n) 0 0 := by
  have step (r : Tagged I m k) :
      Walk m (counted m k i) r (r.1,r.2+1) 0 0 := by
    have w := (Walk.hor (m:=m) (U:=counted m k i) r (axis i)).join (Walk.hor _ (-axis i))
    have neg : red m (-axis i) = -red m (axis i) := by ext; simp [red]
    simpa [counted,meter,Prod.mk_add_mk,neg,show (0 : Grid I) = (0,0) from rfl,
      show axis i i = 1 by simp [axis],show red m (0 : I → ℤ) = 0 by ext; simp [red],
      show ∀ v : Vec I m, pairing v 0 = 0 by simp [pairing]] using w
  induction n with
  | zero => simpa using Walk.idle (m:=m) (U:=counted m k i) s
  | succ n ih => simpa [add_assoc] using neutral ih (step _)

theorem counted_retains [NeZero k] (i : I) (s : Tagged I m k) :
    Retains k m (counted m k i) s := by
  let w := fun j : Fin k => (s.1,s.2+j.val)
  have inj : Injective w := by
    intro u v h
    have e : (u.val : ZMod k) = v.val := add_left_cancel (congrArg Prod.snd h)
    apply Fin.ext
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt]
      using congrArg ZMod.val e
  exact ⟨w,fun j => private_write i s j.val,fun h => (faithful h injective_id).comp inj⟩

end Tagged


section Sharp
variable {k : ℕ}

theorem permutation_stable [Fintype Q] (h : ∀ g, Quiet m U g → Injective g)
    (x : Q) : Stable m U x := by
  have low : Low m U id := by
    refine ⟨Walk.idle _,fun g hg => ?_⟩
    exact card_image_le.trans (le_of_eq (card_image_iff.mpr (h g hg).injOn).symm)
  exact stable_image low x

theorem counted_stable [NeZero m] [NeZero k] (i : I) (s : Tagged I m k) :
    Stable m (counted m k i) s :=
  permutation_stable (fun _ hg => faithful hg injective_id) s

-- No fixed neutral word works at twice the minimum, even if it is
-- allowed to act before the histories begin as well as afterwards.
theorem obstruction (m : ℕ) (i : I) (s : Tagged I m 2) {f : Tagged I m 2 → Tagged I m 2}
    (h : Quiet m (counted m 2 i) f) : ¬ Normalizes m (counted m 2 i) s f := by
  intro norm
  obtain ⟨w,paths,sep⟩ := counted_retains i (f s)
  have e := (norm (paths 0) (paths 1)).mpr rfl
  have bad : (0 : Fin 2) = 1 := sep h e
  exact zero_ne_one bad

theorem different_ticks {i j : I} (ne : i ≠ j) (s : Tagged I m 2)
    {f : Tagged I m 2 → Tagged I m 2} (h : Action m (counted m 2 i) f d a) :
    f (square (counted m 2 i) i s) ≠ f (square (counted m 2 i) j s) := by
  intro eq
  have e := congrArg Prod.snd (faithful h injective_id eq)
  simp [square,counted,axis,ne] at e

end Sharp


-- A transient preparation can choose the hidden origin on the first
-- input. This costs one extra state. A later common word cannot erase
-- the offset, so a suffix alone is insufficient for raw histories.
section Transient

def fork (v : Vec I m) : Reader I (Option (Cell I m)) where
  hor x s := some ((meter I m).hor x (s.getD (0,0)))
  ver y s := some ((meter I m).ver y (s.getD (v,0)))

variable {v : Vec I m} {s t : Option (Cell I m)}

theorem simulate (h : Walk m (fork v) s t d a) :
    (s = t ∧ d = 0 ∧ a = 0) ∨
    ∃ x y, (s = some x ∨ (s = none ∧ x.2 = 0)) ∧ t = some y ∧
      Walk m (meter I m) x y d a := by
  induction h with
  | idle => exact Or.inl ⟨rfl,rfl,rfl⟩
  | hor r x =>
    exact Or.inr ⟨r.getD (0,0),_,by cases r <;> simp,rfl,Walk.hor _ _⟩
  | ver r y =>
    exact Or.inr ⟨r.getD (v,0),_,by cases r <;> simp,rfl,Walk.ver _ _⟩
  | join _ _ left right =>
    rcases left with ⟨rfl,rfl,rfl⟩ | ⟨x,y,hx,rfl,h⟩
    · simpa [pairing,red] using right
    rcases right with ⟨rfl,rfl,rfl⟩ | ⟨u,w,hu,rfl,g⟩
    · exact Or.inr ⟨x,y,hx,rfl,by simpa [pairing,red] using h⟩
    have eu : y = u := by simpa using hu
    subst u
    exact Or.inr ⟨x,w,hx,rfl,h.join g⟩

theorem fork_correct (v : Vec I m) :
    Detects m (fork v) none (fun r => (r.getD (0,0)).2 = 0) := by
  intro r a h
  rcases simulate h with ⟨rfl,_,rfl⟩ | ⟨x,y,hx,rfl,w⟩
  · simp
  have zero : x.2 = 0 := by simpa using hx
  simp [(transport w).2,zero,pairing,red]

theorem fork_size [NeZero m] :
    Fintype.card (Option (Cell I m)) = m^(Fintype.card I+1)+1 := by
  rw [Fintype.card_option,size]

theorem offset {x : Cell I m} (h : Walk m (fork v) (some x) t d a) :
    (t.getD (0,0)).1 = x.1 + red m d.1 := by
  rcases simulate h with ⟨rfl,rfl,rfl⟩ | ⟨u,w,hu,rfl,g⟩
  · ext; simp [red]
  have e : x = u := by simpa using hu
  subst u
  exact (transport g).1

theorem fork_survives (v : Vec I m) (ne : v ≠ 0) (i : I) :
    Retains 2 m (fork v) none := by
  let w : Fin 2 → Option (Cell I m) := fun j => some (if j=0 then 0 else v,0)
  refine ⟨w,?_,?_⟩
  · intro j
    have z : red m (0 : I → ℤ) = 0 := by ext; simp [red]
    have neg : red m (-axis i) = -red m (axis i) := by ext; simp [red]
    fin_cases j
    · have h := (Walk.hor (m:=m) (U:=fork v) none (axis i)).join (Walk.hor _ (-axis i))
      simpa [w,fork,meter,z,neg,Prod.mk_add_mk,show (0 : Grid I) = (0,0) from rfl,
        show ∀ u : Vec I m, pairing u 0 = 0 by simp [pairing]] using h
    · have h := (Walk.ver (m:=m) (U:=fork v) none (axis i)).join (Walk.ver _ (-axis i))
      have n : pairing v (red m (-axis i)) = -pairing v (red m (axis i)) := by
        simp [neg,pairing,sum_neg_distrib]
      simpa [w,fork,meter,z,n,Prod.mk_add_mk,show (0 : Grid I) = (0,0) from rfl,
        show ∀ u : Vec I m, pairing 0 u = 0 by simp [pairing]] using h
  · intro f d a h i j eq
    have read (k : Fin 2) : ((f (w k)).getD (0,0)).1 = (if k=0 then 0 else v) + red m d.1 :=
      offset (x:=(if k=0 then 0 else v,0)) (evaluate h (w k))
    have e := read i
    change f (w i) = f (w j) at eq
    rw [eq,read] at e
    fin_cases i <;> fin_cases j <;> simp_all

end Transient

end
end DeepThought.AreaReset
