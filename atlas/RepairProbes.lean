import RepairAccess

/-! A whole passive clock record need not identify any of the single-flip
responses. The physical intervention is always the same toggle. -/
namespace DeepThought.RepairProbes
open Finset Function DeepThought.RepairArchive DeepThought.RepairClock
open DeepThought.RepairEntry DeepThought.RepairAccess
open scoped Classical
noncomputable section

variable {H : Type} {N L : ℕ} {U : Gate H} {b : H} {c : H → ℕ}

def flip (x : Bool × H) := (!x.1,x.2)
def see (c : H → ℕ) (x : Bool × H) := (x.1,c x.2)

-- Each disjoint pair of hidden states can be switched independently.
def switchBit (S : Finset (Fin N)) (p : Fin N × Bool) :=
  (p.1,if p.1 ∈ S then !p.2 else p.2)

def switch (f : Fin N × Bool → H) (S : Finset (Fin N)) (h : H) : H :=
  if m : ∃ p, f p = h then f (switchBit S m.choose) else h

variable {f : Fin N × Bool → H}

theorem mapped (inj : Injective f) (S : Finset (Fin N)) (p : Fin N × Bool) :
    switch f S (f p) = f (switchBit S p) := by
  have m : ∃ q, f q = f p := ⟨p,rfl⟩
  rw [switch,dite_eq_left m,inj m.choose_spec]

theorem undo (inj : Injective f) (S : Finset (Fin N)) :
    Involutive (switch f S) := by
  intro h
  by_cases m : ∃ p, f p = h
  · obtain ⟨⟨i,d⟩,rfl⟩ := m
    rw [mapped inj,mapped inj]
    by_cases a : i ∈ S <;> simp [switchBit,a]
  simp [switch,m]

theorem steady (inj : Injective f) (same : ∀ i, c (f (i,false)) = c (f (i,true)))
    (S : Finset (Fin N)) (h : H) : c (switch f S h) = c h := by
  by_cases m : ∃ p, f p = h
  · obtain ⟨⟨i,d⟩,rfl⟩ := m
    rw [mapped inj]
    cases d <;> by_cases a : i ∈ S <;> simp [switchBit,a,same]
  simp [switch,m]

-- Relabel the mismatched half only. Thus a laboratory flip preserving
-- the actual hidden register has a different meaning in base coordinates.
def relabel (inj : Injective f) (S : Finset (Fin N)) : Gate H where
  toFun x := (x.1,if x.1 then switch f S x.2 else x.2)
  invFun x := (x.1,if x.1 then switch f S x.2 else x.2)
  left_inv := by rintro ⟨_|_,h⟩ <;> simp [undo inj S h]
  right_inv := by rintro ⟨_|_,h⟩ <;> simp [undo inj S h]

def variant (U : Gate H) (inj : Injective f) (S : Finset (Fin N)) :=
  ((relabel inj S).symm.trans U).trans (relabel inj S)

theorem passive (U : Gate H) (inj : Injective f) (S : Finset (Fin N))
    (x : Bool × H) (i : ℕ) :
    (variant U inj S)^[i] (relabel inj S x) = relabel inj S (U^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply',variant,Equiv.trans_apply,
      Equiv.trans_apply,Equiv.symm_apply_apply]

theorem unchanged (inj : Injective f) (same : ∀ i, c (f (i,false)) = c (f (i,true)))
    (S : Finset (Fin N)) (x : Bool × H) :
    see c (relabel inj S x) = see c x := by
  rcases x with ⟨_|_,h⟩ <;> simp [see,relabel,steady inj same]

theorem same_movie (U : Gate H) (inj : Injective f)
    (same : ∀ i, c (f (i,false)) = c (f (i,true)))
    (S : Finset (Fin N)) (b : H) (t : ℕ) :
    see c ((variant U inj S)^[t] (false,b)) = see c (U^[t] (false,b)) := by
  change see c ((variant U inj S)^[t] (relabel inj S (false,b))) = _
  rw [passive,unchanged inj same]

theorem physical_toggle (inj : Injective f) (S : Finset (Fin N)) (x : Bool × H) :
    (relabel inj S).symm (flip (relabel inj S x)) = (!x.1,switch f S x.2) := by
  rcases x with ⟨_|_,h⟩ <;> rfl

def after (U : Gate H) (b : H) (i t : ℕ) :=
  U^[t] (flip (U^[i] (false,b)))

theorem response (U : Gate H) (inj : Injective f)
    (same : ∀ i, c (f (i,false)) = c (f (i,true)))
    (S : Finset (Fin N)) (b : H) (i t : ℕ) :
    see c (after (variant U inj S) b i t) =
      see c (U^[t] (!((U^[i] (false,b)).1),switch f S (U^[i] (false,b)).2)) := by
  have start : (variant U inj S)^[i] (false,b) = relabel inj S (U^[i] (false,b)) :=
    passive U inj S (false,b) i
  rw [after,start,← physical_toggle inj S (U^[i] (false,b)),← unchanged inj same S
    (U^[t] _),← passive U inj S ((relabel inj S).symm _) t,Equiv.apply_symm_apply]

abbrev Store (N L : ℕ) := Node N L 1
def normal (L : ℕ) (i : Fin N) : Store N L :=
  ⟨(i.val,∅),in_tree.mpr ⟨i.isLt.le,legal.mpr (by simp),by simp [starts]⟩⟩

def depth (i : Fin N) := if i.val = 0 then N else i.val

theorem limits (i : Fin N) : 0 < depth i ∧ depth i ≤ N := by
  unfold depth
  split <;> omega

theorem depths : Injective (depth (N := N)) := by
  intro i j e
  apply Fin.ext
  unfold depth at e
  split_ifs at e <;> omega

def spent (wide : 2 ≤ L) (i : Fin N) : Store N L := by
  refine ⟨(depth i,{depth i-1}),in_tree.mpr ⟨(limits i).2,legal.mpr ⟨?_,by simp⟩,?_⟩⟩
  · intro j hj
    rw [mem_singleton.mp hj]
    have := (limits i).1
    omega
  · rintro ⟨le,m,_⟩
    rw [mem_singleton] at m
    omega

def pair (wide : 2 ≤ L) (p : Fin N × Bool) :=
  if p.2 then spent wide p.1 else normal L p.1

def phase (x : Store N L) := (N-x.val.1)%L

theorem disjoint_pairs (wide : 2 ≤ L) : Injective (pair (N := N) wide) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ e
  · have hi : i.val = j.val := congrArg (fun x => x.val.1) e
    exact Prod.ext (Fin.ext hi) rfl
  · have hi : ∅ = ({depth j-1} : Finset ℕ) := congrArg (fun x => x.val.2) e
    simp at hi
  · have hi : ({depth i-1} : Finset ℕ) = ∅ := congrArg (fun x => x.val.2) e
    simp at hi
  · have hi : depth i = depth j := congrArg (fun x => x.val.1) e
    exact Prod.ext (depths hi) rfl

theorem matched (wide : 2 ≤ L) (mult : L ∣ N) (i : Fin N) :
    phase (pair wide (i,false)) = phase (pair wide (i,true)) := by
  change (N-i.val)%L = (N-depth i)%L
  by_cases e : i.val = 0
  · simp [depth,e,Nat.mod_eq_zero_of_dvd mult]
  simp [depth,e]

variable {V : Gate (Store N L)}

theorem position (le : L ≤ N) (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (i : Fin N) : V^[i.val] (false,base N L 1) = (false,normal L i) := by
  have p : Run V i.val ∅ (base N L 1) (normal L i) := stored le rule (normal L i)
  exact no_flips p

-- A legitimate first flip is cleared at every prescribed instant.
theorem clears (pos : 0 < L) (le : L ≤ N) (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (i : Fin N) : (V (true,normal L i)).1 = false := by
  by_cases eq : i.val+1 = L
  · have a : V.symm (false,base N L 1) = (true,lead 1 le) := by rw [rule]; rfl
    have e : normal L i = lead 1 le :=
      Subtype.ext (Prod.ext (show i.val = L-1 by omega) rfl)
    rw [e,← V.symm_apply_eq.mp a]
  have mem : (i.val+1,{0}) ∈ tree N L 1 := by
    apply in_tree.mpr
    refine ⟨i.isLt,legal.mpr ⟨?_,by simp⟩,?_⟩
    · intro j hj
      simp [mem_singleton.mp hj]
    rintro ⟨lo,hit,_⟩
    rw [mem_singleton] at hit
    omega
  let z : Store N L := ⟨_,mem⟩
  have a : V.symm (false,z) = (true,normal L i) := by
    rw [rule,edgeIn,dite_eq_left (show 0 < z.val.1 by exact Nat.succ_pos _)]
    apply Prod.ext
    · simp [z]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change olderSet {0} = ∅
      simp [olderSet]
  rw [← V.symm_apply_eq.mp a]

-- With one flip already in the stored word, a second incoming one
-- cannot be the predecessor of any corrected output in this design.
theorem rejects (wide : 2 ≤ L) (le : L ≤ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) (i : Fin N) :
    (V (true,spent wide i)).1 = true := by
  by_contra bad
  let z := (V (true,spent wide i)).2
  have eq : V (true,spent wide i) = (false,z) := Prod.ext (by simpa using bad) rfl
  have e := V.symm_apply_eq.mpr eq.symm
  rw [rule,edgeIn] at e
  split at e
  · have lo : 0 ∈ z.val.2 := of_decide_eq_true (congrArg Prod.fst e)
    have mask : olderSet z.val.2 = {depth i-1} := congrArg (fun x => x.2.val.2) e
    have hi : depth i-1+1 ∈ z.val.2 := mem_olderSet.mp (by simp [mask])
    have bound : z.val.2.card ≤ 1 := (legal.mp (in_tree.mp z.property).2.1).2
    have absurd := card_le_one.mp bound _ lo _ hi
    omega
  · have mask : (∅ : Finset ℕ) = {depth i-1} := congrArg (fun x => x.2.val.2) e
    simp at mask

def machine (V : Gate (Store N L)) (wide : 2 ≤ L) (S : Finset (Fin N)) :=
  variant V (disjoint_pairs wide) S

theorem read_one (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (S : Finset (Fin N)) (i : Fin N) (t : ℕ) :
    see phase (after (machine V wide S) (base N L 1) i.val t) =
    see phase (V^[t] (true,if i ∈ S then spent wide i else normal L i)) := by
  rw [machine,response V (disjoint_pairs wide) (matched wide mult),position le rule]
  change see phase (V^[t] (true,switch (pair wide) S (pair wide (i,false)))) = _
  rw [mapped (disjoint_pairs wide)]
  by_cases m : i ∈ S <;> simp [switchBit,pair,m,normal]

theorem arbitrary_profile (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (S : Finset (Fin N)) (i : Fin N) :
    (after (machine V wide S) (base N L 1) i.val 1).1 = true ↔ i ∈ S := by
  have e := congrArg Prod.fst (read_one wide le mult rule S i 1)
  change (after (machine V wide S) (base N L 1) i.val 1).1 = (V (true,if i ∈ S then spent wide i else normal L i)).1 at e
  rw [e]
  by_cases m : i ∈ S
  · simp [m,rejects wide le rule]
  simp [m,clears (by omega : 0 < L) le rule]

theorem certified_clears (ok : Ready U c b N L 1) (i : Fin N) :
    (after U b i.val 1).1 = false := by
  obtain ⟨v,p,_⟩ := ok (i.val+1) i.isLt {0} (legal.mpr (by simp))
  have last := (inverse_path p).2 0 (Nat.succ_pos _)
  have on' : label U v = true := by simpa using last
  have start := (inverse_path p).1
  rw [iterate_succ_apply] at start
  have clean : Run U i.val ∅ b (past U v) := by
    apply build_path start
    intro j lt
    rw [← iterate_succ_apply (past U) j v,(inverse_path p).2 _ (by omega)]
    simp
  have eq : U.symm (false,v) = (true,past U v) := Prod.ext on' rfl
  rw [after,no_flips clean]
  change (U (true,past U v)).1 = false
  rw [← U.symm_apply_eq.mp eq]

theorem empty_switch (f : Fin N × Bool → H) (h : H) : switch f ∅ h = h := by
  unfold switch
  split
  · rename_i m
    simpa [switchBit] using m.choose_spec
  rfl

theorem working (wide : 2 ≤ L) (V : Gate (Store N L)) : machine V wide ∅ = V := by
  have e : relabel (disjoint_pairs (N := N) wide) ∅ = Equiv.refl (Bool × Store N L) := by
    ext x <;> simp [relabel,empty_switch]
  rw [machine,variant,e]
  rfl

theorem only_good (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) (S : Finset (Fin N)) :
    Ready (machine V wide S) phase (base N L 1) N L 1 ↔ S = ∅ := by
  constructor
  · intro ok
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact Bool.false_ne_true ((certified_clears ok i).symm.trans
      ((arbitrary_profile wide le mult rule S i).mpr hi))
  · rintro rfl
    rw [working]
    exact ready_tree (by omega) le rule

-- Give the auditor even more power than the experiment requires. It
-- can select any hidden state in the base coordinates and learn the
-- exact state that a toggle reaches. Waiting in those coordinates uses
-- the common base dynamics and the common readout.
inductive Audit (H : Type) where
  | done (verdict : Bool)
  | ask (x : H) (next : H → Audit H)

def Audit.run (g : H → H) : Audit H → Bool × List H
  | .done a => (a,[])
  | .ask x next =>
    let result := (next (g x)).run g
    (result.1,x :: result.2)

theorem replay (a : Audit H) (g : H → H) (fix : ∀ x ∈ (a.run id).2, g x = x) :
    a.run g = a.run id := by
  induction a with
  | done v => rfl
  | ask x next ih =>
    have e : g x = x := fix _ (by simp [Audit.run])
    have rest : ∀ z ∈ ((next x).run id).2, g z = z := by
      intro z hz
      exact fix z (by simp [Audit.run,hz])
    simp [Audit.run,e,ih x rest]

def tag (f : Fin N × Bool → H) (x : H) : Option (Fin N) :=
  if m : ∃ p, f p = x then some m.choose.1 else none

theorem unused (x : H) (i : Fin N) (absent : tag f x ≠ some i) :
    switch f {i} x = x := by
  by_cases m : ∃ p, f p = x
  · rw [tag,dite_eq_left m] at absent
    have ne : m.choose.1 ≠ i := fun e => absent (congrArg some e)
    rw [switch,dite_eq_left m]
    have e : switchBit {i} m.choose = m.choose := by simp [switchBit,ne]
    rw [e,m.choose_spec]
  simp [switch,m]

theorem audit_lower (a : Audit H)
    (correct : ∀ S, (a.run (switch f S)).1 = true ↔ S = ∅) :
    N ≤ (a.run id).2.length := by
  have accepts : (a.run id).1 = true := by
    have e : switch f ∅ = id := funext (empty_switch f)
    have h := (correct ∅).mpr rfl
    rwa [e] at h
  let visits := (a.run id).2
  have all : (univ : Finset (Fin N)).image some ⊆ visits.toFinset.image (tag f) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    by_contra miss
    have fix : ∀ x ∈ (a.run id).2, switch f {i} x = x := by
      intro x hx
      apply unused
      intro eq
      exact miss (mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,eq⟩)
    have bad := correct {i}
    rw [replay a _ fix,accepts] at bad
    simp at bad
  have h := (card_le_card all).trans (card_image_le.trans (List.toFinset_card_le visits))
  rwa [card_image_of_injective _ (show Injective (@some (Fin N)) from fun _ _ e => Option.some.inj e),card_univ,Fintype.card_fin] at h

theorem exact_audit (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) (a : Audit (Store N L))
    (valid : ∀ S, (a.run (switch (pair wide) S)).1 = true ↔
      Ready (machine V wide S) phase (base N L 1) N L 1) :
    N ≤ (a.run id).2.length := by
  apply audit_lower (f := pair (N := N) wide)
  intro S
  exact (valid S).trans (only_good wide le mult rule S)

theorem sufficient (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) (S : Finset (Fin N)) :
    Ready (machine V wide S) phase (base N L 1) N L 1 ↔
      ∀ i : Fin N, (after (machine V wide S) (base N L 1) i.val 1).1 = false := by
  refine ⟨fun ok => certified_clears ok,fun pass => ?_⟩
  apply (only_good wide le mult rule S).mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact Bool.false_ne_true ((pass i).symm.trans
    ((arbitrary_profile wide le mult rule S i).mpr hi))

theorem family (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N) :
    ∃ V : Gate (Store N L), (∀ x, V.symm (false,x) = edgeIn le x) ∧
      (∀ y, y ∈ cycle V.symm (false,base N L 1)) ∧
      ∀ S : Finset (Fin N),
        (∀ t, see phase ((machine V wide S)^[t] (false,base N L 1)) =
          see phase (V^[t] (false,base N L 1))) ∧
        (∀ i : Fin N, (after (machine V wide S) (base N L 1) i.val 1).1 = true ↔ i ∈ S) ∧
        (Ready (machine V wide S) phase (base N L 1) N L 1 ↔ S = ∅) := by
  obtain ⟨V,rule,all⟩ := single_cycle 1 (by omega : 0 < L) le
  exact ⟨V,rule,all,fun S =>
    ⟨same_movie V (disjoint_pairs wide) (matched wide mult) S (base N L 1),
     arbitrary_profile wide le mult rule S,only_good wide le mult rule S⟩⟩


-- The broken devices have no alternative ready state elsewhere on the
-- same visible cycle. Consecutive clear states consume stored length.
theorem longer (le : L ≤ N) (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (x y : Store N L) (step : V (false,x) = (false,y)) :
    y.val.1 = x.val.1 + 1 := by
  have e := V.symm_apply_eq.mpr step.symm
  rw [rule,edgeIn] at e
  split at e
  · have eq : y.val.1-1 = x.val.1 := congrArg (fun p => p.2.val.1) e
    omega
  · exact (Bool.false_ne_true (congrArg Prod.fst e.symm)).elim

theorem candidate (wide : 2 ≤ L) (le : L ≤ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (S : Finset (Fin N)) (z : Store N L)
    (ok : Ready (machine V wide S) phase z N L 1) : z = base N L 1 := by
  have clean (t : ℕ) (ht : t ≤ N) : (V^[t] (false,z)).1 = false := by
    obtain ⟨h,p,_⟩ := ok t ht ∅ (legal.mpr (by simp))
    have eq := no_flips p
    change (variant V (disjoint_pairs wide) S)^[t]
      (relabel (disjoint_pairs wide) S (false,z)) = (false,h) at eq
    rw [passive] at eq
    exact congrArg Prod.fst eq
  have walk (t : ℕ) (ht : t ≤ N) :
      (V^[t] (false,z)).2.val.1 = z.val.1 + t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let u := V^[t] (false,z)
      let v := V^[t+1] (false,z)
      have a : u = (false,u.2) := Prod.ext (clean t (by omega)) rfl
      have d : v = (false,v.2) := Prod.ext (clean (t+1) ht) rfl
      have step : V (false,u.2) = (false,v.2) := by
        rw [← a,← d]
        exact (iterate_succ_apply' V t (false,z)).symm
      exact (longer le rule u.2 v.2 step).trans (by
        change (V^[t] (false,z)).2.val.1 + 1 = _
        rw [ih (by omega),Nat.add_assoc])
  have bound : (V^[N] (false,z)).2.val.1 ≤ N :=
    (in_tree.mp (V^[N] (false,z)).2.property).1
  rw [walk N le_rfl] at bound
  exact zero_node z (by omega)

theorem anywhere (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) (S : Finset (Fin N)) :
    (∃ z, Ready (machine V wide S) phase z N L 1) ↔ S = ∅ := by
  constructor
  · rintro ⟨z,ok⟩
    rw [candidate wide le rule S z ok] at ok
    exact (only_good wide le mult rule S).mp ok
  exact fun e => ⟨_, (only_good wide le mult rule S).mpr e⟩

-- A different profile always specifies a different physical permutation.
theorem distinct_devices (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) :
    Injective (machine V wide) := by
  intro S T e
  ext i
  rw [← arbitrary_profile wide le mult rule S,← arbitrary_profile wide le mult rule T,e]

theorem profile_count (wide : 2 ≤ L) (le : L ≤ N) (mult : L ∣ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x) :
    (univ.image (machine V wide)).card = 2^N := by
  rw [card_image_of_injective _ (distinct_devices wide le mult rule)]
  simp


-- In the one-cycle realisation no experimental reset is needed. For
-- each timing there is a common waiting time after every passing probe.
theorem no_reset (wide : 2 ≤ L) (le : L ≤ N)
    (rule : ∀ x, V.symm (false,x) = edgeIn le x)
    (all : ∀ y, y ∈ cycle V.symm (false,base N L 1)) (i : Fin N) :
    ∃ k : ℕ, 0 < k ∧ ∀ S : Finset (Fin N), i ∉ S →
      after (machine V wide S) (base N L 1) i.val k = (false,base N L 1) := by
  let a := (false,base N L 1)
  let y := (true,normal L i)
  obtain ⟨t,e⟩ := visit.mp (all (V y))
  have back : V^[t] (V y) = a := by
    rw [← e]
    exact (show LeftInverse V V.symm from V.apply_symm_apply).iterate t a
  refine ⟨t+1,by omega,fun S pass => ?_⟩
  have start : (machine V wide S)^[i.val] a = (false,normal L i) := by
    have eq := passive V (disjoint_pairs wide) S a i.val
    rw [position le rule i] at eq
    exact eq
  have fixed : relabel (disjoint_pairs wide) S y = y := by
    change (true,switch (pair wide) S (pair wide (i,false))) = _
    rw [mapped (disjoint_pairs wide)]
    simp [switchBit,pass,pair,y]
  change (machine V wide S)^[t+1] (flip ((machine V wide S)^[i.val] a)) = a
  rw [start]
  change (variant V (disjoint_pairs wide) S)^[t+1] y = a
  rw [← fixed,passive,iterate_succ_apply,back]
  rfl

end
end DeepThought.RepairProbes
