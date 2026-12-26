import atlas.RecordKnot

namespace DeepThought.KnotRecovery
open Finset Function RecordKnot RecordKnot.Site

-- Equal past and present at preparation place no restriction on the two
-- later layers seen strictly inside the wavefront.
def agree (r : ℕ) (x y : World) :=
  ∀ v, depth v < r → x.1 v = y.1 v ∧ x.2 v = y.2 v

def quiet (r : ℕ) (x : Field) := ∀ v, depth v < r → x v = false

theorem near_local (n : ℕ) (x y : Field) (h : ∀ v, depth v < n+1 → x v = y v)
    (v : Site) (hv : depth v < n) : near x v = near y v := by
  cases v with
  | root =>
    rw [depth] at hv
    have c (i : Fin 4) := h (branch i []) (by simp [depth]; omega)
    rw [near,near,c,c,c,c]
  | branch i w =>
    rw [depth] at hv
    have p := h (parent i w) (by rw [parent_depth]; omega)
    have c (j : Fin 3) := h (branch i (j :: w)) (by rw [depth,List.length_cons]; omega)
    rw [near,near,p,c,c,c]

theorem light (r t : ℕ) (x y : World) (h : agree (r+t) x y) :
    agree r ((step^[t]) x) ((step^[t]) y) := by
  induction t generalizing r with
  | zero => exact h
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have e := ih (r+1) (by rw [show r+1+t = r+(t+1) by omega]; exact h)
    intro v hv
    obtain ⟨a,b⟩ := e v (by omega)
    have c := near_local r _ _ (fun i hi => (e i hi).2) v hv
    exact ⟨b,congrArg₂ xor a c⟩

-- Send a correction down one distinguished child per vertex. The choice
-- of child is a proof device, never used by the dynamics.
def send (d : Fin 3) (x : Field) : Field
  | root => false
  | branch i [] => if i = d.castSucc then x root else false
  | branch i (j :: w) => if j = d then x (branch i w) else false

theorem farther (d : Fin 3) (k : ℕ) (x : Field) (h : quiet k x) : quiet (k+1) (send d x) := by
  rintro (_|⟨i,(_|⟨j,w⟩)⟩) e
  · rfl
  · simp only [depth,List.length_nil] at e
    simp [send,h root (by rw [depth]; omega)]
  · simp only [depth,List.length_cons] at e
    simp [send,h (branch i w) (by rw [depth]; omega)]

theorem return_bit (d : Fin 3) (k : ℕ) (x : Field) (h : quiet k x) (v : Site) (hv : depth v ≤ k) :
    near (send d x) v = x v := by
  cases v with
  | root => fin_cases d <;> simp [near,send,parity]
  | branch i w =>
    rw [depth] at hv
    have empty := farther d k x h (parent i w) (by rw [parent_depth]; omega)
    rw [near,empty]
    fin_cases d <;> simp [send,parity]

-- The route records the last t child choices. Shallow sites cannot
-- receive a t-level correction, regardless of the padding used here.
def digit : Site → Fin 3
  | root => 0
  | branch i [] => ⟨i.val % 3,by omega⟩
  | branch _ (j::_) => j

def up : Site → Site
  | root => root
  | branch i w => parent i w

def route : ℕ → Site → List (Fin 3)
  | 0, _ => []
  | t+1, v => digit v :: route t (up v)

def write (q : List (Fin 3)) (x : Field) := q.foldr send x

theorem sent (d : Fin 3) (x : Field) (v : Site) (e : send d x v = true) :
    digit v = d ∧ x (up v) = true ∧ depth v = depth (up v) + 1 := by
  cases v with
  | root => contradiction
  | branch i w =>
    cases w with
    | nil =>
      simp only [send] at e
      by_cases u : i = d.castSucc
      · subst i
        simp only [digit,up,parent,depth,List.length_nil,Fin.val_castSucc]
        exact ⟨Fin.ext (Nat.mod_eq_of_lt d.isLt),by simpa using e,trivial⟩
      · simp [u] at e
    | cons j w =>
      by_cases u : j = d
      · subst j
        exact ⟨rfl,by simpa [send,up,parent] using e,rfl⟩
      · simp [send,u] at e

theorem located (q : List (Fin 3)) (x : Field) (v : Site) (e : write q x v = true) :
    q.length ≤ depth v ∧ route q.length v = q := by
  induction q generalizing v with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons d q ih =>
    obtain ⟨u,a,b⟩ := sent d (write q x) v e
    obtain ⟨l,r⟩ := ih _ a
    rw [List.length_cons,route,u,r,b]
    exact ⟨Nat.succ_le_succ l,rfl⟩

-- Push a correction along any chosen route. At observation all the
-- effect is on its designated sites, and only in the first layer.
theorem correction (q : List (Fin 3)) (k : ℕ) (x : Field) (h : quiet k x) :
    ∃ z : World, (∀ v, depth v ≤ k → z.1 v = x v ∧ z.2 v = false) ∧
      (step^[q.length]) z = (write q x,fun _ => false) := by
  induction q using List.reverseRecOn generalizing k x with
  | nil => exact ⟨(x,fun _ => false),fun _ _ => ⟨rfl,rfl⟩,rfl⟩
  | append_singleton q d ih =>
    obtain ⟨z,a,b⟩ := ih (k+1) (send d x) (farther d _ _ h)
    refine ⟨step.symm z,?_,?_⟩
    · intro v hv
      obtain ⟨e,f⟩ := a v (by omega)
      have c := near_local (k+1) z.1 (send d x) (fun i hi => (a i (by omega)).1) v (by omega)
      change xor (z.2 v) (near z.1 v) = x v ∧ z.1 v = false
      rw [f,c,return_bit d k x h v hv,e,farther d k x h v (by omega)]
      simp
    · simp only [List.length_append,List.length_singleton,iterate_succ_apply,
        Equiv.apply_symm_apply,b,write,List.foldr_append,List.foldr_cons,List.foldr_nil]

theorem run_add (x y : World) (t : ℕ) :
    (step^[t]) (combine x y) = combine ((step^[t]) x) ((step^[t]) y) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate_succ_apply',ih,RecordKnot.linear]

-- Fix successively deeper differences at preparation. Each correction
-- disappears beyond the inspection region at the time of observation.
theorem unwind (t : ℕ) (z : World) : (step^[t]) ((step.symm^[t]) z) = z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply step,iterate_succ_apply' step.symm,Equiv.apply_symm_apply,ih]

theorem repair (q : List (Fin 3)) (k : ℕ) (target : World) :
    ∃ z : World, (∀ v, depth v < k → z.1 v = z.2 v) ∧
      ∀ v, (depth v < q.length ∨ route q.length v ≠ q) →
        ((step^[q.length]) z).1 v = target.1 v ∧ ((step^[q.length]) z).2 v = target.2 v := by
  induction k with
  | zero =>
    refine ⟨(step.symm^[q.length]) target,fun _ e => by omega,?_⟩
    rw [unwind]
    exact fun _ _ => ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨z,a,b⟩ := ih
    have h : quiet k (add z.1 z.2) := by
      intro v hv
      simp [add,a v hv]
    obtain ⟨u,fixup,clr⟩ := correction q k _ h
    refine ⟨combine z u,?_,?_⟩
    · intro v hv
      obtain ⟨p,q⟩ := fixup v (by omega)
      simp only [combine,add,p,q]
      cases z.1 v <;> cases z.2 v <;> rfl
    · rw [run_add]
      intro v hv
      obtain ⟨p,r⟩ := b v hv
      have none : write q (add z.1 z.2) v = false := by
        by_contra! pos
        obtain ⟨l,e⟩ := located q (add z.1 z.2) v (by simpa using pos)
        exact hv.elim (fun lt => (not_lt.mpr l) lt) (fun d => d e)
      simp [clr,combine,add,none,p,r]

theorem free_route (t : ℕ) (U : Finset Site) (size : U.card < 3^t) :
    ∃ q ∈ words t, ∀ v ∈ U, route t v ≠ q := by
  have h : ¬words t ⊆ U.image (route t) := by
    intro e
    have a := (card_le_card e).trans card_image_le
    rw [word_count] at a
    omega
  obtain ⟨q,m,n⟩ := not_subset.mp h
  exact ⟨q,m,fun v hv e => n (mem_image.mpr ⟨v,hv,e⟩)⟩

theorem prescribe (t : ℕ) (U : Finset Site) (size : U.card < 3^t) (target : World) :
    ∃ x : Field, agree t ((step^[t]) (x,x)) target ∧
      ∀ v ∈ U, ((step^[t]) (x,x)).1 v = target.1 v ∧ ((step^[t]) (x,x)).2 v = target.2 v := by
  obtain ⟨q,m,avoid⟩ := free_route t U size
  have len := (word_spec t q).mp m
  let R := t + U.sup depth + 1
  obtain ⟨z,e,h⟩ := repair q (R+t) target
  rw [len] at h
  have a : agree (R+t) (z.1,z.1) z := fun v hv => ⟨rfl,e v hv⟩
  have both (v : Site) (hv : depth v < R) (ok : depth v < t ∨ route t v ≠ q) := by
    obtain ⟨l,r⟩ := light R t _ _ a v hv
    exact And.intro (l.trans (h v ok).1) (r.trans (h v ok).2)
  refine ⟨z.1,fun v hv => both v (by unfold R; omega) (Or.inl hv),fun v hv => ?_⟩
  have lo : depth v ≤ U.sup depth := le_sup hv
  exact both v (by unfold R; omega) (Or.inr (avoid v hv))

theorem realise (t : ℕ) (target : World) :
    ∃ x : Field, agree t ((step^[t]) (x,x)) target := by
  obtain ⟨x,e,_⟩ := prescribe t ∅ (by simp) target
  exact ⟨x,e⟩

-- Ring sums in the binary field. A radial sum of the neighbour map
-- telescopes because each non-root parent has an odd number of children.
abbrev Bit := ZMod 2
def bit (b : Bool) : Bit := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem twice (a : Bit) : a + a = 0 := by revert a; decide

theorem bit_four (a b c d : Bool) :
    bit (parity a b c d) = bit a + bit b + bit c + bit d := by
  simp only [parity,bit_xor,add_assoc]

def ringSum (k : ℕ) (x : Field) := ∑ v ∈ ringAt k, bit (x v)

theorem unfold_ring (k : ℕ) (f : Site → Bit) :
    (∑ v ∈ ringAt k, f v) = ∑ i : Fin 4, ∑ w ∈ words k, f (branch i w) := by
  have inj : Injective (fun p : Fin 4 × List (Fin 3) => branch p.1 p.2) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  rw [ringAt,sum_image inj.injOn,sum_product]

theorem unfold_words (k : ℕ) (f : List (Fin 3) → Bit) :
    (∑ w ∈ words (k+1), f w) = ∑ w ∈ words k, (f (0::w) + f (1::w) + f (2::w)) := by
  have inj : Injective (fun p : Fin 3 × List (Fin 3) => p.1 :: p.2) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  rw [words,sum_image inj.injOn,sum_product,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Fin.sum_univ_succ,add_assoc]

theorem centre (x : Field) : bit (near x root) = ringSum 0 x := by
  unfold ringSum
  rw [unfold_ring,near,bit_four]
  simp [words,Fin.sum_univ_succ,add_assoc]

def parentSum (k : ℕ) (x : Field) :=
  ∑ i : Fin 4, ∑ w ∈ words k, bit (x (parent i w))

theorem parent_zero (x : Field) : parentSum 0 x = 0 := by
  simp only [parentSum,words,sum_singleton,parent,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp [twice]

theorem parent_succ (k : ℕ) (x : Field) : parentSum (k+1) x = ringSum k x := by
  unfold parentSum ringSum
  rw [unfold_ring]
  apply sum_congr rfl
  intro i _
  rw [unfold_words]
  simp [parent,twice]

theorem flux (k : ℕ) (x : Field) :
    ringSum k (near x) = parentSum k x + ringSum (k+1) x := by
  unfold ringSum parentSum
  rw [unfold_ring,unfold_ring,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [unfold_words,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [near,bit_four,add_assoc]

def band (n : ℕ) (x : Field) :=
  ∑ v ∈ sites n, if depth v % 2 = n % 2 then bit (x v) else 0

theorem radial_split (n : ℕ) (f : Site → Bit) :
    (∑ v ∈ sites (n+1), f v) = (∑ v ∈ sites n, f v) + (∑ v ∈ ringAt n, f v) := by
  rw [sites,sum_union]
  rw [disjoint_left]
  intro v h e
  rw [sites_spec] at h
  rw [ring_spec] at e
  omega

theorem band_two (n : ℕ) (x : Field) : band (n+2) x = band n x + ringSum (n+1) x := by
  unfold band ringSum
  rw [radial_split,radial_split]
  have b (v : Site) (hv : v ∈ ringAt n) : depth v % 2 ≠ (n+2)%2 := by
    rw [ring_spec] at hv
    omega
  have a : (n+2)%2 = n%2 := by omega
  have z : (∑ v ∈ ringAt n, if depth v % 2 = (n+2)%2 then bit (x v) else (0:Bit)) = 0 :=
    sum_eq_zero fun v hv => ite_eq_right (b v hv)
  rw [z,add_zero]
  congr 1
  · rw [a]
  · exact sum_congr rfl fun v hv => ite_eq_left (by rw [(ring_spec _ _).mp hv])

theorem telescope (n : ℕ) (x : Field) : band n (near x) = ringSum n x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [band,sites,depth] using centre x
  | one =>
    have b : band 1 (near x) = ringSum 0 (near x) := by
      unfold band ringSum
      rw [radial_split]
      have empty : (∑ v ∈ sites 0, if depth v % 2 = 1%2 then bit (near x v) else 0) = 0 := by
        simp [sites,depth]
      rw [empty,zero_add]
      exact sum_congr rfl fun v hv => ite_eq_left (by rw [(ring_spec _ _).mp hv])
    rw [b,flux,parent_zero,zero_add]
  | more n ih _ =>
    rw [band_two,ih,flux,parent_succ,← add_assoc,twice,zero_add]

-- Exactly one of the two physical channels per site enters the readout.
def tap (n : ℕ) (y : World) (v : Site) :=
  if depth v % 2 = n % 2 then y.1 v else y.2 v

def decode (n : ℕ) (y : World) := ∑ v ∈ sites n, bit (tap n y v)

theorem across (n : ℕ) (z : World) (v : Site) :
    bit (tap (n+1) (step z) v) =
      bit (tap n z v) + if depth v % 2 = n % 2 then bit (near z.2 v) else 0 := by
  by_cases e : depth v % 2 = n % 2
  · have a : depth v % 2 ≠ (n+1) % 2 := by omega
    rw [tap,ite_eq_right a,tap,ite_eq_left e,ite_eq_left e]
    exact bit_xor _ _
  · have a : depth v % 2 = (n+1) % 2 := by omega
    rw [tap,ite_eq_left a,tap,ite_eq_right e,ite_eq_right e,add_zero]
    rfl

theorem descend (n : ℕ) (z : World) : decode (n+1) (step z) = decode n z := by
  have i : (∑ v ∈ sites n, bit (tap (n+1) (step z) v)) = decode n z + band n (near z.2) := by
    simp only [across,sum_add_distrib,decode,band]
  have o : (∑ v ∈ ringAt n, bit (tap (n+1) (step z) v)) = ringSum n z.2 := by
    refine sum_congr rfl fun v hv => ?_
    rw [tap,ite_eq_left (by rw [(ring_spec _ _).mp hv])]
    rfl
  rw [decode,radial_split,i,o,telescope,add_assoc,twice,add_zero]

theorem recover (n : ℕ) (z : World) :
    decode n ((step^[n+1]) z) = bit (z.2 root) := by
  induction n with
  | zero =>
    change decode 0 (step z) = _
    simp [decode,sites,tap,depth,step]
  | succ n ih => rw [iterate_succ_apply' step (n+1),descend,ih]

theorem confined (n : ℕ) (x y : World) (h : agree (n+1) x y) :
    decode n x = decode n y := by
  apply sum_congr rfl
  intro v hv
  rw [sites_spec] at hv
  obtain ⟨a,b⟩ := h v (by omega)
  simp [tap,a,b]

-- Every admissible observed pair fixes its source bit. Every requested
-- pair on the inspected ball is also realised by some matched preparation.
theorem exact_pair (n : ℕ) (target : World) :
    ∃ x : Field, agree (n+1) ((step^[n+1]) (x,x)) target ∧ bit (x root) = decode n target := by
  obtain ⟨x,h⟩ := realise (n+1) target
  exact ⟨x,h,(recover n (x,x)).symm.trans (confined n _ _ h)⟩

-- A local indistinguishability witness flips just one designated channel.
def toggle (n : ℕ) (y : World) (s : Site) : World :=
  (fun v => if v = s ∧ depth v % 2 = n % 2 then !(y.1 v) else y.1 v,
   fun v => if v = s ∧ depth v % 2 ≠ n % 2 then !(y.2 v) else y.2 v)

theorem toggled (n : ℕ) (y : World) (s v : Site) :
    bit (tap n (toggle n y s) v) = bit (tap n y v) + if v = s then 1 else 0 := by
  have neg (b : Bool) : bit (!b) = bit b + 1 := by cases b <;> decide
  by_cases u : v = s
  · subst v
    by_cases p : depth s % 2 = n % 2 <;> simp [tap,toggle,p,neg]
  · simp [tap,toggle,u]

theorem flipped (n : ℕ) (y : World) (s : Site) (hs : s ∈ sites n) :
    decode n (toggle n y s) = decode n y + 1 := by
  simp only [decode,toggled,sum_add_distrib,sum_ite_eq',hs,ite_true]

-- Even a scattered set of exterior probes cannot cover all routes.
theorem blind (n : ℕ) (U : Finset Site) (size : (U \ sites n).card < 3^(n+1))
    (s : Site) (hs : s ∈ sites n) (miss : s ∉ U) (x : Field) :
    ∃ y : Field, y root ≠ x root ∧
      agree (n+1) ((step^[n+1]) (y,y)) (toggle n ((step^[n+1]) (x,x)) s) ∧
      ∀ v ∈ U, ((step^[n+1]) (y,y)).1 v = ((step^[n+1]) (x,x)).1 v ∧
               ((step^[n+1]) (y,y)).2 v = ((step^[n+1]) (x,x)).2 v := by
  obtain ⟨y,h,k⟩ := prescribe (n+1) _ size (toggle n ((step^[n+1]) (x,x)) s)
  refine ⟨y,?_,h,?_⟩
  · have e := confined n _ _ h
    rw [recover,flipped _ _ _ hs,recover] at e
    change bit (y root) = bit (x root) + 1 at e
    intro a
    rw [a] at e
    exact one_ne_zero (add_left_cancel ((add_zero (bit (x root))).trans e)).symm
  · intro v hv
    have ne : v ≠ s := fun eq => miss (eq ▸ hv)
    have eq := if inner : v ∈ sites n then h v (Nat.lt_succ_of_le ((sites_spec n v).mp inner))
               else k v (mem_sdiff.mpr ⟨hv,inner⟩)
    simpa only [toggle,ne,false_and,ite_false] using eq

-- This implication quantifies over arbitrary decoders, including nonlinear
-- ones. Even observing both channels at all other sites cannot replace s.
def determines (n : ℕ) (U : Finset Site) :=
  ∀ x y : Field, (∀ s ∈ U,
      ((step^[n+1]) (x,x)).1 s = ((step^[n+1]) (y,y)).1 s ∧
      ((step^[n+1]) (x,x)).2 s = ((step^[n+1]) (y,y)).2 s) →
    x root = y root

theorem necessary (n : ℕ) (U : Finset Site) (size : (U \ sites n).card < 3^(n+1))
    (d : determines n U) : sites n ⊆ U := by
  intro s hs
  by_contra miss
  obtain ⟨y,e,_,h⟩ := blind n U size s hs miss (fun _ => false)
  exact e (d y _ h)

theorem minimum (n : ℕ) (U : Finset Site) (d : determines n U) :
    2 * 3^n ≤ U.card + 1 := by
  have c := sites_count n
  by_cases a : (U \ sites n).card < 3^(n+1)
  · have b := card_le_card (necessary n U a d)
    omega
  · have b := card_le_card (sdiff_subset : U \ sites n ⊆ U)
    rw [pow_succ] at a
    omega

theorem sufficient (n : ℕ) : determines n (sites n) := by
  intro x y eq
  have h : agree (n+1) ((step^[n+1]) (x,x)) ((step^[n+1]) (y,y)) :=
    fun v hv => eq v ((sites_spec n v).mpr (by omega))
  have a := confined n _ _ h
  rw [recover,recover] at a
  change bit (x root) = bit (y root) at a
  cases hx : x root <;> cases hy : y root <;> simp [bit,hx,hy] at *

-- An edge has two endpoints at level zero. Every vertex has one
-- neighbour a level closer (the other endpoint at zero) and three
-- neighbours one level farther. The update itself is unchanged.
def level : Site → ℕ
  | root => 0
  | branch i w => if i = 0 then w.length else w.length + 1

theorem edge_parity (f : ℕ → Bool) (v : Site) :
    near (fun v => f (level v)) v = xor (f (level v - 1)) (f (level v + 1)) := by
  have same (a b : Bool) : parity a b b b = xor a b := by
    cases a <;> cases b <;> rfl
  cases v with
  | root => exact same (f 0) (f 1)
  | branch i w =>
    have p : level (parent i w) = level (branch i w) - 1 := by
      cases w <;> by_cases h : i = 0 <;> simp [parent,level,h]
    have c (d : Fin 3) : level (branch i (d::w)) = level (branch i w) + 1 := by
      by_cases h : i = 0 <;> simp [level,h]
    rw [near,p,c,c,c,same]

def holes (n : ℕ) : Field := fun v => decide (level v ≠ n)

theorem hole_step (n : ℕ) :
    step (holes (n-1),holes n) = (holes n,holes (n+1)) := by
  refine Prod.ext rfl ?_
  funext v
  change xor (holes (n-1) v) (near (holes n) v) = holes (n+1) v
  rw [show near (holes n) v = _ from edge_parity (fun d => decide (d ≠ n)) v]
  apply Bool.eq_iff_iff.mpr
  have split (a b : Bool) : xor a b = true ↔
      (a = true ∧ ¬ b = true) ∨ (¬ a = true ∧ b = true) := by
    cases a <;> cases b <;> decide
  simp only [holes,split,decide_eq_true_eq]
  omega

theorem moving_holes (n : ℕ) :
    (step^[n+1]) (holes 0,holes 0) = (holes n,holes (n+1)) := by
  induction n with
  | zero => exact hole_step 0
  | succ n ih => rw [iterate_succ_apply' _ (n+1),ih]; exact hole_step (n+1)

-- A fixed two-site change to the matched preparation escapes every
-- observer that stays strictly behind the inner of its two fronts.
def full : Field := fun _ => true

theorem full_fixed (k : ℕ) : (step^[k]) (full,full) = (full,full) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih]; exact RecordKnot.constant true

def twin (x : Field) := add x (add full (holes 0))

theorem twin_root (x : Field) : twin x root = !(x root) := by
  simp [twin,add,full,holes,level]

theorem involution (x : Field) : twin (twin x) = x :=
  RecordKnot.cancel x _

theorem escapes_reader (x : Field) (n : ℕ) :
    agree n ((step^[n+1]) (twin x,twin x)) ((step^[n+1]) (x,x)) := by
  change agree n ((step^[n+1]) (combine (x,x) (combine (full,full) (holes 0,holes 0)))) _
  rw [run_add,run_add,full_fixed,moving_holes]
  intro v hv
  have le : level v ≤ depth v := by
    cases v with
    | root => exact le_rfl
    | branch i w => by_cases h : i = 0 <;> simp [level,depth,h]
  have a : holes n v = true := decide_eq_true (by omega : level v ≠ n)
  have b : holes (n+1) v = true := decide_eq_true (by omega : level v ≠ n+1)
  simp [combine,add,a,b,full]

-- An arbitrary future movie on a fixed ball of radius r determines
-- the original bit exactly when observation begins by step r+1.
def movieDetermines (r n : ℕ) :=
  ∀ x y : Field, (∀ k ≥ n, agree (r+1) ((step^[k+1]) (x,x)) ((step^[k+1]) (y,y))) →
    x root = y root

theorem deadline (r n : ℕ) : movieDetermines r n ↔ n ≤ r := by
  constructor
  · intro d
    by_contra h
    have e := d (twin full) full (by
      intro k hk v hv
      exact escapes_reader full k v (by omega))
    simp [twin_root,full] at e
  · intro h x y eq
    apply sufficient n x y
    intro v hv
    rw [sites_spec] at hv
    exact eq n le_rfl v (by omega)

-- The preparation itself differs. Even an unlimited movie of the OR
-- field, beginning one step later, cannot distinguish the histories.
theorem hidden_history :
    ∃ x y : Field, x root ≠ y root ∧ ∀ n : ℕ,
      seen ((step^[n+1]) (x,x)) = seen ((step^[n+1]) (y,y)) := by
  refine ⟨holes 0,full,by decide,?_⟩
  intro n
  rw [moving_holes,full_fixed]
  funext v
  simp [seen,holes,full]
  omega

end DeepThought.KnotRecovery
