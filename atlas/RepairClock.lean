import RepairArchive

/-! A reversible repair gate with its own periodic time display.
The phase counts down to the last phase of the trial, modulo L. -/
namespace DeepThought.RepairClock
open Finset Function DeepThought.RepairArchive
open scoped Classical
noncomputable section

variable {H : Type} {N L r t : ℕ} {w : Finset ℕ} {U : Gate H}
variable {b h : H} {c : H → ℕ}

def Ready (U : Gate H) (c : H → ℕ) (b : H) (N L r : ℕ) :=
  ∀ t ≤ N, ∀ w ∈ scripts t r, ∃ h, Run U t w b h ∧ c h = (N-t)%L

abbrev Slots (N L r : ℕ) := Σ j : Fin L, Bank (N-j.val) r

def cost (N L r : ℕ) := ∑ j : Fin L, price (N-j.val) r

theorem tally (N L r : ℕ) : Fintype.card (Slots N L r) = cost N L r := by
  simp only [Slots,Fintype.card_sigma,Bank,Fintype.card_coe,count,cost]

theorem same_slot {x y : Slots N L r}
    (ph : x.1.val = y.1.val) (bits : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,d⟩ := y
  have e : i = j := Fin.ext ph
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext bits : a = d)

theorem locate (ok : Ready U c b N L r) (le : L ≤ N) (x : Slots N L r) :
    ∃ h, c h = x.1.val ∧ (past U)^[N-x.1.val] h = b ∧
      archive U (N-x.1.val) h = x.2.val := by
  obtain ⟨h,p,a⟩ := ok (N-x.1.val) (by omega) x.2.val x.2.property
  rw [Nat.sub_sub_self (by have := x.1.isLt; omega),Nat.mod_eq_of_lt x.1.isLt] at a
  exact ⟨h,a,(inverse_path p).1,recover p x.2.property⟩

def site (ok : Ready U c b N L r) (le : L ≤ N) (x : Slots N L r) :=
  Classical.choose (locate ok le x)

theorem at_site (ok : Ready U c b N L r) (le : L ≤ N) (x : Slots N L r) :
    c (site ok le x) = x.1.val ∧ (past U)^[N-x.1.val] (site ok le x) = b ∧
    archive U (N-x.1.val) (site ok le x) = x.2.val :=
  Classical.choose_spec (locate ok le x)

theorem distinguish {b' : H} (ok : Ready U c b N L r) (ok' : Ready U c b' N L r)
    (le : L ≤ N) {x y : Slots N L r} (eq : site ok le x = site ok' le y) :
    b = b' ∧ x = y := by
  obtain ⟨px,bx,ax⟩ := at_site ok le x
  obtain ⟨py,by',ay⟩ := at_site ok' le y
  have ph : x.1.val = y.1.val := by rw [← px,eq,py]
  constructor
  · rw [← bx,← by',ph,eq]
  · apply same_slot ph
    rw [← ax,← ay,ph,eq]

theorem ready_bound [Fintype H] (U : Gate H) (c : H → ℕ) (le : L ≤ N) (r : ℕ) :
    Fintype.card {b // Ready U c b N L r} * cost N L r ≤ Fintype.card H := by
  let f : {b // Ready U c b N L r} × Slots N L r → H :=
    fun p => site p.1.property le p.2
  have inj : Injective f := by
    intro x y e
    obtain ⟨h₁,h₂⟩ := distinguish x.1.property y.1.property le
      (x := x.2) (y := y.2) e
    exact Prod.ext (Subtype.ext h₁) h₂
  simpa only [Fintype.card_prod,tally] using Fintype.card_le_of_injective f inj

theorem full [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (v : H) :
    c v < L ∧ (past U)^[N-c v] v = b ∧ archive U (N-c v) v ∈ scripts (N-c v) r := by
  have onto : Bijective (site ok le) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => (distinguish ok ok le e).2,(tally N L r).trans size.symm⟩
  obtain ⟨x,rfl⟩ := onto.2 v
  obtain ⟨ph,start,code⟩ := at_site ok le x
  rw [ph,code]
  exact ⟨x.1.isLt,start,x.2.property⟩

-- Agreement of the inverse record and initial state fixes the endpoint.
theorem identical {v : H} (back : (past U)^[t] h = (past U)^[t] v)
    (bits : ∀ i < t, label U ((past U)^[i] h) = label U ((past U)^[i] v)) :
    h = v := by
  induction t generalizing h v with
  | zero => exact back
  | succ t ih =>
    rw [iterate_succ_apply,iterate_succ_apply] at back
    have prev := ih back (fun i hi => by
      rw [← iterate_succ_apply,← iterate_succ_apply]
      exact bits _ (by omega))
    have e : U.symm (false,h) = U.symm (false,v) :=
      Prod.ext (bits 0 (by omega)) prev
    exact congrArg Prod.snd (U.symm.injective e)

theorem build_path (back : (past U)^[t] h = b)
    (bits : ∀ i < t, label U ((past U)^[i] h) = true ↔ i ∈ w) :
    Run U t w b h := by
  refine ⟨fun i => (past U)^[i] h,back,rfl,?_⟩
  intro i lt
  apply Eq.symm
  apply U.symm_apply_eq.mp
  dsimp only
  rw [iterate_succ_apply']
  refine Prod.ext ?_ rfl
  change label U ((past U)^[i] h) = decide (i ∈ w)
  simp [← bits i lt]

theorem prev_phase {v : H} (ok : Ready U c b N L r) (p : Run U t w b v)
    (ht : t ≤ N) (hw : w ∈ scripts t r) : c v = (N-t)%L := by
  obtain ⟨z,q,a⟩ := ok t ht w hw
  have eq : v = z := by
    apply identical ((inverse_path p).1.trans (inverse_path q).1.symm)
    intro i lt
    exact Bool.eq_iff_iff.mpr (((inverse_path p).2 i lt).trans ((inverse_path q).2 i lt).symm)
  rwa [eq]

-- Store an age mask of length N-j in phase j. In reverse, roll the
-- phase forward and remove the last disturbance.
def earlier (pos : 0 < L) (x : Slots N L r) : Slots N L r := by
  refine ⟨⟨(x.1.val+1)%L,Nat.mod_lt _ pos⟩,olderSet x.2.val,legal.mpr ⟨?_,?_⟩⟩
  · intro i hi
    have lt := (legal.mp x.2.property).1 (i+1) (mem_olderSet.mp hi)
    have := Nat.mod_le (x.1.val+1) L
    change i < N - (x.1.val+1)%L
    omega
  · exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans
      (legal.mp x.2.property).2)

def edge (pos : 0 < L) (x : Slots N L r) :=
  (decide (0 ∈ x.2.val),earlier pos x)

theorem phase_cancel {i j : ℕ} (a : i < L) (d : j < L)
    (e : (i+1)%L = (j+1)%L) : i = j := by
  by_cases p : i+1 = L
  · rw [p,Nat.mod_self] at e
    by_cases q : j+1 = L
    · omega
    rw [Nat.mod_eq_of_lt (by omega : j+1 < L)] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : i+1 < L)] at e
  by_cases q : j+1 = L
  · rw [q,Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : j+1 < L)] at e
  omega

theorem unique_edge (pos : 0 < L) : Injective (edge (N := N) (r := r) pos) := by
  intro x y eq
  apply same_slot
  · exact phase_cancel x.1.isLt y.1.isLt (congrArg (fun a => a.2.1.val) eq)
  · have z := congrArg Prod.fst eq
    have a : olderSet x.2.val = olderSet y.2.val := congrArg (fun p => p.2.2.val) eq
    ext i
    cases i with
    | zero => simpa [edge] using z
    | succ i => rw [← mem_olderSet,← mem_olderSet,a]

theorem extend (N r : ℕ) (pos : 0 < L) :
    ∃ U : Gate (Slots N L r), ∀ x, U.symm (false,x) = edge pos x := by
  let i : Slots N L r → Bool × Slots N L r := fun w => (false,w)
  let j := edge (N := N) (r := r) pos
  have hi : Injective i := fun _ _ eq => congrArg Prod.snd eq
  have hj : Injective j := unique_edge pos
  let e := (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective j hj)
  refine ⟨e.extendSubtype.symm,fun w => ?_⟩
  have t : i w ∈ Set.range i := ⟨w,rfl⟩
  change e.extendSubtype (i w) = j w
  rw [Equiv.extendSubtype_apply_of_mem e (i w) t]
  change ((Equiv.ofInjective j hj) ((Equiv.ofInjective i hi).symm
    ((Equiv.ofInjective i hi) w))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem decode {V : Gate (Slots N L r)} (pos : 0 < L)
    (rule : ∀ x, V.symm (false,x) = edge pos x) (x : Slots N L r) (i : ℕ) :
    ((past V)^[i] x).1.val = (x.1.val+i)%L ∧
    ∀ j, j ∈ ((past V)^[i] x).2.val ↔ j+i ∈ x.2.val := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt x.1.isLt]
  | succ i ih =>
    rw [iterate_succ_apply']
    have prev (y : Slots N L r) : past V y = earlier pos y :=
      congrArg Prod.snd (rule y)
    rw [prev]
    constructor
    · change (((past V)^[i] x).1.val+1)%L = _
      rw [ih.1,Nat.mod_add_mod,Nat.add_assoc]
    · intro j
      change j ∈ olderSet ((past V)^[i] x).2.val ↔ _
      rw [mem_olderSet,ih.2,show j+1+i=j+i.succ by omega]

theorem attain_clock (N r : ℕ) (pos : 0 < L) :
    ∃ (V : Gate (Slots N L r)) (b : Slots N L r),
      Ready V (fun x => x.1.val) b N L r ∧ Fintype.card (Slots N L r) = cost N L r := by
  obtain ⟨V,rule⟩ := extend N r pos
  let b : Slots N L r := ⟨⟨N%L,Nat.mod_lt _ pos⟩,∅,legal.mpr (by simp)⟩
  refine ⟨V,b,?_,tally N L r⟩
  intro t ht w hw
  have fits : w ∈ scripts (N-(N-t)%L) r := by
    refine legal.mpr ⟨?_,(legal.mp hw).2⟩
    intro i hi
    have a := (legal.mp hw).1 i hi
    have := Nat.mod_le (N-t) L
    omega
  let x : Slots N L r := ⟨⟨(N-t)%L,Nat.mod_lt _ pos⟩,w,fits⟩
  refine ⟨x,build_path ?_ ?_,rfl⟩
  · apply same_slot
    · rw [(decode pos rule x t).1]
      change ((N-t)%L+t)%L=N%L
      rw [Nat.mod_add_mod,Nat.sub_add_cancel ht]
    · ext j
      rw [(decode pos rule x t).2]
      exact iff_of_false (fun h => by have := (legal.mp hw).1 _ h; omega) (notMem_empty _)
  · intro i _
    rw [label,rule]
    change decide (0 ∈ ((past V)^[i] x).2.val) = true ↔ i ∈ w
    rw [decide_eq_true_eq,(decode pos rule x i).2,zero_add]

-- If a corrected history can be traced to the blank sooner, the
-- shorter history also obeys the flip budget and the phase rule.
theorem cut (p : Run U N w b h) (hw : w ∈ scripts N r) (ht : t ≤ N)
    (back : (past U)^[t] h = b) :
    Run U t (archive U t h) b h ∧ archive U t h ∈ scripts t r := by
  constructor
  · apply build_path back
    intro i hi
    simp [archive,hi]
  · apply legal.mpr
    refine ⟨fun _ a => mem_range.mp (mem_filter.mp a).1,?_⟩
    apply le_trans _ (legal.mp hw).2
    apply card_le_card
    intro i hi
    obtain ⟨lt,hit⟩ := mem_filter.mp hi
    exact ((inverse_path p).2 i (lt_of_lt_of_le (mem_range.mp lt) ht)).mp hit

theorem clean_next (ok : Ready U c b N L r) (p : Run U t w b h)
    (hw : w ∈ scripts t r) (ht : t < N) : (U (false,h)).1 = false := by
  have allow : w.image Nat.succ ∈ scripts (t+1) r := by
    refine legal.mpr ⟨?_,card_image_le.trans (legal.mp hw).2⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact Nat.succ_lt_succ ((legal.mp hw).1 j hj)
  obtain ⟨v,q,_⟩ := ok (t+1) ht _ allow
  have back := (inverse_path q).1
  rw [iterate_succ_apply] at back
  have prev : past U v = h := by
    apply identical (back.trans (inverse_path p).1.symm)
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [← iterate_succ_apply (past U) i v,(inverse_path q).2 i.succ (by omega),
      (inverse_path p).2 i hi]
    simp
  have off : label U v = false := by simpa using (inverse_path q).2 0 (by omega)
  have e : U.symm (false,v) = (false,h) := Prod.ext off prev
  rw [← U.symm_apply_eq.mp e]

-- At capacity, a clean continuation exists precisely when the history
-- can be shortened by one whole display cycle.
theorem continue_iff [Fintype H] (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (p : Run U N w b h) (hw : w ∈ scripts N r) :
    (U (false,h)).1 = false ↔ (past U)^[N-L] h = b := by
  constructor
  · intro clear
    let v := (U (false,h)).2
    have eq : U (false,h) = (false,v) := Prod.ext clear rfl
    have prev : past U v = h := congrArg Prod.snd (U.symm_apply_eq.mpr eq.symm)
    obtain ⟨lt,back,_⟩ := full ok le size v
    rw [show N-c v = (N-c v-1).succ by omega,iterate_succ_apply,prev] at back
    obtain ⟨q,hq⟩ := cut p hw (by omega) back
    have a := prev_phase ok q (by omega) hq
    rw [prev_phase ok p le_rfl hw,Nat.sub_self,Nat.zero_mod,
      show N-(N-c v-1) = c v+1 by omega] at a
    have e : c v+1 = L := by
      by_contra d
      rw [Nat.mod_eq_of_lt (by omega : c v+1 < L)] at a
      omega
    rwa [show N-L = N-c v-1 by omega]
  · intro back
    obtain ⟨q,hq⟩ := cut p hw (by omega) back
    exact clean_next ok q hq (by omega)

theorem padding [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) :
    (past U)^[L] b = b ∧ (archive U L b).card ≤ r - min r (N-L) := by
  let a := min r (N-L)
  have allow : range a ∈ scripts (N-L) r := by
    apply legal.mpr
    rw [card_range]
    exact ⟨fun i hi => lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _), min_le_left _ _⟩
  obtain ⟨x,p,phase⟩ := ok (N-L) (by omega) _ allow
  rw [Nat.sub_sub_self le,Nat.mod_self] at phase
  obtain ⟨_,back,valid⟩ := full ok le size x
  rw [phase,Nat.sub_zero] at back valid
  have start := (inverse_path p).1
  constructor
  · rw [show N = L + (N-L) by omega,iterate_add_apply,start] at back
    exact back
  · let f := fun i => i+(N-L)
    have sub : range a ∪ (archive U L b).image f ⊆ archive U N x := by
      intro i hi
      rw [archive,mem_filter,mem_range]
      rcases mem_union.mp hi with e | e
      · have lt := (legal.mp allow).1 i e
        exact ⟨by omega,((inverse_path p).2 i lt).mpr e⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp e
        obtain ⟨lt,hit⟩ := mem_filter.mp hj
        rw [mem_range] at lt
        dsimp only [f]
        rw [iterate_add_apply,start]
        exact ⟨by omega,hit⟩
    have dis : Disjoint (range a) ((archive U L b).image f) := by
      apply disjoint_left.mpr
      intro i hi e
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      have lt := (legal.mp allow).1 _ hi
      dsimp only [f] at lt
      omega
    have bound := (card_le_card sub).trans (legal.mp valid).2
    have inj : Injective f := fun _ _ e => Nat.add_right_cancel e
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_range] at bound
    dsimp only [a] at bound
    omega

def firstBlock (N L : ℕ) (w : Finset ℕ) :=
  (range L).filter (fun i => i+(N-L) ∈ w)

theorem block [Fintype H] (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (p : Run U N w b h) (hw : w ∈ scripts N r) :
    (U (false,h)).1 = false ↔ firstBlock N L w = archive U L b := by
  rw [continue_iff ok pos le size p hw]
  have test (i : ℕ) (lt : i < L) :
      label U ((past U)^[i] ((past U)^[N-L] h)) = true ↔ i+(N-L) ∈ w := by
    rw [← iterate_add_apply]
    exact (inverse_path p).2 _ (by omega)
  constructor
  · intro eq
    ext i
    simp only [firstBlock,archive,mem_filter,mem_range]
    apply and_congr_right
    intro lt
    rw [← eq]
    exact (test i lt).symm
  · intro eq
    have back : (past U)^[L] ((past U)^[N-L] h) = (past U)^[L] b := by
      rw [← iterate_add_apply,Nat.add_sub_of_le le,(inverse_path p).1,(padding ok le size).1]
    apply identical back
    intro i hi
    have mem : i ∈ firstBlock N L w ↔ i ∈ archive U L b := by rw [eq]
    simp only [firstBlock,archive,mem_filter,mem_range,hi,true_and] at mem
    exact Bool.eq_iff_iff.mpr ((test i hi).trans mem)

theorem quiet [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (sparse : r ≤ N-L) :
    archive U L b = ∅ := by
  have h₁ := (padding ok le size).2
  rw [min_eq_left sparse,Nat.sub_self] at h₁
  exact card_eq_zero.mp (by omega)

theorem group_echo [Fintype H] (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (sparse : r ≤ N-L)
    (p : Run U N w b h) (hw : w ∈ scripts N r) :
    (U (false,h)).1 = true ↔ ∃ i ∈ w, N-L ≤ i := by
  rw [← Bool.not_eq_false,block ok pos le size p hw,quiet ok le size sparse]
  constructor
  · intro e
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr e
    exact ⟨j+(N-L),(mem_filter.mp hj).2,by omega⟩
  · rintro ⟨i,hi,lo⟩
    have := (legal.mp hw).1 i hi
    apply nonempty_iff_ne_empty.mp
    refine ⟨i-(N-L),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rwa [Nat.sub_add_cancel lo]

theorem only_blank [Fintype H] {b' : H} (ok : Ready U c b N L r) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (other : Ready U c b' N L r) : b' = b := by
  obtain ⟨v,p,a⟩ := other N le_rfl ∅ (legal.mpr (by simp))
  rw [Nat.sub_self,Nat.zero_mod] at a
  have endpt := (full ok le size v).2.1
  rw [a,Nat.sub_zero] at endpt
  exact (inverse_path p).1.symm.trans endpt

theorem clean_cycle [Fintype H] (ok : Ready U c b N L r) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (sparse : r ≤ N-L) :
    U^[L] (false,b) = (false,b) := by
  have loop (i : ℕ) (hi : i ≤ L) :
      U^[i] (false,(past U)^[i] b) = (false,b) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let a := (past U)^[i] b
      have off : label U a = false := by
        have none : i ∉ archive U L b := by rw [quiet ok le size sparse]; simp
        simpa [archive,show i < L by omega,a] using none
      have e : U.symm (false,a) = (false,past U a) := Prod.ext off rfl
      rw [iterate_succ_apply' (past U),iterate_succ_apply U,← U.symm_apply_eq.mp e]
      exact ih (by omega)
  have eq := loop L le_rfl
  rwa [(padding ok le size).1] at eq

-- A self-start from outside the blank orbit is impossible at saturation.
theorem no_entry [Fintype H] (ok : Ready U c b N L r) (pos : 0 < L) (le : L ≤ N)
    (size : Fintype.card H = cost N L r) (sparse : r ≤ N-L)
    {x : Bool × H} {k : ℕ} (hit : U^[k] x = (false,b)) :
    ∃ i < L, U^[i] (false,b) = x := by
  have cycle : IsPeriodicPt U L (false,b) := clean_cycle ok le size sparse
  let i := (L-(k%L))%L
  have dvd : L ∣ k+i := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [i]
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,Nat.add_sub_of_le (Nat.mod_lt k pos).le,Nat.mod_self]
  refine ⟨i,Nat.mod_lt _ pos,?_⟩
  apply U.injective.iterate k
  rw [← iterate_add_apply,hit]
  exact cycle.trans_dvd dvd

end
end DeepThought.RepairClock
