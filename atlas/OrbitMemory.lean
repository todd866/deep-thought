import OrbitAge
namespace DeepThought.OrbitMemory
open OrbitLatency OrbitAge Filter Topology
noncomputable section
open scoped Classical

-- The all-ordinary trajectory already forces a memory obstruction.
def ray (t : ℕ) := snap t 0

theorem again (U : Set Tower) (hu : IsOpen U) (t : ℕ) (ht : ray t ∈ U) :
    ∃ s > t, ray s ∈ U := by
  have lim := (recurrent t 0 0 (Nat.zero_le _) (Nat.zero_le _)).mono_right
    nhdsWithin_le_nhds
  obtain ⟨n,h⟩ := (lim.eventually (hu.mem_nhds ht)).exists
  have := Nat.odd_iff.mp (oddSpan n)
  change later t 0 0 n ∈ U at h
  exact ⟨t+span n,by omega,by simpa only [later,zero_mul,add_zero,ray] using h⟩

variable {L : Type*} (tag : ℕ → L)

def trapped (t : ℕ) :=
  ∀ V : Set Tower, IsOpen V → ray t ∈ V → ∃ s > t, ray s ∈ V ∧ tag s = tag t

-- A finite palette cannot isolate even a whole open patch of the orbit.
theorem obstruction (m : ℕ) (palette : Finset L) (size : palette.card ≤ m)
    (U : Set Tower) (hu : IsOpen U) (start : ℕ) (hs : ray start ∈ U)
    (colors : ∀ s ≥ start, ray s ∈ U → tag s ∈ palette) :
    ∃ t ≥ start, ray t ∈ U ∧ trapped tag t := by
  induction m generalizing palette U start with
  | zero =>
    have := Finset.card_pos.mpr ⟨_,colors start le_rfl hs⟩
    omega
  | succ m ih =>
    by_cases bad : trapped tag start
    · exact ⟨start,le_rfl,hs,bad⟩
    unfold trapped at bad
    push Not at bad
    obtain ⟨V,hv,hx,avoid⟩ := bad
    obtain ⟨s,l,p⟩ := again (U ∩ V) (hu.inter hv) start ⟨hs,hx⟩
    have shrunk : (palette.erase (tag start)).card ≤ m := by
      rw [Finset.card_erase_of_mem (colors start le_rfl hs)]; omega
    obtain ⟨t,e,w,b⟩ := ih _ shrunk (U ∩ V) (hu.inter hv) s p (by
      intro j hj q
      exact Finset.mem_erase.mpr ⟨avoid j (by omega) q.2,colors j (by omega) q.1⟩)
    exact ⟨t,by omega,w.1,b⟩

theorem finiteTrap (h : (Set.range tag).Finite) (N : ℕ) :
    ∃ t ≥ N, trapped tag t := by
  obtain ⟨t,e,_,p⟩ := obstruction tag _ h.toFinset le_rfl Set.univ isOpen_univ N
    (Set.mem_univ _) (fun j _ _ => h.mem_toFinset.mpr ⟨j,rfl⟩)
  exact ⟨t,e,p⟩

def layer (l : L) := {x : Tower | ∃ s, x = ray s ∧ tag s = l}

theorem noClock (h : (Set.range tag).Finite) (c : L → Tower → ℝ)
    (rise : StrictMono (fun i => c (tag i) (ray i))) (N : ℕ) :
    ∃ t ≥ N, ¬ContinuousWithinAt (c (tag t)) (layer tag (tag t)) (ray t) := by
  obtain ⟨t,e,p⟩ := finiteTrap tag h N
  refine ⟨t,e,?_⟩
  intro hc
  have gap : c (tag t) (ray t) < c (tag (t+1)) (ray (t+1)) := rise (Nat.lt_succ_self t)
  have g := hc.tendsto (gt_mem_nhds gap)
  obtain ⟨V,hv,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp g
  obtain ⟨W,sub,ho,hw⟩ := mem_nhds_iff.mp hv
  obtain ⟨s,l,u,q⟩ := p W ho hw
  have b : c (tag t) (ray s) < c (tag (t+1)) (ray (t+1)) :=
    hsub (show ray s ∈ V ∩ layer tag (tag t) from ⟨sub u,s,rfl,q⟩)
  rw [← q] at b
  exact b.not_ge (rise.monotone l)

def reader (limit : L → ℕ) (l : L) (x : Tower) := readAt (limit l) x

theorem localRead (limit : L → ℕ) (l : L) : Continuous (reader limit l) := by
  let H := limit l
  let f : ZMod (period (2*H)) × ZMod (period (2*H+1)) → ℕ × ℕ :=
    fun p => (p.2.val-p.1.val,p.1.val-(p.2.val-p.1.val))
  have p : Continuous (fun x : Tower => x (2*H)) := continuous_apply _
  have q : Continuous (fun x : Tower => x (2*H+1)) := continuous_apply _
  exact (show Continuous f from continuous_of_discreteTopology).comp (p.prodMk q)

theorem boundedLayers (limit : L → ℕ) (bound : ∀ t, t ≤ limit (tag t))
    (t k : ℕ) (h : k ≤ t) :
    reader limit (tag t) (snap t k) = (t,k) :=
  finiteHorizon _ _ _ (bound t) h

theorem autonomous (limit : L → ℕ) (bound : ∀ t, t ≤ limit (tag t))
    (w : ℕ → Tower) (hw : legal drift diagonal w) (init : w 0 = 0) :
    let step := fun l x => tag ((reader limit l x).1+1)
    ∀ t, Nat.rec (motive := fun _ => L) (tag 0) (fun i l => step l (w i)) t = tag t := by
  intro step t
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨k,h,p,_⟩ := history w hw init t
    change step _ (w t) = _
    rw [ih,p]
    unfold step
    rw [boundedLayers tag limit bound t k h]

def tracks (labels : ℕ → ℕ) :=
  ∃ c : ℕ → Tower → ℕ, (∀ l, Continuous (c l)) ∧
    ∀ t k, k ≤ t → c (labels t) (snap t k) = t

theorem threshold (labels : ℕ → ℕ) (mono : Monotone labels) :
    tracks labels ↔ ∀ l, ∃ t, l < labels t := by
  constructor
  · rintro ⟨c,hc,correct⟩
    by_contra! h
    obtain ⟨m,b⟩ := h
    have finite : (Set.range labels).Finite := (Set.finite_Iic m).subset (by
      rintro _ ⟨t,rfl⟩; exact b t)
    obtain ⟨t,_,p⟩ := finiteTrap labels finite 0
    let V := c (labels t) ⁻¹' ({t} : Set ℕ)
    have ho : IsOpen V := (isOpen_discrete _).preimage (hc _)
    obtain ⟨s,l,w,e⟩ := p V ho (correct t 0 (by omega))
    change c (labels t) (snap s 0) = t at w
    rw [← e,correct s 0 (by omega)] at w
    omega
  · intro h
    choose limit hh using h
    have b (t : ℕ) : t ≤ limit (labels t) := by
      by_contra! l
      exact (hh (labels t)).not_ge (mono l.le)
    exact ⟨fun l x => (reader limit l x).1,fun l => (localRead limit l).fst,
      fun t k hk => congrArg Prod.fst (boundedLayers labels limit b t k hk)⟩

-- Feedback at each step can implement any unbounded monotone schedule.
theorem selfUpdate (labels : ℕ → ℕ) (mono : Monotone labels)
    (h : ∀ l, ∃ t, l < labels t) :
    ∃ update : ℕ → Tower → ℕ, (∀ l, Continuous (update l)) ∧
    ∀ w, legal drift diagonal w → w 0 = 0 →
      ∀ t, Nat.rec (motive := fun _ => ℕ) (labels 0)
        (fun i l => update l (w i)) t = labels t := by
  obtain ⟨c,hc,ok⟩ := (threshold labels mono).mpr h
  refine ⟨fun l x => labels (c l x + 1),?_,?_⟩
  · intro l
    exact (show Continuous (fun n => labels (n+1)) from continuous_of_discreteTopology).comp (hc l)
  intro w hw init t
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨k,hk,p,_⟩ := history w hw init t
    simp only [Nat.rec,ih,p,ok t k hk]

-- Two fixed coordinates with periods p and 3p and drift rates 1 and 2.
def pair (j : ℕ) (x : Tower) := ((x (2*j)).val,(x (6*j+3)).val)
def dial (j : ℕ) (p : ℕ × ℕ) :=
  ((p.2 : ZMod (period (2*j))) - p.1).val

theorem residue (j t k : ℕ) : dial j (pair j (snap t k)) = t % period (2*j) := by
  have p : period (2*j) ∣ period (6*j+3) := ⟨3,by unfold period; omega⟩
  have cast (m n : ℕ) (h : period (2*j) ∣ n) :
      ((m%n : ℕ) : ZMod (period (2*j))) = (m : ZMod (period (2*j))) := by
    have z := (ZMod.natCast_eq_zero_iff n (period (2*j))).mpr h
    have e := congrArg (fun x : ℕ => (x : ZMod (period (2*j)))) (Nat.mod_add_div m n)
    simpa [z] using e
  simp only [dial,pair,component,ZMod.val_natCast,
    show rate (2*j)=1 by unfold rate; omega,
    show rate (6*j+3)=2 by unfold rate; omega,cast _ _ p,cast _ _ (dvd_refl _)]
  rw [← ZMod.val_natCast (period (2*j)) t]
  congr 1
  push_cast
  ring

theorem exactPair (j t k : ℕ) :
    period (2*j) * (t / period (2*j)) + dial j (pair j (snap t k)) = t := by
  rw [residue,Nat.div_add_mod]

theorem aliasPair (j i : ℕ) :
    pair j (snap (period (2*j)*i) (period (2*j)*i)) = (0,0) := by
  simp only [pair,component,ZMod.val_natCast,
    show rate (2*j)=1 by unfold rate; omega,
    show rate (6*j+3)=2 by unfold rate; omega]
  have p : period (6*j+3) = period (2*j)*3 := by unfold period; omega
  rw [p]
  exact Prod.ext (Nat.mod_eq_zero_of_dvd ⟨2*i,by ring⟩)
    (Nat.mod_eq_zero_of_dvd ⟨i,by ring⟩)

theorem price [Fintype L] (j H : ℕ) (memory : ℕ → ℕ → L)
    (read : L → ℕ × ℕ → ℕ)
    (ok : ∀ t ≤ H, ∀ k ≤ t, read (memory t k) (pair j (snap t k)) = t) :
    H / period (2*j) + 1 ≤ Fintype.card L := by
  let p := period (2*j)
  let f (i : Fin (H/p+1)) := memory (p*i.val) (p*i.val)
  have pos : 0 < p := by unfold p period; omega
  have get (i : Fin (H/p+1)) : read (f i) (0,0) = p*i.val := by
    have b : p*i.val ≤ H := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp (by omega)
    have q := ok _ b _ le_rfl
    unfold p at q
    rw [aliasPair] at q
    exact q
  have inj : Function.Injective f := by
    intro i l e
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left pos ((get i).symm.trans
      ((congrArg (fun a => read a (0,0)) e).trans (get l)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem attain (j H : ℕ) :
    ∃ memory : ℕ → Fin (H / period (2*j) + 1),
      ∃ read : Fin (H / period (2*j) + 1) → ℕ × ℕ → ℕ,
      ∀ t ≤ H, ∀ k, read (memory t) (pair j (snap t k)) = t := by
  let p := period (2*j)
  let memory (t : ℕ) : Fin (H/p + 1) :=
    ⟨min t H / p, Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right _ _))⟩
  refine ⟨memory,fun l obs => p*l.val + dial j obs,?_⟩
  intro t ht k
  simp only [memory,min_eq_left ht]
  exact exactPair j t k
end
end DeepThought.OrbitMemory
