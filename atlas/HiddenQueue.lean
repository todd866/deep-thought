import HistoryTag
namespace DeepThought.HiddenQueue
open scoped Classical
open Finset HistoryTag
noncomputable section
variable {S : Type} {d : ℕ} (M : Device S Bool d)

def zeros (n : ℕ) := List.replicate n false
def fibers (n : ℕ) := M.R (zeros n)
def marked : ℕ → Finset S
  | 0 => (fibers M 0).image (M.W true)
  | n+1 => (fibers M (n+1)).image (M.W true) ∪ (marked n).image (M.W false)

theorem witness (n : ℕ) (h : n < d) (s : S) (hs : s ∈ marked M n) :
    ∃ l r : List Bool, l ++ r = zeros n ∧ s ∈ M.R (l ++ true::r) := by
  induction n generalizing s with
  | zero =>
    rw [marked] at hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨[],[],rfl,(M.push [] h true v hv).1⟩
  | succ n ih =>
    rw [marked] at hs
    rcases mem_union.mp hs with t|t
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp t
      exact ⟨[],zeros (n+1),rfl,(M.push _ (by simpa [zeros] using h) true v hv).1⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp t
      obtain ⟨l,r,e,u⟩ := ih (by omega) v hv
      have len := congrArg List.length e
      simp [zeros] at len
      exact ⟨false::l,r,by simp [e,zeros,List.replicate_succ],
        (M.push _ (by simp; omega) false v u).1⟩

theorem cover (n : ℕ) (h : n < d) :
    (marked M n).card ≤ 2*(fibers M n).card := by
  have sub : marked M n ⊆ univ.biUnion
      (fun t : Bool => (fibers M n).image (M.D true t).symm) := by
    intro s hs
    obtain ⟨l,r,e,u⟩ := witness M n h s hs
    have len := congrArg List.length e
    simp [zeros] at len
    obtain ⟨t,ht⟩ := M.pop l r (by omega) true s u
    rw [e] at ht
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr ⟨_,ht,(M.D true t).symm_apply_apply s⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simp [card_image_of_injective _ (Equiv.injective _)]

theorem split (n : ℕ) (h : n+1 < d) :
    (marked M (n+1)).card = (fibers M (n+1)).card + (marked M n).card := by
  have dis : Disjoint ((fibers M (n+1)).image (M.W true)) ((marked M n).image (M.W false)) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨v,hv,e⟩ := mem_image.mp ht
    obtain ⟨l,r,z,w⟩ := witness M n (by omega) v hv
    have len := congrArg List.length z
    simp [zeros] at len
    have a := (M.push (zeros (n+1)) (by simpa [zeros] using h) true u hu).2
    have b := (M.push (l ++ true::r) (by simp; omega) false v w).2
    rw [e,a] at b
    contradiction
  rw [marked, card_union_of_disjoint dis, card_image_of_injective _ (M.W true).injective,
    card_image_of_injective _ (M.W false).injective]

theorem growth (n : ℕ) (h : n < d) : 2^n ≤ (marked M n).card := by
  induction n with
  | zero =>
    rw [marked, card_image_of_injective _ (M.W true).injective, pow_zero]
    exact card_pos.mpr M.start
  | succ n ih =>
    have a := cover M (n+1) h
    have b := split M n h
    have c := ih (by omega)
    rw [pow_succ]
    omega

theorem lower (n : ℕ) (h : n+1 < d) : 2^n ≤ (fibers M (n+1)).card := by
  have a := cover M (n+1) h
  have b := split M n h
  have c := growth M n (by omega)
  omega

def par : List Bool → Bool
  | [] => false
  | b::q => b ^^ par q

theorem parity_append (q r : List Bool) : par (q ++ r) = (par q ^^ par r) := by
  induction q with
  | nil => simp [par]
  | cons a q ih => simp [par, ih]

def tweak (b : Bool) : List Bool → List Bool
  | [] => []
  | a::q => (a ^^ b)::q

def flipTop (d : ℕ) (b : Bool) : Equiv.Perm (List.Vector Bool d) :=
  let f : List.Vector Bool d → List.Vector Bool d := fun v =>
    ⟨tweak b v.val, by refine Eq.trans ?_ v.property; cases v.val <;> simp [tweak]⟩
  have inv : Function.Involutive f := by
    rintro ⟨_ | ⟨a,q⟩,h⟩ <;> apply Subtype.ext <;> simp [f,tweak]
  ⟨f,f,inv,inv⟩

open ReplyAddress
def pool (d : ℕ) (q : List Bool) : Finset (List.Vector Bool d) :=
  let _ : Fintype (List.Vector Bool d) :=
    Fintype.ofEquiv _ (Equiv.vectorEquivFin Bool d).symm
  univ.filter (fun v => ∃ z : List Bool, z.length = q.length ∧ par z = par q ∧
    (q.length = d → z.headD false = q.headD false) ∧ v = pad d false z)

theorem inPool (q : List Bool) (v : List.Vector Bool d) :
    v ∈ pool d q ↔ ∃ z : List Bool, z.length = q.length ∧ par z = par q ∧
    (q.length = d → z.headD false = q.headD false) ∧ v = pad d false z := by
  simp [pool]

theorem correction (q : List Bool) (b : Bool) (h : q.length ≤ d)
    (e : q = [] → b = false) :
    flipTop d b (pad d false q) = pad d false (tweak b q) := by
  apply List.Vector.toList_injective
  change tweak b (pad d false q).toList = _
  rw [padded _ _ h, padded _ _ (by cases q with | nil => simp [tweak] | cons => exact h)]
  cases q with
  | nil => rw [e rfl, show ∀ l, tweak false l = l by intro l; cases l <;> simp [tweak]]; rfl
  | cons => simp [tweak]

/-- Laws for active prefixes of the padded permutation controller. -/
structure Active (m : Device (List.Vector Bool d) Bool d) : Prop where
  write : ∀ a s, List.length s < d →
    m.W a (pad d false s) = pad d false (a::s)
  reply : ∀ (a t : Bool) (s : List Bool), s.length < d → s ≠ [] →
    m.D a t (pad d false (t::s)) = pad d false (tweak (a ^^ t) s)

theorem active_device (hd : 0 < d) :
    ∃ m : Device (List.Vector Bool d) Bool d, m.R = pool d ∧ Active m := by
  choose f hf using fun a : Bool => ReplyAddress.remove false a (⟨0,hd⟩ : Fin d)
  have edge (a : Bool) (z : List Bool) (h : z.length < d) :
      f a (pad d false (a::z)) = pad d false z := hf a [] z rfl (by simpa using h)
  refine ⟨⟨pool d, ⟨pad d false [], (inPool _ _).mpr ⟨[],rfl,rfl,fun _ => rfl,rfl⟩⟩,
    fun a => (f a).symm, fun v => v.toList.headD false,
    fun a t => (f t).trans (flipTop d (a ^^ t)), ?_, ?_⟩,rfl,⟨?_, ?_⟩⟩
  · intro q h a s hs
    obtain ⟨z,e,p,_,rfl⟩ := (inPool _ _).mp hs
    have hz : z.length < d := by omega
    rw [show (f a).symm (pad d false z) = pad d false (a::z) from
      (f a).symm_apply_eq.mpr (edge a z hz).symm]
    refine ⟨(inPool _ _).mpr ⟨a::z, by simp [e], by simp [par,p],fun _ => rfl,rfl⟩, ?_⟩
    rw [padded _ _ (by simpa using hz)]
    simp
  · intro l r h a s hs
    obtain ⟨z,e,p,_,rfl⟩ := (inPool _ _).mp hs
    cases z with
    | nil => simp at e
    | cons t z =>
      simp only [List.length_cons, List.length_append] at e
      have hz : z.length < d := by omega
      have changePar : (par z ^^ (a ^^ t)) = par (l ++ r) := by
        rw [parity_append] at p ⊢
        simp only [par] at p
        revert p
        cases a <;> cases t <;> cases par z <;> cases par l <;> cases par r <;> decide
      have emp : z = [] → (a ^^ t) = false := by
        intro u
        have len : (l ++ r).length = 0 := by rw [List.length_append]; simp [u] at e; omega
        simpa [u, List.length_eq_zero_iff.mp len,par] using changePar
      refine ⟨t,(inPool _ _).mpr ⟨tweak (a ^^ t) z, ?_, ?_, ?_, ?_⟩⟩
      · cases z <;> simp [tweak] at e ⊢ <;> omega
      · rw [← changePar]
        cases z with
        | nil => simp [emp rfl,tweak]
        | cons => simp [tweak,par,Bool.xor_comm,Bool.xor_left_comm]
      · simp; omega
      · rw [Equiv.trans_apply, edge t z hz, correction z _ hz.le emp]
  · intro a s h
    exact (f a).symm_apply_eq.mpr (edge a s h).symm
  · intro a t s h hn
    change (f t).trans (flipTop d (a ^^ t)) (pad d false (t::s)) = _
    rw [Equiv.trans_apply, edge t s h, correction s _ h.le (fun e => (hn e).elim)]

theorem device (hd : 0 < d) :
    ∃ m : Device (List.Vector Bool d) Bool d, m.R = pool d := by
  obtain ⟨m, hm, _⟩ := active_device hd
  exact ⟨m, hm⟩

theorem pool_upper (q : List Bool) (n : ℕ) (h : q.length = n+1) :
    (pool d q).card ≤ 2^n := by
  let gen (v : List.Vector Bool n) :=
    pad d false ((par q ^^ par v.val)::v.val)
  let _ : Fintype (List.Vector Bool n) := Fintype.ofEquiv _ (Equiv.vectorEquivFin Bool n).symm
  have sub : pool d q ⊆ univ.image gen := by
    intro s hs
    obtain ⟨z,e,p,_,rfl⟩ := (inPool _ _).mp hs
    cases z with
    | nil => simp [h] at e
    | cons b z =>
      rw [h, List.length_cons, Nat.succ.injEq] at e
      refine mem_image.mpr ⟨⟨z,e⟩,mem_univ _,?_⟩
      change pad d false ((par q ^^ par z)::z) = _
      rw [← p, par]
      simp
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_congr (Equiv.vectorEquivFin Bool n)]
  simp

theorem exact (hd : 0 < d) :
    ∃ m : Device (List.Vector Bool d) Bool d, ∀ n, n+1 < d →
      (fibers m (n+1)).card = 2^n := by
  obtain ⟨m,hm⟩ := device hd
  refine ⟨m,fun n hn => le_antisymm ?_ (lower m n hn)⟩
  unfold fibers
  rw [hm]
  exact pool_upper _ n (by simp [zeros])

theorem full_lower (n : ℕ) (hd : d = n+2) : 2^n ≤ (fibers M d).card := by
  have step : (fibers M (n+1)).card ≤ (fibers M d).card := by
    apply card_le_card_of_injOn (M.W false) _ (M.W false).injective.injOn
    intro s hs
    have t := (M.push (zeros (n+1)) (by simp [zeros];omega) false s hs).1
    change M.W false s ∈ fibers M d
    simpa only [fibers,hd,zeros,List.replicate_succ] using t
  exact le_trans (lower M n (by omega)) step

theorem full_upper (n : ℕ) (q : List Bool) (e : q.length = n+2) :
    (pool (n+2) q).card ≤ 2^n := by
  let b := q.headD false
  let gen (v : List.Vector Bool n) :=
    pad (n+2) false (b::((b ^^ par q) ^^ par v.val)::v.val)
  let _ : Fintype (List.Vector Bool n) := Fintype.ofEquiv _ (Equiv.vectorEquivFin Bool n).symm
  have sub : pool (n+2) q ⊆ univ.image gen := by
    intro s hs
    obtain ⟨z,h,p,r,rfl⟩ := (inPool _ _).mp hs
    rw [e] at h
    rcases z with _ | ⟨a,_ | ⟨c,z⟩⟩
    · simp at h
    · simp at h
    have t : a = b := r e
    subst a
    have l : z.length = n := by simpa using h
    refine mem_image.mpr ⟨⟨z,l⟩,mem_univ _,?_⟩
    change pad _ false (b::((b ^^ par q) ^^ par z)::z) = _
    rw [← p, par, par]
    simp
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_congr (Equiv.vectorEquivFin Bool n)]
  simp

theorem full_exact (n : ℕ) :
    ∃ m : Device (List.Vector Bool (n+2)) Bool (n+2),
      (fibers m (n+2)).card = 2^n := by
  obtain ⟨m,hm⟩ := device (show 0 < n+2 by omega)
  refine ⟨m, le_antisymm ?_ (full_lower m n rfl)⟩
  unfold fibers
  rw [hm]
  exact full_upper n _ (by simp [zeros])

end
end DeepThought.HiddenQueue
