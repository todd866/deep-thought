import PulseEnds

/-! Realisation of the allowed response functions using all sites. The reader
can recognise a complete launch, and can remember it over an entire period. -/
namespace DeepThought.PulseModes
open ExchangePulse PulseWake PulseEcho PulseEnds
open PulseDirection (relabel relabel_step relabel_launch)
open scoped Classical
noncomputable section

variable {V E : Type} {inc : V → E → Prop} {d : E → ℕ} {D : ℕ}

structure Allowed (d : E → ℕ) (D : ℕ) (F : (E → Bool) → ℤ) : Prop where
  labels : ∀ b, F (fun k => !(b k)) = F b
  near : ∀ b, F (toggle d b) = -F b
  far : ∀ b, F (toggle (opposite D d) b) = -F b

theorem required (h : Corridor inc d D) {S : Set E} {J : Pair inc → ℤ}
    (ok : Reader S (4*travel D) J) : Allowed d D (fun b => J (scene inc d b 0)) := by
  refine ⟨?_,fun b => near_sign b h ok,fun b => far_sign b h ok⟩
  intro b
  rw [← relabel_launch,ok.neutral]

-- At a launch the present layer is the initial bit assignment.
def recognises (d : E → ℕ) (p : Pair inc) := ∃ c, p = scene inc d c 0
def lookup (d : E → ℕ) (F : (E → Bool) → ℤ) (p : Pair inc) :=
  if recognises d p then F (fun i => (p.val.2 i).getD false) else 0

variable (F : (E → Bool) → ℤ)

theorem at_launch (inc : V → E → Prop) (d : E → ℕ) (b : E → Bool) :
    lookup d F (scene inc d b 0) = F b := by
  unfold lookup
  rw [ite_eq_left (show recognises d (scene inc d b 0) from ⟨b,rfl⟩)]
  congr 1
  funext i
  change (layer d b 1 i).getD false = _
  rw [(initial d b i).2]
  rfl

theorem lookup_label (ok : Allowed d D F) (p : Pair inc) :
    lookup d F (relabel p) = lookup d F p := by
  by_cases e : recognises d p
  · obtain ⟨c,rfl⟩ := e
    rw [relabel_launch,at_launch,at_launch,ok.labels]
  · have ne : ¬recognises d (relabel p) := by
      rintro ⟨c,z⟩
      apply e
      refine ⟨fun i => !(c i),?_⟩
      rw [← relabel_launch,← z]
      apply Subtype.ext
      have a : ∀ x : Trit, PulseDirection.invert (PulseDirection.invert x) = x := by decide
      exact Prod.ext (funext fun r => (a _).symm) (funext fun r => (a _).symm)
    simp [lookup,e,ne]

theorem lookup_reverse (ok : Allowed d D F) (p : Pair inc) :
    lookup d F (flipPair inc p) = -lookup d F p := by
  by_cases e : recognises d p
  · obtain ⟨c,rfl⟩ := e
    rw [flip_origin,at_launch,at_launch,← ok.near c]
    exact (ok.labels (reverseBits d c)).symm
  · have ne : ¬recognises d (flipPair inc p) := by
      rintro ⟨c,z⟩
      apply e
      refine ⟨reverseBits d c,?_⟩
      rw [← flip_origin,← z]
      rfl
    simp [lookup,e,ne]

def scan (d : E → ℕ) (G : (E → Bool) → ℤ) (p : Pair inc) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, lookup d G ((dynamics inc)^[k] p)

theorem join_scan (d : E → ℕ) (p : Pair inc) (n m : ℕ) :
    scan d F p (n+m) = scan d F p n + scan d F ((dynamics inc)^[n] p) m := by
  unfold scan
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm n k,Function.iterate_add_apply]

theorem scan_shift (d : E → ℕ) (p : Pair inc) (n : ℕ) (e : (dynamics inc)^[n] p = p) (k : ℕ) :
    scan d F ((dynamics inc)^[k] p) n = scan d F p n := by
  have a := join_scan F d p k n
  rw [add_comm k n,join_scan,e] at a
  omega

theorem scans (inc : V → E → Prop) (ok : Allowed d D F) (n : ℕ) :
    Reader Set.univ n (fun p : Pair inc => scan d F p n) := by
  refine ⟨?_,?_,fun p e => scan_shift F d p n e,?_⟩
  · intro p q a
    have eq : p = q := by
      apply Subtype.ext
      apply Prod.ext
      · funext k
        exact congrArg Prod.fst (a k (Set.mem_univ k) 0).1
      · funext k
        exact congrArg Prod.snd (a k (Set.mem_univ k) 0).1
    rw [eq]
  · intro p
    unfold scan
    apply Finset.sum_congr rfl
    intro k hk
    clear hk
    have e : (dynamics inc)^[k] (relabel p) = relabel ((dynamics inc)^[k] p) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,relabel_step]
    rw [e,lookup_label F ok]
  · intro p e
    have rev := mirror p n
    rw [e] at rev
    rw [← scan_shift F d _ n rev 1]
    unfold scan
    rw [← Finset.sum_range_reflect (fun k => lookup d F ((dynamics inc)^[k] p)) n,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have lt := Finset.mem_range.mp hk
    have u := mirror ((dynamics inc)^[n-1-k] p) (k+1)
    rw [← Function.iterate_add_apply,show k+1+(n-1-k) = n by omega,e] at u
    rw [← Function.iterate_add_apply,u,lookup_reverse F ok]

-- Only one launch with the original boundary occurs per round trip.
theorem away (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0)
    (b : E → Bool) (k : ℕ) (lo : 0 < k) (lt : k < 2*travel D) :
    ¬ recognises d ((dynamics inc)^[k] (scene inc d b 0)) := by
  rintro ⟨c,e⟩
  by_cases left : k < travel D
  · exact interior_ne b h i hi k lo left d c e
  by_cases right : k = travel D
  · rw [right,reflection b h] at e
    have u : layer (opposite D d) (toggle d b) 0 i = layer d c 0 i :=
      congrArg (fun z : Pair inc => z.val.1 i) e
    have v : layer (opposite D d) (toggle d b) 1 i = layer d c 1 i :=
      congrArg (fun z : Pair inc => z.val.2 i) e
    rw [(initial _ _ i).1,(initial d c i).1] at u
    rw [(initial _ _ i).2,(initial d c i).2] at v
    rw [Option.some.inj v] at u
    simp [opposite,hi,colour,hd.ne'] at u
  obtain ⟨j,hj⟩ := reaches h i hi D le_rfl
  rw [show k = (k-travel D)+travel D by omega,Function.iterate_add_apply,reflection b h] at e
  exact interior_ne _ (reverse_corridor h) j (by simp [opposite,hj]) _ (by omega) (by omega) d c e

theorem once (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0) (b : E → Bool) :
    scan d F (scene inc d b 0) (2*travel D) = F b := by
  unfold scan
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by unfold travel; omega))]
  · rw [Function.iterate_zero_apply,at_launch]
  · intro k hk hn
    exact ite_eq_right (away h hd i hi b k (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hk))

theorem twice_read (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0)
    (ok : Allowed d D F) (b : E → Bool) :
    scan d F (scene inc d b 0) (4*travel D) = 2*F b := by
  rw [show 4*travel D = 2*travel D+2*travel D by omega,join_scan,round_trip b h,
    once F h hd i hi,once F h hd i hi]
  unfold both
  rw [ok.far,ok.near,neg_neg,two_mul]

-- Divide out the two identical readings. Round odd off-orbit values toward zero.
def half (n : ℤ) := if n < 0 then -((-n)/2) else n/2

theorem half_odd (n : ℤ) : half (-n) = -half n := by
  unfold half
  split_ifs <;> omega

theorem exact_response (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0) :
    (∃ J : Pair inc → ℤ, Reader Set.univ (4*travel D) J ∧
      ∀ b, J (scene inc d b 0) = F b) ↔ Allowed d D F := by
  constructor
  · rintro ⟨J,read,hit⟩
    have eq : (fun x => J (scene inc d x 0)) = F := funext hit
    exact eq ▸ required h read
  · intro ok
    let A := fun p : Pair inc => scan d F p (4*travel D)
    have read : Reader Set.univ (4*travel D) A := scans F inc ok _
    refine ⟨fun p => half (A p),⟨?_,?_,?_,?_⟩,?_⟩
    · intro p q e
      rw [read.visible p q e]
    · intro p
      rw [read.neutral]
    · intro p e k
      rw [read.shift p e k]
    · intro p e
      rw [read.odd p e,half_odd]
    · intro b
      change half (scan d F (scene inc d b 0) (4*travel D)) = F b
      rw [twice_read F h hd i hi ok]
      unfold half
      split <;> omega

theorem mode_allowed (h : Corridor inc d D) (hd : 0 < D) (A : Finset E)
    (near : (-1 : ℤ) ^ (A.filter (fun k => d k = 0)).card = -1)
    (far : (-1 : ℤ) ^ (A.filter (fun k => d k = D)).card = -1)
    (inner : (-1 : ℤ) ^ (A.filter (fun k => d k ≠ 0 ∧ d k ≠ D)).card = 1) :
    Allowed d D (parity A) := by
  let mid := fun k => if d k ≠ 0 ∧ d k ≠ D then 0 else 1
  have endEq : A.filter (fun k => opposite D d k = 0) = A.filter (fun k => d k = D) := by
    ext k
    have := h.bounded k
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr Iff.rfl
    unfold opposite
    omega
  have a (x : E → Bool) : parity A (toggle d x) = -parity A x := by
    rw [parity_flip,near,neg_one_mul]
  have c (x : E → Bool) : parity A (toggle (opposite D d) x) = -parity A x := by
    rw [parity_flip,endEq,far,neg_one_mul]
  have m (x : E → Bool) : parity A (toggle mid x) = parity A x := by
    rw [parity_flip]
    have q : (-1 : ℤ) ^ (A.filter (fun k => mid k = 0)).card = 1 := by
      simpa [mid] using inner
    rw [q,one_mul]
  refine ⟨?_,a,c⟩
  intro x
  have e : toggle mid x = toggle d (toggle (opposite D d) (fun k => !(x k))) := by
    funext k
    have le := h.bounded k
    unfold toggle colour opposite mid
    split_ifs <;> simp <;> omega
  have v := m x
  rw [e,a,c,neg_neg] at v
  exact v

-- Each permitted mode can be realised by itself, with coefficient 2^|E|.
theorem sharp_selection [Fintype E] (h : Corridor inc d D) (hd : 0 < D)
    (i : E) (hi : d i = 0) (A : Finset E) :
    (∃ J : Pair inc → ℤ, Reader Set.univ (4*travel D) J ∧
      coefficient A (fun b => J (scene inc d b 0)) ≠ 0) ↔
    (-1 : ℤ) ^ (A.filter (fun k => d k = 0)).card = -1 ∧
    (-1 : ℤ) ^ (A.filter (fun k => d k = D)).card = -1 ∧
    (-1 : ℤ) ^ (A.filter (fun k => d k ≠ 0 ∧ d k ≠ D)).card = 1 := by
  constructor
  · rintro ⟨J,ok,nz⟩
    exact walsh_selection h hd ok A nz
  · rintro ⟨a,b,c⟩
    obtain ⟨J,ok,eq⟩ := (exact_response (parity A) h hd i hi).mpr (mode_allowed h hd A a b c)
    refine ⟨J,ok,?_⟩
    have sq (x : E → Bool) : parity A x * parity A x = 1 := by
      unfold parity
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro k _
      cases x k <;> decide
    unfold coefficient
    simp only [eq,sq]
    simp

end
end DeepThought.PulseModes
