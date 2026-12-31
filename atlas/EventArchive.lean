import Mathlib

namespace DeepThought.EventArchive

open Finset
noncomputable section

-- K usable initial states, R possible values on an exchanged port.
def width (K R : ℕ) : ℕ → ℕ
  | 0 => K
  | j+1 => (width K R j + R - 1) / R

def cost (K R N : ℕ) : ℕ := ∑ j ∈ range (N+1), 2^j * width K R j

def layer (K R j : ℕ) : Finset (List Bool × ℕ) :=
  ((univ : Finset (Fin j → Bool)).image List.ofFn) ×ˢ range (width K R j)

def pool (K R N : ℕ) := (range (N+1)).biUnion (layer K R)

theorem layerSpec {K R j i : ℕ} {h : List Bool} :
    (h,i) ∈ layer K R j ↔ h.length = j ∧ i < width K R j := by
  simp only [layer,mem_product,mem_image,mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨⟨x,rfl⟩,hi⟩
    exact ⟨List.length_ofFn,hi⟩
  · rintro ⟨rfl,hi⟩
    exact ⟨⟨h.get, by simp⟩,hi⟩

theorem poolSpec {K R N i : ℕ} {h : List Bool} :
    (h,i) ∈ pool K R N ↔ h.length ≤ N ∧ i < width K R h.length := by
  simp only [pool,mem_biUnion,mem_range,layerSpec]
  constructor
  · rintro ⟨_,hj,rfl,hi⟩
    exact ⟨by omega,hi⟩
  · rintro ⟨hj,hi⟩
    exact ⟨h.length,by omega,rfl,hi⟩

theorem poolSize (K R N : ℕ) : (pool K R N).card = cost K R N := by
  unfold pool
  rw [card_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [layer,card_product,card_range,card_image_of_injective _ List.ofFn_injective]
    simp
  · intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨h,l⟩ hi hj
    exact ne ((layerSpec.mp hi).1.symm.trans (layerSpec.mp hj).1)

abbrev Slot (K R N : ℕ) := ↥(pool K R N)
abbrev Moves (M R : ℕ) := Bool → Equiv.Perm (Fin M × Fin R)

-- Newest symbol first. The incoming port is reset by the environment.
def run {M R : ℕ} (p : Moves M R) (z : Fin R) (x : Fin M) : List Bool → Fin M
  | [] => x
  | b::h => (p b (run p z x h,z)).1

def works (M K R N : ℕ) (z : Fin R) : Prop :=
  ∃ (p : Moves M R) (init : Fin K ↪ Fin M) (read : Fin M → List Bool),
  ∀ (i : Fin K) (h : List Bool), h.length ≤ N → read (run p z (init i) h) = h

section Lower
variable {M K R N : ℕ} (p : Moves M R) (z : Fin R) (init : Fin K ↪ Fin M)

def reach (h : List Bool) := univ.image fun i => run p z (init i) h

theorem stepSize (b : Bool) (h : List Bool) :
    (reach p z init h).card ≤ (reach p z init (b::h)).card * R := by
  let pair := fun x : Fin M => p b (x,z)
  have inj : Function.Injective pair := by
    intro x y e
    exact congrArg Prod.fst ((p b).injective e)
  have sub : (reach p z init h).image pair ⊆
      (reach p z init (b::h)) ×ˢ (univ : Finset (Fin R)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,mem_univ _⟩
  have e := card_le_card sub
  rwa [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at e

theorem reachSize (h : List Bool) : width K R h.length ≤ (reach p z init h).card := by
  induction h with
  | nil =>
    change K ≤ (univ.image (fun i => init i)).card
    rw [card_image_of_injective _ init.injective,card_univ,Fintype.card_fin]
  | cons b h ih =>
    rw [List.length_cons,width,Nat.div_le_iff_le_mul (by have := z.isLt; omega)]
    have := stepSize p z init b h
    omega

theorem necessary (hw : works M K R N z) : cost K R N ≤ M := by
  obtain ⟨move,start,read,ok⟩ := hw
  have hc (h : List Bool) : Nonempty (Fin (width K R h.length) ↪ ↥(reach move z start h)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using reachSize move z start h
  let choose := fun h => Classical.choice (hc h)
  let enc := fun x : Slot K R N =>
    (choose x.val.1 ⟨x.val.2,(poolSpec.mp x.property).2⟩).val
  have key (x : Slot K R N) : read (enc x) = x.val.1 := by
    have he : enc x ∈ reach move z start x.val.1 :=
      (choose x.val.1 ⟨x.val.2,(poolSpec.mp x.property).2⟩).property
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    rw [← hi]
    exact ok i _ (poolSpec.mp x.property).1
  have inj : Function.Injective enc := by
    rintro ⟨⟨h,i⟩,hi⟩ ⟨⟨t,j⟩,hj⟩ eq
    have e : h = t := (key _).symm.trans ((congrArg read eq).trans (key _))
    subst t
    have a := (choose h).injective (a₁ := ⟨i,(poolSpec.mp hi).2⟩)
      (a₂ := ⟨j,(poolSpec.mp hj).2⟩) (Subtype.ext eq)
    have ij : i = j := congrArg Fin.val a
    subst j
    rfl
  simpa [Slot,poolSize] using Fintype.card_le_of_injective enc inj

end Lower

section Upper
variable {M K R N : ℕ}

abbrev OpenSlot (K R N : ℕ) := { x : Slot K R N // x.val.1.length < N }

theorem quotientFits (z : Fin R) {i j : ℕ} (hi : i < width K R j) :
    i / R < width K R (j+1) := by
  have hr : 0 < R := by have := z.isLt; omega
  rw [width,Nat.div_lt_iff_lt_mul hr]
  have h := Nat.div_add_mod (width K R j + R - 1) R
  have l := Nat.mod_lt (width K R j + R - 1) hr
  rw [Nat.mul_comm]
  omega

def advance (z : Fin R) (b : Bool) (x : OpenSlot K R N) : Slot K R N :=
  ⟨(b::x.val.val.1,x.val.val.2 / R),poolSpec.mpr
    ⟨x.property,quotientFits z (poolSpec.mp x.val.property).2⟩⟩

def residue (z : Fin R) (x : OpenSlot K R N) : Fin R :=
  ⟨x.val.val.2 % R,Nat.mod_lt _ (by have := z.isLt; omega)⟩

theorem install (z : Fin R) (emb : Slot K R N ↪ Fin M) (b : Bool) :
    ∃ σ : Equiv.Perm (Fin M × Fin R), ∀ x : OpenSlot K R N,
    σ (emb x.val,z) = (emb (advance z b x),residue z x) := by
  apply Equiv.Perm.exists_extending_pair
    (fun x : OpenSlot K R N => (emb x.val,z))
    (fun x => (emb (advance z b x),residue z x))
  · intro x y e
    exact Subtype.ext (emb.injective (congrArg Prod.fst e))
  · intro x y e
    have a := emb.injective (congrArg Prod.fst e)
    have t : b::x.val.val.1 = b::y.val.val.1 := congrArg (fun v => v.val.1) a
    have q : x.val.val.2 / R = y.val.val.2 / R := congrArg (fun v => v.val.2) a
    have r : x.val.val.2 % R = y.val.val.2 % R :=
      congrArg Fin.val (congrArg Prod.snd e)
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (List.cons.inj t).2 ?_
    exact (Nat.div_add_mod x.val.val.2 R).symm.trans (by rw [q,r,Nat.div_add_mod])

theorem sufficient (z : Fin R) (hc : cost K R N ≤ M) : works M K R N z := by
  obtain ⟨emb⟩ : Nonempty (Slot K R N ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Slot,poolSize] using hc)
  choose move acts using install z emb
  let root : Fin K → Slot K R N := fun i =>
    ⟨([],i.val),poolSpec.mpr ⟨Nat.zero_le _,i.isLt⟩⟩
  let start : Fin K ↪ Fin M :=
    ⟨fun i => emb (root i), by
      intro i j e
      exact Fin.ext (congrArg (fun v => v.val.2) (emb.injective e))⟩
  let read := Function.extend emb (fun x => x.val.1) (fun _ => [])
  refine ⟨move,start,read,?_⟩
  intro i h len
  have coded : ∃ x : Slot K R N, x.val.1 = h ∧ run move z (start i) h = emb x := by
    induction h with
    | nil => exact ⟨root i,rfl,rfl⟩
    | cons b h ih =>
      rw [List.length_cons] at len
      obtain ⟨x,hx,eq⟩ := ih (by omega)
      let xx : OpenSlot K R N := ⟨x,by rw [hx]; omega⟩
      refine ⟨advance z b xx,congrArg (List.cons b) hx,?_⟩
      rw [run,eq]
      exact congrArg Prod.fst (acts b xx)
  obtain ⟨x,hx,e⟩ := coded
  rw [e]
  exact (emb.injective.extend_apply (fun x => x.val.1) (fun _ => []) x).trans hx

theorem sharpCapacity (z : Fin R) :
    works M K R N z ↔ cost K R N ≤ M := ⟨necessary z, sufficient z⟩

end Upper

-- Arithmetic of the state budget. M, K and R count states, not bits.
theorem ceiling (K R b : ℕ) (hr : 0 < R) :
    width K R 1 ≤ b ↔ K ≤ b * R := by
  rw [width,width,Nat.div_le_iff_le_mul hr]
  omega

theorem rounded (K R : ℕ) (hr : 0 < R) :
    K ≤ width K R 1 * R ∧ width K R 1 * R + 1 ≤ K + R := by
  refine ⟨(ceiling K R _ hr).mp le_rfl,?_⟩
  rw [width,width,Nat.mul_comm]
  have := Nat.mul_div_le (K+R-1) R
  omega

theorem shiftWidth (K R j : ℕ) : width K R (j+1) = width (width K R 1) R j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [width, ih]; rfl

theorem zeroCost (K R : ℕ) : cost K R 0 = K := by simp [cost,width]

theorem splitCost (K R n : ℕ) :
    cost K R (n+1) = K + 2 * cost (width K R 1) R n := by
  unfold cost
  rw [sum_range_succ',Finset.mul_sum,add_comm]
  simp only [pow_zero,one_mul]
  rw [show width K R 0 = K from rfl]
  apply congrArg (K + ·)
  apply sum_congr rfl
  intro j _
  rw [shiftWidth,pow_succ]
  ring

theorem floorCost (K R n : ℕ) (hk : 0 < K) (hr : 0 < R) :
    K + 2^(n+1) ≤ cost K R n + 2 := by
  induction n generalizing K with
  | zero => rw [zeroCost]; omega
  | succ n ih =>
    have hp : 0 < width K R 1 := by
      by_contra! e
      have c := (ceiling K R 0 hr).mp e
      omega
    have := ih _ hp
    rw [splitCost,pow_succ]
    omega

theorem unitCost (R n : ℕ) (hr : 0 < R) : cost 1 R n + 1 = 2^(n+1) := by
  have u : width 1 R 1 = 1 := by
    have h := ceiling 1 R 0 hr
    have g := ceiling 1 R 1 hr
    simp at h g
    omega
  induction n with
  | zero => rw [zeroCost]; rfl
  | succ n ih => rw [splitCost,u,pow_succ]; omega

-- At the minimum binary memory size there is room for just two spare
-- states beyond one per nonempty history. The first write must do the work.
theorem edge (K R n : ℕ) (hk : 4 ≤ K) (hr : 0 < R) :
    cost K R (n+2) ≤ K + 2^(n+3) ↔ K ≤ 2*R := by
  have hp : 0 < width K R 1 := by
    by_contra! e
    have := (ceiling K R 0 hr).mp e
    omega
  rw [← ceiling K R 2 hr,splitCost]
  constructor
  · intro bound
    have h := floorCost _ _ (n+1) hp hr
    rw [pow_succ _ (n+2)] at bound
    change width K R 1 + 2^(n+2) ≤ _ at h
    omega
  · intro w
    have : 2 ≤ R := by have := (ceiling K R 2 hr).mp w; omega
    have u : width (width K R 1) R 1 = 1 := by
      have h := ceiling (width K R 1) R 0 hr
      have g := ceiling (width K R 1) R 1 hr
      simp at h g
      omega
    rw [splitCost _ _ n,u,pow_succ _ (n+2),pow_succ _ (n+1)]
    have := unitCost R n hr
    omega

theorem roundingSum (K R n : ℕ) (hr : 0 < R) :
    R * cost K R n + 2*(R-1) ≤ R*K + 2*cost K R n + (R-1)*2^(n+1) := by
  induction n generalizing K with
  | zero => rw [zeroCost]; norm_num; omega
  | succ n ih =>
    have step := ih (width K R 1)
    have h := (rounded K R hr).2
    rw [splitCost,pow_succ]
    have he : R-1 + 1 = R := by omega
    nlinarith only [step,h,he]

-- Doubling the number of live states at the edge supports port size 4T.
theorem oneMore (T n : ℕ) (ht : 1 < T) :
    cost ((T-1)*2^(n+2)) (4*T) n ≤ T*2^(n+2) := by
  have h := roundingSum ((T-1)*2^(n+2)) (4*T) n (by omega)
  have e : (T-1)*2^(n+2) + 2^(n+2) = T*2^(n+2) := by
    exact (show (T-1)*2^(n+2) + 2^(n+2) = _ from by rw [← Nat.succ_mul]; congr 1; omega)
  by_contra! bad
  have hh := Nat.mul_le_mul_left (4*T-2)
    (show T*2^(n+2)+1 ≤ cost ((T-1)*2^(n+2)) (4*T) n from bad)
  have he : 4*T-2+2 = 4*T := by omega
  have pos : 0 < 2^(n+1) := by positivity
  have r := congrArg (fun q : ℕ => q * 2^(n+1)) (show 4*T-1+1=4*T by omega)
  have t := congrArg (fun q : ℕ => q * (cost ((T-1)*2^(n+2)) (4*T) n)) he
  have u := congrArg (fun q : ℕ => q * (T*2^(n+2)+1)) he
  have v := congrArg (fun q : ℕ => (4*T)*q) e
  generalize cost ((T-1)*2^(n+2)) (4*T) n = y at *
  rw [pow_succ _ (n+1)] at v hh u h
  nlinarith only [h,hh,t,u,r,v,he,pos,show 2 ≤ 4*T by omega]

-- With a 2T port the minimal number of live states grows as (2T)^N.
theorem narrowLower (K T N : ℕ) (ht : 1 < T) (hk : 0 < K)
    (budget : T * cost K (2*T) N ≤ T*K + cost K (2*T) N) :
    (2*T)^N ≤ cost K (2*T) N := by
  induction N generalizing K with
  | zero => rw [zeroCost,pow_zero]; exact hk
  | succ N ih =>
    let q := width K (2*T) 1
    have hq : K ≤ q*(2*T) := (rounded K (2*T) (by omega)).1
    have pos : 0 < q := by
      by_contra! e
      rw [show q = 0 by omega] at hq
      omega
    rw [splitCost] at budget ⊢
    have h : 2*T * cost q (2*T) N ≤ K + 2*cost q (2*T) N := by
      dsimp [q]
      nlinarith only [budget]
    have hi := ih q pos (by nlinarith only [h,hq])
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left _ hi) h

theorem narrowUpper (T n P : ℕ) (ht : 1 < T) :
    cost ((2*T-2)*((2*T)^n*P)) (2*T) (n+1) ≤ (2*T)^(n+1)*P := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,pow_one,splitCost,zeroCost]
    have h : width ((2*T-2)*P) (2*T) 1 ≤ P := by
      rw [ceiling _ _ _ (by omega)]
      nlinarith [Nat.mul_le_mul_right P (show 2*T-2 ≤ 2*T by omega)]
    nlinarith [congrArg (· * P) (show 2*T-2+2=2*T by omega)]
  | succ n ih =>
    let q := (2*T-2)*((2*T)^n*P)
    have e : (2*T-2)*((2*T)^(n+1)*P) = q*(2*T) := by unfold q; ring
    have hw : width (q*(2*T)) (2*T) 1 = q := by
      have hp : 0 < 2*T := by omega
      apply le_antisymm ((ceiling _ _ _ hp).mpr le_rfl)
      exact (Nat.le_of_mul_le_mul_right (rounded (q*(2*T)) _ hp).1 hp)
    rw [splitCost,e,hw]
    have hh := congrArg (fun a : ℕ => a*((2*T)^(n+1)*P)) (show 2*T-2+2=2*T by omega)
    unfold q at *
    rw [pow_succ _ (n+1)]
    nlinarith only [ih,hh,e]

theorem startCost (K R n : ℕ) : K ≤ cost K R n := by
  cases n with
  | zero => rw [zeroCost]
  | succ n => rw [splitCost]; omega

theorem portFloor (K R P j : ℕ) (hr : 0 < R) (fit : cost K R (j+1) ≤ K+P) :
    2*K ≤ R*P := by
  rw [splitCost] at fit
  have h := startCost (width K R 1) R j
  have ht := (rounded K R hr).1
  nlinarith only [ht, Nat.mul_le_mul_left R (show 2 * width K R 1 ≤ P by omega)]

-- Numerical implications used in the clock example. The probability laws
-- and correspondence to the clock are argued separately in the note.
theorem overlapBound (c : ℚ) (h : 3/4 ≤ c) : 1/30 < 25/416 * c^2 := by
  nlinarith

theorem cleanScale : (180001:ℚ)*(1/30)^2/2 > 100 ∧
    50*180001 ≤ (32000000:ℕ) ∧ (8/3:ℚ)^100 > 2^140 := by decide +kernel

theorem totalRisk : (3/10^13:ℚ)+1/2^48+(50*10^9+1)/2^140 < 31/10^14 := by
  decide +kernel

theorem cadence : (56/120:ℚ)*(5/16) = 7/48 ∧
    (56/120:ℚ)*(2/16) = 7/120 := by norm_num

end
end DeepThought.EventArchive
