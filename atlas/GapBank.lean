import Mathlib
namespace DeepThought.GapBank
open Function

-- A collision separated by d silent pairs means every period divides 2d.
def fits (B : ℕ) (L : List ℕ) :=
  (∀ m ∈ L, 0 < m) ∧ ∀ d : ℕ, 0 < d → d ≤ B → ¬ ∀ m ∈ L, m ∣ 2*d

def best (B : ℕ) (L : List ℕ) :=
  fits B L ∧ ∀ K, fits B K → L.sum ≤ K.sum

variable {B m a b : ℕ} {L : List ℕ}

theorem front (h : best B L) (mem : m ∈ L) :
    ∃ R, best B (m::R) ∧ (∀ t ∈ L, t ≠ m → t ∈ R) := by
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨x ++ y,⟨?_,?_⟩,?_⟩
  · have eq (k : ℕ) : k ∈ m::(x++y) ↔ k ∈ x++m::y := by simp; tauto
    simpa only [fits,eq] using h.1
  · intro K fit
    simpa [List.sum_append,add_comm,add_left_comm,add_assoc] using h.2 K fit
  · simp; grind

theorem useful (h : best B (m::L)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ ¬ m ∣ 2*d ∧ (∀ t ∈ L, t ∣ 2*d) := by
  have pos := h.1.1 m (by simp)
  have fail : ¬ fits B L := by
    intro z
    have t := h.2 L z
    rw [List.sum_cons] at t
    omega
  have p : ∀ t ∈ L, 0 < t := fun t ht => h.1.1 t (by simp [ht])
  unfold fits at fail
  push Not at fail
  obtain ⟨d,a,b,c⟩ := fail p
  refine ⟨d,a,b,fun e => h.1.2 d a b ?_,c⟩
  simpa using And.intro e c

theorem no_factor (h : best B (a*b::L)) (ha : 1 < a) (hb : 1 < b)
    (co : a.Coprime b) : False := by
  have z : fits B (a::b::L) := by
    constructor
    · have p : ∀ t ∈ L, 0 < t := fun t ht => h.1.1 t (by simp [ht])
      simp only [List.forall_mem_cons]; exact ⟨by omega,by omega,p⟩
    · intro d hd le all
      simp only [List.forall_mem_cons] at all
      apply h.1.2 d hd le
      simp only [List.forall_mem_cons]
      exact ⟨co.mul_dvd_of_dvd_of_dvd all.1 all.2.1,all.2.2⟩
  have ne : a ≠ b := by
    rintro rfl
    simp at co
    omega
  have cost := h.2 _ z
  simp only [List.sum_cons] at cost
  rcases lt_or_gt_of_ne ne with e|e <;> nlinarith

theorem prime_power (h : best B L) (hm : m ∈ L) :
    2 < m ∧ IsPrimePow m := by
  obtain ⟨R,r,_⟩ := front h hm
  obtain ⟨d,_,_,miss,_⟩ := useful r
  have gt : 2 < m := by
    have p := h.1.1 _ hm
    by_contra! le
    interval_cases m <;> simp at miss
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨k,t,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) q hq.ne_one
  have kp : 0 < k := by
    by_contra! z
    have k0 : k = 0 := by omega
    rw [k0,pow_zero,one_mul] at e
    exact nd (e ▸ dv)
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro f; simp [f] at e; omega)
  have one : t = 1 := by
    by_contra n
    rw [e] at r
    exact no_factor r (one_lt_pow₀ hq.one_lt kp.ne') (by omega)
      ((hq.coprime_iff_not_dvd.mpr nd).pow_left k)
  rw [one,mul_one] at e
  exact ⟨gt,(isPrimePow_nat_iff m).mpr ⟨q,k,hq,kp,e.symm⟩⟩

theorem distinct (h : best B L) (x : a ∈ L) (y : b ∈ L) (div : a ∣ b) : a = b := by
  by_contra ne
  obtain ⟨R,r,keep⟩ := front h x
  obtain ⟨d,_,_,miss,all⟩ := useful r
  exact miss (div.trans (all b (keep b y (Ne.symm ne))))

theorem unique (h : best B L) : L.Nodup := by
  have fit : fits B L.dedup := by simpa [fits] using h.1
  have aux (K : List ℕ) (p : ∀ t ∈ K, 0 < t) :
      K.dedup.sum ≤ K.sum ∧ (K.sum ≤ K.dedup.sum → K.Nodup) := by
    induction K with
    | nil => simp
    | cons a K ih =>
      have pos := p a (by simp)
      obtain ⟨le,ok⟩ := ih (fun t ht => p t (by simp [ht]))
      by_cases m : a ∈ K
      · simp [m]; omega
      · simp [m,le]; exact ok
  exact (aux L h.1.1).2 (h.2 _ fit)

-- Every positive list passing the divisibility test works as modular wheels.
theorem sufficient (h : fits B L) (i j : ℕ) (le : i < j) (cap : j ≤ B) :
    ¬ ∀ m ∈ L, (2*i+1) ≡ (2*j+1) [MOD m] := by
  intro same
  apply h.2 (j-i) (by omega) (by omega)
  intro m hm
  have t := (Nat.modEq_iff_dvd' (by omega : 2*i+1 ≤ 2*j+1)).mp (same m hm)
  rwa [show 2*j+1-(2*i+1) = 2*(j-i) by omega] at t

theorem different_bases (h : best B L) {p i j : ℕ}
    (x : p^i ∈ L) (y : p^j ∈ L) : p^i = p^j := by
  rcases le_total i j with le|le
  · exact distinct h x y (Nat.pow_dvd_pow p le)
  · exact (distinct h y x (Nat.pow_dvd_pow p le)).symm
-- In a finite component, even transient behaviour ends by its size.
theorem eventually {S : Type} [Fintype S] (f : S → S) (x : S) (t : ℕ)
    (large : Fintype.card S ≤ t) :
    0 < minimalPeriod f (f^[t] x) := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card S+1) => f^[k.val] x) (by simp)
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ t ∧ f^[a] x = f^[b] x := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,by omega,e⟩
    · exact ⟨j,i,l,by omega,e.symm⟩
  obtain ⟨a,b,lt,le,h⟩ := pair
  have loop : IsPeriodicPt f (b-a) (f^[t] x) := by
    change f^[b-a] (f^[t] x) = f^[t] x
    rw [← iterate_add_apply,show b-a+t = (t-a)+b by omega,iterate_add_apply,← h,
        ← iterate_add_apply,Nat.sub_add_cancel (by omega : a ≤ t)]
  exact loop.minimalPeriod_pos (by omega)

-- Each component may have its own state type and transition law.
theorem necessary {I : Type} (idx : List I) (S : I → Type) [∀ i, Fintype (S i)]
    (f : ∀ i, S i → S i) (x : ∀ i, S i)
    (observe : ∀ t d : ℕ, 0 < d → d ≤ B →
      ¬ ∀ i ∈ idx, (f i)^[2*d+1] ((f i)^[t] (x i)) = f i ((f i)^[t] (x i))) :
    ∃ L, fits B L ∧ L.sum ≤ (idx.map (fun i => Fintype.card (S i))).sum ∧
      (L.sum = (idx.map (fun i => Fintype.card (S i))).sum →
       ∀ i ∈ idx, minimalPeriod (f i) ((f i)^[L.sum] (x i)) = Fintype.card (S i)) := by
  let t := (idx.map (fun i => Fintype.card (S i))).sum
  let m := fun i => minimalPeriod (f i) ((f i)^[t] (x i))
  refine ⟨idx.map m,⟨?_,?_⟩,?_⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    apply eventually
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro d hd le all
    apply observe t d hd le
    intro i hi
    have v : m i ∣ 2*d := all _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have eq := isPeriodicPt_iff_minimalPeriod_dvd.mpr v
    rw [iterate_succ_apply',eq.eq]
  · have cost (K : List I) :
        (K.map m).sum ≤ (K.map (fun i => Fintype.card (S i))).sum := by
      induction K with
      | nil => simp
      | cons i K ih =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add minimalPeriod_le_card ih
    refine ⟨cost idx,?_⟩
    have tight (K : List I) (eq : (K.map m).sum = (K.map (fun i => Fintype.card (S i))).sum) :
        ∀ i ∈ K, m i = Fintype.card (S i) := by
      induction K with
      | nil => simp
      | cons i K ih =>
        simp only [List.map_cons,List.sum_cons] at eq
        have a : m i ≤ Fintype.card (S i) := minimalPeriod_le_card
        have b := cost K
        simp only [List.forall_mem_cons]
        exact ⟨by omega,ih (by omega)⟩
    intro eq
    rw [eq]
    exact tight idx eq

end DeepThought.GapBank
