import PeerFibres
namespace DeepThought.PeerProbe
open DeepThought.PeerClock DeepThought.PeerFibres DeepThought.PhaseCrossing
open DeepThought.SineClock Real
noncomputable section
variable {s u : Finset ℕ} {v w : ↥s → ℝ}

theorem hiddenUnique (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (k : ℕ)
    (x y : candidates v w u k)
    (h : x.val.val ≡ y.val.val [MOD size (s \ u)]) : x = y := by
  have hx := (traceCriterion hs hu a d _ _).mp x.property
  have hy := (traceCriterion hs hu a d _ _).mp y.property
  have known := (pack (fun p hp => hs p (hu hp)) _ _).mpr (hx.trans hy.symm)
  have unseen := (pack (s := s \ u) (fun p hp => hs p (Finset.mem_sdiff.mp hp).1) _ _).mpr h
  have z : x.val.val ≡ y.val.val [MOD size s] := by
    apply (pack hs _ _).mp
    intro p hp
    by_cases l : p ∈ u
    · exact known p l
    · exact unseen p (Finset.mem_sdiff.mpr ⟨hp,l⟩)
  rw [Nat.ModEq,Nat.mod_eq_of_lt x.val.isLt,Nat.mod_eq_of_lt y.val.isLt] at z
  exact Subtype.ext (Fin.ext z)

theorem allResidues (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (k r : ℕ) (l : r < size (s \ u)) :
    ∃ x : candidates v w u k, x.val.val % size (s \ u) = r := by
  let e := fibreEquiv hs hu a d k
  have pos : 0 < size (s \ u) := by omega
  let f := fun i => (⟨(e.symm i).val.val % size (s \ u),Nat.mod_lt _ pos⟩ : Fin (size (s \ u)))
  have inj : Function.Injective f := by
    intro i j eq
    exact e.symm.injective (hiddenUnique hs hu a d k _ _ (congrArg Fin.val eq))
  obtain ⟨i,h⟩ := Finite.surjective_of_injective inj ⟨r,l⟩
  exact ⟨e.symm i,congrArg Fin.val h⟩

variable [Nonempty ↥s]

/-- Replace only selected sector labels for one query. -/
def mask (u : Finset ℕ) (q : ↥s → ℕ) (slot : ℕ) (i : ↥s) :=
  if i.val ∈ u then q i else labels s slot i

def probe (v w : ↥s → ℝ) (u : Finset ℕ) (q : ↥s → ℕ) (slot n : ℕ) :=
  ∀ i : ↥s, home i.val (path v w (mask u q slot) (n*(2*π)/mean w) i)

theorem factors (hs : ∀ p ∈ s, Nat.Prime p)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w)
    (u : Finset ℕ) (q : ↥s → ℕ) (slot n : ℕ) :
    probe v w u q slot n ↔
      (∀ i : ↥s, i.val ∈ u → i.val ∣ n + q i) ∧ n ≡ slot [MOD size (s \ u)] := by
  let t := n*(2*π)/mean w
  have ht : 0 ≤ t := by unfold t; positivity
  have hit : t * mean w = n*(2*π) := div_mul_cancel₀ _ pos.ne'
  have localTest (i : ↥s) : i.val ∣ n + labels s slot i ↔ n ≡ slot [MOD i.val] := by
    have z : slot + labels s slot i ≡ 0 [MOD i.val] := by
      have e : slot ≡ slot%i.val [MOD i.val] := by simp [Nat.ModEq]
      apply (e.add_right _).trans
      rw [labels,Nat.add_sub_of_le (Nat.mod_lt _ (hs _ i.property).pos).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ (h.trans z.symm),
      fun h => (h.add_right _).trans z⟩
  have tail : ∀ p ∈ s \ u, Nat.Prime p := fun p h => hs p (Finset.mem_sdiff.mp h).1
  rw [size,← pack tail]
  change (∀ i : ↥s, home i.val (path v w (mask u q slot) t i)) ↔ _
  simp only [atCrossing a d _ ht _ _ n hit]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [mask,hi] using h i
    · intro p hp
      obtain ⟨l,r⟩ := Finset.mem_sdiff.mp hp
      apply (localTest ⟨p,l⟩).mp
      simpa [mask,r] using h ⟨p,l⟩
  · rintro ⟨h,g⟩ i
    by_cases l : i.val ∈ u
    · simpa [mask,l] using h i l
    · simpa [mask,l] using (localTest i).mpr (g i.val (Finset.mem_sdiff.mpr ⟨i.property,l⟩))

theorem aligned (hs : ∀ p ∈ s, Nat.Prime p)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w)
    (u : Finset ℕ) (slot n : ℕ) :
    probe v w u (labels s n) slot n ↔ n ≡ slot [MOD size (s \ u)] := by
  rw [factors hs a d pos,and_iff_right_iff_imp]
  intro _ i _
  have h := Nat.mod_add_div n i.val
  unfold labels
  have r := Nat.mod_lt n (hs _ i.property).pos
  exact ⟨n / i.val + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩

theorem sufficient (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w) (k : ℕ)
    {x y : candidates v w u k}
    (seen : ∀ n < size (s \ u) - 1,
      probe v w u (labels s n) x.val.val n ↔ probe v w u (labels s n) y.val.val n) :
    x = y := by
  let R := size (s \ u)
  have rp : 0 < R := positive (fun p hp => hs p (Finset.mem_sdiff.mp hp).1)
  have xlt := Nat.mod_lt x.val.val rp
  have ylt := Nat.mod_lt y.val.val rp
  have eq (n : ℕ) (l : n < R - 1) :
      n = x.val.val % R ↔ n = y.val.val % R := by
    have t := seen n l
    rw [aligned hs a d pos,aligned hs a d pos] at t
    change n % R = x.val.val % R ↔ n % R = y.val.val % R at t
    rwa [Nat.mod_eq_of_lt (by omega : n < R)] at t
  apply hiddenUnique hs hu a d k
  change x.val.val % R = y.val.val % R
  by_cases h : x.val.val % R < R - 1
  · exact (eq _ h).mp rfl
  by_cases g : y.val.val % R < R - 1
  · exact ((eq _ g).mpr rfl).symm
  omega

/-- Even simultaneous access to every allowed mask at earlier crossings
cannot separate the final two candidates. -/
theorem necessary (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) (pos : 0 < mean w) (k L : ℕ)
    (short : L < size (s \ u) - 1) :
    ∃ x y : candidates v w u k, x ≠ y ∧ ∀ n < L, ∀ q : ↥s → ℕ,
      ¬ probe v w u q x.val.val n ∧ ¬ probe v w u q y.val.val n := by
  let R := size (s \ u)
  change L < R - 1 at short
  obtain ⟨x,hx⟩ := allResidues hs hu a d k (R-2) (by change R-2 < R; omega)
  obtain ⟨y,hy⟩ := allResidues hs hu a d k (R-1) (by change R-1 < R; omega)
  change x.val.val % R = R-2 at hx
  change y.val.val % R = R-1 at hy
  refine ⟨x,y,?_,?_⟩
  · intro e
    rw [e] at hx
    omega
  · intro n l q
    rw [factors hs a d pos,factors hs a d pos]
    have e : n % R = n := Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have t : n % R = x.val.val % R := h.2
      omega
    · intro h
      have t : n % R = y.val.val % R := h.2
      omega

omit [Nonempty ↥s] in
/-- A probe can be implemented by offsets in the measurement channel.
The selected labels agree with k throughout the candidate set. -/
theorem readoutShift (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ⊆ s)
    (a : narrow v) (d : narrow w) {k : ℕ} (x : candidates v w u k)
    (q : ↥s → ℕ) (t : ℝ) (i : ↥s) :
    path v w (mask u q x.val.val) t i = path v w (labels s x.val.val) t i +
      (if i.val ∈ u then ((q i : ℝ) - labels s k i)*(2*π) else 0) := by
  by_cases h : i.val ∈ u
  · have eq := (traceCriterion hs hu a d _ _).mp x.property
    have e : x.val.val % i.val = k % i.val :=
      (pack (s := u) (fun p l => hs p (hu l)) _ _).mpr eq i.val h
    simp only [path,mask,ite_eq_left h,labels,e]
    ring
  · simp [path,mask,h]
end
end DeepThought.PeerProbe
