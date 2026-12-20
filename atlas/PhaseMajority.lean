import Mathlib
namespace DeepThought.PhaseMajority
open Finset
noncomputable section
variable {G : Type} [AddCommGroup G] {m d : ℕ}

def signal (w : ℕ → G) (s : Finset ℕ) := ∑ i ∈ s, w i
def works (m : ℕ) (w : ℕ → G) (noise : Fin d → G) (read : G → Bool) :=
  ∀ s ⊆ range (2*m+1), ∀ e, read (signal w s + noise e) = decide (m < s.card)

/-- Any nonempty block of voters can swing a suitable outside vote. -/
theorem pivotal (s : Finset ℕ) (inc : s ⊆ range (2*m+1)) (ne : s.Nonempty) :
    ∃ a ⊆ range (2*m+1), Disjoint a s ∧ a.card ≤ m ∧ m < (a ∪ s).card := by
  by_cases k : m < s.card
  · exact ⟨∅,empty_subset _,by simp,by simp,by simpa using k⟩
  let t := range (2*m+1) \ s
  have size : m ≤ t.card := by
    unfold t
    rw [card_sdiff_of_subset inc,card_range]
    omega
  have pos : 0 < (t.powersetCard m).card := by rw [card_powersetCard]; exact Nat.choose_pos size
  obtain ⟨a,h⟩ := card_pos.mp pos
  obtain ⟨sub,c⟩ := mem_powersetCard.mp h
  have dis : Disjoint a s := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (sub u)).2 v
  refine ⟨a,fun _ u => (mem_sdiff.mp (sub u)).1,dis,c.le,?_⟩
  rw [card_union_of_disjoint dis,c]
  exact Nat.lt_add_of_pos_right (card_pos.mpr ne)

theorem separated {w : ℕ → G} {noise : Fin d → G} {read : G → Bool}
    (h : works m w noise read) (s : Finset ℕ) (inc : s ⊆ range (2*m+1))
    (ne : s.Nonempty) (e f : Fin d) : noise e ≠ signal w s + noise f := by
  intro eq
  obtain ⟨a,sub,dis,lo,hi⟩ := pivotal s inc ne
  have p := h a sub e
  rw [eq,← add_assoc,show signal w a + signal w s = signal w (a ∪ s) from
    (sum_union dis).symm, h _ (union_subset sub inc),decide_eq_true hi,
    decide_eq_false (not_lt.mpr lo)] at p
  contradiction

theorem packing {w : ℕ → G} {noise : Fin d → G} {read : G → Bool}
    (h : works m w noise read) (inj : Function.Injective noise) :
    Function.Injective (fun p : Fin (2*m+2) × Fin d => signal w (range p.1.val) + noise p.2) := by
  have no (i j : Fin (2*m+2)) (e f : Fin d) (lt : i.val < j.val)
      (eq : signal w (range i.val) + noise e = signal w (range j.val) + noise f) : False := by
    let s := range j.val \ range i.val
    have inc : s ⊆ range (2*m+1) := by
      intro a ha
      have t := mem_range.mp (mem_sdiff.mp ha).1
      exact mem_range.mpr (by omega)
    have ne : s.Nonempty := ⟨i.val,mem_sdiff.mpr ⟨mem_range.mpr lt,by simp⟩⟩
    have a : signal w (range i.val) + signal w s = signal w (range j.val) := by
      rw [add_comm]
      exact sum_sdiff (range_mono lt.le)
    rw [← a,add_assoc] at eq
    exact separated h s inc ne e f (add_left_cancel eq)
  rintro ⟨i,e⟩ ⟨j,f⟩ eq
  rcases lt_trichotomy i.val j.val with t|t|t
  · exact (no i j e f t eq).elim
  · have k := Fin.ext t
    subst j
    exact Prod.ext rfl (inj (add_left_cancel eq))
  · exact (no j i f e t eq.symm).elim

theorem lower [Fintype G] {w : ℕ → G} {noise : Fin d → G} {read : G → Bool}
    (h : works m w noise read) (inj : Function.Injective noise) :
    (2*m+2)*d ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective _ (packing h inj)

abbrev Clock (m d : ℕ) := ZMod ((2*m+2)*d)
def noiseAt (m : ℕ) (e : Fin d) : Clock m d := e.val
def tick (m d : ℕ) (_ : ℕ) : Clock m d := d
def finish (m d : ℕ) (x : Clock m d) : Bool := decide ((m+1)*d ≤ x.val)

theorem value (m : ℕ) (e : Fin d) (s : Finset ℕ) (sub : s ⊆ range (2*m+1)) :
    (signal (tick m d) s + noiseAt m e).val = s.card*d + e.val := by
  have c := card_le_card sub
  rw [card_range] at c
  have b : s.card*d + e.val < (2*m+2)*d := by
    calc
      _ < (s.card+1)*d := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right d (by omega)
  have hd : 0 < d := e.isLt.bot_lt
  let : NeZero ((2*m+2)*d) := ⟨by positivity⟩
  simp only [signal,tick,noiseAt,sum_const,nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add]
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt b]

theorem tight (m d : ℕ) :
    Function.Injective (noiseAt (d := d) m) ∧ works m (tick m d) (noiseAt m) (finish m d) := by
  constructor
  · intro e f eq
    have a := value m e ∅ (empty_subset _)
    rw [eq,value m f ∅ (empty_subset _)] at a
    exact Fin.ext (Nat.add_left_cancel a.symm)
  · intro s sub e
    unfold finish
    rw [value m e s sub]
    by_cases k : m < s.card
    · have a : (m+1)*d ≤ s.card*d := Nat.mul_le_mul_right d k
      simp [k,show (m+1)*d ≤ s.card*d + e.val by omega]
    · have a := Nat.mul_le_mul_right d (not_lt.mp k)
      simp [k,show ¬(m+1)*d ≤ s.card*d + e.val by rw [Nat.add_mul,one_mul]; omega]

theorem nested {w : ℕ → G} {noise : Fin d → G} {read : G → Bool}
    (h : works m w noise read) (a b : Finset ℕ) (sub : a ⊆ b)
    (inc : b ⊆ range (2*m+1)) (e f : Fin d)
    (eq : signal w a + noise e = signal w b + noise f) : a = b := by
  by_contra ne
  have dif : (b \ a).Nonempty := by
    by_contra k
    apply ne
    exact Subset.antisymm sub (fun p hp => by
      by_contra np
      exact k ⟨p,mem_sdiff.mpr ⟨hp,np⟩⟩)
  have p : signal w a + signal w (b \ a) = signal w b := by
    rw [add_comm]
    exact sum_sdiff sub
  rw [← p,add_assoc] at eq
  exact separated h _ (fun _ m => inc (mem_sdiff.mp m).1) dif e f (add_left_cancel eq)

/-- At equality the noise clouds of adjacent contributions coincide. -/
theorem swapCloud [Fintype G] {w : ℕ → G} {noise : Fin d → G} {read : G → Bool}
    (h : works m w noise read) (inj : Function.Injective noise)
    (sat : Fintype.card G = (2*m+2)*d) (i : ℕ) (hi : i+1 < 2*m+1) (e : Fin d) :
    ∃ f, w (i+1) + noise e = w i + noise f := by
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨packing h inj,by simp [sat]⟩
  let s := insert (i+1) (range i)
  have inc : s ⊆ range (2*m+1) :=
    insert_subset (mem_range.mpr hi) (range_mono (by omega))
  obtain ⟨⟨k,f⟩,eq⟩ := bij.2 (signal w s + noise e)
  change signal w (range k.val) + noise f = signal w s + noise e at eq
  have size : s.card = i+1 := by simp [s]
  have key : k.val = i+1 := by
    rcases lt_trichotomy k.val (i+1) with lt|t|gt
    · have sub : range k.val ⊆ s := (range_mono (by omega : k.val ≤ i)).trans (subset_insert _ _)
      rw [← nested h _ _ sub inc f e eq,card_range] at size
      exact size
    · exact t
    · have sub : s ⊆ range k.val := insert_subset (mem_range.mpr gt) (range_mono (by omega))
      rw [nested h _ _ sub (range_mono (by omega)) e f eq.symm,card_range] at size
      exact size
  refine ⟨f,?_⟩
  rw [key,range_add_one] at eq
  simp only [signal,s,sum_insert (notMem_range_self),sum_insert (show i+1 ∉ range i by simp)] at eq
  exact add_left_cancel (a := ∑ j ∈ range i, w j) (by convert eq.symm using 1 <;> abel)

theorem aligned [Fintype G] {w : ℕ → G} {noise : Fin 1 → G} {read : G → Bool}
    (h : works m w noise read) (sat : Fintype.card G = 2*m+2)
    (i : ℕ) (hi : i < 2*m+1) : w i = w 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨f,hf⟩ := swapCloud h (fun _ _ _ => Subsingleton.elim _ _) (by simpa using sat) i hi 0
    rw [Subsingleton.elim f 0] at hf
    exact (add_right_cancel hf).trans (ih (by omega))

theorem fullCount [Fintype G] {w : ℕ → G} {noise : Fin 1 → G} {read : G → Bool}
    (h : works m w noise read) (sat : Fintype.card G = 2*m+2)
    (a b : Finset ℕ) (ha : a ⊆ range (2*m+1)) (hb : b ⊆ range (2*m+1)) :
    signal w a = signal w b ↔ a.card = b.card := by
  have total (s : Finset ℕ) (inc : s ⊆ range (2*m+1)) : signal w s = s.card • w 0 := by
    unfold signal
    rw [sum_congr (rfl : s = s) (g := fun _ => w 0)
      (fun i hi => aligned h sat i (mem_range.mp (inc hi))),sum_const]
  constructor
  · intro e
    have pa := card_le_card ha
    have pb := card_le_card hb
    rw [card_range] at pa pb
    let i : Fin (2*m+2) := ⟨a.card,by omega⟩
    let j : Fin (2*m+2) := ⟨b.card,by omega⟩
    have eq : signal w (range i.val) = signal w (range j.val) := by
      rw [total _ (range_mono pa),total _ (range_mono pb),card_range,card_range]
      rwa [total a ha,total b hb] at e
    have k : (i,(0 : Fin 1)) = (j,0) :=
      packing h (fun _ _ _ => Subsingleton.elim _ _) (congrArg (· + noise 0) eq)
    exact congrArg (fun p : Fin (2*m+2) × Fin 1 => p.1.val) k
  · intro e
    rw [total a ha,total b hb,e]
end
end DeepThought.PhaseMajority
