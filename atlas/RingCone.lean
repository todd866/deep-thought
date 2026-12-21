import RingCut
namespace DeepThought.RingCone
open DeepThought.RingRelax DeepThought.RingPulse DeepThought.RingAsync DeepThought.RingCut
noncomputable section

/-- Site i at depth k forces this minimum progress at every other site. -/
def gap (i j : ℕ) := (i-j)+(j-i)
def tent (i k : ℕ) : Depth := fun j => k - gap i j

theorem tentCut (i k : ℕ) : finiteCut (tent i k) := by
  constructor
  · intro j
    unfold tent gap
    omega
  · refine ⟨i+k,fun j h => ?_⟩
    unfold tent gap
    omega

theorem slope (d : Depth) (h : smooth d) (i n : ℕ) :
    d i ≤ d (i+n)+n ∧ d (i+n) ≤ d i+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h (i+n)
    rw [← Nat.add_assoc i n 1]
    omega

theorem minimal (d : Depth) (h : smooth d) (i k : ℕ) (u : k ≤ d i) :
    tent i k ≤ d := by
  intro j
  change k - gap i j ≤ d j
  rw [Nat.sub_le_iff_le_add]
  unfold gap
  rcases le_total i j with l|l
  · have p := slope d h i (j-i)
    rw [Nat.add_sub_of_le l] at p
    omega
  · have p := slope d h j (i-j)
    rw [Nat.add_sub_of_le l] at p
    omega

/-- Event (i,a) denotes completion number a+1. Includes reflexive dependence. -/
def requiresEvent (i a j b : ℕ) :=
  ∀ d : Depth, finiteCut d → a < d i → b < d j

theorem forced (i a j b : ℕ) : requiresEvent i a j b ↔ b + gap i j ≤ a := by
  constructor
  · intro h
    have p := h _ (tentCut i (a+1)) (by simp [tent,gap])
    unfold tent at p
    omega
  · intro h d hd u
    have p : tent i (a+1) j ≤ d j := minimal d hd.1 i (a+1) u j
    unfold tent at p
    omega

theorem distance (i j n : ℕ) :
    (∀ d : Depth, finiteCut d → d i ≤ d j + n) ↔ gap i j ≤ n := by
  constructor
  · intro h
    have u := h _ (tentCut i (gap i j))
    unfold tent gap at *
    omega
  · intro h d hd
    have p : tent i (d i) j ≤ d j := minimal d hd.1 i (d i) le_rfl j
    unfold tent at p
    omega

theorem eitherOrder (i a j b : ℕ) (p : ¬ requiresEvent i a j b)
    (q : ¬ requiresEvent j b i a) (e : Depth) (he : finiteCut e)
    (hi : a < e i) (hj : b < e j) :
    ∃ u v : Depth, Path (fun _ => 0) u ∧ Path (fun _ => 0) v ∧
      Path u e ∧ Path v e ∧ a < u i ∧ u j ≤ b ∧ b < v j ∧ v i ≤ a := by
  rw [forced] at p q
  refine ⟨tent i (a+1),tent j (b+1),fill _ (tentCut _ _) _ (fun _ => Nat.zero_le _),
    fill _ (tentCut _ _) _ (fun _ => Nat.zero_le _),
    fill e he _ (minimal e he.1 i _ hi),fill e he _ (minimal e he.1 j _ hj),?_⟩
  unfold tent gap at *
  omega

theorem localValue (x y : Profile) (t i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+t → x j = y j) :
    flow x t i = flow y t i := by
  induction t generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ t ih =>
    rw [flow,flow,step,step,ih i (fun j l u => h j l (by omega)),
      ih (i+1) (fun j l u => h j (by omega) (by omega))]

theorem localMeter (x y : Profile) (t i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+t → x j = y j) :
    meter x i t = meter y i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [meter,meter,localValue x y _ _ h,ih (fun j l u => h j l (by omega))]

theorem strict (x y : Profile) (h : ∀ j, x j ≤ y j) (t i : ℕ) :
    flow x t i < flow y t i ↔ ∃ j, i ≤ j ∧ j ≤ i+t ∧ x j < y j := by
  have weak (n a : ℕ) : flow x n a ≤ flow y n a := by
    induction n generalizing a with
    | zero => exact h a
    | succ n ih =>
      rw [flow,flow,step,step]
      linarith [ih a,ih (a+1)]
  induction t generalizing i with
  | zero =>
    simp only [flow,Nat.add_zero]
    constructor
    · exact fun e => ⟨i,le_rfl,le_rfl,e⟩
    · rintro ⟨j,l,u,e⟩
      rwa [le_antisymm l u]
  | succ t ih =>
    constructor
    · intro lt
      by_contra! ne
      exact lt.ne (localValue x y _ _ (fun j l u => le_antisymm (h j) (ne j l u)))
    · rintro ⟨j,l,u,e⟩
      rw [flow,flow,step,step]
      by_cases eq : j = i
      · have v := (ih i).mpr ⟨j,l,by omega,e⟩
        linarith [weak t (i+1)]
      · have v := (ih (i+1)).mpr ⟨j,by omega,by omega,e⟩
        linarith [weak t i]

theorem sameCell (x y : Profile) (p : ℕ → ℕ) (n i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i + depth p n i → x j = y j) :
    execute x p n i = execute y p n i := by
  rw [(invariant x p n).2,(invariant y p n).2]
  simp only [render,localValue x y _ _ h,localMeter x y _ _ h]
  rw [localValue x y (depth p n i - 1) i (fun j l u => h j l (by omega))]

theorem sensitivity (p : ℕ → ℕ) (n i j : ℕ) :
    (∃ x y : Profile, (∀ a, a ≠ j → x a = y a) ∧ execute x p n i ≠ execute y p n i) ↔
      i ≤ j ∧ j ≤ i + depth p n i := by
  constructor
  · rintro ⟨x,y,eq,ne⟩
    by_contra bad
    exact ne (sameCell x y p n i (fun a l u => eq a (by omega)))
  · rintro ⟨l,u⟩
    let x : Profile := fun _ => 0
    let y : Profile := fun a => if a = j then 1 else 0
    refine ⟨x,y,fun a ne => by simp [x,y,ne],?_⟩
    have a : ∀ z, x z ≤ y z := by intro z; unfold x y; split <;> norm_num
    have b := (strict x y a (depth p n i) i).mpr ⟨j,l,u,by simp [x,y]⟩
    rw [(invariant x p n).2,(invariant y p n).2]
    intro eq
    exact b.ne (congrArg Cell.now eq)

end
end DeepThought.RingCone
