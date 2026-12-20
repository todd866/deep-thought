import PhaseStrobe

namespace DeepThought.PhaseOneStep
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseRewire
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def jump (σ : Equiv.Perm ι) (d : ι → Bit) : ι → Bit := fun i => d i - d (σ i)
def next (σ : Equiv.Perm ι) (a b : ι → Bit) := a + jump σ (b-a)
def possible (σ : Equiv.Perm ι) (a y : ι → Bit) := ∃ b, next σ a b = y

omit [DecidableEq ι] [Fintype ι] in
theorem add (σ : Equiv.Perm ι) (d e : ι → Bit) :
    jump σ (d+e) = jump σ d + jump σ e := by
  funext i
  simp only [jump,Pi.add_apply]
  abel

theorem actual (σ : Equiv.Perm ι) (x : ι → Word) :
    column (network σ x) = next σ (column x) (fun i => digit (x i 1)) := by
  have z : ∀ d : Bit, -d = d := by decide
  funext i
  simp only [column,next,jump,localStep,Pi.add_apply,Pi.sub_apply,delta]
  rw [sub_eq_add_neg _ (_ - _),z]
  abel

omit [DecidableEq ι] [Fintype ι] in
theorem translate (σ : Equiv.Perm ι) (a y d : ι → Bit) :
    possible σ a (y + jump σ d) ↔ possible σ a y := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b-d,?_⟩
    rw [next,show b-d-a = (b-a)+(-d) by abel,add,← add_assoc]
    have e : jump σ (-d) = -jump σ d := by funext i; simp only [jump,Pi.neg_apply]; abel
    change next σ a b + _ = _
    rw [h,e,add_neg_cancel_right]
  · rintro ⟨b,rfl⟩
    exact ⟨b+d,by rw [next,show b+d-a = (b-a)+d by abel,add,← add_assoc]; rfl⟩

theorem reachable (σ : Equiv.Perm ι) (a y : ι → Bit) :
    possible σ a y ↔ totals {σ} a = totals {σ} y := by
  have inv (g : (ι → Bit) → Prop) (h : ∀ v d, g (v + jump σ d) ↔ g v) :
      stable {σ} g := by
    rintro τ ht x
    obtain rfl : τ = σ := ht
    rw [actual,next]
    exact propext (h _ _)
  constructor
  · rintro ⟨b,rfl⟩
    let x : ι → Word := fun i n => decide ((if n = 0 then a i else b i) = 1)
    have dec : ∀ c : Bit, digit (decide (c = 1)) = c := by decide
    have e : column x = a := by funext i; simp [column,x,dec]
    have t : stable {σ} (totals {σ}) := (allReadouts _ _).mpr (fun _ _ u => u)
    have u := t σ rfl x
    rw [actual,e] at u
    simpa [x,dec] using u.symm
  · intro h
    have e := (allReadouts {σ} _).mp (inv _ (translate σ a)) a y h
    rw [← e]
    exact ⟨a,by simp [next,show jump σ 0 = 0 by funext i; simp [jump]]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem sameOutput (σ : Equiv.Perm ι) (a b c : ι → Bit) :
    next σ a b = next σ a c ↔ ∀ i, (b-c) (σ i) = (b-c) i := by
  have e : next σ a b = next σ a c + jump σ (b-c) := by
    rw [next,next,show b-a = c-a+(b-c) by abel,add,add_assoc]
  rw [e,add_eq_left]
  constructor
  · intro h i
    exact (sub_eq_zero.mp (congrFun h i : (b-c) i - (b-c) (σ i) = 0)).symm
  · intro h
    funext i
    simp [jump,h]

omit [DecidableEq ι] [Fintype ι] in
theorem constantOn (σ : Equiv.Perm ι) (d : ι → Bit) (h : ∀ i, d (σ i) = d i)
    {i j : ι} (e : Relation.EqvGen (edge {σ}) i j) : d i = d j := by
  induction e with
  | rel i j r =>
    obtain ⟨τ,ht,rfl⟩ := r
    obtain rfl : τ = σ := ht
    exact (h i).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih it => exact ih.trans it

def reps (σ : Equiv.Perm ι) := Finset.univ.image (representative {σ})

def index (σ : Equiv.Perm ι) (i : ι) : ↥(reps σ) :=
  ⟨representative {σ} i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem along (σ : Equiv.Perm ι) (i : ι) : index σ (σ i) = index σ i := by
  apply Subtype.ext
  exact ((sameGroup {σ} i (σ i)).mpr (.rel _ _ ⟨σ,rfl,rfl⟩)).symm

theorem fixed (σ : Equiv.Perm ι) (r : ↥(reps σ)) : index σ r.val = r := by
  apply Subtype.ext
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp r.property
  change representative {σ} r.val = r.val
  rw [← hi]
  exact ((sameGroup {σ} i _).mpr (reaches {σ} i)).symm

def fiber (σ : Equiv.Perm ι) (a b : ι → Bit) :
    {c : ι → Bit // next σ a c = next σ a b} ≃ (↥(reps σ) → Bit) where
  toFun c r := (c.val-b) r.val
  invFun u := ⟨fun i => b i + u (index σ i),by
    apply (sameOutput σ _ _ _).mpr
    intro i
    simp [along]⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    have e := constantOn σ (c.val-b) ((sameOutput σ _ _ _).mp c.property) (reaches {σ} i)
    change b i + (c.val-b) (representative {σ} i) = c.val i
    rw [← e,Pi.sub_apply,add_sub_cancel]
  right_inv u := by
    funext r
    change b r.val + u (index σ r.val) - b r.val = u r
    rw [fixed,add_sub_cancel_left]

theorem count (σ : Equiv.Perm ι) (a y : ι → Bit) (h : totals {σ} a = totals {σ} y) :
    Fintype.card {c : ι → Bit // next σ a c = y} = 2^(reps σ).card := by
  obtain ⟨b,rfl⟩ := (reachable σ a y).mpr h
  rw [Fintype.card_congr (fiber σ a b)]
  simp [Bit,ZMod.card]

def multiplicity (σ : Equiv.Perm ι) (a y : ι → Bit) :=
  Fintype.card {c : ι → Bit // next σ a c = y}

theorem kernel (σ : Equiv.Perm ι) (a y : ι → Bit) :
    multiplicity σ a y = if totals {σ} a = totals {σ} y then 2^(reps σ).card else 0 := by
  split
  · exact count σ a y ‹_›
  · rename_i h
    have no : ¬ possible σ a y := mt (reachable σ a y).mp h
    let _ : IsEmpty {c : ι → Bit // next σ a c = y} :=
      ⟨fun c => no ⟨c.val,c.property⟩⟩
    exact Fintype.card_eq_zero

theorem indistinguishable (σ : Equiv.Perm ι) (a b : ι → Bit) :
    multiplicity σ a = multiplicity σ b ↔ totals {σ} a = totals {σ} b := by
  constructor
  · intro h
    have e := congrFun h b
    by_contra ne
    rw [kernel,kernel,ite_eq_right ne,ite_eq_left rfl] at e
    exact (by positivity : 0 < (2:ℕ)^(reps σ).card).ne e
  · intro h
    funext y
    rw [kernel,kernel,h]

end
end DeepThought.PhaseOneStep
