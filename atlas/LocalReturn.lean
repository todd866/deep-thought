import OddRoots
namespace DeepThought.LocalReturn
open ClockEcho.HistoryOdd DeepThought.OddRoots DeepThought.OddSpectrum
open scoped Classical
noncomputable section
variable {A Y : Type*} (u : ℕ → A) (s : ℕ → Y)

def Copy (n t : ℕ) := ∀ i ≤ n, u (t+i) = u i
def Replays := ∀ n d : ℕ, ∃ t ≥ d, Copy u n t
def pool [Fintype Y] (n : ℕ) : Finset Y :=
  Finset.univ.filter fun y => ∃ t, Copy u n t ∧ s t = y

theorem transport (f : A → Y → Y) (step : ∀ i, s (i+1) = f (u i) (s i))
    (inj : ∀ a, Function.Injective (f a)) (t : ℕ) :
    ∃ g : Y → Y, Function.Injective g ∧ ∀ j, Copy u t j → s (j+t) = g (s j) := by
  induction t with
  | zero => exact ⟨id,Function.injective_id,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨g,gi,go⟩ := ih
    refine ⟨f (u t) ∘ g,(inj _).comp gi,fun j h => ?_⟩
    rw [← Nat.add_assoc,step,h t (by omega),go j (fun i l => h i (by omega))]
    rfl

theorem replay [Fintype Y] (f : A → Y → Y) (step : ∀ i, s (i+1) = f (u i) (s i))
    (inj : ∀ a, Function.Injective (f a)) (rep : Replays u) :
    Replays (fun i => (u i,s i)) := by
  intro k d
  have ex : ∃ m, ∃ n ≥ k, (pool u s n).card = m := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨n,nk,small⟩ := Nat.find_spec ex
  obtain ⟨t,late,h⟩ := rep n d
  obtain ⟨g,gi,go⟩ := transport u s f step inj t
  have suffix (j) (e : Copy u (t+n) j) : Copy u n (j+t) := by
    intro i l
    rw [Nat.add_assoc,e _ (by omega),h i l]
  have sub : (pool u s (t+n)).image g ⊆ pool u s n := by
    intro y hy
    obtain ⟨v,mem,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,e,rfl⟩ := (Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j+t,suffix j e,go j (fun i l => e i (by omega))⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ gi,small]
    exact Nat.find_min' ex ⟨t+n,by omega,rfl⟩)
  have initial : s 0 ∈ pool u s n := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,0,fun i _ => by simp,rfl⟩
  rw [← eq] at initial
  obtain ⟨v,mem,a⟩ := Finset.mem_image.mp initial
  obtain ⟨j,e,rfl⟩ := (Finset.mem_filter.mp mem).2
  have hit : s (j+t) = s 0 := (go j (fun i l => e i (by omega))).trans a
  refine ⟨j+t,by omega,fun i l => Prod.ext (suffix j e i (by omega)) ?_⟩
  change s (j+t+i) = s i
  induction i with
  | zero => exact hit
  | succ i ih =>
    rw [← Nat.add_assoc,step,step i,suffix j e i (by omega),ih (by omega)]

def LocalInput := ∀ i, ∃ k, ∀ j, frame k j = frame k i → u j = u i

theorem prefix_period (loc : LocalInput u) (n : ℕ) :
    ∃ k, ∀ t, period k ∣ t → Copy u n t := by
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := loc 0
    exact ⟨k,fun t div i le => by
      have a : i = 0 := by omega
      subst i
      apply h
      rw [Nat.add_comm t]
      exact (exactGap _ _ _).mpr div⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := loc (n+1)
    obtain ⟨j,r⟩ := ih
    refine ⟨max j k,fun t div i le => ?_⟩
    rcases le.eq_or_lt with e|e
    · subst i
      apply h
      rw [Nat.add_comm t]
      exact (exactGap _ _ _).mpr ((grows (le_max_right j k)).trans div)
    exact r t ((grows (le_max_left j k)).trans div) i (by omega)

theorem local_replay (loc : LocalInput u) : Replays u := by
  intro n d
  obtain ⟨k,h⟩ := prefix_period u loc n
  exact ⟨d*period k,Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero (NeZero.ne _)),
    h _ (Nat.dvd_mul_left _ _)⟩

variable (f : A → Y → Y)
def drive : ℕ → Y → Y
  | 0 => id
  | i+1 => f (u i) ∘ drive i

theorem drive_inj (inj : ∀ a, Function.Injective (f a)) (i : ℕ) :
    Function.Injective (drive u f i) := by
  induction i with
  | zero => exact Function.injective_id
  | succ i ih => exact (inj _).comp ih

theorem splice {j m : ℕ} (e : Copy u m j) (i : ℕ) (hi : i ≤ m) (y : Y) :
    drive u f (j+i) y = drive u f i (drive u f j y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,drive,drive]
    simp only [Function.comp_apply,e _ (by omega : i ≤ m),ih (by omega)]

variable [Fintype Y]
/-- A single finite lookahead suffices to correct every recoverable state. -/
theorem correction (inj : ∀ a, Function.Injective (f a)) (k : ℕ) (z : Y) :
    ∃ B, ∀ j, Copy u (B+k) j → ∃ i ≤ B,
      Copy u k (j+i) ∧ drive u f (j+i) z = z := by
  let can := fun y => ∃ i, Copy u k i ∧ drive u f i y = z
  have pick (y : Y) : ∃ i : ℕ, can y → Copy u k i ∧ drive u f i y = z := by
    by_cases h : can y
    · obtain ⟨i,e⟩ := h
      exact ⟨i,fun _ => e⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose p hp using pick
  let B := Finset.univ.sup p
  have bound (y : Y) : p y ≤ B := Finset.le_sup (f := p) (Finset.mem_univ y)
  refine ⟨B,fun j h => ?_⟩
  have suffix (y : Y) (hy : can (drive u f j y)) :
      ∃ i ≤ B, Copy u k (j+i) ∧ drive u f (j+i) y = z := by
    let v := drive u f j y
    obtain ⟨e,r⟩ := hp v hy
    have l := bound v
    refine ⟨p v,l,fun t ht => ?_,?_⟩
    · rw [Nat.add_assoc,h _ (by omega),e t ht]
    · rw [splice u f h _ (by omega)]
      exact r
  have back (y : Y) (hy : can (drive u f j y)) : can y := by
    obtain ⟨i,_,e,r⟩ := suffix y hy
    exact ⟨_,e,r⟩
  let g : {y // ¬can y} → {y // ¬can y} := fun y =>
    ⟨drive u f j y.val,fun e => y.property (back _ e)⟩
  have gi : Function.Injective g := by
    intro a b e
    exact Subtype.ext (drive_inj u f inj j (congrArg Subtype.val e))
  apply suffix z
  by_contra bad
  obtain ⟨y,eq⟩ := Finite.surjective_of_injective gi ⟨drive u f j z,bad⟩
  have a : y.val = z := drive_inj u f inj j (congrArg Subtype.val eq)
  apply y.property
  exact ⟨0,fun i _ => by simp,a⟩

def Bounded := ∀ k : ℕ, ∃ L : ℕ, ∀ d : ℕ, ∃ j, d ≤ j ∧ j ≤ d+L ∧ Copy u k j

theorem lift (step : ∀ i, s (i+1) = f (u i) (s i))
    (inj : ∀ a, Function.Injective (f a)) (rep : Bounded u) :
    Bounded (fun i => (u i,s i)) := by
  intro k
  obtain ⟨B,correct⟩ := correction u f inj k (s 0)
  obtain ⟨L,found⟩ := rep (B+k)
  refine ⟨L+B,fun d => ?_⟩
  obtain ⟨j,lo,hi,e⟩ := found d
  obtain ⟨i,l,copy,eq⟩ := correct j e
  have path (t : ℕ) : s t = drive u f t (s 0) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [step,ih]; rfl
  refine ⟨j+i,by omega,by omega,fun t ht => Prod.ext (copy t ht) ?_⟩
  change s (j+i+t) = s t
  rw [path,splice u f copy t ht,eq,← path]

theorem local_bounded (loc : LocalInput u) : Bounded u := by
  intro n
  obtain ⟨k,h⟩ := prefix_period u loc n
  refine ⟨period k,fun d => ?_⟩
  have pos : 0 < period k := Nat.pos_of_ne_zero (NeZero.ne _)
  have v := Nat.mod_add_div d (period k)
  have l := Nat.mod_lt d pos
  refine ⟨period k*(d/period k+1),?_,?_,h _ (Nat.dvd_mul_right _ _)⟩ <;>
    rw [Nat.mul_add,mul_one] <;> omega

theorem record {B : Type*} (step : ∀ i, s (i+1) = f (u i) (s i))
    (inj : ∀ a, Function.Injective (f a)) (loc : LocalInput u)
    (read : A → Y → B) : Bounded (fun t => read (u t) (s t)) := by
  intro k
  obtain ⟨L,h⟩ := lift u s f step inj (local_bounded u loc) k
  refine ⟨L,fun d => ?_⟩
  obtain ⟨j,a,b,c⟩ := h d
  exact ⟨j,a,b,fun i hi => congrArg (fun z => read z.1 z.2) (c i hi)⟩

theorem recurs {B : Type*} (step : ∀ i, s (i+1) = f (u i) (s i))
    (inj : ∀ a, Function.Injective (f a)) (loc : LocalInput u)
    (read : A → Y → B) (i : ℕ) :
    ∃ L, ∀ d, ∃ t, d ≤ t ∧ t ≤ d+L ∧ read (u t) (s t) = read (u i) (s i) := by
  obtain ⟨L,h⟩ := record u s f step inj loc read i
  refine ⟨L+i,fun d => ?_⟩
  obtain ⟨j,a,b,c⟩ := h d
  exact ⟨j+i,by omega,by omega,c i le_rfl⟩

def allZero (t : ℕ) := ∀ i, frame i t = frame i 0

theorem fires_once (t : ℕ) : allZero t ↔ t = 0 := by
  constructor
  · intro h
    have m : period (t+1) ∣ t :=
      (exactGap (t+1) 0 t).mp (by simpa using h (t+1))
    by_contra ne
    have a := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) m
    have b := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (period (t+1))))
      (show 2*t+1 ∣ period (t+1) from Nat.dvd_lcm_right _ _)
    omega
  · rintro rfl i; rfl

theorem nonlocal_trigger : ¬ LocalInput allZero := by
  intro h
  obtain ⟨j,late,e⟩ := local_replay allZero h 0 1
  have u := e 0 le_rfl
  simp [fires_once] at u
  omega

theorem reversible_flip (t : ℕ) :
    (decide (0 < t+1)) = (if allZero t then !(decide (0 < t)) else decide (0 < t)) := by
  by_cases h : t = 0
  · simp [h,fires_once]
  · simp [fires_once,h,Nat.pos_of_ne_zero h]

theorem local_elsewhere (t : ℕ) (pos : 0 < t) : localAt allZero t := by
  have notAll : ¬allZero t := fun h => pos.ne' ((fires_once t).mp h)
  unfold allZero at notAll
  push Not at notAll
  obtain ⟨i,h⟩ := notAll
  refine ⟨i,fun j e => propext ⟨fun a => ?_,fun a => ?_⟩⟩
  · exact (h (e.symm.trans (a i))).elim
  · exact (h (a i)).elim

theorem late_impostor (i d : ℕ) :
    ∃ t ≥ d, frame i t = frame i 0 ∧ ¬ allZero t := by
  let t := (d+1)*period i
  have pos : d+1 ≤ t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  refine ⟨t,by omega,?_,fun h => ?_⟩
  · simpa using (exactGap i 0 t).mpr (Nat.dvd_mul_left _ _)
  · have e := (fires_once t).mp h
    omega

end
end DeepThought.LocalReturn
