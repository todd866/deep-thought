import SilentBands
namespace DeepThought.SilentGate
open DeepThought.SilentShift DeepThought.SilentCover DeepThought.SilentMask Real Filter
open scoped ContDiff Classical
noncomputable section

-- A single scalar measurement with no clock input.
def sensor (p : Plane) : ℝ :=
  (1 - gate p.1) * gate (forward p).1 + 2 * gate p.1

theorem smoothSensor : ContDiff ℝ ∞ sensor := by
  have h : ContDiff ℝ ∞ gate :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2))
  have f := smooth.1
  unfold sensor
  fun_prop

def symbol (u b : Bool) : ℝ := if u then 2 else if b then 1 else 0

theorem readout (v h : Tape) (k : ℤ) : sensor (frame v h k) = symbol (v k) (h k) := by
  have bit (s : Tape) (m : ℤ) : gate (state s m).1 = if s m then 1 else 0 := by
    simp [state,readDigit]
  have a : weave v h (2*k) = v k := by simp [weave]
  have b : weave v h (2*k+1) = h k := by
    rw [weave,ite_eq_right (by omega),show (2*k+1)/2=k by omega]
  rw [sensor,frame,shift,bit,bit,a,b]
  cases v k <;> cases h k <;> norm_num [symbol]

theorem distinguish (u b w c : Bool) :
    symbol u b = symbol w c ↔ u = w ∧ (w = false → b = c) := by
  cases u <;> cases b <;> cases w <;> cases c <;> norm_num [symbol]

def record (v h : Tape) (k : ℤ) := sensor (frame v h k)
def possible (r : ℤ → ℝ) : Set Plane :=
  {p | ∃ v h, record v h = r ∧ frame v h 0 = p}
def missing (v : Tape) (k : ℤ) := v k = true

theorem sameRecord (u h v a : Tape) :
    record u h = record v a ↔ u = v ∧ fits (missing v) a h := by
  simp only [funext_iff,record,readout,distinguish,missing,fits,Bool.not_eq_true]
  exact forall_and

theorem fibreRule (v a : Tape) :
    possible (record v a) = compatible v a (missing v) := by
  ext p
  constructor
  · rintro ⟨u,h,e,rfl⟩
    obtain ⟨rfl,z⟩ := (sameRecord _ _ _ _).mp e
    exact ⟨h,z,rfl⟩
  · rintro ⟨h,z,rfl⟩
    exact ⟨v,h,(sameRecord _ _ _ _).mpr ⟨rfl,z⟩,rfl⟩

def driver (P : ℤ → Prop) : Tape := fun k => decide (P k)

theorem realise (P : ℤ → Prop) (a : Tape) :
    possible (record (driver P) a) = compatible (driver P) a P := by
  rw [fibreRule,show missing (driver P) = P by funext k; simp [missing,driver]]

theorem unique (a : Tape) : possible (record (fun _ => false) a) =
    {frame (fun _ => false) a 0} := by
  rw [fibreRule]
  ext p
  constructor
  · rintro ⟨h,u,rfl⟩
    have e : h = a := funext (fun k => u k (by simp [missing]))
    simp [e]
  · rintro rfl
    exact ⟨a,fun _ _ => rfl,rfl⟩

theorem fullyHidden (a : Tape) : possible (record (fun _ => true) a) =
    fibre (fun _ => true) := by
  rw [fibreRule]
  ext p
  simp [compatible,fits,missing,fibre]

theorem covering (v a : Tape) (n : ℕ) :
    (∃ U : Bits (missing v) n → Set Plane, Cover (possible (record v a)) (scale n) U) ∧
    Fintype.card (Bits (missing v) n) = 2^(free (missing v) n).card ∧
    ∀ (J : Type) [Fintype J] (U : J → Set Plane),
      Cover (possible (record v a)) (scale n) U →
        2^(free (missing v) n).card ≤ Fintype.card J := by
  rw [fibreRule]
  exact exactCount v a _ n

def patch (v : Tape) (N : ℕ) (b : Bool) : Tape :=
  fun k => if k ∈ SilentBands.win N then v k else b

theorem indistinguishable (v a : Tape) (N : ℕ) (b : Bool) :
    ∀ k ∈ SilentBands.win N, record (patch v N b) a k = record v a k := by
  intro k hk
  simp [record,readout,patch,hk]

theorem finiteEnd (v a : Tape) (N : ℕ) :
    (possible (record (patch v N false) a)).Finite := by
  rw [fibreRule]
  let u := patch v N false
  let P := missing u
  let f := fun b : Bits P N => frame u (extend P N a b) 0
  apply (Set.finite_range f).subset
  rintro p ⟨h,z,rfl⟩
  have e : extend P N a (code P N h) = h := by
    funext k
    by_cases m : P k
    · have t : k ∈ SilentBands.win N := by
        by_contra bad
        simp [P,missing,u,patch,bad] at m
      have r : k ∈ free P N := Finset.mem_filter.mpr ⟨t,m⟩
      simp [extend,r,SilentMask.code]
    · have r : k ∉ free P N := fun t => m (Finset.mem_filter.mp t).2
      simp [extend,r,z k m]
  exact ⟨code P N h,by unfold f; rw [e]⟩

theorem hiddenEnd (v : Tape) (N n : ℕ) :
    2*n ≤ (free (missing (patch v N true)) n).card + 2*N ∧
    (free (missing (patch v N true)) n).card ≤ 2*n := by
  have sub : SilentBands.win n ⊆ free (missing (patch v N true)) n ∪ SilentBands.win N := by
    intro k hk
    by_cases e : k ∈ SilentBands.win N
    · exact Finset.mem_union_right _ e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,by simp [missing,patch,e]⟩)
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [SilentBands.size,SilentBands.size] at a
  refine ⟨a,?_⟩
  rw [← SilentBands.size]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem readNoise (v a u h : Tape) (k : ℤ) (x : ℝ)
    (e : |x-record v a k| < 1/2) (f : |x-record u h k| < 1/2) :
    record v a k = record u h k := by
  simp only [record,readout,symbol,abs_lt] at *
  split_ifs at * <;> first | rfl | linarith

theorem closePack (s t : ℕ → Bool) (n : ℕ) (h : ∀ j < n, s j = t j) :
    |pack s - pack t| ≤ (1/4:ℝ)^n := by
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,abs_le]
    constructor <;> linarith [(bounded s).2.1,(bounded s).2.2,(bounded t).2.1,(bounded t).2.2]
  | succ n ih =>
    have a := ih (fun j => s (j+1)) (fun j => t (j+1)) (fun j hj => h _ (by omega))
    rw [head s,head t,h 0 (by omega),add_sub_add_left_eq_sub,← sub_div,abs_div,pow_succ,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith

theorem nearby (v a : Tape) (N : ℕ) (b : Bool) :
    dist (frame (patch v N b) a 0) (frame v a 0) ≤ scale N := by
  have equal (k : ℤ) (lo : -2*(N:ℤ) ≤ k) (hi : k < 2*(N:ℤ)) :
      weave (patch v N b) a k = weave v a k := by
    have m : k/2 ∈ SilentBands.win N := by
      simp only [SilentBands.win,Finset.mem_Ico]
      omega
    simp [weave,patch,m]
  have eq : scale N = (1/4:ℝ)^(2*N) := by rw [scale,pow_mul]; norm_num
  rw [eq,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  simp only [frame,state,mul_zero,zero_add]
  constructor <;> apply closePack <;> intro j hj <;> apply equal <;> omega
end
end DeepThought.SilentGate
