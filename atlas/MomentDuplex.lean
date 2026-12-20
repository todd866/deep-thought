import MomentCone
noncomputable section
namespace DeepThought.MomentDuplex
open AlignedTail EchoMoments MomentRoute MomentCone

abbrev State := Bank × Bank
def valid (s : State) := bounded s.1 ∧ bounded s.2
def blank (a : Bank) : State := (a, fun _ => 0)
def agrees (s u : State) (i : ℕ) := s.1 i = u.1 i ∧ s.2 i = u.2 i
def Layer (F : State → State) :=
  (∀ s, valid s → valid (F s)) ∧
    ∀ s u j, (∀ i ∈ band j 1, agrees s u i) → agrees (F s) (F u) j

def tap (k t : ℕ) (s : State) (j : ℕ) : ℝ :=
  if t = 0 then s.1 (src k j)
  else if j ∈ band k t then 0 else s.2 (src k j)

def gate (k t : ℕ) (s : State) : State :=
  (s.1, fun j => if j ∈ band k (t+1) then
    Equiv.swap (0:ℝ) (tap k t s j) (s.2 j) else s.2 j)

theorem inner {k t j : ℕ} (h : j ∈ band k (t+1)) : src k j ∈ band k t := by
  simp [band,src] at h ⊢
  split_ifs <;> omega

theorem stable {k t j : ℕ} (s : State) (h : j ∈ band k t) (ht : t ≠ 0) :
    (gate k t s).2 j = s.2 j := by
  simp [gate,tap,ht,h]

theorem involutive (k t : ℕ) : Function.Involutive (gate k t) := by
  intro s
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j ∈ band k (t+1)
  · have eq : tap k t (gate k t s) j = tap k t s j := by
      unfold tap
      by_cases ht : t = 0
      · simp [ht,gate]
      · rw [stable s (inner h) ht]; rfl
    change (if j ∈ band k (t+1) then Equiv.swap (0:ℝ) (tap k t (gate k t s) j)
      ((gate k t s).2 j) else (gate k t s).2 j) = _
    rw [eq]
    simp [gate,h]
  · simp [gate,h]

theorem localGate (k t : ℕ) : Layer (gate k t) := by
  constructor
  · intro s hs
    refine ⟨hs.1,fun j => ?_⟩
    have u : |tap k t s j| ≤ 1 := by
      unfold tap; split
      · apply hs.1
      · split
        · norm_num
        · apply hs.2
    simp only [gate]
    split
    · by_cases e : s.2 j = 0
      · rw [e,Equiv.swap_apply_left]; exact u
      by_cases f : s.2 j = tap k t s j
      · rw [f,Equiv.swap_apply_right]; norm_num
      rw [Equiv.swap_apply_of_ne_of_ne e f]
      exact hs.2 _
    · exact hs.2 _
  · intro s u j e
    have a := e j (by simp [band])
    have b := e (src k j) (by simp [band,src]; split_ifs <;> omega)
    exact ⟨a.1,by simp [gate,tap,a.2,b.1,b.2]⟩

def run (k : ℕ) : ℕ → State → State
  | 0 => id
  | t+1 => gate k t ∘ run k t

def reverseRun (k : ℕ) : ℕ → State → State
  | 0 => id
  | t+1 => reverseRun k t ∘ gate k t

theorem reset (k t : ℕ) (s : State) : reverseRun k t (run k t s) = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run,reverseRun,Function.comp_apply,(involutive k t) _,ih]

theorem output (k t : ℕ) (a : Bank) :
    (run k (t+1) (blank a)).2 = fan k (t+1) a := by
  induction t with
  | zero =>
    funext j
    simp [run,gate,tap,blank,fan,spread]
  | succ t ih =>
    funext j
    by_cases h : j ∈ band k (t+1)
    · have g : j ∈ band k (t+1+1) := by simp [band] at h ⊢; omega
      rw [run,Function.comp_apply,stable _ h (by omega),ih,copies _ _ _ _ h,copies _ _ _ _ g]
    · have z : fan k (t+1) a j = 0 := by simp [fan,spread,h]
      rw [run,Function.comp_apply]
      simp only [gate,tap,ih,z,show t+1 ≠ 0 by omega,h,ite_false,Equiv.swap_apply_left]
      rfl

theorem robust (k t : ℕ) (a : Bank) (bit : |a k| = 1) {err : ℝ}
    (small : |err| < gain k (t+1)) :
    0 < moment (run k (t+1) (blank a)).2 0 + err ↔ 0 < a k := by
  rw [output,signal]
  rw [abs_lt] at small
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with h|h <;>
    rw [h] <;> constructor <;> intro <;> linarith

inductive Plan : ℕ → Type where
  | stop {t} (answer : Bool) : Plan t
  | read {t} (next : ℝ → Plan t) : Plan t
  | act {t} (F : State → State) (hf : Layer F) (next : Plan t) : Plan (t+1)

def Trace (ε : ℝ) : {t : ℕ} → Plan t → State → List ℝ → Bool → Prop
  | _, .stop a, _, ys, z => ys = [] ∧ z = a
  | _, .read next, s, ys, z =>
    ∃ y rest, ys = y :: rest ∧ |y - moment s.2 0| ≤ ε ∧ Trace ε (next y) s rest z
  | _, .act F _ next, s, ys, z => Trace ε next (F s) ys z

theorem overlap {t : ℕ} (p : Plan t)
    {k d T : ℕ} (budget : d+t ≤ T) {ε : ℝ} (large : gain k T ≤ ε)
    {a b : State} (ha : valid a) (hb : valid b)
    (e : ∀ j ∉ band k d, agrees a b j) :
    ∃ ys z, Trace ε p a ys z ∧ Trace ε p b ys z := by
  induction p generalizing a b d with
  | stop ans => exact ⟨[],ans,by simp [Trace]⟩
  | read next ih =>
    let y := (moment a.2 0 + moment b.2 0)/2
    obtain ⟨ys,z,u,v⟩ := ih y budget ha hb e
    have h := abs_le.mp (MomentCone.span (k:=k) (t:=T) ha.2 hb.2 (by
      intro j hj; exact (e j (by simp [band] at hj ⊢; omega)).2))
    refine ⟨y::ys,z,?_,?_⟩ <;> rw [Trace]
    · exact ⟨y,ys,rfl,by unfold y; rw [abs_le]; constructor <;> linarith,u⟩
    · exact ⟨y,ys,rfl,by unfold y; rw [abs_le]; constructor <;> linarith,v⟩
  | act F hf next ih =>
    simp only [Trace]
    apply ih (d:=d+1) (by omega) (hf.1 _ ha) (hf.1 _ hb)
    intro j hj
    apply hf.2
    intro i hi
    apply e
    simp [band] at hi hj ⊢
    omega

theorem sharp {k t : ℕ} (p : Plan t) {ε : ℝ} (large : gain k t ≤ ε) :
    ∃ a b : Bank, bounded a ∧ bounded b ∧ a k = 1 ∧ b k = -1 ∧
      ∃ ys z, Trace ε p (blank a) ys z ∧ Trace ε p (blank b) ys z := by
  let b : Bank := fun j => if j = k then -1 else 1
  have ha : bounded (fun _ => 1) := by intro; norm_num
  have hb : bounded b := by intro j; unfold b; split <;> norm_num
  refine ⟨_,b,ha,hb,rfl,by simp [b],?_⟩
  apply overlap p (d:=0) (by omega) large ⟨ha,by intro; simp [blank]⟩ ⟨hb,by intro; simp [blank]⟩
  intro j hj
  have ne : j ≠ k := by intro h; subst j; simp [band] at hj
  simp [agrees,blank,b,ne]

theorem validRun (k t : ℕ) {s : State} (hs : valid s) : valid (run k t s) := by
  induction t with
  | zero => exact hs
  | succ t ih => exact (localGate k t).1 _ ih

theorem agreePrefix (k t : ℕ) {s u : State} {L : ℕ} (same : ∀ i < L, agrees s u i) :
    ∀ j, j+t < L → agrees (run k t s) (run k t u) j := by
  induction t with
  | zero => exact same
  | succ t ih =>
    intro j hj
    apply (localGate k t).2
    intro i hi
    apply ih
    have h := (Finset.mem_Icc.mp hi).2
    omega

theorem finiteBlank (k t L : ℕ) {s : State} (hs : valid s)
    (clear : ∀ j < L+(t+1), s.2 j = 0) (bit : |s.1 k| = 1)
    {err : ℝ} (small : |err| + 2*(25/24)*MomentWidth.x L < gain k (t+1)) :
    0 < moment (run k (t+1) s).2 0 + err ↔ 0 < s.1 k := by
  have hb : valid (blank s.1) := ⟨hs.1,by intro; simp [blank]⟩
  have h := MomentAccess.localLimit L (validRun k (t+1) hs).2 (validRun k (t+1) hb).2
    (fun j hj => (agreePrefix k (t+1) (s:=s) (u:=blank s.1) (L:=L+(t+1))
      (fun i hi => ⟨rfl,clear i hi⟩) j (by omega)).2)
  rw [output,signal,abs_le] at h
  have a := abs_le.mp (le_refl |err|)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with u|u <;>
    rw [u] at h ⊢ <;> constructor <;> intro <;> linarith

end DeepThought.MomentDuplex
