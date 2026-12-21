import ParityEnds
namespace DeepThought.WindowReader
open DeepThought.TransitionErrors DeepThought.ParityBoundary DeepThought.ParityEnds
noncomputable section
variable {M : Type} (P T : Equiv.Perm M) (f : M → Bool)

def sample (i : ℕ) (s : M) := f (P^[i] s)

def Balanced (k : ℕ) := ∀ s : M,
  (∀ i : ℕ, 0 < i → i < k+1 → sample P f i (T s) = sample P f i s) ∧
  (f (T s) ^^ sample P f (k+1) (T s)) = !(f s ^^ sample P f (k+1) s)

def delta (s : M) := f (T s) ^^ f s

def reader : Reader M where
  step a := if a then P.trans T else P
  guess s b := if b then f s ^^ delta T f (P s) else f s

theorem accumulate (i : ℕ) (s : M) :
    V (reader P T f) (i+1) s = (V (reader P T f) i s ^^ sample P f (i+1) s) := by
  have h := diff (reader P T f) i s
  change (_ ^^ _) = sample P f (i+1) s at h
  rw [← h]
  simp [Bool.xor_comm]

variable {k : ℕ} (h : Balanced P T f k)
include h

theorem middle (i : ℕ) (hi : i < k+1) (s : M) :
    (V (reader P T f) i (T s) ^^ V (reader P T f) i s) = delta T f s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [accumulate,accumulate,changes,ih (by omega),(h s).1 _ (by omega) hi]
    simp

theorem ends (s : M) :
    (V (reader P T f) (k+1) (T s) ^^ V (reader P T f) (k+1) s) = true := by
  rw [accumulate,accumulate,changes,middle P T f h k (by omega)]
  unfold delta
  rw [changes,(h s).2]
  simp

variable [Fintype M]
theorem construct : EndZero (reader P T f) (k+2) (fun s => V (reader P T f) (k+1) (P s)) := by
  let r := reader P T f
  apply certify r (k+1) (V r) _ (fun _ => rfl)
  · intro i hi s a
    have recStep : V r (i+1) s = (f s ^^ V r i (P s)) := by
      unfold V
      rw [Function.iterate_succ_apply']
      rfl
    rw [recStep]
    cases a
    · rfl
    · change ((f s ^^ delta T f (P s)) ^^ V r i (T (P s))) = _
      rw [← middle P T f h i hi]
      unfold r
      simp [Bool.xor_left_comm,Bool.xor_comm]
  · intro s a
    cases a
    · exact Bool.false_xor _
    · change (true ^^ V r (k+1) (T (P s))) = V r (k+1) (P s)
      have u := ends P T f h (P s)
      change (V r (k+1) (T (P s)) ^^ V r (k+1) (P s)) = true at u
      rw [← u]
      simp [Bool.xor_comm,Bool.xor_left_comm]

omit h in
theorem existence (n : ℕ) :
    (∃ (r : Reader M) (L : M → Bool), EndZero r (n+2) L) ↔
      ∃ (p t : Equiv.Perm M) (g : M → Bool), Balanced p t g n := by
  constructor
  · rintro ⟨r,L,ok⟩
    exact ⟨r.step false,swap r,(fun s => r.guess s false),symmetry r n L ok⟩
  · rintro ⟨p,t,g,ok⟩
    exact ⟨_,_,construct p t g ok⟩
end
end DeepThought.WindowReader
