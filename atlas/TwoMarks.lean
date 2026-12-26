import Mathlib
namespace DeepThought.TwoMarks
abbrev Digit := Fin 3

def weight (l : List Digit) := (l.map Fin.val).sum

theorem add (u v : List Digit) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

theorem constant (k : ℕ) (a : Digit) : weight (List.replicate k a) = k*a.val := by
  simp [weight]

theorem bound (w : List Digit) : weight w ≤ 2*w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    change a.val + weight w ≤ 2*(w.length+1)
    omega

theorem endpoints (w : List Digit) :
    (weight w = 0 ↔ ∀ a ∈ w, a = 0) ∧
    (weight w = 2*w.length ↔ ∀ a ∈ w, a = 2) := by
  induction w with
  | nil => simp [weight]
  | cons a w ih =>
    have b := bound w
    have e : weight (a::w) = a.val + weight w := rfl
    simp only [e, List.length_cons, List.forall_mem_cons, ← ih.1, ← ih.2]
    fin_cases a <;> norm_num
    · intro h; linarith
    · intro h; linarith
    · constructor <;> intro h <;> linarith

variable {S : Type} {s : List Digit → S} {k : ℕ}

def Reversible (f : List Digit → S) :=
  ∀ x y : List Digit, x.length = y.length → ∀ t : List Digit,
    f (x ++ t) = f (y ++ t) ↔ f x = f y

-- A decoder must separate each endpoint from every word of different weight.
def Exact (k : ℕ) (f : List Digit → S) :=
  ∀ x y : List Digit, x.length = k → y.length = k → f x = f y →
    weight x = 0 ∨ weight x = 2*k → weight x = weight y

theorem prefix_exact (rev : Reversible s) (ok : Exact k s) {i : ℕ} (hi : i ≤ k) :
    Exact i s := by
  intro x y hx hy eq endpt
  have extend (a : Digit) (aa : a.val = 0 ∨ a.val = 2) (ha : weight x = i*a.val) : weight x = weight y := by
    let t := List.replicate (k-i) a
    have len : t.length = k-i := List.length_replicate
    have u := ok (x++t) (y++t) (by rw [List.length_append,hx,len]; omega)
      (by rw [List.length_append,hy,len]; omega) ((rev _ _ (hx.trans hy.symm) t).mpr eq)
    rw [add,add,show weight t = (k-i)*a.val from constant _ _] at u
    rcases aa with e|e <;> rw [e] at ha u <;> omega
  rcases endpt with e|e
  · exact extend 0 (.inl rfl) (by simpa using e)
  · exact extend 2 (.inr rfl) (by simpa [Nat.mul_comm] using e)

theorem reachable (rev : Reversible s) (ok : Exact k s) (i : ℕ) (hi : i ≤ k) :
    ∃ A : Finset S, A.card = 2*i+1 ∧ ∀ a ∈ A, ∃ w, List.length w = i ∧ s w = a := by
  classical
  induction i with
  | zero => exact ⟨{s []}, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨A,ca,rep⟩ := ih (by omega)
    choose! w hw sw using rep
    let g := fun a => s (w a ++ [1])
    have inj : Set.InjOn g A := by
      intro a ha b hb e
      have q := (rev _ _ ((hw a ha).trans (hw b hb).symm) [1]).mp e
      rwa [sw a ha, sw b hb] at q
    let z := List.replicate (i+1) (0 : Digit)
    let p := List.replicate (i+1) (2 : Digit)
    have ez : weight z = 0 := by simp [z,constant]
    have ep : weight p = 2*(i+1) := by simp [p,constant,Nat.mul_comm]
    have o := prefix_exact rev ok hi
    have fresh (v : List Digit) (hv : v.length = i+1)
        (e : weight v = 0 ∨ weight v = 2*(i+1)) : s v ∉ A.image g := by
      intro a
      obtain ⟨b,hb,q⟩ := Finset.mem_image.mp a
      have u := o v (w b ++ [1]) hv (by simp [hw b hb]) q.symm e
      have f := bound (w b)
      rw [hw b hb] at f
      rw [add,show weight [1] = 1 by rfl] at u
      omega
    have hz : z.length = i+1 := List.length_replicate
    have hp : p.length = i+1 := List.length_replicate
    have ne : s z ≠ s p := by
      intro e
      have q := o z p hz hp e (.inl ez)
      omega
    refine ⟨insert (s z) (insert (s p) (A.image g)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [ne, fresh z hz (.inl ez)]),
        Finset.card_insert_of_notMem (fresh p hp (.inr ep)), Finset.card_image_of_injOn inj, ca]
      omega
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_image] at ha
      rcases ha with rfl | rfl | ⟨b,hb,rfl⟩
      · exact ⟨z,hz,rfl⟩
      · exact ⟨p,hp,rfl⟩
      · exact ⟨w b ++ [1], by simp [hw b hb], rfl⟩

theorem lower [Fintype S] (rev : Reversible s) (ok : Exact k s) :
    2*k+1 ≤ Fintype.card S := by
  obtain ⟨A,e,_⟩ := reachable rev ok k le_rfl
  exact e ▸ Finset.card_le_univ A

open scoped Fin.CommRing
def dial (k : ℕ) (l : List Digit) : Fin (2*k+1) := ↑(weight l)

theorem invertible (k : ℕ) : Reversible (dial k) := by
  intro x y _ t
  simp [dial,add]

theorem decode (l : List Digit) (hl : l.length = k) :
    (dial k l).val = weight l := by
  have h := bound l
  simp [dial, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : weight l < 2*k+1)]

theorem attained (k : ℕ) : Exact k (dial k) := by
  intro x y hx hy eq _
  rw [← decode x hx, ← decode y hy, eq]
end DeepThought.TwoMarks
