import Mathlib

/-! The last two candidates for a changed-view record differ only at the
last raw bit. Classify the prefixes for which their incoming bits agree.
The reduction from sliding views to these two strings is in WIRE_EVENTS.md. -/
namespace DeepThought.WireDivisor
open scoped Classical
noncomputable section

abbrev Trace := ℕ → Bool

-- x(1)..x(n) is the common prefix before the full view. For a final zero
-- the incoming bits start at index zero. For a final one they start at
-- the first zero d of the prefix. Values beyond n belong to the full view.
structure Match (n d : ℕ) (x : Trace) : Prop where
  pos : 0 < d
  le : d ≤ n
  initial : x 0 = false
  first : ∀ i, 0 < i → i < d → x i = true
  final : x n = false
  beyond : ∀ i, n < i → x i = true
  agree : ∀ t < n, x t = x (t+d)

def repeated (n d : ℕ) : Trace := fun i => decide (n < i ∨ ¬ d ∣ i)

variable {n d : ℕ} {x : Trace}

theorem zeros (p : Match n d x) (t : ℕ) (le : t ≤ n) : x t = false ↔ d ∣ t := by
  have pos := p.pos
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases z : t = 0
    · simp [z,p.initial]
    by_cases small : t < d
    · have bad : ¬ d ∣ t := fun q => (by omega : ¬ d ≤ t) (Nat.le_of_dvd (by omega) q)
      simp [p.first t (by omega) small,bad]
    have e := p.agree (t-d) (by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ t)] at e
    rw [← e]
    refine (ih (t-d) (by omega) (by omega)).trans ?_
    have r : d ∣ (t-d)+d ↔ d ∣ t-d := Nat.dvd_add_left (dvd_refl d)
    rw [Nat.sub_add_cancel (by omega : d ≤ t)] at r
    exact r.symm

theorem classify (hn : 0 < n) :
    Match n d x ↔ d ∣ n ∧ x = repeated n d := by
  constructor
  · intro p
    refine ⟨(zeros p n le_rfl).mp p.final,?_⟩
    funext i
    by_cases hi : n < i
    · simp [p.beyond i hi,repeated,hi]
    have z := zeros p i (by omega)
    by_cases a : d ∣ i
    · simp [z.mpr a,repeated,hi,a]
    · have b : x i = true := by cases e : x i <;> simp_all
      simp [b,repeated,hi,a]
  · rintro ⟨dv,rfl⟩
    have pos := Nat.pos_of_dvd_of_pos dv hn
    refine ⟨pos,Nat.le_of_dvd hn dv,by simp [repeated],?_,by simp [repeated,dv],?_,?_⟩
    · intro i lt small
      have bad : ¬ d ∣ i := fun q => (by omega : ¬ d ≤ i) (Nat.le_of_dvd lt q)
      simp [repeated,bad]
    · intro i gt
      simp [repeated,gt]
    · intro i lt
      have eq : d ∣ i+d ↔ d ∣ i := Nat.dvd_add_left (dvd_refl d)
      by_cases hi : n < i+d
      · have bad : ¬ d ∣ i := by
          intro u
          have r := Nat.le_of_dvd (by omega : 0 < n-i) (Nat.dvd_sub dv u)
          omega
        simp [repeated,bad,hi]
      · simp [repeated,hi,eq,show ¬ n < i by omega]

theorem spacing_unique (a : Match n d x) {e : ℕ} (b : Match n e x) : d = e := by
  have first (u v : ℕ) (p : Match n u x) (q : Match n v x) : v ≤ u := by
    by_contra! lt
    have z := (zeros p u p.le).mpr (dvd_refl u)
    rw [q.first u p.pos lt] at z
    contradiction
  exact le_antisymm (first e d b a) (first d e a b)

def prefixes (n : ℕ) := n.divisors.image (repeated n)

theorem membership (hn : 0 < n) : x ∈ prefixes n ↔ ∃ d, Match n d x := by
  constructor
  · intro h
    obtain ⟨d,mem,eq⟩ := Finset.mem_image.mp h
    exact ⟨d,(classify hn).mpr ⟨(Nat.mem_divisors.mp mem).1,eq.symm⟩⟩
  · rintro ⟨d,h⟩
    obtain ⟨dv,eq⟩ := (classify hn).mp h
    exact Finset.mem_image.mpr ⟨d,Nat.mem_divisors.mpr ⟨dv,hn.ne'⟩,eq.symm⟩

theorem count (hn : 0 < n) : (prefixes n).card = n.divisors.card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj eq
  have a : Match n i (repeated n i) := (classify hn).mpr ⟨(Nat.mem_divisors.mp hi).1,rfl⟩
  have b : Match n j (repeated n i) := (classify hn).mpr ⟨(Nat.mem_divisors.mp hj).1,eq⟩
  exact spacing_unique a b

end
end DeepThought.WireDivisor
