import MarkExpansion

/-! The stored signal has been disconnected. At step n the same update
F n acts on every possible memory, followed by any error strictly below
r n. Only the final memory is available to the decoder. -/
namespace DeepThought.MarkReach
open MarkExpansion MeasureTheory Metric Set
noncomputable section

variable {X : Type*} [MetricSpace X]

def reach (F : ℕ → X → X) (r : ℕ → ℝ) (x : X) : ℕ → Set X
  | 0 => {x}
  | n+1 => post (F n) (r n) (reach F r x n)

variable {F : ℕ → X → X} {r : ℕ → ℝ} {x y : X}

theorem paths (n : ℕ) : y ∈ reach F r x n ↔
    ∃ a : ℕ → X, a 0 = x ∧ a n = y ∧ ∀ i < n, dist (a (i+1)) (F i (a i)) < r i := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => x,rfl,(show y = x from h).symm,by simp⟩
    · rintro ⟨a,h,e,_⟩
      exact e.symm.trans h
  | succ n ih =>
    constructor
    · rintro ⟨z,hz,step⟩
      obtain ⟨a,h0,hn,ha⟩ := ih.mp hz
      refine ⟨fun i => if i ≤ n then a i else y,by simp [h0],by simp,?_⟩
      intro i hi
      by_cases h : i = n
      · subst i
        simpa [hn] using step
      · have lt : i < n := by omega
        simpa only [ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt)] using ha i lt
    · rintro ⟨a,h0,e,ha⟩
      exact ⟨a n,ih.mpr ⟨a,h0,rfl,fun i hi => ha i (by omega)⟩,by rw [← e]; exact ha n (by omega)⟩

theorem live (hr : ∀ n, 0 < r n) (x : X) (n : ℕ) : (reach F r x n).Nonempty := by
  induction n with
  | zero => exact singleton_nonempty _
  | succ n ih => exact (ih.image (F n)).mono (image_mem (hr n) (F n))

theorem colliding (hr : ∀ n, 0 < r n) {n N : ℕ} (hn : n ≤ N)
    {a b : X} (e : ∃ z, z ∈ reach F r a n ∧ z ∈ reach F r b n) :
    ∃ z, z ∈ reach F r a N ∧ z ∈ reach F r b N := by
  induction N, hn using Nat.le_induction with
  | base => exact e
  | succ k _ ih =>
    obtain ⟨z,ha,hb⟩ := ih
    exact ⟨F k z,⟨z,ha,by simpa using hr k⟩,⟨z,hb,by simpa using hr k⟩⟩

variable {ι : Type*}

def Readable (F : ℕ → X → X) (r : ℕ → ℝ) (code : ι → X) (n : ℕ) : Prop :=
  ∃ decode : X → ι, ∀ i y, y ∈ reach F r (code i) n → decode y = i

theorem separated (hr : ∀ n, 0 < r n) {code : ι → X} {n N : ℕ}
    (read : Readable F r code N) (hn : n ≤ N) {i j : ι} (hne : i ≠ j) :
    Disjoint (reach F r (code i) n) (reach F r (code j) n) := by
  obtain ⟨g,hg⟩ := read
  refine disjoint_left.mpr (fun y h₁ h₂ => ?_)
  obtain ⟨z,ha,hb⟩ := colliding hr hn ⟨y,h₁,h₂⟩
  exact hne ((hg i z ha).symm.trans (hg j z hb))

theorem proper [Nontrivial ι] (hr : ∀ n, 0 < r n) {code : ι → X} {n N : ℕ}
    (read : Readable F r code N) (hn : n ≤ N) (i : ι) :
    reach F r (code i) n ≠ univ := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨z,hz⟩ := live (F := F) hr (code j) n
  intro h
  exact disjoint_left.mp (separated hr read hn hj) hz (h.symm ▸ mem_univ z)

end
end DeepThought.MarkReach
