import WireRaw
import WireReversible

/-! Exact extra phase samples needed by a reversible reader. Each tap
reads one fixed position of the 2N-cycle. An arbitrary function of the
hidden word would change this resource model. -/
namespace DeepThought.WirePorts
open WireClock WireEvents WireRecovery WireLag WireRaw WireReversible
open scoped Classical
noncomputable section

variable {N k n i j : ℕ} {S : Set ℕ} {w : Word}

-- Shift the origin back n+1 from the present. The row itself occupies
-- n+1 through n+k inclusive. Fill every unobserved position with true.
def mask (n k : ℕ) (S : Set ℕ) (w : Word) : Word :=
  fun t => if t ≤ n+k ∧ (n < t ∨ t ∈ S) then w t else true

def changeBit (n k : ℕ) (w : Word) := decide (view k w n ≠ view k w (n+1))
def joint (n k : ℕ) (w : Word) := (changeBit n k w, due n k w)

theorem current (n k : ℕ) (S : Set ℕ) (w : Word) :
    view k (mask n k S w) (n+1) = view k w (n+1) := by
  funext j
  simp [view,mask,show n+1+j.val ≤ n+k by omega,show n < n+1+j.val by omega]

theorem previous (mem : n ∈ S) (k : ℕ) (w : Word) :
    view k (mask n k S w) n = view k w n := by
  funext j
  have vis : n < n+j.val ∨ n+j.val ∈ S := by
    by_cases z : j.val = 0
    · exact Or.inr (by simpa only [z,Nat.add_zero] using mem)
    exact Or.inl (by omega)
  unfold view mask
  rw [ite_eq_left (And.intro (by omega : n+j.val ≤ n+k) vis)]

def Coverage (N n k : ℕ) (S : Set ℕ) := ∀ i ≤ n, i+N ≠ k → i ∈ S

theorem read_due (s : Size N k n) (cov : Coverage N n k S) (h : Live N w) :
    due n k (mask n k S w) = due n k w := by
  have lt := s.width
  have visible : mask n k S w k = w k := by simp [mask,lt]
  unfold due
  rw [current,visible]
  by_cases z : w k = false
  · have eq : view k (mask n k S w) 0 = view k w 0 := by
      funext j
      simp only [view,Nat.zero_add,mask]
      split
      · rfl
      rename_i bad
      have miss : j.val ≤ n ∧ j.val ∉ S := by
        have a : j.val ≤ n+k := by omega
        simp only [a,true_and,not_or,not_lt] at bad
        exact bad
      have opp : j.val+N = k := by
        by_contra! ne
        exact miss.2 (cov j.val miss.1 ne)
      cases f : w j.val with
      | true => rfl
      | false =>
        have g := h.pair j.val f
        rw [opp,z] at g
        contradiction
    rw [eq]
  simp [z]

-- Two test vacancies. Coincident indices give the one-vacancy control.
def sparse (N i j : ℕ) : Word :=
  fun t => decide (t%(N+N) ≠ i ∧ t%(N+N) ≠ j)

theorem at_slot {t : ℕ} (lt : t < N+N) (i j : ℕ) :
    sparse N i j t = decide (t ≠ i ∧ t ≠ j) := by
  simp [sparse,Nat.mod_eq_of_lt lt]

theorem admissible (order : i ≤ j) (lt : j < N+N) (sep : i+N ≠ j) :
    Live N (sparse N i j) := by
  refine ⟨first_lap (by omega) ?_ ?_,⟨j,by simp [at_slot lt]⟩⟩
  · intro t; simp [sparse]
  · intro t small z
    rw [at_slot (by omega)] at z
    have hit : t = i ∨ t = j := by
      by_contra! miss
      simp [miss.1,miss.2] at z
    rw [at_slot (by omega)]
    exact decide_eq_true (by omega)

theorem hidden (s : Size N k n) (lo : i ≤ n) (miss : i ∉ S)
    {u v : Word} (eq : ∀ t < N+N, t ≠ i → u t = v t) :
    mask n k S u = mask n k S v := by
  have := s.cycle
  funext t
  unfold mask
  split
  · rename_i yes
    apply eq t (by omega)
    intro same
    subst t
    exact yes.2.elim (by omega) miss
  · rfl

theorem due_iff (s : Size N k n) :
    Possible N (mask n k S) (due n k) ↔ Coverage N n k S := by
  have len := s.cycle
  have lt := s.width
  have hn : 0 < N := by omega
  constructor
  · intro ok i lo sep
    by_contra miss
    have a := admissible (i:=k) le_rfl (by omega : k < N+N) (by omega)
    have b := admissible (i:=i) (by omega) (by omega : k < N+N) sep
    have same : mask n k S (sparse N k k) = mask n k S (sparse N i k) := by
      apply hidden s lo miss
      intro t hi ne
      simp [at_slot hi,ne]
    have f : Full (view k (sparse N k k) 0) := by
      intro j
      unfold view
      rw [Nat.zero_add,at_slot (by omega)]
      exact decide_eq_true (by omega)
    have g : ¬ Full (view k (sparse N i k) 0) := by
      intro full
      have e := full ⟨i,by omega⟩
      simp [view,at_slot (by omega : i < N+N)] at e
    have z : sparse N k k k = false := by simp [at_slot (by omega : k < N+N)]
    apply obstruct hn a b same _ ok
    simp [due,f,g,z]
  · intro cov
    exact (factor hn _ _).mpr ⟨due n k,fun _ h => read_due s cov h⟩

theorem change_iff (s : Size N k n) :
    Possible N (mask n k S) (changeBit n k) ↔ n ∈ S := by
  have len := s.cycle
  have lt := s.width
  have pos := s.pos
  have hn : 0 < N := by omega
  constructor
  · intro ok
    by_contra miss
    have a := admissible (i:=0) le_rfl (by omega : 0 < N+N) (by omega)
    have b := admissible (i:=0) (by omega) (by omega : n < N+N) (by omega)
    have same : mask n k S (sparse N 0 0) = mask n k S (sparse N 0 n) := by
      apply hidden s le_rfl miss
      intro t hi ne
      simp [at_slot hi,ne]
    have eq : view k (sparse N 0 0) n = view k (sparse N 0 0) (n+1) := by
      funext j
      unfold view
      rw [at_slot (by omega),at_slot (by omega)]
      simp [pos.ne']
    have diff : view k (sparse N 0 n) n ≠ view k (sparse N 0 n) (n+1) := by
      intro e
      have r := congrFun e ⟨0,by omega⟩
      simp [view,at_slot (by omega : n < N+N),at_slot (by omega : n+1 < N+N)] at r
    apply obstruct hn a b same _ ok
    simp [changeBit,eq,diff]
  · intro mem
    apply (factor hn _ _).mpr
    refine ⟨changeBit n k,?_⟩
    intro w _
    rw [changeBit,current,previous mem]
    rfl

theorem joint_iff (s : Size N k n) :
    Possible N (mask n k S) (joint n k) ↔ n ∈ S ∧ Coverage N n k S := by
  have := s.cycle
  have hn : 0 < N := by omega
  rw [← change_iff s,← due_iff s,factor hn,factor hn,factor hn]
  constructor
  · rintro ⟨g,r⟩
    exact ⟨⟨fun o => (g o).1,fun w h => congrArg Prod.fst (r w h)⟩,
           ⟨fun o => (g o).2,fun w h => congrArg Prod.snd (r w h)⟩⟩
  · rintro ⟨⟨g,r⟩,⟨f,t⟩⟩
    exact ⟨fun o => (g o,f o),fun w h => Prod.ext (r w h) (t w h)⟩

end
end DeepThought.WirePorts
