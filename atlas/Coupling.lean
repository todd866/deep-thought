import Temporal
namespace DeepThought.Coupling
open DeepThought.Selector DeepThought.Temporal
noncomputable section

variable {n : ℕ}
def point (n : ℕ) : Input n := fun _ => probe
def N (n : ℕ) : ℤ := Fintype.card (Input n)
def flag (x : Input n) : ℤ := (if x = point n then N n else 0) - 1
def weight (c : ℕ) (x z : Input n) := (N n + c) + flag x * flag z

theorem count (n : ℕ) : N n = 25^n := by
  simp [N,Input,Cell]

theorem positive (c : ℕ) (x z : Input n) : 0 < weight c x z := by
  have h : 0 < N n := by rw [count]; positivity
  unfold weight flag
  split <;> split <;> nlinarith

theorem centered (n : ℕ) : ∑ x : Input n, flag x = 0 := by
  simp [flag,Finset.sum_sub_distrib,N]

theorem uniform (c : ℕ) (x : Input n) :
    (∑ z, weight c x z) = N n * (N n + c) ∧
    (∑ z, weight c z x) = N n * (N n + c) := by
  simp only [weight,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,centered]
  simp [N,mul_add]

def fiber (s : State n) (y : Output n) :=
  Finset.univ.filter (fun x => batch s x = y)

def contrast (s : State n) (y : Output n) := ∑ x ∈ fiber s y, flag x

theorem evaluate (s : State n) (y : Output n) :
    contrast s y = (if batch s (point n) = y then N n else 0) - (fiber s y).card := by
  simp [contrast,flag,Finset.sum_sub_distrib,fiber]

theorem signal (hn : 0 < n) (s : State n) (y : Output n) : contrast s y ≠ 0 := by
  have lo : 0 < (fiber s y).card := Finset.card_pos.mpr ⟨force s y,by simp [fiber,forced]⟩
  let i : Fin n := ⟨0,hn⟩
  let v : Output n := fun _ => if y i = 0 then 1 else 0
  have ne : v ≠ y := by
    intro e
    have h := congrFun e i
    by_cases p : y i = 0
    · simp [v,p] at h
    · exact p (by simpa [v,p] using h.symm)
  have sub : fiber s y ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun h => ?_⟩
    have a := h (Finset.mem_univ (force s v))
    simp [fiber,forced,ne] at a
  have hi := Finset.card_lt_card sub
  rw [Finset.card_univ] at hi
  rw [evaluate]
  unfold N Input
  split <;> omega

theorem signature (s u : State n) (h : ∀ y, contrast s y = contrast u y) : s = u := by
  apply identifiable n
  by_contra ne
  have e := h (batch u (point n))
  rw [evaluate,evaluate,ite_eq_left rfl] at e
  have a : batch s (point n) ≠ batch u (point n) := ne
  rw [ite_eq_right a] at e
  have eq : (fiber s (batch u (point n))).card = (fiber u (batch u (point n))).card :=
    histogram s u _
  rw [eq] at e
  have p : 0 < N n := by rw [count]; positivity
  omega

/-- Count the input pairs giving exactly y followed by w. -/
def mass (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :=
  ∑ x ∈ fiber s y, ∑ z ∈ fiber (F s y) w, weight c x z

theorem actual (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :
    mass c F s y w = ∑ x, ∑ z, if batch s x = y ∧ batch (F s (batch s x)) z = w
      then weight c x z else 0 := by
  unfold mass fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : batch s x = y
  · simp [e,Finset.sum_filter]
  · simp [e]

theorem decompose (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :
    mass c F s y w =
      (fiber s y).card * ((fiber s w).card * (N n + c)) +
      contrast s y * contrast (F s y) w := by
  have h : (fiber (F s y) w).card = (fiber s w).card := histogram _ _ _
  unfold mass weight contrast
  simp only [Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul,h]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_add]
  exact congrArg (_ + ·) Finset.sum_comm

theorem recover (hn : 0 < n) (c : ℕ) (F G : Law n) (s : State n) (y : Output n) :
    (∀ w, mass c F s y w = mass c G s y w) ↔ F s y = G s y := by
  constructor
  · intro h
    apply signature
    intro w
    have eq := h w
    rw [decompose,decompose] at eq
    exact mul_left_cancel₀ (signal hn s y) (add_left_cancel eq)
  · intro e w
    unfold mass
    rw [e]

theorem identify (hn : 0 < n) (c : ℕ) (F G : Law n) :
    (∀ s y w, mass c F s y w = mass c G s y w) ↔ F = G := by
  constructor
  · intro h
    exact funext (fun s => funext (fun y => (recover hn c F G s y).mp (h s y)))
  · rintro rfl; simp


def blank (n : ℕ) : Output n := fun _ => 0

theorem reference (hn : 0 < n) (s u : State n) :
    contrast s (blank n) = contrast u (blank n) := by
  have nz (a : Fin 3) : emit a probe ≠ 0 := by revert a; decide
  have ne (v : State n) : batch v (point n) ≠ blank n :=
    fun e => nz (v ⟨0,hn⟩) (congrFun e ⟨0,hn⟩)
  have eq : (fiber s (blank n)).card = (fiber u (blank n)).card := histogram _ _ _
  rw [evaluate,evaluate,ite_eq_right (ne s),ite_eq_right (ne u),eq]

theorem initial (hn : 0 < n) (c : ℕ) (F G : Law n) (s u : State n)
    (h : ∀ y, mass c F s y (blank n) = mass c G u y (blank n)) : s = u := by
  apply signature
  intro y
  have e := h y
  have hy : (fiber s y).card = (fiber u y).card := histogram _ _ _
  have hz : (fiber s (blank n)).card = (fiber u (blank n)).card := histogram _ _ _
  rw [decompose,decompose,hy,hz,reference hn (F s y) (G u y)] at e
  exact mul_right_cancel₀ (signal hn _ _) (add_left_cancel e)

theorem complete (hn : 0 < n) (c : ℕ) (F G : Law n) (s u : State n) :
    (∀ y w, mass c F s y w = mass c G u y w) ↔ s = u ∧ F s = G u := by
  constructor
  · intro h
    have eq := initial hn c F G s u (fun y => h y _)
    subst u
    exact ⟨rfl,funext (fun y => (recover hn c F G s y).mp (h y))⟩
  · rintro ⟨rfl,e⟩ y w
    exact (recover hn c F G s y).mpr (congrFun e y) w

theorem deviation (n c : ℕ) :
    ∑ x : Input n, ∑ z : Input n, |weight c x z - (N n + c)| = (2 * (N n - 1))^2 := by
  have hn : 0 < N n := by rw [count]; positivity
  have absFlag (x : Input n) :
      |flag x| = (if x = point n then N n - 2 else 0) + 1 := by
    unfold flag
    split
    · rw [abs_of_nonneg (by omega)]; ring
    · norm_num
  have total : ∑ x : Input n, |flag x| = 2 * (N n - 1) := by
    simp only [absFlag,Finset.sum_add_distrib]
    simp [N]
    ring
  simp only [weight,add_sub_cancel_left,abs_mul,← Finset.mul_sum,← Finset.sum_mul,total]
  ring

end
end DeepThought.Coupling
