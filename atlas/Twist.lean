import PhaseCommand
namespace DeepThought.Twist
open PackedPhase TorusPatch CubeMap Metric PhaseCommand
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩

def Q (x : Space 6) : Space 6 := ![x 4,x 3,-x 5,-x 1,-x 0,x 2]

theorem square (x : Space 6) : Q (Q x) = -x := by
  funext i; fin_cases i <;> simp [Q]

theorem short (x y : Space 6) : dist (Q x) (Q y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  fin_cases i <;> simp [Q] <;> apply component

theorem iso : Isometry Q := by
  apply Isometry.of_dist_eq
  intro x y
  exact le_antisymm (short x y) (by simpa [square] using short (Q x) (Q y))

theorem generator : Q (orbit 1) = orbit 17 := by
  funext j
  fin_cases j <;> norm_num [Q,orbit,gen] <;> (try rw [← AddCircle.coe_neg]) <;>
    apply sub_eq_zero.mp <;> rw [← AddCircle.coe_sub] <;>
    apply (AddCircle.coe_eq_zero_iff _).mpr
  · exact ⟨-7, by norm_num [zsmul_eq_mul]⟩
  · exact ⟨-4, by norm_num [zsmul_eq_mul]⟩
  · exact ⟨-3, by norm_num [zsmul_eq_mul]⟩
  · exact ⟨-2, by norm_num [zsmul_eq_mul]⟩

theorem twist (i : Label) : Q (orbit i) = orbit (17*i) := by
  induction i using Fin.induction with
  | zero => rw [mul_zero]; funext j; fin_cases j <;> simp [orbit,Q]
  | succ j ih =>
    rw [show j.succ = j.castSucc + 1 by apply Fin.ext; rw [Fin.val_add]; simp; omega, mul_add,mul_one, PhaseCommand.translate,PhaseCommand.translate,← ih,← generator]
    funext k; fin_cases k <;> simp [Q,add_comm]

abbrev Cmd := Fin 4 × Label
def op (c : Cmd) (i : Label) := 17^c.1.val * i + c.2
def join (c b : Cmd) : Cmd := (c.1 + b.1, op c b.2)

theorem powers : ∀ a b : Fin 4, (17:Label)^(a+b).val = 17^a.val * 17^b.val := by decide

theorem compose (c b : Cmd) (i : Label) : op (join c b) i = op c (op b i) := by
  simp only [op,join,powers]; ring

theorem distinct : Function.Injective op := by
  intro c b h
  have s : c.2 = b.2 := by simpa [op] using congrFun h 0
  have d := congrFun h 1
  simp only [op,mul_one,s,add_left_inj] at d
  exact Prod.ext ((show ∀ a b : Fin 4, (17:Label)^a.val = 17^b.val → a = b by decide) _ _ d) s

theorem count : Fintype.card (Set.range op) = 580 := by
  rw [Set.card_range_of_injective distinct]
  simp [Cmd,Label]

def drive (c : Cmd) (x : Space 6) := Q^[c.1.val] ((system gap).F x) + orbit c.2

theorem turn (n : ℕ) (i : Label) : Q^[n] (orbit i) = orbit (17^n*i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,twist,pow_succ',mul_assoc]

theorem onto : Function.Surjective Q := by
  intro x
  exact ⟨Q (Q (Q x)),by simp [square]⟩

theorem powerDist (n : ℕ) (x y : Space 6) : dist (Q^[n] x) (Q^[n] y) = dist x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',iso.dist_eq,ih]

theorem advance {c : Cmd} {i : Label} {x y : Space 6} (h : x ∈ region i)
    (e : dist (drive c x) y ≤ 8) : y ∈ region (op c i) := by
  obtain ⟨z,hz⟩ := onto.iterate c.1.val (y - orbit c.2)
  rw [eq_sub_iff_add_eq] at hz
  subst y
  unfold drive at e
  rw [dist_add_right,powerDist] at e
  unfold region op
  rw [mem_closedBall,PhaseCommand.translate,← turn,dist_add_right,powerDist]
  exact (guards gap i).holds x h z e

theorem distortion (c : Cmd) (x y : Space 6) :
    dist (drive c x) (drive c y) ≤ 18 * dist x y ∧
    dist x y ≤ 18 * dist (drive c x) (drive c y) := by
  unfold drive
  rw [dist_add_right,powerDist]
  exact ⟨(system gap).forward x y,(system gap).back x y⟩

def compile : List Cmd → Cmd
  | [] => (0,0)
  | c::cs => join (compile cs) c

inductive Trace : Space 6 → List Cmd → Space 6 → Prop
| nil (x) : Trace x [] x
| cons {x y z c cs} : dist (drive c x) y ≤ 8 → Trace y cs z → Trace x (c::cs) z

theorem execute {x y cs} (r : Trace x cs y) {i : Label} (h : x ∈ region i) :
    y ∈ region (op (compile cs) i) := by
  induction r generalizing i with
  | nil => simpa [compile,op] using h
  | cons e _ ih => rw [compile,compose]; exact ih (advance h e)

theorem orderMatters : op (join (1,0) (0,1)) 0 ≠ op (join (0,1) (1,0)) 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem noFixedDifference : ∀ a : Fin 4, ∀ d : Label,
    (17:Label)^a.val * d = d → d ≠ 0 → a = 0 := by decide +kernel

theorem twoFixed {c : Cmd} {i j : Label} (ne : i ≠ j)
    (hi : op c i = i) (hj : op c j = j) : ∀ k, op c k = k := by
  unfold op at *
  have a := noFixedDifference c.1 (i-j) (by
    rw [mul_sub]; exact (add_sub_add_right_eq_sub _ _ c.2).symm.trans (by rw [hi,hj])) (sub_ne_zero.mpr ne)
  simp [a] at hi
  simp [a,hi]

theorem attainable (x : Space 6) (cs : List Cmd) : ∃ y, Trace x cs y := by
  induction cs generalizing x with
  | nil => exact ⟨x,.nil _⟩
  | cons c cs ih =>
    obtain ⟨z,hz⟩ := ih (drive c x)
    exact ⟨z,.cons (by simp) hz⟩

theorem pin (i j : Label) : op (2,i+i) i = i ∧ op (2,i+i) j = i+i-j := by
  have h : (17:Label)^(2:Fin 4).val = -1 := by decide
  simp only [op,h]; constructor <;> ring

end
end DeepThought.Twist
