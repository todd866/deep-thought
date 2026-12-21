import PhaseTrigger
namespace DeepThought.PhaseControl
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger Real
noncomputable section
abbrev Data := ℝ × ℝ
def angle (v : ℝ) := π * max 0 (min 1 (1/2 - 256*v))
def act (i : I) (err t : ℝ) (p : Ports) (d : Data) :=
  turn (t*angle (measure (net p) i + err)) d
def gate (i : I) (err t : ℝ) (q : Ports × Data) : Ports × Data :=
  (back (net q.1),act i err t q.1 q.2)

theorem clean (i : I) (err t : ℝ) (q : Ports × Data) :
    gate i err t q = (q.1,act i err t q.1 q.2) := by
  unfold gate; rw [(network q.1).1]

theorem motion (i : I) (err : ℝ) :
    Continuous (fun q : ℝ × Ports × Data => gate i err q.1 q.2) ∧
    (∀ q, gate i err 0 q = q) ∧
    ∀ t q, gate i err (-t) (gate i err t q) = q ∧
      let y := gate i err t q
      power y.1 + (y.2.1^2+y.2.2^2) = power q.1 + (q.2.1^2+q.2.2^2) := by
  refine ⟨?_,?_,?_⟩
  · simp only [clean]
    unfold act angle PhaseRingRead.measure net route layer turn
    fun_prop
  · intro q; simp [clean,act,turn]
  · intro t q
    simp only [clean,act,neg_mul]
    exact ⟨Prod.ext rfl (rotation.2.2 _ _).1,congrArg (power q.1 + ·) (rotation.2.2 _ _).2⟩

theorem stable (v err : ℝ) (noise : |err| ≤ 1/512) (margin : 1/256 ≤ |v|) (d : Data) :
    turn (1*angle (v+err)) d = if 0 < v then d else -d := by
  have e := abs_le.mp noise
  rw [le_abs] at margin
  rcases margin with pos|neg
  · have h : 1/2 - 256*(v+err) ≤ 0 := by linarith
    rw [ite_eq_left (by linarith : 0 < v),angle,min_eq_right (by linarith),max_eq_left h]
    simp [turn]
  · have h : 1 ≤ 1/2 - 256*(v+err) := by linarith
    rw [ite_eq_right (by linarith : ¬0 < v),angle,min_eq_left h,max_eq_right (by norm_num)]
    apply Prod.ext <;> simp [turn]

variable {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)}
def memory (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) :=
  input (sample H p s)
def answer (H : I → C(Domain,ℝ)) (p : Domain) (s : Pattern) (i : I) (d : Data) :=
  if 0 < scan H p s i then d else -d

theorem useAgain (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (s : Pattern) (i : I)
    (err : ℝ) (noise : |err| ≤ 1/512) (d : Data) :
    let p := (chooseTime reading z,z)
    gate i err 1 (memory H p s,d) = (memory H p s,answer H p s i d) := by
  let p := (chooseTime reading z,z)
  have a := sound h reading error z ok
  have m : 1/256 ≤ |scan H p s i| := by
    have u : 1/256 ≤ |H i p*H (i+1) p| := by
      rw [abs_mul]; nlinarith [a i,a (i+1)]
    rw [PhaseRingRead.read]
    split <;> simpa using u
  change gate i err 1 (memory H p s,d) = (memory H p s,answer H p s i d)
  rw [clean]
  exact congrArg (fun y => (memory H p s,y)) (stable _ err noise m d)

theorem distinguish (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (s t : Pattern) (j : I)
    (same : ∀ i, i ≠ j → answer H (chooseTime reading z,z) s i (1,0) =
      answer H (chooseTime reading z,z) t i (1,0)) :
    s = t ∨ s = fun i => !(t i) := by
  have a := sound h reading error z ok
  apply recover s t j
  intro i ne
  have e := congrArg Prod.fst (same i ne)
  let p := (chooseTime reading z,z)
  have q : H i p * H (i+1) p ≠ 0 := by
    have r : 1/256 ≤ |H i p * H (i+1) p| := by
      rw [abs_mul]; nlinarith [a i,a (i+1)]
    exact abs_pos.mp (by linarith)
  change (answer H p s i (1,0)).1 = (answer H p t i (1,0)).1 at e
  unfold answer at e
  rw [PhaseRingRead.read,PhaseRingRead.read] at e
  rcases lt_or_gt_of_ne q with l|l <;>
    by_cases b : parity s i <;> by_cases c : parity t i <;>
    simp [b,c,l,not_lt.mpr l.le] at e ⊢ <;> norm_num at e

abbrev Query := I × ℝ × Data
def batch (p : Ports) : List Query → Ports × List Data
  | [] => (p,[])
  | q :: qs =>
    let result := gate q.1 q.2.1 1 (p,q.2.2)
    let rest := batch result.1 qs
    (rest.1,result.2 :: rest.2)

theorem repeated (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (s : Pattern)
    (qs : List Query) (noise : ∀ q ∈ qs, |q.2.1| ≤ 1/512) :
    let p := (chooseTime reading z,z)
    batch (memory H p s) qs = (memory H p s,qs.map (fun q => answer H p s q.1 q.2.2)) := by
  dsimp only
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have e := useAgain h reading error z ok s q.1 q.2.1 (noise q (by simp)) q.2.2
    dsimp only at e
    simp only [batch,e,ih (fun u hu => noise u (List.mem_cons_of_mem _ hu)),List.map_cons]
end
end DeepThought.PhaseControl
