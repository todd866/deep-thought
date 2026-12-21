import PhaseControl
namespace DeepThought.PhaseMoving
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger DeepThought.PhaseControl Real
noncomputable section

def drive (φ : I → ℝ) (x : Ports) : Ports := fun i => turn (φ i) (x i)
def pulse (s : Pattern) (t : ℝ) := drive (fun i => if s i then t*π else 0)
def dot (x : Ports) (i : I) :=
  (x i).1*(x (i+1)).1 + (x i).2*(x (i+1)).2
def run (i : I) (err t : ℝ) (x : Ports) (d : Data) :=
  turn (t*PhaseControl.angle (dot x i + err)) d

theorem compose (φ ψ : I → ℝ) (x : Ports) :
    drive φ (drive ψ x) = drive (fun i => φ i + ψ i) x := by
  funext i
  apply Prod.ext <;> simp only [drive,turn,cos_add,sin_add] <;> ring

theorem dynamics :
    Continuous (fun q : (I → ℝ) × Ports => drive q.1 q.2) ∧
    ∀ φ x, drive (-φ) (drive φ x) = x ∧ power (drive φ x) = power x := by
  refine ⟨by unfold drive turn; fun_prop,?_⟩
  intro φ x
  constructor
  · funext i; exact (rotation.2.2 (φ i) (x i)).1
  · apply Finset.sum_congr rfl
    intro i _
    exact (rotation.2.2 (φ i) (x i)).2

theorem pairRead (x : Ports) (i : I) :
    PhaseRingRead.measure (net (input (fun j => (x j).1))) i +
    PhaseRingRead.measure (net (input (fun j => (x j).2))) i = dot x i := by
  rw [intensity,intensity]; rfl

theorem drift (φ : I → ℝ) (x : I → ℝ) (i : I) :
    dot (drive φ (input x)) i = x i*x (i+1)*cos (φ i-φ (i+1)) := by
  simp only [dot,drive,input,turn,cos_sub]; ring

theorem common (x : Ports) (t : ℝ) (i : I) :
    dot (layer t x) i = dot x i := by
  simp only [dot,layer,turn]
  linear_combination ((x i).1*(x (i+1)).1 + (x i).2*(x (i+1)).2)*sin_sq_add_cos_sq t

theorem program (s : Pattern) (x : Ports) (u : ℝ) :
    Continuous (fun t => pulse s t x) ∧ pulse s 0 x = x ∧
    pulse s 1 (layer u x) = layer u (pulse s 1 x) ∧
    pulse s 1 (pulse s 1 x) = x := by
  refine ⟨?_,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    cases e : s i <;> simp only [pulse,drive,e,Bool.false_eq_true,ite_false,ite_true,turn] <;> fun_prop
  · funext i; simp [pulse,drive,turn]
  · funext i; cases e : s i <;> apply Prod.ext <;> simp [pulse,drive,layer,turn,e] <;> ring
  · funext i; cases e : s i <;> simp [pulse,drive,turn,e]

variable {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)}

theorem write (s : Pattern) (p : Domain) :
    pulse s 1 (input (fun i => H i p)) = memory H p s := by
  funext i
  cases e : s i <;> simp [pulse,drive,input,turn,e,memory,sample_eq,signed]

theorem arbitraryMotion (s : Pattern) (p : Domain) (t : ℝ) (i : I) :
    dot (layer t (memory H p s)) i = scan H p s i := by
  rw [common]
  unfold scan memory
  rw [intensity]; simp [dot,input]

theorem movingControl (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (s : Pattern) (i : I)
    (err : ℝ) (noise : |err| ≤ 1/512) (d : Data) (u : ℝ) :
    let p := (chooseTime reading z,z)
    run i err 1 (pulse s 1 (layer u (input (fun j => H j p)))) d = answer H p s i d := by
  dsimp only
  rw [(program s _ u).2.2.1,write]
  unfold run
  rw [arbitraryMotion]
  exact congrArg Prod.snd (useAgain h reading error z ok s i err noise d)

def flow (i : I) (ω err t : ℝ) (q : Ports × Data) : Ports × Data :=
  (layer (ω*t) q.1,run i err t q.1 q.2)

theorem autonomy (i : I) (ω err : ℝ) :
    Continuous (fun q : ℝ × Ports × Data => flow i ω err q.1 q.2) ∧
    (∀ q, flow i ω err 0 q = q) ∧
    (∀ s t q, flow i ω err s (flow i ω err t q) = flow i ω err (s+t) q) ∧
    ∀ t q, let y := flow i ω err t q
           power y.1 + (y.2.1^2+y.2.2^2) = power q.1 + (q.2.1^2+q.2.2^2) := by
  have add (s t : ℝ) (x : Data) : turn s (turn t x) = turn (s+t) x := by
    apply Prod.ext <;> simp [turn,sin_add,cos_add] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold flow layer run PhaseControl.angle dot turn; fun_prop
  · intro q; apply Prod.ext
    · funext i; simp [flow,layer,turn]
    · simp [flow,run,turn]
  · intro s t q
    apply Prod.ext
    · funext j
      simp only [flow,layer,add,mul_add]
    · simp only [flow,run,common,add,add_mul]
  · intro t q
    simp only [flow,conserved,run,(rotation.2.2 _ _).2]

theorem tolerant (v c err : ℝ) (margin : 1/256 ≤ |v|) (align : 3/4 ≤ c)
    (noise : |err| ≤ 1/1024) (d : Data) :
    turn (1*PhaseControl.angle (v*c+err)) d = if 0 < v then d else -d := by
  have e := abs_le.mp noise
  rw [le_abs] at margin
  rcases margin with pos|neg
  · have f := mul_le_mul pos align (by norm_num) (by linarith)
    have g : 1/2 - 256*(v*c+err) ≤ 0 := by linarith
    rw [ite_eq_left (by linarith : 0 < v),PhaseControl.angle,min_eq_right (by linarith),max_eq_left g]
    simp [turn]
  · have f := mul_le_mul (show 1/256 ≤ -v by linarith) align (by norm_num) (by linarith)
    have g : 1 ≤ 1/2 - 256*(v*c+err) := by linarith
    rw [ite_eq_right (by linarith : ¬0 < v),PhaseControl.angle,min_eq_left g,max_eq_right (by norm_num)]
    apply Prod.ext <;> simp [turn]

theorem mismatch (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (s : Pattern) (i : I)
    (err : ℝ) (noise : |err| ≤ 1/1024) (d : Data) (φ : I → ℝ)
    (align : 3/4 ≤ cos (φ i-φ (i+1))) :
    let p := (chooseTime reading z,z)
    (flow i 1 err 1 (drive φ (memory H p s),d)).2 = answer H p s i d := by
  let p := (chooseTime reading z,z)
  have a := sound h reading error z ok
  have m : 1/256 ≤ |scan H p s i| := by
    have u : 1/256 ≤ |H i p*H (i+1) p| := by
      rw [abs_mul]; nlinarith [a i,a (i+1)]
    rw [PhaseRingRead.read]
    split <;> simpa using u
  change run i err 1 (drive φ (memory H p s)) d = answer H p s i d
  unfold run memory
  rw [drift,← intensity]
  exact tolerant _ _ _ m align noise d
end
end DeepThought.PhaseMoving
