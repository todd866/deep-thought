import PhaseAxis
namespace DeepThought.PhaseWordLoad
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger DeepThought.PhaseControl
open DeepThought.PhaseMoving DeepThought.PhaseAxis Real
noncomputable section

def Encodes (b : Bool) (a : ℝ) : Prop := if b then cos a < 0 else 0 < cos a

theorem reflect (n : ℕ) (x : ℝ) :
    cos (2^n*(2*π-x)) = cos (2^n*x) := by
  induction n with
  | zero => simp [cos_sub]
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc,cos_two_mul,cos_two_mul,ih]

theorem select (n : ℕ) (w : ℕ → Bool) :
    ∃ τ : ℝ, ∀ ε : ℝ, |ε| < π/2^(n+1) →
      0 < τ+ε ∧ τ+ε < π ∧ ∀ j < n, Encodes (w j) (2^j*(τ+ε)) := by
  induction n generalizing w with
  | zero =>
    refine ⟨π/2,?_⟩
    intro ε h
    norm_num at h
    exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2],by simp⟩
  | succ n ih =>
    obtain ⟨u,g⟩ := ih (fun j => w (j+1))
    refine ⟨if w 0 then π-u/2 else u/2,?_⟩
    intro ε h
    have a : |2*ε| < π/2^(n+1) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [pow_succ,show π/(2^(n+1)*2) = π/2^(n+1)/2 by ring] at h
      linarith
    cases b : w 0
    · obtain ⟨l,r,k⟩ := g _ a
      simp only [Bool.false_eq_true,ite_false]
      refine ⟨by linarith,by linarith [pi_pos],?_⟩
      rintro (_|j) hj
      · simp only [b,Encodes,Bool.false_eq_true,ite_false,pow_zero,one_mul]
        exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
      · rw [pow_succ,mul_assoc,show 2*(u/2+ε) = u+2*ε by ring]
        exact k j (by omega)
    · obtain ⟨l,r,k⟩ := g (-(2*ε)) (by rwa [abs_neg])
      simp only [ite_true]
      refine ⟨by linarith [pi_pos],by linarith,?_⟩
      rintro (_|j) hj
      · simp only [b,Encodes,ite_true,pow_zero,one_mul]
        rw [show π-u/2+ε = π-(u/2-ε) by ring,cos_pi_sub]
        exact neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩)
      · rw [pow_succ,mul_assoc,show 2*(π-u/2+ε) = 2*π-(u+ -(2*ε)) by ring]
        have d := k j (by omega)
        unfold Encodes at *
        rwa [reflect]

theorem axes (b : Bool) (a : ℝ) (e : Encodes b a) :
    ∃ x : ℝ, cos (arctan x+offset b) = cos a ∧ sin (arctan x+offset b) = sin a := by
  have nz : cos a ≠ 0 := by cases b <;> simp [Encodes] at e <;> linarith
  let x := sin a / cos a
  have c : cos (arctan x) = |cos a| := by
    rw [cos_arctan,div_eq_iff (by positivity : √(1+x^2) ≠ 0)]
    have f : (|cos a| * √(1+x^2))^2 = 1 := by
      rw [mul_pow,sq_abs,sq_sqrt (by positivity)]
      unfold x
      field_simp
      linarith [sin_sq_add_cos_sq a]
    nlinarith [mul_nonneg (abs_nonneg (cos a)) (sqrt_nonneg (1+x^2))]
  have s : sin (arctan x) = x * |cos a| := by rw [← c,sin_arctan,cos_arctan]; ring
  refine ⟨x,?_⟩
  cases b <;> simp [Encodes] at e
  · simp [offset,c,s,abs_of_pos e,x,nz]
  · simp [offset,c,s,abs_of_neg e,x,nz]
def mask (w : Word) : Pattern := Fin.cases false w
def gain : I → ℝ := Fin.cases 0 (fun j => (2:ℝ)^j.val)

theorem load (w : Word) :
    ∃ τ : ℝ, ∀ ε : ℝ, |ε| < π/256 →
      0 < τ+ε ∧ τ+ε < π ∧ ∃ x : I → ℝ, x 0 = 0 ∧
      ∀ ω g (p : Ports), drive (fun i => gain i*(τ+ε)) p =
        drive (state ω g x (mask w) 0) p := by
  let bits := fun n => if h : n < 7 then w ⟨n,h⟩ else false
  obtain ⟨τ,h⟩ := select 7 bits
  refine ⟨τ,?_⟩
  intro ε he
  obtain ⟨l,u,r⟩ := h ε (by norm_num; exact he)
  have v (j : Fin 7) : Encodes (w j) (2^j.val*(τ+ε)) := by
    simpa [bits,j.isLt] using r j.val j.isLt
  choose y c s using fun j => axes _ _ (v j)
  let x : I → ℝ := Fin.cases 0 y
  refine ⟨l,u,x,rfl,?_⟩
  intro ω g p
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [drive,state,carrier,PhaseAxis.residual,gain,mask,x,offset]
  · simp only [drive,state,carrier,PhaseAxis.residual,gain,mask,x,Fin.cases_succ,
      mul_zero,exp_zero,mul_one,zero_add,turn,c j,s j]

theorem execute {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)} (h : Valid V H)
    (reading : Domain → ℝ) (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (ω g : ℝ) (hg : 0 < g) (w : Word) :
    ∃ τ : ℝ, ∀ ε : ℝ, |ε| < π/256 →
      ∃ (x : I → ℝ) (T : ℝ), 0 ≤ T ∧
      (∀ p, drive (fun i => gain i*(τ+ε)) p = drive (state ω g x (mask w) 0) p) ∧
      (∀ t i, HasDerivAt (fun u => state ω g x (mask w) u i)
        (ω + torque g (state ω g x (mask w) t i - state ω g x (mask w) t 0)) t) ∧
      ∀ t ≥ T, ∀ (i : I) (err : ℝ), |err| ≤ 1/1024 → ∀ d : Data,
        let p := (chooseTime reading z,z)
        run i err 1 (drive (state ω g x (mask w) t) (input (fun j => H j p))) d =
          answer H p (mask w) i d := by
  obtain ⟨τ,r⟩ := load w
  refine ⟨τ,?_⟩
  intro ε he
  obtain ⟨_,_,x,x0,e⟩ := r ε he
  obtain ⟨T,pos,f⟩ := operating h reading error z ok ω g hg x x0
  exact ⟨x,T,pos,e ω g,internal ω g x x0 (mask w),fun t ht i => (f t ht (mask w) i).2⟩
end
end DeepThought.PhaseWordLoad
