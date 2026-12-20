import RelativeClock

namespace DeepThought.ClockPrecision
open Complex DeepThought.MovingBlindSpot DeepThought.ReturnClock DeepThought.RelativeClock
noncomputable section

def state (d : ℝ) (z : ℂ) : Fin 4 → ℂ := ![z-1,(1-d:ℂ)*z,(1+d:ℂ)*z,z+1]
def base (q : ℂ) := q^3-1
def seen (m : ℤ) (j : Fin 4) := phase 4 ((m:ℝ) + j.val)
def sample (d : ℝ) (z : ℂ) (m : ℤ) (j : Fin 4) :=
  view (evolve (tick (state d z) m) (state d z)) (phase 4 j.val)

theorem aligned (d : ℝ) (hd : 0 < d) (cap : d < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Aligned (state d z) 1 2 ∧ state d z 1 ≠ state d z 2 := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  have nd : (1:ℂ)-d ≠ 0 := by exact_mod_cast (sub_pos.mpr cap).ne'
  refine ⟨⟨?_,(1+d)/(1-d),div_pos (by linarith) (by linarith),?_⟩,?_⟩
  · simp [state,nd,nz]
  · simp [state]
    field_simp
  · simp only [state,Matrix.cons_val_one,Matrix.cons_val_zero]
    intro e
    have w : (1:ℂ)-d = 1+d := mul_right_cancel₀ nz e
    have v := congrArg Complex.re w
    simp at v
    linarith

theorem sameRate (d : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    rate (state d z) = 7 + 2*d^2 := by
  have h : normSq z = 1 := by simp [normSq_eq_norm_sq,hz]
  simp [rate,state,Fin.sum_univ_succ,normSq_add,normSq_sub,map_mul,h,normSq_ofReal]
  ring

theorem response (d : ℝ) (z : ℂ) (m : ℤ) (j : Fin 4) (h : seen m j ≠ 1) :
    sample d z m j = base (seen m j) + d*z*((seen m j)^2-seen m j) := by
  have root4 : seen m j ^ 4 = 1 := (clock (n:=4) _).mpr ⟨m+j.val, by push_cast; rfl⟩
  have s := vanish root4 h
  simp [Fin.sum_univ_succ] at s
  rw [sample, sampled, ← read,site]
  change view (state d z) (seen m j) = _
  simp [view,state,base,Fin.sum_univ_succ]
  linear_combination z*s

theorem witness : seen 0 2 = -1 := by
  unfold seen phase
  rw [← exp_pi_mul_I]
  congr 1
  norm_num
  ring

theorem visible (d : ℝ) (z : ℂ) : sample d z 0 2 = -2 + 2*d*z := by
  rw [response d z 0 2 (by rw [witness]; norm_num),witness,base]
  ring

theorem gain (d : ℝ) (hd : 0 ≤ d) (z w : ℂ) :
    ‖sample d z 0 2 - sample d w 0 2‖ = 2*d*‖z-w‖ := by
  rw [visible,visible,show (-2+2*(d:ℂ)*z)-(-2+2*d*w) = 2*d*(z-w) by ring]
  simp [abs_of_nonneg hd]

def Fits (d ε : ℝ) (z : ℂ) (Y : ℤ → Fin 4 → ℂ) :=
  ∀ m j, seen m j ≠ 1 → ‖sample d z m j - Y m j‖ ≤ ε

theorem upper (d : ℝ) (hd : 0 ≤ d) (z w : ℂ) (m : ℤ) (j : Fin 4) (h : seen m j ≠ 1) :
    ‖sample d z m j - sample d w m j‖ ≤ 2*d*‖z-w‖ := by
  have u : ‖seen m j‖ = 1 := by
    rw [seen,phase,norm_exp]
    simp
  rw [response _ _ _ _ h,response _ _ _ _ h,add_sub_add_left_eq_sub,
    show (d:ℂ)*z*(seen m j^2-seen m j)-d*w*(seen m j^2-seen m j) =
      d*(z-w)*(seen m j^2-seen m j) by ring, norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hd]
  have b := norm_sub_le (seen m j^2) (seen m j)
  rw [norm_pow,u] at b
  calc
    _ ≤ d*‖z-w‖*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem pairThreshold (d ε : ℝ) (hd : 0 ≤ d) (z w : ℂ) :
    (∃ Y, Fits d ε z Y ∧ Fits d ε w Y) ↔ d*‖z-w‖ ≤ ε := by
  constructor
  · rintro ⟨Y,a,b⟩
    have h : seen 0 2 ≠ 1 := by rw [witness]; norm_num
    have tri := norm_sub_le (sample d z 0 2 - Y 0 2) (sample d w 0 2 - Y 0 2)
    rw [sub_sub_sub_cancel_right, gain d hd] at tri
    linarith [a 0 2 h, b 0 2 h]
  · intro h
    refine ⟨sample d ((z+w)/2), ?_, ?_⟩
    · intro m j hj
      apply (upper d hd z _ m j hj).trans
      rw [show z - (z+w)/2 = (z-w)/2 by ring,norm_div,norm_ofNat]
      linarith
    · intro m j hj
      apply (upper d hd w _ m j hj).trans
      rw [show w - (z+w)/2 = (w-z)/2 by ring,norm_div,norm_ofNat,norm_sub_rev w z]
      linarith

theorem exact (d : ℝ) (hd : 0 < d) (z w : ℂ)
    (e : sample d z 0 2 = sample d w 0 2) : z = w := by
  have h := gain d hd.le z w
  rw [e,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity)))

theorem common (d ε : ℝ) (hd : 0 ≤ d) :
    (∃ Y, ∀ z : ℂ, ‖z‖ = 1 → Fits d ε z Y) ↔ 2*d ≤ ε := by
  constructor
  · rintro ⟨Y,h⟩
    have a := (pairThreshold d ε hd 1 (-1)).mp ⟨Y,h 1 (by simp),h (-1) (by simp)⟩
    rw [show (1:ℂ)-(-1) = 2 by norm_num,norm_ofNat,mul_comm] at a
    exact a
  · intro h
    refine ⟨sample d 0, ?_⟩
    intro z hz m j hj
    apply (upper d hd z 0 m j hj).trans
    simpa [hz] using h

/-- A bank of independent rings has a common record for arbitrary
phase assignments. The noise budget applies to each complex reading. -/
theorem bank (ι : Type) [Nonempty ι] (d ε : ℝ) (hd : 0 ≤ d) :
    (∃ Y : ι → ℤ → Fin 4 → ℂ, ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      ∀ i, Fits d ε (z i) (Y i)) ↔ 2*d ≤ ε := by
  rw [← common d ε hd]
  constructor
  · rintro ⟨Y,h⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨Y i, fun z hz => h (fun _ => z) (fun _ => hz) i⟩
  · rintro ⟨Y,h⟩
    exact ⟨fun _ => Y,fun z hz i => h (z i) (hz i)⟩

/-- Fixed additive sensor bias, unlike per-reading errors, cancels
between two consecutive readings at the same non-omitted site. -/
theorem fixedBias (d : ℝ) (hd : 0 < d) (z w a b : ℂ)
    (h0 : sample d z 0 1 + a = sample d w 0 1 + b)
    (h1 : sample d z 1 1 + a = sample d w 1 1 + b) : z = w := by
  have e : seen 1 1 = -1 := by
    rw [← witness]
    norm_num [seen]
  have q : seen 0 1 ^ 2 = -1 := by
    rw [sq,seen,← DeepThought.MovingBlindSpot.add,← witness]
    norm_num [seen]
  have ne : seen 0 1 ≠ 1 := by intro h; rw [h] at q; norm_num at q
  have neq : seen 0 1 ^ 2 - seen 0 1 ≠ 2 := by
    rw [q]
    intro g
    have p : seen 0 1 = -3 := by linear_combination -g
    rw [p] at q
    norm_num at q
  rw [response d z _ _ ne,response d w _ _ ne] at h0
  have ne1 : seen 1 1 ≠ 1 := by rw [e]; norm_num
  rw [response d z _ _ ne1,response d w _ _ ne1,e] at h1
  have eq : (d:ℂ) * (z-w) * (seen 0 1 ^ 2 - seen 0 1 - 2) = 0 := by
    linear_combination h0 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    (sub_ne_zero.mpr neq))).resolve_left (ofReal_ne_zero.mpr hd.ne'))

abbrev Phases (ι : Type) := ι → {z : ℂ // ‖z‖ = 1}

def encode {ι : Type} (d : ℝ) (z : Phases ι) (i : ι) := state d (z i).val

/-- Product topology, including for infinitely many independent rings. -/
def coordinates (ι : Type) (d : ℝ) :
    Phases ι ≃ₜ Set.range (encode (ι:=ι) d) where
  toFun z := ⟨encode d z, z, rfl⟩
  invFun x i := ⟨x.val i 0 + 1, by
    obtain ⟨x,z,rfl⟩ := x
    simpa [encode,state] using (z i).property⟩
  left_inv z := by
    funext i
    apply Subtype.ext
    simp [encode,state]
  right_inv x := by
    obtain ⟨x,z,rfl⟩ := x
    apply Subtype.ext
    funext i
    simp [encode,state]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    fin_cases k <;> simp [encode,state] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have a : Continuous (fun y : ι → Fin 4 → ℂ => y i) := continuous_apply i
    have b : Continuous (fun y : Fin 4 → ℂ => y 0) := continuous_apply 0
    exact ((b.comp a).comp continuous_subtype_val).add continuous_const

theorem hiddenProduct (ι : Type) (d ε : ℝ) (hd : 0 ≤ d) (h : 2*d ≤ ε) :
    ∃ f : Phases ι ≃ₜ Set.range (encode (ι:=ι) d), ∃ Y : ℤ → Fin 4 → ℂ,
      ∀ z i m j, seen m j ≠ 1 →
        ‖view (evolve (tick ((f z).val i) m) ((f z).val i)) (phase 4 j.val) - Y m j‖ ≤ ε := by
  obtain ⟨Y,hY⟩ := (common d ε hd).mpr h
  exact ⟨coordinates ι d,Y,fun z i => hY _ (z i).property⟩

end
end DeepThought.ClockPrecision
