import Mathlib
noncomputable section
namespace DeepThought.CurvatureTable

abbrev Vec (d : ℕ) := Fin d → ℝ
def dot {d : ℕ} (u v : Vec d) := ∑ k, u k * v k

/-- Normal second derivatives along a pair of orthonormal coordinate axes. -/
def gauss {d : ℕ} (xx yy xy : Vec d) := dot xx yy - dot xy xy

def hasSign (b : Bool) (x : ℝ) : Prop := if b then 0 < x else x < 0

variable {I J : Type} {d n : ℕ}

def separated (T : I → J → Bool) (d : ℕ) :=
  ∃ u : I → Vec d, ∃ v : J → Vec d, ∀ i j,
    hasSign (T i j) (gauss (u i) (v j) 0)

def factorSigns (T : I → J → Bool) (d : ℕ) :=
  ∃ u : I → Vec d, ∃ v : J → Vec d, ∀ i j,
    hasSign (T i j) (dot (u i) (v j))

theorem rankCriterion (T : I → J → Bool) (d : ℕ) :
    separated T d ↔ factorSigns T d := by
  simp [separated,factorSigns,gauss,dot]

theorem oneNormal (T : I → J → Bool) :
    ∃ h : I → J → Vec 1, ∀ i j,
      gauss (fun _ => 1) (fun _ => 1) (h i j) = if T i j then 1 else -1 := by
  refine ⟨fun i j _ => if T i j then 0 else Real.sqrt 2,?_⟩
  intro i j
  cases e : T i j <;> norm_num [gauss,dot,e,Real.mul_self_sqrt]

def lookup (i : Fin n) (word : Fin n → Bool) := word i

theorem realize (n : ℕ) : separated (@lookup n) n := by
  rw [rankCriterion]
  refine ⟨fun i k => if i = k then 1 else 0,fun w k => if w k then 1 else -1,?_⟩
  intro i w
  unfold dot
  rw [Finset.sum_eq_single i]
  · cases h : w i <;> norm_num [lookup,hasSign,h]
  · intro j _ ne; simp [Ne.symm ne]
  · simp

theorem independent (u : Fin n → Vec d) (v : (Fin n → Bool) → Vec d)
    (ok : ∀ i w, hasSign (w i) (dot (u i) (v w))) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  by_contra nz
  let w := fun j => decide (0 < c j)
  have pos (j : Fin n) (ne : c j ≠ 0) : 0 < c j * dot (u j) (v w) := by
    have r := ok j w
    rcases lt_or_gt_of_ne ne with l|l
    · simp [hasSign,w,not_lt_of_ge l.le] at r
      exact mul_pos_of_neg_of_neg l r
    · simp [hasSign,w,l] at r
      exact mul_pos l r
  have nonneg (j : Fin n) : 0 ≤ c j * dot (u j) (v w) := by
    by_cases z : c j = 0
    · simp [z]
    · exact (pos j z).le
  have strict : 0 < ∑ j, c j * dot (u j) (v w) :=
    Finset.sum_pos' (fun j _ => nonneg j) ⟨i,Finset.mem_univ i,pos i nz⟩
  have z : (∑ j, c j * dot (u j) (v w)) = 0 := by
    unfold dot
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_mul]
    have a := congrFun h k
    simp [Finset.sum_apply] at a
    rw [a,zero_mul]
  exact strict.ne' z

theorem normalLower (h : separated (@lookup n) d) : n ≤ d := by
  obtain ⟨u,v,ok⟩ := (rankCriterion _ _).mp h
  have k := (independent u v ok).fintype_card_le_finrank
  simpa [Vec,Module.finrank_pi] using k

/-- One product of local features per mixed normal component. -/
def productMixed (T : I → J → Bool) (d : ℕ) :=
  ∃ (u : I → Vec d) (v : J → Vec d) (a : I → Vec d) (b : J → Vec d),
    ∀ i j, hasSign (T i j) (gauss (u i) (v j) (fun k => a i k * b j k))

theorem doubled (T : I → J → Bool) (h : productMixed T d) : separated T (d+d) := by
  rw [rankCriterion]
  obtain ⟨u,v,a,b,ok⟩ := h
  refine ⟨fun i => Fin.append (u i) (fun k => -(a i k)^2),
    fun j => Fin.append (v j) (fun k => (b j k)^2),?_⟩
  intro i j
  have k := ok i j
  unfold gauss dot at k
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
  simp only [mul_pow,← pow_two] at k
  exact k

theorem mixedLower (h : productMixed (@lookup n) d) : n ≤ d+d :=
  normalLower (doubled _ h)

end DeepThought.CurvatureTable
