import MomentNetwork
noncomputable section
namespace DeepThought.MomentEnergy
open MomentNetwork Finset
variable {m : ℕ}

def count (G : Links m) : ℝ := ∑ i, ((G i).card : ℝ)
def flux (G : Links m) (a b : Values m) := ∑ i, ∑ j ∈ G i, (a i-b j)
def loss (G : Links m) (a b : Values m) := ∑ i, ∑ j ∈ G i, (a i-b j)^2
def energy (G P Q : Links m) (a b : Values m) :=
  loss G a b + loss P a a + loss Q b b

def Sharp (G P Q : Links m) :=
  ∀ a b, count G * gap a b ^ 2 ≤ (m:ℝ)^2 * energy G P Q a b

def Balanced (G : Links m) := ∀ a b, count G * gap a b = m * flux G a b

theorem translate (G P Q : Links m) (a b : Values m) (t : ℝ) :
    energy G P Q (fun i => a i+t) b =
      energy G P Q a b + 2*t*flux G a b + t^2*count G := by
  have e (i j : Fin m) : (a i+t-b j)^2 = (a i-b j)^2 + 2*t*(a i-b j) + t^2 := by ring
  unfold energy loss flux count
  simp only [add_sub_add_right_eq_sub,e,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show (∑ i, ((G i).card:ℝ)*t^2) = count G*t^2 by rw [count,Finset.sum_mul]]
  unfold count; ring

theorem unavoidable (G P Q : Links m) (t : ℝ) :
    gap (fun _ => t) (fun _ => 0 : Values m) = m*t ∧
    energy G P Q (fun _ => t) (fun _ => 0) = count G*t^2 := by
  constructor
  · simp [gap]
  · simp [energy,loss,count,Finset.sum_mul]

theorem linear (A B : ℝ) (h : ∀ t : ℝ, 2*t*A ≤ B) : A = 0 := by
  by_contra ne
  have u := h ((B+1)/(2*A))
  rw [show 2*((B+1)/(2*A))*A = B+1 by field_simp] at u
  linarith

theorem necessary (hn : 0 < m) {G P Q : Links m} (h : Sharp G P Q) : Balanced G := by
  intro a b
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0)
  rw [mul_zero]
  apply linear _ ((m:ℝ)^2*energy G P Q a b-count G*gap a b^2)
  intro t
  have u := h (fun i => a i+t) b
  have e : gap (fun i => a i+t) b = gap a b + m*t := by
    simp [gap,sum_add_distrib]; ring
  rw [e,translate] at u
  linarith only [u]

theorem nonneg (G : Links m) (a b : Values m) : 0 ≤ loss G a b :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem sufficient (hn : 0 < m) {G : Links m} (P Q : Links m) (h : Balanced G) :
    Sharp G P Q := by
  intro a b
  let z := gap a b / (m:ℝ)
  have e : gap a b = (m:ℝ)*z := by unfold z; field_simp
  have f : flux G a b = count G*z := by
    apply mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0)
    rw [← h a b,e]; ring
  have q : 0 ≤ energy G P Q (fun i => a i + -z) b :=
    add_nonneg (add_nonneg (nonneg _ _ _) (nonneg _ _ _)) (nonneg _ _ _)
  rw [translate,f] at q
  rw [e]
  linarith only [mul_nonneg (sq_nonneg (m:ℝ)) q]

def incoming (G : Links m) (j : Fin m) := univ.filter (fun i => j ∈ G i)
def Regular (G : Links m) :=
  (∀ i, count G = m * ((G i).card : ℝ)) ∧
  (∀ j, count G = m * ((incoming G j).card : ℝ))

theorem collect (G : Links m) (a b : Values m) :
    flux G a b = (∑ i, ((G i).card:ℝ)*a i) - ∑ j, ((incoming G j).card:ℝ)*b j := by
  unfold flux
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  congr 1
  have h (i : Fin m) : ∑ j ∈ G i, b j = ∑ j, if j ∈ G i then b j else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  simp [incoming]

theorem degreeLaw (G : Links m) : Balanced G ↔ Regular G := by
  constructor
  · intro h
    constructor
    · intro i
      have q := h (fun k => if k=i then 1 else 0) (fun _ => 0)
      rw [collect] at q
      simpa [gap,mul_ite] using q
    · intro j
      have q := h (fun _ => 0) (fun k => if k=j then 1 else 0)
      rw [collect] at q
      simpa [gap,mul_ite] using q
  · rintro ⟨u,v⟩ a b
    rw [collect,gap,mul_sub,mul_sub]
    simp only [Finset.mul_sum,← mul_assoc,← u,← v]

theorem classification (hn : 0 < m) (G P Q : Links m) :
    Sharp G P Q ↔ Regular G :=
  ⟨fun h => (degreeLaw G).mp (necessary hn h),fun h => sufficient hn P Q ((degreeLaw G).mpr h)⟩

theorem alsoMatched (hn : 0 < m) {G P Q : Links m} (hc : 0 < count G)
    (h : Sharp G P Q) : Matched G := by
  apply (MomentNetwork.classification G P Q (by norm_num : (0:ℝ) < 1)).mp
  intro a b u
  have e : |flux G a b| ≤ count G := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s:=G i) (fun j hj => u.2.2 i j hj)
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← abs_of_pos hc,← abs_mul,necessary hn h a b,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg m),abs_of_pos hc,mul_one,mul_comm (count G)]
  exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)

def three : Links 2 := fun i => if i = 0 then univ else {1}

theorem splitExample (P Q : Links 2) :
    Optimal three P Q 1 ∧ ¬ Sharp three P Q := by
  constructor
  · apply paired
    exact ⟨Equiv.refl _,by intro i; fin_cases i <;> simp [three]⟩
  · rw [classification (by decide)]
    intro h
    have u := h.1 0
    norm_num [three,count,Fin.sum_univ_two] at u

theorem singleLoss {G P Q : Links m} (hm : 1 < m) (h : Sharp G P Q)
    (i j : Fin m) (edge : j ∈ G i) :
    ¬ Sharp (remove G {(i,j)}) P Q := by
  have hn : 0 < m := by omega
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨k,ne⟩ := exists_ne i
  have u := ((classification hn G P Q).mp h).1
  intro after
  have v := ((classification hn _ P Q).mp after).1
  have e : remove G {(i,j)} i = (G i).erase j := by
    ext l; simp [remove,and_comm]
  have f : remove G {(i,j)} k = G k := by
    ext l; simp [remove,ne]
  have a := (u i).symm.trans (u k)
  have b := (v i).symm.trans (v k)
  rw [e,f,card_erase_of_mem edge] at b
  have c := mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0) (a.trans b.symm)
  have q : (G i).card = (G i).card - 1 := by exact_mod_cast c
  have p := Finset.card_pos.mpr ⟨j,edge⟩
  omega

theorem twoGuarantees {G P Q : Links m} (hm : 1 < m) (h : Sharp G P Q)
    (safe : Safe G P Q 1 1) (i j : Fin m) (edge : j ∈ G i) :
    Optimal (remove G {(i,j)}) P Q 1 ∧ ¬ Sharp (remove G {(i,j)}) P Q :=
  ⟨safe _ (by simp),singleLoss hm h i j edge⟩

theorem fullNetwork (m : ℕ) (P Q : Links m) (hm : 1 < m) :
    Sharp (fun _ => univ) P Q ∧ Safe (fun _ => univ) P Q 1 1 := by
  have hn : 0 < m := by omega
  letI : NeZero m := ⟨hn.ne'⟩
  constructor
  · rw [classification hn]
    simp [Regular,count,incoming]
  have e : cyclic (univ : Finset (Fin m)) = fun _ => univ := by
    funext i
    ext j
    apply iff_of_true _ (mem_univ _)
    exact mem_image.mpr ⟨j-i,mem_univ _,by simp⟩
  rw [← e]
  exact cyclicSafe _ _ _ _ _ (by simpa using hm)

end DeepThought.MomentEnergy
