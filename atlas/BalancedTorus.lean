import TorusEncoding
noncomputable section
namespace DeepThought.BalancedTorus
open CurvatureTable TorusEncoding

def branch (a : ℝ) (z : Circle) : ℂ := ((↑((1+a)/2 : ℝ)) : ℂ) * (z : ℂ)

theorem size {a δ : ℝ} (ha : |a| ≤ 1-δ) (hd : 0 ≤ δ) (z : Circle) :
    ‖branch a z‖ ≤ 1-δ/2 := by
  rw [abs_le] at ha
  rw [branch,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (1+a)/2)]
  linarith

def sq (z w : ℂ) := (z.re-w.re)^2 + (z.im-w.im)^2

theorem splitCost (a b : ℝ) (z w : Circle) :
    4 * sq (branch a z) (branch b w) = (a-b)^2 + (1+a)*(1+b)*sq z w := by
  have unit (u : Circle) : (u : ℂ).re^2 + (u : ℂ).im^2 = 1 := by
    simpa [Complex.sq_norm,Complex.normSq_apply,pow_two] using
      (show Complex.normSq (u : ℂ) = 1 by rw [← Complex.sq_norm,Circle.norm_coe,one_pow])
  simp only [sq,branch,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  linear_combination (1+a)*(a-b) * unit z + (1+b)*(b-a) * unit w

theorem step {a b δ : ℝ} (ha : |a| ≤ 1-δ) (hb : |b| ≤ 1-δ)
    (hd : 0 ≤ δ) (z w : Circle) :
    (a-b)^2 + δ^2 * sq z w ≤ 4 * sq (branch a z) (branch b w) ∧
    sq (branch a z) (branch b w) ≤ (a-b)^2 + sq z w := by
  rw [abs_le] at ha hb
  have lo : δ^2 ≤ (1+a)*(1+b) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hd (by linarith)
  have hi : (1+a)*(1+b) ≤ 2*2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have pos : 0 ≤ sq z w := by unfold sq; positivity
  constructor <;> nlinarith [splitCost a b z w,mul_le_mul_of_nonneg_right lo pos,
    mul_le_mul_of_nonneg_right hi pos,sq_nonneg (a-b)]

def input {k : ℕ} (z w : Phases k) := ∑ i, sq (z i) (w i)
def output {l : ℕ} (x y : Vec l) := ∑ i, (x i - y i)^2

structure Tree (d k l : ℕ) where
  enc : ℝ → Phases k → Vec l
  bound : ∀ a δ, |a| ≤ 1-δ → 0 ≤ δ → ∀ z i, |enc a z i| ≤ 1
  estimate : ∀ a b δ, |a| ≤ 1-δ → |b| ≤ 1-δ → 0 ≤ δ → ∀ z w,
    (a-b)^2 + δ^2 * input z w ≤ 4^d * output (enc a z) (enc b w) ∧
    output (enc a z) (enc b w) ≤ (a-b)^2 + input z w

variable {d k l h r : ℕ}

def left (z : Phases (k+h+1)) : Phases k := fun i => z (Fin.castAdd h i).succ
def right (z : Phases (k+h+1)) : Phases h := fun i => z (Fin.natAdd k i).succ

theorem inSplit (z w : Phases (k+h+1)) :
    input z w = sq (z 0) (w 0) + (input (left z) (left w) + input (right z) (right w)) := by
  unfold input
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  rfl

theorem outSplit (x y : Vec l) (u v : Vec r) :
    output (Fin.append x u) (Fin.append y v) = output x y + output u v := by
  unfold output
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

def grow (T : Tree d k l) (U : Tree d h r) : Tree (d+1) (k+h+1) (l+r) where
  enc a z := Fin.append (T.enc (branch a (z 0)).re (left z)) (U.enc (branch a (z 0)).im (right z))
  bound a δ ha hd z i := by
    have le := size ha hd (z 0)
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact T.bound _ _ ((Complex.abs_re_le_norm _).trans le) (by positivity) _ _
    | right i =>
      rw [Fin.append_right]
      exact U.bound _ _ ((Complex.abs_im_le_norm _).trans le) (by positivity) _ _
  estimate a b δ ha hb hd z w := by
    have la := size ha hd (z 0)
    have lb := size hb hd (w 0)
    have L := T.estimate _ _ _ ((Complex.abs_re_le_norm _).trans la)
      ((Complex.abs_re_le_norm _).trans lb) (by positivity) (left z) (left w)
    have R := U.estimate _ _ _ ((Complex.abs_im_le_norm _).trans la)
      ((Complex.abs_im_le_norm _).trans lb) (by positivity) (right z) (right w)
    have s := step ha hb hd (z 0) (w 0)
    rw [inSplit,outSplit,pow_succ (4:ℝ) d]
    unfold sq at s ⊢
    constructor <;> linarith

def leaf (d : ℕ) : Tree d 0 1 where
  enc a _ _ := a
  bound _ _ h hd _ _ := by linarith
  estimate a b _ _ _ _ z w := by
    simp [input,output]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))

theorem build (d k : ℕ) (room : k < 2^d) : Nonempty (Tree d k (k+1)) := by
  induction d generalizing k with
  | zero =>
    have : k = 0 := by simpa using room
    subst k
    exact ⟨leaf _⟩
  | succ d ih =>
    cases k with
    | zero => exact ⟨leaf _⟩
    | succ k =>
      rw [pow_succ] at room
      obtain ⟨T⟩ := ih (k/2) (by omega)
      obtain ⟨U⟩ := ih (k-k/2) (by omega)
      have e : k/2+(k-k/2) = k := by omega
      have sz : k/2+1+(k-k/2+1) = k+1+1 := by omega
      have g := grow T U
      rw [sz,e] at g
      exact ⟨g⟩

theorem stable (d k : ℕ) (room : k < 2^d) :
    ∃ f : Phases k → Vec (k+1), (∀ z i, |f z i| ≤ 1) ∧
      ∀ z w, input z w ≤ 4^d * output (f z) (f w) ∧ output (f z) (f w) ≤ input z w := by
  obtain ⟨T⟩ := build d k room
  refine ⟨T.enc 0,T.bound 0 1 (by norm_num) (by norm_num),fun z w => ?_⟩
  simpa using T.estimate 0 0 1 (by norm_num) (by norm_num) (by norm_num) z w

theorem depth (k : ℕ) : ∃ d : ℕ, k < 2^d ∧ 2^d ≤ 2*k+1 := by
  induction k with
  | zero => exact ⟨0,by norm_num⟩
  | succ k ih =>
    obtain ⟨d,lo,hi⟩ := ih
    by_cases h : k+1 < 2^d
    · exact ⟨d,h,by omega⟩
    · refine ⟨d+1,?_⟩
      rw [pow_succ]
      omega

theorem linearLoss (k : ℕ) :
    ∃ f : Phases k → Vec (k+1), Function.Injective f ∧ (∀ z i, |f z i| ≤ 1) ∧
      ∀ z w, input z w ≤ (2*(k:ℝ)+1)^2 * output (f z) (f w) ∧
        output (f z) (f w) ≤ input z w := by
  obtain ⟨d,lo,hi⟩ := depth k
  obtain ⟨f,bd,est⟩ := stable d k lo
  refine ⟨f,?_,bd,fun z w => ⟨(est z w).1.trans ?_,(est z w).2⟩⟩
  · intro z w eq
    have h := (est z w).1
    simp [eq,output] at h
    funext i
    have le : sq (z i) (w i) ≤ input z w :=
      Finset.single_le_sum (f:=fun j => sq (z j) (w j))
        (fun j _ => by unfold sq; positivity) (Finset.mem_univ _)
    have zero := le.trans h
    unfold sq at zero
    apply Subtype.ext
    apply Complex.ext <;> nlinarith [sq_nonneg ((z i : ℂ).re-(w i : ℂ).re),
      sq_nonneg ((z i : ℂ).im-(w i : ℂ).im)]
  · have bound : (2:ℝ)^d ≤ 2*(k:ℝ)+1 := by exact_mod_cast hi
    apply mul_le_mul_of_nonneg_right _ (by unfold output; positivity)
    rw [show (4:ℝ)^d = ((2:ℝ)^d)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    exact pow_le_pow_left₀ (by positivity) bound _

end DeepThought.BalancedTorus
