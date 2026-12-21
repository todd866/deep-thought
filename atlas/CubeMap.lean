import Mathlib
namespace DeepThought.CubeMap
noncomputable section
abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def R : ℝ := 152/17
def W : ℝ := 144/17
def clip (a u : ℝ) := max (-a) (min a u)
def cap (t : ℝ) := min 8 (152-17*t)
def rev (t : ℝ) := min 8 ((152-17*t)/18)
def f (a x : ℝ) := x - clip a (17*x/18)
def g (a y : ℝ) := y + clip a (17*y)
def F (x : V d) : V d := fun i => f (cap ‖x‖) (x i)
def G (y : V d) : V d := fun i => g (rev ‖y‖) (y i)

theorem scalar (a x : ℝ) (h : 0 ≤ a) :
    g a (f a x) = x ∧ f a (g a x) = x ∧
    |f a x| = max (|x|/18) (|x|-a) ∧ |g a x| = min (18*|x|) (|x|+a) := by
  unfold f g clip
  simp only [abs_eq_max_neg,max_def,min_def]
  constructor
  · split_ifs <;> linarith
  constructor
  · split_ifs <;> linarith
  constructor <;> split_ifs <;> linarith

theorem clipBound (a b x y r : ℝ) (u : |a-b| ≤ r) (v : |x-y| ≤ r) :
    |clip a x - clip b y| ≤ r := by
  have h := abs_le.mp u
  have k := abs_le.mp v
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem normMap (x : V d) (hx : ‖x‖ ≤ R) :
    ‖F x‖ = max (‖x‖/18) (‖x‖ - cap ‖x‖) ∧
    ‖G x‖ = min (18*‖x‖) (‖x‖ + rev ‖x‖) := by
  unfold R at hx
  have p : 0 ≤ cap ‖x‖ := le_min (by norm_num) (by linarith)
  have q : 0 ≤ rev ‖x‖ := le_min (by norm_num) (by linarith)
  have upperF : ‖F x‖ ≤ max (‖x‖/18) (‖x‖ - cap ‖x‖) := by
    apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (by positivity))).mpr
    intro i
    have v := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at v
    rw [Real.norm_eq_abs,F,(scalar _ _ p).2.2.1]
    exact max_le_max (by linarith) (by linarith)
  have upperG : ‖G x‖ ≤ min (18*‖x‖) (‖x‖ + rev ‖x‖) := by
    apply (pi_norm_le_iff_of_nonneg (le_min (by positivity) (by positivity))).mpr
    intro i
    have v := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at v
    rw [Real.norm_eq_abs,G,(scalar _ _ q).2.2.2]
    exact min_le_min (by linarith) (by linarith)
  by_cases z : ‖x‖ = 0
  · constructor <;> apply le_antisymm (by assumption)
    · exact max_le (by simp [z]) (by linarith [norm_nonneg (F x)])
    · exact le_trans (min_le_left _ _) (by simp [z])
  have ex : ∃ i, ‖x i‖ = ‖x‖ := by
    by_contra! ne
    exact (lt_irrefl ‖x‖) ((pi_norm_lt_iff (lt_of_le_of_ne (norm_nonneg x) (Ne.symm z))).mpr
      (fun i => lt_of_le_of_ne (norm_le_pi_norm x i) (ne i)))
  obtain ⟨i,hi⟩ := ex
  rw [Real.norm_eq_abs] at hi
  have a := norm_le_pi_norm (F x) i
  have b := norm_le_pi_norm (G x) i
  rw [Real.norm_eq_abs,F,(scalar _ _ p).2.2.1,hi] at a
  rw [Real.norm_eq_abs,G,(scalar _ _ q).2.2.2,hi] at b
  exact ⟨le_antisymm upperF a, le_antisymm upperG b⟩

theorem capLaw (t : ℝ) (h : t ≤ R) :
    rev (max (t/18) (t-cap t)) = cap t ∧ max (t/18) (t-cap t) ≤ R := by
  unfold R at *
  unfold cap rev
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem revLaw (t : ℝ) (h : t ≤ R) :
    cap (min (18*t) (t+rev t)) = rev t ∧ min (18*t) (t+rev t) ≤ R := by
  unfold R at *
  unfold cap rev
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem inverse (x : V d) (hx : ‖x‖ ≤ R) :
    G (F x) = x ∧ F (G x) = x ∧ ‖F x‖ ≤ R ∧ ‖G x‖ ≤ R := by
  obtain ⟨a,b⟩ := normMap x hx
  have q : rev ‖F x‖ = cap ‖x‖ ∧ cap ‖G x‖ = rev ‖x‖ ∧ ‖F x‖ ≤ R ∧ ‖G x‖ ≤ R := by
    rw [a,b]
    exact ⟨(capLaw _ hx).1,(revLaw _ hx).1,(capLaw _ hx).2,(revLaw _ hx).2⟩
  refine ⟨?_,?_,q.2.2⟩
  · funext i
    simp only [G,q.1,F]
    exact (scalar _ _ (show 0 ≤ cap ‖x‖ by unfold R at hx; exact le_min (by norm_num) (by linarith))).1
  · funext i
    simp only [F,q.2.1,G]
    exact (scalar _ _ (show 0 ≤ rev ‖x‖ by unfold R at hx; exact le_min (by norm_num) (by linarith))).2.1

theorem compression (x : V d) (h : ‖x‖ ≤ W) : ‖F x‖ + 8 ≤ W := by
  unfold W at h ⊢
  rw [(normMap x (by unfold R;linarith)).1,cap]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem costs (x y : V d) :
    dist (F x) (F y) ≤ 18*dist x y ∧ dist (G x) (G y) ≤ 18*dist x y := by
  have u := abs_norm_sub_norm_le x y
  rw [← dist_eq_norm] at u
  have p := abs_le.mp u
  have h : 0 ≤ 18*dist x y := by positivity
  have a : |cap ‖x‖-cap ‖y‖| ≤ 17*dist x y := by
    unfold cap
    simp only [min_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have b : |rev ‖x‖-rev ‖y‖| ≤ 17*dist x y := by
    unfold rev
    simp only [min_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  constructor <;> rw [dist_eq_norm] <;> apply (pi_norm_le_iff_of_nonneg h).mpr <;> intro i <;>
    rw [Pi.sub_apply,Real.norm_eq_abs] <;>
    have t := norm_le_pi_norm (x-y) i <;> rw [Pi.sub_apply,Real.norm_eq_abs,← dist_eq_norm] at t <;>
    have j := abs_le.mp t
  · have c := abs_le.mp (clipBound _ _ (17*x i/18) (17*y i/18) _ a
      (by apply abs_le.mpr; constructor <;> linarith))
    unfold F f
    apply abs_le.mpr; constructor <;> linarith
  · have c := abs_le.mp (clipBound _ _ (17*x i) (17*y i) _ b
      (by apply abs_le.mpr; constructor <;> linarith))
    unfold G g
    apply abs_le.mpr; constructor <;> linarith

theorem motion (x : V d) (h : ‖x‖ ≤ R) :
    dist x (F x) ≤ 17*(R-‖x‖) ∧ dist x (G x) ≤ 17*(R-‖x‖) := by
  unfold R at h ⊢
  constructor <;> rw [dist_eq_norm] <;> apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 17*(152/17-‖x‖) by linarith)).mpr <;>
    intro i <;> rw [Pi.sub_apply,Real.norm_eq_abs]
  · unfold F f clip cap
    simp only [min_def,max_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · unfold G g clip rev
    simp only [min_def,max_def]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

end
end DeepThought.CubeMap
