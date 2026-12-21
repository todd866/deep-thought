import WindingFlip
namespace DeepThought.ContinuousFlip
open PhaseClearance TorusPatch PackedPhase PhaseCommand Rigid HiddenSteps WindingFlip Finset
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩
set_option maxRecDepth 4096

def v (k : Label) : Vec 6 := fun i => (residue k i:ℝ)*(10/29)
def ramp (j : ℕ) (t : ℝ) := min 1 (max 0 (t-j))
def path (f : Label → Label) (t : ℝ) : Vec 6 :=
  ∑ j ∈ range 145, ramp j t • v (d f (j*8))
def loop (f : Label → Label) (t : ℝ) := project 50 (path f t)

theorem projected (k : Label) : project 50 (v k) = orbit k := by
  funext j
  symm
  unfold orbit project v
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  let l := (gen j * k.val + 72) / 145
  refine ⟨l,?_⟩
  have b : gen j * (k.val:ℤ) = residue k j + l*145 := by unfold residue l; omega
  have c : (gen j:ℝ)*k.val = residue k j + (l:ℝ)*145 := by exact_mod_cast b
  rw [c,zsmul_eq_mul]; ring

theorem short (k : Label) : ‖v k‖ ≤ 25 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 25)).mpr
  intro j
  have h : |residue k j| ≤ 72 := by rw [abs_le]; unfold residue; omega
  have b : |(residue k j : ℝ)| ≤ 72 := by exact_mod_cast h
  rw [Real.norm_eq_abs,v,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10/29)]
  linarith

theorem continuousLift (f : Label → Label) : Continuous (path f) := by
  unfold path ramp
  fun_prop

theorem start (f : Label → Label) : path f 0 = 0 := by
  unfold path
  apply sum_eq_zero
  intro j _
  rw [show ramp j 0 = 0 by unfold ramp; simp,zero_smul]

theorem piece (f : Label → Label) (n : ℕ) (hn : n < 145) (s t : ℝ)
    (hs : s ∈ Set.Icc (n:ℝ) (n+1)) (ht : t ∈ Set.Icc (n:ℝ) (n+1)) :
    path f s - path f t = (s-t) • v (d f (n*8)) := by
  unfold path
  rw [← sum_sub_distrib,sum_eq_single_of_mem n (mem_range.mpr hn)]
  · have a (u : ℝ) (h : u ∈ Set.Icc (n:ℝ) (n+1)) : ramp n u = u-n := by
      unfold ramp; rw [max_eq_right (by linarith [h.1]),min_eq_right (by linarith [h.2])]
    rw [← sub_smul,a s hs,a t ht,sub_sub_sub_cancel_right]
  · intro j _ ne
    have e : ramp j s = ramp j t := by
      unfold ramp
      rcases lt_or_gt_of_ne ne with h|h
      · have b : (j:ℝ)+1 ≤ n := by exact_mod_cast h
        rw [min_eq_left (le_max_of_le_right (by linarith [hs.1])),
          min_eq_left (le_max_of_le_right (by linarith [ht.1]))]
      · have b : (n:ℝ)+1 ≤ j := by exact_mod_cast h
        rw [max_eq_left (by linarith [hs.2]),max_eq_left (by linarith [ht.2])]
    rw [e,sub_self]

theorem samples (f : Label → Label) (z : f 0 = 0) (n : ℕ) (hn : n ≤ 145) :
    loop f n = orbit (f (n*8)) := by
  induction n with
  | zero => simp [loop,start,z]; funext j; simp [project,orbit]
  | succ n ih =>
    have e := piece f n hn (↑n+1) n ⟨by linarith,le_rfl⟩ ⟨le_rfl,by linarith⟩
    rw [add_sub_cancel_left,one_smul] at e
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
    unfold loop at *
    rw [sub_eq_iff_eq_add.mp e,show ∀ x y : Vec 6, project 50 (x+y) =
      project 50 x + project 50 y from fun x y => by funext i; simp [project],
      ih (by omega),projected,← PhaseCommand.translate,d,sub_add_cancel]

theorem speed (f : Label → Label) (h : ∀ x, same f x 8)
    (n : ℕ) (hn : n < 145) (s t : ℝ)
    (hs : s ∈ Set.Icc (n:ℝ) (n+1)) (ht : t ∈ Set.Icc (n:ℝ) (n+1)) :
    dist (loop f s) (loop f t) = |s-t| * (530/29) := by
  have u : |s-t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  have vel (x : Label) : ‖v (d f x)‖ = 530/29 := by
    have e := h x
    unfold same at e
    rw [metric,metric,add_sub_cancel_left,show width 8 = 53 by decide] at e
    rw [← exactNorm _ (short _),projected,← dist_zero_right,
      show (0:Space 6) = orbit 0 by funext j; simp [orbit],metric,sub_zero,d,e]
    norm_num
  unfold loop
  rw [dist_eq_norm,show ∀ x y : Vec 6, project 50 x - project 50 y = project 50 (x-y)
    from fun x y => by funext i; simp [project],piece f n hn s t hs ht,exactNorm]
  · rw [norm_smul,Real.norm_eq_abs,vel]
  · rw [norm_smul,Real.norm_eq_abs,vel]; linarith

def turnsA : Fin 6 → ℤ := ![8,53,-18,31,-9,16]
def turnsB : Fin 6 → ℤ := ![6,41,-14,23,-7,12]

theorem finish (f : Label → Label) (i : Fin 6) :
    path f 145 i = (↑(∑ j ∈ range 145, residue (d f (j*8)) i) : ℝ)*(10/29) := by
  unfold path
  simp only [Vec,Finset.sum_apply,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j hj
  have b : (j:ℝ)+1 ≤ 145 := by exact_mod_cast (mem_range.mp hj)
  rw [show ramp j 145 = 1 by unfold ramp; rw [min_eq_left (le_max_of_le_right (by linarith))],one_smul]
  rfl

set_option maxHeartbeats 8000000 in
theorem endpoints (i : Fin 6) :
    path id 145 i = (turnsA i:ℝ)*50 ∧ path WindingFlip.flip 145 i = (turnsB i:ℝ)*50 := by
  have a : ∀ k : Fin 6, ∑ j ∈ range 145, residue (d id (j*8)) k = turnsA k * 145 := by
    decide +kernel
  have b : ∀ k : Fin 6, ∑ j ∈ range 145, residue (d WindingFlip.flip (j*8)) k = turnsB k * 145 := by
    decide +kernel
  rw [finish,finish,a,b]
  push_cast
  constructor <;> ring

theorem antipodes (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (a1 : a 1 = 145) (b1 : b 1 = 145) :
    ∃ t : Fin 12 → ℝ, Function.Injective t ∧ ∀ j, t j ∈ Set.Icc (0:ℝ) 1 ∧
      dist (loop id (a (t j)) 1) (loop WindingFlip.flip (b (t j)) 1) = 25 := by
  let g := fun t => path id (a t) 1 - path WindingFlip.flip (b t) 1
  have cg : Continuous g :=
    ((continuous_apply 1).comp ((continuousLift id).comp ca)).sub
      ((continuous_apply 1).comp ((continuousLift WindingFlip.flip).comp cb))
  have z : g 0 = 0 := by simp [g,a0,b0,start]
  have e : g 1 = 600 := by
    unfold g
    rw [a1,b1,(endpoints 1).1,(endpoints 1).2]
    norm_num [turnsA,turnsB]
  have hits (j : Fin 12) : ∃ t ∈ Set.Icc (0:ℝ) 1, g t = 25 + (j.val:ℝ)*50 := by
    apply intermediate_value_Icc zero_le_one cg.continuousOn
    have u : (j.val:ℝ) ≤ 11 := by exact_mod_cast (show j.val ≤ 11 by omega)
    rw [z,e]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  choose t ht et using hits
  refine ⟨t,?_,fun j => ⟨ht j,?_⟩⟩
  · intro i j h
    have k := et i
    rw [h,et j] at k
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
  · unfold loop project
    rw [dist_eq_norm,← AddCircle.coe_sub]
    change ‖(↑(g (t j)) : AddCircle (50:ℝ))‖ = 25
    have p : (↑((j.val:ℝ)*50) : AddCircle (50:ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨j.val,by simp [zsmul_eq_mul]⟩
    rw [et,AddCircle.coe_add,p,add_zero,
      (AddCircle.norm_coe_eq_abs_iff 50 (by norm_num)).mpr (by norm_num)]
    norm_num

theorem closed (f : Label → Label) (h : f 0 = 0) :
    Continuous (loop f) ∧ loop f 145 = loop f 0 := by
  constructor
  · have c := continuousLift f
    unfold loop project
    apply continuous_pi
    intro i
    exact AddCircle.continuous_mk' 50 |>.comp ((continuous_apply i).comp c)
  · have e := samples f h 145 le_rfl
    have z := samples f h 0 (by decide)
    norm_num at e z
    rw [e,z,show (1160:Label) = 0 by decide]

theorem matched (n : ℕ) (hn : n < 145) (s t : ℝ)
    (hs : s ∈ Set.Icc (n:ℝ) (n+1)) (ht : t ∈ Set.Icc (n:ℝ) (n+1)) :
    dist (loop id s) (loop id t) = dist (loop WindingFlip.flip s) (loop WindingFlip.flip t) := by
  rw [speed id (fun _ => rfl) n hn s t hs ht,speed _ edges n hn s t hs ht]

theorem diameter (x y : Space 6) : dist x y ≤ 25 := by
  apply combine _ _ _ (by norm_num)
  intro i
  rw [dist_eq_norm]
  exact le_trans (AddCircle.norm_le_half_period 50 (by norm_num)) (by norm_num)

theorem maximal (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (a1 : a 1 = 145) (b1 : b 1 = 145) :
    ∃ t : Fin 12 → ℝ, Function.Injective t ∧ ∀ j, t j ∈ Set.Icc (0:ℝ) 1 ∧
      dist (loop id (a (t j))) (loop WindingFlip.flip (b (t j))) = 25 := by
  obtain ⟨t,inj,h⟩ := antipodes a b ca cb a0 b0 a1 b1
  exact ⟨t,inj,fun j => ⟨(h j).1,le_antisymm (diameter _ _)
    ((h j).2.symm.le.trans (component _ _ 1))⟩⟩

end
end DeepThought.ContinuousFlip
