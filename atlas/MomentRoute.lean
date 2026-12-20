import MomentAccess
noncomputable section
namespace DeepThought.MomentRoute
open AlignedTail EchoMoments MomentWidth MomentFreedom MomentAccess
abbrev Bank := ℕ → ℝ

def Depth (t : ℕ) (F : Bank → Bank) :=
  (∀ c, bounded c → bounded (F c)) ∧
  ∀ (c b : Bank) (j : ℕ), (∀ i ≤ j+t, c i = b i) → F c j = F b j

theorem chain {F G : Bank → Bank} {s t : ℕ} (hf : Depth s F) (hg : Depth t G) :
    Depth (s+t) (G ∘ F) := by
  refine ⟨fun c h => hg.1 _ (hf.1 c h),?_⟩
  intro a b j e
  exact hg.2 _ _ j (fun i hi => hf.2 _ _ i (fun k hk => e k (by omega)))

def step (k : ℕ) (c : Bank) (j : ℕ) := c (Equiv.swap k (k+1) j)

theorem adjacent (k : ℕ) : Depth 1 (step k) := by
  refine ⟨fun c h j => h _,fun c b j e => e _ ?_⟩
  by_cases h : j = k
  · simp [h]
  by_cases u : j = k+1
  · simp [u]; omega
  rw [Equiv.swap_apply_of_ne_of_ne h u]
  omega

theorem undo (k : ℕ) (c : Bank) : step k (step k c) = c := by
  funext j; simp [step]

def route : ℕ → Bank → Bank
  | 0 => id
  | k+1 => route k ∘ step k

def back : ℕ → Bank → Bank
  | 0 => id
  | k+1 => step k ∘ back k

theorem routing (k : ℕ) :
    Depth k (route k) ∧ Depth k (back k) ∧
    ∀ c, route k c 0 = c k ∧ back k (route k c) = c := by
  induction k with
  | zero =>
    have h : Depth 0 id := ⟨fun _ u => u,fun _ _ j e => e j le_rfl⟩
    exact ⟨h,h,fun c => ⟨rfl,rfl⟩⟩
  | succ k ih =>
    rw [route,back]
    refine ⟨by simpa [Nat.add_comm] using chain (adjacent k) ih.1,
      chain ih.2.1 (adjacent k),fun c => ?_⟩
    simp only [Function.comp_apply,(ih.2.2 (step k c)).1,(ih.2.2 (step k c)).2,undo]
    simp [step]

def Reads (k : ℕ) (F : Bank → Bank) (decode : ℝ → Prop) :=
  ∀ c, bounded c → |c k| = 1 → ∀ err : ℝ, |err| < 23/24 →
    (decode (moment (F c) 0 + err) ↔ 0 < c k)

theorem success (k : ℕ) : Reads k (route k) (fun y => 0 < y) := by
  intro c hc bit err he
  have h := noiseFloor ((routing k).1.1 _ hc)
  rw [((routing k).2.2 c).1,abs_le] at h
  rw [abs_lt] at he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with p|p <;>
    constructor <;> intro <;> linarith

theorem collide {t : ℕ} {F : Bank → Bank} (hf : Depth t F)
    {c b : Bank} (hc : bounded c) (hb : bounded b) (e : ∀ j ≤ t, c j = b j) :
    ∃ y : ℝ, |y - moment (F c) 0| ≤ 1/24 ∧ |y - moment (F b) 0| ≤ 1/24 := by
  have r := hf.2 c b 0 (by simpa using e)
  refine ⟨F c 0,?_,?_⟩
  · rw [abs_sub_comm]; exact noiseFloor (hf.1 _ hc)
  · rw [r,abs_sub_comm]; exact noiseFloor (hf.1 _ hb)

theorem optimal {k t : ℕ} {F : Bank → Bank} {decode : ℝ → Prop}
    (hf : Depth t F) (ok : Reads k F decode) : k ≤ t := by
  by_contra! lt
  let b : Bank := fun j => if j = k then -1 else 1
  have hb : bounded b := by intro j; unfold b; split <;> norm_num
  have ha : bounded (fun _ => 1) := by intro; norm_num
  obtain ⟨y,u,v⟩ := collide hf ha hb (by intro j hj; simp [b,show j ≠ k by omega])
  have a := ok _ ha (by norm_num) _ (lt_of_le_of_lt u (by norm_num))
  have d := ok _ hb (by simp [b]) _ (lt_of_le_of_lt v (by norm_num))
  simp [b] at a d
  exact (by norm_num : ¬ (1:ℝ) < 0) (d.mp a)

def pad (p : ℕ) (c : Bank) (j : ℕ) := if j < p then 0 else c (j-p)

theorem shifted (p m : ℕ) {c : Bank} (hc : bounded c) :
    moment (pad p c) m = x p ^ (m+1) * moment c m := by
  have h : HasSum (fun j => x j ^ (m+1) * c j) (moment c m) := by
    simpa [poly,elim] using MomentWidth.reduce hc 0 m
  have hp : bounded (pad p c) := by
    intro j; unfold pad; split
    · norm_num
    · apply hc
  have a : HasSum (fun j => x j ^ (m+1) * pad p c j) (moment (pad p c) m) := by
    simpa [poly,elim] using MomentWidth.reduce hp 0 m
  rw [← a.tsum_eq,← a.summable.sum_add_tsum_nat_add p,
    Finset.sum_eq_zero (fun i hi => by simp [pad,Finset.mem_range.mp hi]),zero_add,
    ← (h.mul_left (x p ^ (m+1))).tsum_eq]
  apply tsum_congr
  intro j
  simp [x,pad,pow_add,mul_pow]
  <;> ring

theorem freeZero (n : ℕ) : Free n (n+1) (fun _ => 0) := by
  have r : 0 < radius n := by
    unfold radius
    exact div_pos (div_pos (positive _) (by linarith [MomentCube.small n]))
      (Finset.prod_pos (fun j _ => by linarith [positive j]))
  apply (criterion n (n+1) (f:=fun _ => 0) (by intros; simpa using r.le)).mpr
  have z (k m : ℕ) : elim k (fun _ => 0) m = 0 := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih => simp [elim,ih]
  have h : H n (n+1) = MomentCube.D n := by
    rw [H,Finset.sum_range_succ]
    have u : ∑ j ∈ Finset.range n, W n j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [W,zeroAt n j (Finset.mem_range.mp hj),mul_zero])
    rw [u,zero_add]; rfl
  rw [z,abs_zero,h]
  linarith [MomentCube.diagonal n,MomentCube.mp n]

theorem hiddenDelay (n : ℕ) :
    ∀ t k : ℕ, t+(n+1) < k → ∀ F, Depth t F →
      ∃ a b : Bank, bounded a ∧ bounded b ∧
        (∀ i ≤ n, moment a i = 0 ∧ moment b i = 0) ∧ a k = 1 ∧ b k = -1 ∧
        ∃ y : ℝ, |y - moment (F a) 0| ≤ 1/24 ∧ |y - moment (F b) 0| ≤ 1/24 := by
  have free := freeZero n
  intro t k lt F hf
  have make (s : ℝ) (hs : |s| ≤ 1) :
      ∃ a : Bank, bounded a ∧ (∀ i ≤ n, moment a i = 0) ∧ a k = s ∧ ∀ j ≤ t, a j = 0 := by
    obtain ⟨c,hc,u,v⟩ := free (fun _ => s) (fun _ => hs)
    refine ⟨pad (t+1) c,?_,?_,?_,?_⟩
    · intro j; unfold pad; split
      · norm_num
      · apply hc
    · intro i hi; rw [shifted _ _ hc,u i hi,mul_zero]
    · rw [pad,if_neg (by omega),v _ (by omega)]
    · intro j hj; simp [pad,show j < t+1 by omega]
  obtain ⟨a,ha,ua,va,ea⟩ := make 1 (by norm_num)
  obtain ⟨b,hb,ub,vb,eb⟩ := make (-1) (by norm_num)
  exact ⟨a,b,ha,hb,fun i hi => ⟨ua i hi,ub i hi⟩,va,vb,
    collide hf ha hb (fun j hj => (ea j hj).trans (eb j hj).symm)⟩

end DeepThought.MomentRoute
