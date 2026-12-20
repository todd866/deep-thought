import ManySigns
noncomputable section
namespace DeepThought.PeakSensor
open ManySigns
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
variable {m b : ℕ} {f : ℕ → ℝ} {r s : ℝ}

def peak (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _,0 => 1
  | m,b+1 => max (peak f (m+1) b) (f m * peak f m b)

theorem base (f : ℕ → ℝ) (m b : ℕ) : 1 ≤ peak f m b := by
  induction b generalizing m with
  | zero => exact le_rfl
  | succ b ih => rw [peak]; exact le_max_of_le_left (ih _)

inductive Can {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (f : ℕ → ℝ) : ℕ → ℕ → (I → A → ℝ) → Prop
  | stop {m b : ℕ} (p : A → ℝ) (lo : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1) :
      Can f m b (fun _ => p)
  | move {m b : ℕ} {P : I → A → ℝ} (a : Can f (m+1) b P) : Can f m (b+1) P
  | read {m b : ℕ} (r : ℝ) (l : 1 < r) (h : r ≤ f m) (k : I → I → A → ℝ)
      (a : ∀ y, Can f m b (k y)) :
      Can f m (b+1) (fun i x => ∑ y, channel r i y * k y i x)

def Good (s : ℝ) (p : I → ℝ) :=
  ∀ i, 0 ≤ p i ∧ (∀ j, p j ≤ s*p i) ∧ ∑ j, p j ≤ den I s * p i

theorem enlarge {p : I → ℝ} (a : Good r p) (e : r ≤ s) : Good s p := by
  intro i
  obtain ⟨l,h,u⟩ := a i
  exact ⟨l,fun j => (h j).trans (mul_le_mul_of_nonneg_right e l),
    u.trans (mul_le_mul_of_nonneg_right (by unfold den; linarith) l)⟩

theorem product {p : I → ℝ} (a : Good s p) (l : 1 < r) (u : 1 ≤ s) (y : I) :
    Good (r*s) (fun i => channel r i y * p i) := by
  intro i
  obtain ⟨nn,ub,sm⟩ := a i
  have d := pos I l
  have lo (j : I) : 1/den I r ≤ channel r j y := by
    unfold channel
    apply div_le_div_of_nonneg_right _ d.le
    split <;> linarith
  have low : p i / den I r ≤ channel r i y*p i := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using lo i) nn
  have b : 0 < r := by linarith
  have c : 0 < s := by linarith
  refine ⟨le_trans (div_nonneg nn d.le) low,?_,?_⟩
  · intro j
    have h : channel r j y ≤ r / den I r := by
      unfold channel
      apply div_le_div_of_nonneg_right _ d.le
      split <;> linarith
    calc
      _ ≤ channel r j y * (s*p i) :=
        mul_le_mul_of_nonneg_left (ub j) ((by positivity : 0 ≤ 1/den I r).trans (lo j))
      _ ≤ (r/den I r)*(s*p i) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (r*s)*(p i/den I r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  · have eq (j : I) : channel r j y = channel r y j := by simp [channel,eq_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left low (pos I (by nlinarith : 1 < r*s)).le)
    simp_rw [eq]
    rw [expand,← mul_div_assoc,div_le_div_iff_of_pos_right d]
    unfold den at sm ⊢
    linarith [mul_le_mul_of_nonneg_left (ub y) (show 0 ≤ r-1 by linarith)]

theorem control {P : I → A → ℝ} (a : Can f m b P) :
    (∀ i, ∑ x, P i x = 1) ∧ ∀ x, Good (peak f m b) (fun i => P i x) := by
  induction a with
  | @stop m b p l h =>
    refine ⟨fun _ => h,fun x => enlarge (r:=1) ?_ (base f m b)⟩
    intro i
    simp [l x,den]
  | @move m b P a ih =>
    rw [peak]
    exact ⟨ih.1,fun x => enlarge (ih.2 x) (le_max_left _ _)⟩
  | @read m b r l h k a ih =>
    constructor
    · intro i
      rw [Finset.sum_comm]
      have one (y) := (ih y).1 i
      simp_rw [← Finset.mul_sum,one,mul_one]
      exact normed l i
    · intro x
      have t (y : I) : Good (peak f m (b+1)) (fun i => channel r i y * k y i x) := by
        apply enlarge (product ((ih y).2 x) l (base f m b) y)
        rw [peak]
        exact le_max_of_le_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans (base f m b)))
      intro i
      refine ⟨Finset.sum_nonneg fun y _ => (t y i).1,fun j => ?_,?_⟩
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => (t y i).2.1 j
      · rw [Finset.sum_comm,Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => (t y i).2.2

theorem sharp (v : ∀ i, 1 < f i) (m b : ℕ) (i j : I) (ne : i ≠ j) :
    ∃ P : I → Bool → ℝ, Can f m b P ∧ 0 < P j true ∧
      P i true = peak f m b * P j true := by
  induction b generalizing m with
  | zero =>
    refine ⟨fun _ x => if x then 1 else 0,Can.stop _ ?_ ?_,by norm_num,by simp [peak]⟩
    · intro x; split <;> norm_num
    · simp
  | succ b ih =>
    rw [peak]
    rcases le_total (f m * peak f m b) (peak f (m+1) b) with h|h
    · obtain ⟨P,a,l,e⟩ := ih (m+1)
      rw [max_eq_left h]
      exact ⟨P,.move a,l,e⟩
    · rw [max_eq_right h]
      obtain ⟨P,a,l,e⟩ := ih m
      let k := fun y => if y = i then P else fun (_ : I) (x : Bool) => if x then (0:ℝ) else 1
      have plan (y : I) : Can f m b (k y) := by
        unfold k
        split
        · exact a
        · exact Can.stop _ (by intro x; split <;> norm_num) (by simp)
      let Q := fun z x => ∑ y, channel (f m) z y * k y z x
      have eq (z : I) : Q z true = channel (f m) z i * P z true := by
        unfold Q
        rw [Finset.sum_eq_single i]
        · simp [k]
        · intro y _ neq; simp [k,neq]
        · simp
      refine ⟨Q,Can.read _ (v m) le_rfl k plan,?_,?_⟩
      · rw [eq]
        simp only [channel,if_neg ne.symm,add_zero]
        exact mul_pos (div_pos one_pos (pos I (v m))) l
      · rw [eq,eq,e]
        simp only [channel,ite_true,if_neg ne.symm]
        ring

def covers (I : Type) [Fintype I] [DecidableEq I] (f : ℕ → ℝ) (m b : ℕ) (s : ℝ) :=
  ∀ (A : Type) [Fintype A] (P : I → A → ℝ), Can f m b P → sim I s P

theorem exactCost (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (v : ∀ i, 1 < f i) (h : 1 < s) (m b : ℕ) :
    covers I f m b s ↔ peak f m b ≤ s := by
  constructor
  · intro c
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    obtain ⟨P,a,l,e⟩ := sharp v m b i j ne
    have u := ratios h (c Bool P a) j i true
    rw [e] at u
    exact le_of_mul_le_mul_right u l
  · intro u A inst P a
    obtain ⟨mass,g⟩ := control a
    exact (test h P mass).mpr fun i x => (enlarge (g x) u i).2.2

def block (f : ℕ → ℝ) (m b k : ℕ) := (f (m+k))^(b-k)

theorem blockBound (v : ∀ i, 1 < f i) (m b k : ℕ) (h : k ≤ b) :
    block f m b k ≤ peak f m b := by
  induction b generalizing m k with
  | zero => simp [block,peak]
  | succ b ih =>
    rw [peak]
    cases k with
    | zero =>
      apply le_max_of_le_right
      simpa [block,pow_succ'] using mul_le_mul_of_nonneg_left (ih m 0 (by omega)) (zero_le_one.trans (v m).le)
    | succ k =>
      apply le_max_of_le_left
      simpa [block,show m+(k+1) = m+1+k by omega] using ih (m+1) k (by omega)

theorem singleLevel (v : ∀ i, 1 < f i) (m b : ℕ) :
    IsGreatest {x | ∃ k ≤ b, block f m b k = x} (peak f m b) := by
  constructor
  · induction b generalizing m with
    | zero => exact ⟨0,le_rfl,by simp [block,peak]⟩
    | succ b ih =>
      rw [peak]
      rcases le_total (f m * peak f m b) (peak f (m+1) b) with h|h
      · rw [max_eq_left h]
        obtain ⟨k,l,e⟩ := ih (m+1)
        exact ⟨k+1,by omega,by simpa [block,show m+(k+1) = m+1+k by omega] using e⟩
      · rw [max_eq_right h]
        obtain ⟨k,l,e⟩ := ih m
        have q (j : ℕ) (a : j ≤ b+1) : block f m (b+1) j ≤ f m * peak f m b := by
          have t := blockBound v m (b+1) j a
          rwa [peak,max_eq_right h] at t
        rcases le_total (f m) (f (m+k)) with u|u
        · refine ⟨k,by omega,le_antisymm (q k (by omega)) ?_⟩
          rw [← e]
          unfold block
          rw [show b+1-k = b-k+1 by omega,pow_succ']
          exact mul_le_mul_of_nonneg_right u (pow_nonneg (zero_le_one.trans (v _).le) _)
        · refine ⟨0,by omega,le_antisymm (q 0 (by omega)) ?_⟩
          rw [← e]
          simp only [block,Nat.add_zero,Nat.sub_zero,pow_succ']
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (v _).le)
          exact (pow_le_pow_left₀ (zero_le_one.trans (v _).le) u _).trans
            (pow_le_pow_right₀ (v _).le (Nat.sub_le _ _))
  · rintro _ ⟨k,l,rfl⟩
    exact blockBound v m b k l

end DeepThought.PeakSensor
