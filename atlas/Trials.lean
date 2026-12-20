import HighOrder
namespace DeepThought.Trials
open DeepThought.Selector DeepThought.Temporal DeepThought.HighOrder
noncomputable section
variable {n : ℕ}
abbrev Record (n : ℕ) := Output n × Output n

def start (n : ℕ) : State (n+1) := fun i => if i = 0 then 1 else 0
def amount (n c : ℕ) : ℤ := 625^n * floorWeight n c
def votes (c : ℕ) (F : Law n) (s : State n) (p : Record n) := mass c F s p.1 p.2

theorem positiveVotes (c : ℕ) (F : Law n) (s : State n) (p : Record n) :
    0 ≤ votes c F s p := by
  unfold votes mass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (HighOrder.positive _ _ _).le

theorem total (hn : 0 < n) (c : ℕ) (F : Law n) (s : State n) :
    ∑ p, votes c F s p = amount n c := by
  have m : ∑ z : Input n, mark z = 0 := by
    unfold mark
    rw [← Fintype.prod_sum (fun (_ : Fin n) (p : Cell) => g p)]
    have z : ∑ p : Cell, g p = 0 := by rw [Fintype.sum_prod_type]; decide
    simp [z,hn.ne']
  have all : ∑ x : Input n, ∑ z : Input n, W c x z = amount n c := by
    simp only [W,Finset.sum_add_distrib,← Finset.mul_sum,m,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have h : (Fintype.card (Input n) : ℤ) = 25^n := Coupling.count n
    rw [h,← mul_assoc,← mul_pow]
    rfl
  rw [← all]
  simp only [votes,actual]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (batch s x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

def delta (i : Fin (n+1)) (j : Tag) :=
  if i = 0 then score 1 j - score 0 j else score 0 j

theorem diff (y : Output (n+1)) :
    D (start n) y - D (fun _ => 0) y = ∏ i, delta i (y i) := by
  unfold D delta start
  simp [Fin.prod_univ_succ,sub_mul]

theorem firstSum (n : ℕ) : ∑ y, |D (start n) y| = 32^(n+1) := by
  simp only [D,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun i j => |score (start n i) j|)]
  have v (i : Fin (n+1)) : ∑ j, |score (start n i) j| = 32 := by
    unfold start
    split <;> decide
  simp [v]

theorem secondSum (n : ℕ) :
    ∑ y, |D (start n) y - D (fun _ => 0) y| = 4 * 32^n := by
  simp only [diff,Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (i : Fin (n+1)) j => |delta i j|)]
  have v (i : Fin (n+1)) : ∑ j, |delta i j| = if i = 0 then 4 else 32 := by
    by_cases h : i = 0
    · simp only [delta,h,ite_true]; decide
    · simp only [delta,h,ite_false]; decide
  simp [v,Fin.prod_univ_succ]

theorem distance (n c : ℕ) :
    8 * (∑ p, |votes c retain (start n) p - votes c erase (start n) p|) = 1024^(n+1) := by
  rw [Fintype.sum_prod_type]
  simp only [votes,law,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  change 8 * (∑ y, ∑ w, |D (start n) y| * |D (start n) w - D (fun _ => 0) w|) = _
  simp only [← Finset.mul_sum,secondSum,← Finset.sum_mul,firstSum]
  rw [show (1024:ℤ) = 32*32 by decide,mul_pow]
  ring

variable {X : Type} [Fintype X]
def iid (p : X → ℤ) : (t : ℕ) → Tape X t → ℤ
  | 0, _ => 1
  | t+1, (x,xs) => p x * iid p t xs

theorem splitSum (t : ℕ) (f : Tape X (t+1) → ℤ) :
    ∑ a, f a = ∑ x : X, ∑ xs : Tape X t, f (x,xs) := by
  let e : Tape X (t+1) ≃ X × Tape X t := Equiv.refl _
  exact (Fintype.sum_equiv e f (fun p => f (p.1,p.2)) (fun _ => rfl)).trans
    (Fintype.sum_prod_type _)

theorem iidTotal (p : X → ℤ) (t : ℕ) : ∑ xs, iid p t xs = (∑ x, p x)^t := by
  induction t with
  | zero =>
    let e : Tape X 0 ≃ Unit := Equiv.refl _
    exact (Fintype.sum_equiv e (iid p 0) (fun _ => (1:ℤ)) (fun _ => rfl)).trans (by simp)
  | succ t ih =>
    rw [splitSum]
    simp only [iid,← Finset.mul_sum,ih,← Finset.sum_mul,pow_succ']

omit [Fintype X] in
theorem iidPos (p : X → ℤ) (hp : ∀ x, 0 ≤ p x) (t : ℕ) (xs : Tape X t) :
    0 ≤ iid p t xs := by
  induction t with
  | zero => exact show (0:ℤ) ≤ 1 by decide
  | succ t ih =>
    change X × Tape X t at xs
    obtain ⟨x,xs⟩ := xs
    exact mul_nonneg (hp x) (ih xs)

def dist {Y : Type} [Fintype Y] (p q : Y → ℤ) := ∑ x, |p x - q x|

theorem tensor (p q : X → ℤ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (M : ℤ) (pos : 0 < M) (a : ∑ x, p x = M) (b : ∑ x, q x = M) (t : ℕ) :
    M * dist (iid p t) (iid q t) ≤ t * dist p q * M^t := by
  induction t with
  | zero =>
    have h : iid p 0 = iid q 0 := by funext; rfl
    simp [h,dist]
  | succ t ih =>
    have step : dist (iid p (t+1)) (iid q (t+1)) ≤
        dist p q * M^t + M * dist (iid p t) (iid q t) := by
      unfold dist
      rw [splitSum]
      calc
        _ ≤ ∑ x, ∑ xs, (|p x - q x| * iid p t xs +
            q x * |iid p t xs - iid q t xs|) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro xs _
          rw [iid,iid,show p x * iid p t xs - q x * iid q t xs =
            (p x - q x)*iid p t xs + q x*(iid p t xs - iid q t xs) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul,abs_mul,abs_of_nonneg (iidPos p hp t xs),abs_of_nonneg (hq x)]
        _ = _ := by
          simp only [Finset.sum_add_distrib,← Finset.mul_sum,iidTotal,a,← Finset.sum_mul,b]
    apply (mul_le_mul_of_nonneg_left step pos.le).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add_right ih (dist p q * M^t)) pos.le).trans
    push_cast
    exact le_of_eq (by ring)

/-- With equal priors, the optimal classifier chooses the heavier law
separately on every possible record. Its success is best / (2 M^t). -/
def best (p q : X → ℤ) (t : ℕ) :=
  ∑ xs, max (iid p t xs) (iid q t xs)

theorem necessary (p q : X → ℤ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (M : ℤ) (pos : 0 < M) (a : ∑ x, p x = M) (b : ∑ x, q x = M) (t : ℕ)
    (success : 3*M^t ≤ 2*best p q t) : M ≤ t * dist p q := by
  have exactCount : 2*best p q t = M^t + M^t + dist (iid p t) (iid q t) := by
    unfold best dist
    rw [Finset.mul_sum]
    have aux (x y : ℤ) : 2*max x y = x+y+|x-y| := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp only [aux,Finset.sum_add_distrib,iidTotal,a,b]
  have l : M^t ≤ dist (iid p t) (iid q t) := by omega
  apply le_of_mul_le_mul_right _ (pow_pos pos t)
  exact (mul_le_mul_of_nonneg_left l pos.le).trans (tensor p q hp hq M pos a b t)

theorem trials (n c t : ℕ)
    (success : 3*(amount (n+1) c)^t ≤
      2*best (votes c retain (start n)) (votes c erase (start n)) t) :
    8 * amount (n+1) c ≤ t * (1024:ℤ)^(n+1) := by
  have pos : 0 < amount (n+1) c := by unfold amount floorWeight; positivity
  have h := necessary _ _ (positiveVotes c retain (start n)) (positiveVotes c erase (start n))
    _ pos (total (by omega) _ _ _) (total (by omega) _ _ _) t success
  rw [← distance n c,← mul_assoc,mul_comm (t:ℤ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by decide)

theorem tenSites (t : ℕ)
    (success : 3*(amount 10 0)^t ≤
      2*best (votes 0 retain (start 9)) (votes 0 erase (start 9)) t) :
    63108872418 ≤ t := by
  have h := trials 9 0 t success
  norm_num [amount,floorWeight] at h
  omega

theorem targeted (n : ℕ) (y : Output (n+1)) :
    run retain 2 (start n) (experiment (start n) y) ≠
    run erase 2 (start n) (experiment (start n) y) := by
  intro h
  have e := (distinguish retain erase (start n) y).mp h
  have f := congrFun e 0
  change start n 0 = 0 at f
  simp [start] at f

end
end DeepThought.Trials
