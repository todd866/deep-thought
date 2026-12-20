import PhaseNerve

namespace DeepThought.PhaseAmplify
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (near works)
open DeepThought.PhaseNerve (Seven left right)
noncomputable section

variable {m : ℕ}
def group (i : Fin (7*m)) : Fin 7 :=
  ⟨i.val/m,(Nat.div_lt_iff_lt_mul (by have := i.isLt; by_contra! h; simp [Nat.eq_zero_of_le_zero h] at this)).mpr i.isLt⟩

def offset (m j : ℕ) : ℝ := (j:ℝ)/(4*m)
def layout (m : ℕ) (x : Seven) : Reports (7*m) :=
  fun i => ((x (group i):ℝ)+offset m (i.val%m))/100

def endsA : Seven := ![5,6,7,7,7,7,7]
def endsB : Seven := ![6,6,6,7,7,7,7]
def valid (x stop : Seven) :=
  (∀ i j, i < j → x i < x j) ∧ (∀ i, x i ≤ 12) ∧
  (∀ i, i.val < stop i ∧ stop i ≤ 7) ∧
  ∀ i j, x j < x i+9 ↔ j.val < stop i

theorem checked : valid left endsA ∧ valid right endsB := by unfold valid; decide

theorem index (i : Fin 7) (j : Fin m) :
    (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  simp [finProdFinEquiv,mul_comm,add_comm]

theorem locate (hm : 0 < m) (i : Fin 7) (j : Fin m) :
    group (finProdFinEquiv (i,j)) = i ∧ (finProdFinEquiv (i,j)).val%m = j.val := by
  rw [index]
  constructor
  · apply Fin.ext
    simp only [group,index]
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt j.isLt,zero_add]
  · simp [Nat.add_comm,Nat.mod_eq_of_lt j.isLt]

theorem small (hm : 0 < m) (i : Fin (7*m)) :
    0 ≤ offset m (i.val%m) ∧ offset m (i.val%m) < 1/4 := by
  unfold offset
  have h : ((i.val%m : ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt i.val hm
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem ordered (hm : 0 < m) {x stop : Seven} (v : valid x stop) :
    StrictMono (layout m x) := by
  intro i j l
  unfold layout
  apply div_lt_div_of_pos_right _ (by norm_num)
  have le : group i ≤ group j := Nat.div_le_div_right l.le
  rcases le.eq_or_lt with e|e
  · rw [e]
    apply add_lt_add_right
    unfold offset
    apply div_lt_div_of_pos_right _ (by positivity)
    have a := congrArg Fin.val e
    change i.val/m = j.val/m at a
    have p := Nat.mod_add_div i.val m
    have q := Nat.mod_add_div j.val m
    rw [a] at p
    exact_mod_cast (show i.val%m < j.val%m by omega)
  · have p : (x (group i):ℝ)+1 ≤ x (group j) := by exact_mod_cast v.1 _ _ e
    linarith [(small hm i).2,(small hm j).1]

theorem width (hm : 0 < m) {x stop : Seven} (v : valid x stop) (i : Fin (7*m)) :
    (near (layout m x) (17/400) i).card = stop (group i)*m-(i.val+1) := by
  have e : (near (layout m x) (17/400) i).image Fin.val =
      Finset.Ico (i.val+1) (stop (group i)*m) := by
    have close (j : Fin (7*m)) :
        layout m x j - layout m x i < 2*(17/400) ↔ j.val < stop (group i)*m := by
      rw [← Nat.div_lt_iff_lt_mul hm]
      change _ ↔ (group j).val < _
      rw [← v.2.2.2]
      unfold layout
      have a := small hm i
      have b := small hm j
      constructor
      · intro l
        by_contra! h
        have t : (x (group i):ℝ)+9 ≤ x (group j) := by exact_mod_cast h
        linarith
      · intro h
        have t : (x (group j):ℝ) ≤ x (group i)+8 := by
          exact_mod_cast (show x (group j) ≤ x (group i)+8 by omega)
        linarith
    ext k
    simp only [Finset.mem_image,near,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico]
    constructor
    · rintro ⟨j,⟨l,h⟩,rfl⟩
      exact ⟨l,(close j).mp h⟩
    · rintro ⟨l,h⟩
      have b := h.trans_le (Nat.mul_le_mul_right m (v.2.2.1 (group i)).2)
      exact ⟨⟨k,b⟩,⟨l,(close _).mpr h⟩,rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,e,Nat.card_Ico]

def volume (m : ℕ) (x : Seven) :=
  (∑ i, 2^(near (layout m x) (17/400) i).card)+1

theorem count (hm : 0 < m) {x stop : Seven} (v : valid x stop) :
    volume m x = (∑ i : Fin 7, (2^m)^(stop i-(i.val+1)) * (2^m-1))+1 := by
  unfold volume
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=7) (n:=m)),Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have g : (∑ j : Fin m, (2:ℕ)^j.val) = 2^m-1 := by
    rw [← Finset.sum_range (fun i => (2:ℕ)^i)]
    have a (k : ℕ) : (∑ j ∈ Finset.range k, (2:ℕ)^j)+1 = 2^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,pow_succ]; omega
    have := a m
    omega
  rw [← g,Finset.mul_sum,← Equiv.sum_comp (Fin.revPerm (n:=m))]
  apply Finset.sum_congr rfl
  intro j _
  rw [width hm v,(locate hm i _).1,index,← pow_mul,← pow_add]
  congr 1
  have a : stop i*m = (stop i-(i.val+1))*m + (i.val+1)*m := by
    rw [← add_mul,Nat.sub_add_cancel (v.2.2.1 i).1]
  rw [a,add_mul,one_mul]
  change _ + (i.val*m+m) - (i.val*m+(m-(j.val+1))+1) = _
  rw [Nat.mul_comm m (stop i-(i.val+1))]
  omega

theorem baseDistances {R : Type} [CommSemiring R] (f : ℝ → R) :
    (∑ i, ∑ j, f ((left i:ℝ)-left j)) =
      ∑ i, ∑ j, f ((right i:ℝ)-right j) := by
  norm_num [Fin.sum_univ_succ,left,right]
  ring

theorem histogram {R : Type} [CommSemiring R] (hm : 0 < m) (f : ℝ → R) :
    (∑ i, ∑ j, f (layout m left i-layout m left j)) =
      ∑ i, ∑ j, f (layout m right i-layout m right j) := by
  let g := fun x : ℝ => ∑ a : Fin m, ∑ b : Fin m,
    f ((x+offset m a.val-offset m b.val)/100)
  have rep (x : Seven) :
      (∑ i, ∑ j, f (layout m x i-layout m x j)) =
        ∑ i, ∑ j, g ((x i:ℝ)-x j) := by
    have a (i : Fin 7) (j : Fin m) :
        layout m x (finProdFinEquiv (i,j)) = ((x i:ℝ)+offset m j.val)/100 := by
      unfold layout
      rw [(locate hm i j).1,(locate hm i j).2]
    have t (F : Fin (7*m) → R) :
        (∑ i, F i) = ∑ i : Fin 7, ∑ j : Fin m, F (finProdFinEquiv (i,j)) := by
      rw [← Equiv.sum_comp (finProdFinEquiv (m:=7) (n:=m)),Fintype.sum_prod_type]
    rw [t]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [t (fun j => f (_ - layout m x j))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro w _
    rw [a,a]
    congr 1
    ring
  rw [rep,rep,baseDistances]

theorem formulas (hm : 0 < m) :
    volume m left + 2*(2^m)^4 = 3*(2^m)^5 ∧
    volume m right + (2^m)^3 = (2^m)^6+(2^m)^4 := by
  rw [count hm checked.1,count hm checked.2]
  have hp : 0 < (2:ℕ)^m := by positivity
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2^m = k+1 := ⟨2^m-1,by omega⟩
  rw [hk]
  norm_num [Fin.sum_univ_succ,endsA,endsB]
  constructor <;> ring

theorem bounds (hm : 2 ≤ m) :
    (2^(5*m+1) < volume m left ∧ volume m left ≤ 2^(5*m+2)) ∧
    (2^(6*m) < volume m right ∧ volume m right ≤ 2^(6*m+1)) := by
  obtain ⟨l,r⟩ := formulas (show 0 < m by omega)
  have h : 4 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have a : 2*(2^m)^4 < ((2:ℕ)^m) ^ (1:ℕ) * (2^m)^4 := by
    rw [pow_one]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have b : ((2:ℕ)^m)^3 < (2^m)^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have c : ((2:ℕ)^m)^4 < (2^m)^6 := Nat.pow_lt_pow_right (by omega) (by decide)
  rw [pow_one,← pow_succ',show (4:ℕ)+1 = 5 by rfl] at a
  rw [pow_add,pow_add,pow_add,Nat.mul_comm 5 m,Nat.mul_comm 6 m,pow_mul,pow_mul]
  norm_num
  omega

theorem cost (hm : 0 < m) {x stop : Seven} (v : valid x stop) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) (layout m x) (k:=k) E) ↔ volume m x ≤ 2^k := by
  have h (i : Fin (7*m)) : |layout m x i| ≤ 1/5 := by
    have a : (x (group i):ℝ) ≤ 12 := by exact_mod_cast v.2.1 (group i)
    have p : 0 ≤ (x (group i):ℝ) := by positivity
    unfold layout
    rw [abs_le]
    constructor <;> linarith [(small hm i).1,(small hm i).2]
  exact DeepThought.PhaseSpacing.bits h (ordered hm v).monotone (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

theorem price (hm : 2 ≤ m) (k : ℕ) :
    ((∃ E, works (1/5) (3/10) (17/400) (layout m left) (k:=k) E) ↔ 5*m+2 ≤ k) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (layout m right) (k:=k) E) ↔ 6*m+1 ≤ k) := by
  have p : 0 < m := by omega
  rw [cost p checked.1,cost p checked.2]
  have threshold (n v : ℕ) (a : 2^n < v) (b : v ≤ 2^(n+1)) : v ≤ 2^k ↔ n+1 ≤ k := by
    constructor
    · intro h
      by_contra! l
      exact (not_le.mpr a) (h.trans (Nat.pow_le_pow_right (by decide) (show k ≤ n by omega)))
    · intro h
      exact b.trans (Nat.pow_le_pow_right (by decide) h)
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := bounds hm
  exact ⟨threshold (5*m+1) _ a b,threshold (6*m) _ c e⟩

end
end DeepThought.PhaseAmplify
