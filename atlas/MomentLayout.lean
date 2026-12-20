import MomentContrast
noncomputable section
namespace DeepThought.MomentLayout
open MomentContrast MomentPopulation Finset

def pref (p : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, p i
def cost (p : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, |pref p (i+1)|
def raw (p v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, p i*v i
def gentle (d : ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  ∀ i < n, |v i - v (i+1)| ≤ d

theorem codeRead (n : ℕ) (p v : ℕ → ℝ) (hp : ∀ i < n, |p i| = 1) :
    signal (N:=n) ⟨fun i => p i.val,fun i => hp _ i.isLt⟩ (fun i => v i.val) =
      raw p v n / n := by
  unfold signal avg MomentContrast.flip raw
  rw [← Fin.sum_univ_eq_sum_range (fun i => p i*v i)]

theorem parts (p v : ℕ → ℝ) (n : ℕ) :
    raw p v n = pref p n*v n + ∑ i ∈ range n, pref p (i+1)*(v i-v (i+1)) := by
  induction n with
  | zero => simp [raw,pref]
  | succ n ih =>
    rw [raw,sum_range_succ,← raw,ih,sum_range_succ (fun i => pref p (i+1)*(v i-v (i+1)))]
    rw [show pref p (n+1) = pref p n+p n by simp [pref,sum_range_succ]]
    ring

theorem upper {p v : ℕ → ℝ} {n : ℕ} {d : ℝ} (bal : pref p n = 0) (h : gentle d v n) :
    |raw p v n| ≤ cost p n*d := by
  rw [parts,bal,zero_mul,zero_add,cost,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (abs_nonneg _)

def worst (p : ℕ → ℝ) (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => worst p d i - if 0 ≤ pref p (i+1) then d else -d

theorem attained {p : ℕ → ℝ} {n : ℕ} {d : ℝ} (bal : pref p n = 0) (hd : 0 ≤ d) :
    gentle d (worst p d) n ∧ raw p (worst p d) n = cost p n*d := by
  constructor
  · intro i _
    rw [worst,sub_sub_cancel]
    split <;> simp [abs_of_nonneg hd]
  rw [parts,bal,zero_mul,zero_add,cost,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [worst,sub_sub_cancel]
  split
  · rename_i h; rw [abs_of_nonneg h]
  · rename_i h; rw [abs_of_neg (lt_of_not_ge h)]; ring

def paired (p : ℕ → ℝ) (m : ℕ) := ∀ i < m, p (2*i) + p (2*i+1) = 0

theorem optimal (p : ℕ → ℝ) (m : ℕ) (unit : ∀ i < 2*m, |p i| = 1) :
    (m:ℝ) ≤ cost p (2*m) ∧ (cost p (2*m) = m ↔ paired p m) ∧
      (paired p m → pref p (2*m) = 0) := by
  induction m with
  | zero => simp [paired,pref,cost]
  | succ m ih =>
    obtain ⟨lo,eq,z⟩ := ih (fun i hi => unit i (by omega))
    have a := unit (2*m) (by omega)
    have b := unit (2*m+1) (by omega)
    have u : pref p (2*m+1) = pref p (2*m)+p (2*m) := by rw [pref,sum_range_succ]; rfl
    have w : pref p (2*m+2) = pref p (2*m+1)+p (2*m+1) := by rw [pref,sum_range_succ]; rfl
    have c : cost p (2*(m+1)) = cost p (2*m)+|pref p (2*m+1)|+|pref p (2*m+2)| := by
      rw [show 2*(m+1) = 2*m+2 by omega,cost,sum_range_succ,sum_range_succ]; rfl
    have h : 1 ≤ |pref p (2*m+1)| + |pref p (2*m+2)| := by
      have r := abs_sub (pref p (2*m+2)) (pref p (2*m+1))
      rw [w,add_sub_cancel_left,b] at r
      rw [w]; linarith
    have splitPair : paired p (m+1) ↔ paired p m ∧ p (2*m)+p (2*m+1) = 0 := by
      constructor
      · intro g; exact ⟨fun i hi => g i (by omega),g m (by omega)⟩
      rintro ⟨g,r⟩ i hi
      by_cases v : i = m
      · exact v.symm ▸ r
      exact g i (by omega)
    rw [c,splitPair,show 2*(m+1) = 2*m+2 by omega]
    push_cast
    refine ⟨by linarith,⟨?_,?_⟩,?_⟩
    · intro v
      have g := eq.mp (by linarith)
      have j : |pref p (2*m+1)| = 1 := by rw [u,z g,zero_add,a]
      have k : pref p (2*m+2) = 0 := abs_eq_zero.mp (by linarith)
      exact ⟨g,by linarith [z g]⟩
    · rintro ⟨g,r⟩
      rw [w,u,z g,zero_add,a,r,abs_zero,eq.mpr g]; ring
    · rintro ⟨g,r⟩
      rw [w,u,z g,zero_add,r]

def Rejects (p : ℕ → ℝ) (n : ℕ) (d ε : ℝ) :=
  ∀ v, gentle d v n → |raw p v n| ≤ n*ε

theorem exactLimit (p : ℕ → ℝ) (n : ℕ) {d ε : ℝ} (hd : 0 ≤ d) :
    Rejects p n d ε ↔ pref p n = 0 ∧ cost p n*d ≤ n*ε := by
  constructor
  · intro h
    have z : pref p n = 0 := by
      by_contra ne
      let c := (n*ε+1)/pref p n
      have u := h (fun _ => c) (by intro; intro; simpa using hd)
      have e : raw p (fun _ => c) n = n*ε+1 := by
        rw [raw,← Finset.sum_mul,← pref]
        unfold c; field_simp
      rw [e] at u
      linarith [(abs_le.mp u).2]
    obtain ⟨v,e⟩ := attained z hd
    have b := h _ v
    rw [e] at b
    exact ⟨z,(abs_le.mp b).2⟩
  rintro ⟨z,r⟩ v hv
  exact (upper z hv).trans r

theorem half (p : ℕ → ℝ) (m : ℕ) (unit : ∀ i < 2*m, |p i| = 1)
    {d : ℝ} (hd : 0 < d) : Rejects p (2*m) d (d/2) ↔ paired p m := by
  obtain ⟨lo,eq,z⟩ := optimal p m unit
  rw [exactLimit p _ hd.le]
  push_cast
  constructor
  · rintro ⟨_,b⟩
    exact eq.mp (le_antisymm ((mul_le_mul_iff_left₀ hd).mp (by linarith)) lo)
  intro g
  exact ⟨z g,by rw [eq.mpr g]; linarith⟩

def block (i : ℕ) : ℝ := if i < 3 then 1 else -1

theorem blockSix {d ε : ℝ} (hd : 0 ≤ d) : Rejects block 6 d ε ↔ 3*d/2 ≤ ε := by
  rw [exactLimit _ _ hd]
  norm_num [cost,pref,block,Finset.sum_range_succ]
  constructor <;> intro <;> linarith

end DeepThought.MomentLayout
