import ProbePrefix
noncomputable section
namespace DeepThought.ProbeBias
open Finset ProbeThree ProbeWidth ProbeCarry ProbeRank ProbeFrequency ProbePrefix
variable {S : Finset ℕ} {n : ℕ}

-- Conditional probability of true for each prefix of continuing signs.
abbrev Law := List Bool → Set.Icc (0:ℝ) 1
def child (μ : Law) (b : Bool) : Law := fun path => μ (b :: path)
def fair : Law := fun _ => ⟨1/2,by norm_num⟩

def mean (L : Plan → ℕ) : (n : ℕ) → ProbeThree.Tree (n+2) → Law → ℝ
  | 0, p, _ => L p
  | n+1, .ask _ next, μ =>
      (μ []).val * mean L n (next true) (child μ true) +
      (1-(μ []).val) * mean L n (next false) (child μ false)

theorem uniform (p : ProbeThree.Tree (n+2)) (L : Plan → ℕ) :
    2^n * mean L n p fair = charge ∅ L 0 n p := by
  induction n with
  | zero => simp [mean,charge]
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [mean,charge,← ih,← ih,pow_succ]
      change 2^n*2*((1/2)*mean L n (next true) fair + (1-1/2)*mean L n (next false) fair) = _
      ring

-- At a full node either ordering of its two subproblems can be realised.
theorem orient {A B : Finset ℕ} {p q : ProbeThree.Tree n}
    (full : S.card = A.card+49) (same : B.card = A.card)
    (a : A ⊆ S) (b : B ⊆ S) (cov : S ⊆ A ∪ B)
    (hp : Works noise p A) (hq : Works noise q B) :
    ∃ w, Works noise (.ask w (fun bit => if bit then p else q)) S := by
  have x : (S \ B).card ≤ 49 := by rw [card_sdiff_of_subset b]; omega
  have y : (S \ A).card ≤ 49 := by rw [card_sdiff_of_subset a]; omega
  have eq : S = A ∪ B := Subset.antisymm cov (union_subset a b)
  have l : S \ B ∪ (A ∩ B) = A := by rw [eq]; ext; simp
  have r : S \ A ∪ (A ∩ B) = B := by rw [eq]; ext; simp; tauto
  have u : S \ B ∪ (S \ A ∪ (A ∩ B)) = S := by rw [r,union_comm,union_sdiff_of_subset b]
  refine ⟨compareBlocks (S \ B) (S \ A),?_⟩
  have t := stage (R := A ∩ B) x y (p := p) (q := q) (by rw [l]; exact hp) (by rw [r]; exact hq)
  rw [u] at t
  exact t

theorem adapt (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (Q : Finset Plan) (z : miss Q n p = 0)
    (L : Plan → ℕ) (μ : Law) :
    ∃ q : ProbeThree.Tree (n+2), Works noise q S ∧ miss Q n q = 0 ∧
      mean L n q μ ≤ mean L n p fair := by
  induction n generalizing S μ with
  | zero => exact ⟨p,h,z,le_rfl⟩
  | succ n ih =>
    cases p with
    | ask w next =>
      obtain ⟨T,ok,cov⟩ := splitFull h full
      rw [miss] at z
      have recH (bit side : Bool) :=
        ih _ (ok bit).2.2 (ok bit).2.1 (by cases bit <;> omega) (child μ side)
      let cost (b : Bool) := mean L n (next b) fair
      have chooseOrder (i j : Bool) (swap : i ≠ j)
          (better : (μ []).val * cost i + (1-(μ []).val)*cost j ≤
            mean L (n+1) (.ask w next) fair) :
          ∃ q : ProbeThree.Tree (n+1+2), Works noise q S ∧ miss Q (n+1) q = 0 ∧
            mean L (n+1) q μ ≤ mean L (n+1) (.ask w next) fair := by
        obtain ⟨p,hp,zp,cp⟩ := recH i true
        obtain ⟨q,hq,zq,cq⟩ := recH j false
        have c : S ⊆ T i ∪ T j := by
          cases i <;> cases j <;> first | contradiction | exact cov | rw [union_comm]; exact cov
        obtain ⟨v,hv⟩ := orient (by rw [(ok i).2.1]; omega : S.card = (T i).card+49)
          ((ok j).2.1.trans (ok i).2.1.symm) (ok i).1 (ok j).1 c hp hq
        refine ⟨_,hv,by simp [miss,zp,zq],?_⟩
        rw [mean]
        exact le_trans (add_le_add (mul_le_mul_of_nonneg_left cp (μ []).property.1)
          (mul_le_mul_of_nonneg_left cq (sub_nonneg.mpr (μ []).property.2))) better
      have eq : mean L (n+1) (.ask w next) fair = (cost true + cost false)/2 := by
        rw [mean]
        change 1/2*cost true + (1-1/2)*cost false = _
        ring
      by_cases b : (μ []).val * cost true + (1-(μ []).val)*cost false ≤
          mean L (n+1) (.ask w next) fair
      · exact chooseOrder true false (by decide) b
      · exact chooseOrder false true (by decide) (by linarith)


def target (n : ℕ) : ℝ := (2^(n+1)-2)/2^n

def Achieves (S : Finset ℕ) (n : ℕ) (μ : Law) (r : ℝ) :=
  ∃ (p : ProbeThree.Tree (n+2)) (Q : Finset Plan) (code : Plan → List Bool),
    Works noise p S ∧ miss Q n p = 0 ∧ Free Q code ∧
      mean (fun a => (code a).length) n p μ ≤ r

theorem minimax (full : S.card = 60+49*n) (r : ℝ) :
    (∀ μ, Achieves S n μ r) ↔ target n ≤ r := by
  constructor
  · intro all
    obtain ⟨p,Q,code,h,z,f,b⟩ := all fair
    have c := converse p h full Q z code f
    rw [← uniform] at c
    rw [target,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^n)]
  · intro b μ
    obtain ⟨p,Q,code,h,z,f,e⟩ := attained full
    obtain ⟨q,hq,zq,c⟩ := adapt p h full Q z (fun a => (code a).length) μ
    refine ⟨q,Q,code,hq,zq,f,c.trans ?_⟩
    rw [← uniform] at e
    rw [target,div_le_iff₀ (by positivity)] at b
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
    linarith


-- Any history can be assigned probability one by an adversarial law.
theorem truncate (p : ProbeThree.Tree (n+2)) (Q : Finset Plan) (L : Plan → ℕ)
    (m : ℕ) (z : miss Q n p = 0) (b : ∀ μ, mean L n p μ ≤ (m:ℝ)) :
    miss (Q.filter (fun a => L a ≤ m)) n p = 0 := by
  induction n with
  | zero =>
    have u : L p ≤ m := by exact_mod_cast (show (L p:ℝ) ≤ m from b fair)
    simp [miss,u] at z ⊢
    exact z
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [miss] at z ⊢
      have e (bit : Bool) (ν : Law) : mean L n (next bit) ν ≤ (m:ℝ) := by
        let μ : Law := fun xs => match xs with
          | [] => if bit then ⟨1,by norm_num⟩ else ⟨0,by norm_num⟩
          | _ :: tail => ν tail
        have u := b μ
        rw [mean,show child μ true = ν from rfl,show child μ false = ν from rfl] at u
        cases bit <;> simpa [μ] using u
      rw [ih _ (by omega) (e true),ih _ (by omega) (e false)]

theorem constantMean (p : ProbeThree.Tree (n+2)) (m : ℕ) (μ : Law) :
    mean (fun _ => m) n p μ = m := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    cases p with
    | ask w next => rw [mean,ih,ih]; ring

def Universal (S : Finset ℕ) (n m : ℕ) :=
  ∃ (p : ProbeThree.Tree (n+2)) (Q : Finset Plan) (code : Plan → List Bool),
    Works noise p S ∧ miss Q n p = 0 ∧ Free Q code ∧
      ∀ μ, mean (fun a => (code a).length) n p μ ≤ (m:ℝ)

theorem unknown (full : S.card = 60+49*n) (m : ℕ) :
    Universal S n m ↔ n+1 ≤ 2^m := by
  classical
  constructor
  · rintro ⟨p,Q,code,h,z,f,b⟩
    let A := Q.filter (fun a => (code a).length ≤ m)
    have u : miss A n p = 0 := truncate p Q _ m z b
    have e := (exactStates full A).mp ⟨_,p,h,covered A p u⟩
    rw [Fintype.card_coe] at e
    apply e.trans
    have t : (A.card:ℝ) * (1/(2:ℝ)^m) ≤ 1 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ (kraft A code (fun a ha b hb => f a (mem_filter.mp ha).1 b (mem_filter.mp hb).1))
      apply sum_le_sum
      intro a ha
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (mem_filter.mp ha).2)
    rw [mul_one_div,div_le_iff₀ (by positivity),one_mul] at t
    exact_mod_cast t
  · intro room
    obtain ⟨menu,p,h,u⟩ := (exactBits full m).mpr room
    let Q := univ.image menu
    let pick := Function.invFun menu
    have right (a : Plan) (ha : a ∈ Q) : menu (pick a) = a := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact Function.invFun_eq ⟨i,rfl⟩
    have included (d : ℕ) (q : ProbeThree.Tree (d+2)) (v : Uses menu d q) : miss Q d q = 0 := by
      induction d with
      | zero =>
        obtain ⟨a,rfl⟩ := v
        simp [miss,Q]
      | succ d ih =>
        cases q with
        | ask w next => rw [miss,ih _ (v true),ih _ (v false)]
    let c := fun a => List.ofFn (pick a)
    refine ⟨p,Q,c,h,included n p u,?_,?_⟩
    · intro a ha b hb s e
      have l := congrArg List.length e
      simp [c] at l
      subst s
      rw [List.append_nil] at e
      have eq : pick a = pick b := List.ofFn_injective e
      exact (right a ha).symm.trans ((congrArg menu eq).trans (right b hb))
    · intro μ
      simp only [c,List.length_ofFn]
      exact (constantMean p m μ).le

end DeepThought.ProbeBias
