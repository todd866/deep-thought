import InnerBox
import TwinEdge
noncomputable section
namespace DeepThought.AdaptiveMajority
open CurvatureTable NormalBudget EconomicalEdge InnerBox DominantChannels
variable {n m : ℕ} {a : Fin n → Vec n} {b : Word n → Vec n} {e : ℝ}

def Fails (a : Fin n → Vec n) (S : Finset (Fin n)) (i : Fin n) :=
  i ∈ S ∧ ∀ k, 2 * a i k ≤ ∑ j ∈ S, a j k

theorem saturated {S : Finset (Fin n)} {i : Fin n} (bad : Fails a S i)
    (eq : (S.card : ℝ) * e = 1) (v : Vec n) (nv : ∀ k, 0 ≤ v k)
    (out : readout a v = spike e i) (k : Fin n) (pk : 0 < v k) :
    (∑ j ∈ S, a j k) = 2 * a i k := by
  have val (j) : dot (a j) v = spike e i j := congrFun out j
  have z : ∑ l, ((∑ j ∈ S, a j l) - 2 * a i l) * v l = 0 := by
    simp_rw [sub_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_comm,← Finset.mul_sum]
    change (∑ j ∈ S, dot (a j) v) - 2 * dot (a i) v = 0
    simp_rw [val]
    simp [spike,Finset.sum_add_distrib,bad.1,eq]
    ring
  have t := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun l _ => mul_nonneg (sub_nonneg.mpr (bad.2 l)) (nv l))).mp z k (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right pk.ne')

theorem limits {S : Finset (Fin n)} {i r : Fin n} (bad : Fails a S i)
    (eq : (S.card : ℝ) * e = 1) (v : Vec n) (nv : ∀ k, 0 ≤ v k)
    (out : readout a v = spike e i) (k : Fin n) (pk : 0 < v k)
    (na : ∀ j l, 0 ≤ a j l) (hr : r ∈ S) (ne : r ≠ i) : a r k ≤ a i k := by
  have le : ∑ j ∈ ({r,i} : Finset (Fin n)), a j k ≤ ∑ j ∈ S, a j k :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl; exact hr; exact bad.1) (fun j _ _ => na j k)
  rw [saturated bad eq v nv out k pk] at le
  simp [ne] at le
  linarith

theorem one {S T : Finset (Fin n)} {i j : Fin n}
    (size : m+1 = n) (big : 3 < m) (sz : S.card = m) (tz : T.card = m)
    (na : ∀ i k, 0 ≤ a i k) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ 1 / m)
    (p : Fails a S i) (q : Fails a T j) : i = j := by
  by_contra ne
  have gt : (3:ℝ) < m := by exact_mod_cast big
  let ε : ℝ := 1 / m
  have pos : 0 < ε := by unfold ε; positivity
  have eq : (m:ℝ)*ε = 1 := by unfold ε; field_simp
  have lt : 3*ε < 1 := by nlinarith
  have sm : 2*ε < 1 := by linarith
  obtain ⟨g,right,nn,base⟩ := liftBox pos sm nb close
  obtain ⟨r,hr,ht,ri,rj⟩ : ∃ r, r ∈ S ∧ r ∈ T ∧ r ≠ i ∧ r ≠ j := by
    by_contra! no
    have sub : S ∩ T ⊆ ({i,j} : Finset (Fin n)) := by
      intro l hl
      obtain ⟨s,t⟩ := Finset.mem_inter.mp hl
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (no l s t)
    have c := Finset.card_le_card sub
    simp [ne] at c
    have h := Finset.card_union_add_card_inter S T
    have w := Finset.card_le_univ (S ∪ T)
    rw [Fintype.card_fin] at w
    omega
  have bound (k) : a r k ≤ a i k + a j k := by
    have h := overlap sm g nn base ne k
    rcases lt_or_ge 0 (g (spike ε i) k) with l|l
    · exact (limits p (by rw [sz]; exact eq) _ (nn _ (inSpike sm i)) (right _) k l na hr ri).trans
        (le_add_of_nonneg_right (na j k))
    · exact (limits q (by rw [tz]; exact eq) _ (nn _ (inSpike sm j)) (right _) k
        (by linarith) na ht rj).trans (le_add_of_nonneg_left (na i k))
  let v := g (spike ε r)
  have le : dot (a r) v ≤ dot (a i) v + dot (a j) v := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (bound k) (nn _ (inSpike sm r) k)
  have val (l) : dot (a l) v = spike ε r l := congrFun (right _) l
  rw [val,val,val] at le
  simp [spike,ri.symm,rj.symm] at le
  linarith

theorem recover (size : m+1 = n) (big : 3 < m)
    (na : ∀ i k, 0 ≤ a i k) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ 1 / m) :
    ∃ S : Finset (Fin n), S.card = m ∧ ∀ i : ↥S, ∃ k,
      Owns (fun j : ↥S => a j.val) i k := by
  have erase (l : Fin n) : (Finset.univ.erase l).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega
  by_contra! bad
  have chooseBad (S : Finset (Fin n)) (sz : S.card = m) : ∃ i, Fails a S i := by
    obtain ⟨i,hi⟩ := bad S sz
    refine ⟨i.val,i.property,fun k => ?_⟩
    have le := le_of_not_gt (hi k : ¬ (∑ j : ↥S, a j.val k) < 2 * a i.val k)
    rw [Finset.sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl)]
    exact le
  obtain ⟨i,hi⟩ := chooseBad _ (erase ⟨0,by omega⟩)
  obtain ⟨j,hj⟩ := chooseBad _ (erase i)
  exact (Finset.mem_erase.mp hj.1).1 (one size big (erase i) (erase _) na nb close hj hi)

def counts (n m : ℕ) : Set ℕ :=
  {r | ∃ (c : Fin n → Vec r) (f : Word n → Vec r),
    (∀ i k, 0 ≤ c i k) ∧ (∀ x k, 0 ≤ f x k) ∧
    (∀ i x, |target x i - dot (c i) (f x)| ≤ 1 / m) ∧
    ∀ S : Finset (Fin n), S.card = m →
      ∃ i : ↥S, ∀ k, ¬ Owns (fun j : ↥S => c j.val) i k}

theorem threshold (size : m+1 = n) (big : 3 < m) :
    IsLeast (counts n m) (n+1) := by
  have ne : (⟨0,by omega⟩ : Fin n) ≠ ⟨1,by omega⟩ := by simp
  obtain ⟨u,v,h,c,f,ok,_,nc,nf,price,close,bad⟩ :=
    TwinEdge.adaptive ne size (by omega)
  constructor
  · refine ⟨c,f,nc,nf,?_,bad⟩
    intro i x
    rw [← price]
    exact close i x
  · rintro r ⟨a,b,na,nb,err,fail⟩
    have gt : (3:ℝ) < m := by exact_mod_cast big
    have lt : (1:ℝ) / m < 1/2 := by
      rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < m) (by norm_num : (0:ℝ) < 2)]
      linarith
    have low := CorrectionFeatures.approximate ok (by omega) a b
      (fun i x => Finset.sum_nonneg fun k _ => mul_nonneg (na i k) (nb x k))
      (fun i x => by rw [price]; exact lt_of_le_of_lt (err i x) lt)
    by_contra! small
    have eq : r = n := by omega
    subst r
    obtain ⟨S,sz,all⟩ := recover size big na nb err
    obtain ⟨i,none⟩ := fail S sz
    obtain ⟨k,yes⟩ := all i
    exact none k yes

theorem fiveHundred : IsLeast (counts 500 499) 501 :=
  threshold (by decide) (by decide)

end DeepThought.AdaptiveMajority
