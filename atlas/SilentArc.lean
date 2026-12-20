import InnerBox
import TwinEdge
noncomputable section
namespace DeepThought.SilentArc
open CurvatureTable NormalBudget EconomicalEdge InnerBox
open TwinEdge (broad)
variable {n : ℕ} {p q : Fin n} {m : ℝ}

theorem rigid {a : Fin n → Vec n} {b : Word n → Vec n} {e : ℝ}
    (pe : 0 < e) (lt : 2*e < 1) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ e) :
    Function.Injective (readout a) := by
  intro v w eq
  ext k
  obtain ⟨z,hz⟩ := onto pe lt nb close (Pi.single k 1)
  rw [← InnerBox.eval z k hz v,← InnerBox.eval z k hz w,eq]

theorem formula (ne : p ≠ q) (m : ℝ) (i : Fin n) (v : Vec (n+1)) :
    dot (TwinEdge.weight m p q i) v =
    broad m (i=p ∨ i=q) * v 0 +
    (broad m (i=p) * v p.succ + broad m (i=q) * v q.succ +
     (if i=p ∨ i=q then 0 else v i.succ)) := by
  unfold dot
  rw [Fin.sum_univ_succ]
  congr 1
  let f := fun k : Fin n => TwinEdge.weight m p q i k.succ * v k.succ
  have expand (k : Fin n) : f k =
      (if k=p then f p else 0) + (if k=q then f q else 0) +
        (if k=i then (if i=p ∨ i=q then 0 else v i.succ) else 0) := by
    by_cases hp : k=p
    · subst k; by_cases e : p=i
      · subst i; simp [ne]
      · simp [ne,e]
    by_cases hq : k=q
    · subst k; by_cases e : q=i
      · subst i; simp [hp]
      · simp [hp,e]
    by_cases e : k=i
    · subst k; simp [f,TwinEdge.weight,hp,hq]
    · simp [f,TwinEdge.weight,hp,hq,e]
  change ∑ k, f k = _
  rw [Finset.sum_congr rfl (fun k _ => expand k)]
  simp [Finset.sum_add_distrib,f,TwinEdge.weight]

def arc (m : ℝ) (p q : Fin n) (t : ℝ) : Vec (n+1) :=
  Fin.cons ((1-t)/m) fun i =>
    if i=p ∨ i=q then t*(m-1)/m^2 else 1-t*(m-2)/m^2

def level (m : ℝ) (p q i : Fin n) := if i=p ∨ i=q then (m-1)/m else 1+1/m

theorem fixed (ne : p ≠ q) (big : 2 < m) (t : ℝ) (i : Fin n) :
    dot (TwinEdge.weight m p q i) (arc m p q t) = level m p q i := by
  have pos : 0 < m := by linarith
  rw [formula ne]
  by_cases hp : i=p
  · subst i; simp [broad,arc,level,ne]; field_simp; ring
  by_cases hq : i=q
  · subst i; simp [broad,arc,level,ne.symm]; field_simp; ring
  simp [broad,arc,level,hp,hq]; field_simp; ring

theorem feasible (big : 2 < m) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q : Fin n) (k : Fin (n+1)) : 0 ≤ arc m p q t k := by
  obtain ⟨l,h⟩ := ht
  have pos : 0 < m := by linarith
  cases k using Fin.cases with
  | zero => simpa [arc] using div_nonneg (sub_nonneg.mpr h) pos.le
  | succ i =>
    simp only [arc,Fin.cons_succ]
    split
    · exact div_nonneg (mul_nonneg l (by linarith)) (sq_nonneg _)
    · rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < m^2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m-2 by linarith)]

theorem distinct (big : 2 < m) (p q : Fin n) : Function.Injective (arc m p q) := by
  intro t s eq
  have h := congrFun eq 0
  simp only [arc,Fin.cons_zero] at h
  field_simp [show m ≠ 0 by linarith] at h
  linarith

theorem continuousArc (m : ℝ) (p q : Fin n) : Continuous (arc m p q) := by
  apply continuous_pi
  intro k
  cases k using Fin.cases with
  | zero => simp only [arc,Fin.cons_zero]; fun_prop
  | succ i =>
    simp only [arc,Fin.cons_succ]
    by_cases h : i=p ∨ i=q <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem oneProbe (ne : p ≠ q) (big : 2 < m) (v w : Vec (n+1))
    (out : ∀ i, dot (TwinEdge.weight m p q i) v = dot (TwinEdge.weight m p q i) w)
    (probe : v 0 = w 0) : v = w := by
  simp_rw [formula ne,probe,add_right_inj] at out
  have hp := out p
  have hq := out q
  simp [broad,ne] at hp
  simp [broad,ne.symm] at hq
  have dif : (m-2)*((v p.succ - w p.succ) - (v q.succ - w q.succ)) = 0 := by
    linarith
  have same := (mul_eq_zero.mp dif).resolve_left (by linarith)
  have zero : m*(v p.succ - w p.succ) = 0 := by linarith
  have vp := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by linarith))
  have vq : v q.succ = w q.succ := by linarith
  ext k
  cases k using Fin.cases with
  | zero => exact probe
  | succ i =>
    by_cases sp : i=p ∨ i=q
    · rcases sp with rfl|rfl <;> assumption
    · simpa [sp,vp,vq] using out i

theorem fibre (ne : p ≠ q) (big : 2 < m) (v : Vec (n+1)) :
    ((∀ k, 0 ≤ v k) ∧ (∀ i, dot (TwinEdge.weight m p q i) v = level m p q i)) ↔
    ∃ t ∈ Set.Icc (0:ℝ) 1, v = arc m p q t := by
  constructor
  · rintro ⟨nn,out⟩
    let t := 1-m*v 0
    have pos : 0 < m := by linarith
    have eq : v = arc m p q t := by
      apply oneProbe ne big
      · intro i; rw [out,fixed ne big]
      · simp only [arc,Fin.cons_zero,t]; field_simp; ring
    have l := nn p.succ
    rw [eq] at l
    simp [arc] at l
    have lower : 0 ≤ t := by
      by_contra! neg
      have z := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg (by linarith : 0 < m-1))
        (by positivity : 0 < m^2)
      exact z.not_ge l
    exact ⟨t,⟨lower,sub_le_self _ (mul_nonneg pos.le (nn 0))⟩,eq⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨feasible big ht p q,fixed ne big t⟩

theorem identical {r : ℕ} (a : Fin n → Vec r) (b : Word n → Vec r)
    (na : ∀ i k, 0 ≤ a i k) (nb : ∀ x k, 0 ≤ b x k) :
    ∃ f : Word n → Vec n, (∀ x i, 0 ≤ f x i) ∧
      ∀ x i, dot (Pi.single i 1) (f x) = dot (a i) (b x) := by
  refine ⟨fun x i => dot (a i) (b x),fun x i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (na i k) (nb x k),?_⟩
  intro x i
  simp [dot,Pi.single_apply]

theorem start (m : ℝ) (p q : Fin n) :
    TwinEdge.act m p q (fun _ => false) = arc m p q 0 := by
  ext k
  cases k using Fin.cases <;> simp [TwinEdge.act,arc,target]

def states (m : ℝ) (p q : Fin n) : Set (Vec (n+1)) :=
  {v | (∀ k, 0 ≤ v k) ∧ ∀ i, dot (TwinEdge.weight m p q i) v = level m p q i}

theorem interval (ne : p ≠ q) (big : 2 < m) :
    Nonempty (Set.Icc (0:ℝ) 1 ≃ₜ states m p q) := by
  let f : Set.Icc (0:ℝ) 1 → states m p q := fun t =>
    ⟨arc m p q t,feasible big t.property p q, fixed ne big t⟩
  have cont : Continuous f :=
    ((continuousArc m p q).comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (distinct big p q (congrArg Subtype.val eq))
    · intro v
      obtain ⟨t,ht,eq⟩ := (fibre ne big v.val).mp v.property
      exact ⟨⟨t,ht⟩,Subtype.ext eq.symm⟩
  have ce : Continuous (Equiv.ofBijective f bij) := cont
  exact ⟨ce.homeoOfEquivCompactToT2⟩

end DeepThought.SilentArc
