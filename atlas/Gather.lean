import MessageCost
namespace DeepThought.Gather
open Finset MessageCost
open scoped Classical
noncomputable section
variable {ι α G : Type}

def Local (F : (ι → α) → ι → α) :=
  ∀ i, ∃ a b : ι, ∀ x y, x a = y a → x b = y b → F x i = F y i

inductive Layers : ℕ → ((ι → α) → ι → α) → Prop
  | zero : Layers 0 id
  | first {t F R} : Local R → Layers t F → Layers (t+1) (F ∘ R)

theorem cone {t : ℕ} {F : (ι → α) → ι → α} (h : Layers t F) (s : Finset ι) :
    ∃ u : Finset ι, u.card ≤ s.card * 2^t ∧
      ∀ x y, (∀ i ∈ u, x i = y i) → ∀ i ∈ s, F x i = F y i := by
  induction h with
  | zero => exact ⟨s,by simp,fun _ _ e => e⟩
  | @first t F R r _ ih =>
    obtain ⟨v,c,e⟩ := ih
    choose a b p using r
    refine ⟨v.image a ∪ v.image b,?_,?_⟩
    · have z := card_union_le (v.image a) (v.image b)
      have l : (v.image a).card ≤ v.card := card_image_le
      have m : (v.image b).card ≤ v.card := card_image_le
      rw [pow_succ,← mul_assoc]
      omega
    · intro x y eq
      apply e (R x) (R y)
      intro i hi
      exact p i x y (eq _ (mem_union_left _ (mem_image_of_mem _ hi)))
        (eq _ (mem_union_right _ (mem_image_of_mem _ hi)))

theorem ambiguity {A Q : Type} {d t : ℕ} {X : Q → A → Fin d → α}
    (h : Hidden X) {F : (Fin d → α) → Fin d → α} (l : Layers t F)
    (s : Finset (Fin d)) (small : s.card * 2^t < d) (m : Q) (a : A) (k : Q) :
    ∃ b, ∀ i ∈ s, F (X m a) i = F (X k b) i := by
  obtain ⟨u,c,e⟩ := cone l s
  have miss : ∃ j, j ∉ u := by
    by_contra! p
    have eq := eq_univ_of_forall p
    rw [eq,card_univ,Fintype.card_fin] at c
    omega
  obtain ⟨j,hj⟩ := miss
  obtain ⟨b,p⟩ := h.replace m a j k
  exact ⟨b,e _ _ fun i hi => p i (fun q => hj (q ▸ hi))⟩

variable [AddCommGroup G]

def feed (r : Finset ι) (f : ↥r ↪ ι) (x : ι → G) (i : ι) :=
  ∑ j : ↥r, if f j = i then x j.val else 0

theorem feedAt (r : Finset ι) (f : ↥r ↪ ι) (x : ι → G) (j : ↥r) :
    feed r f x (f j) = x j.val := by simp [feed,f.injective.eq_iff]

theorem feedOff (r : Finset ι) (f : ↥r ↪ ι) (x : ι → G) (i : ι)
    (h : ¬ ∃ j, f j = i) : feed r f x i = 0 := by
  push Not at h
  simp [feed,h]

theorem pairLayer (r : Finset ι) (f : ↥r ↪ ι) :
    Local (fun x : ι → G => x + feed r f x) := by
  intro i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    exact ⟨f j,j.val,fun x y a b => by simp [feedAt,a,b]⟩
  exact ⟨i,i,fun x y a _ => by simp [feedOff r f _ i h,a]⟩

def shear (r : Finset ι) (f : ↥r ↪ ι) (off : ∀ j, f j ∉ r) : Equiv.Perm (ι → G) where
  toFun x := x + feed r f x
  invFun x := x - feed r f x
  left_inv x := by
    have e : feed r f (x + feed r f x) = feed r f x := by
      funext i
      apply sum_congr rfl
      intro j _
      have z : feed r f x j.val = 0 := feedOff r f x _ (by
        rintro ⟨k,eq⟩; exact off k (eq.symm ▸ j.property))
      simp [z]
    change x + feed r f x - feed r f (x + feed r f x) = x
    rw [e,add_sub_cancel_right]
  right_inv x := by
    have e : feed r f (x - feed r f x) = feed r f x := by
      funext i
      apply sum_congr rfl
      intro j _
      have z : feed r f x j.val = 0 := feedOff r f x _ (by
        rintro ⟨k,eq⟩; exact off k (eq.symm ▸ j.property))
      simp [z]
    change x - feed r f x + feed r f (x - feed r f x) = x
    rw [e,sub_add_cancel]

theorem transfer (s : Finset ι) (r : Finset ι) (f : ↥r ↪ ι)
    (into : ∀ j, f j ∈ s) (x : ι → G) :
    ∑ i ∈ s, (x + feed r f x) i = (∑ i ∈ s, x i) + ∑ j ∈ r, x j := by
  simp only [Pi.add_apply,sum_add_distrib]
  congr 1
  unfold feed
  rw [sum_comm]
  simp [into,Finset.sum_attach]

inductive Paired : ℕ → Equiv.Perm (ι → G) → Prop
  | zero : Paired 0 (Equiv.refl _)
  | first {t} {F : Equiv.Perm (ι → G)} (r : Finset ι) (f : ↥r ↪ ι) (off : ∀ j, f j ∉ r) :
      Paired t F → Paired (t+1) ((shear r f off).trans F)

theorem localLayers {t : ℕ} {F : Equiv.Perm (ι → G)} (h : Paired t F) : Layers t F := by
  induction h with
  | zero => exact .zero
  | @first t F r f off _ ih =>
    exact Layers.first (F := ⇑F) (R := ⇑(shear r f off)) (pairLayer r f) ih

theorem gather (t k : ℕ) (s : Finset ι) (budget : s.card ≤ k*2^t) :
    ∃ (F : Equiv.Perm (ι → G)) (u : Finset ι), Paired t F ∧ u.card ≤ k ∧
      ∀ x, ∑ i ∈ u, F x i = ∑ i ∈ s, x i := by
  induction t generalizing s with
  | zero => exact ⟨Equiv.refl _,s,.zero,by simpa using budget,fun _ => rfl⟩
  | succ t ih =>
    rw [pow_succ,← mul_assoc] at budget
    obtain ⟨v,sub,c⟩ := exists_subset_card_eq (min_le_left s.card (k*2^t)) (s := s)
    let r := s \ v
    have le : Fintype.card ↥r ≤ Fintype.card ↥v := by
      rw [Fintype.card_coe,Fintype.card_coe,show r = s \ v from rfl,card_sdiff_of_subset sub,c]
      omega
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le le
    let f : ↥r ↪ ι := ⟨fun j => (a j).val,fun _ _ e => a.injective (Subtype.ext e)⟩
    have into (j) : f j ∈ v := (a j).property
    have off (j) : f j ∉ r := fun h => (mem_sdiff.mp h).2 (into j)
    obtain ⟨F,u,h,n,e⟩ := ih v (by omega)
    refine ⟨(shear r f off).trans F,u,.first r f off h,n,?_⟩
    intro x
    change ∑ i ∈ u, F (x + feed r f x) i = _
    rw [e,transfer v r f into,add_comm]
    exact sum_sdiff sub

theorem threshold [Fintype ι] [Nontrivial G] (t k : ℕ) :
    (∃ (F : Equiv.Perm (ι → G)) (u : Finset ι), Paired t F ∧ u.card ≤ k ∧
      ∀ x, ∑ i ∈ u, F x i = ∑ i, x i) ↔ Fintype.card ι ≤ k*2^t := by
  constructor
  · rintro ⟨F,u,h,n,e⟩
    obtain ⟨v,c,p⟩ := cone (localLayers h) u
    have all : v = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra miss
      obtain ⟨a,ha⟩ := exists_ne (0:G)
      have z := p (Pi.single i a) 0 (by
        intro j hj
        simp [show j ≠ i from fun q => miss (q ▸ hj)])
      have bad := sum_congr (s₁ := u) rfl z
      rw [e,e] at bad
      simp [Pi.single_apply,ha] at bad
    rw [all,card_univ] at c
    exact c.trans (Nat.mul_le_mul_right _ n)
  · intro h
    exact gather t k univ (by simpa using h)

theorem continuousPair [TopologicalSpace G] [IsTopologicalAddGroup G]
    {t : ℕ} {F : Equiv.Perm (ι → G)} (h : Paired t F) :
    Continuous F ∧ Continuous F.symm := by
  induction h with
  | zero => exact ⟨continuous_id,continuous_id⟩
  | @first t F r f off _ ih =>
    have c : Continuous (feed r f (G := G)) := by
      apply continuous_pi
      intro i
      unfold feed
      apply continuous_finsetSum
      intro j _
      by_cases e : f j = i
      · simpa [e] using (continuous_apply (A := fun _ : ι => G) j.val)
      · simp [e,continuous_const]
    exact ⟨ih.1.comp (continuous_id.add c),(continuous_id.sub c).comp ih.2⟩

variable {n : ℕ}
def encode (m : G) (x : Fin n → G) : Fin (n+1) → G := Fin.cons (m - ∑ i, x i) x

theorem reads (m : G) (x : Fin n → G) : ∑ i, encode m x i = m := by
  rw [Fin.sum_univ_succ]; simp [encode]

theorem concealed : Hidden (encode (G := G) (n := n)) := by
  constructor
  · intro m l x y h
    rw [← reads m x,h,reads]
  · intro m x i l
    cases i using Fin.cases with
    | zero =>
      refine ⟨x,fun j => ?_⟩
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp [encode]
    | succ i =>
      let u : Fin n → G := Pi.single i (l-m)
      have su : ∑ j, u j = l-m := by simp [u,Pi.single_apply]
      refine ⟨x+u,fun j => ?_⟩
      cases j using Fin.cases with
      | zero =>
        intro _
        simp only [encode,Fin.cons_zero,Pi.add_apply,sum_add_distrib,su]
        abel
      | succ j =>
        intro h
        have ne : j ≠ i := fun e => h (by rw [e])
        simp [encode,u,ne]

theorem readBudget [Nontrivial G] (n t k : ℕ) :
    (∃ (F : Equiv.Perm (Fin (n+1) → G)) (u : Finset (Fin (n+1))) (decode : (↥u → G) → G),
      Paired t F ∧ u.card ≤ k ∧ ∀ m x, decode (fun i => F (encode m x) i.val) = m)
    ↔ n+1 ≤ k*2^t := by
  constructor
  · rintro ⟨F,u,decode,h,c,e⟩
    by_contra! small
    obtain ⟨m,ne⟩ := exists_ne (0:G)
    obtain ⟨b,eq⟩ := ambiguity concealed (localLayers h) u
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ c) small) m 0 0
    apply ne
    exact (e m 0).symm.trans ((congrArg decode (funext fun i => eq i.val i.property)).trans (e 0 b))
  · intro cap
    obtain ⟨F,u,h,c,e⟩ := (threshold (ι := Fin (n+1)) (G := G) t k).mpr (by simpa)
    refine ⟨F,u,fun y => ∑ i, y i,h,c,fun m x => ?_⟩
    change ∑ i : ↥u, F (encode m x) i.val = m
    exact (Finset.sum_attach u (F (encode m x))).trans ((e _).trans (reads m x))

end
end DeepThought.Gather
