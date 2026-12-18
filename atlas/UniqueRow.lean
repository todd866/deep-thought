import DiffuseRows

namespace DeepThought.UniqueRow
open DeepThought.DiffuseRows

variable {n : ℕ}
local notation "I" => Fin (n+2)
local notation "Mat" => Matrix (Fin (n+2)) (Fin (n+2)) ℝ

theorem freeze (A B : Mat) (i : I) (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ r s, 0 ≤ A r s) (mass : ∀ r, ∑ s, A r s ≤ 1)
    (cap : ∀ s, A i s ≤ 1/2) (same : A i = B i)
    (big : 1/4 < σ*A.det)
    (rule : ∀ r, A r ≠ B r → ∃ k, 1/2 < A r k ∧ B r = Pi.single k 1) :
    1/4 < σ*B.det := by
  suffices ∀ S : Finset I, (∀ r, r ∉ S → A r = B r) → 1/4 < σ*B.det by
    exact this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing A with
  | empty =>
    intro h
    have eq : A = B := by ext r s; rw [h r (by simp)]
    rwa [← eq]
  | @insert r S hr ih =>
    intro h
    by_cases eq : A r = B r
    · apply ih A pos mass cap same big rule
      intro t ht
      by_cases e : t = r
      · exact e.symm ▸ eq
      exact h t (by simp [e, ht])
    have ne : i ≠ r := by rintro rfl; contradiction
    obtain ⟨k,hk,ek⟩ := rule r eq
    have up := straighten n A pos mass i r k ne cap hk σ sign big
    rw [← ek] at up
    apply ih (A.updateRow r (B r)) _ _ _ _ up
    · intro t ht
      by_cases e : t = r
      · subst t; simp at ht
      rw [Matrix.updateRow_ne e] at ht ⊢
      exact rule t ht
    · intro t ht
      by_cases e : t = r
      · subst t; simp
      rw [Matrix.updateRow_ne e]
      exact h t (by simp [e,ht])
    · intro t s
      by_cases e : t = r
      · subst t; rw [Matrix.updateRow_self, ek]; by_cases l : s = k <;> simp [l]
      rw [Matrix.updateRow_ne e]
      exact pos t s
    · intro t
      by_cases e : t = r
      · subst t; simp [ek, Pi.single_apply]
      simpa only [Matrix.updateRow_ne e] using mass t
    · simpa only [Matrix.updateRow_ne ne] using cap
    · rwa [Matrix.updateRow_ne ne]


theorem displace (D : Mat) (r k i j : I) (hne : r ≠ k)
    (old : D k = Pi.single j 1) (missing : ∀ s, s ≠ r → D s i = 0)
    (v : I → ℝ) :
    ((D.updateRow r (Pi.single j 1)).updateRow k v).det =
      -v i * (D.updateRow r (Pi.single i 1)).det := by
  let W := D.updateRow r (Pi.single j 1)
  let U := D.updateRow r (Pi.single i 1)
  let e : I → ℝ := Pi.single i 1
  have swap : W.updateRow k e = U.submatrix (Equiv.swap r k) id := by
    ext s t
    by_cases h : s = r
    · subst s; simp [W,U,hne, Ne.symm hne, old]
    by_cases h' : s = k
    · subst s; simp [U,e]
    simp [W,U,h,h',Equiv.swap_apply_of_ne_of_ne h h']
  have det : (W.updateRow k e).det = -U.det := by
    rw [swap, Matrix.det_permute, Equiv.Perm.sign_swap hne]
    simp
  have zero : (W.updateRow k (v - v i • e)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro s
    by_cases h : s = k
    · subst s; simp [e]
    rw [Matrix.updateRow_ne h]
    by_cases l : s = r
    · subst s; simpa [W,← old] using missing k (Ne.symm hne)
    simp [W,l,missing s l]
  have eq : (W.updateRow k v).det =
      v i * (W.updateRow k e).det + (W.updateRow k (v - v i • e)).det := by
    rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add,
        show v i • e + (v - v i • e) = v by abel]
  change (W.updateRow k v).det = -v i * U.det
  rw [eq,det,zero]; ring

theorem conflict (A D : Mat) (r k i j : I) (hne : r ≠ k)
    (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ s t, 0 ≤ A s t) (mass : ∀ s, ∑ t, A s t ≤ 1)
    (pure : ∀ s, s ≠ r → ∃ l, 1/2 < A s l ∧ D s = Pi.single l 1)
    (old : D k = Pi.single j 1) (maj : 1/2 < A k j)
    (good : 0 < σ*(D.updateRow r (Pi.single i 1)).det)
    (bad : 1/4 < σ*(A.updateRow r (Pi.single j 1)).det) : False := by
  have missing (s) (hs : s ≠ r) : D s i = 0 := by
    obtain ⟨l,_,hl⟩ := pure s hs
    by_cases h : i = l
    · subst l
      have z : (D.updateRow r (Pi.single i 1)).det = 0 :=
        Matrix.det_zero_of_row_eq hs (by rw [Matrix.updateRow_ne hs, Matrix.updateRow_self, hl])
      rw [z,mul_zero] at good
      exact False.elim (lt_irrefl _ good)
    rw [hl,Pi.single_eq_of_ne h]
  let e : I → ℝ := Pi.single j 1
  let v := A k - A k j • e
  have vb (s) : 0 ≤ v s ∧ v s ≤ A k s ∧ v s ≤ 1/2 := by
    by_cases h : s = j
    · subst s; simp [v,e,pos]
    have pair : A k s ≤ ∑ l ∈ Finset.univ.erase j, A k l :=
      Finset.single_le_sum (f := A k) (fun l _ => pos k l)
        (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)] at pair
    simp [v,e,h]
    exact ⟨pos k s, by linarith [mass k]⟩
  let W := A.updateRow r e
  let M := W.updateRow k v
  have eq : M.det = W.det := by
    have z : (W.updateRow k e).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by rw [Matrix.updateRow_ne hne, Matrix.updateRow_self]; simp [W])
    have h : W.det = A k j * (W.updateRow k e).det + M.det := by
      unfold M
      rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add,
        show A k j • e + v = W k by simp [v,W,Ne.symm hne], Matrix.updateRow_eq_self]
    linarith [show A k j * (W.updateRow k e).det = 0 by rw [z,mul_zero]]
  have high : 1/4 < σ*((D.updateRow r e).updateRow k v).det := by
    apply freeze M _ k σ sign
    · intro s t
      by_cases h : s = k
      · subst s; simpa [M] using (vb t).1
      by_cases l : s = r
      · subst s; by_cases u : t = j <;> simp [M,W,h,e,u]
      simpa [M,W,h,l] using pos s t
    · intro s
      by_cases h : s = k
      · subst s; simp only [M,Matrix.updateRow_self]
        exact (Finset.sum_le_sum (fun t _ => (vb t).2.1)).trans (mass k)
      by_cases l : s = r
      · subst s; simp [M,W,h,e,Pi.single_apply]
      simpa [M,W,h,l] using mass s
    · intro t; simpa [M] using (vb t).2.2
    · simp [M]
    · rw [eq]; exact bad
    · intro s diff
      by_cases h : s = k
      · subst s; simp [M] at diff
      by_cases l : s = r
      · subst s; simp [M,W,h] at diff
      simpa [M,W,h,l] using pure s l
  unfold e at high
  rw [displace D r k i j hne old missing v] at high
  nlinarith [mul_nonneg (vb i).1 good.le]

theorem winner (A D : Mat) (r i j : I) (hne : i ≠ j)
    (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ s t, 0 ≤ A s t) (mass : ∀ s, ∑ t, A s t ≤ 1)
    (pure : ∀ s, s ≠ r → ∃ l, 1/2 < A s l ∧ D s = Pi.single l 1)
    (good : 0 < σ*(D.updateRow r (Pi.single i 1)).det)
    (bad : 1/4 < σ*(A.updateRow r (Pi.single j 1)).det) : False := by
  have z : (D.updateRow r (Pi.single i 1)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro k
    by_cases h : k = r
    · subst k; simp [Ne.symm hne]
    obtain ⟨l,maj,old⟩ := pure k h
    by_cases eq : j = l
    · subst l
      exact False.elim (conflict A D r k i j (Ne.symm h) σ sign pos mass pure old maj good bad)
    rw [Matrix.updateRow_ne h, old, Pi.single_eq_of_ne eq]
  rw [z,mul_zero] at good
  exact lt_irrefl _ good

theorem uniqueReplacement (A : Mat) (r i j : I) (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ s t, 0 ≤ A s t) (mass : ∀ s, ∑ t, A s t ≤ 1)
    (hi : 1/4 < σ*(A.updateRow r (Pi.single i 1)).det)
    (hj : 1/4 < σ*(A.updateRow r (Pi.single j 1)).det) : i = j := by
  by_contra ne
  let e (l : I) : I → ℝ := Pi.single l 1
  let mid := (1/2:ℝ) • (e i + e j)
  let B := A.updateRow r mid
  have cap (s) : B r s ≤ 1/2 := by
    by_cases h : s = i
    · subst s; simp [B,mid,e,ne]
    by_cases g : s = j
    · subst s; simp [B,mid,e,h]
    simp [B,mid,e,h,g]
  have bp (s t) : 0 ≤ B s t := by
    by_cases h : s = r
    · subst s; simp [B,mid,e,Pi.single_apply]; split_ifs <;> norm_num
    simpa [B,h] using pos s t
  have bm (s) : ∑ t, B s t ≤ 1 := by
    by_cases h : s = r
    · subst s
      simp [B,mid,e,Pi.single_apply, Finset.sum_add_distrib]
      norm_num
    simpa [B,h] using mass s
  have big : 1/4 < σ*B.det := by
    unfold B mid e
    rw [Matrix.det_updateRow_smul,Matrix.det_updateRow_add]
    linarith
  have habs : 1/4 < |B.det| := by
    have h := le_abs_self (σ*B.det)
    rw [abs_mul,sign,one_mul] at h
    exact big.trans_le h
  have ex (s : I) : ∃ l, s ≠ r → 1/2 < A s l := by
    by_cases h : s = r
    · exact ⟨i,fun hn => False.elim (hn h)⟩
    obtain ⟨l,hl,_⟩ := forcedMajority n B bp bm r s (Ne.symm h) cap habs
    exact ⟨l,fun _ => by simpa [B,h] using hl⟩
  choose f hf using ex
  let D : Mat := (Matrix.of (fun s => e (f s))).updateRow r mid
  have pure (s) (h : s ≠ r) : ∃ l, 1/2 < A s l ∧ D s = Pi.single l 1 := by
    exact ⟨f s,hf s h,by unfold D; rw [Matrix.updateRow_ne h]; rfl⟩
  have large : 1/4 < σ*D.det := by
    apply freeze B D r σ sign bp bm cap (by simp [D,B]) big
    intro s diff
    by_cases h : s = r
    · subst s; simp [B,D] at diff
    simpa [B,h] using pure s h
  have eq : D = D.updateRow r mid := by simp [D]
  have expand : D.det = (1/2:ℝ)*((D.updateRow r (e i)).det + (D.updateRow r (e j)).det) := by
    rw [← Matrix.det_updateRow_add, ← Matrix.det_updateRow_smul]
    exact congrArg Matrix.det eq
  by_cases h : 0 < σ*(D.updateRow r (e i)).det
  · exact winner A D r i j ne σ sign pos mass pure h hj
  · have h' : 0 < σ*(D.updateRow r (e j)).det := by rw [expand] at large; linarith
    exact winner A D r j i (Ne.symm ne) σ sign pos mass pure h' hi

theorem existsUniqueReplacement (A : Mat) (r : I) (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ s t, 0 ≤ A s t) (mass : ∀ s, ∑ t, A s t ≤ 1)
    (big : 1/4 < σ*A.det) :
    ∃! i, 1/4 < σ*(A.updateRow r (Pi.single i 1)).det := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => (A.updateRow r x).det
    map_add' := fun x y => Matrix.det_updateRow_add A r x y
    map_smul' := fun c x => Matrix.det_updateRow_smul A r c x }
  let e (i : I) : I → ℝ := Pi.single i 1
  have split : A r = ∑ i, A r i • e i := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  have eq : σ*A.det = ∑ i, A r i * (σ*L (e i)) := by
    calc
      _ = σ * L (A r) := by simp [L]
      _ = _ := by
        conv_lhs => rw [split, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul]
        ring
  have ex : ∃ i, 1/4 < σ*L (e i) := by
    by_contra! low
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (low i) (pos r i))
    rw [← eq, ← Finset.sum_mul] at h
    linarith [mass r]
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => uniqueReplacement A r j i σ sign pos mass hj hi⟩
/-- One replacement works on an entire connected family, including a loop. -/
theorem connectedChoice {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (A : X → Mat) (cont : Continuous A) (x₀ : X) (r : I)
    (σ : ℝ) (sign : |σ| = 1)
    (pos : ∀ x s t, 0 ≤ A x s t) (mass : ∀ x s, ∑ t, A x s t ≤ 1)
    (big : ∀ x, 1/4 < σ*(A x).det) :
    ∃! i, ∀ x, 1/4 < σ*((A x).updateRow r (Pi.single i 1)).det := by
  have ex (x : X) := (existsUniqueReplacement (A x) r σ sign (pos x) (mass x) (big x)).exists
  choose f hf using ex
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : Continuous (fun y => σ*((A y).updateRow r (Pi.single (f x) 1)).det) :=
      continuous_const.mul (cont.matrix_updateRow r continuous_const).matrix_det
    have near := (isOpen_lt continuous_const h).mem_nhds (show
      x ∈ {y | (1:ℝ)/4 < σ*((A y).updateRow r (Pi.single (f x) 1)).det} from hf x)
    exact Filter.eventually_of_mem near fun y hy =>
      uniqueReplacement (A y) r _ _ σ sign (pos y) (mass y) (hf y) hy
  refine ⟨f x₀, ?_, fun j hj =>
    uniqueReplacement (A x₀) r j _ σ sign (pos x₀) (mass x₀) (hj x₀) (hf x₀)⟩
  intro x
  rw [lc.apply_eq_of_preconnectedSpace x₀ x]
  exact hf x

end DeepThought.UniqueRow
