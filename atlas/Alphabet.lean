import PathPop
namespace DeepThought.Alphabet
open Finset PathPop
open scoped Classical
noncomputable section
variable {n : ℕ} {A B Q α : Type} [Fintype A] [Fintype B] [Fintype Q]

theorem price {X : A → Fin (n+2) → α} {Y : B → Fin (n+2) → α}
    (h : Anonymous X Y) (i : Fin (n+2)) (r : Q → Fin (n+2) → α)
    (diff : Function.Injective (fun q => r q i))
    (gap : ∀ q, hits X (r q) ≠ hits Y (r q)) :
    Fintype.card Q * 2^n ≤ Fintype.card A := by
  let Z := Sum.elim X Y
  let T := (univ.erase i).powerset
  have chooseMask (p : Q × ↥T) : ∃ a, mask (r p.1) (Z a) = p.2.val := by
    obtain ⟨a,e⟩ := covers h _ (gap p.1) p.2.val
    exact ⟨a,by cases a <;> exact e⟩
  choose f hf using chooseMask
  have key (p : Q × ↥T) : Z (f p) i = r p.1 i := by
    have z : i ∉ mask (r p.1) (Z (f p)) := by
      rw [hf]
      exact fun u => notMem_erase i univ ((mem_powerset.mp p.2.property) u)
    simpa [mask] using z
  have inj : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ eq
    have k := key (a,s)
    rw [eq,key] at k
    have e : b = a := diff k
    subst b
    have w := hf (a,s)
    rw [eq] at w
    exact Prod.ext rfl (Subtype.ext (w.symm.trans (hf (a,t))))
  have c := Fintype.card_le_of_injective f inj
  obtain ⟨e,_⟩ := h i
  have t : Fintype.card ↥T = 2^(n+1) := by
    rw [Fintype.card_coe,card_powerset,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; rfl
  rw [Fintype.card_prod,t,Fintype.card_sum,← Fintype.card_congr e,pow_succ,← mul_assoc] at c
  omega

abbrev Sample (Q : Type) (n : ℕ) := Q × Bits n

def gate (σ : Equiv.Perm Q) (b : ZMod 2) (x : Bits n) : Equiv.Perm Q :=
  if b + ∑ i, x i = 0 then Equiv.refl Q else σ

def row (σ : Equiv.Perm Q) (b : ZMod 2) (p : Sample Q n) : Fin (n+2) → Q ⊕ ZMod 2 :=
  Fin.cons (.inl p.1) (Fin.cons (.inl (gate σ b p.2 p.1)) (fun i => .inr (p.2 i)))

def patch (σ : Equiv.Perm Q) : Equiv.Perm (Sample Q n) where
  toFun p := ((gate σ 1 p.2).symm (gate σ 0 p.2 p.1),p.2)
  invFun p := ((gate σ 0 p.2).symm (gate σ 1 p.2 p.1),p.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype Q] in
theorem omission (σ : Equiv.Perm Q) : Anonymous (row (n := n) σ 0) (row σ 1) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨patch σ,fun p j => ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases j using Fin.cases <;> simp [row,patch]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨Equiv.refl _,fun p j => ?_⟩
      cases j using Fin.cases with
      | zero => simp [row]
      | succ j => cases j using Fin.cases <;> simp [row]
    | succ i =>
      let u : Bits n := Pi.single i 1
      have su : ∑ j, u j = 1 := by simp [u,Pi.single_apply]
      refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.addRight u),fun p j => ?_⟩
      cases j using Fin.cases with
      | zero => simp [row]
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          have eq : gate σ 1 (p.2+u) = gate σ 0 p.2 := by
            unfold gate
            simp only [Pi.add_apply,sum_add_distrib,su]
            rw [add_comm (∑ j, p.2 j) 1,← add_assoc,show (1:ZMod 2)+1=0 by decide]
          simp [row,eq]
        | succ j =>
          intro h
          have ne : j ≠ i := fun e => h (by rw [e])
          simp [row,u,Pi.single_apply,ne]

omit [Fintype Q] in
theorem disjointRows (σ : Equiv.Perm Q) (free : ∀ a, σ a ≠ a)
    (x y : Sample Q n) : row σ 0 x ≠ row σ 1 y := by
  intro eq
  have a : x.1 = y.1 := by simpa [row] using congrFun eq 0
  have b : x.2 = y.2 := funext fun i => by simpa [row] using congrFun eq i.succ.succ
  have e := congrFun eq (Fin.succ 0)
  simp only [row,Fin.cons_succ,Fin.cons_zero,Sum.inl.injEq,a,b] at e
  have t : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases t (∑ j, y.2 j) with z|z
  · simp [gate,z,Ne.symm (free y.1)] at e
  · simp [gate,z,show (1:ZMod 2)+1=0 by decide,free] at e

theorem active (σ : Equiv.Perm Q) (free : ∀ a, σ a ≠ a) (x : Sample Q n) :
    hits (row σ 0) (row σ 0 x) ≠ hits (row (n := n) σ 1) (row σ 0 x) := by
  have a : 0 < hits (row σ 0) (row σ 0 x) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨x,mem_univ _,by simp⟩
  have b : hits (row (n := n) σ 1) (row σ 0 x) = 0 := by
    have e (y : Sample Q n) := Ne.symm (disjointRows σ free x y)
    simp [hits,e]
  omega

theorem sharp (q n : ℕ) :
    ∃ X Y : Sample (ZMod (q+2)) n → Fin (n+2) → ZMod (q+2) ⊕ ZMod 2,
      Anonymous X Y ∧ Fintype.card (Sample (ZMod (q+2)) n) = (q+2)*2^n ∧
      (∀ x y, X x ≠ Y y) ∧
      ∃ r : ZMod (q+2) → Fin (n+2) → ZMod (q+2) ⊕ ZMod 2,
        Function.Injective (fun a => r a 0) ∧ ∀ a, hits X (r a) ≠ hits Y (r a) := by
  have : Fact (1 < q+2) := ⟨by omega⟩
  let σ := Equiv.addRight (1 : ZMod (q+2))
  have free (a : ZMod (q+2)) : σ a ≠ a := by
    change a+1 ≠ a
    simp
  exact ⟨row σ 0,row σ 1,omission σ,by simp [Sample,ZMod.card],
    disjointRows σ free,fun a => row σ 0 (a,0),fun a b e => by simpa [row] using e,
    fun a => active σ free _⟩

def wave (k : ℕ) (t : ℝ) : PathPop.Circle := ↑(((k:ℝ)+1)*t)

theorem distinctWaves : Function.Injective wave := by
  intro k l e
  by_contra ne
  have b : (k:ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  let t : ℝ := (1/2)/((k:ℝ)-l)
  have a := sub_eq_zero.mpr (congrFun e t)
  unfold wave at a
  rw [← AddCircle.coe_sub,show ((k:ℝ)+1)*t - ((l:ℝ)+1)*t = 1/2 by
    rw [← sub_mul,add_sub_add_right_eq_sub]; unfold t; field_simp] at a
  have z := congrArg norm a
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)] at z
  norm_num at z

theorem oscillators (q n : ℕ) :
    ∃ X Y : Sample (ZMod (q+2)) n → Fin (n+2) → ℝ → PathPop.Circle,
      Anonymous X Y ∧ (∀ x y, X x ≠ Y y) ∧
      (∀ x i, ∃ k, X x i = wave k) ∧ (∀ y i, ∃ k, Y y i = wave k) ∧
      ∃ r : ZMod (q+2) → Fin (n+2) → ℝ → PathPop.Circle,
        Function.Injective (fun a => r a 0) ∧ ∀ a, hits X (r a) ≠ hits Y (r a) := by
  have : Fact (1 < q+2) := ⟨by omega⟩
  let σ := Equiv.addRight (1 : ZMod (q+2))
  have free (a : ZMod (q+2)) : σ a ≠ a := by change a+1 ≠ a; simp
  let emb := Fintype.equivFin (ZMod (q+2) ⊕ ZMod 2)
  let W := fun a => wave (emb a).val
  have inj : Function.Injective W := fun _ _ e => emb.injective (Fin.ext (distinctWaves e))
  let P := fun b (x : Sample (ZMod (q+2)) n) i => W (row σ b x i)
  have dis (x y) : P 0 x ≠ P 1 y :=
    fun e => disjointRows σ free x y (funext fun i => inj (congrFun e i))
  refine ⟨P 0,P 1,?_,dis,fun x i => ⟨_,rfl⟩,fun y i => ⟨_,rfl⟩,
    fun a => P 0 (a,0),?_,?_⟩
  · intro i
    obtain ⟨e,h⟩ := omission (n := n) σ i
    exact ⟨e,fun x j ne => congrArg W (h x j ne)⟩
  · intro a b e
    have u := inj e
    simpa [row] using u
  · intro a
    have z : 0 < hits (P 0) (P 0 (a,0)) := by
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨(a,0),mem_univ _,by simp⟩
    have k : hits (P 1) (P 0 (a,0)) = 0 := by
      have w (y) := Ne.symm (dis (a,0) y)
      simp [hits,w]
    exact fun eq => z.ne' (eq.trans k)

end
end DeepThought.Alphabet
