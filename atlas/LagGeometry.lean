import LagStairs

namespace DeepThought.LagGeometry
open DeepThought.LagGrid DeepThought.LagSpectrum
noncomputable section

def possible (G : Set ℝ) (L ε : ℝ) (k : ℕ) (obs : ℝ → ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ L ∧ ∃ p s : List ℝ, p.length = k ∧
    (∀ y ∈ p, x ≤ y) ∧ (∀ y ∈ s, y ≤ x) ∧
    ∀ t ∈ G, |obs t - score t (p ++ x::s)| ≤ ε}

def unresolved (G : Set ℝ) (ε A B : ℝ) :=
  ∀ a ∈ G, ∀ b ∈ G, A < a → b < B → b-a ≤ 4*ε

theorem interior (G : Set ℝ) (L ε : ℝ) (k : ℕ) (obs : ℝ → ℝ) (x y : ℝ)
    (hx : x ∈ possible G L ε k obs) (hy : y ∈ possible G L ε k obs) :
    unresolved G ε x y := by
  obtain ⟨_,_,p,s,hk,hp,hs,h⟩ := hx
  obtain ⟨_,_,p',s',hk',hp',hs',h'⟩ := hy
  intro a ha b hb ax by'
  by_contra! gap
  have u := bracket p s x a b ε obs hp hs (h a ha) (h b hb) gap
  have v := bracket p' s' y a b ε obs hp' hs' (h' a ha) (h' b hb) gap
  rw [hk] at u
  rw [hk'] at v
  by_cases hh : high obs k a b
  · linarith [u.1 hh]
  · linarith [v.2 hh]

def center (S : Set ℝ) := (sInf S + sSup S)/2

theorem upper (G : Set ℝ) (L ε R : ℝ) (k : ℕ) (obs : ℝ → ℝ)
    (cover : ∀ A B : ℝ, 0 ≤ A → B ≤ L → unresolved G ε A B → B-A ≤ 2*R)
    (x : ℝ) (hx : x ∈ possible G L ε k obs) :
    |center (possible G L ε k obs) - x| ≤ R := by
  let S := possible G L ε k obs
  have ne : S.Nonempty := ⟨x,hx⟩
  have bl : BddBelow S := ⟨0,fun _ h => h.1⟩
  have bu : BddAbove S := ⟨L,fun _ h => h.2.1⟩
  have diam : sSup S ≤ sInf S + 2*R := by
    apply csSup_le ne
    intro y hy
    apply sub_le_iff_le_add.mp
    apply le_csInf ne
    intro z hz
    linarith [cover z y hz.1 hy.2.1 (interior G L ε k obs z y hz hy)]
  change |(sInf S + sSup S)/2 - x| ≤ R
  rw [abs_le]
  constructor <;> linarith [csInf_le bl hx,le_csSup bu hx]

def up (n : ℕ) (A u : ℝ) := List.replicate (n+1) u ++ List.replicate n A
def down (n : ℕ) (B v : ℝ) := List.replicate n B ++ List.replicate (n+1) v

lemma gap (n : ℕ) (A B c u v t : ℝ) (av : A ≤ v) (vu : v ≤ u) (ub : u ≤ B)
    (f : (n+1 : ℝ)*u = n*B+c) (g : (n+1 : ℝ)*v = n*A+c) :
    |score t (up n A u) - score t (down n B v)| ≤
      if A < t ∧ t < B then |c-t| else 0 := by
  simp only [score,up,down,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul,Nat.cast_succ]
  by_cases h : t ≤ A
  · rw [ite_eq_right (by simp [not_lt.mpr h])]
    rw [max_eq_left (by linarith : 0 ≤ u-t),max_eq_left (by linarith : 0 ≤ A-t),
      max_eq_left (by linarith : 0 ≤ B-t),max_eq_left (by linarith : 0 ≤ v-t),abs_le]
    constructor <;> linarith
  by_cases h' : B ≤ t
  · rw [ite_eq_right (by simp [not_lt.mpr h'])]
    rw [max_eq_right (by linarith : u-t ≤ 0),max_eq_right (by linarith : A-t ≤ 0),
      max_eq_right (by linarith : B-t ≤ 0),max_eq_right (by linarith : v-t ≤ 0)]
    simp
  rw [ite_eq_left ⟨lt_of_not_ge h,lt_of_not_ge h'⟩,
    max_eq_left (by linarith : 0 ≤ B-t),max_eq_right (by linarith : A-t ≤ 0)]
  rcases le_total t v with h1|h1
  · rw [max_eq_left (by linarith : 0 ≤ u-t),max_eq_left (by linarith : 0 ≤ v-t),abs_le]
    have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by linarith : 0 ≤ t-A)
    have i := mul_nonneg (by positivity : (0:ℝ) ≤ n+1) (sub_nonneg.mpr h1)
    constructor <;> linarith [le_abs_self (c-t),abs_nonneg (c-t)]
  rw [max_eq_right (by linarith : v-t ≤ 0)]
  rcases le_total t u with h2|h2
  · rw [max_eq_left (by linarith : 0 ≤ u-t)]
    apply le_of_eq
    congr 1
    linarith
  rw [max_eq_right (by linarith : u-t ≤ 0),abs_le]
  have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by linarith : 0 ≤ B-t)
  have i := mul_nonneg (by positivity : (0:ℝ) ≤ n+1) (sub_nonneg.mpr h2)
  constructor <;> linarith [neg_le_abs (c-t),abs_nonneg (c-t)]

lemma midpoint (G : Set ℝ) (ε A B : ℝ) (ab : A ≤ B) (h : unresolved G ε A B) :
    ∃ c : ℝ, A ≤ c ∧ c ≤ B ∧ ∀ t ∈ G, A < t → t < B → |c-t| ≤ 2*ε := by
  let S := G ∩ Set.Ioo A B
  by_cases ne : S.Nonempty
  · have bl : BddBelow S := ⟨A,fun _ h => h.2.1.le⟩
    have bu : BddAbove S := ⟨B,fun _ h => h.2.2.le⟩
    have a : A ≤ sInf S := le_csInf ne (fun _ hz => hz.2.1.le)
    have b : sSup S ≤ B := csSup_le ne (fun _ hz => hz.2.2.le)
    have d : sSup S ≤ sInf S + 4*ε := by
      apply csSup_le ne
      intro y hy
      apply sub_le_iff_le_add.mp
      apply le_csInf ne
      intro z hz
      linarith [h z hz.1 y hy.1 hz.2.1 hy.2.2]
    obtain ⟨z,hz⟩ := ne
    have e := (csInf_le bl hz).trans (le_csSup bu hz)
    refine ⟨(sInf S+sSup S)/2,by linarith,by linarith,?_⟩
    intro t ht ha hb
    have hm : t ∈ S := ⟨ht,ha,hb⟩
    rw [abs_le]
    constructor <;> linarith [csInf_le bl hm,le_csSup bu hm]
  · exact ⟨A,le_rfl,ab,fun t ht ha hb => (ne ⟨t,ht,ha,hb⟩).elim⟩

theorem lower (G : Set ℝ) (ε A B R : ℝ) (ab : A < B) (he : 0 ≤ ε)
    (h : unresolved G ε A B) (hr : 2*R < B-A)
    (decoder : ℕ → (ℝ → ℝ) → ℝ) :
    ∃ (n : ℕ) (u v : ℝ) (obs : ℝ → ℝ), A ≤ v ∧ v ≤ u ∧ u ≤ B ∧
      (∀ t ∈ G, |obs t - score t (up n A u)| ≤ ε ∧
                |obs t - score t (down n B v)| ≤ ε) ∧
      (R < |decoder n obs-u| ∨ R < |decoder n obs-v|) := by
  obtain ⟨c,ac,cb,hc⟩ := midpoint G ε A B ab.le h
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-A)/(B-A-2*R))
  have hn' := (div_lt_iff₀ (by linarith : 0 < B-A-2*R)).mp hn
  let u := ((n:ℝ)*B+c)/(n+1)
  let v := ((n:ℝ)*A+c)/(n+1)
  have f : (n+1 : ℝ)*u = n*B+c := by unfold u; field_simp
  have g : (n+1 : ℝ)*v = n*A+c := by unfold v; field_simp
  have hn1 : (0:ℝ) < n+1 := by positivity
  have av : A ≤ v := by apply (le_div_iff₀ hn1).mpr; linarith
  have ub : u ≤ B := by apply (div_le_iff₀ hn1).mpr; linarith
  have vu : v ≤ u := by
    apply le_of_mul_le_mul_left _ hn1
    linarith [mul_le_mul_of_nonneg_left ab.le (Nat.cast_nonneg (α := ℝ) n)]
  have far : 2*R < u-v := by
    apply lt_of_mul_lt_mul_left _ hn1.le
    linarith
  let obs := fun t => (score t (up n A u)+score t (down n B v))/2
  refine ⟨n,u,v,obs,av,vu,ub,?_,?_⟩
  · intro t ht
    have q := gap n A B c u v t av vu ub f g
    have r : |score t (up n A u)-score t (down n B v)| ≤ 2*ε := by
      refine q.trans ?_
      split
      · rename_i hs
        exact hc t ht hs.1 hs.2
      · linarith
    obtain ⟨a,b⟩ := abs_le.mp r
    unfold obs
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rcases le_total (decoder n obs) ((u+v)/2) with e|e
    · exact Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    · exact Or.inr (lt_of_lt_of_le (by linarith) (le_abs_self _))

theorem twoProbes (a b L ε : ℝ) (ab : 4*ε < b-a)
    (A B : ℝ) (ha : 0 ≤ A) (hb : B ≤ L) (h : unresolved {0,a,b,L} ε A B) :
    B-A ≤ max b (L-a) := by
  by_cases hx : A < a
  · have hy : B ≤ b := by
      by_contra! e
      exact (not_le.mpr ab) (h a (by simp) b (by simp) hx e)
    linarith [le_max_left b (L-a)]
  · linarith [le_max_right b (L-a)]

theorem sideGaps (a b L ε : ℝ) (he : 0 ≤ ε) (ha : 0 ≤ a) (hb : b ≤ L) :
    unresolved {0,a,b,L} ε 0 b ∧ unresolved {0,a,b,L} ε a L := by
  constructor <;> intro x hx y hy h1 h2 <;> simp at hx hy <;>
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> linarith

theorem collapse (a b L ε : ℝ) (he : 0 ≤ ε) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (h : b-a ≤ 4*ε) : unresolved {0,a,b,L} ε 0 L := by
  intro x hx y hy h1 h2
  simp at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> linarith

end
end DeepThought.LagGeometry
