import HarmonicGrid
namespace DeepThought.HarmonicJitter
open HarmonicGrid Finset
noncomputable section
variable {N d s m : ℕ} {h : ℕ → ℕ} {ε : ℝ}

/-- A single source error per candidate, shared by every harmonic. -/
def Safe (h : ℕ → ℕ) (d s : ℕ) (ε : ℝ) (x : Fin N → C) :=
  ∀ (lost : Finset ℕ), lost.card ≤ s → ∀ i j, i ≠ j →
    ∀ u v : C, ‖u‖ ≤ ε → ‖v‖ ≤ ε →
    ∃ k ≤ d, k ∉ lost ∧ h k • (x i + u) ≠ h k • (x j + v)

theorem lift_small (hm : 0 < m) (y : C) :
    ∃ u : C, m • u = y ∧ (m:ℝ)*‖u‖ = ‖y‖ := by
  induction y using QuotientAddGroup.induction_on with
  | _ t =>
    have mp : 0 < (m:ℝ) := by exact_mod_cast hm
    have one : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    let r := t - (round t:ℝ)
    have eq : (↑r : C) = ↑t := by
      have z : (↑((round t):ℝ) : C) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨round t, by simp⟩
      unfold r
      rw [AddCircle.coe_sub,z,sub_zero]
    refine ⟨↑(r/m),?_,?_⟩
    · rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ mp.ne',eq]
    · have sm : |r/(m:ℝ)| ≤ |(1:ℝ)|/2 := by
        rw [abs_div,abs_one,abs_of_pos mp,div_le_iff₀ mp]
        unfold r
        linarith [abs_sub_round t]
      rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr sm,
        abs_div,abs_of_pos mp,mul_div_cancel₀ _ mp.ne',AddCircle.norm_eq,inv_one,one_mul,mul_one]

theorem aliasing (hm : 0 < m) (a b : C) :
    (∃ u v : C, ‖u‖ ≤ ε ∧ ‖v‖ ≤ ε ∧ m • (a+u) = m • (b+v)) ↔
      ‖m • a - m • b‖ ≤ 2*m*ε := by
  constructor
  · rintro ⟨u,v,hu,hv,e⟩
    rw [smul_add,smul_add] at e
    have eq : m • a - m • b = m • (v-u) := by
      rw [smul_sub]
      rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    rw [eq]
    have p : 0 ≤ (m:ℝ) := by positivity
    apply norm_nsmul_le.trans
    calc
      _ ≤ (m:ℝ)*(ε+ε) := mul_le_mul_of_nonneg_left ((norm_sub_le v u).trans (add_le_add hv hu)) p
      _ = _ := by ring
  · intro small
    obtain ⟨v,e,g⟩ := lift_small (m:=2*m) (by omega) (m • a - m • b)
    have hv : ‖v‖ ≤ ε := by
      push_cast at g
      exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*m)).mp (g.trans_le small)
    refine ⟨-v,v,by simpa using hv,hv,?_⟩
    rw [mul_smul,two_smul] at e
    rw [smul_add,smul_add,smul_neg]
    have z := (sub_eq_iff_eq_add.mp e.symm)
    rw [z]
    abel

theorem reduction (sd : s ≤ d) (chain : ∀ i j, i ≤ j → h i ∣ h j)
    (hp : 0 < h s) (x : Fin N → C) :
    Safe h d s ε x ↔ ∀ i j, i ≠ j → 2*(h s:ℝ)*ε < ‖h s • x i - h s • x j‖ := by
  constructor
  · intro safe i j ne
    by_contra! bad
    obtain ⟨u,v,hu,hv,e⟩ := (aliasing hp _ _).mpr bad
    obtain ⟨k,_,nk,diff⟩ := safe (range s) (by simp) i j ne u v hu hv
    obtain ⟨q,hq⟩ := chain s k (le_of_not_gt (fun lt => nk (mem_range.mpr lt)))
    exact diff (by rw [hq,mul_comm,mul_smul,mul_smul,e])
  · intro sep lost size i j ne u v hu hv
    have ns : ¬ range (s+1) ⊆ lost := by
      intro sub
      have := card_le_card sub
      rw [card_range] at this
      omega
    obtain ⟨k,hk,nk⟩ := not_subset.mp ns
    have le : k ≤ s := Nat.le_of_lt_succ (mem_range.mp hk)
    obtain ⟨q,hq⟩ := chain k s le
    refine ⟨k,le.trans sd,nk,fun e => (sep i j ne).not_ge ((aliasing hp _ _).mp
      ⟨u,v,hu,hv,?_⟩)⟩
    rw [hq,mul_comm,mul_smul,mul_smul,e]

variable {G : ℕ}
def code (G N : ℕ) (i : Fin N) : C := ↑((i.val:ℝ)/↑(G*N))

private theorem margin (hm : 0 < m) (le : m ≤ G) (i j : Fin N) (ne : i ≠ j) :
    (m:ℝ)/↑(G*N) ≤ ‖m • code G N i - m • code G N j‖ := by
  have forward (a b : Fin N) (lt : b < a) :
      (m:ℝ)/↑(G*N) ≤ ‖m • code G N a - m • code G N b‖ := by
    let k := a.val-b.val
    have kl : 1 ≤ k := by unfold k; omega
    have ku : k+1 ≤ N := by unfold k; omega
    have high : m*k + m ≤ G*N := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul le ku
    have low : m ≤ m*k := by simpa using Nat.mul_le_mul_left m kl
    have e : code G N a - code G N b = (↑((k:ℝ)/↑(G*N)) : C) := by
      unfold code k
      rw [← AddCircle.coe_sub,← sub_div,Nat.cast_sub (by omega)]
    have t := AddCircle.norm_div_natCast (p:=(1:ℝ)) (m:=m*k) (n:=G*N)
    rw [mul_one,one_mul,Nat.mod_eq_of_lt (by omega : m*k < G*N),Nat.cast_mul m k] at t
    rw [← smul_sub,e,← AddCircle.coe_nsmul,nsmul_eq_mul,← mul_div_assoc,t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show m ≤ min (m*k) (G*N-m*k) by omega)
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [norm_sub_rev]; exact forward j i lt
  · exact forward i j gt

private theorem regular_spaced (N : ℕ) : Spaced N (regular N) := by
  intro i j ne
  simpa [code,regular] using margin (m:=1) (G:=1) (by decide) le_rfl i j ne

theorem capacity (hn : 2 ≤ N) (sd : s ≤ d) (chain : ∀ i j, i ≤ j → h i ∣ h j)
    (hp : 0 < h s) :
    (∃ x : Fin N → C, Safe h d s ε x) ↔ 2*(h s:ℝ)*ε < 1/(N:ℝ) := by
  constructor
  · rintro ⟨x,hx⟩
    have sep := (reduction sd chain hp x).mp hx
    by_contra! bad
    let y (i) := h s • x i
    have sp : Spaced N y := fun i j ne => bad.trans (sep i j ne).le
    let i : Fin N := ⟨0,by omega⟩
    obtain ⟨j,e⟩ := predecessor hn sp (Fintype.card_fin _) i
    have np : (2:ℝ) ≤ N := by exact_mod_cast hn
    have pos : (0:ℝ) < N := by linarith
    have eq : ‖y i-y j‖ = 1/(N:ℝ) := by
      rw [e,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,abs_of_pos (by positivity)]
      rw [abs_one,abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) np
    have ne : i ≠ j := by
      intro ij
      rw [ij,sub_self,norm_zero] at eq
      exact (by positivity : (0:ℝ)<1/N).ne eq
    exact (bad.trans_lt (sep i j ne)).ne eq.symm
  · intro good
    choose x e _ using fun i => lift_small hp (regular N i)
    refine ⟨x,(reduction sd chain hp x).mpr ?_⟩
    intro i j ne
    rw [e,e]
    exact good.trans_le (regular_spaced N i j ne)

variable {J : Type}

theorem collision (S : Finset J) (f : J → ℕ) (x y : C) :
    (∀ j ∈ S, f j • x = f j • y) ↔ S.gcd f • x = S.gcd f • y := by
  have same (n : ℕ) : n • x = n • y ↔ addOrderOf (x-y) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,sub_eq_zero]
  simp only [same]
  exact ⟨fun a => dvd_gcd a,fun a j hj => a.trans (gcd_dvd hj)⟩

def Reliable (f : J → ℕ) (F : Finset (Finset J)) (ε : ℝ) (x : Fin N → C) :=
  ∀ S ∈ F, ∀ i j, i ≠ j → ∀ u v : C, ‖u‖ ≤ ε → ‖v‖ ≤ ε →
    ∃ k ∈ S, f k • (x i + u) ≠ f k • (x j + v)

theorem family (hn : 2 ≤ N) (f : J → ℕ) (F : Finset (Finset J))
    (pos : ∀ S ∈ F, 0 < S.gcd f) {T : Finset J} (mem : T ∈ F)
    (worst : ∀ S ∈ F, S.gcd f ≤ T.gcd f) :
    (∃ x : Fin N → C, Reliable f F ε x) ↔ 2*(↑(T.gcd f):ℝ)*ε < 1/(N:ℝ) := by
  classical
  let G := T.gcd f
  have gp : 0 < G := pos T mem
  constructor
  · rintro ⟨x,hx⟩
    apply (capacity (h:=fun _ => G) hn (le_refl 0) (fun _ _ _ => dvd_refl _) gp).mp
    refine ⟨x,fun lost size i j ne u v hu hv => ⟨0,le_rfl,?_,?_⟩⟩
    · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero size)]; simp
    · obtain ⟨k,hk,diff⟩ := hx T mem i j ne u v hu hv
      exact fun e => diff ((collision T f _ _).mpr e k hk)
  · intro good
    refine ⟨code G N,?_⟩
    intro S hs i j ne u v hu hv
    by_contra! no
    let m := S.gcd f
    have mp : 0 < m := pos S hs
    have bad := (aliasing mp _ _).mp ⟨u,v,hu,hv,(collision S f _ _).mp no⟩
    have bound := (margin mp (worst S hs) i j ne).trans bad
    have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    change 2*(G:ℝ)*ε < 1/(N:ℝ) at good
    have h : 2*(m:ℝ)*ε < (m:ℝ)/↑(G*N) := by
      rw [Nat.cast_mul,lt_div_iff₀ (by positivity)]
      have g := (lt_div_iff₀ np).mp good
      nlinarith [mul_lt_mul_of_pos_left g (show (0:ℝ) < m by positivity)]
    exact h.not_ge bound

end
end DeepThought.HarmonicJitter
