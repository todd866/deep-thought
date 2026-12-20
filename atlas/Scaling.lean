import RankSavings
import CollectiveBound
import FlatWalsh
import SpreadBases
import FlexibleFrame
noncomputable section
namespace DeepThought.Scaling
open SpreadBases CurvatureTable NormalBudget PairDistance SimplexCost

def Good (n d : ℕ) (A ε : ℝ) :=
  ∃ w : Fin n → Vec d, contractive w ∧ (∀ i, dot (w i) (w i) = A) ∧
    ∀ i j, i ≠ j → |dot (w i) (w j)| ≤ ε

theorem assemble {q m r : ℕ} (T : Fin q → Fin r → ℝ) (U : Fin m → Fin m → ℝ)
    (ht : ∀ i j, (∑ k, T k i * T k j) = if i = j then 1 else 0)
    (hu : ∀ i j, (∑ k, U k i * U k j) = if i = j then 1 else 0)
    (flat : ∀ i j, (U i j)^2 = 1/(m:ℝ))
    (diag : ∀ i, (∑ k, (T i k)^2) = (r:ℝ)/q) (le : (r:ℝ)/q ≤ 1) :
    Good (q*m^q) (r*m^q) ((r:ℝ)/q) (1/(m:ℝ)) := by
  let er := (Fintype.equivFinOfCardEq (show Fintype.card (R q m) = q*m^q by
    simp [R,Point])).symm
  let ec := (Fintype.equivFinOfCardEq (show Fintype.card (C q m r) = r*m^q by
    simp [C,Point])).symm
  let w := fun i k => W T U (er i) (ec k)
  have eq (i j) : dot (w i) (w j) = ∑ k, W T U (er i) k * W T U (er j) k :=
    Equiv.sum_comp ec (fun k => W T U (er i) k * W T U (er j) k)
  refine ⟨w,?_,?_,?_⟩
  · apply CollectiveBound.nonexpanding w (fun _ => 1) (fun _ => le_rfl)
    intro k l
    rw [show (∑ i, w i k * w i l) = ∑ i, W T U i (ec k) * W T U i (ec l)
      from Equiv.sum_comp er (fun i => W T U i (ec k) * W T U i (ec l)), cols T U ht hu]
    simp
  · intro i
    rw [eq,gram,rows U (dual U hu),ite_eq_left rfl,mul_one]
    simpa only [pow_two] using diag (er i).1
  · intro i j p
    rw [eq]
    exact small T U (fun k => (diag k).trans_le le) hu flat _ _ (er.injective.ne p)

theorem frames (a b r : ℕ) (le : r ≤ 2^a) :
    Good (2^a*(2^b)^(2^a)) (r*(2^b)^(2^a)) ((r:ℝ)/2^a) (1/(2:ℝ)^b) := by
  obtain ⟨V,hv,vf⟩ := FlatWalsh.existsFlat a
  obtain ⟨U,hu,uf⟩ := FlatWalsh.existsFlat b
  let T := fun i (k : Fin r) => V i (Fin.castLE le k)
  have ht (i j : Fin r) : (∑ k, T k i * T k j) = if i = j then 1 else 0 := by
    unfold T
    rw [hv]
    simp
  have dg (i) : (∑ k, (T i k)^2) = (r:ℝ)/↑(2^a : ℕ) := by
    simp [T,vf,div_eq_mul_inv]
  have bound : (r:ℝ)/↑(2^a : ℕ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast le
  simpa using assemble T U ht hu (by simpa using uf) dg bound

def Realizes (n d : ℕ) (ρ : ℝ) :=
  ∀ γ δ : ℝ, 0 ≤ δ → δ ≤ 2*γ →
    ∃ (a : Fin n → Vec d) (b : Word n → Vec d) (g : Fin n → Word n → Vec d),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ n*(2*γ-ρ*δ)

theorem convertFrame {n d : ℕ} {A ε ρ : ℝ} (h : Good n d A ε)
    (p : 0 < ε) (s : ε < 1) (a : ε < A) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (fit : ρ^2*(A+ε) ≤ ((1-ε)*(A-ε))^2) : Realizes n (d+1) ρ := by
  intro γ δ l u
  obtain ⟨w,c,diag,off⟩ := h
  let α := 1-ε
  let β := ε/((n:ℝ)+1)
  let t := ρ/(α*(A-ε))
  have pa : 0 < α := sub_pos.mpr s
  have sa : α < 1 := by unfold α; linarith
  have pb : 0 < β := by unfold β; positivity
  have hn : (n:ℝ)*β^2 ≤ 1-α := by
    unfold β α
    rw [sub_sub_cancel]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left s.le (Nat.cast_nonneg (α := ℝ) n)]
  have gap : 0 < A-ε := sub_pos.mpr a
  have pt : 0 ≤ t := div_nonneg lo (by positivity)
  have scale : t^2*(A+ε) ≤ 1 := by
    unfold t
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact fit
  have eq : α*t*(A-ε) = ρ := by unfold t; field_simp
  have k := FlexibleFrame.build pa sa pb hn pt p.le scale (eq.trans_le hi) w c diag off l u
  rwa [eq] at k

open Filter Topology
def Ready (n d : ℕ) (ρ : ℝ) :=
  ∃ A ε : ℝ, Good n d A ε ∧ 0 < ε ∧ ε < 1 ∧ ε < A ∧
    ρ^2*(A+ε) ≤ ((1-ε)*(A-ε))^2

theorem realize {n d : ℕ} {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (h : Ready n d ρ) : Realizes n (d+1) ρ := by
  obtain ⟨_,_,w,p,s,a,fit⟩ := h
  exact convertFrame w p s a lo hi fit

theorem prepared (a r : ℕ) (le : r ≤ 2^a) (ρ : ℝ)
    (room : ρ^2 < (r:ℝ)/2^a) :
    ∀ᶠ b : ℕ in atTop, Ready (2^a*(2^b)^(2^a)) (r*(2^b)^(2^a)) ρ := by
  let A := (r:ℝ)/2^a
  have pa : 0 < A := (sq_nonneg ρ).trans_lt room
  let f := fun b : ℕ => 1/(2:ℝ)^b
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f,div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  have left : Tendsto (fun b => ρ^2*(A+f b)) atTop (𝓝 (ρ^2*A)) := by
    simpa using (tendsto_const_nhds (x := ρ^2)).mul ((tendsto_const_nhds (x := A)).add hf)
  have right : Tendsto (fun b => ((1-f b)*(A-f b))^2) atTop (𝓝 (A^2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hf).mul
      ((tendsto_const_nhds (x := A)).sub hf)).pow 2
  have h : ρ^2*A < A^2 := by rw [pow_two A]; exact mul_lt_mul_of_pos_right room pa
  filter_upwards [hf.eventually (gt_mem_nhds pa),hf.eventually (gt_mem_nhds zero_lt_one),
    (right.sub left).eventually (lt_mem_nhds (sub_pos.mpr h))] with b hb hs he
  exact ⟨_,_,frames a b r le,by positivity,hs,hb,sub_nonneg.mp (le_of_lt he)⟩

theorem eventual (a r : ℕ) (le : r ≤ 2^a) (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (room : ρ^2 < (r:ℝ)/2^a) :
    ∀ᶠ b : ℕ in atTop, Realizes (2^a*(2^b)^(2^a)) (r*(2^b)^(2^a)+1) ρ := by
  exact (prepared a r le ρ room).mono (fun _ h => realize lo hi h)

theorem stock (ρ η : ℝ) (lo : 0 ≤ ρ) (hi : ρ < 1) (tol : 0 < η) (N : ℕ) :
    ∃ n d : ℕ, N ≤ n ∧ Ready n d ρ ∧ (d:ℝ)+1 < (ρ^2+η)*n := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (max (2/η) (N:ℝ)) (by norm_num : (1:ℝ) < 2)
  let q := (2:ℝ)^a
  have qp : 0 < q := by unfold q; positivity
  have big : 2 < η*q := by
    rw [mul_comm]
    exact (div_lt_iff₀ tol).mp (lt_of_le_of_lt (le_max_left _ _) ha)
  have many : N ≤ (2:ℕ)^a := by
    have b : (N:ℝ) ≤ 2^a := (le_max_right _ _).trans ha.le
    exact_mod_cast b
  let r := ⌊ρ^2*q⌋₊ + 1
  have up : (r:ℝ) ≤ ρ^2*q+1 := by
    unfold r
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity : 0 ≤ ρ^2*q)) _
  have room : ρ^2 < (r:ℝ)/q := by
    rw [lt_div_iff₀ qp]
    unfold r
    push_cast
    exact Nat.lt_floor_add_one _
  have le : r ≤ (2:ℕ)^a := by
    have b : ρ^2*q < q := mul_lt_of_lt_one_left qp (by nlinarith)
    have e : (↑⌊ρ^2*q⌋₊ : ℝ) < (2:ℝ)^a := (Nat.floor_le (by positivity)).trans_lt b
    have v : ⌊ρ^2*q⌋₊ < (2:ℕ)^a := by exact_mod_cast e
    exact v
  obtain ⟨b,hb⟩ := (prepared a r le ρ room).exists
  let M : ℕ := (2^b)^(2^a)
  have one : 1 ≤ M := by unfold M; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨2^a*M,r*M,many.trans (Nat.le_mul_of_pos_right _ one),hb,?_⟩
  push_cast
  change (r:ℝ)*M+1 < (ρ^2+η)*(q*M)
  have t : (1:ℝ) ≤ M := by exact_mod_cast one
  have u : (r:ℝ)+1 < (ρ^2+η)*q := by linarith
  linarith [mul_lt_mul_of_pos_right u (show 0 < (M:ℝ) by linarith)]

theorem sharp (ρ η : ℝ) (lo : 0 ≤ ρ) (hi : ρ < 1) (tol : 0 < η) (N : ℕ) :
    ∃ n d : ℕ, N ≤ n ∧ Realizes n d ρ ∧ (d:ℝ) < (ρ^2+η)*n := by
  obtain ⟨n,d,big,h,cost⟩ := stock ρ η lo hi tol N
  exact ⟨n,d+1,big,realize lo hi.le h,by simpa using cost⟩

theorem threshold (ρ c : ℝ) (lo : 0 ≤ ρ) (hi : ρ < 1) :
    (∀ n d : ℕ, 2 ≤ n → Realizes n d ρ → ((n:ℝ)-1)*c < d) ↔ c ≤ ρ^2 := by
  constructor
  · intro all
    by_contra! h
    let η := (c-ρ^2)/2
    have tol : 0 < η := by unfold η; linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (c/η)
    obtain ⟨n,d,big,ok,small⟩ := sharp ρ η lo hi tol (max 2 k)
    have l := all n d ((le_max_left _ _).trans big) ok
    have z : (k:ℝ) ≤ n := by exact_mod_cast (le_max_right 2 k).trans big
    have a := (div_lt_iff₀ tol).mp (hk.trans_le z)
    unfold η at *
    linarith
  · intro bound n d hn ok
    obtain ⟨u,v,g,yes,contract,near,cost⟩ := ok 1 1 (by norm_num) (by norm_num)
    have b : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ (n:ℝ)-1)).trans_lt
      (RankSavings.required hn (by norm_num) yes contract (by norm_num) lo near cost)

theorem example90 : Realizes (2^180) (13*2^176+1) (9/10) := by
  have s := frames 4 11 13 (by decide)
  exact convertFrame s (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end DeepThought.Scaling
