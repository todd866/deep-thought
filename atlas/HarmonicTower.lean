import Mathlib
namespace DeepThought.HarmonicTower
open Finset
noncomputable section
variable {N q H : ℕ} [NeZero N] {J : Type} [Fintype J]
local notation "χ" => ZMod.stdAddChar (N:=N)

private theorem cancel {a : ZMod N} (h : a ≠ 0) :
    ∑ t : ZMod N, χ (a*t) = 0 := by
  let S := ∑ t : ZMod N, χ (a*t)
  have e : S * χ a = S := by
    simpa [S, mul_add, AddChar.map_add_eq_mul, sum_mul] using
      Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun t => χ (a*t))
  have ne : χ a ≠ 1 := fun e => h (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one χ).symm))
  exact (mul_eq_zero.mp (show S * (χ a - 1) = 0 by rw [mul_sub,mul_one,e,sub_self])).resolve_right
    (sub_ne_zero.mpr ne)

private theorem vanish (a : ZMod N) (hq : 0 < q)
    (h : ∑ i : Fin q, χ (a * i.val) = 0) : a ≠ 0 ∧ (q : ZMod N) * a = 0 := by
  constructor
  · rintro rfl
    simp [AddChar.map_zero_eq_one,hq.ne'] at h
  · have g : ∑ i ∈ range q, (χ a)^i = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (χ a)^i)]
      simpa only [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm] using h
    have t := geom_sum_mul (χ a) q
    rw [g,zero_mul] at t
    apply ZMod.injective_stdAddChar
    rw [← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,AddChar.map_zero_eq_one]
    exact sub_eq_zero.mp t.symm

private theorem factor [DecidableEq J] {A : Type} [Fintype A]
    (f : J → A → ZMod N) :
    (∑ x : J → A, χ (∑ j, f j (x j))) = ∏ j, ∑ b, χ (f j b) := by
  rw [Fintype.prod_sum (fun j b => χ (f j b))]
  apply sum_congr rfl
  intro x _
  suffices ∀ s : Finset J, χ (∑ j ∈ s, f j (x j)) = ∏ j ∈ s, χ (f j (x j)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

def tile (h : J → ZMod N) (p : ZMod N × (J → Fin H)) (j : J) : ZMod N :=
  p.1 * h j + (p.2 j).val

def digits (h : J → ZMod N) (a : J → Fin q) : ZMod N := ∑ j, (a j).val * h j

theorem unique_digits {h : J → ZMod N} (full : Function.Bijective (tile (H:=H) h))
    (sz : N = H*q) (ph : 0 < H) : Function.Injective (digits (q:=q) h) := by
  classical
  intro a b eq
  let v := fun j => ((a j).val : ZMod N) - (b j).val
  have dot : ∑ j, v j * h j = 0 := by
    simp only [v,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  by_contra ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have van (i : J) (e : (H : ZMod N) * v i = 0) : a i = b i := by
    unfold v at e
    rw [mul_sub,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul] at e
    have u := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    rw [sz] at u
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left ph
      (u.eq_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left (a i).isLt ph)
        (Nat.mul_lt_mul_of_pos_left (b i).isLt ph)))
  have vv : v j ≠ 0 := fun e => hj (van j (by rw [e,mul_zero]))
  let test := fun y : J → ZMod N => χ (∑ i, v i * y i)
  have zero : ∑ y, test y = 0 := by
    unfold test
    rw [factor (fun i z => v i * z)]
    exact prod_eq_zero (mem_univ j) (cancel vv)
  have t := (Equiv.ofBijective _ full).sum_comp test
  rw [zero,Fintype.sum_prod_type] at t
  have localEq (k : ZMod N) (u : J → Fin H) :
      test ((Equiv.ofBijective _ full) (k,u)) = χ (∑ i, v i * (u i).val) := by
    change χ (∑ i, v i * (k * h i + (u i).val)) = _
    simp only [mul_add,sum_add_distrib,show ∀ i, v i * (k * h i) = k * (v i * h i) from
      fun i => mul_left_comm _ _ _,← mul_sum,dot,mul_zero,zero_add]
  simp_rw [localEq] at t
  rw [factor (fun i (z : Fin H) => v i * (z.val : ZMod N)),sum_const,card_univ,ZMod.card,nsmul_eq_mul] at t
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  obtain ⟨i,_,e⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left nz)
  obtain ⟨n,d⟩ := vanish (v i) ph e
  exact n (by simp [v,van i d])

theorem witness {h : J → ZMod N} (hq : 0 < q)
    (full : Function.Bijective (digits (q:=q) h)) (a : ZMod N) (ha : a ≠ 0) :
    ∃ i, a * h i ≠ 0 ∧ (q : ZMod N) * (a * h i) = 0 := by
  classical
  have t := Equiv.sum_comp (Equiv.ofBijective _ full) (fun k => χ (a*k))
  rw [cancel ha] at t
  have eq (x : J → Fin q) : a * digits h x = ∑ i, (a * h i) * (x i).val := by
    unfold digits
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  change ∑ x : J → Fin q, χ (a * digits h x) = 0 at t
  simp_rw [eq] at t
  rw [factor (fun i (z : Fin q) => (a * h i) * (z.val : ZMod N))] at t
  obtain ⟨i,_,e⟩ := prod_eq_zero_iff.mp t
  exact ⟨i,vanish _ hq e⟩

def Detect (N q : ℕ) (h : J → ℕ) :=
  ∀ D : ℕ, 1 < D → D ∣ N → ∃ i, ¬ D ∣ h i ∧ D ∣ q * h i

theorem detects {h : J → ℕ} (hq : 0 < q)
    (full : Function.Bijective (digits (N:=N) (q:=q) (fun i => ↑(h i)))) :
    Detect N q h := by
  intro D hd dv
  obtain ⟨m,hm⟩ := dv
  have pos : 0 < N := NeZero.pos N
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hm; omega)
  have lt : m < N := by nlinarith
  have ne : (m:ZMod N) ≠ 0 := fun e =>
    lt.not_ge (Nat.le_of_dvd mp ((ZMod.natCast_eq_zero_iff _ _).mp e))
  obtain ⟨i,neq,eq⟩ := witness hq full _ ne
  rw [mul_left_comm,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at eq
  rw [← Nat.cast_mul,Ne,ZMod.natCast_eq_zero_iff] at neq
  have s : N = m * D := hm.trans (Nat.mul_comm _ _)
  rw [s] at eq neq
  exact ⟨i,fun e => neq (Nat.mul_dvd_mul_left m e),Nat.dvd_of_mul_dvd_mul_left mp eq⟩

theorem levels {d : ℕ} {h : J → ℕ} (hq : 2 ≤ q) (size : Fintype.card J = d)
    (test : Detect (q^d) q h) :
    ∃ order : Fin d ≃ J, ∀ i, q^i.val ∣ h (order i) ∧ ¬ q^(i.val+1) ∣ h (order i) := by
  have qp : 0 < q := by omega
  have ex (i : Fin d) : ∃ j, q^i.val ∣ h j ∧ ¬ q^(i.val+1) ∣ h j := by
    obtain ⟨j,n,m⟩ := test (q^(i.val+1)) (by
      have := Nat.le_self_pow (show i.val+1 ≠ 0 by omega) q
      omega) (pow_dvd_pow _ i.isLt)
    rw [pow_succ'] at m
    exact ⟨j,Nat.dvd_of_mul_dvd_mul_left qp m,n⟩
  choose f hf using ex
  have le (i j : Fin d) (e : f i = f j) : j ≤ i := by
    by_contra! l
    exact (hf i).2 ((pow_dvd_pow q (show i.val+1 ≤ j.val from l)).trans (e.symm ▸ (hf j).1))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j e => le_antisymm (le j i e.symm) (le i j e),by simp [size]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

def Tower (q : ℕ) (h : J → ℕ) :=
  ∃ order : Fin (Fintype.card J) ≃ J, ∀ i, ∃ b : ℕ,
    h (order i) = q^i.val * b ∧ b.Coprime q

theorem units {h : J → ℕ} (hq : 2 ≤ q)
    (test : Detect (q^Fintype.card J) q h) : Tower q h := by
  obtain ⟨f,hf⟩ := levels hq rfl test
  have qp : 0 < q := by omega
  have avoid (p : ℕ) (hp : 1 < p) (dv : p ∣ q) (i : Fin (Fintype.card J)) :
      ¬ q^i.val * p ∣ h (f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro bad
      have big : 1 < q^i.val * p := by
        have : 0 < q^i.val := by positivity
        nlinarith
      have sub : q^i.val * p ∣ q^(i.val+1) := by
        rw [pow_succ]
        exact Nat.mul_dvd_mul_left _ dv
      obtain ⟨a,miss,hit⟩ := test _ big (sub.trans (pow_dvd_pow q i.isLt))
      obtain ⟨j,rfl⟩ := f.surjective a
      have lt : j < i := by
        rcases lt_trichotomy j i with l|e|l
        · exact l
        · subst j; contradiction
        · exact (miss (sub.trans ((pow_dvd_pow q (show i.val+1 ≤ j.val from l)).trans
            (hf j).1))).elim
      have sub2 : q * (q^j.val * p) ∣ q^i.val * p := by
        rw [← mul_assoc,← pow_succ']
        exact Nat.mul_dvd_mul_right ((pow_dvd_pow q (show j.val+1 ≤ i.val from lt))) _
      exact ih j lt (Nat.dvd_of_mul_dvd_mul_left qp (sub2.trans hit))
  refine ⟨f,fun i => ?_⟩
  obtain ⟨b,hb⟩ := (hf i).1
  refine ⟨b,hb,?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have p := Nat.gcd_pos_of_pos_right b qp
  by_contra ne
  exact avoid (b.gcd q) (by omega) (Nat.gcd_dvd_right _ _) i
    (by rw [hb]; exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))

-- In a cyclic grid, offsets smaller than H are exactly differences
-- of two integers in the half-open interval [0,H).
def Separated (N H : ℕ) (h : J → ℕ) :=
  ∀ k : ZMod N, k ≠ 0 → ∃ j, ∀ a b : Fin H, k * h j ≠ (a.val : ZMod N) - b.val

theorem tiling {h : J → ℕ} (sz : N = H*q) (_hp : 0 < H) (cap : q^Fintype.card J = N)
    (sep : Separated N H h) :
    Function.Bijective (tile (N:=N) (H:=H) (fun j => ↑(h j))) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨k,u⟩ ⟨l,v⟩ e
    have eq (j : J) : k * h j + (u j).val = l * h j + (v j).val := congrFun e j
    have kl : k = l := by
      by_contra ne
      obtain ⟨j,hj⟩ := sep (k-l) (sub_ne_zero.mpr ne)
      apply hj (v j) (u j)
      rw [sub_mul,sub_eq_sub_iff_add_eq_add,add_comm ((v j).val : ZMod N)]
      exact eq j
    subst l
    congr 1
    funext j
    have hn : H ≤ N := by
      have : 0 < N := NeZero.pos _
      have : 0 < q := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at sz; omega)
      nlinarith
    have a := add_left_cancel (eq j)
    exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp a).eq_of_lt_of_lt
      ((u j).isLt.trans_le hn) ((v j).isLt.trans_le hn))
  · simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    calc
      N * H ^ Fintype.card J = (q * H)^Fintype.card J := by rw [mul_pow,cap]
      _ = N ^ Fintype.card J := by rw [mul_comm q H,← sz]

theorem necessity {h : J → ℕ} (hq : 2 ≤ q) (sz : N = H*q) (hp : 0 < H)
    (cap : q^Fintype.card J = N) (sep : Separated N H h) : Tower q h := by
  classical
  have inj := unique_digits (tiling sz hp cap sep) sz hp
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [ZMod.card,cap]⟩
  have t := detects (by omega : 0 < q) bij
  apply units hq
  rwa [cap]

omit [NeZero N] in
private theorem short_zero (dv : H ∣ N) (m : ℕ) (hm : H ∣ m)
    (a b : Fin H) (e : (m : ZMod N) = (a.val : ZMod N) - b.val) : N ∣ m := by
  have f := congrArg (ZMod.castHom dv (ZMod H)) e
  rw [map_natCast,map_sub,map_natCast,map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr hm] at f
  have ab := ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp f.symm)).eq_of_lt_of_lt
    a.isLt b.isLt
  rw [ab,sub_self] at e
  exact (ZMod.natCast_eq_zero_iff _ _).mp e

theorem sufficiency {h : J → ℕ} (hq : 2 ≤ q) (sz : N = H*q)
    (cap : q^Fintype.card J = N) (tower : Tower q h) : Separated N H h := by
  obtain ⟨f,hf⟩ := tower
  intro k ne
  by_contra! miss
  have qp : 0 < q := by omega
  have div (l : ℕ) (hl : l ≤ Fintype.card J) : q^l ∣ k.val := by
    induction l with
    | zero => simp
    | succ l ih =>
      let i : Fin (Fintype.card J) := ⟨Fintype.card J - (l+1),by omega⟩
      have il : i.val + l + 1 = Fintype.card J := by dsimp [i]; omega
      have hH : H = q^i.val * q^l := by
        apply Nat.eq_of_mul_eq_mul_right qp
        rw [← sz,← pow_add,← pow_succ,il,cap]
      obtain ⟨u,hu,co⟩ := hf i
      have dv : H ∣ k.val * h (f i) := by
        rw [hH,hu,mul_comm k.val,mul_assoc]
        exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih (by omega)) _)
      obtain ⟨a,b,e⟩ := miss (f i)
      have t := short_zero (show H ∣ N by rw [sz]; exact dvd_mul_right _ _)
        (k.val * h (f i)) dv a b (by rw [Nat.cast_mul,ZMod.natCast_zmod_val]; exact e)
      have nn : N = q^i.val * q^(l+1) := by rw [← pow_add,← add_assoc,il,cap]
      conv at t => lhs; rw [nn]
      rw [hu,mul_comm k.val,mul_assoc] at t
      exact (co.symm.pow_left (l+1)).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < q^i.val) t)
  have last := div _ le_rfl
  rw [cap] at last
  exact ne (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr last)

theorem classification {h : J → ℕ} (hq : 2 ≤ q) (sz : N = H*q) (hp : 0 < H)
    (cap : q^Fintype.card J = N) : Separated N H h ↔ Tower q h :=
  ⟨necessity hq sz hp cap,sufficiency hq sz cap⟩

-- Check the detector definition against the shorter circular distance.
theorem circular {x : ZMod N} (hn : H ≤ N) (hp : 0 < H) :
    (∀ a b : Fin H, x ≠ (a.val : ZMod N) - b.val) ↔
    H ≤ min x.val (N-x.val) := by
  constructor
  · intro h
    have l : H ≤ x.val := by
      by_contra! e
      exact h ⟨x.val,e⟩ ⟨0,hp⟩ (by simp)
    have nz : NeZero x := ⟨by intro e; rw [e,ZMod.val_zero] at l; omega⟩
    apply le_min l
    by_contra! e
    have a : (-x).val < H := by rw [ZMod.val_neg_of_ne_zero]; exact e
    exact h ⟨0,hp⟩ ⟨(-x).val,a⟩ (by simp)
  · intro h a b e
    have u := le_min_iff.mp h
    rcases le_total b.val a.val with l|l
    · rw [← Nat.cast_sub l] at e
      have t := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by omega)] at t
      omega
    · have t : -x = ((b.val-a.val : ℕ) : ZMod N) := by
        rw [e,neg_sub,Nat.cast_sub l]
      have nz : NeZero x := ⟨by intro z; rw [z,ZMod.val_zero] at u; omega⟩
      have v := congrArg ZMod.val t
      rw [ZMod.val_neg_of_ne_zero,ZMod.val_natCast_of_lt (by omega)] at v
      omega

end
end DeepThought.HarmonicTower
