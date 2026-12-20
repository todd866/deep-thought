import PhaseFeedback

namespace DeepThought.PhasePacking
open DeepThought.PhaseFeedback
noncomputable section

abbrev Bits (b d : ℕ) := Fin b → Fin d → Bool
abbrev Output (b : ℕ) := Fin b → ℝ
variable {b d : ℕ}

def fits (x y : Output b) (r : ℝ) := ∀ i, |x i-y i| ≤ r
def reliable (E : Bits b d → Output b) (r : ℝ) :=
  ∀ u v y, fits (E u) y r → fits (E v) y r → u = v

theorem bins (q : ℕ) (hq : 0 < q) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ q) :
    ∃ i : Fin q, (i.val:ℝ) ≤ s ∧ s ≤ (i.val:ℝ)+1 := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : (q:ℝ) ≤ s
    · exact ⟨Fin.last q,h,by simpa using ht⟩
    · have hq' : 0 < q := by
        by_contra! e
        have z : q = 0 := by omega
        subst q
        exact h (by simpa using hs)
      obtain ⟨i,l,u⟩ := ih hq' (le_of_not_ge h)
      exact ⟨i.castSucc,l,u⟩

def centre (q : ℕ) (i : Fin q) : ℝ := (2*i.val+1)/(q:ℝ)-1

theorem quantise (q : ℕ) (hq : 0 < q) (x : ℝ) (h : |x| ≤ 1) :
    ∃ i : Fin q, |x-centre q i| ≤ 1/(q:ℝ) := by
  have p : (0:ℝ) < q := by exact_mod_cast hq
  rw [abs_le] at h
  obtain ⟨i,l,u⟩ := bins q hq ((x+1)*q/2) (by nlinarith) (by nlinarith)
  refine ⟨i,?_⟩
  unfold centre
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def sign (x : Bool) : ℝ := if x then 1 else -1
def block (u : Fin d → Bool) := total (fun i => sign (u i)) / (2^d-1)
def encode (u : Bits b d) : Output b := fun i => block (u i)

theorem denom (hd : 0 < d) : 0 < (2:ℝ)^d-1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.ne')

theorem boundedBlock (hd : 0 < d) (u : Fin d → Bool) : |block u| ≤ 1 := by
  rw [block,abs_div,abs_of_pos (denom hd),div_le_iff₀ (denom hd),one_mul]
  unfold total
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have f (i : Fin d) : |(2:ℝ)^i.val * sign (u i)| = 2^i.val := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^i.val)]
    cases u i <;> norm_num [sign]
  simp_rw [f]
  rw [← Finset.sum_range (fun i => (2:ℝ)^i)]
  exact le_of_eq (by simpa [show (2:ℝ)-1 = 1 by norm_num] using geom_sum_mul (2:ℝ) d)

theorem gapBlock (hd : 0 < d) (u v : Fin d → Bool) (h : u ≠ v) :
    2 / ((2:ℝ)^d-1) ≤ |block u - block v| := by
  let f := fun i => sign (u i)-sign (v i)
  have e : total (fun i => sign (u i))-total (fun i => sign (v i)) = total f := by
    simp [total,f,mul_sub,Finset.sum_sub_distrib]
  rw [block,block,← sub_div,e,abs_div,abs_of_pos (denom hd)]
  apply div_le_div_of_nonneg_right _ (denom hd).le
  have a (i : Fin d) : f i = 0 ∨ |f i| = 2 := by
    unfold f
    cases u i <;> cases v i <;> norm_num [sign]
  apply (separation f a).2.resolve_left
  intro z
  apply h
  funext i
  have r := z i
  unfold f at r
  cases x : u i <;> cases y : v i <;> first | rfl | norm_num [x,y,sign] at r

theorem achieves (hd : 0 < d) (r : ℝ) (hr : r < 1/((2:ℝ)^d-1)) :
    reliable (encode (b:=b) (d:=d)) r := by
  intro u v y hu hv
  funext i
  by_contra h
  have a := abs_le.mp (hu i)
  have c := abs_le.mp (hv i)
  unfold encode at a c
  have h2 : 2/((2:ℝ)^d-1) = 2*(1/((2:ℝ)^d-1)) := by ring
  rcases le_abs.mp (gapBlock hd _ _ h) with l|l <;> linarith

abbrev Strategy (b d : ℕ) := Bits b d → Output b → Output b
def causal (S : Strategy b d) :=
  ∀ u y z i, (∀ j < i, y j = z j) → S u y i = S u z i

def robust (S : Strategy b d) (r : ℝ) :=
  ∀ u v y, fits (S u y) y r → fits (S v y) y r → u = v

theorem transcript (S : Strategy b d) (c : causal S) (h : ∀ u y i, |S u y i| ≤ 1)
    (u : Bits b d) (q : ℕ) (hq : 0 < q) :
    ∃ k : Fin b → Fin q, let y := fun i => centre q (k i)
                         fits (S u y) y (1/q) := by
  have step (n : ℕ) (hn : n ≤ b) : ∃ k : Fin b → Fin q,
      ∀ i : Fin b, i.val < n →
      |S u (fun j => centre q (k j)) i - centre q (k i)| ≤ 1/(q:ℝ) := by
    induction n with
    | zero => exact ⟨fun _ => ⟨0,hq⟩,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      let i : Fin b := ⟨n,hn⟩
      let y := fun j => centre q (k j)
      obtain ⟨a,ha⟩ := quantise q hq (S u y i) (h u y i)
      let k' := Function.update k i a
      refine ⟨k',?_⟩
      intro l hl
      have e (j : Fin b) (hj : j < i) : k' j = k j := Function.update_of_ne hj.ne _ _
      rw [c u _ y l (fun j hj => congrArg (centre q) (e j (lt_of_lt_of_le hj
        (show l ≤ i from Nat.le_of_lt_succ hl))))]
      rcases lt_or_eq_of_le (show l ≤ i from Nat.le_of_lt_succ hl) with lt|eq
      · rw [e l lt]; exact hk l lt
      · subst l; rw [show k' i = a from Function.update_self _ _ _]; exact ha
  obtain ⟨k,hk⟩ := step b le_rfl
  exact ⟨k,fun i => hk i i.isLt⟩

theorem optimal (hb : 0 < b) (hd : 0 < d) (r : ℝ) :
    (∃ S : Strategy b d, causal S ∧ (∀ u y i, |S u y i| ≤ 1) ∧ robust S r) ↔
      r < 1/((2:ℝ)^d-1) := by
  constructor
  · rintro ⟨S,c,h,ok⟩
    by_contra! hr
    let q := 2^d-1
    have p : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
    have hq : 0 < q := by unfold q; omega
    have a : (q:ℝ) = 2^d-1 := by unfold q; rw [Nat.cast_sub p.le]; norm_num
    choose code hc using fun u => transcript S c h u q hq
    let y := fun u i => centre q (code u i)
    have fit (u : Bits b d) : fits (S u (y u)) (y u) r :=
      fun i => (hc u i).trans (by rw [a]; exact hr)
    have inj : Function.Injective code := by
      intro u v e
      exact ok u v _ (fit u) (by unfold y; rw [e]; exact fit v)
    have m := Fintype.card_le_of_injective code inj
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at m
    exact (not_le_of_gt (pow_lt_pow_left₀ (show q < 2^d by unfold q; omega)
      (Nat.zero_le q) hb.ne')) m
  · intro hr
    exact ⟨fun u _ => encode u,fun _ _ _ _ _ => rfl,fun u _ i => boundedBlock hd (u i),
      achieves hd r hr⟩

open Complex DeepThought.PhaseRank

def pole (s : Bool) : Circle :=
  ⟨(sign s:ℂ)*I,by
    change dist ((sign s:ℂ)*I) 0 = 1
    cases s <;> simp [sign]⟩

def bank (u : Fin d → Bool) : Torus d := fun i => pole (u i)

theorem sameFirst (u : Fin d → Bool) : first d (coords (bank u)) = 0 := by
  funext i
  change (((sign (u i)):ℂ)*I).re = 0
  simp

def sensor (d : ℕ) : Space d →ₗ[ℝ] ℝ where
  toFun z := total (fun i => (z i).im) / (2^d-1)
  map_add' := by intros; simp [total,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' := by
    intro c z
    simp [total,real_smul,Finset.mul_sum,← mul_div_assoc,mul_comm,mul_assoc]

theorem realised (u : Fin d → Bool) : sensor d (coords (bank u)) = block u := by
  change total (fun i => (((sign (u i)):ℂ)*I).im) / (2^d-1) = _
  simp [block]

theorem distinct (hd : 0 < d) : Function.Injective (bank (d:=d)) := by
  intro u v e
  by_contra h
  have a := gapBlock hd u v h
  rw [← realised,← realised,e,sub_self,abs_zero] at a
  exact (not_lt_of_ge a) (div_pos (by norm_num) (denom hd))

end
end DeepThought.PhasePacking
