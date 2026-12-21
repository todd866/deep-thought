import OddSpectrum
namespace DeepThought.OddRoots
open ClockEcho.HistoryOdd DeepThought.OddSpectrum
noncomputable section

instance nonzeroPeriod (i : ℕ) : NeZero (period i) := ⟨by obtain ⟨k,h⟩ := oddPeriod i; omega⟩

theorem grows {i j : ℕ} (h : i ≤ j) : period i ∣ period j := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (Nat.dvd_lcm_left _ _)

abbrev C (i : ℕ) := ZMod (period i)
def down {i j : ℕ} (h : i ≤ j) : C j →+* C i := ZMod.castHom (grows h) _
@[ext] structure X where
  atLevel : ∀ i : ℕ, C i
  coherent : ∀ {i j : ℕ} (h : i ≤ j), down h (atLevel j) = atLevel i

def orbit (t : ℕ) : X := ⟨fun _ => t, by intros; simp⟩
def shift (a x : X) : X :=
  ⟨fun i => x.atLevel i + a.atLevel i, by
    intro i j h; rw [map_add, x.coherent h, a.coherent h]⟩
def tick := shift (orbit 1)

theorem frameCode (i t u : ℕ) :
    frame i t = frame i u ↔ (orbit t).atLevel i = (orbit u).atLevel i := by
  have gap (a b : ℕ) (le : a ≤ b) : frame i b = frame i a ↔
      (orbit b).atLevel i = (orbit a).atLevel i := by
    change _ ↔ (b : ZMod (period i)) = ↑a
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' le]
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [exactGap, Nat.add_sub_cancel_left]
  rcases le_total u t with h|h
  · exact gap u t h
  · rw [eq_comm, gap t u h, eq_comm]

theorem approx (x : X) (j : ℕ) : ∃ t, ∀ i ≤ j, (orbit t).atLevel i = x.atLevel i := by
  refine ⟨(x.atLevel j).val,fun i h => ?_⟩
  rw [← (orbit _).coherent h, ← x.coherent h]
  exact congrArg (down h) (ZMod.natCast_zmod_val _)

def Local (f : X → X) := ∀ x i, ∃ j, ∀ y : X,
  y.atLevel j = x.atLevel j → (f y).atLevel i = (f x).atLevel i

theorem translation (f : X → X) (l : Local f) (h : ∀ x, f (tick x) = tick (f x)) :
    f = shift (f (orbit 0)) := by
  have e (t i : ℕ) : (f (orbit t)).atLevel i = (t : C i) + (f (orbit 0)).atLevel i := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a : orbit (t+1) = tick (orbit t) := by
        ext j
        change ((t+1 : ℕ) : C j) = ↑t + ↑(1:ℕ)
        push_cast; rfl
      rw [a,h]
      change (f (orbit t)).atLevel i + ↑(1:ℕ) = _
      rw [ih, Nat.cast_add]
      abel
  funext x
  ext i
  obtain ⟨j,hj⟩ := l x i
  obtain ⟨t,ht⟩ := approx x (max i j)
  rw [← hj _ (ht j (le_max_right _ _)),e]
  exact congrArg (· + (f (orbit 0)).atLevel i) (ht i (le_max_left _ _))

theorem iter (a x : X) (d i : ℕ) :
    ((shift a)^[d] x).atLevel i = x.atLevel i + d * a.atLevel i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change ((shift a)^[d] x).atLevel i + a.atLevel i = _
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem necessary (d : ℕ) (f : X → X) (l : Local f) (h : f^[d] = tick) :
    ∀ i, (d : C i) * (f (orbit 0)).atLevel i = 1 := by
  have a := translation f l (fun x => by rw [← h, Function.iterate_succ_apply' f d x |>.symm,
    Function.iterate_succ_apply])
  intro i
  have b := congrArg (fun g : X → X => (g (orbit 0)).atLevel i) h
  change (f^[d] (orbit 0)).atLevel i = (orbit 0).atLevel i + ↑(1:ℕ) at b
  conv_lhs at b => rw [a, iter]
  simpa using add_left_cancel b

theorem unique (d : ℕ) (f g : X → X) (lf : Local f) (lg : Local g)
    (hf : f^[d] = tick) (hg : g^[d] = tick) : f = g := by
  have e : f (orbit 0) = g (orbit 0) := by
    ext i
    have a := necessary d f lf hf i
    have b := necessary d g lg hg i
    calc
      _ = (f (orbit 0)).atLevel i * ((d : C i) * (g (orbit 0)).atLevel i) := by rw [b,mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm _ (d : C i), a, one_mul]
  have commute (u : X → X) (h : u^[d] = tick) (x : X) : u (tick x) = tick (u x) := by
    rw [← h, ← Function.iterate_succ_apply' u d x, Function.iterate_succ_apply]
  exact (translation f lf (commute f hf)).trans
    ((congrArg shift e).trans (translation g lg (commute g hg)).symm)

theorem outside (d : ℕ) (hd : 2 ≤ d) (f : X → X) (l : Local f)
    (h : f^[d] = tick) (t : ℕ) : f (orbit 0) ≠ orbit t := by
  intro e
  let i := (d*t+1) + 1
  have a := necessary d f l h i
  rw [e] at a
  have eq : ((d*t : ℕ) : ZMod (period i)) = ↑(1 : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_one]
    exact a
  have big : 2*(d*t+1)+1 ≤ period i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_lcm_right _ _)
  have b := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at b
  have : d ∣ 1 := b ▸ (dvd_mul_right d t)
  have := Nat.eq_one_of_dvd_one this
  omega

theorem classify (d : ℕ) :
    (∃ f : X → X, Local f ∧ f^[d] = tick) ↔ ∃ b : ℕ, d = 2^b := by
  constructor
  · rintro ⟨f,l,h⟩
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd d with a|⟨p,hp,hd,ho⟩
    · exact a
    obtain ⟨i,r⟩ := (exactlyOdd p).mpr ho
    have u : IsUnit (d : C i) := ⟨⟨_,_,necessary d f l h i, (mul_comm _ _).trans (necessary d f l h i)⟩,rfl⟩
    have c := (ZMod.isUnit_iff_coprime d _).mp u
    exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one (c.gcd_eq_one ▸
      Nat.dvd_gcd hd ((spectrum i p).mp r))))
  · rintro ⟨b,rfl⟩
    let u (i : ℕ) : (C i)ˣ := ZMod.unitOfCoprime (2^b) ((oddPeriod i).coprime_two_left.pow_left b)
    have unit (i : ℕ) : (↑(u i) : C i) = ↑(2^b : ℕ) := rfl
    let a : X := ⟨fun i => ↑(u i)⁻¹,by
      intro i j h
      apply (u i).isUnit.mul_left_cancel
      rw [Units.mul_inv]
      have e : down h (↑(u j)) = ↑(u i) := by rw [unit,unit,map_natCast]
      rw [← e, ← map_mul, Units.mul_inv, map_one]⟩
    refine ⟨shift a,fun x i => ⟨i,fun y e => congrArg (· + a.atLevel i) e⟩,?_⟩
    funext x
    ext i
    rw [iter, ← unit]
    change _ + ↑(u i) * ↑(u i)⁻¹ = x.atLevel i + ↑(1:ℕ)
    rw [Units.mul_inv,Nat.cast_one]
theorem noRealFlow (F : ℝ → X → X) (loc : ∀ t, Local (F t))
    (add : ∀ s t, F (s+t) = F s ∘ F t) (unit : F 1 = tick) : False := by
  have third : (F (1/3))^[3] = tick := by
    calc
      _ = F (1/3) ∘ (F (1/3) ∘ F (1/3)) := rfl
      _ = F (1/3 + (1/3 + 1/3)) := by rw [add,add]
      _ = tick := by norm_num; exact unit
  obtain ⟨b,hb⟩ := (classify 3).mp ⟨_,loc _,third⟩
  cases b with
  | zero => norm_num at hb
  | succ b => rw [pow_succ] at hb; omega
end
end DeepThought.OddRoots
