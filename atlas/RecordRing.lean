import RecordMix
namespace DeepThought.RecordRing
open DeepThought.CollectiveRecord DeepThought.RecordMix
variable {V G B : Type} [Fintype V] [DecidableEq V] [AddCommGroup G]

def Paint (l : List (V × V)) (c : V → Bool) := ∀ e ∈ l, c e.1 ≠ c e.2
def pair (e : V × V) (g : G) := pulse e.1 g + pulse e.2 g
def Keeps (l : List (V × V)) (f : (V → G) → B) :=
  ∀ e ∈ l, ∀ x g, f (x + pair e g) = f x

def signed (b : Bool) (g : G) := if b then -g else g
def gauge (c : V → Bool) (x : V → G) := fun i => signed (c i) (x i)

omit [Fintype V] [DecidableEq V] in
theorem twice (c : V → Bool) (x : V → G) : gauge c (gauge c x) = x := by
  funext i
  simp [gauge,signed]
  split <;> simp_all

omit [Fintype V] in
private theorem convertEdge (c : V → Bool) (e : V × V) (ne : c e.1 ≠ c e.2)
    (x : V → G) (g : G) :
    gauge c (x + pair e g) = gauge c x + shift e (signed (c e.1) g) := by
  have diff : e.1 ≠ e.2 := fun h => ne (congrArg c h)
  funext i
  by_cases a : i = e.1
  · subst i
    cases b : c e.1 <;> simp [gauge,signed,b,pair,shift,pulse,diff]; abel
  by_cases b : i = e.2
  · subst i
    cases h : c e.1 <;> cases k : c e.2 <;> simp_all [gauge,signed,pair,shift,pulse]; abel
  simp [gauge,pair,shift,pulse,a,b]

theorem painted (l : List (V × V)) (conn : Connected l) (root : V) (c : V → Bool)
    (paint : Paint l c) (f : (V → G) → B) :
    Keeps l f ↔ ∀ x y, total (gauge c x) = total (gauge c y) → f x = f y := by
  constructor
  · intro h x y eq
    have a (e) (mem : e ∈ l) : Fixed (f ∘ gauge c) e := by
      intro z g
      have v := h e mem (gauge c z) (signed (c e.1) g)
      have inv : signed (c e.1) (signed (c e.1) g) = g := by cases t : c e.1 <;> simp [signed]
      have u := convertEdge c e (paint e mem) (gauge c z) (signed (c e.1) g)
      rw [twice,inv] at u
      simp only [Function.comp_apply,← u,twice]
      exact v
    simpa only [Function.comp_apply,twice] using
      complete l conn root (f ∘ gauge c) a (gauge c x) (gauge c y) eq
  intro h e mem x g
  apply h
  rw [convertEdge c e (paint e mem),conserved]

omit [Fintype V] in
private theorem across (l : List (V × V)) (f : (V → G) → B) (h : Keeps l f)
    (a b : V) (edge : (a,b) ∈ l ∨ (b,a) ∈ l) (x : V → G) (g : G) :
    f (x + pulse a g) = f (x + pulse b (-g)) := by
  have v : pulse b (-g) = -pulse b g := by funext i; by_cases h : i = b <;> simp [pulse,h]
  rcases edge with e|e
  · have t := h _ e (x+pulse b (-g)) g
    rw [show x+pulse b (-g)+pair (a,b) g = x+pulse a g by rw [v]; unfold pair; dsimp; abel] at t
    exact t
  have t := h _ e (x+pulse b (-g)) g
  rw [show x+pulse b (-g)+pair (b,a) g = x+pulse a g by rw [v]; unfold pair; dsimp; abel] at t
  exact t

omit [Fintype V] in
theorem signLoss (l : List (V × V)) (conn : Connected l) (no : ¬ ∃ c, Paint l c)
    (f : (V → G) → B) (h : Keeps l f) (i : V) (x : V → G) (g : G) :
    f (x + pulse i g) = f (x + pulse i (-g)) := by
  classical
  by_contra ne
  let u (j : V) := f (x+pulse j g)
  let v (j : V) := f (x+pulse j (-g))
  have reach (j : V) : (u j = u i ∧ v j = v i) ∨ (u j = v i ∧ v j = u i) := by
    induction conn i j with
    | refl => exact .inl ⟨rfl,rfl⟩
    | @tail a b _ e ih =>
      have s : u a = v b := across l f h a b e x g
      have t : v a = u b := by simpa [u,v] using across l f h a b e x (-g)
      rw [← s,← t]
      tauto
  apply no
  refine ⟨fun j => decide (u j = u i),?_⟩
  rintro ⟨a,b⟩ mem
  have s : u a = v b := across l f h a b (.inl mem) x g
  change u i ≠ v i at ne
  simp only [ne_eq,decide_eq_decide]
  rcases reach b with q|q <;> grind

theorem unpainted (l : List (V × V)) (conn : Connected l) (root : V) (no : ¬ ∃ c, Paint l c)
    (f : (V → G) → B) :
    Keeps l f ↔ ∀ x y, (∃ g, total x = total y + (g+g)) → f x = f y := by
  constructor
  · intro h x y e
    have fixed (a : V × V) (ha : a ∈ l) : Fixed f a := by
      intro z g
      have neg : pulse a.2 (-g) = -pulse a.2 g := by
        funext j; by_cases b : j = a.2 <;> simp [pulse,b]
      rw [shift,← add_sub_assoc,sub_eq_add_neg,← neg,
        ← signLoss l conn no f h a.2,add_assoc]
      exact h a ha z g
    obtain ⟨g,hg⟩ := e
    have eq : total x = total (write root (g+g) y) := by rw [readout,hg]
    rw [complete l conn root f fixed x _ eq]
    have v := signLoss l conn no f h root (y+pulse root g) g
    have a : pulse root (-g) = -pulse root g := by
      funext j; by_cases b : j = root <;> simp [pulse,b]
    have b : pulse root (g+g) = pulse root g + pulse root g := by
      funext j; by_cases b : j = root <;> simp [pulse,b]
    change f (y+pulse root (g+g)) = _
    rw [b,← add_assoc,v,a]
    simp
  intro h e _ x g
  apply h
  exact ⟨g,by simp [total,pair,pulse,Finset.sum_add_distrib]⟩

theorem oddAlphabet (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) (odd : Odd m)
    (f : (V → ZMod m) → B) (h : Keeps l f) (x y : V → ZMod m) : f x = f y := by
  apply (unpainted l conn root no f).mp h
  obtain ⟨k,hk⟩ := odd
  have z : (m : ZMod m) = 0 := ZMod.natCast_self m
  have z := (congrArg (fun n : ℕ => (n : ZMod m)) hk).symm.trans z
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at z
  refine ⟨-(k : ZMod m) * (total x-total y),?_⟩
  linear_combination (total x-total y) * z

theorem evenAlphabet (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) [NeZero m] (dvd : 2 ∣ m)
    (f : (V → ZMod m) → B) :
    Keeps l f ↔ ∀ x y, ZMod.castHom dvd (ZMod 2) (total x) =
      ZMod.castHom dvd (ZMod 2) (total y) → f x = f y := by
  rw [unpainted l conn root no f]
  constructor
  · intro h x y eq
    let a := total x - total y
    have z : ZMod.castHom dvd (ZMod 2) a = 0 := by rw [show a = _ from rfl,map_sub,eq,sub_self]
    have q : (a.val : ZMod 2) = 0 := by
      rw [← map_natCast (ZMod.castHom dvd (ZMod 2)) a.val,ZMod.natCast_zmod_val]
      exact z
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp q
    apply h
    refine ⟨k,?_⟩
    have t := ZMod.natCast_zmod_val a
    rw [hk,Nat.cast_mul,Nat.cast_ofNat,two_mul] at t
    exact (sub_eq_iff_eq_add'.mp t.symm)
  rintro h x y ⟨g,hg⟩
  apply h
  rw [hg,map_add,map_add]
  have a (z : ZMod 2) : z+z = 0 := by revert z; decide
  rw [a,add_zero]

noncomputable section
variable [Fintype G]
def pass : List (V × V) → ((V → G) → ℝ) → (V → G) → ℝ
  | [], f => f
  | e::l, f => fun x => (∑ g : G, pass l f (x+pair e g)) / Fintype.card G

omit [Fintype V] in
theorem randomizes (l : List (V × V)) (f : (V → G) → ℝ) : Keeps l (pass l f) := by
  induction l with
  | nil => simp [Keeps]
  | cons a l ih =>
    intro e mem x g
    simp only [pass]
    congr 1
    rcases List.mem_cons.mp mem with rfl|h
    · rw [← Equiv.sum_comp (Equiv.addLeft g) (fun b => pass l f (x+pair e b))]
      apply Finset.sum_congr rfl
      intro b _
      change pass l f (x+pair e g+pair e b) = pass l f (x+pair e (g+b))
      congr 1
      funext i
      have add (j : V) : pulse j (g+b) i = pulse j g i + pulse j b i := by
        unfold pulse; split <;> simp
      simp only [pair,Pi.add_apply,add]
      abel
    apply Finset.sum_congr rfl
    intro b _
    rw [add_right_comm,ih e h _ _]

omit [Fintype V] in
theorem retained (l : List (V × V)) (f : (V → G) → ℝ) (h : Keeps l f) : pass l f = f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    rw [pass,ih (fun e mem => h e (by simp [mem]))]
    simp [h a (by simp)]

def SameLaw (l : List (V × V)) (x y : V → G) :=
  ∀ f : (V → G) → ℝ, pass l f x = pass l f y

theorem paintLaw (l : List (V × V)) (conn : Connected l) (root : V) (c : V → Bool)
    (paint : Paint l c) (x y : V → G) :
    SameLaw l x y ↔ total (gauge c x) = total (gauge c y) := by
  classical
  constructor
  · intro eq
    let f (z : V → G) : ℝ := if total (gauge c z) = total (gauge c x) then 1 else 0
    have h := (painted l conn root c paint f).mpr (by intro i j e; simp [f,e])
    have t := eq f
    rw [retained l f h] at t
    by_contra ne
    simp [f,Ne.symm ne] at t
  exact fun h f => (painted l conn root c paint _).mp (randomizes l f) x y h

theorem oddLaw (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) [NeZero m] (odd : Odd m)
    (x y : V → ZMod m) : SameLaw l x y :=
  fun f => oddAlphabet l conn root no m odd _ (randomizes l f) x y

theorem evenLaw (l : List (V × V)) (conn : Connected l) (root : V)
    (no : ¬ ∃ c, Paint l c) (m : ℕ) [NeZero m] (dvd : 2 ∣ m) (x y : V → ZMod m) :
    SameLaw l x y ↔ ZMod.castHom dvd (ZMod 2) (total x) =
      ZMod.castHom dvd (ZMod 2) (total y) := by
  constructor
  · intro eq
    let v (z : V → ZMod m) := ZMod.castHom dvd (ZMod 2) (total z)
    let f (z : V → ZMod m) : ℝ := if v z = v x then 1 else 0
    have h := (evenAlphabet l conn root no m dvd f).mpr (by
      intro i j e; change v i = v j at e; simp [f,e])
    have t := eq f
    rw [retained l f h] at t
    change v x = v y
    by_contra ne
    simp [f,Ne.symm ne] at t
  exact fun h f => (evenAlphabet l conn root no m dvd _).mp (randomizes l f) x y h

theorem uniformClass [DecidableEq B] (l : List (V × V)) (C : (V → G) → B) (keep : Keeps l C)
    (law : ∀ x y, C x = C y → SameLaw l x y) (x : V → G) (f : (V → G) → ℝ) :
    let S := Finset.univ.filter (fun y => C y = C x)
    pass l f x = (∑ y ∈ S, f y) / S.card := by
  classical
  intro S
  let w (y : V → G) : ℝ := if C y = C x then 1 else 0
  have mass (k : List (V × V)) (h : Keeps k C) :
      ∑ y, w y * pass k f y = ∑ y, w y * f y := by
    induction k with
    | nil => rfl
    | cons a k ih =>
      have e (g : G) : ∑ y, w y * pass k f (y+pair a g) = ∑ y, w y * pass k f y := by
        rw [← Equiv.sum_comp (Equiv.addRight (pair a g)) (fun y => w y * pass k f y)]
        apply Finset.sum_congr rfl
        intro y _
        simp [w,h a (by simp)]
      simp only [pass,← mul_div_assoc,Finset.mul_sum]
      rw [← Finset.sum_div,Finset.sum_comm]
      simp_rw [e,ih (fun e mem => h e (by simp [mem]))]
      simp
  have eq : ∑ y ∈ S, pass l f y = ∑ y ∈ S, f y := by
    simpa [S,Finset.sum_filter,w] using mass l keep
  have same : ∑ y ∈ S, pass l f y = S.card * pass l f x := by
    calc
      _ = ∑ _y ∈ S, pass l f x := Finset.sum_congr rfl (fun y hy =>
        law y x (Finset.mem_filter.mp hy).2 f)
      _ = _ := by simp
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨x,by simp [S]⟩
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (same.symm.trans eq))

end
end DeepThought.RecordRing
