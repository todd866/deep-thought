import SlipEvents
namespace DeepThought.SlipDial
open SlipWire SlipEvents
open SlipReturn (Wire)
noncomputable section

-- k events and S silent updates. At event i the silent prefix is x i.
abbrev History (k S : ℕ) := Fin k →o Fin (S+1)
variable {k S N : ℕ} {A : Type}

def read (tag : ℕ → A) (x : History k S) (i : Fin k) :=
  tag (i.val + (x i).val)

def pivot (i : Fin k) (v : Fin (S+1)) : History k S where
  toFun j := if j < i then 0 else if j = i then v else Fin.last S
  monotone' := by
    intro a b h
    dsimp only
    split_ifs <;> simp only [Fin.le_def,Fin.val_last,Fin.val_zero] <;> omega

theorem formula (i j : Fin k) (v : Fin (S+1)) :
    pivot i v j = if j < i then 0 else if j = i then v else Fin.last S := rfl

theorem atPivot (i : Fin k) (v : Fin (S+1)) : pivot i v i = v := by
  simp [formula]

theorem criterion (tag : ℕ → A) :
    Function.Injective (read (k:=k) (S:=S) tag) ↔
      ∀ i : Fin k, Function.Injective (fun v : Fin (S+1) => tag (i.val + v.val)) := by
  constructor
  · intro h i v w e
    have eq : pivot i v = pivot i w := by
      apply h
      funext j
      by_cases b : j = i
      · subst j
        simpa only [read,atPivot] using e
      · simp [read,formula,b]
    exact (atPivot i v).symm.trans ((congrArg (fun f : History k S => f i) eq).trans (atPivot i w))
  · intro h x y e
    ext1
    funext i
    exact h i (congrFun e i)

theorem alphabet [Fintype A] (hk : 0 < k) (tag : ℕ → A)
    (h : Function.Injective (read (k:=k) (S:=S) tag)) :
    S+1 ≤ Fintype.card A := by
  simpa using Fintype.card_le_of_injective _ ((criterion tag).mp h ⟨0,hk⟩)

theorem threshold (hk : 0 < k) (p : ℕ) [NeZero p] :
    Function.Injective (read (k:=k) (S:=S) (fun t => t % p)) ↔ S < p := by
  rw [criterion]
  constructor
  · intro h
    by_contra! small
    have e : (0 : Fin (S+1)) = ⟨p,by omega⟩ :=
      h ⟨0,hk⟩ (by simp)
    have := congrArg Fin.val e
    simp at this
    exact NeZero.ne p this.symm
  · intro big i v w e
    have a : i.val + v.val ≡ i.val + w.val [MOD p] := e
    have b : v.val % p = w.val % p := Nat.ModEq.add_left_cancel' i.val a
    rw [Nat.mod_eq_of_lt (by omega : v.val < p),Nat.mod_eq_of_lt (by omega : w.val < p)] at b
    exact Fin.ext b

def time (j : Fin N × Bool) := 2*j.1.val + if j.2 then 1 else 0

def realizes (u : Wire N) (a : Prep N) (x : History k S) :=
  ∀ j, j ∈ events u a ↔ ∃ i, time j = i.val + (x i).val

theorem physical [NeZero N] (u : Wire N) (x : History k S) :
    ∃! a, realizes u a x := by
  classical
  let s := Finset.univ.filter fun j : Fin N × Bool => ∃ i : Fin k, time j = i.val + (x i).val
  obtain ⟨a,ha⟩ := (complete u).2 s
  refine ⟨a,fun j => by simp [ha,s],?_⟩
  intro b hb
  apply (complete u).1
  ext j
  simp [ha,s,hb j]
def resolves (u : Wire N) (k S : ℕ) (tag : ℕ → A) :=
  ∀ (a b : Prep N) (x y : History k S), realizes u a x → realizes u b y →
    read tag x = read tag y → a = b

theorem bridge [NeZero N] (u : Wire N) (size : k+S = 2*N) (tag : ℕ → A) :
    resolves u k S tag ↔ Function.Injective (read (k:=k) (S:=S) tag) := by
  constructor
  · intro h
    apply (criterion tag).mpr
    intro i v w e
    obtain ⟨a,ha,_⟩ := physical u (pivot i v)
    obtain ⟨b,hb,_⟩ := physical u (pivot i w)
    have ab : a=b := by
      apply h a b _ _ ha hb
      funext j
      by_cases c : j=i
      · subst j
        simpa only [read,atPivot] using e
      · simp [read,formula,c]
    subst b
    let t := i.val + v.val
    let j : Fin N × Bool := (⟨t/2,by omega⟩,decide (t%2=1))
    have tj : time j = t := by
      simp [time,j]
      split <;> omega
    have mem := (ha j).mpr ⟨i,by rw [atPivot]; exact tj⟩
    obtain ⟨l,el⟩ := (hb j).mp mem
    rw [tj,formula] at el
    split_ifs at el <;> (try simp only [Fin.val_zero,Fin.val_last] at el) <;> omega
  · intro h a b x y ha hb e
    obtain rfl := h e
    apply (complete u).1
    ext j
    exact (ha j).trans (hb j).symm

theorem rotor_threshold [NeZero N] (u : Wire N) (size : k+S = 2*N)
    (hk : 0 < k) (p : ℕ) [NeZero p] :
    resolves u k S (fun t => t % p) ↔ S < p :=
  (bridge u size _).trans (threshold hk p)
-- An unobserved common offset defeats even an unbounded reference.
theorem unknown_origin [NeZero N] (u : Wire N) (hk : 0 < k) (hs : 0 < S)
    (size : k+S = 2*N) (tag : ℕ → A) :
    ∃ (a b : Prep N) (x y : History k S), a ≠ b ∧ realizes u a x ∧ realizes u b y ∧
      read (fun t => tag (t+1)) x = read tag y := by
  let x : History k S := ⟨fun _ => 0,fun _ _ _ => le_rfl⟩
  let y : History k S := ⟨fun _ => ⟨1,by omega⟩,fun _ _ _ => le_rfl⟩
  obtain ⟨a,ha,_⟩ := physical u x
  obtain ⟨b,hb,_⟩ := physical u y
  refine ⟨a,b,x,y,?_,ha,hb,?_⟩
  · intro ab
    subst b
    let j : Fin N × Bool := (0,false)
    have m := (ha j).mpr ⟨⟨0,hk⟩,rfl⟩
    obtain ⟨i,e⟩ := (hb j).mp m
    change 0 = i.val + 1 at e
    omega
  · funext i
    rfl
end
end DeepThought.SlipDial
