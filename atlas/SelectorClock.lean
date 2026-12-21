import SelectorAge
namespace DeepThought.SelectorClock
open Finset DeepThought.SelectorReuse DeepThought.SelectorAge
open scoped Classical
noncomputable section
variable {C : Type} [Fintype C]
def slots (N e : ℕ) := N/2 / (2*e+1) + 1

theorem offline (N e : ℕ) (tag : List W → C) (clock : Register → C → ℕ)
    (ok : ∀ x : List W, x.length ≤ N → Nat.dist (clock (reg x) (tag x)) x.length ≤ e) :
    slots N e ≤ Fintype.card C := by
  let w := 2*e+1
  have fit (i : Fin (slots N e)) : i.val*w ≤ N/2 :=
    (Nat.le_div_iff_mul_le (by unfold w; omega : 0 < w)).mp (Nat.le_of_lt_succ i.isLt)
  let f (i : Fin (slots N e)) := tag (sample (N/2) (i.val*w))
  have a (i : Fin (slots N e)) :
      Nat.dist (clock (3^(N/2),4^(N/2),0) (f i)) (N/2+i.val*w) ≤ e := by
    have b := ok (sample (N/2) (i.val*w)) (by rw [age _ _ (fit i)]; have := fit i; omega)
    rw [silent _ _ (fit i),age _ _ (fit i)] at b
    exact b
  have inj : Function.Injective f := by
    have sep (i j : Fin (slots N e)) (lt : i.val < j.val) (eq : f i = f j) : False := by
      have u := a i
      have v := a j
      rw [eq,Nat.dist] at u
      rw [Nat.dist] at v
      have z := Nat.mul_le_mul_right w lt
      rw [Nat.succ_mul] at z
      unfold w at *
      omega
    intro i j eq
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (sep i j l eq).elim
    · exact Fin.ext l
    exact (sep j i l eq.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

def low (s : Register) := (ticks s + 1)/2

theorem offset (N : ℕ) (x : List W) (h : x.length ≤ N) :
    low (reg x) ≤ x.length ∧ x.length - low (reg x) ≤ N/2 := by
  obtain ⟨a,b⟩ := envelope x
  unfold low
  omega

def compress (N e : ℕ) (x : List W) : Fin (slots N e) :=
  ⟨((x.length-low (reg x))/(2*e+1)) % slots N e, Nat.mod_lt _ (Nat.succ_pos _)⟩

def decode (N e : ℕ) (s : Register) (i : Fin (slots N e)) :=
  low s + i.val * (2*e+1) + e

theorem achieves (N e : ℕ) (x : List W) (h : x.length ≤ N) :
    Nat.dist (decode N e (reg x) (compress N e x)) x.length ≤ e := by
  obtain ⟨a,b⟩ := offset N x h
  have d := Nat.div_le_div_right (c := 2*e+1) b
  unfold decode compress
  simp only [slots,Nat.mod_eq_of_lt (Nat.lt_succ_of_le d)]
  have u := Nat.mod_add_div (x.length-low (reg x)) (2*e+1)
  have v := Nat.mod_lt (x.length-low (reg x)) (show 0 < 2*e+1 by omega)
  rw [mul_comm (2*e+1)] at u
  unfold Nat.dist
  omega

variable (tag : List W → C)
def layers : ℕ → Finset (List W)
  | 0 => {[]}
  | n+1 => ((layers n).image (fun x => x ++ [3])) ∪ ((layers n).image (fun x => x ++ [1,2]))

def states (n : ℕ) := (layers n).image tag

theorem envelopeLayer (n : ℕ) (x : List W) (hx : x ∈ layers n) :
    n ≤ x.length ∧ x.length ≤ 2*n ∧ reg x = (3^n,4^n,0) := by
  induction n generalizing x with
  | zero =>
    simp [layers] at hx
    subst x; simp [reg,score]
  | succ n ih =>
    simp only [layers,mem_union,mem_image] at hx
    rcases hx with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩ <;>
      obtain ⟨a,b,c⟩ := ih y hy <;>
      simp only [List.length_append,List.length_cons,List.length_nil] <;>
      refine ⟨by omega,by omega,?_⟩
    · rw [update,c]; simp [write,A,liftB,B,pow_succ]
    rw [show y ++ [1,2] = (y ++ [1]) ++ [2] by simp,update,update,c]
    norm_num [write,A,liftB,B,pow_succ]; ring

theorem shortest (n : ℕ) : ∃ x ∈ layers n, x.length = n := by
  induction n with
  | zero => exact ⟨[],by simp [layers],rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih
    exact ⟨x ++ [3],mem_union_left _ (mem_image_of_mem _ hx),by simp [e]⟩

def Reversible := ∀ n : ℕ, ∃ f g : Equiv.Perm C, ∀ x ∈ layers n,
  tag (x ++ [3]) = f (tag x) ∧ tag (x ++ [1,2]) = g (tag x)

theorem longPath (rev : Reversible tag) (n : ℕ) (c : C) (hc : c ∈ states tag n) :
    ∃ x ∈ layers n, tag x = c ∧ 2*n+1 ≤ x.length + (states tag n).card := by
  induction n generalizing c with
  | zero =>
    simp [states,layers] at hc ⊢
    exact hc.symm
  | succ n ih =>
    obtain ⟨f,g,u⟩ := rev n
    have eq : states tag (n+1) = (states tag n).image f ∪ (states tag n).image g := by
      unfold states
      rw [layers,image_union,image_image,image_image,image_image,image_image]
      exact congrArg₂ (· ∪ ·) (image_congr fun x hx => (u x hx).1)
        (image_congr fun x hx => (u x hx).2)
    have sub : (states tag n).image g ⊆ states tag (n+1) := by rw [eq]; exact subset_union_right
    by_cases b : c ∈ (states tag n).image g
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp b
      obtain ⟨x,hx,rfl,e⟩ := ih d hd
      have a := card_le_card sub
      rw [card_image_of_injective _ g.injective] at a
      refine ⟨x ++ [1,2],mem_union_right _ (mem_image_of_mem _ hx),(u x hx).2,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have a := card_lt_card (show (states tag n).image g ⊂ states tag (n+1) from
      ⟨sub,fun back => b (back hc)⟩)
    rw [card_image_of_injective _ g.injective] at a
    rw [eq] at hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ((mem_union.mp hc).resolve_right b)
    obtain ⟨x,hx,rfl,e⟩ := ih d hd
    refine ⟨x ++ [3],mem_union_left _ (mem_image_of_mem _ hx),(u x hx).1,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem online (rev : Reversible tag) (N e : ℕ) (clock : Register → C → ℕ)
    (ok : ∀ x : List W, x.length ≤ N → Nat.dist (clock (reg x) (tag x)) x.length ≤ e) :
    N/2+1 ≤ Fintype.card C + 2*e := by
  obtain ⟨x,hx,l⟩ := shortest (N/2)
  obtain ⟨y,hy,eq,b⟩ := longPath tag rev (N/2) (tag x) (mem_image_of_mem _ hx)
  obtain ⟨_,_,a⟩ := envelopeLayer _ _ hx
  obtain ⟨_,m,d⟩ := envelopeLayer _ _ hy
  have u := ok x (by omega)
  have v := ok y (by omega)
  rw [a,Nat.dist] at u
  rw [d,eq,Nat.dist] at v
  have := card_le_univ (states tag (N/2))
  omega

def phase (N : ℕ) (x : List W) : ZMod (N/2+1) := x.length

theorem phaseUpdate (N : ℕ) (x : List W) (a : W) :
    phase N (x ++ [a]) = phase N x + 1 := by simp [phase]

theorem rotates (N : ℕ) : Reversible (phase N) := by
  intro n
  refine ⟨Equiv.addRight 1,Equiv.addRight 2,fun x _ => ?_⟩
  simp [phase]

def exactClock (N : ℕ) (s : Register) (c : ZMod (N/2+1)) :=
  low s + (c - (low s : ZMod (N/2+1))).val

theorem exactAge (N : ℕ) (x : List W) (h : x.length ≤ N) :
    exactClock N (reg x) (phase N x) = x.length := by
  obtain ⟨a,b⟩ := offset N x h
  unfold exactClock phase
  rw [← Nat.cast_sub a,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)]
  omega

theorem phaseSize (N : ℕ) : Fintype.card (ZMod (N/2+1)) = N/2+1 := ZMod.card _
end
end DeepThought.SelectorClock
