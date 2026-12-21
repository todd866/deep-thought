import SlipJunction
namespace DeepThought.SlipFeedback
open SlipTransit SlipJunction
noncomputable section

-- A policy can use every output up to and including the current one.
abbrev Policy := (t : ℕ) → (Fin (t+1) → R) → R
def control (p : Policy) (y : PathR) : PathR := fun t => p t (fun j => y j.val)

def strict (F : PathR → PathR) :=
  ∀ (n : ℕ) (x y : PathR), quiet x y n → quiet (F x) (F y) (n+1)

theorem one_more (slot : ℕ) (a : R) (n : ℕ) (u v : PathR)
    (q : quiet u v n) : quiet (driven 0 slot u a) (driven 0 slot v a) (n+1) :=
  masked 0 slot u v n n q (by intros; omega) a

variable (f : ℕ → ℕ) (z : ℕ → R) (i : ℕ)
def plant (u : PathR) := run f u z (i+1)

theorem transit (n : ℕ) (x y : PathR) (q : quiet x y n) :
    quiet (plant f z i x) (plant f z i y) (n+i+1) := by
  induction i with
  | zero => exact one_more _ _ n x y q
  | succ j ih =>
    rw [← Nat.add_assoc n j 1]
    exact one_more _ _ _ _ _ ih

def loop (p : Policy) := plant f z i ∘ control p

theorem causal (p : Policy) : strict (loop f z i p) := by
  intro n x y q
  have pre : quiet (control p x) (control p y) n := by
    intro t ht
    unfold control
    exact congrArg (p t) (funext fun j => q _ (by omega))
  intro t ht
  exact transit f z i n _ _ pre t (by omega)

-- No compactness or limiting axiom is needed. Each finite prefix settles.
def result (F : PathR → PathR) : PathR := fun t => (F^[t+1] (fun _ => 0)) t

theorem stabilizes {F : PathR → PathR} (h : strict F) (n : ℕ) (x y : PathR) :
    quiet (F^[n] x) (F^[n] y) n := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact h n _ _ ih

theorem solves {F : PathR → PathR} (h : strict F) : F (result F) = result F := by
  funext n
  let a : PathR := fun _ => 0
  have pre : quiet (result F) (F^[n] a) n := by
    intro t ht
    have e := stabilizes h (t+1) a (F^[n-(t+1)] a) t (by omega)
    rw [← Function.iterate_add_apply,show t+1+(n-(t+1))=n by omega] at e
    exact e
  have e := h n _ _ pre n (by omega)
  rw [← Function.iterate_succ_apply' F n a] at e
  exact e

theorem unique {F : PathR → PathR} (h : strict F) {x : PathR} (e : F x = x) :
    x = result F := by
  funext t
  have a := stabilizes h (t+1) x (fun _ => 0) t (by omega)
  rw [Function.iterate_fixed e] at a
  exact a

theorem indistinguishable (g : ℕ → ℕ) (hf : valid f) (hg : valid g)
    (hz : clean z) (eq : f i = g i) (p : Policy) :
    result (loop f z i p) = result (loop g z i p) := by
  have e : loop f z i p = loop g z i p := by
    funext y
    exact all_inputs f (control p y) z g hf hg hz i eq
  rw [e]

theorem classification (g : ℕ → ℕ) (hf : valid f) (hg : valid g) (hz : clean z) :
    (∀ p, result (loop f z i p) = result (loop g z i p)) ↔ f i = g i := by
  constructor
  · intro h
    let p : Policy := fun _ _ => 0
    have e := h p
    rw [← solves (causal f z i p),← solves (causal g z i p)] at e
    exact (full_phase f (fun _ => 0) z g hf hg (by unfold low SlipCascade.neutral; decide) hz i).mp e
  · exact indistinguishable f z i g hf hg hz
theorem matchSlot (v : PathR) (b : R) (s t : ℕ) (eq : s%2=t%2) :
    driven 0 s v b = driven 0 t v b := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [driven,ih,jump,eq]

-- A single non-neutral internal preparation with a clean downstream tail.
def startAt (j : ℕ) := 2*((j+f j)/2)
def timeAt (j k : ℕ) := (j+k)+f (j+k)-startAt f j

theorem probe (hf : valid f) (j : ℕ) (u : PathR)
    (hot : ∀ t, t ≤ 1 → ¬low (run f u z j t))
    (tail : ∀ k, low (z (j+k))) (k : ℕ) :
    let w := run f u z (j+k+1)
    let r := timeAt f j k
    onset w (r+1) ∧ w (r+1+1) = w (r+1) := by
  have le (l : ℕ) : startAt f j ≤ j+l+f (j+l) := by
    unfold startAt
    induction l with
    | zero => simp; omega
    | succ l ih =>
      have := hf.2 (j+l)
      rw [← Nat.add_assoc j l 1]
      omega
  induction k with
  | zero =>
    have a : timeAt f j 0 ≤ 1 := by simp [timeAt,startAt]; omega
    have p := rise (run f u z j) (z j) (by simpa using tail 0)
      (timeAt f j 0) (by intros; omega) (hot _ a)
    have e : (j+f j)%2 = timeAt f j 0%2 := by simp [timeAt,startAt]; omega
    simp only [Nat.add_zero,run,matchSlot _ _ _ _ e]
    exact ⟨p.1,p.2.2⟩
  | succ k ih =>
    obtain ⟨⟨pre,hit⟩,hold⟩ := ih
    have a := le k
    have b := le (k+1)
    have c := hf.2 (j+k)
    have delta : timeAt f j (k+1) = timeAt f j k + 1 ∨
        timeAt f j (k+1) = timeAt f j k + 2 := by
      unfold timeAt
      rw [← Nat.add_assoc j k 1] at b ⊢
      omega
    have p := rise (run f u z (j+k+1)) (z (j+(k+1))) (tail (k+1))
      (timeAt f j (k+1)) (by intro t ht he; exact pre t (by omega))
      (by rcases delta with e|e
          · rw [e]; exact hit
          · rw [e,hold]; exact hit)
    have e : (j+(k+1)+f (j+(k+1)))%2 = timeAt f j (k+1)%2 := by
      unfold timeAt startAt; unfold startAt at b; omega
    rw [run,matchSlot _ _ _ _ e]
    exact ⟨p.1,p.2.2⟩
def injectAt (j : ℕ) (l : ℕ) : R := if l+1=j then 0 else z l

theorem fired (j : ℕ) (hj : 0 < j) (u : PathR) (t : ℕ) (ht : t ≤ 1) :
    ¬low (run f u (injectAt z j) j t) := by
  cases j with
  | zero => omega
  | succ j =>
    have a : run f u (injectAt z (j+1)) (j+1) 0 = 0 := by
      simp [run,driven,injectAt]
    interval_cases t
    · rw [a]; unfold low SlipCascade.neutral; decide
    · rw [update,a,zero_add]
      unfold jump force
      split_ifs <;> unfold low SlipCascade.neutral <;> decide

def stamp (m j : ℕ) := 3*m + f m - 2*((j+f ((j+2)/3))/2) + 1

theorem reading (hf : valid f) (hz : clean z) (u : PathR) (m j : ℕ)
    (hj : 0 < j) (hm : j ≤ 3*m) :
    onset (run (grouped f) u (injectAt z j) (3*m+1)) (stamp f m j) := by
  have tail (k : ℕ) : low (injectAt z j (j+k)) := by
    rw [injectAt,ite_eq_right (by omega)]
    exact hz _
  have h := (probe (grouped f) (injectAt z j) (lawful f hf) j u
    (fired _ z j hj u) tail (3*m-j)).1
  simpa only [timeAt,startAt,grouped,Nat.add_sub_of_le hm,
    show (3*m+2)/3=m by omega,stamp] using h

theorem recover_prefix (hf : valid f) (m r : ℕ) (hr : 0 < r) (hm : r ≤ m) :
    2*f r + stamp f m (3*r-1) + stamp f m (3*r) + 6*r =
      2*(3*m+f m+2) := by
  have mono : Monotone f := monotone_nat_of_le_succ (fun j => by have := hf.2 j; omega)
  have := mono hm
  unfold stamp
  rw [show (3*r-1+2)/3=r by omega,show (3*r+2)/3=r by omega]
  omega
-- Pick the member of the pair whose sum with the known count is odd.
def chooseSite (r k : ℕ) := if (3*r+k)%2=1 then 3*r else 3*r-1

theorem adaptive (hf : valid f) (m r : ℕ) (hr : 0 < r) (hm : r ≤ m) :
    let k := f (r-1)
    let j := chooseSite r k
    0 < j ∧ j ≤ 3*m ∧
    stamp f m j + j + k + 2*(f r-k) = 3*m+f m+2 := by
  have mono : Monotone f := monotone_nat_of_le_succ (fun j => by have := hf.2 j; omega)
  have := mono hm
  have b := hf.2 (r-1)
  rw [Nat.sub_add_cancel hr] at b
  dsimp only [chooseSite,stamp]
  split
  · rw [show (3*r+2)/3=r by omega]; omega
  · rw [show (3*r-1+2)/3=r by omega]; omega
end
end DeepThought.SlipFeedback
