import Rigid
namespace DeepThought.Seven
open PackedPhase Twist PhaseCommand Rigid
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩

def code (a b n : ℕ) : Label := 17*a+b-9*n

theorem bit (d : Label) (h : width d = 53) :
    ∃ u v : ℕ, u ≤ 1 ∧ v ≤ 1 ∧ d = code u v 1 := by
  rcases shell d h with rfl|rfl|rfl|rfl
  · exact ⟨1,0,by decide⟩
  · exact ⟨1,1,by decide⟩
  · exact ⟨0,1,by decide⟩
  · exact ⟨0,0,by decide⟩

def inc (g : ℕ → Label) (i : ℕ) := g (i+1) - g i

theorem tally (g : ℕ → Label) (h : ∀ i, width (inc g i) = 53) (n : ℕ) :
    ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ g n - g 0 = code a b n ∧
    ∀ i < n, ∃ u v : ℕ, u ≤ 1 ∧ v ≤ 1 ∧ u ≤ a ∧ v ≤ b ∧
      a+1 ≤ u+n ∧ b+1 ≤ v+n ∧ inc g i = code u v 1 := by
  induction n with
  | zero => exact ⟨0,0,by simp [code]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,e,t⟩ := ih
    obtain ⟨u,v,hu,hv,r⟩ := bit _ (h n)
    refine ⟨a+u,b+v,by omega,by omega,?_,?_⟩
    · unfold inc at r
      rw [← sub_add_sub_cancel (g (n+1)) (g n) (g 0),r,e]
      unfold code; push_cast; ring
    · intro i hi
      by_cases k : i = n
      · subst i; exact ⟨u,v,hu,hv,by omega,by omega,by omega,by omega,r⟩
      obtain ⟨p,q,hp,hq,pa,qb,ap,bq,s⟩ := t i (by omega)
      exact ⟨p,q,hp,hq,by omega,by omega,by omega,by omega,s⟩

theorem corners : ∀ a b : Fin 8, width (code a.val b.val 7) = 72 ↔
    (a.val = 0 ∨ a.val = 7) ∧ (b.val = 0 ∨ b.val = 7) := by decide +kernel

theorem constant (g : ℕ → Label) (h : ∀ i, width (inc g i) = 53)
    (c : width (g 7 - g 0) = 72) (i : ℕ) (hi : i < 7) : inc g i = inc g 0 := by
  obtain ⟨a,b,ha,hb,e,t⟩ := tally g h 7
  rw [e] at c
  have z : (a = 0 ∨ a = 7) ∧ (b = 0 ∨ b = 7) :=
    (corners ⟨a,by omega⟩ ⟨b,by omega⟩).mp c
  obtain ⟨u,v,hu,hv,ua,vb,au,bv,r⟩ := t i hi
  obtain ⟨p,q,hp,hq,pa,qb,ap,bq,s⟩ := t 0 (by decide)
  rw [r,s,show u=p by omega,show v=q by omega]

def atStep (f : Label → Label) (n : ℕ) := f (↑n*8)

theorem chain {r : ℕ} (g : ℕ → Label) (h : ∀ i, width (inc g i) = 53)
    (c : ∀ j < r, width (g (6*j+7) - g (6*j)) = 72)
    (n : ℕ) (hn : n ≤ 6*r) : inc g n = inc g 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j := n / 6
    let t := n % 6
    have eq : 6*j+t = n := by unfold j t; omega
    have b := constant (fun i => g (6*j+i)) (fun i => by
      simp only [inc,← Nat.add_assoc]; exact h (6*j+i)) (c j (by unfold j; omega))
    have z := (b (t+1) (by unfold t; omega)).trans (b t (by unfold t; omega)).symm
    simp only [inc,← Nat.add_assoc,eq] at z
    exact z.trans (ih (by omega))

def test (f : Label → Label) (x k : Label) :=
    |dist (orbit (f (x+k))) (orbit (f x)) - dist (orbit (x+k)) (orbit x)| < 10/29

def Sparse (f : Label → Label) :=
  (∀ x, test f x 8) ∧ ∀ j : Fin 23, test f (↑j.val*48) 56

theorem recoverEdge {f : Label → Label} {x k : Label} (e : test f x k) :
    width (f (x+k) - f x) = width k := by
  unfold test at e
  rw [metric,metric,add_sub_cancel_left,abs_lt] at e
  set m := width (f (x+k) - f x)
  set n := width k
  have a : (m:ℝ) < n + (1:ℝ) := by linarith
  have b : (n:ℝ) < m + (1:ℝ) := by linarith
  have u : m < n+1 := by exact_mod_cast a
  have v : n < m+1 := by exact_mod_cast b
  omega

theorem classify (f : Label → Label) : Sparse f ↔ f ∈ Set.range op := by
  constructor
  · intro h
    have w (x : Label) : width (f (x+8) - f x) = 53 :=
      (recoverEdge (h.1 x)).trans (by decide)
    have hstep (n : ℕ) : width (inc (atStep f) n) = 53 := by
      simpa [inc,atStep,add_mul] using w (↑n*8)
    have partialChord (j : ℕ) (hj : j < 23) :
        width (atStep f (6*j+7) - atStep f (6*j)) = 72 := by
      unfold atStep
      push_cast
      rw [show (6*(j:Label)+7)*8 = j*48+56 by ring,
          show 6*(j:Label)*8 = j*48 by ring]
      exact (recoverEdge (h.2 ⟨j,hj⟩)).trans (by decide)
    have chord (j : ℕ) (hj : j < 24) :
        width (atStep f (6*j+7) - atStep f (6*j)) = 72 := by
      by_cases p : j < 23
      · exact partialChord j p
      have je : j = 23 := by omega
      subst j
      let g := atStep f
      have prefixEq (n : ℕ) (hn : n ≤ 138) : g n = g 0 + (n:Label)*inc g 0 := by
        induction n with
        | zero => simp
        | succ n ih =>
          have u : g (n+1) - g n = inc g 0 := chain g hstep partialChord n (by omega)
          rw [sub_eq_iff_eq_add.mp u,ih (by omega)]
          push_cast; ring
      change width (g 145 - g 138) = 72
      have wrap : g 145 = g 0 := by
        unfold g atStep
        rw [show ((145:ℕ):Label) = ↑(0:ℕ) by decide]
      rw [wrap,prefixEq 138 (by omega)]
      have q : g 0 - (g 0 + (↑(138:ℕ):Label)*inc g 0) = 7*inc g 0 := by
        rw [show (↑(138:ℕ):Label) = -7 by decide]; ring
      rw [q]
      have u : width (inc g 0) = 53 := hstep 0
      rcases shell _ u with a|a|a|a <;> rw [a] <;> decide
    have e (x : Label) : f (x+8) - f x = f 8 - f 0 := by
      let m : Label := x * -18
      have eq : m*8 = x := by
        unfold m
        rw [mul_assoc,show (-18:Label)*8 = 1 by decide,mul_one]
      have t := chain (atStep f) hstep chord m.val (by omega)
      simpa [inc,atStep,add_mul,eq] using t
    obtain ⟨a,ha⟩ : ∃ a : Fin 4, f 8 - f 0 = (17:Label)^a.val * 8 := by
      have z := w 0
      rw [zero_add] at z
      rcases shell _ z with q|q|q|q
      · exact ⟨0,q.trans (by decide)⟩
      · exact ⟨3,q.trans (by decide)⟩
      · exact ⟨2,q.trans (by decide)⟩
      · exact ⟨1,q.trans (by decide)⟩
    apply Set.mem_range.mpr
    refine ⟨(a,f 0),Eq.symm (funext (walk (fun t => f t = op (a,f 0) t) (by simp [op]) ?_))⟩
    intro t ht
    rw [sub_eq_iff_eq_add.mp ((e t).trans ha),ht]
    simp only [op]; ring
  · rintro ⟨c,rfl⟩
    have z (x k : Label) : test (op c) x k := by
      unfold test op
      rw [PhaseCommand.translate,PhaseCommand.translate (17^c.1.val*x),dist_add_right,
        ← turn,← turn,powerDist,sub_self,abs_zero]
      norm_num
    exact ⟨fun x => z x 8, fun j => z _ 56⟩

theorem sharp (x k : Label) (hk : k = 8 ∨ k = 56) :
    |dist (orbit (other (x+k))) (orbit (other x)) - dist (orbit (x+k)) (orbit x)| = 10/29 := by
  rcases hk with h|rfl
  · exact boundary x k (.inl h)
  unfold other
  rw [metric,metric,mul_add,add_sub_cancel_left,add_sub_cancel_left,
    show width (38*56) = 71 by decide,show width 56 = 72 by decide]
  norm_num

end
end DeepThought.Seven
