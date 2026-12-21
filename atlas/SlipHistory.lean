import SlipSignal
namespace DeepThought.SlipHistory
open Finset SlipSwitch SlipGate SlipThreshold SlipHelpers SlipSignal
open SlipLift (X region base)
noncomputable section

/-- Two evaluations of one event graph. Only the root may change without
a changed input. There is no rank function or synchronising clock. -/
structure Network (I : Type) (σ : Equiv.Perm I) where
  Event : Type
  Value : Type
  parent : Event → Event → Prop
  wf : WellFounded parent
  loc : Event → I
  near : ∀ {e f}, parent e f →
    loc f = σ.symm (loc e) ∨ loc f = loc e ∨ loc f = σ (loc e)
  root : Event
  run : Event → Value
  ref : Event → Value
  agree : ∀ e, e ≠ root → (∀ p, parent p e → run p = ref p) → run e = ref e
  out : I → Event
  here : ∀ j, loc (out j) = j
  read : I → Value → ℝ
  nonneg : ∀ j, 0 ≤ read j (ref (out j))

variable {I : Type} {σ : Equiv.Perm I} (N : Network I σ)

def Changed (e : N.Event) := N.run e ≠ N.ref e
def Edge (e f : N.Event) := N.parent e f ∧ Changed N e ∧ Changed N f

inductive Chain {A : Type} (r : A → A → Prop) (x : A) : A → ℕ → Prop where
  | zero : Chain r x x 0
  | next {y z d} : Chain r x y d → r y z → Chain r x z (d+1)

theorem trace (e : N.Event) (c : Changed N e) : ∃ d, Chain (Edge N) N.root e d := by
  induction e using N.wf.induction with
  | h e ih =>
    by_cases he : e = N.root
    · subst e; exact ⟨0,.zero⟩
    have ex : ∃ p, N.parent p e ∧ Changed N p := by
      by_contra! h
      exact c (N.agree e he (fun p hp => by simpa [Changed] using h p hp))
    obtain ⟨p,hp,cp⟩ := ex
    obtain ⟨d,t⟩ := ih p hp cp
    exact ⟨d+1,.next t ⟨hp,cp,c⟩⟩

theorem displacement {e : N.Event} {d : ℕ} (p : Chain (Edge N) N.root e d) :
    ∃ k : ℤ, -(d:ℤ) ≤ k ∧ k ≤ (d:ℤ) ∧ (σ^k) (N.loc N.root) = N.loc e := by
  induction p with
  | zero => exact ⟨0,by simp⟩
  | @next y z d _ step ih =>
    obtain ⟨k,l,r,g⟩ := ih
    rcases N.near step.1 with a|a|a
    · refine ⟨-1+k,by omega,by omega,?_⟩
      rw [zpow_add,zpow_neg_one,Equiv.Perm.mul_apply,g,a]; rfl
    · exact ⟨k,by omega,by omega,g.trans a.symm⟩
    · refine ⟨1+k,by omega,by omega,?_⟩
      rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,g,a]

variable [DecidableEq I] [Fintype I]

def background := ∑ j, N.read j (N.ref (N.out j))
def observed (j : I) := N.read j (N.run (N.out j))

theorem witness [Nonempty I] :
    ∃ j d, (d = 0 ∨ Chain (Edge N) N.root (N.out j) d) ∧
      (∑ k ∈ (cone σ (N.loc N.root) d)ᶜ, observed N k) ≤ background N := by
  classical
  have ex (j : I) : ∃ d : ℕ, (d=0 ∨ Chain (Edge N) N.root (N.out j) d) ∧
      (Changed N (N.out j) → Chain (Edge N) N.root (N.out j) d) := by
    by_cases h : Changed N (N.out j)
    · obtain ⟨d,t⟩ := trace N _ h
      exact ⟨d,Or.inr t,fun _ => t⟩
    exact ⟨0,Or.inl rfl,fun u => False.elim (h u)⟩
  choose d hd using ex
  obtain ⟨j,_,mx⟩ := exists_max_image univ d univ_nonempty
  refine ⟨j,d j,(hd j).1,?_⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((cone σ (N.loc N.root) (d j))ᶜ)) (fun k _ _ => N.nonneg k))
  apply sum_le_sum
  intro k hk
  have eq : N.run (N.out k) = N.ref (N.out k) := by
    by_contra c
    obtain ⟨a,l,r,g⟩ := displacement N ((hd k).2 c)
    have u := mx k (mem_univ k)
    exact mem_compl.mp hk (mem_image.mpr ⟨a,mem_Icc.mpr (by constructor <;> omega),
      g.trans (N.here k)⟩)
  unfold observed
  rw [eq]

section Count
variable {A : Type} {r : A → A → Prop} {x y : A} {d : ℕ}

def Silent (r : A → A → Prop) (stamp : A → ℕ) (e f : A) :=
  r e f ∧ stamp e = stamp f

def Block (r : A → A → Prop) (stamp : A → ℕ) (x y : A) (d k : ℕ) :=
  ∃ u v l m, Chain r x u l ∧ Chain (Silent r stamp) u v k ∧
    Chain r v y m ∧ l+k+m=d

private theorem tally (p : Chain r x y d) (stamp : A → ℕ)
    (mono : ∀ u v, r u v → stamp u ≤ stamp v) :
    ∃ k t, Block r stamp x y d k ∧ t ≤ k ∧
      (∃ v l, Chain r x v l ∧ Chain (Silent r stamp) v y t ∧ l+t=d) ∧
      d ≤ (stamp y - stamp x)*(k+1) + t := by
  induction p with
  | zero =>
    exact ⟨0,0,⟨x,x,0,0,.zero,.zero,.zero,rfl⟩,le_rfl,⟨x,0,.zero,.zero,rfl⟩,by simp⟩
  | @next y z d prev e ih =>
    obtain ⟨k,t,⟨u,v,l,m,a,b,c,g⟩,le,⟨w,q,f,h,j⟩,bound⟩ := ih
    have block : Block r stamp x z (d+1) k :=
      ⟨u,v,l,m+1,a,b,.next c e,by omega⟩
    rcases (mono y z e).eq_or_lt with eq|lt
    · have more : Chain (Silent r stamp) w z (t+1) := .next h ⟨e,eq⟩
      have best : Block r stamp x z (d+1) (max k (t+1)) := by
        rcases le_total (t+1) k with s|s
        · rw [max_eq_left s]; exact block
        rw [max_eq_right s]; exact ⟨w,z,q,0,f,more,.zero,by omega⟩
      refine ⟨_,t+1,best,le_max_right _ _,⟨w,q,f,more,by omega⟩,?_⟩
      rw [← eq]
      have bigger := Nat.mul_le_mul_left (stamp y - stamp x)
        (Nat.add_le_add_right (le_max_left k (t+1)) 1)
      omega
    · have before : stamp x ≤ stamp y := by
        clear g a b c h f j le bound block e lt
        induction prev with
        | zero => exact le_rfl
        | next _ step hprev => exact hprev.trans (mono _ _ step)
      refine ⟨k,0,block,Nat.zero_le _,⟨z,d+1,.next prev e,.zero,rfl⟩,?_⟩
      have bigger := Nat.mul_le_mul_right (k+1)
        (show stamp y - stamp x + 1 ≤ stamp z - stamp x by omega)
      rw [Nat.add_mul,one_mul] at bigger
      omega

theorem silent_block (p : Chain r x y d) (stamp : A → ℕ)
    (mono : ∀ u v, r u v → stamp u ≤ stamp v) :
    ∃ k, Block r stamp x y d k ∧ d+1 ≤ (stamp y - stamp x + 1)*(k+1) := by
  obtain ⟨k,t,h,g,_,b⟩ := tally p stamp mono
  refine ⟨k,h,?_⟩
  rw [Nat.add_mul,one_mul]
  omega

theorem elapsed (p : Chain r x y d) (stamp : A → ℝ) (τ : ℝ)
    (latency : ∀ u v, r u v → τ ≤ stamp v - stamp u) :
    d*τ ≤ stamp y - stamp x := by
  induction p with
  | zero => simp
  | next _ step ih => push_cast; linarith [latency _ _ step]
end Count

variable {n : ℕ} [NeZero n] {a b ε : ℝ}

theorem causal (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t i, |oddW (γ t) i| = 1/2 ∧
      ∀ M : Network (Sites n) around, observed M = signal (γ t) →
        background M < required a b →
        ∃ j d, Chain (Edge M) M.root (M.out j) d ∧
          (required a b - background M)^2 ≤ 2*d*ε := by
  obtain ⟨t,i,hi,h⟩ := depth hn ha hb γ budget
  refine ⟨t,i,hi,?_⟩
  intro M eq low
  obtain ⟨j,d,p,left⟩ := witness M
  rw [eq] at left
  have g := (h (M.loc M.root) d (background M) low ((criterion _ _ _ _).mpr left)).2
  refine ⟨j,d,?_,g⟩
  rcases p with z|z
  · rw [z] at g
    have s := sq_pos_of_pos (sub_pos.mpr low)
    norm_num at g
    linarith
  exact z

theorem registration (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t, ∀ M : Network (Sites n) around, observed M = signal (γ t) →
      background M < required a b →
      ∃ j d, Chain (Edge M) M.root (M.out j) d ∧
        ∀ stamp : M.Event → ℕ, (∀ u v, M.parent u v → stamp u ≤ stamp v) →
        ∃ k, Block (Edge M) stamp M.root (M.out j) d k ∧
          (required a b - background M)^2 + 2*ε ≤
          2*((stamp (M.out j) - stamp M.root + 1 : ℕ):ℝ)*(k+1)*ε := by
  obtain ⟨t,_,_,h⟩ := causal hn ha hb γ budget
  refine ⟨t,?_⟩
  intro M eq low
  obtain ⟨j,d,c,bound⟩ := h M eq low
  refine ⟨j,d,c,?_⟩
  intro stamp mono
  obtain ⟨k,p,g⟩ := silent_block c stamp (fun u v e => mono u v e.1)
  refine ⟨k,p,?_⟩
  have gr : (d:ℝ)+1 ≤ ((stamp (M.out j) - stamp M.root + 1 : ℕ):ℝ)*(k+1) := by
    exact_mod_cast g
  have path : JoinedIn (region n a b (base n a b) (1/4+ε)) (center (start n)) (center (finish n)) := ⟨γ,budget⟩
  have ep : 0 ≤ ε := by linarith [SlipLift.necessary path]
  linarith only [bound,mul_le_mul_of_nonneg_right gr ep]
end
end DeepThought.SlipHistory
