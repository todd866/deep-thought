import RingPulse
namespace DeepThought.RingAsync
open DeepThought.RingRelax DeepThought.RingPulse
noncomputable section

structure Cell where
  tag : ℕ
  now : ℝ
  old : ℝ
  log : Meter

def ready (s : ℕ → Cell) (i : ℕ) : Prop :=
  (s (i-1)).tag ≠ ((s i).tag + 2)%3 ∧ (s (i+1)).tag ≠ ((s i).tag + 2)%3

def fire (a b : Cell) : Cell :=
  let v := (a.now + if a.tag = b.tag then b.now else b.old)/2
  ⟨(a.tag+1)%3,v,a.now,feed a.log v⟩

def attempt (s : ℕ → Cell) (i : ℕ) : ℕ → Cell := by
  classical
  exact if ready s i then Function.update s i (fire (s i) (s (i+1))) else s

abbrev Depth := ℕ → ℕ
def render (x : Profile) (d : Depth) (i : ℕ) : Cell :=
  ⟨d i % 3,flow x (d i) i,flow x (d i-1) i,meter x i (d i)⟩

def smooth (d : Depth) := ∀ i, d i ≤ d (i+1)+1 ∧ d (i+1) ≤ d i+1
def low (d : Depth) (i : ℕ) := d i ≤ d (i-1) ∧ d i ≤ d (i+1)
def bump (d : Depth) (i : ℕ) : Depth := by
  classical
  exact if low d i then Function.update d i (d i+1) else d

theorem tagTest (x : Profile) (d : Depth) (h : smooth d) (i : ℕ) :
    ready (render x d) i ↔ low d i := by
  have a := h i
  have b := h (i-1)
  simp only [ready,render,low]
  cases i with
  | zero => simp only [Nat.zero_sub] at *; omega
  | succ i => simp only [Nat.succ_sub_one] at *; omega

theorem safe (d : Depth) (h : smooth d) (i : ℕ) : smooth (bump d i) := by
  classical
  unfold bump
  split
  next u =>
    intro j
    have a := h j
    unfold low at u
    simp only [Function.update_apply]
    split_ifs with e f g
    · omega
    · subst i; omega
    · subst i; simp at u; omega
    · exact a
  next => exact h

theorem simulation (x : Profile) (d : Depth) (h : smooth d) (i : ℕ) :
    attempt (render x d) i = render x (bump d i) := by
  classical
  unfold attempt bump
  rw [tagTest x d h]
  split
  next u =>
    funext j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      have a := h i
      unfold low at u
      have r : (if d i % 3 = d (i+1) % 3 then flow x (d (i+1)) (i+1)
          else flow x (d (i+1)-1) (i+1)) = flow x (d i) (i+1) := by
        split
        · rw [show d (i+1) = d i by omega]
        · rw [show d (i+1)-1 = d i by omega]
      simp only [render,fire,Function.update_self,Nat.add_sub_cancel,meter,flow,step]
      erw [r]
      congr 1
      omega
    · simp [render,e]
  next => rfl

def depth (pick : ℕ → ℕ) : ℕ → Depth
  | 0 => fun _ => 0
  | n+1 => bump (depth pick n) (pick n)

def execute (x : Profile) (pick : ℕ → ℕ) : ℕ → ℕ → Cell
  | 0 => render x (fun _ => 0)
  | n+1 => attempt (execute x pick n) (pick n)

theorem invariant (x : Profile) (pick : ℕ → ℕ) (n : ℕ) :
    smooth (depth pick n) ∧ execute x pick n = render x (depth pick n) := by
  induction n with
  | zero => exact ⟨fun _ => by simp [depth],rfl⟩
  | succ n ih =>
    rw [depth,execute,ih.2,simulation x _ ih.1]
    exact ⟨safe _ ih.1 _,rfl⟩

theorem agreement (x : Profile) (p q : ℕ → ℕ) (m n i : ℕ)
    (h : depth p m i = depth q n i) : execute x p m i = execute x q n i := by
  rw [(invariant x p m).2,(invariant x q n).2]
  simp only [render,h]

def fair (pick : ℕ → ℕ) := ∀ i m, ∃ n ≥ m, pick n = i

theorem monoDepth (p : ℕ → ℕ) (i : ℕ) : Monotone (fun n => depth p n i) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [depth,bump]
  split
  · simp only [Function.update_apply]; split <;> subst_vars <;> omega
  · exact le_rfl

theorem progress (p : ℕ → ℕ) (hp : fair p) (k i : ℕ) :
    ∃ n, k ≤ depth p n i := by
  induction k generalizing i with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨l,hl⟩ := ih (i-1)
    obtain ⟨m,hm⟩ := ih i
    obtain ⟨r,hr⟩ := ih (i+1)
    obtain ⟨n,hn,e⟩ := hp i (l+m+r)
    have a : k ≤ depth p n (i-1) := hl.trans (monoDepth p (i-1) (by omega : l ≤ n))
    have b : k ≤ depth p n i := hm.trans (monoDepth p i (by omega : m ≤ n))
    have c : k ≤ depth p n (i+1) := hr.trans (monoDepth p (i+1) (by omega : r ≤ n))
    by_cases u : k = depth p n i
    · refine ⟨n+1,?_⟩
      have v : low (depth p n) i := by unfold low; omega
      simp [depth,e,bump,v,u]
    · exact ⟨n,by omega⟩

theorem hits (p : ℕ → ℕ) (hp : fair p) (k i : ℕ) :
    ∃ n, depth p n i = k := by
  obtain ⟨n,h⟩ := progress p hp k i
  induction n with
  | zero => exact ⟨0,by simp only [depth] at *; omega⟩
  | succ n ih =>
    by_cases u : k ≤ depth p n i
    · exact ih u
    · refine ⟨n+1,?_⟩
      have b : depth p (n+1) i ≤ depth p n i + 1 := by
        simp only [depth,bump]
        split
        · simp only [Function.update_apply]; split <;> subst_vars <;> omega
        · omega
      omega

theorem registered (x : Profile) (B c : ℝ) (h : RingRate.tracks x B c) (hc : 0 < c)
    (p : ℕ → ℕ) (hp : fair p) (i m : ℕ) :
    ∃ n > m, (execute x p m i).log.count < (execute x p n i).log.count := by
  obtain ⟨k,hk⟩ := (live x B c h).mp hc
  have a := hk (depth p m i) i
  have pos : 0 < k := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at a
  obtain ⟨n,hn⟩ := hits p hp (depth p m i + k) i
  refine ⟨n,?_,?_⟩
  · by_contra! e
    have u : depth p n i ≤ depth p m i := monoDepth p i e
    omega
  · rw [(invariant x p m).2,(invariant x p n).2]
    simp only [render,hn]
    unfold ticks at a
    exact_mod_cast a

/-- A stateless two-tag comparison cannot recognise this readiness relation. -/
theorem twoTagsFail (tag : ℕ → Bool) (test : Bool → Bool → Prop)
    (ok : ∀ a b : ℕ, a ≤ b+1 → b ≤ a+1 → (test (tag a) (tag b) ↔ a ≤ b)) : False := by
  have diff (i : ℕ) : tag i ≠ tag (i+1) := by
    intro eq
    have u := (ok (i+1) i (by omega) (by omega)).not.mpr (by omega)
    rw [← eq] at u
    exact u ((ok i i (by omega) (by omega)).mpr le_rfl)
  have ne : tag 0 ≠ tag 2 := by
    intro eq
    have u := (ok 1 0 (by decide) (by decide)).not.mpr (by decide)
    rw [eq] at u
    exact u ((ok 1 2 (by decide) (by decide)).mpr (by decide))
  have a : tag 0 ≠ tag 1 := diff 0
  have b : tag 1 ≠ tag 2 := diff 1
  revert a b ne
  cases tag 0 <;> cases tag 1 <;> cases tag 2 <;> decide

theorem exampleFair : fair (fun n => (Nat.unpair n).1) := by
  intro i m
  exact ⟨Nat.pair i m,Nat.right_le_pair i m,by simp⟩

end
end DeepThought.RingAsync
