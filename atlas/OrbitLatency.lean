import Mathlib
namespace DeepThought.OrbitLatency
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G]
abbrev Reader (G : Type*) := (ℕ → G) → ℕ → Bool
def legal (b δ : G) (w : ℕ → G) :=
  ∀ t, w (t+1) = w t + b ∨ w (t+1) = w t + b + δ

def prefixEq (S : Reader G) (u v : ℕ → G) (t : ℕ) :=
  ∀ i, 0 < i → i ≤ t → S u i = S v i

-- At time t only the current phase and bits through t-D are available.
def allowed (a b δ : G) (D : ℕ) (S : Reader G) :=
  ∀ u v t, legal b δ u → legal b δ v → u 0 = a → v 0 = a → 0 < t → prefixEq S u v (t-D) → u t = v t → S u t = S v t

def clear (δ : G) (D : ℕ) := ∀ k : ℕ, k ≤ D → k%2=1 → k • δ ≠ 0

def label (δ : G) (D : ℕ) (x : G) : Bool :=
  decide (∃ i : ℕ, i ≤ D ∧ i%2=0 ∧ i • δ = x)

variable (b δ : G) (D : ℕ)

theorem parity (ok : clear δ D) (i : ℕ) (hi : i ≤ D) :
    label δ D (i • δ) = decide (i%2=0) := by
  unfold label
  suffices (∃ j : ℕ, j ≤ D ∧ j%2=0 ∧ j • δ = i • δ) ↔ i%2=0 by simp [this]
  constructor
  · rintro ⟨j,hj,e,h⟩
    by_contra bad
    rcases le_total i j with l|l
    · apply ok (j-i) (by omega) (by omega)
      suffices (j-i) • δ + i • δ = 0 + i • δ from add_right_cancel this
      rw [← add_nsmul,Nat.sub_add_cancel l,zero_add,h]
    · apply ok (i-j) (by omega) (by omega)
      suffices (i-j) • δ + j • δ = 0 + j • δ from add_right_cancel this
      rw [← add_nsmul,Nat.sub_add_cancel l,zero_add,h]
  · exact fun e => ⟨i,hi,e,rfl⟩

theorem displacement (w : ℕ → G) (hw : legal b δ w) (r n : ℕ) :
    ∃ i : ℕ, i ≤ n ∧ w (r+n) = w r + n • b + i • δ := by
  induction n with
  | zero => exact ⟨0,by omega,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,e⟩ := ih
    rcases hw (r+n) with p|p
    · exact ⟨i,by omega,by rw [← Nat.add_assoc,p,e,succ_nsmul]; abel⟩
    · exact ⟨i+1,by omega,by rw [← Nat.add_assoc,p,e,succ_nsmul,succ_nsmul]; abel⟩

def ask (w : ℕ → G) (t : ℕ) :=
  label δ D (w t - (w (t-D) + (t-(t-D)) • b))

theorem unique (pos : 0 < D) (ok : clear δ D) (u v : ℕ → G)
    (hu : legal b δ u) (hv : legal b δ v) (init : u 0 = v 0)
    (n : ℕ) (eq : prefixEq (ask b δ D) u v n) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact init
    | succ t =>
      let r := t+1-D
      have hr : r ≤ t := by unfold r; omega
      have prev (j : ℕ) (hj : j ≤ t) : u j = v j :=
        ih j (by omega) (fun i hi h => eq i hi (by omega))
      obtain ⟨i,hi,p⟩ := displacement b δ u hu r (t-r)
      rw [show r+(t-r)=t by omega] at p
      let z := u r + (t+1-r) • b
      have base : u t + b = z + i • δ := by
        unfold z
        rw [p,show t+1-r=t-r+1 by omega,succ_nsmul]; abel
      have sep : label δ D (u t+b-z) ≠ label δ D (u t+b+δ-z) := by
        rw [base,show z+i • δ+δ-z=(i+1) • δ by rw [succ_nsmul]; abel,
          show z+i • δ-z=i • δ by abel,
          parity δ D ok i (by unfold r at *; omega),
          parity δ D ok (i+1) (by unfold r at *; omega)]
        simp only [ne_eq,decide_eq_decide]; omega
      have q := eq (t+1) (by omega) le_rfl
      unfold ask at q
      rw [← prev (t+1-D) hr] at q
      have h := hv t
      rw [← prev t le_rfl] at h
      rcases hu t with m|m <;> rcases h with l|l <;> rw [m,l] at q ⊢
      · exact (sep q).elim
      · exact (sep q.symm).elim

variable (a : G)
def lossless (a b δ : G) (S : Reader G) :=
  ∀ u v, legal b δ u → legal b δ v → u 0 = a → v 0 = a →
    (∀ t, 0 < t → S u t = S v t) → u = v

theorem works (pos : 0 < D) (ok : clear δ D) :
    allowed a b δ D (ask b δ D) ∧ lossless a b δ (ask b δ D) := by
  constructor
  · intro u v t hu hv p q _ past eq
    unfold ask
    rw [eq,unique b δ D pos ok u v hu hv (p.trans q.symm) _ past]
  · intro u v hu hv p q eq
    funext n
    exact unique b δ D pos ok u v hu hv (p.trans q.symm) n (fun i h _ => eq i h)

theorem clash (c : G → Bool) (k : ℕ) (odd : k%2=1) (ret : k • δ = 0) :
    ∃ i < k, c (a+i • δ) = c (a+(i+1) • δ) := by
  by_contra! h
  have alt (i : ℕ) (hi : i ≤ k) : c (a+i • δ) = if i%2=0 then c a else !(c a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have p := Bool.eq_not_of_ne (Ne.symm (h i hi))
      rw [p,ih (by omega)]
      split_ifs <;> first | omega | simp
  have p := alt k le_rfl
  rw [ret,add_zero,odd] at p
  cases q : c a <;> simp [q] at p

def pulse (i n t : ℕ) : G :=
  a + t • b + (min i t) • δ + if n ≤ t then δ else 0

theorem validPulse (i n : ℕ) (hn : i < n) : legal b δ (pulse b δ a i n) := by
  intro t
  unfold pulse
  rw [succ_nsmul]
  by_cases p : t < i
  · rw [min_eq_right (by omega : t+1≤ i),min_eq_right p.le,succ_nsmul,
      ite_eq_right (by omega : ¬n≤t+1),ite_eq_right (by omega : ¬n≤t)]
    right; abel
  rw [min_eq_left (by omega : i≤t+1),min_eq_left (by omega : i≤t)]
  split_ifs <;> first | omega | (left; solve | abel) | (right; abel)

theorem obstruction (nz : δ ≠ 0) (S : Reader G) (hs : allowed a b δ D S)
    (k : ℕ) (hk : k ≤ D) (odd : k%2=1) (ret : k • δ = 0) :
    ¬lossless a b δ S := by
  let c (x : G) := decide (∃ w, legal b δ w ∧ w 0 = a ∧ w k = x ∧ S w k = true)
  have bit (w : ℕ → G) (hw : legal b δ w) (init : w 0 = a) : c (w k) = S w k := by
    apply Bool.eq_iff_iff.mpr
    simp only [c,decide_eq_true_eq]
    constructor
    · rintro ⟨v,hv,j,e,p⟩
      exact (hs v w k hv hw j init (by omega) (by intro t ht h; omega) e).symm.trans p
    · exact fun p => ⟨w,hw,init,rfl,p⟩
  obtain ⟨i,hi,col⟩ := clash δ (a+k • b) c k odd ret
  let u := pulse b δ a i (k+1)
  let v := pulse b δ a i k
  have hu : legal b δ u := validPulse b δ a i _ (by omega)
  have hv : legal b δ v := validPulse b δ a i _ hi
  have iu : u 0 = a := by simp [u,pulse]
  have iv : v 0 = a := by simp [v,pulse,show k≠0 by omega]
  have ek : S u k = S v k := by
    rw [← bit u hu iu,← bit v hv iv]
    simpa [u,v,pulse,min_eq_left hi.le,succ_nsmul,add_assoc] using col
  have bits (t : ℕ) (ht : 0 < t) : S u t = S v t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases e : t=k
      · subst t; exact ek
      apply hs u v t hu hv iu iv ht
      · intro j hj h; exact ih j (by omega) hj
      · unfold u v pulse; split_ifs <;> first | omega | rfl
  intro hl
  have e := congrFun (hl u v hu hv iu iv bits) k
  simp [u,v,pulse,nz] at e

theorem criterion (pos : 0 < D) (nz : δ ≠ 0) :
    (∃ S, allowed a b δ D S ∧ lossless a b δ S) ↔ clear δ D := by
  constructor
  · rintro ⟨S,hs,hl⟩ k hk odd ret
    exact obstruction b δ D a nz S hs k hk odd ret hl
  · exact fun ok => ⟨_,works b δ D a pos ok⟩

-- No feedback at all: the question is fixed by the time and current phase.
def fixed (S : Reader G) :=
  ∀ u v t, u t = v t → S u t = S v t

theorem openLoop :
    (∀ D, clear δ D) → ∃ S, fixed S ∧ lossless a b δ S := by
  intro ok
  let S : Reader G := fun w t => label δ t (w t - (a + t • b))
  refine ⟨S, fun u v t h => by simp only [S,h], ?_⟩
  intro u v hu hv p q e
  funext n
  apply unique b δ (n+1) (by omega) (ok _) u v hu hv (p.trans q.symm)
  intro i hi le
  have f (w : ℕ → G) (hw : legal b δ w) (init : w 0 = a) :
      ask b δ (n+1) w i = S w i := by
    obtain ⟨j,hj,r⟩ := displacement b δ w hw 0 i
    rw [Nat.zero_add,init] at r
    simp only [ask,S,show i-(n+1)=0 by omega,init,Nat.sub_zero,r,add_sub_cancel_left]
    rw [parity δ (n+1) (ok _) j (by omega),parity δ i (ok _) j hj]
  rw [f u hu p,f v hv q,e i hi]

def period (i : ℕ) := 2*i+3
abbrev Tower := (i : ℕ) → ZMod (period i)
def diagonal : Tower := fun _ => 1

theorem infiniteClear (D : ℕ) : clear diagonal D := by
  intro k le odd zero
  have h := congrFun zero D
  change k • (1 : ZMod (period D)) = 0 at h
  rw [nsmul_one,ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega : 0 < k) h
  unfold period at this
  omega

theorem towerReader (x drift : Tower) :
    ∃ S, fixed S ∧ lossless x drift diagonal S :=
  openLoop drift diagonal x infiniteClear

abbrev Window (s : Finset ℕ) := (i : ↥s) → ZMod (period i.val)
def projected (s : Finset ℕ) : Window s := fun _ => 1

theorem finiteReturn (s : Finset ℕ) : ¬clear (projected s) (∏ i ∈ s, period i) := by
  intro h
  have odd : Odd (∏ i ∈ s, period i) := by
    apply Finset.prod_induction period Odd (fun _ _ => Odd.mul) (by decide)
    intro i _
    exact ⟨i+1,by unfold period; omega⟩
  apply h _ le_rfl (Nat.odd_iff.mp odd)
  funext i
  change (∏ j ∈ s, period j) • (1 : ZMod (period i.val)) = 0
  rw [nsmul_one,ZMod.natCast_eq_zero_iff]
  exact Finset.dvd_prod_of_mem period i.property

instance positivePeriod (i : ℕ) : NeZero (period i) := ⟨by unfold period; omega⟩

def scan (x drift : Tower) : Reader Tower := fun w t =>
  decide ((w t t - (x t + t • drift t)).val%2 = 0)

theorem oneCoordinate (x drift : Tower) :
    fixed (scan x drift) ∧ lossless x drift diagonal (scan x drift) := by
  refine ⟨fun u v t e => by simp only [scan,e],?_⟩
  intro u v hu hv p q e
  funext n
  apply unique drift diagonal (n+1) (by omega) (infiniteClear _) u v hu hv (p.trans q.symm)
  intro i hi le
  have f (w : ℕ → Tower) (hw : legal drift diagonal w) (init : w 0 = x) :
      ask drift diagonal (n+1) w i = scan x drift w i := by
    obtain ⟨j,hj,r⟩ := displacement drift diagonal w hw 0 i
    rw [Nat.zero_add,init] at r
    have val : w i i = x i + i • drift i + j • (1 : ZMod (period i)) := congrFun r i
    unfold scan
    rw [val,add_sub_cancel_left,nsmul_one,ZMod.val_natCast,Nat.mod_eq_of_lt
      (show j < period i by unfold period; omega)]
    simp only [ask,show i-(n+1)=0 by omega,init,Nat.sub_zero,r,add_sub_cancel_left]
    rw [parity diagonal (n+1) (infiniteClear _) j (by omega)]
  rw [f u hu p,f v hv q,e i hi]

theorem noFiniteReader (s : Finset ℕ) (ne : s.Nonempty) (x drift : Window s)
    (S : Reader (Window s)) (hs : fixed S) : ¬lossless x drift (projected s) S := by
  intro loss
  obtain ⟨i,hi⟩ := ne
  have nz : projected s ≠ 0 := by
    intro e
    have z := congrFun e ⟨i,hi⟩
    change (1 : ZMod (period i)) = 0 at z
    have h : period i ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (period i)).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    unfold period at this; omega
  have pos : 0 < ∏ j ∈ s, period j :=
    Finset.prod_pos (fun j _ => by unfold period; omega)
  exact finiteReturn s ((criterion drift (projected s) _ x pos nz).mp
    ⟨S,fun u v t _ _ _ _ _ _ eq => hs u v t eq,loss⟩)
end
end DeepThought.OrbitLatency
