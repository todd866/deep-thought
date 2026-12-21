import OrbitLatency
namespace DeepThought.OrbitAge
open OrbitLatency Filter Topology
noncomputable section
open scoped Classical

def rate (i : ℕ) := 1+i%2
def drift : Tower := fun i => rate i
def snap (t k : ℕ) : Tower := t • drift + k • diagonal

theorem component (t k i : ℕ) :
    snap t k i = ((t * rate i + k : ℕ) : ZMod (period i)) := by
  change t • (rate i : ZMod (period i)) + k • (1 : ZMod (period i)) = _
  simp [nsmul_eq_mul]

def readAt (H : ℕ) (x : Tower) : ℕ × ℕ :=
  let lo := (x (2*H)).val
  let hi := (x (2*H+1)).val
  (hi-lo,lo-(hi-lo))

theorem finiteHorizon (H t k : ℕ) (ht : t ≤ H) (hk : k ≤ t) :
    readAt H (snap t k) = (t,k) := by
  have p : rate (2*H) = 1 := by unfold rate; omega
  have q : rate (2*H+1) = 2 := by unfold rate; omega
  simp only [readAt,component,ZMod.val_natCast,p,q,
    Nat.mod_eq_of_lt (show t*1+k < period (2*H) by unfold period; omega),
    Nat.mod_eq_of_lt (show t*2+k < period (2*H+1) by unfold period; omega)]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def address (x : Tower) : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, p.2 ≤ p.1 ∧ snap p.1 p.2 = x then Classical.choose h else (0,0)

theorem internal (t k : ℕ) (h : k ≤ t) : address (snap t k) = (t,k) := by
  have e : ∃ p : ℕ × ℕ, p.2 ≤ p.1 ∧ snap p.1 p.2 = snap t k := ⟨(t,k),h,rfl⟩
  rw [address,dite_eq_left e]
  obtain ⟨a,b⟩ := Classical.choose_spec e
  have q := finiteHorizon ((Classical.choose e).1+t) _ _ (Nat.le_add_right _ _) a
  rw [b,finiteHorizon _ _ _ (by omega) h] at q
  exact q.symm

theorem history (w : ℕ → Tower) (hw : legal drift diagonal w) (init : w 0 = 0)
    (t : ℕ) : ∃ k ≤ t, w t = snap t k ∧ address (w t) = (t,k) := by
  obtain ⟨k,h,p⟩ := displacement drift diagonal w hw 0 t
  rw [Nat.zero_add,init,zero_add] at p
  exact ⟨k,h,p,by rw [show w t = snap t k from p]; exact internal t k h⟩

def passive (f : Tower → Bool) : Reader Tower := fun w t => f (w t)
def bit (x : Tower) := decide ((address x).2%2=0)

theorem exactRecord : lossless 0 drift diagonal (passive bit) := by
  intro u v hu hv p q e
  apply (oneCoordinate 0 drift).2 u v hu hv p q
  intro t ht
  have f (w : ℕ → Tower) (hw : legal drift diagonal w) (init : w 0 = 0) :
      scan 0 drift w t = passive bit w t := by
    obtain ⟨k,h,r,s⟩ := history w hw init t
    have a : w t t = t • drift t + k • (1 : ZMod (period t)) := congrFun r t
    simp only [scan,passive,bit,s,a,Pi.zero_apply,zero_add,add_sub_cancel_left,nsmul_one,
      ZMod.val_natCast,Nat.mod_eq_of_lt (show k < period t by unfold period; omega)]
  rw [f u hu p,f v hv q,e t ht]

theorem separate (f : Tower → Bool) (ok : lossless 0 drift diagonal (passive f))
    (t k : ℕ) (h : k < t) : f (snap t k) ≠ f (snap t (k+1)) := by
  intro col
  let u := pulse drift diagonal 0 k (t+1)
  let v := pulse drift diagonal 0 k t
  have p : u 0 = 0 := by simp [u,pulse]
  have q : v 0 = 0 := by simp [v,pulse,show t≠0 by omega]
  have l : u t = snap t k := by simp [u,pulse,snap,min_eq_left h.le]
  have r : v t = snap t (k+1) := by simp [v,pulse,snap,min_eq_left h.le,add_mul,add_assoc]
  have eq : u = v := by
    apply ok u v (validPulse _ _ _ _ _ (by omega)) (validPulse _ _ _ _ _ h) p q
    intro j _
    change f (u j) = f (v j)
    by_cases e : j=t
    · rw [e,l,r,col]
    unfold u v pulse
    split_ifs <;> first | omega | rfl
  have b := congrArg address (congrFun eq t)
  rw [l,r,internal _ _ h.le,internal _ _ h] at b
  simp at b

def span (n : ℕ) := ∏ i ∈ Finset.range n, period i

theorem oddSpan (n : ℕ) : Odd (span n) := by
  apply Finset.prod_induction period Odd (fun _ _ => Odd.mul) (by decide)
  intro i _
  exact ⟨i+1,by unfold period; omega⟩

theorem flip (f : Tower → Bool) (ok : lossless 0 drift diagonal (passive f))
    (t k m : ℕ) (h : k ≤ t) (odd : Odd m) :
    f (snap (t+m) k) ≠ f (snap (t+m) (k+m)) := by
  have p (j : ℕ) (hj : j ≤ m) :
      f (snap (t+m) (k+j)) = if j%2=0 then f (snap (t+m) k) else !(f (snap (t+m) k)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := Bool.eq_not_of_ne (Ne.symm (separate f ok (t+m) (k+j) (by omega)))
      rw [← Nat.add_assoc,e,ih (by omega)]
      split_ifs <;> first | omega | simp
  rw [p m le_rfl,Nat.odd_iff.mp odd]
  simp

def cone : Set Tower := {x | ∃ t k, k ≤ t ∧ x = snap t k}
def later (t k b n : ℕ) := snap (t+span n) (k+b*span n)

theorem agrees (t k b n i : ℕ) (hi : i < n) :
    later t k b n i = snap t k i := by
  have h : (span n : ZMod (period i)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem period (Finset.mem_range.mpr hi))
  simp only [later,component,Nat.cast_add,Nat.cast_mul,h,add_zero,mul_zero]

theorem recurrent (t k b : ℕ) (hk : k ≤ t) (hb : b ≤ 1) :
    Tendsto (later t k b) atTop (𝓝[cone] (snap t k)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n h
    exact (agrees t k b n i h).symm
  · filter_upwards with n
    exact ⟨t+span n,k+b*span n,Nat.add_le_add hk (by simpa using Nat.mul_le_mul_right (span n) hb),rfl⟩

theorem nowhere (f : Tower → Bool) (ok : lossless 0 drift diagonal (passive f))
    (x : Tower) (hx : x ∈ cone) : ¬ ContinuousWithinAt f cone x := by
  obtain ⟨t,k,h,rfl⟩ := hx
  intro hc
  have ev : ∀ᶠ y in 𝓝 (f (snap t k)), y = f (snap t k) := by simp [nhds_discrete]
  have p (b : ℕ) (hb : b ≤ 1) : ∀ᶠ n in atTop, f (later t k b n) = f (snap t k) :=
    (hc.tendsto.comp (recurrent t k b h hb)).eventually ev
  obtain ⟨n,l,r⟩ := ((p 0 (by decide)).and (p 1 le_rfl)).exists
  apply flip f ok t k (span n) h (oddSpan n)
  simpa only [later,zero_mul,one_mul,add_zero] using l.trans r.symm

theorem unstableAge (age : Tower → ℕ) (ok : ∀ t k, k ≤ t → age (snap t k) = t)
    (x : Tower) (hx : x ∈ cone) : ¬ ContinuousWithinAt age cone x := by
  obtain ⟨t,k,h,rfl⟩ := hx
  intro hc
  have ev : ∀ᶠ y in 𝓝 (age (snap t k)), y = age (snap t k) := by simp [nhds_discrete]
  obtain ⟨n,e⟩ := ((hc.tendsto.comp (recurrent t k 0 h (by decide))).eventually ev).exists
  change age (later t k 0 n) = age (snap t k) at e
  simp only [later,zero_mul,add_zero,ok t k h,ok (t+span n) k (by omega)] at e
  have := Nat.odd_iff.mp (oddSpan n)
  omega

theorem reachable (x : Tower) : x ∈ cone ↔
    ∃ w, legal drift diagonal w ∧ w 0 = 0 ∧ ∃ t, w t = x := by
  constructor
  · rintro ⟨t,k,h,rfl⟩
    refine ⟨pulse drift diagonal 0 k (t+1),validPulse _ _ _ _ _ (by omega),
      by simp [pulse],t,?_⟩
    simp [pulse,snap,min_eq_left h]
  · rintro ⟨w,hw,init,t,rfl⟩
    obtain ⟨k,h,e,_⟩ := history w hw init t
    exact ⟨t,k,h,e⟩

-- Even an arbitrarily rescaled real clock cannot increase continuously.
theorem noSmoothClock (clock : Tower → ℝ)
    (rises : ∀ x ∈ cone, clock x < clock (x + drift))
    (x : Tower) (hx : x ∈ cone) : ¬ ContinuousWithinAt clock cone x := by
  obtain ⟨t,k,h,rfl⟩ := hx
  have step (i : ℕ) : clock (snap (t+i) k) < clock (snap (t+(i+1)) k) := by
    have p := rises (snap (t+i) k) ⟨t+i,k,by omega,rfl⟩
    rw [show snap (t+(i+1)) k = snap (t+i) k + drift by
          unfold snap; rw [← Nat.add_assoc,succ_nsmul]; abel]
    exact p
  have mono : StrictMono (fun i => clock (snap (t+i) k)) := strictMono_nat_of_lt_succ step
  intro hc
  have gap : clock (snap t k) < clock (snap (t+1) k) := step 0
  obtain ⟨j,p⟩ := ((hc.tendsto.comp (recurrent t k 0 h (by decide))).eventually
    (gt_mem_nhds gap)).exists
  change clock (later t k 0 j) < clock (snap (t+1) k) at p
  simp only [later,zero_mul,add_zero] at p
  have := Nat.odd_iff.mp (oddSpan j)
  exact p.not_ge (mono.monotone (show 1 ≤ span j by omega))
end
end DeepThought.OrbitAge
