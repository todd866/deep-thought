import OrbitAge
namespace DeepThought.OrbitGraph
open OrbitLatency OrbitAge Filter Topology
noncomputable section

def forward (x y : Tower) := y = x + drift ∨ y = x + (drift+diagonal)
def link (x y : Tower) := forward x y ∨ forward y x
def tip (E : Set Tower) (x : Tower) :=
  x ∈ E ∧ ∃ u v : Tower, ∀ y ∈ E, link x y → y=u ∨ y=v
def walk (E : Set Tower) : ℕ → Tower → Prop
  | 0, x => tip E x
  | n+1, x => x ∈ E ∧ ∃ y, walk E n y ∧ link y x
def level (E : Set Tower) (x : Tower) (n : ℕ) :=
  walk E n x ∧ ∀ m, walk E m x → n ≤ m
def outward (E : Set Tower) (x y : Tower) :=
  link x y ∧ ∃ n m, level E x n ∧ level E y m ∧ n < m

def age (x : Tower) := (address x).1

theorem rank (t k : ℕ) (h : k ≤ t) : age (snap t k) = t := by
  rw [age,internal t k h]

theorem advance (t k : ℕ) :
    snap t k + drift = snap (t+1) k ∧
    snap t k + (drift+diagonal) = snap (t+1) (k+1) := by
  unfold snap
  rw [succ_nsmul,succ_nsmul]
  constructor <;> abel

theorem rise {x y : Tower} (hx : x ∈ cone) (h : forward x y) :
    y ∈ cone ∧ age y = age x + 1 := by
  obtain ⟨t,k,hk,rfl⟩ := hx
  rw [rank t k hk]
  rcases h with rfl|rfl
  · rw [(advance t k).1]
    exact ⟨⟨_,_,by omega,rfl⟩,rank _ _ (by omega)⟩
  · rw [(advance t k).2]
    exact ⟨⟨_,_,by omega,rfl⟩,rank _ _ (by omega)⟩

theorem origin : (0 : Tower) ∈ cone := ⟨0,0,le_rfl,by simp [snap]⟩

theorem before (x : Tower) (hx : x ∈ cone) (ne : x ≠ 0) :
    ∃ y ∈ cone, forward y x := by
  obtain ⟨t,k,hk,rfl⟩ := hx
  cases t with
  | zero =>
    obtain rfl : k=0 := by omega
    exact (ne (by simp [snap])).elim
  | succ t =>
    cases k with
    | zero => exact ⟨snap t 0,⟨t,0,by omega,rfl⟩,Or.inl (advance t 0).1.symm⟩
    | succ k => exact ⟨snap t k,⟨t,k,by omega,rfl⟩,Or.inr (advance t k).2.symm⟩

theorem root (x : Tower) : tip cone x ↔ x=0 := by
  have z : age 0 = 0 := by simpa [snap] using rank 0 0 le_rfl
  constructor
  · rintro ⟨hx,u,v,h⟩
    by_contra ne
    obtain ⟨y,hy,p⟩ := before x hx ne
    have l : forward x (x+drift) := Or.inl rfl
    have r : forward x (x+(drift+diagonal)) := Or.inr rfl
    obtain ⟨hl,el⟩ := rise hx l
    obtain ⟨hr,er⟩ := rise hx r
    have ey := (rise hy p).2
    have a : y ≠ x+drift := by intro e; rw [e] at ey; omega
    have b : y ≠ x+(drift+diagonal) := by intro e; rw [e] at ey; omega
    have c : x+drift ≠ x+(drift+diagonal) := by
      intro eq
      have d : (0 : Tower) = diagonal := add_left_cancel (a := drift)
        (by rw [add_zero]; exact add_left_cancel eq)
      have j : (0 : ZMod 3) = 1 := congrFun d 0
      exact zero_ne_one j
    rcases h y hy (Or.inr p) with i|i <;>
      rcases h _ hl (Or.inl l) with j|j <;>
      rcases h _ hr (Or.inl r) with k|k <;> grind
  · rintro rfl
    refine ⟨origin,drift,drift+diagonal,?_⟩
    intro y hy h
    rcases h with f|f
    · simpa [forward] using f
    have := (rise hy f).2
    omega

theorem bound (n : ℕ) (x : Tower) (w : walk cone n x) : x ∈ cone ∧ age x ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [walk,root] at w
    subst x
    exact ⟨origin,by simpa [snap] using (rank 0 0 le_rfl).le⟩
  | succ n ih =>
    rw [walk] at w
    obtain ⟨hx,y,p,f|f⟩ := w
    · obtain ⟨hy,l⟩ := ih y p
      exact ⟨hx,by have := (rise hy f).2; omega⟩
    · have := (ih y p).2
      exact ⟨hx,by have := (rise hx f).2; omega⟩

theorem distance (x : Tower) (hx : x ∈ cone) : level cone x (age x) := by
  refine ⟨?_,fun n p => (bound n x p).2⟩
  suffices ∀ n y, y ∈ cone → age y=n → walk cone n y from this _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro y hy h
    obtain ⟨t,k,hk,rfl⟩ := hy
    rw [rank _ _ hk] at h
    obtain rfl : k=0 := by omega
    rw [walk,root,h]; simp [snap]
  | succ n ih =>
    intro y hy e
    have z : age 0 = 0 := by simpa [snap] using rank 0 0 le_rfl
    obtain ⟨u,hu,p⟩ := before y hy (by intro h; rw [h,z] at e; omega)
    have := (rise hu p).2
    rw [walk]
    exact ⟨hy,u,ih u hu (by omega),Or.inl p⟩

theorem recover (x y : Tower) (hx : x ∈ cone) (hy : y ∈ cone) :
    outward cone x y ↔ forward x y := by
  constructor
  · rintro ⟨l|l,n,m,u,v,h⟩
    · exact l
    have a := (bound n x u.1).2
    have b := v.2 _ (distance y hy).1
    have := (rise hy l).2
    omega
  · intro h
    exact ⟨Or.inl h,_,_,distance x hx,distance y hy,by have := (rise hx h).2; omega⟩

-- Complete the reachable states in the topology of finite phase observations.
def completed : Set Tower := closure cone

theorem sumCone {x y : Tower} (hx : x ∈ cone) (hy : y ∈ cone) : x+y ∈ cone := by
  obtain ⟨t,k,h,rfl⟩ := hx
  obtain ⟨s,j,g,rfl⟩ := hy
  refine ⟨t+s,k+j,by omega,?_⟩
  unfold snap; rw [add_nsmul,add_nsmul]; abel

theorem extend (F : Tower → Tower) (hf : Continuous F)
    (h : ∀ x ∈ cone, F x ∈ completed) :
    ∀ x ∈ completed, F x ∈ completed := by
  have s : cone ⊆ F ⁻¹' completed := fun x hx => h x hx
  exact fun _ hx => closure_minimal s (isClosed_closure.preimage hf) hx

theorem sumClosed {x y : Tower} (hx : x ∈ completed) (hy : y ∈ completed) :
    x+y ∈ completed := by
  apply extend (fun z => z+y) (by fun_prop) _ x hx
  intro z hz
  exact extend (fun w => z+w) (by fun_prop)
    (fun _ hw => subset_closure (sumCone hz hw)) y hy

theorem negCone {x : Tower} (hx : x ∈ cone) : -x ∈ completed := by
  let f (n : ℕ) := (span n - 1) • x
  have lim : Tendsto f atTop (𝓝 (-x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n h
    have j : (span n : ZMod (period i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem period (Finset.mem_range.mpr h))
    have p := Nat.odd_iff.mp (oddSpan n)
    change -x i = (span n - 1) • (x i)
    symm
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← succ_nsmul,show span n-1+1 = span n by omega,nsmul_eq_mul,j,zero_mul]
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards with n
  apply subset_closure
  suffices ∀ m : ℕ, m • x ∈ cone from this _
  intro m
  induction m with
  | zero => simpa using origin
  | succ m ih => rw [succ_nsmul]; exact sumCone ih hx

theorem negClosed {x : Tower} (hx : x ∈ completed) : -x ∈ completed :=
  extend (fun z => -z) (by fun_prop) (fun _ h => negCone h) x hx

def mirror (x y z : Tower) := x+y-z

theorem flipLink (x y u v : Tower) (h : forward u v) :
    forward (mirror x y v) (mirror x y u) := by
  rcases h with rfl|rfl
  · left; unfold mirror; abel
  · right; unfold mirror; abel

def symmetry (E : Set Tower) (F : Tower → Tower) :=
  Function.Involutive F ∧ Continuous F ∧ (∀ x ∈ E, F x ∈ E) ∧
    ∀ x y, link x y → link (F x) (F y)

theorem exchange (x y : Tower) (hx : x ∈ completed) (hy : y ∈ completed) :
    symmetry completed (mirror x y) ∧ mirror x y x = y ∧ mirror x y y = x := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro z; unfold mirror; abel
  · unfold mirror; fun_prop
  · intro z hz
    simpa only [mirror,sub_eq_add_neg] using sumClosed (sumClosed hx hy) (negClosed hz)
  · rintro u v (h|h)
    · exact Or.inr (flipLink x y u v h)
    · exact Or.inl (flipLink x y v u h)
  · unfold mirror; abel
  · unfold mirror; abel

theorem noInvariantArrow (A : Tower → Tower → Prop)
    (asym : ∀ x y, A x y → ¬A y x)
    (inv : ∀ F, symmetry completed F → ∀ x ∈ completed, ∀ y ∈ completed,
      A x y → A (F x) (F y)) :
    ∀ x ∈ completed, ∀ y ∈ completed, ¬ A x y := by
  intro x hx y hy e
  obtain ⟨h,p,q⟩ := exchange x y hx hy
  have r := inv _ h x hx y hy e
  rw [p,q] at r
  exact asym x y e r

theorem phantom : -drift ∈ completed ∧ -drift ∉ cone ∧ link (-drift) 0 := by
  have f : forward (-drift) 0 := Or.inl (neg_add_cancel drift).symm
  have y : drift ∈ cone := by
    simpa using (rise origin (show forward 0 (0+drift) from Or.inl rfl)).1
  refine ⟨negCone y,?_,Or.inl f⟩
  intro h
  have e := (rise h f).2
  have z : age 0 = 0 := by simpa [snap] using rank 0 0 le_rfl
  omega

theorem finiteAlias (s : Finset ℕ) :
    ∃ y ∈ cone, forward y (y+drift) ∧
      ∀ i ∈ s, y i = (-drift) i ∧ (y+drift) i = 0 := by
  let n := s.sup id + 1
  have pos := Nat.odd_iff.mp (oddSpan n)
  let y := snap (span n-1) 0
  refine ⟨y,⟨span n-1,0,Nat.zero_le _,rfl⟩,Or.inl rfl,?_⟩
  intro i hi
  have l : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have e : (y+drift) i = 0 := by
    rw [show y+drift = snap (span n) 0 by
          unfold y; rw [(advance _ _).1,show span n-1+1=span n by omega]]
    simpa [later,snap] using agrees 0 0 0 n i l
  exact ⟨eq_neg_iff_add_eq_zero.mpr e,e⟩
end
end DeepThought.OrbitGraph
