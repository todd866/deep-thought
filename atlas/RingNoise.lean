import RingPack
namespace DeepThought.RingNoise
open DeepThought.RingRelax DeepThought.RingDelay DeepThought.RingBlind DeepThought.RingPack
noncomputable section

def shared (r : ℝ) (x y g : Profile) := ∀ t i, ∃ z,
  fits r (phases x g t i) z ∧ fits r (phases y g t i) z

def near (r : ℝ) (f d : Profile) := ∀ i, |f i - d i| ≤ 2*r
def whole (d : Profile) := ∀ i, ∃ k : ℤ, d i = 2*k
def exactPath (d : Profile) := ∀ t, whole (flow d t)

variable {r : ℝ} {f d : Profile} {m : ℕ}

theorem midpoint (x y : ℝ) :
    (∃ z, fits r x z ∧ fits r y z) ↔ ∃ k : ℤ, |x-y-2*k| ≤ 2*r := by
  constructor
  · rintro ⟨z,⟨i,hi⟩,j,hj⟩
    refine ⟨i-j,?_⟩
    rw [Int.cast_sub]
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith
  · rintro ⟨k,h⟩
    rw [abs_le] at h
    refine ⟨(x+y-2*k)/2,⟨k,?_⟩,0,?_⟩ <;> rw [abs_le] <;> push_cast <;>
      constructor <;> linarith

theorem difference (x y g : Profile) (t : ℕ) :
    diff (phases x g t) (phases y g t) = flow (diff x y) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [phases,phases,flow,← ih]
    funext i
    rw [movement,step,edge]
    ring

theorem record (x y g : Profile) :
    shared r x y g ↔ ∀ t i, ∃ k : ℤ, |flow (diff x y) t i - 2*k| ≤ 2*r := by
  unfold shared
  simp only [midpoint,← difference x y g]
  rfl

theorem stable (h : near r f d) : near r (step f) (step d) := by
  intro i
  have a := abs_le.mp (h i)
  have b := abs_le.mp (h (i+1))
  rw [step,step,abs_le]
  constructor <;> linarith

theorem uniqueInt (small : r < 1/4) {x : ℝ} {a b : ℤ}
    (ha : |x-a| ≤ 2*r) (hb : |x-b| ≤ 2*r) : a = b := by
  rw [abs_le] at ha hb
  have e : (a:ℝ) < b+1 := by linarith
  have u : (b:ℝ) < a+1 := by linarith
  have e' : a < b+1 := by exact_mod_cast e
  have u' : b < a+1 := by exact_mod_cast u
  omega

theorem integerStep (small : r < 1/4) (wh : whole d) (h : near r f d)
    (obs : ∀ i, ∃ k : ℤ, |step f i - 2*k| ≤ 2*r) : whole (step d) := by
  intro i
  obtain ⟨a,ha⟩ := wh i
  obtain ⟨b,hb⟩ := wh (i+1)
  obtain ⟨k,hk⟩ := obs i
  have e : step d i = ((a+b:ℤ):ℝ) := by rw [step,ha,hb,Int.cast_add]; ring
  have eq : a+b = 2*k := uniqueInt small (x := step f i)
    (by rw [← e]; exact stable h i) (by push_cast; exact hk)
  exact ⟨k,by rw [e,eq]; push_cast; rfl⟩

theorem shadow (small : r < 1/4) (x y g : Profile) :
    shared r x y g ↔ ∃ d, near r (diff x y) d ∧ exactPath d := by
  rw [record]
  constructor
  · intro obs
    choose a ha using obs 0
    let p : Profile := fun i => 2*(a i:ℝ)
    have start : near r (diff x y) p := ha
    have inv (t : ℕ) : near r (flow (diff x y) t) (flow p t) ∧ whole (flow p t) := by
      induction t with
      | zero => exact ⟨start,fun i => ⟨a i,rfl⟩⟩
      | succ t ih => exact ⟨stable ih.1,integerStep small ih.2 ih.1 (obs (t+1))⟩
    exact ⟨p,start,fun t => (inv t).2⟩
  · rintro ⟨p,h,hp⟩ t i
    have inv (j : ℕ) : near r (flow (diff x y) j) (flow p j) := by
      induction j with
      | zero => exact h
      | succ j ih => exact stable ih
    obtain ⟨k,hk⟩ := hp t i
    exact ⟨k,by rw [← hk]; exact inv t i⟩

theorem rigid (small : r < 1/4) (h : cyclic m f) (close : near r f d)
    (wh : whole d) : cyclic m d := by
  intro i
  obtain ⟨u,hu⟩ := wh (i+m)
  obtain ⟨v,hv⟩ := wh i
  have a := close (i+m)
  rw [h i,hu] at a
  have b := close i
  rw [hv] at b
  have eq : (2:ℤ)*u = 2*v := uniqueInt small (x := f i)
    (by push_cast; exact a) (by push_cast; exact b)
  rw [hu,hv,show u = v by omega]

theorem exactClass (hm : 0 < m) (cyc : cyclic m d) :
    exactPath d ↔ cyclic 2 d ∧ whole d ∧ whole (step d) := by
  let z : Profile := fun _ => 0
  have e : diff d z = d := by funext i; simp [diff,z]
  have s (t) : same (phases d z t) (phases z z t) ↔ whole (flow d t) := by
    unfold same whole
    rw [difference,e]
  constructor
  · intro path
    have hist : ∀ n, traceEq d z z n := fun _ t _ => (s t).mpr (path t)
    have h := ((classify hm (by rwa [e] : cyclic m (diff d z)) z).mp hist).1
    rw [e] at h
    exact ⟨h,path 0,path 1⟩
  · rintro ⟨two,a,b⟩ t
    have first : traceEq d z z 1 := by
      intro u hu
      apply (s u).mpr
      interval_cases u
      · exact a
      · exact b
    exact (s t).mp (invisible z (by rwa [e]) first t t le_rfl)

theorem noisyClass (small : r < 1/4) (hm : 0 < m) (x y g : Profile)
    (h : cyclic m (diff x y)) :
    shared r x y g ↔ ∃ d, near r (diff x y) d ∧ cyclic m d ∧
      cyclic 2 d ∧ whole d ∧ whole (step d) := by
  rw [shadow small]
  constructor
  · rintro ⟨p,b,path⟩
    have cyc := rigid small h b (path 0)
    exact ⟨p,b,cyc,(exactClass hm cyc).mp path⟩
  · rintro ⟨p,b,cyc,rest⟩
    exact ⟨p,b,(exactClass hm cyc).mpr rest⟩

def boundary : Profile := fun i => if i % 2 = 0 then 1/2 else 5/2

theorem critical (g : Profile) :
    cyclic 2 boundary ∧ shared (1/4) boundary (fun _ => 0) g ∧
    ¬ ∃ d, near (1/4) boundary d ∧ exactPath d := by
  have avg : step boundary = fun _ => 3/2 := by
    funext i
    unfold step boundary
    split <;> split <;> first | omega | norm_num
  refine ⟨by intro i; simp [boundary],?_,?_⟩
  · rw [record]
    have e : diff boundary (fun _ => 0) = boundary := by funext i; simp [diff]
    rw [e]
    have flat (t : ℕ) : flow boundary (t+1) = fun _ => 3/2 := by
      induction t with
      | zero => exact avg
      | succ t ih => rw [flow,ih]; funext i; norm_num [step]
    rintro (_|t) i
    · rw [flow,boundary]
      split
      · exact ⟨0,by norm_num⟩
      · exact ⟨1,by norm_num⟩
    · rw [flat]
      exact ⟨1,by norm_num⟩
  · rintro ⟨p,b,path⟩
    obtain ⟨u,hu⟩ := path 0 0
    obtain ⟨v,hv⟩ := path 0 1
    obtain ⟨k,hk⟩ := path 1 0
    have a := b 0
    have c := b 1
    norm_num [flow,step,boundary,abs_le] at a c hu hv hk
    have b0 : (0:ℝ) ≤ u ∧ (u:ℝ) < 1 := by constructor <;> linarith
    have b1 : (1:ℝ) ≤ v ∧ (v:ℝ) < 2 := by constructor <;> linarith
    have e0 : 0 ≤ u ∧ u < 1 := by exact_mod_cast b0
    have e1 : 1 ≤ v ∧ v < 2 := by exact_mod_cast b1
    have e : (u:ℝ)+v = 2*k := by linarith
    have e' : u+v = 2*k := by exact_mod_cast e
    omega

def extra (r : ℝ) (K : ℕ) (x y : Profile) :=
  ∃ z, fits r (best K x) z ∧ fits r (best K y) z

def aligned (r : ℝ) (f : Profile) := ∃ u : ℤ, ∀ i, |f i - 2*u| ≤ 2*r

theorem recoverShadow (hm : 0 < m) {K : ℕ} (hk : 0 < K)
    (x y p : Profile) (hcy : cyclic m p) (b : |edge x y 0| ≤ 4*(K:ℝ))
    (h : near r (diff x y) p) (path : exactPath p) (aux : extra r K x y)
    (low : r < 1/(2*((K:ℝ)+1))) : aligned r (diff x y) := by
  have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ)+1 := by positivity
  have small : r < 1/4 := low.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  let z : Profile := fun _ => 0
  have e : diff p z = p := by funext i; simp [diff,z]
  have hist : ∀ n, traceEq p z z n := by
    intro n t _
    unfold same
    rw [difference,e]
    exact path t
  have a := abs_le.mp (h 0)
  have d := abs_le.mp (h 1)
  have pb : |edge p z 0| ≤ 4*(K:ℝ) := by
    obtain ⟨u,hu⟩ := path 0 0
    obtain ⟨v,hv⟩ := path 0 1
    change p 0 = _ at hu
    change p 1 = _ at hv
    rw [edge,e,hu,hv]
    rw [edge,abs_le] at b
    have lt : |((v:ℝ)-u)| < 2*K+1 := by
      rw [abs_lt]
      constructor <;> linarith
    have li : |v-u| < 2*(K:ℤ)+1 := by exact_mod_cast lt
    have li' : |v-u| ≤ 2*(K:ℤ) := by omega
    have lr : |((v:ℝ)-u)| ≤ 2*K := by exact_mod_cast li'
    rw [abs_le] at lr ⊢
    constructor <;> linarith
  obtain ⟨k,close⟩ := (midpoint _ _).mp aux
  let w : ℝ := 1/(2*((K:ℝ)+1))
  have wp : 0 ≤ w := by unfold w; positivity
  have wq : 0 ≤ 1-w := by
    unfold w
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have pc : |probe p w - probe z w - 2*k| < 2/((K:ℝ)+1) := by
    change |probe x w - probe y w - 2*k| ≤ 2*r at close
    rw [abs_le] at close
    have bound : 4*r < 2/((K:ℝ)+1) := by
      rw [lt_div_iff₀ hp]
      rw [lt_div_iff₀ (by positivity)] at low
      linarith
    unfold diff at a d
    unfold probe at close ⊢
    unfold z
    rw [abs_lt]
    constructor <;> linarith [mul_le_mul_of_nonneg_left a.1 wq,
      mul_le_mul_of_nonneg_left a.2 wq,mul_le_mul_of_nonneg_left d.1 wp,
      mul_le_mul_of_nonneg_left d.2 wp]
  obtain ⟨u,hu⟩ := boundedProbe hm (by rwa [e] : cyclic m (diff p z)) z hist K pb ⟨k,pc⟩
  rw [e] at hu
  exact ⟨u,fun i => by rw [← hu i]; exact h i⟩

theorem recover (hm : 0 < m) {K : ℕ} (hk : 0 < K)
    (x y g : Profile) (cyc : cyclic m (diff x y)) (b : |edge x y 0| ≤ 4*(K:ℝ))
    (obs : shared r x y g) (aux : extra r K x y)
    (low : r < 1/(2*((K:ℝ)+1))) : aligned r (diff x y) := by
  have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have small : r < 1/4 := low.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨p,h,path⟩ := (shadow small x y g).mp obs
  exact recoverShadow hm hk x y p (rigid small cyc h (path 0)) b h path aux low

def translate (x : Profile) (c : ℝ) : Profile := fun i => x i + c

theorem shiftFlow (x g : Profile) (c : ℝ) (t : ℕ) :
    phases (translate x c) g t = translate (phases x g t) c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [phases,phases,ih]
    funext i
    simp only [translate,adjust,RingRelax.residual]
    ring

/-- A common translation of the input translates the lifted sensor value. -/
def covariant (read : Profile → ℝ) :=
  ∀ x c, read (translate x c) = read x + c

theorem bestCovariant (K : ℕ) : covariant (best K) := by
  intro x c
  simp only [best,probe,translate]
  ring

theorem centeredLimit (j : ℕ) {K : ℕ} (hk : 0 < K) (g : Profile)
    (read : Profile → ℝ) (cov : covariant read) :
    let r := 1/(2*((K:ℝ)+1))
    ∃ x y, cyclic (2*(j+1)) (diff x y) ∧ (∃ c, ∀ i, |diff x y i - c| ≤ 2*(K:ℝ)) ∧
      shared r x y g ∧ (∃ z, fits r (read x) z ∧ fits r (read y) z) ∧
      ¬ aligned r (diff x y) := by
  intro r
  obtain ⟨a,b,ne,k,le⟩ := circle hk (fun i => read (alt i.val))
  let x := alt a.val
  let y := alt b.val
  obtain ⟨cyc,hist,_,_⟩ := family j K g a b ne
  let c := -(read x - read y - 2*k)/2
  have margin : |c| ≤ 2*r := by
    have e : 2/((K:ℝ)+1) = 4*r := by unfold r; field_simp; ring
    rw [e] at le
    unfold c x y
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have eq (i : ℕ) : diff (translate x c) y i = diff x y i + c := by
    unfold diff translate
    ring
  refine ⟨translate x c,y,?_,?_,?_,?_,?_⟩
  · intro i
    rw [eq,eq,cyc i]
  · obtain ⟨d,hd⟩ := (finiteFamily j K g a b ne).2.1
    refine ⟨d+c,fun i => ?_⟩
    rw [eq,add_sub_add_right_eq_sub]
    exact hd i
  · intro t i
    apply (midpoint _ _).mpr
    obtain ⟨u,hu⟩ := hist t t le_rfl i
    change phases x g t i - phases y g t i = 2*u at hu
    refine ⟨u,?_⟩
    rw [shiftFlow]
    unfold translate
    rw [show phases x g t i+c-phases y g t i-2*u = c by linarith]
    exact margin
  · apply (midpoint _ _).mpr
    refine ⟨k,?_⟩
    rw [cov,show read x+c-read y-2*k = -c by unfold c; ring,abs_neg]
    exact margin
  · rintro ⟨u,hu⟩
    have s := abs_le.mp (hu 0)
    have t := abs_le.mp (hu 1)
    have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
    have small : r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [eq] at s t
    norm_num [x,y,diff,alt,stripe] at s t
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => ne (Fin.ext e)) with lt|gt
    · have z : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast lt
      linarith
    · have z : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast gt
      linarith

theorem limit (j : ℕ) {K : ℕ} (hk : 0 < K) (g : Profile)
    (read : Profile → ℝ) (cov : covariant read) :
    let r := 1/(2*((K:ℝ)+1))
    ∃ x y, cyclic (2*(j+1)) (diff x y) ∧ |edge x y 0| ≤ 4*(K:ℝ) ∧
      shared r x y g ∧ (∃ z, fits r (read x) z ∧ fits r (read y) z) ∧
      ¬ aligned r (diff x y) := by
  obtain ⟨x,y,cy,⟨c,b⟩,obs,aux,no⟩ := centeredLimit j hk g read cov
  refine ⟨x,y,cy,?_,obs,aux,no⟩
  rw [edge,abs_le]
  constructor <;> linarith [abs_le.mp (b 0),abs_le.mp (b 1)]

end
end DeepThought.RingNoise
