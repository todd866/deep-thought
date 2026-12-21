import SilentGate
namespace DeepThought.SilentStack
open DeepThought.SilentShift DeepThought.SilentGate Real
open scoped ContDiff
noncomputable section

def pulse (b : Bool) (p : Plane) : Plane := (p.1,p.2 + digit b)
def undo (b : Bool) (p : Plane) : Plane := (p.1,p.2 - digit b)
def writeBit (b : Bool) := pulse b ∘ tick
def restore (b : Bool) := (back ∘ back) ∘ undo b

theorem reversibleWrite (b : Bool) :
    ContDiff ℝ ∞ (writeBit b) ∧ ContDiff ℝ ∞ (restore b) ∧
    Function.LeftInverse (restore b) (writeBit b) ∧
    Function.RightInverse (restore b) (writeBit b) := by
  obtain ⟨a,c,l,r⟩ := smoothTick
  refine ⟨ContDiff.comp (by unfold pulse; fun_prop) a,
    c.comp (by unfold undo; fun_prop),?_,?_⟩
  · intro p
    change (back ∘ back) (undo b (pulse b (tick p))) = p
    simpa [undo,pulse] using (show (back ∘ back) (tick p) = p from l p)
  · intro p
    change pulse b (tick ((back ∘ back) (undo b p))) = p
    rw [r (undo b p)]
    simp [pulse,undo]

def cell (y : ℝ) : Plane := (4/5,y)
def store (b : Bool) (y : ℝ) := y/16 + 3/16 + digit b

theorem low (x : ℝ) (h : x ≤ 1/4) : gate x = 0 := by
  apply smoothTransition.zero_of_nonpos
  linarith

theorem high (x : ℝ) (h : 3/4 ≤ x) : gate x = 1 := by
  apply smoothTransition.one_of_one_le
  linarith

theorem silent (y : ℝ) : sensor (cell y) = 2 := by
  simp [sensor,cell,high (4/5) (by norm_num)]

theorem action (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    writeBit b (cell y) = cell (store b y) := by
  obtain ⟨l,u⟩ := h
  have f : forward (cell y) = (1/5,y/4+3/4) := by
    simp only [forward,cell,pop,push,high (4/5) (by norm_num),mul_one,
      high (y/4+3/4) (by linarith)]
    norm_num
  unfold writeBit
  rw [Function.comp_apply,tick,f]
  simp only [forward,pop,push,low (1/5) (by norm_num),mul_zero,add_zero,
    low ((y/4+3/4)/4) (by linarith),pulse,cell,store]
  congr 1 <;> ring

theorem boundedStore (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    store b y ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨l,u⟩ := h
  cases b <;> constructor <;> norm_num [store,digit] <;> linarith

def probe (p : Plane) := sensor (swap p)
def readBit (p : Plane) := decide (3/2 < probe p)
def removeBit (p : Plane) := restore (readBit p) p

theorem probeValue (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    probe (cell (store b y)) = if b then 2 else 1 := by
  obtain ⟨l,u⟩ := h
  cases b
  · have z := low (store false y) (by norm_num [store,digit]; linarith)
    have w := low ((4/5:ℝ)/4) (by norm_num)
    have t := high (4 * store false y) (by norm_num [store,digit]; linarith)
    simp [probe,sensor,swap,cell,z,forward,pop,push,w,t]
  · have z := high (store true y) (by norm_num [store,digit]; linarith)
    simp [probe,sensor,swap,cell,z]

theorem popLaw (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    readBit (writeBit b (cell y)) = b ∧ removeBit (writeBit b (cell y)) = cell y := by
  have r : readBit (writeBit b (cell y)) = b := by
    rw [readBit,action y h,probeValue y h]
    cases b <;> norm_num
  exact ⟨r,by rw [removeBit,r]; exact (reversibleWrite b).2.2.1 _⟩

-- Most recent bit first. The empty word acts as the identity.
def loadWord : List Bool → Plane → Plane
  | [] => id
  | b :: bs => writeBit b ∘ loadWord bs

def unload : ℕ → Plane → List Bool × Plane
  | 0, p => ([],p)
  | n+1, p =>
    let r := unload n (removeBit p)
    (readBit p :: r.1,r.2)

theorem closed (w : List Bool) (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, loadWord w (cell y) = cell z := by
  induction w with
  | nil => exact ⟨y,h,rfl⟩
  | cons b bs ih =>
    obtain ⟨z,hz,e⟩ := ih
    exact ⟨_,boundedStore z hz b,by rw [loadWord,Function.comp_apply,e,action z hz]⟩

theorem silentWord (w : List Bool) (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) :
    sensor (loadWord w (cell y)) = 2 := by
  obtain ⟨z,_,e⟩ := closed w y h
  rw [e,silent]

theorem recover (w : List Bool) (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) :
    unload w.length (loadWord w (cell y)) = (w,cell y) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨z,hz,e⟩ := closed bs y h
    rw [e] at ih
    rw [List.length_cons,loadWord,Function.comp_apply,e,unload,
      (popLaw z hz b).1,(popLaw z hz b).2,ih]

theorem attenuation (w : List Bool) (y z : ℝ)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (loadWord w (cell y)).2 - (loadWord w (cell z)).2 =
      (y-z) * (1/16:ℝ)^w.length := by
  induction w with
  | nil => simp [loadWord,cell]
  | cons b bs ih =>
    obtain ⟨u,hu,e⟩ := closed bs y hy
    obtain ⟨v,hv,f⟩ := closed bs z hz
    rw [e,f] at ih
    simp only [loadWord,Function.comp_apply,e,f,action u hu,action v hv,
      List.length_cons,pow_succ,← mul_assoc,← ih]
    simp only [cell,store]
    ring

end
end DeepThought.SilentStack
