import MomentFeedback
noncomputable section
namespace DeepThought.MomentCone
open AlignedTail EchoMoments MomentWidth MomentRoute MomentFeedback Finset

def band (k t : ℕ) := Icc (k-t) (k+t)
def gain (k t : ℕ) := ∑ j ∈ band k t, x j

def Near (F : Bank → Bank) :=
  ∀ (a b : Bank) (j : ℕ), (∀ i ∈ band j 1, a i = b i) → F a j = F b j

def Local : {t : ℕ} → Policy t → Prop
  | _, .stop _ => True
  | _, .read next => ∀ y, Local (next y)
  | _, .act F _ next => Near F ∧ Local next

theorem mass (k t : ℕ) (s : ℝ) :
    HasSum (fun j => if j ∈ band k t then x j*s else 0) (gain k t*s) := by
  rw [gain,Finset.sum_mul]
  have h : HasSum (fun j => if j ∈ band k t then x j*s else 0)
      (∑ j ∈ band k t, if j ∈ band k t then x j*s else 0) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by simp [hj])
  exact (Finset.sum_congr rfl (fun j hj => ite_eq_left hj) :
    (∑ j ∈ band k t, if j ∈ band k t then x j*s else 0) = ∑ j ∈ band k t, x j*s) ▸ h

theorem sensor {a : Bank} (ha : bounded a) :
    HasSum (fun j => x j*a j) (moment a 0) := by
  simpa [poly,elim] using MomentWidth.reduce ha 0 0

theorem span {a b : Bank} {k t : ℕ} (ha : bounded a) (hb : bounded b)
    (e : ∀ j ∉ band k t, a j = b j) :
    |moment a 0 - moment b 0| ≤ gain k t * 2 := by
  rw [← Real.norm_eq_abs]
  apply ((sensor ha).sub (sensor hb)).norm_le_of_bounded (mass k t 2)
  intro j
  simp only [Real.norm_eq_abs]
  split
  · rw [← mul_sub,abs_mul,abs_of_pos (positive _)]
    apply mul_le_mul_of_nonneg_left _ (positive _).le
    have u := abs_le.mp (ha j)
    have v := abs_le.mp (hb j)
    rw [abs_le]; constructor <;> linarith
  · rename_i h; simp [e j h]

theorem together {t : ℕ} {p : Policy t} (hp : Local p)
    {k d T : ℕ} (budget : d+t ≤ T) {ε : ℝ} (large : gain k T ≤ ε)
    {a b : Bank} (ha : bounded a) (hb : bounded b)
    (e : ∀ j ∉ band k d, a j = b j) :
    ∃ ys z, Run ε p a ys z ∧ Run ε p b ys z := by
  induction p generalizing a b d with
  | stop ans => exact ⟨[],ans,by simp [Run]⟩
  | read next ih =>
    let y := (moment a 0 + moment b 0)/2
    rw [Local] at hp
    obtain ⟨ys,z,u,v⟩ := ih y (hp y) budget ha hb e
    have h := abs_le.mp (span (k:=k) (t:=T) ha hb (by
      intro j hj; apply e; simp [band] at hj ⊢; omega))
    refine ⟨y::ys,z,?_,?_⟩ <;> rw [Run]
    · exact ⟨y,ys,rfl,by unfold y; rw [abs_le]; constructor <;> linarith,u⟩
    · exact ⟨y,ys,rfl,by unfold y; rw [abs_le]; constructor <;> linarith,v⟩
  | act F hf next ih =>
    rw [Local] at hp
    simp only [Run]
    apply ih hp.2 (d:=d+1) (by omega) (hf.1 _ ha) (hf.1 _ hb)
    intro j hj
    apply hp.1
    intro i hi
    apply e
    simp [band] at hi hj ⊢
    omega

def src (k j : ℕ) := if j < k then j+1 else if k < j then j-1 else j
def spread (k t : ℕ) (a : Bank) (j : ℕ) :=
  if j ∈ band k (t+1) then a (src k j) else 0

theorem nearby (k t : ℕ) : Near (spread k t) := by
  intro a b j e
  unfold spread
  split
  · apply e; simp [band,src]; split_ifs <;> omega
  · rfl

theorem legal (k t : ℕ) : Depth 1 (spread k t) := by
  constructor
  · intro a ha j; unfold spread; split
    · apply ha
    · norm_num
  · intro a b j e
    apply nearby
    intro i hi; apply e; exact (Finset.mem_Icc.mp hi).2

def fan (k : ℕ) : ℕ → Bank → Bank
  | 0 => id
  | t+1 => spread k t ∘ fan k t

theorem copies (k t : ℕ) (a : Bank) (j : ℕ) (h : j ∈ band k t) :
    fan k t a j = a k := by
  induction t generalizing j with
  | zero =>
    have : j = k := by simp [band] at h; omega
    simp [fan,this]
  | succ t ih =>
    simp only [fan,Function.comp_apply,spread,ite_eq_left h]
    apply ih
    simp [band,src] at h ⊢
    split_ifs <;> omega

theorem signal (k t : ℕ) (a : Bank) :
    moment (fan k (t+1) a) 0 = gain k (t+1)*a k := by
  have h := mass k (t+1) (a k)
  have e : (fun j => x j * fan k (t+1) a j) =
      (fun j => if j ∈ band k (t+1) then x j*a k else 0) := by
    funext j
    split
    · rename_i hj; rw [copies _ _ _ _ hj]
    · rename_i hj; simp [fan,spread,hj]
  rw [← h.tsum_eq,← e]
  unfold moment
  apply tsum_congr
  intro j
  have hx : w j ^ 2 = x j := by
    unfold w x
    rw [← pow_mul,mul_comm j 2,pow_mul]
    norm_num
  simp [hx]

theorem prependFan (k t : ℕ) {s m : ℕ} (p : Policy s) (hp : Local p) (hm : m = s+t) :
    ∃ q : Policy m, Local q ∧ ∀ ε a ys z, Run ε q a ys z ↔ Run ε p (fan k t a) ys z := by
  induction t generalizing s with
  | zero =>
    simp only [Nat.add_zero] at hm
    subst m
    exact ⟨p,hp,fun _ _ _ _ => Iff.rfl⟩
  | succ t ih =>
    obtain ⟨q,hq,r⟩ := ih (.act (spread k t) (legal k t) p)
      (by rw [Local]; exact ⟨nearby k t,hp⟩) (by omega)
    exact ⟨q,hq,fun ε a ys z => by rw [r,Run,fan,Function.comp_apply]⟩

def Solves {t : ℕ} (ε : ℝ) (k : ℕ) (p : Policy t) :=
  ∀ a, bounded a → |a k| = 1 → ∀ ys z, Run ε p a ys z → (z = true ↔ 0 < a k)

theorem runnable {t : ℕ} (p : Policy t) (a : Bank) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ ys z, Run ε p a ys z := by
  induction p generalizing a with
  | stop ans => exact ⟨[],ans,by simp [Run]⟩
  | read next ih =>
    obtain ⟨ys,z,h⟩ := ih (moment a 0) a
    exact ⟨moment a 0 :: ys,z,by rw [Run]; exact ⟨_,_,rfl,by simpa using he,h⟩⟩
  | act F hf next ih => simpa only [Run] using ih (F a)

theorem frontier (k t : ℕ) (ε : ℝ) :
    (∃ p : Policy (t+1), Local p ∧ Solves ε k p) ↔ ε < gain k (t+1) := by
  constructor
  · rintro ⟨p,hp,ok⟩
    by_contra! large
    let b : Bank := fun i => if i = k then -1 else 1
    have ha : bounded (fun _ => 1) := by intro; norm_num
    have hb : bounded b := by intro i; unfold b; split <;> norm_num
    obtain ⟨ys,z,u,v⟩ := together hp (d:=0) (by omega) large ha hb (by
      intro j hj
      have ne : j ≠ k := by intro eq; subst j; simp [band] at hj
      simp [b,ne])
    have bad := (ok b hb (by simp [b]) ys z v).mp
      ((ok _ ha (by norm_num) ys z u).mpr (by norm_num))
    norm_num [b] at bad
  · intro small
    let p : Policy 0 := .read (fun y => .stop (decide (0 < y)))
    obtain ⟨q,hq,r⟩ := prependFan k (t+1) (m:=t+1) p
      (by simp [p,Local]) (by omega)
    refine ⟨q,hq,?_⟩
    intro a ha bit ys z run
    rw [r] at run
    unfold p at run
    rw [Run] at run
    obtain ⟨y,rest,_,e,g⟩ := run
    rw [Run] at g
    rw [g.2,decide_eq_true_eq]
    rw [signal,abs_le] at e
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with h|h <;>
      rw [h] at e ⊢ <;> constructor <;> intro <;> linarith

end DeepThought.MomentCone
