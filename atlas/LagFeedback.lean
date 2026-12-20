import LagGeometry

namespace DeepThought.LagFeedback
open DeepThought.LagGrid DeepThought.LagSpectrum DeepThought.LagGeometry
noncomputable section

-- c is the current midpoint and r is the uncertainty radius in excess of w/2.
def seek (obs : ℕ → ℝ → ℝ) (k : ℕ) (w : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, c, _ => c
  | n+1, c, r =>
    if (k+1/2 : ℝ)*w ≤ obs n (c-w/2) - obs n (c+w/2) then
      seek obs k w n (c+r/2) (r/2)
    else seek obs k w n (c-r/2) (r/2)

theorem refineRank (p s : List ℝ) (x w ε L : ℝ) (obs : ℕ → ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (he : 0 ≤ ε) (hw : 4*ε < w) (n : ℕ) (c r : ℝ)
    (lo : 0 ≤ c-r-w/2) (hi : c+r+w/2 ≤ L) (hr : 0 ≤ r)
    (hx : |x-c| ≤ r+w/2)
    (noise : ∀ i : ℕ, i < n → ∀ t : ℝ, 0 ≤ t → t ≤ L →
      |obs i t - score t (p ++ x::s)| ≤ ε) :
    |seek obs p.length w n c r - x| ≤ w/2 + r/2^n := by
  induction n generalizing c r with
  | zero => simpa [seek,abs_sub_comm,add_comm] using hx
  | succ n ih =>
    have q := bracket p s x (c-w/2) (c+w/2) ε (obs n) hp hs
      (noise n (by omega) _ (by linarith) (by linarith))
      (noise n (by omega) _ (by linarith) (by linarith)) (by linarith)
    unfold high at q
    rw [show c+w/2-(c-w/2) = w by ring] at q
    rw [seek,show r/2^(n+1) = (r/2)/2^n by rw [pow_succ]; ring]
    obtain ⟨a,b⟩ := abs_le.mp hx
    split
    · rename_i h
      apply ih _ _ (by linarith) (by linarith) (by linarith) _
        (fun i hi' => noise i (by omega))
      rw [abs_le]
      constructor <;> linarith [q.1 h]
    · rename_i h
      apply ih _ _ (by linarith) (by linarith) (by linarith) _
        (fun i hi' => noise i (by omega))
      rw [abs_le]
      constructor <;> linarith [q.2 h]

theorem adaptive (p s : List ℝ) (x w ε L : ℝ) (obs : ℕ → ℝ → ℝ)
    (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (he : 0 ≤ ε) (hw : 4*ε < w) (hl : w ≤ L) (n : ℕ)
    (hx : 0 ≤ x) (hx' : x ≤ L)
    (noise : ∀ i : ℕ, i < n → ∀ t : ℝ, 0 ≤ t → t ≤ L →
      |obs i t - score t (p ++ x::s)| ≤ ε) :
    |seek obs p.length w n (L/2) ((L-w)/2) - x| ≤ w/2 + (L-w)/2/2^n := by
  apply refineRank p s x w ε L obs hp hs he hw n _ _ (by linarith) (by linarith)
    (by linarith) _ noise
  rw [abs_le]
  constructor <;> linarith

lemma sparse (G : Finset ℝ) (ε D : ℝ) (he : 0 ≤ ε) (hd : 0 < D)
    (m : ℕ) (size : G.card < 2*m) :
    ∃ i : ℕ, i < m ∧ unresolved (G : Set ℝ) ε (i*D) (i*D+D) := by
  classical
  induction m generalizing G with
  | zero => omega
  | succ m ih =>
    by_cases h : unresolved (G : Set ℝ) ε (m*D) (m*D+D)
    · exact ⟨m,by omega,h⟩
    unfold unresolved at h
    push Not at h
    obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := h
    have hab : b ≠ a := by linarith
    have hba : b ∈ G.erase a := Finset.mem_erase.mpr ⟨hab,hb⟩
    have hs : ((G.erase a).erase b).card < 2*m := by
      rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha]
      have hp := Finset.card_pos.mpr ⟨b,hba⟩
      rw [Finset.card_erase_of_mem ha] at hp
      omega
    obtain ⟨i,hi,hg⟩ := ih _ hs
    refine ⟨i,by omega,?_⟩
    have e : (i:ℝ)*D+D ≤ m*D := by
      have eq : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
      linarith [mul_le_mul_of_nonneg_right eq hd.le]
    intro x hx y hy hxa hyb
    by_contra! bad
    exact (not_lt.mpr (hg x (Finset.mem_erase.mpr ⟨by linarith,
      Finset.mem_erase.mpr ⟨by linarith,hx⟩⟩) y (Finset.mem_erase.mpr ⟨by linarith,
      Finset.mem_erase.mpr ⟨by linarith,hy⟩⟩) hxa hyb)) bad

-- The population size 2*n+1 and target median can be fixed before choosing G.
theorem fixedMedian (G : Finset ℝ) (ε D L : ℝ) (he : 0 ≤ ε) (hd : 0 < D)
    (m n : ℕ) (size : G.card < 2*m) (fits : m*D ≤ L)
    (decoder : (ℝ → ℝ) → ℝ) :
    ∃ (A B u v : ℝ) (obs : ℝ → ℝ), 0 ≤ A ∧ A ≤ v ∧ v ≤ u ∧ u ≤ B ∧ B ≤ L ∧
      (∀ t ∈ G, |obs t - score t (up n A u)| ≤ ε ∧
                |obs t - score t (down n B v)| ≤ ε) ∧
      ((n:ℝ)*D/(2*(n+1)) ≤ |decoder obs-u| ∨
       (n:ℝ)*D/(2*(n+1)) ≤ |decoder obs-v|) := by
  obtain ⟨i,hi,h⟩ := sparse G ε D he hd m size
  let A : ℝ := i*D
  let B := A+D
  have ab : A ≤ B := by unfold B; linarith
  have endpt : B ≤ L := by
    have e : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    unfold B A
    linarith [mul_le_mul_of_nonneg_right e hd.le]
  obtain ⟨c,ac,cb,hc⟩ := midpoint G ε A B ab h
  let u := ((n:ℝ)*B+c)/(n+1)
  let v := ((n:ℝ)*A+c)/(n+1)
  have f : (n+1 : ℝ)*u = n*B+c := by unfold u; field_simp
  have g : (n+1 : ℝ)*v = n*A+c := by unfold v; field_simp
  have hn1 : (0:ℝ) < n+1 := by positivity
  have av : A ≤ v := by apply (le_div_iff₀ hn1).mpr; linarith
  have ub : u ≤ B := by apply (div_le_iff₀ hn1).mpr; linarith
  have vu : v ≤ u := by
    apply le_of_mul_le_mul_left _ hn1
    linarith [mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg (α := ℝ) n)]
  have far : (n:ℝ)*D/(2*(n+1)) = (u-v)/2 := by
    apply (div_eq_iff (by positivity : (2:ℝ)*(n+1) ≠ 0)).mpr
    unfold B at f
    linarith
  let obs := fun t => (score t (up n A u)+score t (down n B v))/2
  refine ⟨A,B,u,v,obs,by unfold A; positivity,av,vu,ub,endpt,?_,?_⟩
  · intro t ht
    have r : |score t (up n A u)-score t (down n B v)| ≤ 2*ε := by
      refine (gap n A B c u v t av vu ub f g).trans ?_
      split
      · rename_i hs
        exact hc t ht hs.1 hs.2
      · linarith
    obtain ⟨a,b⟩ := abs_le.mp r
    unfold obs
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [far]
    rcases le_total (decoder obs) ((u+v)/2) with e|e
    · exact Or.inl (le_trans (by linarith) (neg_le_abs _))
    · exact Or.inr (le_trans (by linarith) (le_abs_self _))

theorem tenAdaptive (p s : List ℝ) (x : ℝ) (obs : ℕ → ℝ → ℝ)
    (hk : p.length = 9) (hp : ∀ y ∈ p, x ≤ y) (hs : ∀ y ∈ s, y ≤ x)
    (hx : 0 ≤ x) (hx' : x ≤ 96)
    (noise : ∀ i : ℕ, i < 5 → ∀ t : ℝ, 0 ≤ t → t ≤ 96 →
      |obs i t - score t (p ++ x::s)| ≤ 1/5) :
    |seek obs 9 1 5 48 (95/2) - x| ≤ 127/64 := by
  have h := adaptive p s x 1 (1/5) 96 obs hp hs (by norm_num) (by norm_num)
    (by norm_num) 5 hx hx' noise
  rw [hk] at h
  norm_num at h ⊢
  exact h

theorem tenFixed (G : Finset ℝ) (size : G.card ≤ 10) (decoder : (ℝ → ℝ) → ℝ) :
    ∃ (A B u v : ℝ) (obs : ℝ → ℝ), 0 ≤ A ∧ A ≤ v ∧ v ≤ u ∧ u ≤ B ∧ B ≤ 96 ∧
      (∀ t ∈ G, obs t = score t (up 9 A u) ∧ obs t = score t (down 9 B v)) ∧
      (36/5 ≤ |decoder obs-u| ∨ 36/5 ≤ |decoder obs-v|) := by
  obtain ⟨A,B,u,v,obs,a,b,c,d,e,h,q⟩ :=
    fixedMedian G 0 16 96 le_rfl (by norm_num) 6 9 (by omega) (by norm_num) decoder
  refine ⟨A,B,u,v,obs,a,b,c,d,e,?_,?_⟩
  · intro t ht
    simpa [sub_eq_zero] using h t ht
  · norm_num at q ⊢
    exact q

end
end DeepThought.LagFeedback
