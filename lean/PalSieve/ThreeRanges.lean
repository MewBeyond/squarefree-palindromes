import PalSieve.Spacing

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- The thresholds are chosen in order, starting with the long moment P. -/
lemma three_ranges {a t S δ η : ℝ} {p P : ℕ} (hs : 1 ≤ S)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : a*t ≤ 1)
    (h₁ : η*p ≤ δ) (h₂ : 4*δ*P ≤ 1/2) :
    a*t ≤ S^(-2*η)*a + S^(-2*δ)*t^p + S^((1:ℝ)/2)*(a*t)^P := by
  have hs0 := zero_lt_one.trans_le hs
  have h₀ : 0 ≤ S^((1:ℝ)/2)*(a*t)^P := by positivity
  rcases le_or_gt t (S^(-2*η)) with h|h
  · exact (mul_comm a t).le.trans ((mul_le_mul_of_nonneg_right h ha).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right h₀)))
  rcases le_or_gt (a*t) (S^(-4*δ)) with h'|h'
  · apply h'.trans
    apply le_trans _ ((le_add_of_nonneg_left (by positivity : 0 ≤ S^(-2*η)*a)).trans
      (le_add_of_nonneg_right h₀))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h.le p) (by positivity))
    rw [← Real.rpow_mul_natCast hs0.le,← Real.rpow_add hs0]
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  apply hu.trans
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h'.le P) (by positivity))
  rw [← Real.rpow_mul_natCast hs0.le,← Real.rpow_add hs0]
  exact Real.one_le_rpow hs (by linarith)

lemma three_budget {S W H J K δ η : ℝ} (hs : 1 ≤ S) (hw : S ≤ W)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (he : η ≤ δ) (hd : δ ≤ 1/4) :
    S^(-2*η)*(H*S^η*W) + S^(-2*δ)*(J*W*S^δ) + S^((1:ℝ)/2)*(K*S^((1:ℝ)/4)) ≤
      (H+J+K)*W*S^(-η) := by
  have hs0 := zero_lt_one.trans_le hs
  have hw0 := hs0.trans_le hw
  have hm (r : ℝ) : S^(-2*r)*S^r = S^(-r) := by rw [← Real.rpow_add hs0];ring_nf
  have h₁ := Real.rpow_le_rpow_of_exponent_le hs (neg_le_neg he)
  have h₂ : S^((1:ℝ)/2)*S^((1:ℝ)/4) ≤ W*S^(-η) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [← Real.rpow_add hs0]
    calc
      _ ≤ S^((1:ℝ)+ -η) := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
      _ = _ := by rw [Real.rpow_add hs0,Real.rpow_one]
  calc
    _ = H*W*(S^(-2*η)*S^η) + J*W*(S^(-2*δ)*S^δ) +
        K*(S^((1:ℝ)/2)*S^((1:ℝ)/4)) := by ring
    _ ≤ H*W*S^(-η) + J*W*S^(-η) + K*(W*S^(-η)) := by
      rw [hm,hm]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
        (mul_le_mul_of_nonneg_left h₂ hk)
    _ = _ := by ring

def firstTwo (b v t : ℕ) (x : ℝ) :=
  seg b (2*v+t+1) 0 v x * seg b (2*v+t+1) v v x

lemma two_factor (b v t : ℕ) (x : ℝ) :
    whole b (2*v+t+1) x =
      firstTwo b v t x * whole b (t+1) ((b:ℝ)^(2*v)*x) := by
  rw [tail_move (show 2*v < 2*v+t+1 by omega),
    show 2*v+t+1-2*v=t+1 by omega,firstTwo]
  congr 1
  rw [show 2*v=v+v by omega,seg_split,zero_add]

lemma initial_mean {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ (C R β : ℝ) (v t : ℕ), 1 ≤ C → 1 ≤ R →
      v = span b (R*C) → t ≤ v →
      joint b C R β (firstTwo b v t) ≤ H*(R*C)^η*(R*C^2) := by
  obtain ⟨H,hH,h⟩ := overlap_outer hb he
  refine ⟨H,hH,?_⟩
  intro C R β v t hc hr heq ht
  have hr0 := zero_lt_one.trans_le hr
  have hc0 := zero_lt_one.trans_le hc
  obtain ⟨h₁,h₂⟩ := span_bounds hb (one_le_mul_of_one_le_of_one_le hr hc)
  subst v
  apply le_of_sq_le_sq _ (by positivity)
  apply (mean_cauchy _ _ _ (seg b _ 0 _) (seg b _ _ _)).trans
  rw [sq]
  exact mul_le_mul (h C R β _ _ 0 hc hr h₁ h₂ ht (Nat.zero_le _))
    (h C R β _ _ _ hc hr h₁ h₂ ht le_rfl) (mean_nonneg fun _ => sq_nonneg _)
    (by positivity)

lemma mean_add (s : Finset Pair) (H : ℕ → Finset ℕ) (β : ℝ) (f g : ℝ → ℝ) :
    mean s H β (fun x => f x + g x) = mean s H β f + mean s H β g := by
  simp only [mean,sum_add_distrib]

lemma threshold_sum {b v t p P : ℕ} {C R δ η : ℝ} (hs : 1 ≤ R*C)
    (h₁ : η*p ≤ δ) (h₂ : 4*δ*P ≤ 1/2) (β : ℝ) :
    joint b C R β (whole b (2*v+t+1)) ≤
      (R*C)^(-2*η) * joint b C R β (firstTwo b v t) +
      (R*C)^(-2*δ) * joint b C R ((b:ℝ)^(2*v)*β) (fun x => whole b (t+1) x ^ p) +
      (R*C)^((1:ℝ)/2) * joint b C R β (fun x => whole b (2*v+t+1) x ^ P) := by
  have hf : Circular (fun x => whole b (t+1) x ^ p) :=
    fun _ _ h => congrArg (· ^ p) (seg_phase h _ _ _ _)
  rw [← joint_move C R β (2*v) hf]
  unfold joint
  rw [← mean_mul,← mean_mul,← mean_mul,← mean_add,← mean_add]
  apply mean_mono
  intro x
  have hu : whole b (2*v+t+1) x ≤ 1 := seg_le _ _ _ _ _
  rw [two_factor] at hu ⊢
  exact three_ranges hs (mul_nonneg (seg_nonneg _ _ _ _ _) (seg_nonneg _ _ _ _ _))
    (seg_nonneg _ _ _ _ _) hu h₁ h₂

def fifthLength (b : ℕ) (S : ℝ) : ℕ :=
  2 * span b S + (span b S / 2 + 1) + 1

/-- An elementary gain at the length needed for (107). -/
theorem elementary_gain {b : ℕ} (hb : 2 ≤ b) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R →
      fifthLength b (R*C) ≤ N →
      joint b C R β (whole b N) ≤ L * (R*C^2) * (R*C)^(-η) := by
  obtain ⟨P,K,hP,hK,h⟩ := farey_moment hb (by norm_num : (0:ℝ) < 1/4)
  let δ : ℝ := 1/(8*P)
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/4 := by
    have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
    unfold δ;exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₂ : 4*δ*P ≤ 1/2 := by unfold δ;field_simp;norm_num
  obtain ⟨p,J,hp,hJ,g⟩ := grid_moment hb hd
  let η := δ/p
  have he : 0 < η := by unfold η;positivity
  have he' : η ≤ δ := div_le_self hd.le (by exact_mod_cast (show 1 ≤ p from hp))
  have h₁ : η*p ≤ δ := (div_mul_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)).le
  obtain ⟨H,hH,hout⟩ := initial_mean hb he
  refine ⟨η,H+J+K,he,by positivity,?_⟩
  intro C R β N hc hr hn
  let v := span b (R*C)
  let t := v/2+1
  have hv : 1 ≤ v := Nat.succ_pos _
  have ht : t ≤ v := by unfold t;omega
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hw : R*C ≤ R*C^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  let γ := (b:ℝ)^(N-fifthLength b (R*C))*β
  have hh := h C R γ (2*v+v/2) hc hr (by change 4*v ≤ _;omega)
    (by change _ ≤ 6*v+2;omega)
  rw [show 2*v+v/2+2=2*v+t+1 by unfold t;omega] at hh
  have hg := g C R ((b:ℝ)^(2*v)*γ) (v/2) hc hr (by change v ≤ _;omega)
    (by change _ ≤ 6*v+2;omega)
  apply (reduce_centre (b := b) hn (by unfold fifthLength;omega) C R β).trans
  apply (threshold_sum (b := b) (v := v) (t := t) hs h₁ h₂ γ).trans
  apply le_trans _ (three_budget hs hw hJ.le hK.le he' hd')
  have hs0 := zero_lt_one.trans_le hs
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hout C R γ v t hc hr rfl ht)
    (by positivity)) (mul_le_mul_of_nonneg_left hg (by positivity)))
    (mul_le_mul_of_nonneg_left hh (by positivity))

end

end PalSieve
