import PalSieve.Blocks
import PalSieve.Saving

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- Uniform level for unweighted palindrome classes modulo q times a square. -/
def ProductLevel (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧
    ∀ x D Q : ℝ, 2 ≤ x → 1 ≤ D → 1 ≤ Q → D * Q ≤ x ^ (θ - ε) →
      unweighted b x D Q ≤ K * target σ x

/-- Level of distribution with square-free weights, over all admissible moduli. -/
def SquarefreeLevel (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧
    ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q → Q ≤ x ^ (θ - ε) →
      distribution b x Q ≤ K * target σ x

lemma small_q {θ ε x Q : ℝ} (ht : θ ≤ 1) (he : 0 < ε) (hx : 1 ≤ x)
    (hq : Q ≤ x ^ (θ/2 - ε)) : Q ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact hq.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

lemma large_square {θ ε x D Q : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ D)
    (hq : Q ≤ x ^ (θ/2 - ε)) (h : x ^ (θ - ε) < D * Q) :
    x ^ (θ/2) < D ∧ Real.sqrt (Q / D) ≤ x ^ (-ε/2) := by
  have hx0 := zero_lt_one.trans_le hx
  have hd0 := zero_lt_one.trans_le hd
  have hd' : x ^ (θ/2) < D := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ x ^ (θ/2 - ε))
    rw [← Real.rpow_add hx0,show θ/2 + (θ/2-ε) = θ-ε by ring]
    exact h.trans_le (mul_le_mul_of_nonneg_left hq hd0.le)
  refine ⟨hd',(Real.sqrt_le_left (by positivity)).mpr ?_⟩
  rw [div_le_iff₀ hd0, ← Real.rpow_mul_natCast hx0.le]
  calc
    _ ≤ _ := hq
    _ = x ^ (-ε/2 * ((2:ℕ):ℝ)) * x ^ (θ/2) := by
      rw [← Real.rpow_add hx0]; push_cast; ring_nf
    _ ≤ _ := by gcongr

lemma complement_cost {x Q D K θ ε : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hx : 1 ≤ x) (hd : 1 ≤ D) (hq : 1 ≤ Q) (hk : 0 < K)
    (he : 0 < ε) (he' : ε < θ/2)
    (hQ : Q ≤ x ^ (θ/2 - ε)) (h : x ^ (θ - ε) < D * Q)
    (htail : sqTail b x Q D ≤ K * x ^ ((1:ℝ)/2 + ε/4) * Real.sqrt (Q/D)) :
    pairBlock b x Q D ≤ (K + 32 * b) * x ^ ((1:ℝ)/2 - ε/4) := by
  have hx0 := zero_lt_one.trans_le hx
  have hd0 := zero_lt_one.trans_le hd
  have hq0 := zero_lt_one.trans_le hq
  obtain ⟨ht,hr⟩ := large_square hx hd hQ h
  have htail' : sqTail b x Q D ≤ K * x ^ ((1:ℝ)/2 - ε/4) := by
    apply htail.trans
    calc
      _ ≤ K * x ^ ((1:ℝ)/2 + ε/4) * x ^ (-ε/2) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
  have hmain : Real.sqrt x / D ≤ x ^ ((1:ℝ)/2 - ε/4) := by
    rw [div_le_iff₀ hd0, Real.sqrt_eq_rpow]
    calc
      _ = x ^ ((1:ℝ)/2 - ε/4) * x ^ (ε/4) := by rw [← Real.rpow_add hx0]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : ε/4 ≤ θ/2)).trans ht.le)
        (by positivity)
  rw [add_mul]
  apply (pair_to_tail hb hx hq0 hd0).trans
  rw [mul_div_assoc]
  exact add_le_add htail' (mul_le_mul_of_nonneg_left hmain (by positivity))

lemma transfer_pair (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b)
    {θ : ℝ} (ht : θ ≤ 1) (hF : ProductLevel b θ)
    {ε : ℝ} (he : 0 < ε) (he' : ε < θ/2) :
    ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1/2 ∧ 0 < K ∧
      ∀ x Q D : ℝ, 2 ≤ x → 1 ≤ Q → Q ≤ x ^ (θ/2 - ε) → 1 ≤ D → D ≤ Real.sqrt x →
        pairBlock b x Q D ≤ K * target σ x := by
  obtain ⟨τ,H,hτ,hH,hf⟩ := hF ε he (by linarith)
  have hr : 0 < ε/4 := by positivity
  obtain ⟨L,hL,hp⟩ := palindrome_tail_product hV hr hb
  let σ := min τ (ε/4)
  let B := (L + 32 * b) * Real.exp (ε/4)
  have hb' : 0 < B := by unfold B; positivity
  have hs : 0 < σ := lt_min hτ hr
  have hs' : σ ≤ ε/4 := min_le_right _ _
  refine ⟨σ,H+B,hs,by linarith,by positivity,?_⟩
  intro x Q D hx hq hQ hd hD
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  rcases le_or_gt (D*Q) (x ^ (θ - ε)) with h|h
  · apply (pair_to_fourier b x Q D).trans
    apply (hf x D Q hx hd hq h).trans
    exact mul_le_mul (le_add_of_nonneg_right hb'.le) (target_mono (min_le_left _ _) _)
      (target_pos _ hx0).le (by positivity)
  · have hprod : Q * D ≤ x :=
      (mul_le_mul (small_q ht he hx1 hQ) hD (by linarith) (by positivity)).trans_eq
        (Real.mul_self_sqrt hx0.le)
    apply (complement_cost hb hx1 hd hq hL he he' hQ h (hp x Q D hx hq hd hD hprod)).trans
    calc
      _ ≤ (L + 32 * b) * (Real.exp (ε/4) * target (ε/4) x) :=
        mul_le_mul_of_nonneg_left (power_target hx1 hr.le) (by positivity)
      _ = B * target (ε/4) x := by unfold B; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hH.le) (target_mono hs' _)
        (target_pos _ hx0).le (by positivity)

lemma transfer_finish {b : ℕ} {x Q σ K : ℝ} (hx : 1 ≤ x) (hq : 1 ≤ Q) (hQ : Q ≤ x)
    (hs' : σ ≤ 1/2) (hk : 0 < K) :
    2 * logs Q * (2 * logs x * (K * target σ x) + 16 * b) ≤
      (4 * K + 32 * b * Real.exp (1/2)) * (logs x ^ 2 * target σ x) := by
  have hx0 := zero_lt_one.trans_le hx
  have hh := target_pos σ hx0
  have hl := logs_one hx
  have ht := (one_target hx).trans
    (mul_le_mul_of_nonneg_left (target_mono hs' x) (Real.exp_pos _).le)
  have h := logs_mono (zero_lt_one.trans_le hq) hQ
  have h₁ : 1 ≤ logs x * (Real.exp (1/2) * target σ x) :=
    one_le_mul_of_one_le_of_one_le hl ht
  have hl' := logs_pos hx
  calc
    _ ≤ 2 * logs x * (2 * logs x * (K * target σ x) +
        16 * b * (logs x * (Real.exp (1/2) * target σ x))) := by
      exact mul_le_mul (by gcongr) (add_le_add le_rfl (le_mul_of_one_le_right
        (by positivity) h₁)) (by positivity) (by positivity)
    _ = _ := by ring

theorem transfer (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b)
    {θ : ℝ} (ht : θ ≤ 1) (hF : ProductLevel b θ) : SquarefreeLevel b (θ/2) := by
  intro ε he he'
  obtain ⟨σ,K,hs,hs',hK,h⟩ := transfer_pair hV hb ht hF he he'
  obtain ⟨L,hL,hlog⟩ := absorb_logs 2 hs
  refine ⟨σ/2,(4 * K + 32 * b * Real.exp (1/2)) * L,by positivity,by positivity,?_⟩
  intro x Q hx hq hQ
  have hx1 : 1 ≤ x := by linarith
  have hQx := (small_q ht he hx1 hQ).trans (root_between hx1).2
  have ht' := target_pos σ (zero_lt_one.trans_le hx1)
  apply (distribution_blocks hb hx1 hq (M := K * target σ x) (by positivity)
    (fun R D hr hR hd hD => h x R D hx hr (hR.trans hQ) hd hD)).trans
  apply (transfer_finish hx1 hq hQx hs' hK).trans
  rw [mul_assoc _ L]
  exact mul_le_mul_of_nonneg_left (hlog x hx1) (by positivity)

/-- The first route only uses the small range estimate. -/
theorem one_tenth (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b)
    (small_range : ProductLevel b (1/5)) : SquarefreeLevel b (1/10) := by
  convert transfer hV hb (by norm_num) small_range using 1
  norm_num

end

end PalSieve
