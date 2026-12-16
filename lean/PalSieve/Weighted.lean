import PalSieve.Window
import PalSieve.Tail

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma tau_trivial (n : ℕ) : tau n ≤ n := by
  exact Nat.cast_le.mpr (Nat.card_divisors_le_self _)

lemma reduced_card (m : ℕ) : ((reduced m).card : ℝ) ≤ m := by
  apply Nat.cast_le.mpr
  exact (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Icc])

lemma weighted_le {b : ℕ} {C R A β : ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (ha : 0 ≤ A) (h : ∀ p ∈ primitivePairs b C R, tau p.2 ≤ A) :
    weighted b C R β f ≤ A * joint b C R β f := by
  rw [joint,mean,mul_sum]
  have hs : primitivePairs b C R ⊆ unitPairs b C R := fun _ hp => (primitive_detail hp).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg ha (sum_nonneg fun _ _ => hf _)))
  exact sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_right (h p hp) (sum_nonneg fun _ _ => hf _)

lemma weighted_pointwise {b : ℕ} {C R A β : ℝ} {f : ℝ → ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R)
    (ha : 0 ≤ A) (h : ∀ p ∈ primitivePairs b C R, ∀ i ∈ reduced (modulus p),
      f (i / (modulus p : ℝ) + β) ≤ A) :
    weighted b C R β f ≤ (R*C^2) * (R*C)^2 * A := by
  have hc0 := zero_lt_one.trans_le hc
  have hr0 := zero_lt_one.trans_le hr
  have hs : primitivePairs b C R ⊆ pairs C R :=
    fun _ hp => unit_subset _ _ _ (primitive_detail hp).1
  calc
    _ ≤ R*C * (R*C * (R*C^2*A)) := by
      apply sum_budget _ ((Nat.cast_le.mpr (card_le_card hs)).trans (card_pairs hc0.le hr0.le))
        (by positivity)
      intro p hp
      have hu := ((mem_pairs.mp (hs hp)).2.2).trans (le_mul_of_one_le_right hr0.le hc)
      have h₁ := (tau_trivial _).trans hu
      apply le_trans (mul_le_mul_of_nonneg_left
        (sum_budget _ ((reduced_card _).trans (modulus_le (hs hp))) ha (h p hp))
        (tau_nonneg _))
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

/-- A power gain parametrized by the exponent of the product range. -/
def GainAt (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
    ∀ (x C R β : ℝ) (N : ℕ), 1 ≤ x → onset b ε ≤ x → 1 ≤ C → 1 ≤ R →
      R*C ≤ 2*x^(θ-ε) → x^((1:ℝ)/2-ε) ≤ (b:ℝ)^N →
      joint b C R β (whole b N) ≤ K * (R*C^2) * (R*C)^(-κ)

lemma quarter_gain (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) : GainAt b (1/4) := by
  intro ε he he'
  obtain ⟨κ,K,hk,hK,h⟩ := overlap_gain hA hb he (by linarith : ε ≤ 1)
  refine ⟨κ,K,hk,hK,?_⟩
  intro x C R β N hx hx' hc hr hs hn
  have hp := one_le_mul_of_one_le_of_one_le hr hc
  exact h C R β N hc hr (window_span hb hx he he' hx' hp hs hn)

lemma weighted_gain {b : ℕ} {θ ε : ℝ} (hG : GainAt b θ) (he : 0 < ε) (he' : ε < θ) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ (x C R β : ℝ) (N : ℕ),
      1 ≤ x → onset b ε ≤ x → 1 ≤ C → 1 ≤ R → R*C ≤ 2*x^(θ-ε) →
      x^((1:ℝ)/2-ε) ≤ (b:ℝ)^N →
      weighted b C R β (whole b N) ≤ K * (R*C^2) * (R*C)^(-κ) := by
  obtain ⟨κ,K,hk,hK,h⟩ := hG ε he he'
  have hκ : 0 < κ/2 := by positivity
  obtain ⟨T,hT,hdv⟩ := divisor_bound hκ
  refine ⟨κ/2,T*K,hκ,by positivity,?_⟩
  intro x C R β N hx hx' hc hr hrc hn
  have hc0 := zero_lt_one.trans_le hc
  have hr0 := zero_lt_one.trans_le hr
  have hs := mul_pos hr0 hc0
  have ht (p) (hp : p ∈ primitivePairs b C R) : tau p.2 ≤ T * (R*C)^(κ/2) := by
    have hh := (mem_pairs.mp (unit_subset _ _ _ (primitive_detail hp).1)).2
    have hu := hh.2.trans (le_mul_of_one_le_right hr0.le hc)
    exact (hdv _ hh.1.ne').trans (by gcongr)
  apply (weighted_le (fun _ => seg_nonneg _ _ _ _ _) (by positivity) ht).trans
  apply (mul_le_mul_of_nonneg_left (h x C R β N hx hx' hc hr hrc hn) (by positivity)).trans_eq
  rw [show (R*C)^(-(κ/2)) = (R*C)^(κ/2) * (R*C)^(-κ) by
    rw [← Real.rpow_add hs]; ring_nf]
  ring

theorem weighted_window {b : ℕ} (hb : 2 ≤ b) {θ ε : ℝ}
    (htheta : θ ≤ 1/4) (hG : GainAt b θ) (he : 0 < ε) (he' : ε < θ) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ (x C R : ℝ) (N : ℕ) (k : ℤ),
      2 ≤ x → onset b ε ≤ x → 1 ≤ C → 1 ≤ R →
      R*C ≤ 2 * x^(θ-ε) → x ^ ((1:ℝ)/2-ε) ≤ (b:ℝ)^N →
      (b : ℝ)^N ≤ Real.sqrt x →
      weighted b C R (shift b k) (Phi b N) ≤ K * (R*C^2) * target σ x := by
  obtain ⟨κ,L,hκ,hL,hl⟩ := weighted_gain hG he he'
  obtain ⟨c,H,hc,hH,hh⟩ := col_decay hb
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hlog := Real.log_pos hb'
  obtain ⟨σ,hs,hσ⟩ := two_scales hc (by positivity : 0 < 4*Real.log b) hκ
  refine ⟨σ,L+H,hs,by positivity,?_⟩
  intro x C R N k hx hx' hC hR hscale hn hy
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hc0 := zero_lt_one.trans_le hC
  have hr0 := zero_lt_one.trans_le hR
  have hp := save_pos σ x
  have hb0 := zero_lt_one.trans hb'
  have hw : 0 < R*C^2 := by positivity
  have ht : weighted b C R (shift b k) (whole b N) ≤
      (L+H) * (R*C^2) * save σ x := by
    rcases (primitivePairs b C R).eq_empty_or_nonempty with h|⟨p,hp'⟩
    · rw [weighted,h,sum_empty]
      positivity
    have h₀ := (primitive_detail hp').2.2.2
    have h₁ : 1 < R*C := by linarith
    rcases hσ _ _ N h₁ hx1 (window_logs hx1 (he'.trans_le htheta) hn) with hg|hg
    · apply (hl x C R _ _ hx1 hx' hC hR hscale hn).trans
      gcongr
      linarith
    · let E := Real.exp (-c * (N / Real.log (R*C)))
      have he0 : 0 < E := Real.exp_pos _
      have hpw (z) (hz : z ∈ primitivePairs b C R) (i) (hi : i ∈ reduced (modulus z)) :
          whole b N (i / (modulus z : ℝ) + shift b k) ≤ H*E := by
        obtain ⟨hu,hm,hg',_⟩ := primitive_detail hz
        apply hh _ _ _ _ k h₀ hm hg' (mem_filter.mp hi).2
        apply (modulus_le (unit_subset b C R hu)).trans
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      calc
        _ ≤ _ := weighted_pointwise hC hR (by positivity) hpw
        _ = H * (R*C^2) * ((R*C)^2 * E) := by ring
        _ ≤ _ := by
          change (R*C)^2 * E ≤ save σ x at hg
          gcongr
          linarith
  apply (weighted_mono (phi_le (by omega : 1 ≤ b) N)).trans
  rw [weighted_mul]
  exact (mul_le_mul hy ht
    (show 0 ≤ weighted b C R (shift b k) (whole b N) from
      sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _)
        (sum_nonneg fun _ _ => seg_nonneg _ _ _ _ _)) (Real.sqrt_nonneg _)).trans_eq
        (by unfold target; ring)

end

end PalSieve
