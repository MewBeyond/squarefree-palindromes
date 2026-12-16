import PalSieve.Correlations
import PalSieve.Permutation
import PalSieve.Mixture
import PalSieve.Balance

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma joint_outer {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N L M : ℕ), 1 ≤ C → 1 ≤ R → L+M < N →
      R*C / (b : ℝ)^M ≤ b →
      joint b C R β (fun x => seg b N L M x ^ 2) ≤
        K * ((b : ℝ)^N)^δ * (R*C^2) := by
  obtain ⟨K,hK,h⟩ := outer_estimate hb δ hd
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb'
  refine ⟨b+K,by positivity,?_⟩
  intro C R β N L M hc hr hl hz
  have hr0 := zero_lt_one.trans_le hr
  apply (joint_full (fun _ => sq_nonneg _)).trans
  apply (h C R β N L M hc hr hl).trans
  have hy := Real.one_le_rpow (one_le_pow₀ (n := N) hb') hd.le
  rw [mul_comm _ (R*C^2), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hz.trans (le_mul_of_one_le_right hb0.le hy)) le_rfl

lemma split_cauchy {b N M : ℕ} (h : M < N) (C R β : ℝ) :
    joint b C R β (whole b N)^2 ≤
      joint b C R β (fun x => seg b N 0 M x ^ 2) *
      joint b C R ((b : ℝ)^M*β) (fun x => whole b (N-M) x ^ 2) := by
  have hc : Circular (fun x => whole b (N-M) x ^ 2) :=
    (seg_circular _ _ _ _).sq
  rw [← joint_move C R β M hc]
  conv_lhs => arg 1; arg 5; ext x; rw [tail_move h]
  exact mean_cauchy _ _ _ _ (fun x => whole b (N-M) ((b : ℝ)^M*x))

lemma cauchy_finish {a p q H L V Z : ℝ} (hh : 0 ≤ H) (hl : 0 ≤ L) (hv : 0 ≤ V)
    (hz : 0 ≤ Z) (hq : 0 ≤ q) (h : a^2 ≤ p*q) (h₁ : p ≤ H*V) (h₂ : q ≤ L*V*Z^2) :
    a ≤ (H+L)*V*Z := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (h.trans (mul_le_mul h₁ h₂ hq (by positivity))).trans
  calc
    _ = (H*L)*(V*Z)^2 := by ring
    _ ≤ (H+L)^2*(V*Z)^2 := by gcongr; nlinarith [mul_nonneg hh hl]
    _ = _ := by ring

def shape (C R Y : ℝ) := R*C / Real.sqrt Y + C ^ (-(1/4:ℝ))

lemma shape_nonneg {C R Y : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) :
    0 ≤ shape C R Y := by unfold shape; positivity

theorem whole_mean (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b)
    {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R → 1 ≤ N →
      R*C ≤ (b : ℝ)^N →
      joint b C R β (whole b N) ≤ K * (((b : ℝ)^N)^η * (R*C^2)) *
        shape C R ((b : ℝ)^N) := by
  obtain ⟨H,hH,hout⟩ := joint_outer hb he
  obtain ⟨L,hL,hin⟩ := inner_mean hA hb he
  refine ⟨H + L*(b+1),by positivity,?_⟩
  intro C R β N hc hr hn hw
  obtain ⟨M,hM,hu,hv⟩ := digit_balance hb hn hc hr hw
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr0 := zero_lt_one.trans_le hr
  have hc0 := zero_lt_one.trans_le hc
  apply cauchy_finish hH.le (by positivity) (by positivity) (shape_nonneg hc0.le hr0.le)
    (mean_nonneg (fun _ => sq_nonneg _)) (split_cauchy hM C R β)
  · exact (hout C R β N 0 M hc hr (by omega) hu).trans_eq (mul_assoc _ _ _)
  · apply (hin C R _ _ (N-M) hc hr hw (by omega)).trans
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by unfold shape; ring)

/-- Theorem 3, uniform over real translations. -/
theorem joint_digits (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R → 1 ≤ N →
      R*C ≤ (b : ℝ)^N →
      joint b C R β (Phi b N) ≤
        K * ((b : ℝ)^N)^(1+η) * (R*C^2) *
        (R*C / Real.sqrt ((b : ℝ)^N) + C ^ (-(1/4:ℝ))) := by
  obtain ⟨K,hK,h⟩ := whole_mean hA hb he
  refine ⟨K,hK,?_⟩
  intro C R β N hc hr hn hw
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  apply (mean_mono (phi_le (by omega : 1 ≤ b) N)).trans
  rw [mean_mul]
  apply (mul_le_mul_of_nonneg_left (h C R β N hc hr hn hw) (by positivity)).trans_eq
  rw [Real.rpow_add (by positivity : 0 < (b : ℝ)^N),Real.rpow_one]
  unfold shape
  ring

theorem joint_digits_of_moving_targets (hV : TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R → 1 ≤ N →
      R*C ≤ (b : ℝ)^N →
      joint b C R β (Phi b N) ≤
        K * ((b : ℝ)^N)^(1+η) * (R*C^2) * shape C R ((b : ℝ)^N) :=
  joint_digits (sieve_input hV) hb he

end

end PalSieve
