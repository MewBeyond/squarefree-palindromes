import PalSieve.Fourier
import PalSieve.ThreeRanges

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma fifth_window {b N : ℕ} (hb : 2 ≤ b) {x S ε : ℝ} (hx : 1 ≤ x)
    (he : 0 < ε) (hlarge : onset b ε ≤ x) (hs : 1 ≤ S)
    (h : S ≤ 2 * x ^ ((1:ℝ)/5 - ε)) (hn : x ^ ((1:ℝ)/2 - ε) ≤ (b : ℝ)^N) :
    fifthLength b S ≤ N := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl := Real.log_pos (by linarith : (1:ℝ) < b)
  have hx0 := zero_lt_one.trans_le hx
  have h₀ := Real.log_le_log (by unfold onset; positivity) hlarge
  rw [onset,Real.log_exp,div_le_iff₀ he] at h₀
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hs) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hx0] at h₁
  have h₂ := Real.log_le_log (by positivity) hn
  rw [Real.log_rpow hx0, Real.log_pow] at h₂
  have h₃ : (span b S : ℝ) * Real.log b ≤ 2 * Real.log b + (1/5-ε) * Real.log x := by
    rw [span,Nat.cast_succ]
    linarith [depth_bound hb hs,Real.log_le_log (by norm_num : (0:ℝ) < 2) hb']
  have h₄ : 2*(fifthLength b S : ℝ) ≤ 5*(span b S:ℝ)+4 := by
    exact_mod_cast (show 2*fifthLength b S ≤ 5*span b S+4 by unfold fifthLength;omega)
  have hh : (fifthLength b S:ℝ) * Real.log b ≤ (N:ℝ) * Real.log b := by
    linarith [mul_le_mul_of_nonneg_right h₄ hl.le]
  exact_mod_cast le_of_mul_le_mul_right hh hl

theorem fifth_gain {b : ℕ} (hb : 2 ≤ b) : GainAt b (1/5) := by
  intro ε he _
  obtain ⟨η,L,he',hL,h⟩ := elementary_gain hb
  refine ⟨η,L,he',hL,?_⟩
  intro x C R β N hx hx' hc hr hs hn
  have hp := one_le_mul_of_one_le_of_one_le hr hc
  exact h C R β N hc hr (fifth_window hb hx he hx' hp hs hn)

/-- Proposition 8.1 (107) from spacing and digit estimates alone. -/
theorem small_range {b : ℕ} (hb : 2 ≤ b) : ProductLevel b (1/5) :=
  product_level_of_gain hb (by norm_num) (fifth_gain hb) (medium_fourier hb)

/-- The proof uses the square-divisor tail and (107), without the radical sieve. -/
theorem one_tenth_direct (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b) :
    SquarefreeLevel b (1/10) :=
  one_tenth hV hb (small_range hb)

end

end PalSieve
