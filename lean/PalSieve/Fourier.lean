import PalSieve.Envelope
import PalSieve.AllDigits
import PalSieve.Product

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma early_cost {ε x K : ℝ} (he : 0 < ε) (hx : 1 ≤ x) (hk : 0 ≤ K) :
    logs x ^ 2 * (K * x ^ ((1:ℝ)/2 - 3*ε/4)) ≤
      (1 + (ε/8)⁻¹)^2 * K * x^((1:ℝ)/2-ε/2) := by
  have hx' := zero_lt_one.trans_le hx
  have hl := logs_pos hx
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hl.le (logs_power (by positivity : 0 < ε/8) hx) 2)
      (by positivity)).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hx'.le,
    show (1:ℝ)/2-ε/2 = ε/8*((2:ℕ):ℝ) + (1/2 - 3*ε/4) by push_cast;ring,
    Real.rpow_add hx']
  ring

/-- The finite Fourier reduction of (114), including all short lengths. -/
theorem medium_fourier {b : ℕ} (hb : 2 ≤ b) : MediumFourier b := by
  intro ε he _
  obtain ⟨K,hK,hh⟩ := raw_early hb he
  let H := (1 + (ε/8)⁻¹)^2 * K
  have hH : 0 < H := by unfold H;positivity
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hm := mb_pos hb
  refine ⟨32*(b:ℝ)^2*mb b * (H+1),by positivity,?_⟩
  intro x D Q hx hd hq h A ha hA
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hs (i : ℕ) (k : ℤ) (hi : (b:ℝ)^i ≤ Real.sqrt x) :
      raw b D Q (shift b k) (Phi b i) ≤ K * x ^ ((1:ℝ)/2 - 3*ε/4) + A := by
    rcases le_total ((b:ℝ)^i) (x ^ ((1:ℝ)/2-ε)) with hh'|hh'
    · exact (hh x D Q _ i hx hd hq h hh').trans (le_add_of_nonneg_right ha)
    · exact (hA i k hh' hi).trans (le_add_of_nonneg_left (by positivity))
  apply (unweighted_all hb hx1 hd hq (by positivity) hs).trans
  rw [mul_assoc _ (H+1),mul_add,mul_add (H+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add ((early_cost he hx1 hK.le).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : H ≤ H+1) (by positivity)))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hH.le))

/-- The unrestricted product level uses just the small-radical sieve. -/
theorem full_product (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) :
    ProductLevel b (1/4) :=
  product_of_fourier hA hb (medium_fourier hb)

theorem one_quarter (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b) :
    ProductLevel b (1/4) :=
  full_product (sieve_input hV) hb

/-- Theorem 1. The moving-target statement is the sole external input. -/
theorem one_eighth (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b) :
    SquarefreeLevel b (1/8) :=
  eighth_of_fourier hV hb (medium_fourier hb)

end

end PalSieve
