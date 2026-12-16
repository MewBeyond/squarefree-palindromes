import Radical.Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Integer frequencies, removal of the arbitrary shift and unit-interval orthogonality. -/
namespace RadicalSieve

noncomputable section
open scoped ComplexConjugate
open scoped Real

def phase (w : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * w)
def freq (n : ℤ) : ℂ := n * (2 * π * Complex.I)
def tone (n : ℤ) (w : ℝ) : ℂ := Complex.exp (freq n * w)

/-- The N terms are indexed by j = 0,...,N-1. -/
def signal (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (w : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, z (M + (j+1 : ℕ)) * phase ((M + (j+1 : ℕ) : ℤ) * w)

def coeff (M : ℤ) (z : ℤ → ℂ) (j : ℕ) := z (M + (j+1 : ℕ))

def wave (N : ℕ) (c : ℕ → ℂ) (w : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, c j * tone (j+1 : ℕ) w

def mass (N : ℕ) (c : ℕ → ℂ) := ∑ j ∈ Finset.range N, ‖c j‖ ^ 2

def energy (M : ℤ) (N : ℕ) (z : ℤ → ℂ) := mass N (coeff M z)

lemma tone_phase (n : ℤ) (w : ℝ) : tone n w = phase (n * w) := by
  simp only [tone, phase, freq, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

lemma tone_unit (n : ℤ) (w : ℝ) : ‖tone n w‖ = 1 := by
  unfold tone
  have e : freq n * w = (((n : ℝ) * (2 * π) * w : ℝ) : ℂ) * Complex.I := by
    unfold freq
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma tone_sum (m n : ℤ) (w : ℝ) : tone (m+n) w = tone m w * tone n w := by
  simp only [tone, freq, Int.cast_add, add_mul, Complex.exp_add]

lemma tone_difference (m n : ℤ) (w : ℝ) :
    tone m w * conj (tone n w) = tone (m-n) w := by
  unfold tone freq
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_ofNat]
  ring

lemma signal_norm (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (w : ℝ) :
    ‖signal M N z w‖ = ‖wave N (coeff M z) w‖ := by
  have e : signal M N z w = tone M w * wave N (coeff M z) w := by
    rw [signal, wave, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← tone_phase, tone_sum, coeff]
    ring
  rw [e, norm_mul, tone_unit, one_mul]

lemma tone_continuous (n : ℤ) : Continuous (tone n) := by unfold tone; fun_prop

lemma tone_derivative (n : ℤ) (w : ℝ) :
    HasDerivAt (tone n) (tone n w * freq n) w := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 w := by
    simpa using (hasDerivAt_id' w).ofReal_comp
  simpa only [tone, mul_one] using (hc.const_mul (freq n)).cexp

lemma freq_zero {n : ℤ} (h : n ≠ 0) : freq n ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (Int.cast_ne_zero.mpr h)
    (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero)

lemma tone_integral (n : ℤ) :
    (∫ w in (0:ℝ)..1, tone n w) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · simp [h, tone, freq]
  unfold tone
  rw [if_neg h, integral_exp_mul_complex (freq_zero h)]
  simp [freq, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_continuous (N : ℕ) (c : ℕ → ℂ) : Continuous (wave N c) := by
  unfold wave
  exact continuous_finset_sum _ (fun _ _ => continuous_const.mul (tone_continuous _))

def slope (c : ℕ → ℂ) (j : ℕ) := c j * freq (j+1 : ℕ)

lemma wave_derivative (N : ℕ) (c : ℕ → ℂ) (w : ℝ) :
    HasDerivAt (wave N c) (wave N (slope c) w) w := by
  apply HasDerivAt.fun_sum (A := fun i t => c i * tone (i+1 : ℕ) t)
    (A' := fun i => slope c i * tone (i+1 : ℕ) w)
  intro i _
  convert (tone_derivative (i+1 : ℕ) w).const_mul (c i) using 1
  unfold slope
  ring

end
end RadicalSieve
