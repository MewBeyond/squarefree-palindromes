import Radical.Tones

namespace RadicalSieve
noncomputable section
open scoped Real ComplexConjugate

private def crossTerm (c : ℕ → ℂ) (i j : ℕ) (t : ℝ) :=
  c i * conj (c j) * tone ((i : ℤ) - j) t

private lemma cross_cont (c : ℕ → ℂ) (i j : ℕ) : Continuous (crossTerm c i j) :=
  continuous_const.mul (tone_continuous _)

private lemma expand_square (N : ℕ) (c : ℕ → ℂ) (w : ℝ) :
    ((‖wave N c w‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, crossTerm c i j w := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, wave, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ((i+1 : ℕ) : ℤ) - (j+1 : ℕ) = (i : ℤ) - j := by omega
  rw [map_mul, crossTerm, ← hn, ← tone_difference]
  ring

private lemma cross_integral (c : ℕ → ℂ) (i j : ℕ) :
    (∫ w in (0:ℝ)..1, crossTerm c i j w) =
      if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold crossTerm
  rw [intervalIntegral.integral_const_mul, tone_integral]
  by_cases h : i = j
  · subst j
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [sub_eq_zero, h]

/-- Parseval for the finite trigonometric sum. -/
theorem wave_integral (N : ℕ) (c : ℕ → ℂ) :
    (∫ w in (0:ℝ)..1, ‖wave N c w‖ ^ 2) = mass N c := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, mass, Complex.ofReal_sum]
  simp_rw [expand_square]
  rw [intervalIntegral.integral_finset_sum (f := fun i w =>
    ∑ j ∈ Finset.range N, crossTerm c i j w) (fun i _ =>
      (continuous_finset_sum _ (fun j _ => cross_cont c i j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finset_sum (f := crossTerm c i)
    (fun j _ => (cross_cont c i j).intervalIntegrable _ _)]
  simp only [cross_integral]
  simp [hi]

lemma mass_nonneg (N : ℕ) (c : ℕ → ℂ) : 0 ≤ mass N c :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma norm_freq (i : ℕ) : ‖freq i‖ = 2 * π * i := by
  simp only [freq, Int.cast_natCast, norm_mul, Complex.norm_natCast,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num
  ring

lemma slope_mass (N : ℕ) (c : ℕ → ℂ) :
    mass N (slope c) ≤ (2 * π * N)^2 * mass N c := by
  rw [mass, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h : ((i+1 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.mem_range.mp hi : i+1 ≤ N)
  rw [slope, norm_mul, norm_freq, mul_pow, mul_comm (‖c i‖ ^ 2)]
  gcongr

end
end RadicalSieve
