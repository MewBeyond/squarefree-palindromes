import PalSieve.Digits

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open scoped ComplexConjugate

lemma phase_fraction (z : ℤ) {m : ℕ} (hm : 0 < m) :
    phase ((z : ℝ) / m) = 1 ↔ m ∣ z.natAbs := by
  rw [phase_eq_one_iff,← Int.natCast_dvd]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨k,hk⟩
    rw [div_eq_iff hm',mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    field_simp

lemma orthogonality (z : ℤ) {m : ℕ} (hm : 0 < m) :
    (∑ h ∈ range m, phase ((z : ℝ) * ((h : ℝ) / m))) =
      if m ∣ z.natAbs then (m : ℂ) else 0 := by
  have he (h : ℕ) :
      phase ((z : ℝ) * ((h : ℝ)/m)) = phase ((z : ℝ)/m) ^ h := by
    rw [← phase_scale]
    congr 1; ring
  simp_rw [he]
  split
  next h => simp [(phase_fraction z hm).mpr h]
  next h =>
    rw [geom_sum_eq (mt (phase_fraction z hm).mp h), ← phase_scale, mul_div_cancel₀ _
      (by positivity : (m : ℝ) ≠ 0),phase_int,sub_self,zero_div]

lemma complete_shift (z : ℤ) (β : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖∑ h ∈ Icc 1 m, phase ((z : ℝ) * (h / (m : ℝ) + β))‖ =
      if m ∣ z.natAbs then (m : ℝ) else 0 := by
  rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,show Order.succ m - 1 = m by rfl]
  have hs (h : ℕ) : phase ((z : ℝ) * (((1+h : ℕ) : ℝ) / m + β)) =
      phase ((z : ℝ) * ((h : ℝ) / m)) * phase ((z : ℝ) * (1 / (m : ℝ) + β)) := by
    rw [← phase_add]
    push_cast
    congr 1
    ring
  simp_rw [hs]
  rw [← sum_mul,orthogonality z hm,norm_mul,phase_norm,mul_one]
  split <;> simp

lemma norm_square_expand {ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : ℝ) :
    ((‖∑ t ∈ s, phase (f t * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ s, ∑ u ∈ s, phase (((f t : ℤ) - f u : ℤ) * x) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,phase_sub]

end

end PalSieve
