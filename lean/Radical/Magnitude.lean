import Radical.Base

/-! The radical estimate and the numerical contradiction in the moving-target argument. -/
namespace RadicalSieve

open Real

lemma product_log_bound {m : ℕ} {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) (J : Fin m → ℤ)
    (hn : ∀ i, J i ≠ 0) (hr : ∀ i, (rad (J i).natAbs : ℝ) ≤ R) :
    log (rad (x * y * ∏ i, J i).natAbs : ℝ) ≤ 2 * log (ht x y) + m * log R := by
  have hH : 0 < ht x y := lt_of_lt_of_le zero_lt_one (ht_one_le hy)
  have rpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : (x * y * ∏ i, J i).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero hx hy) (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)
  have hbase : (rad (x*y).natAbs : ℝ) ≤ ht x y ^ 2 := by
    apply le_trans (Nat.cast_le.mpr (rad_le _))
    rw [Int.natAbs_mul, Nat.cast_mul, natAbs_real, natAbs_real, sq]
    exact mul_le_mul (ht_left x y) (ht_right x y) (abs_nonneg _) hH.le
  have hprod : (rad (∏ i, J i).natAbs : ℝ) ≤ R ^ m := by
    apply le_trans (Nat.cast_le.mpr (rad_prod_le _ _))
    rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i => (rad (J i).natAbs : ℝ))
      (g := fun _ => R) (fun _ _ => Nat.cast_nonneg _) (fun i _ => hr i)
  have total : (rad (x * y * ∏ i, J i).natAbs : ℝ) ≤ ht x y ^ 2 * R ^ m := by
    rw [Int.natAbs_mul]
    apply le_trans (Nat.cast_le.mpr (rad_mul_le _ _))
    rw [Nat.cast_mul]
    exact mul_le_mul hbase hprod (Nat.cast_nonneg _) (sq_nonneg _)
  have ht' := log_le_log (Nat.cast_pos.mpr (rad_pos ha)) total
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at ht'
  norm_num at ht'
  exact ht'

lemma height_log_bound {m : ℕ} (s t : Fin m → ℤ) {P : ℝ}
    (hn : ∀ j, t j ≠ 0) (hb : ∀ j, ht (s j) (t j) ≤ P) :
    (∑ j, log (ht (s j) (t j))) ≤ m * log P := by
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
    (fun j => log (ht (s j) (t j))) (log P) (fun j _ =>
      log_le_log (lt_of_lt_of_le zero_lt_one (ht_one_le (hn j))) (hb j))

lemma moving_contradiction {m : ℕ} {l W H P R C : ℝ}
    (hl : 0 < l) (hm : 20 + 20 / l < m) (hw : 1 < W) (hc : exp (C/13) < W)
    (hp : 1 ≤ P) (hr : 1 ≤ R) (hlo : P * R * W ^ l ≤ H)
    (hhi : H ≤ W ^ 2) (hphi : P ≤ W ^ 2)
    (hv : ((m : ℝ) - 1 / m) * log H ≤ 2 * log H + m * log R +
      (1 + 1 / (m : ℝ)) * ((m : ℝ) * log P) + C) : False := by
  have w0 : 0 < W := by linarith
  have p0 : 0 < P := by linarith
  have r0 : 0 < R := by linarith
  have m4 : (4 : ℝ) < m := by linarith [show (0 : ℝ) < 20/l by positivity]
  have m0 : (0 : ℝ) < m := by linarith
  have hml : 20 < (m : ℝ) * l := by
    have ha : 20/l < (m : ℝ) - 20 := by linarith
    linarith [(div_lt_iff₀ hl).mp ha]
  have wlog := log_pos hw
  have aux := log_lt_log (exp_pos (C/13)) hc
  rw [log_exp] at aux
  have lo := log_le_log (by positivity) hlo
  rw [log_mul (by positivity) (by positivity), log_mul p0.ne' r0.ne', log_rpow w0] at lo
  have hu := log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
  have pu := log_le_log p0 hphi
  rw [log_pow] at hu pu
  norm_num at hu pu
  have inv : 1 / (m : ℝ) ≤ 1/2 := (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by linarith))
  have divbound : (1 / (m : ℝ)) * log H ≤ log W := by
    calc
      _ ≤ (1 / (m : ℝ)) * (2 * log W) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (1 / 2 : ℝ) * (2 * log W) := mul_le_mul_of_nonneg_right inv (by positivity)
      _ = _ := by ring
  have id : (1 + 1 / (m : ℝ)) * ((m : ℝ) * log P) = ((m : ℝ) + 1) * log P := by
    field_simp
  rw [id] at hv
  linarith only [aux, hu, pu, hv, divbound, mul_le_mul_of_nonneg_left lo m0.le,
    mul_lt_mul_of_pos_right hml wlog]

end RadicalSieve
