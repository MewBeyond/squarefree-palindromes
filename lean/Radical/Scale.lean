import Radical.Mark

/-! The bounds on the two integer row coordinates and the height bridge. -/
namespace RadicalSieve.Plane.Basis

noncomputable section

variable {θ D B R ε : ℝ} (b : Basis θ D)

lemma row_size (hD : 1 ≤ D) (hB : 0 ≤ B) {v : V} (hv : len θ D v ≤ 3 * B / 2) :
    ht (b.row v).1 (b.row v).2 ≤ b.P B := by
  have hd : 0 < D := by linarith
  have hr := b.rho_pos hD
  have hl := zero_lt_one.trans_le (b.ell hD)
  have bound (u : ℝ) (h : D * |u| ≤ 3 * B * b.ρ) : |u| ≤ b.P B := by
    apply (le_div_iff₀ hl).mpr
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right h hl.le,
      mul_le_mul_of_nonneg_left b.lower hB]
  apply ht_le
  · apply bound
    change D * |(det v b.f : ℝ)| ≤ _
    have he := area_le θ D v b.f
    rw [abs_mul, abs_of_pos hd] at he
    exact (he.trans (mul_le_mul hv b.adjusted (len_nonneg _ _ _) (by positivity))).trans
      (by apply le_of_eq; ring)
  · apply bound
    change D * |((b.d * det b.e v : ℤ) : ℝ)| ≤ _
    have he := area_le θ D b.e v
    rw [abs_mul, abs_of_pos hd] at he
    rw [Int.cast_mul, cast_d, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b.s)]
    calc
      _ = (2 : ℝ)^b.s * (D * |(det b.e v : ℝ)|) := by ring
      _ ≤ (2 : ℝ)^b.s * (len θ D b.e * len θ D v) := mul_le_mul_of_nonneg_left he
        (by positivity)
      _ = ((2 : ℝ)^b.s * len θ D b.e) * len θ D v := by ring
      _ ≤ (2 * b.ρ) * (3 * B / 2) := mul_le_mul b.up.le hv (len_nonneg _ _ _) (by positivity)
      _ = _ := by ring

lemma row_good (hD : 1 ≤ D) (hB : 0 ≤ B) {v : V} (hv : len θ D v ≤ 3 * B / 2)
    (h₁ : v.1 ≠ 0) (hr : (rad v.1.natAbs : ℝ) ≤ R) :
    GoodRow b.x b.y (b.P B) (2 * R) (part (b.row v)).1 (part (b.row v)).2 := by
  have nz := b.row_nonzero h₁
  exact ⟨part_primitive nz, (part_size nz).trans (b.row_size hD hB hv),
    ne_zero_of_dvd_ne_zero (mul_ne_zero b.d_pos.ne' h₁) (b.row_divides v), b.row_rad h₁ hr⟩

lemma bounds (hD : 1 ≤ D) (hB : 4 ≤ B) (hr : b.ρ ≤ 2 * B) :
    1 ≤ b.P B ∧ b.P B ≤ B^2 ∧ ht b.x b.y ≤ B^2 := by
  have hpos := zero_lt_one.trans_le (b.ell hD)
  have base : 4 * B ≤ B^2 := by nlinarith
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith [b.ordered]), ?_, ?_⟩
  · apply le_trans _ base
    exact div_le_self (by linarith) (b.ell hD)
  · linarith only [b.height_upper, hr, base]

lemma bridge (hD : 1 ≤ D) (hB : 1 ≤ B) (hr : 1 ≤ R)
    (hbig : 40 ≤ B ^ (ε/2)) (hscale : B ^ (1+ε) * R ≤ D) :
    b.P B * (2 * R) * B ^ (ε/2) ≤ ht b.x b.y := by
  have bp : 0 < B := by linarith
  have rp : 0 < R := by linarith
  have hp := zero_lt_one.trans_le (b.ell hD)
  have hpow : B ^ (1+ε) = B * (B ^ (ε/2) * B ^ (ε/2)) := by
    rw [Real.rpow_add bp, Real.rpow_one, ← Real.rpow_add bp, add_halves]
  rw [hpow] at hscale
  have aux : 40 * B * R * B ^ (ε/2) ≤ D := by
    have h := mul_le_mul_of_nonneg_right hbig
      (by positivity : 0 ≤ B * R * B ^ (ε/2))
    linarith only [h, hscale]
  apply le_of_mul_le_mul_left _ hp
  have e : len θ D b.e * (b.P B * (2 * R) * B ^ (ε/2)) = 8 * B * R * B ^ (ε/2) := by
    unfold P
    field_simp
    ring
  rw [e]
  linarith only [aux, b.upper, mul_le_mul_of_nonneg_left (b.height_lower hD) hp.le]

end
end RadicalSieve.Plane.Basis
