import Radical.Basis

/-! A single primitive pair for the whole cluster. -/
namespace RadicalSieve.Plane.Basis

noncomputable section

variable {θ D : ℝ} (b : Basis θ D)

def d : ℤ := (2 : ℤ)^b.s
def x := b.d * b.e.1
def y := b.f.1
def P (B : ℝ) := 4 * B / len θ D b.e
def row (v : V) : V := (det v b.f, b.d * det b.e v)

lemma d_pos : 0 < b.d := by unfold d; positivity
lemma cast_d : (b.d : ℝ) = (2 : ℝ)^b.s := by simp [d]
lemma ell (hD : 1 ≤ D) : 1 ≤ len θ D b.e := one_le_len θ D hD b.minimal.1
lemma rho_pos (hD : 1 ≤ D) : 0 < b.ρ := zero_lt_one.trans_le ((b.ell hD).trans b.ordered)

lemma primitive : b.x.gcd b.y = 1 := by
  have base := gcd_of_basis b.unimod
  rw [Int.gcd_def] at base
  have h2 : Nat.Coprime 2 b.f.1.natAbs := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    apply b.odd
    exact Int.natAbs_dvd_natAbs.mp hd
  rw [x, y, Int.gcd_def, Int.natAbs_mul, d, Int.natAbs_pow]
  exact (h2.pow_left b.s).mul_left base

lemma abs_x : |(b.x : ℝ)| = (2 : ℝ)^b.s * |(b.e.1 : ℝ)| := by
  rw [x, Int.cast_mul, cast_d, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b.s)]

lemma height_upper : ht b.x b.y ≤ 2 * b.ρ := by
  apply ht_le
  · rw [b.abs_x]
    exact (mul_le_mul_of_nonneg_left (fst_le θ D b.e) (by positivity)).trans b.up.le
  · exact (fst_le θ D b.f).trans b.adjusted

lemma height_lower (hD : 1 ≤ D) : b.ρ ≤ 5 * ht b.x b.y := by
  let H := ht b.x b.y
  let l := len θ D b.e
  have hℓ : 0 < l := zero_lt_one.trans_le (b.ell hD)
  have hR := b.rho_pos hD
  have he : b.ρ * |(b.e.1 : ℝ)| ≤ l * H := by
    calc
      _ ≤ (2 : ℝ)^b.s * l * |(b.e.1 : ℝ)| := mul_le_mul_of_nonneg_right b.down (abs_nonneg _)
      _ = l * |(b.x : ℝ)| := by rw [b.abs_x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht_left _ _) hℓ.le
  have hf : |(b.f.1 : ℝ)| ≤ H := ht_right _ _
  have harea : D ≤ |(b.e.1 : ℝ)| * (2 * b.ρ) + l * H := by
    have ha := area θ D b.e b.f
    rw [b.unimod, Int.cast_one, mul_one] at ha
    calc
      D = |(b.e.1 : ℝ) * Y θ D b.f - Y θ D b.e * b.f.1| := by
        rw [← ha, abs_of_pos (by linarith : 0 < D)]
      _ ≤ _ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ((snd_le _ _ _).trans b.adjusted)
          (abs_nonneg _)) (mul_le_mul (snd_le _ _ _) hf (abs_nonneg _) hℓ.le)
  have low : 3 * l * b.ρ ≤ 4 * D := b.lower
  apply le_of_mul_le_mul_left _ hℓ
  change l * b.ρ ≤ l * (5 * H)
  linarith only [low, he, harea, mul_pos hℓ hR]

lemma rho_bound (hD : 1 ≤ D) {v : V} (hv : det b.e v ≠ 0)
    {B : ℝ} (hb : len θ D v ≤ 3 * B / 2) : b.ρ ≤ 2 * B := by
  have hl : 0 < len θ D b.e := zero_lt_one.trans_le (b.ell hD)
  have low : D ≤ |D * det b.e v| := by
    rw [abs_mul, abs_of_pos (show 0 < D by linarith)]
    exact le_mul_of_one_le_right (by linarith) (one_le_abs_int hv)
  have upper := (low.trans (area_le θ D b.e v)).trans (mul_le_mul_of_nonneg_left hb hl.le)
  apply le_of_mul_le_mul_left _ hl
  linarith only [b.lower, upper]

lemma row_value (v : V) : b.x * (b.row v).1 + b.y * (b.row v).2 = b.d * v.1 := by
  calc
    _ = b.d * v.1 * det b.e b.f := by simp only [row, x, y, det]; ring
    _ = _ := by rw [b.unimod, mul_one]

lemma row_det (p q : V) : det (b.row p) (b.row q) = b.d * det p q := by
  calc
    _ = b.d * det p q * det b.e b.f := by simp only [row, det]; ring
    _ = _ := by rw [b.unimod, mul_one]

lemma row_distinct {p q : V} (h : det (part (b.row p)) (part (b.row q)) = 0) :
    det p q = 0 := by
  have he := det_part_zero h
  rw [row_det] at he
  exact (mul_eq_zero.mp he).resolve_left b.d_pos.ne'

lemma row_nonzero {v : V} (hv : v.1 ≠ 0) : b.row v ≠ 0 := by
  intro he
  have h := b.row_value v
  rw [he] at h
  exact mul_ne_zero b.d_pos.ne' hv (by simpa using h.symm)

lemma row_divides (v : V) :
    b.x * (part (b.row v)).1 + b.y * (part (b.row v)).2 ∣ b.d * v.1 := by
  refine ⟨((b.row v).1.gcd (b.row v).2 : ℤ), ?_⟩
  rw [← b.row_value v]
  conv_lhs => rw [← scale_part (b.row v)]
  simp only [scale]
  ring

lemma row_rad {R : ℝ} {v : V} (hv : v.1 ≠ 0) (hr : (rad v.1.natAbs : ℝ) ≤ R) :
    (rad (b.x * (part (b.row v)).1 + b.y * (part (b.row v)).2).natAbs : ℝ) ≤ 2 * R := by
  have hn := Int.natAbs_ne_zero.mpr (mul_ne_zero b.d_pos.ne' hv)
  apply le_trans (Nat.cast_le.mpr (rad_mono (Int.natAbs_dvd_natAbs.mpr (b.row_divides v)) hn))
  rw [Int.natAbs_mul]
  apply le_trans (Nat.cast_le.mpr (rad_mul_le _ _))
  rw [Nat.cast_mul]
  have hd : (rad b.d.natAbs : ℝ) ≤ 2 := by
    rw [d, Int.natAbs_pow]
    exact_mod_cast rad_two_pow_le b.s
  exact mul_le_mul hd hr (Nat.cast_nonneg _) (by norm_num)

end
end RadicalSieve.Plane.Basis
