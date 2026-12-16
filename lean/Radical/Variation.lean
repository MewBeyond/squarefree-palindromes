import Radical.Parseval

/-! Local variation and the continuous Gallagher estimate. -/
namespace RadicalSieve
noncomputable section
open scoped Real
open intervalIntegral

lemma variation_bound {f g : ℝ → ℝ} {a b : ℝ}
    (hg : Continuous g) (hder : ∀ x, HasDerivAt f (g x) x)
    {w s : ℝ} (hw : w ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    f w ≤ f s + ∫ x in a..b, |g x| := by
  have aux {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      |f v - f u| ≤ ∫ x in a..b, |g x| := by
    have eq : (∫ x in u..v, g x) = f v - f u :=
      integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hg.intervalIntegrable _ _)
    rw [← eq]
    exact (abs_integral_le_integral_abs huv).trans
      (integral_mono_interval hu huv hv (Filter.Eventually.of_forall fun x => abs_nonneg (g x))
        (hg.abs.intervalIntegrable _ _))
  rcases le_total s w with h|h
  · linarith only [(abs_le.mp (aux hs.1 h hw.2)).2]
  · linarith only [(abs_le.mp (aux hw.1 h hs.2)).1]

lemma local_average {f g : ℝ → ℝ} {a b n : ℝ}
    (hn : 0 < n) (hsize : b - a = 1 / n)
    (hf : Continuous f) (hg : Continuous g) (hder : ∀ x, HasDerivAt f (g x) x)
    {w : ℝ} (hw : w ∈ Set.Icc a b) :
    f w ≤ n * (∫ x in a..b, f x) + ∫ x in a..b, |g x| := by
  let A := ∫ x in a..b, |g x|
  have aux : (∫ _x in a..b, f w - A) ≤ ∫ x in a..b, f x := by
    apply integral_mono_on (hw.1.trans hw.2) (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro s hs
    exact sub_le_iff_le_add.mpr (variation_bound hg hder hw hs)
  rw [integral_const, smul_eq_mul, hsize, one_div, inv_mul_le_iff₀ hn] at aux
  exact sub_le_iff_le_add.mp aux

def sizeSq (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ := ‖wave N c t‖ ^ 2
def changeSq (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  2 * inner ℝ (wave N c t) (wave N (slope c) t)

lemma size_cont (N : ℕ) (c : ℕ → ℂ) : Continuous (sizeSq N c) :=
  (wave_continuous N c).norm.pow 2

lemma change_cont (N : ℕ) (c : ℕ → ℂ) : Continuous (changeSq N c) :=
  continuous_const.mul ((wave_continuous N c).inner (𝕜 := ℝ) (wave_continuous N _))

lemma deriv_sq (N : ℕ) (c : ℕ → ℂ) (w : ℝ) :
    HasDerivAt (sizeSq N c) (changeSq N c w) w := (wave_derivative N c w).norm_sq

lemma amgm_weighted (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * (x*y) ≤ r*x^2 + y^2/r := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith only [sq_nonneg (r*x-y)]

lemma change_pointwise (N : ℕ) (c : ℕ → ℂ) (w : ℝ) {r : ℝ} (hr : 0 < r) :
    |changeSq N c w| ≤ r * sizeSq N c w + sizeSq N (slope c) w / r := by
  rw [changeSq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (amgm_weighted _ _ hr)

lemma change_integral {N : ℕ} (hn : 0 < N) (c : ℕ → ℂ) :
    (∫ w in (0:ℝ)..1, |changeSq N c w|) ≤ 4 * π * N * mass N c := by
  let r := 2 * π * N
  have hr : 0 < r := by unfold r; positivity
  have ha : Continuous fun w => r * sizeSq N c w := continuous_const.mul (size_cont N c)
  have hb := (size_cont N (slope c)).div_const r
  have h : (∫ w in (0:ℝ)..1, |changeSq N c w|) ≤
      ∫ w in (0:ℝ)..1, r * sizeSq N c w + sizeSq N (slope c) w / r :=
    integral_mono_on zero_le_one ((change_cont N c).abs.intervalIntegrable _ _)
      ((ha.add hb).intervalIntegrable _ _) (fun w _ => change_pointwise N c w hr)
  rw [integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    integral_const_mul, integral_div] at h
  have parse (z : ℕ → ℂ) : (∫ w in (0:ℝ)..1, sizeSq N z w) = mass N z :=
    wave_integral N z
  rw [parse, parse] at h
  have hl : mass N (slope c) / r ≤ r * mass N c := by
    rw [div_le_iff₀ hr, show r * mass N c * r = r ^ 2 * mass N c by ring]
    exact slope_mass N c
  apply h.trans
  apply (add_le_add_left hl _).trans
  unfold r
  exact le_of_eq (by ring)

end
end RadicalSieve
