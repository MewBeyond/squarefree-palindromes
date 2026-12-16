import PalSieve.Col
import PalSieve.Gain
import PalSieve.Saving

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma span_log {b : ℕ} (hb : 2 ≤ b) {S : ℝ} (hs : 2 ≤ S) :
    ((2*span b S + 2 : ℕ) : ℝ) ≤ 12 * Real.log S := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 1 ≤ 2 * Real.log b := log_two_lower.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hb') (by norm_num))
  have h₁ := depth_bound hb (by linarith : 1 ≤ S)
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hs
  rw [span]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (depth b S),log_two_lower]

lemma count_log {P N : ℕ} {S : ℝ} (hp : 0 < P) (hs : 1 < S)
    (h : (P : ℝ) ≤ 12 * Real.log S) :
    (N : ℝ) / Real.log S ≤ (((N-1)/P : ℕ) + 1 : ℝ) * 12 := by
  have hh : N ≤ ((N-1)/P + 1)*P := by
    have hlt := Nat.lt_div_mul_add (a := N-1) hp
    rw [add_mul,one_mul]
    omega
  have he : (N : ℝ) ≤ (((N-1)/P : ℕ) + 1 : ℝ)*P := by exact_mod_cast hh
  rw [div_le_iff₀ (Real.log_pos hs),mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left h (by positivity))

lemma block_exponential {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    {P N : ℕ} {S : ℝ} (hp : 0 < P) (hs : 1 < S) (h : (P : ℝ) ≤ 12 * Real.log S) :
    ρ ^ ((N-1)/P) ≤ ρ⁻¹ * Real.exp (Real.log ρ / 12 * (N / Real.log S)) := by
  have hh := count_log (N := N) hp hs h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_inv]
  linarith [mul_le_mul_of_nonpos_left hh (Real.log_neg hr hr').le]

theorem col_decay {b : ℕ} (hb : 2 ≤ b) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (S : ℝ) (m h N : ℕ) (k : ℤ),
      2 ≤ S → 1 < m → m.Coprime (mb b) → h.Coprime m → (m : ℝ) ≤ S^2 →
      whole b N (h / (m : ℝ) + shift b k) ≤
        K * Real.exp (-c * (N / Real.log S)) := by
  obtain ⟨ρ,hρ,hρ',h⟩ := col_blocks hb
  refine ⟨-(Real.log ρ / 12),ρ⁻¹,by linarith [Real.log_neg hρ hρ'],by positivity,?_⟩
  intro S m a N k hs hm hg ha hms
  have hv := (span_bounds hb (by linarith : 1 ≤ S)).1
  have hw : m ≤ b^(2*span b S) := by
    have ht := hms.trans (pow_le_pow_left₀ (by linarith) hv 2)
    rw [mul_comm,pow_mul]
    exact_mod_cast ht
  apply (h m a N _ k hm hg ha hw).trans
  rw [neg_neg]
  exact block_exponential hρ hρ' (by omega) (by linarith) (span_log hb hs)

/-- Combine the two regimes, using the pointwise estimate below a
constant times the square root of the logarithm. -/
lemma two_scales {c B κ : ℝ} (hc : 0 < c) (hb : 0 < B) (hk : 0 < κ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (S x N : ℝ), 1 < S → 1 ≤ x → Real.log x ≤ B*N →
      S ^ (-κ) ≤ save σ x ∨ S^2 * Real.exp (-c * (N / Real.log S)) ≤ save σ x := by
  let d := min (c/(4*B)) (1/2)
  have hd : 0 < d := by unfold d; positivity
  let σ := min (κ*d) 1
  have hs : 0 < σ := by unfold σ; positivity
  refine ⟨σ,hs,?_⟩
  intro S x N hS hx hn
  have hr := rootLog_nonneg x
  have hl := Real.log_pos hS
  rcases le_total (d * rootLog x) (Real.log S) with h|h
  · left
    apply le_trans _ (save_mono (show σ ≤ κ*d from min_le_left _ _) _)
    rw [Real.rpow_def_of_pos (by linarith : 0 < S),save,Real.exp_le_exp]
    nlinarith
  right
  have h₁ := h.trans (mul_le_mul_of_nonneg_right
    (show d ≤ c/(4*B) from min_le_left _ _) hr)
  have h₂ := h.trans (mul_le_mul_of_nonneg_right
    (show d ≤ 1/2 from min_le_right _ _) hr)
  have he : 4 * rootLog x * Real.log S ≤ c*N := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * rootLog x by positivity)
    apply h₃.trans
    calc
      _ = c * (Real.log x / B) := by rw [← rootLog_sq hx]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr
        (hn.trans_eq (mul_comm _ _))) hc.le
  have he' : 4 * rootLog x ≤ c * (N / Real.log S) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    exact he
  apply le_trans _ (save_mono (show σ ≤ 1 from min_le_right _ _) _)
  have hS0 := zero_lt_one.trans hS
  rw [← Real.log_le_log_iff (by positivity) (save_pos _ _), Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_exp,save,Real.log_exp]
  push_cast
  linarith

end

end PalSieve
