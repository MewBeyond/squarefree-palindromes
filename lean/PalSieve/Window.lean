import PalSieve.Decay

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def onset (b : ℕ) (ε : ℝ) := Real.exp (14 * Real.log b / ε)

lemma window_logs {x ε : ℝ} {b N : ℕ} (hx : 1 ≤ x) (he : ε < 1/4)
    (h : x ^ ((1:ℝ)/2-ε) ≤ (b : ℝ)^N) : Real.log x ≤ (4*Real.log b)*N := by
  have hx' := zero_lt_one.trans_le hx
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_rpow hx',Real.log_pow] at hh
  nlinarith [Real.log_nonneg hx]

lemma window_span {b N : ℕ} (hb : 2 ≤ b) {x S ε : ℝ} (hx : 1 ≤ x)
    (he : 0 < ε) (he' : ε < 1/4) (hlarge : onset b ε ≤ x) (hs : 1 ≤ S)
    (h : S ≤ 2 * x ^ ((1:ℝ)/4 - ε)) (hn : x ^ ((1:ℝ)/2 - ε) ≤ (b : ℝ)^N) :
    2 * span b S + repeatCount ε (span b S) + 1 ≤ N := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl := Real.log_pos (by linarith : (1:ℝ) < b)
  have hx0 := zero_lt_one.trans_le hx
  have h₀ := Real.log_le_log (by unfold onset; positivity) hlarge
  rw [onset,Real.log_exp,div_le_iff₀ he] at h₀
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hs) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hx0] at h₁
  have h₂ := Real.log_le_log (by positivity) hn
  rw [Real.log_rpow hx0, Real.log_pow] at h₂
  have h₃ : (span b S : ℝ) * Real.log b ≤ 2 * Real.log b + (1/4-ε) * Real.log x := by
    rw [span, Nat.cast_succ]
    linarith [depth_bound hb hs,Real.log_le_log (by norm_num : (0:ℝ) < 2) hb']
  have h₄ := Nat.floor_le (by positivity : 0 ≤ ε * span b S)
  have hh : ((2 * span b S + repeatCount ε (span b S) + 1 : ℕ) : ℝ) * Real.log b ≤
      (N : ℝ) * Real.log b := by
    unfold repeatCount
    push_cast
    calc
      _ ≤ (2+ε) * (↑(span b S) * Real.log b) + Real.log b := by
        linarith [mul_le_mul_of_nonneg_right h₄ hl.le]
      _ ≤ (2+ε) * (2 * Real.log b + (1/4-ε) * Real.log x) + Real.log b :=
        add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity)) le_rfl
      _ ≤ (1/2-ε) * Real.log x := by
        have h₅ := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) hl.le
        have h₆ := mul_nonneg (sq_nonneg ε) (Real.log_nonneg hx)
        nlinarith [mul_nonneg he.le (Real.log_nonneg hx)]
      _ ≤ _ := h₂
  exact_mod_cast le_of_mul_le_mul_right hh hl

/-- Pairs in a box of reduced moduli. The trivial denominator is omitted. -/
def primitivePairs (b : ℕ) (C R : ℝ) : Finset Pair :=
  (band (mb b) C ×ˢ band (mb b) R).filter fun p => 1 < p.1*p.2

def weighted (b : ℕ) (C R β : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primitivePairs b C R, tau p.2 *
    ∑ h ∈ reduced (modulus p), f (h / (modulus p : ℝ) + β)

lemma primitive_mem {b : ℕ} {p : Pair} {C R : ℝ} :
    p ∈ primitivePairs b C R ↔ p.1 ∈ band (mb b) C ∧ p.2 ∈ band (mb b) R ∧
      1 < p.1*p.2 := by rw [primitivePairs,mem_filter,mem_product,and_assoc]

lemma primitive_detail {b : ℕ} {p : Pair} {C R : ℝ} (hp : p ∈ primitivePairs b C R) :
    p ∈ unitPairs b C R ∧ 1 < modulus p ∧ (modulus p).Coprime (mb b) ∧ 2 ≤ R*C := by
  obtain ⟨hc,hr,h₁⟩ := primitive_mem.mp hp
  obtain ⟨hc,hc'⟩ := mem_band.mp hc
  obtain ⟨hr,hr'⟩ := mem_band.mp hr
  obtain ⟨hc₀,hc₁,_⟩ := mem_block.mp hc
  obtain ⟨hr₀,hr₁,_⟩ := mem_block.mp hr
  have hq : p.1*p.2 ≤ modulus p := by
    rw [modulus,mul_comm]
    exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hc₀ (by decide :
      1 ≤ (2:ℕ)))
  refine ⟨mem_product.mpr ⟨mem_cut.mpr ⟨(mem_filter.mp hc).1,base_unit hc'⟩,
    mem_cut.mpr ⟨(mem_filter.mp hr).1,base_unit hr'⟩⟩,h₁.trans_le hq,
    hr'.mul_left (hc'.pow_left 2),?_⟩
  rw [mul_comm]
  exact (show (2:ℝ) ≤ (p.1:ℝ)*p.2 by exact_mod_cast h₁).trans
    (mul_le_mul hc₁ hr₁ (by positivity) ((Nat.cast_nonneg _).trans hc₁))

lemma weighted_mono {b : ℕ} {C R β : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x, f x ≤ g x) : weighted b C R β f ≤ weighted b C R β g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => h _) (tau_nonneg _)

lemma weighted_mul (b : ℕ) (C R β A : ℝ) (f : ℝ → ℝ) :
    weighted b C R β (fun x => A*f x) = A * weighted b C R β f := by
  rw [weighted,weighted,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum,mul_left_comm]

end

end PalSieve
