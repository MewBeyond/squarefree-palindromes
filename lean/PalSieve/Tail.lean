import PalSieve.Groups
import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma sqIn_sum {b y q a : ℕ} (D : ℝ) :
    (∑ d ∈ band (q * mb b) D, sqIn b y q a d) ≤
    ∑ n ∈ members b y q a, sqCount D n := by
  simp only [sqIn, ← sum_boole]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  have hn' := (mem_pals.mp (mem_members.mp hn).1).1
  exact mem_filter.mpr ⟨(mem_band.mp hd).1,by exact_mod_cast hn'.ne',by simpa using h⟩

lemma sqrt_rearrange {Q D x : ℝ} (hq : 0 < Q) :
    Q * Real.sqrt (x / (Q * D)) = Real.sqrt (x * Q / D) := by
  rw [← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
  congr 1
  by_cases hd : D = 0
  · simp [hd]
  field_simp

lemma root_between {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.sqrt x ∧ Real.sqrt x ≤ x := by
  have hx' := zero_lt_one.trans_le hx
  exact ⟨by simpa using Real.sqrt_le_sqrt hx,(Real.sqrt_le_left hx'.le).mpr (by nlinarith)⟩

/-- Proposition 2(b), including the extra term for unrestricted QD. -/
theorem palindrome_tail (hV : TruncatedVojtaMovingTargets) {η : ℝ} (he : 0 < η)
    {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x Q D : ℝ, 2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ Real.sqrt x →
      sqTail b x Q D ≤ K * x ^ η * (Q + Real.sqrt (x * Q / D)) := by
  obtain ⟨K,hK,h⟩ := members_bound hV he hb
  refine ⟨K,hK,?_⟩
  intro x Q D hx hQ hD hDx
  have hx1 : 1 ≤ x := by linarith
  have hx' := zero_lt_one.trans_le hx1
  have hq := zero_lt_one.trans_le hQ
  have hdx := hDx.trans ((root_between hx1).2.trans (by nlinarith : x ≤ x ^ 2))
  calc
    _ ≤ Q * (K * x ^ η * (1 + Real.sqrt (x / (Q * D)))) := by
      apply sum_budget _ (card_band _ hq.le) (by positivity)
      intro q hh
      obtain ⟨hh,hg⟩ := mem_band.mp hh
      apply maxUnit_le (by positivity)
      intro a y ha hy
      exact (sqIn_sum D).trans (h x Q D y q a hx hQ hD hdx (mem_upto.mp hy).2 hh hg ha)
    _ = _ := by rw [← sqrt_rearrange hq]; ring

lemma q_le_root {Q D x : ℝ} (hq : 0 < Q) (hd : 0 < D) (h : Q*D ≤ x) :
    Q ≤ Real.sqrt (x * Q / D) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hd]
  calc
    _ = Q * D * Q := by ring
    _ ≤ _ := by gcongr

theorem palindrome_tail_product (hV : TruncatedVojtaMovingTargets)
    {η : ℝ} (he : 0 < η) {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x Q D : ℝ, 2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ Real.sqrt x →
      Q * D ≤ x →
      sqTail b x Q D ≤ K * x ^ ((1:ℝ)/2 + η) * Real.sqrt (Q / D) := by
  obtain ⟨K,hK,h⟩ := palindrome_tail hV he hb
  refine ⟨K*2,by positivity,?_⟩
  intro x Q D hx hQ hD hdx hw
  have hx' : 0 < x := by linarith
  have hq := q_le_root (by linarith : 0 < Q) (by linarith : 0 < D) hw
  calc
    _ ≤ _ := h x Q D hx hQ hD hdx
    _ ≤ K * x ^ η * (2 * Real.sqrt (x * Q / D)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_mul hx'.le, Real.rpow_add hx', ← Real.sqrt_eq_rpow]
      ring

end

end PalSieve
