import PalSieve.Reduction
import PalSieve.Weighted

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def strip (b : ℕ) (D Q C : ℝ) : Finset Pair :=
  (band (mb b) C ×ˢ cut (mb b) (2*D*Q/C)).filter fun p => 1 < p.1*p.2

lemma strip_cover {b : ℕ} {D Q : ℝ} {p : Pair} (hD : 1 ≤ D) (hp : p ∈ cells b D Q) :
    ∃ i ∈ levels 2 D, p ∈ strip b D Q (width D i) := by
  rcases p with ⟨c,r⟩
  obtain ⟨hc,hr,hcr,hle⟩ := mem_cells.mp hp
  obtain ⟨hc,hc'⟩ := mem_cut.mp hc
  obtain ⟨hr,hr'⟩ := mem_cut.mp hr
  obtain ⟨i,hi,hc⟩ := dyadic_cover hc
  obtain ⟨hr0,_⟩ := mem_upto.mp hr
  have h₀ := zero_lt_one.trans_le (one_le_width hD hi)
  have h₁ := (mem_block.mp hc).2.2
  have h : (r:ℝ) ≤ 2*D*Q/width D i := (le_div_iff₀ h₀).mpr (by nlinarith)
  exact ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨mem_band.mpr ⟨hc,hc'⟩,
    mem_cut.mpr ⟨mem_upto.mpr ⟨hr0,h⟩,hr'⟩⟩,hcr⟩⟩

lemma rectangle_cover {b : ℕ} {D Q C : ℝ} {p : Pair} (hp : p ∈ strip b D Q C) :
    ∃ j ∈ levels 2 (2*D*Q/C), p ∈ primitivePairs b C (width (2*D*Q/C) j) := by
  obtain ⟨hp,hcr⟩ := mem_filter.mp hp
  obtain ⟨hc,hr⟩ := mem_product.mp hp
  obtain ⟨hr,hr'⟩ := mem_cut.mp hr
  obtain ⟨j,hj,h⟩ := dyadic_cover hr
  exact ⟨j,hj,primitive_mem.mpr ⟨hc,mem_band.mpr ⟨h,hr'⟩,hcr⟩⟩

lemma rectangle_cost {b : ℕ} {C D R : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hr : 0 < R) (β : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ p ∈ primitivePairs b C R, cellCost D β f p) ≤
      4 / (C*D*R) * weighted b C R β f := by
  rw [weighted,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hc',hr',_⟩ := primitive_mem.mp hp
  obtain ⟨hc0,_,hC⟩ := mem_block.mp (mem_band.mp hc').1
  obtain ⟨hr0,_,hR⟩ := mem_block.mp (mem_band.mp hr').1
  rw [cellCost,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (tau_nonneg _) (unitSum_nonneg hf _ _))
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 1 * (2*(p.1 : ℝ)*D*(2*p.2)) := by gcongr
    _ = _ := by ring

theorem raw_dyadic {b : ℕ} {D Q β K : ℝ} {f : ℝ → ℝ} (hD : 1 ≤ D)
    (hQ : 1 ≤ Q) (hf : ∀ x, 0 ≤ f x) (hK : 0 ≤ K)
    (h : ∀ C R : ℝ, 1 ≤ C → C ≤ D → 1 ≤ R → R*C ≤ 2*D*Q →
      weighted b C R β f ≤ K * (R*C^2)) :
    raw b D Q β f ≤ 2 * logs D * (2 * logs (2*D*Q) * (4*K)) := by
  have hd := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hQ
  have htt : 1 ≤ 2*D*Q :=
    one_le_mul_of_one_le_of_one_le (by linarith) hQ
  have hl := logs_pos htt
  have hcost := cellCost_nonneg hd.le hf β
  apply (raw_cells b hd hq β hf).trans
  apply (sum_cover _ _ (fun i => strip b D Q (width D i)) hcost
    (fun _ hp => strip_cover hD hp)).trans
  apply sum_budget _ (card_levels (le_refl 2) hD) (by positivity)
  intro i hi
  let C := width D i
  have hc : 1 ≤ C := one_le_width hD hi
  have hcd : C ≤ D := width_le hd.le i
  have hc0 := zero_lt_one.trans_le hc
  let U := 2*D*Q/C
  have hu : 1 ≤ U := (one_le_div hc0).mpr (hcd.trans (by nlinarith))
  have hu' : U ≤ 2*D*Q := div_le_self (by positivity) hc
  apply (sum_cover _ _ (fun j => primitivePairs b C (width U j)) hcost
    (fun _ hp => rectangle_cover hp)).trans
  apply sum_budget _ ((card_levels (le_refl 2) hu).trans
    (mul_le_mul_of_nonneg_left (logs_mono (by linarith) hu') (by norm_num))) (by positivity)
  intro j hj
  let R := width U j
  have hr : 1 ≤ R := one_le_width hu hj
  have hr0 := zero_lt_one.trans_le hr
  have hw : R*C ≤ 2*D*Q := (le_div_iff₀ hc0).mp (width_le (by linarith : 0 ≤ U) j)
  apply (rectangle_cost hc0 hd hr0 β hf).trans
  calc
    _ ≤ 4/(C*D*R) * (K*(R*C^2)) :=
      mul_le_mul_of_nonneg_left (h C R hc hcd hr hw) (by positivity)
    _ = 4*K*(C/D) := by field_simp
    _ ≤ 4*K := mul_le_of_le_one_right (by positivity) ((div_le_one hd).mpr hcd)

lemma logs_product {x Q D ε : ℝ} (hx : 2 ≤ x) (hD : 1 ≤ D) (hQ : 1 ≤ Q)
    (he : 0 < ε) (h : D*Q ≤ x^((1:ℝ)/4-ε)) :
    logs D ≤ logs x ∧ logs (2*D*Q) ≤ 2*logs x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hd := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hQ
  have hm : D*Q ≤ x :=
    h.trans ((Real.rpow_le_rpow_of_exponent_le hx1
      (by linarith : (1:ℝ)/4-ε ≤ 1)).trans_eq (Real.rpow_one _))
  have hd' := (le_mul_of_one_le_right hd.le hQ).trans hm
  have hw : 2*D*Q ≤ x^2 := by nlinarith
  refine ⟨logs_mono hd hd', (logs_mono (by positivity) hw).trans ?_⟩
  rw [logs,logs,Real.log_pow]
  push_cast
  linarith

lemma larger_product {θ ε x : ℝ} (ht : θ ≤ 1/4) (hx : 1 ≤ x) :
    x^(θ-ε) ≤ x^((1:ℝ)/4-ε) :=
  Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem raw_window {b : ℕ} (hb : 2 ≤ b) {θ ε : ℝ}
    (htheta : θ ≤ 1/4) (hG : GainAt b θ) (he : 0 < ε) (he' : ε < θ) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ (x D Q : ℝ) (N : ℕ) (k : ℤ), 2 ≤ x →
      onset b ε ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ x^(θ-ε) →
      x ^ ((1:ℝ)/2-ε) ≤ (b:ℝ)^N → (b : ℝ)^N ≤ Real.sqrt x →
      raw b D Q (shift b k) (Phi b N) ≤ K * target σ x := by
  obtain ⟨σ,K,hσ,hK,h⟩ := weighted_window hb htheta hG he he'
  obtain ⟨A,hA',ha⟩ := absorb_logs 2 hσ
  refine ⟨σ/2,32*K*A,by positivity,by positivity,?_⟩
  intro x D Q N k hx hx' hd hq hw hn hy
  have hx1 : 1 ≤ x := by linarith
  have hp := target_pos σ (zero_lt_one.trans_le hx1)
  have h₁ (C R : ℝ) (hc : 1 ≤ C) (_ : C ≤ D) (hr : 1 ≤ R) (hs : R*C ≤ 2*D*Q) :
      weighted b C R (shift b k) (Phi b N) ≤ K * target σ x * (R*C^2) := by
    have hs' : R*C ≤ 2 * x^(θ-ε) := by linarith
    exact (h x C R N k hx hx' hc hr hs' hn hy).trans_eq (by ring)
  obtain ⟨hl,hl'⟩ := logs_product hx hd hq he (hw.trans (larger_product htheta hx1))
  have hlog := logs_pos hd
  have hlog' := logs_pos hx1
  have hlog'' := logs_pos (show 1 ≤ 2*D*Q by nlinarith)
  apply (raw_dyadic hd hq (phi_nonneg b N) (by positivity) h₁).trans
  calc
    _ ≤ 2*logs x * (2 * (2*logs x) * (4*(K*target σ x))) := by gcongr
    _ = 32*K * (logs x ^ 2 * target σ x) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (ha x hx1) (by positivity :
      0 ≤ 32*K)).trans_eq (by ring)

end

end PalSieve
