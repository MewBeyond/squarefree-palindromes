import PalSieve.Halving

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma half_segment {b N M : ℕ} (hb : 2 ≤ b) (h : N ≤ 2*M+2) :
    Real.sqrt ((b:ℝ)^N) ≤ (b:ℝ)^M * b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [← pow_succ,← pow_mul]
  exact pow_le_pow_right₀ hb' (by omega)

lemma half_outer {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (C R β : ℝ) (N L M : ℕ), 1 ≤ C → 1 ≤ R → L+M < N →
      N ≤ 2*M+2 →
      full C R β (fun x => seg b N L M x ^ 2) ≤
        K * ((b:ℝ)^N)^δ * (R*C^2) * (1 + R*C/Real.sqrt ((b:ℝ)^N)) := by
  obtain ⟨K,hK,h⟩ := outer_estimate hb δ hd
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb'
  refine ⟨b+K,by linarith,?_⟩
  intro C R β N L M hc hr hl hn
  have hc0 := zero_lt_one.trans_le hc
  have hr0 := zero_lt_one.trans_le hr
  have hu := half_segment hb hn
  let Y := (b:ℝ)^N
  have hy : 1 ≤ Y := one_le_pow₀ hb'
  have hy' := zero_lt_one.trans_le hy
  have hδ := Real.one_le_rpow hy hd.le
  have hh : R*C / (b:ℝ)^M ≤ b * (R*C / Real.sqrt Y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ R*C)).trans_eq (by ring)
  have h₁ : b ≤ ((b:ℝ)+K)*Y^δ := (le_add_of_nonneg_right hK.le).trans
    (le_mul_of_one_le_right (by positivity) hδ)
  have h₂ : K * Y^δ ≤ ((b:ℝ)+K)*Y^δ := by gcongr; linarith
  apply (h C R β N L M hc hr hl).trans
  rw [mul_comm _ (R*C^2),mul_assoc (R*C^2),mul_add _ 1,mul_one,add_comm (R*C / (b:ℝ)^M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add h₂ (hh.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))

theorem whole_full {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R →
      full C R β (whole b N) ≤
        K * ((b:ℝ)^N)^δ * (R*C^2) * (1 + R*C/Real.sqrt ((b:ℝ)^N)) := by
  obtain ⟨K,hK,h⟩ := half_outer hb hd
  refine ⟨K,hK,?_⟩
  intro C R β N hc hr
  have hc0 := zero_lt_one.trans_le hc
  have hr0 := zero_lt_one.trans_le hr
  have hk := zero_lt_one.trans_le hK
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  by_cases hN : N = 0
  · subst N
    rw [pow_zero,Real.one_rpow, Real.sqrt_one,div_one,mul_one]
    apply (full_trivial hc0.le hr0.le (fun _ => seg_le _ _ _ _ _)).trans
    rw [mul_comm (R*C)]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hK)
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  let M := (N-1)/2
  let L := N-1-M
  have hM : 0+M < N ∧ N ≤ 2*M+2 := by unfold M; omega
  have hL : M+L < N ∧ N ≤ 2*L+2 := by unfold L M; omega
  have he : whole b N = fun x => seg b N 0 M x * seg b N M L x := by
    funext x
    rw [whole,show N-1 = M+L by unfold L M;omega,seg_split,zero_add]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  apply (mean_cauchy _ _ _ _ _).trans
  rw [sq]
  exact mul_le_mul (h C R β _ _ _ hc hr hM.1 hM.2) (h C R β _ _ _ hc hr hL.1 hL.2)
    (mean_nonneg fun _ => sq_nonneg _) (by positivity)

/-- Second assertion of Lemma 8.6, also valid for both empty products. -/
theorem all_digits {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R →
      full C R β (Phi b N) ≤ K * ((b:ℝ)^N)^δ * (R*C^2) *
        ((b:ℝ)^N + R*C*Real.sqrt ((b:ℝ)^N)) := by
  obtain ⟨K,hK,h⟩ := whole_full hb hd
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro C R β N hc hr
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  apply (mean_mono (phi_le (by omega : 1 ≤ b) N)).trans
  rw [mean_mul]
  apply (mul_le_mul_of_nonneg_left (h C R β N hc hr) (by positivity)).trans_eq
  have h₁ : (b:ℝ)^N * (R*C/Real.sqrt ((b:ℝ)^N)) = R*C*Real.sqrt ((b:ℝ)^N) := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),mul_assoc _ (Real.sqrt _),
      Real.mul_self_sqrt (by positivity)]
    ring
  rw [mul_left_comm, mul_add, mul_one, h₁]

lemma raw_full {b : ℕ} {D Q β : ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    raw b D Q β f ≤ full D Q β f / (Q*D^2) := by
  have hs : sourcePairs b D Q ⊆ pairs D Q := by
    intro p hp
    obtain ⟨hc,hr⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨(mem_filter.mp (mem_band.mp hc).1).1,
      (mem_filter.mp (mem_band.mp hr).1).1⟩
  rw [raw,source,sum_sigma]
  by_cases hQ : 0 ≤ Q
  · exact div_le_div_of_nonneg_right
      (mean_enlarge (H := nonzeroClasses) hf hs nonzero_subset) (by positivity)
  · have h : upto Q = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i hi => hQ ((Nat.cast_nonneg _).trans (mem_upto.mp hi).2)
    simp [sourcePairs,band,units,block,pairs,h,full,mean]

lemma raw_early {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x D Q β : ℝ) (N : ℕ), 2 ≤ x → 1 ≤ D → 1 ≤ Q →
      D*Q ≤ x^((1:ℝ)/4-ε) → (b:ℝ)^N ≤ x ^ ((1:ℝ)/2-ε) →
      raw b D Q β (Phi b N) ≤ K * x^((1:ℝ)/2 - 3*ε/4) := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨K,hK,h⟩ := all_digits hb hd
  refine ⟨2*K,by positivity,?_⟩
  intro x D Q β N hx hD hQ hs ht
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hd0 := zero_lt_one.trans_le hD
  have hq0 := zero_lt_one.trans_le hQ
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht' := ht.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith :
    (1:ℝ)/2-ε ≤ 1/2))
  have ht₁ : (b:ℝ)^N ≤ x := ht'.trans (by rw [← Real.sqrt_eq_rpow];exact (root_between hx1).2)
  have hrt : Real.sqrt ((b:ℝ)^N) ≤ x^((1:ℝ)/4) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_mul_natCast hx0.le]
    push_cast
    simpa only [show (1:ℝ)/4*2 = 1/2 by norm_num] using ht'
  have hh : Q*D * Real.sqrt ((b:ℝ)^N) ≤ x^((1:ℝ)/2-ε) := by
    rw [mul_comm Q D]
    apply (mul_le_mul hs hrt (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hx0]; ring_nf
  apply (raw_full (phi_nonneg b N)).trans
  apply (div_le_div_of_nonneg_right (h D Q β N hD hQ) (by positivity)).trans
  calc
    _ = K * ((b:ℝ)^N)^(ε/4) * ((b:ℝ)^N + Q*D*Real.sqrt ((b:ℝ)^N)) := by field_simp
    _ ≤ K * x^(ε/4) * (x^((1:ℝ)/2-ε) + x^((1:ℝ)/2-ε)) := by gcongr
    _ = _ := by
      rw [show (1:ℝ)/2 - 3*ε/4 = ε/4 + (1/2-ε) by ring,Real.rpow_add hx0]
      ring

end

end PalSieve
