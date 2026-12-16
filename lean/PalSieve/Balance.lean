import PalSieve.Windows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma round_split {b N : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ N) {Z : ℝ}
    (hz : 1 ≤ Z) (h : Z ≤ (b : ℝ)^N) :
    ∃ M : ℕ, M < N ∧ (b : ℝ)^M ≤ Z ∧ Z ≤ (b : ℝ)^M*b := by
  let M := min (N-1) (depth b Z)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨M,by unfold M; omega,?_,?_⟩
  · exact (pow_le_pow_right₀ hb' (min_le_right _ _)).trans (depth_low b hz)
  · rw [← pow_succ]
    rcases le_total (N-1) (depth b Z) with h'|h'
    · simp only [M,min_eq_left h', Nat.sub_add_cancel hn]
      exact h
    · rw [show M = depth b Z from min_eq_right h',pow_succ]
      exact (depth_high hb Z).le

lemma inverse_root_square {C : ℝ} (hc : 0 < C) :
    (C ^ (-(1/4 : ℝ))) ^ 2 = 1 / Real.sqrt C := by
  rw [← Real.rpow_mul_natCast hc.le]
  push_cast
  rw [show -(1/4 : ℝ)*2 = -(1/2 : ℝ) by norm_num,
    Real.rpow_neg hc.le,← Real.sqrt_eq_rpow,one_div]

lemma balancing_cost {B S C Y U V : ℝ} (hb : 1 ≤ B) (hs : 1 ≤ S) (hc : 1 ≤ C)
    (hu : 0 < U) (hv : 0 < V) (hy : U * V = Y)
    (hl : U ≤ max S (Y / (S * Real.sqrt C)))
    (hh : max S (Y / (S * Real.sqrt C)) ≤ U * B) :
    S/U ≤ B ∧ V/(S*C) + S/V ≤
      (B+1) * (S / Real.sqrt Y + C ^ (-(1/4:ℝ)))^2 := by
  have hs' := zero_lt_one.trans_le hs
  have hc' := zero_lt_one.trans_le hc
  have hy' := hy ▸ mul_pos hu hv
  have hb' := zero_lt_one.trans_le hb
  have hr := Real.sqrt_pos_of_pos hc'
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  refine ⟨(div_le_iff₀ hu).mpr (h₁.trans_eq (mul_comm _ _)),?_⟩
  have hv' : V ≤ B * (S * Real.sqrt C) := by
    rw [div_le_iff₀ (by positivity),← hy,mul_assoc] at h₂
    exact le_of_mul_le_mul_left h₂ hu
  have hA : V / (S*C) ≤ B / Real.sqrt C := by
    rw [div_le_div_iff₀ (by positivity) hr]
    apply (mul_le_mul_of_nonneg_right hv' hr.le).trans_eq
    rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hc'.le]
  have hB : S / V ≤ S^2 / Y + 1 / Real.sqrt C := by
    rcases le_max_iff.mp hl with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [div_le_div_iff₀ hv hy',← hy]
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_pos hs' hv).le]
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity),← hy] at h
      rw [div_le_div_iff₀ hv hr,one_mul]
      exact le_of_mul_le_mul_left h hu
  have hy₂ : (S / Real.sqrt Y)^2 = S^2 / Y := by rw [div_pow,Real.sq_sqrt hy'.le]
  calc
    _ ≤ _ := add_le_add hA hB
    _ = S^2/Y + (B+1) * (1 / Real.sqrt C) := by ring
    _ ≤ (B+1) * ((S / Real.sqrt Y)^2 + (C ^ (-(1/4:ℝ)))^2) := by
      rw [hy₂, inverse_root_square hc',mul_add]
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ S / Real.sqrt Y * C ^ (-(1/4:ℝ)) by positivity]

theorem digit_balance {b N : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ N)
    {C R : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R) (h : R*C ≤ (b : ℝ)^N) :
    ∃ M : ℕ, M < N ∧ R*C/(b : ℝ)^M ≤ b ∧
      (b : ℝ)^(N-M)/(R*C^2) + R*C/(b : ℝ)^(N-M) ≤
        ((b : ℝ)+1) * (R*C / Real.sqrt ((b : ℝ)^N) + C ^ (-(1/4:ℝ)))^2 := by
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₀ := zero_lt_one.trans_le hb'
  have ht : 1 ≤ Real.sqrt C := by simpa using Real.sqrt_le_sqrt hc
  have hu : (b : ℝ)^N / (R*C*Real.sqrt C) ≤ (b : ℝ)^N :=
    div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hs ht)
  obtain ⟨M,hM,hl,hh⟩ := round_split hb hn (le_max_of_le_left hs) (max_le h hu)
  have he : (b : ℝ)^M * (b : ℝ)^(N-M) = (b : ℝ)^N := by
    rw [← pow_add,Nat.add_sub_of_le hM.le]
  rw [show R*C^2 = R*C*C by ring]
  exact ⟨M,hM,balancing_cost hb' hs hc (by positivity) (by positivity) he hl hh⟩

end

end PalSieve
