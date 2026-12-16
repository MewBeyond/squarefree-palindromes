import PalSieve.Overlap

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def span (b : ℕ) (S : ℝ) : ℕ := depth b S + 1

lemma span_bounds {b : ℕ} (hb : 2 ≤ b) {S : ℝ} (hs : 1 ≤ S) :
    S ≤ (b : ℝ)^(span b S) ∧ (b : ℝ)^(span b S) ≤ b*S := by
  rw [span,pow_succ]
  exact ⟨(depth_high hb S).le,by rw [mul_comm];gcongr;exact depth_low b hs⟩

lemma overlap_size {b : ℕ} (hb : 2 ≤ b) {S : ℝ} {v t : ℕ}
    (hv : (b : ℝ)^v ≤ b*S) (ht : t ≤ v) :
    (b : ℝ) ^ (2*v+t+1) ≤ (b : ℝ)^4 * S^3 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  calc
    _ ≤ (b : ℝ) ^ (v*3+1) := pow_le_pow_right₀ hb' (by omega)
    _ = ((b : ℝ)^v)^3 * b := by rw [pow_succ,pow_mul]
    _ ≤ (b*S)^3 * b := by gcongr
    _ = _ := by ring

lemma overlap_outer {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (v t L : ℕ), 1 ≤ C → 1 ≤ R →
      R*C ≤ (b : ℝ)^v → (b : ℝ)^v ≤ b*(R*C) → t ≤ v → L ≤ v →
      joint b C R β (fun x => seg b (2*v+t+1) L v x ^ 2) ≤
        K * (R*C)^δ * (R*C^2) := by
  have he : 0 < δ/3 := by positivity
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb'
  obtain ⟨K,hK,h⟩ := joint_outer hb he
  refine ⟨K * ((b : ℝ)^4)^(δ/3),by positivity,?_⟩
  intro C R β v t L hc hr h₁ h₂ ht hl
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hs' := zero_lt_one.trans_le hs
  have hr' := zero_lt_one.trans_le hr
  have hscale := (div_le_one (by positivity : 0 < (b : ℝ)^v)).mpr h₁
  apply (h C R β _ L v hc hr (by omega) (hscale.trans hb')).trans
  have hu := Real.rpow_le_rpow (by positivity) (overlap_size hb h₂ ht) he.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hs'.le] at hu
  push_cast at hu
  rw [show 3*(δ/3) = δ by ring] at hu
  rw [mul_assoc K _ ((R*C)^δ)]
  gcongr

lemma overlap_scale {W S V b : ℝ} (hw : S ≤ W) (hs : 0 < S)
    (hb : 0 < b) (hl : S ≤ V) (hu : V ≤ b*S) :
    V^2 + W*S ≤ (b+1)*W*V := by
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left hw hb.le)
  have hv := hs.trans_le hl
  have hw' := hs.trans_le hw
  nlinarith [mul_le_mul_of_nonneg_right h₁ hv.le,mul_le_mul_of_nonneg_left hl hw'.le]

lemma overlap_inner (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (v t : ℕ), 1 ≤ C → 1 ≤ R →
      R*C ≤ (b : ℝ)^v → (b : ℝ)^v ≤ b*(R*C) → t ≤ v →
      joint b C R β (fun x => mixed b v t x ^ 2) ≤
        K * (R*C)^δ * (R*C^2) * gain b ^ t := by
  obtain ⟨K,hK,h⟩ := mixed_mean hA hb hd
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨K * (b + 1),by positivity,?_⟩
  intro C R β v t hc hr h₁ h₂ ht
  have hc' := zero_lt_one.trans_le hc
  have hr' := zero_lt_one.trans_le hr
  have hg := (gain_bounds hb).1
  have hw : R*C ≤ R*C^2 := by gcongr; nlinarith
  have hsc := overlap_scale hw (mul_pos hr' hc') hb0 h₁ h₂
  apply (h C R (R*C) β v t hc hr le_rfl ht).trans
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ K * (R*C)^δ))
    (by positivity : 0 ≤ gain b ^ t / (b : ℝ)^v)).trans_eq (by field_simp)

lemma fourth_budget {p q u H L W A : ℝ} (hh : 0 ≤ H) (hl : 0 ≤ L) (hw : 0 ≤ W)
    (ha : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (h₁ : p ≤ H*W)
    (h₂ : q ≤ H*W) (h₃ : u ≤ L*W*A) :
    p^2 * q * u ≤ ((H+L)*W)^4 * A := by
  have h₄ : H*W ≤ (H+L)*W := by gcongr; linarith
  have h₅ : L*W*A ≤ (H+L)*W*A := by gcongr; linarith
  calc
    _ ≤ ((H+L)*W)^2 * ((H+L)*W) * ((H+L)*W*A) := by
      gcongr
      · exact h₁.trans h₄
      · exact h₂.trans h₄
      · exact h₃.trans h₅
    _ = _ := by ring

lemma overlap_budget (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (v t N : ℕ), 1 ≤ C → 1 ≤ R →
      R*C ≤ (b : ℝ)^v → (b : ℝ)^v ≤ b*(R*C) → t ≤ v → 2*v+t+1 ≤ N →
      joint b C R β (whole b N) ^ 4 ≤
        (K * ((R*C)^δ * (R*C^2)))^4 * gain b ^ t := by
  obtain ⟨H,hH,hout⟩ := overlap_outer hb hd
  obtain ⟨L,hL,hin⟩ := overlap_inner hA hb hd
  refine ⟨H+L, by positivity, ?_⟩
  intro C R β v t N hc hr h₁ h₂ ht hn
  have hc' := zero_lt_one.trans_le hc
  have hr' := zero_lt_one.trans_le hr
  have hg := (gain_bounds hb).1
  apply (pow_le_pow_left₀ (mean_nonneg (fun _ => seg_nonneg _ _ _ _ _))
    (reduce_centre (b := b) hn (by omega) C R β) 4).trans
  apply (overlap_fourth ht _ _ _ _).trans
  apply fourth_budget hH.le hL.le (by positivity) (by positivity)
    (mean_nonneg fun _ => sq_nonneg _) (mean_nonneg fun _ => sq_nonneg _)
    (mean_nonneg fun _ => sq_nonneg _)
  · exact (hout C R _ v t 0 hc hr h₁ h₂ ht (Nat.zero_le v)).trans_eq (mul_assoc _ _ _)
  · exact (hout C R _ v t v hc hr h₁ h₂ ht le_rfl).trans_eq (mul_assoc _ _ _)
  · exact (hin C R _ v t hc hr h₁ h₂ ht).trans_eq (by ring)

def repeatCount (ε : ℝ) (v : ℕ) := ⌊ε*v⌋₊

lemma repeat_le {ε : ℝ} (he : ε ≤ 1) (v : ℕ) : repeatCount ε v ≤ v :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) he)

lemma gain_power {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (S : ℝ) (v : ℕ), 1 ≤ S → S ≤ (b : ℝ)^v →
      gain b ^ repeatCount ε v ≤ (gain b)⁻¹ * S ^ (-8*κ) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hb0 := zero_lt_one.trans hb'
  have hl := Real.log_pos hb'
  obtain ⟨hg,hg'⟩ := gain_bounds hb
  have hn := Real.log_neg hg hg'
  let κ := -Real.log (gain b) * ε / (8 * Real.log b)
  have hk : 0 < κ := by unfold κ; exact div_pos (mul_pos (neg_pos.mpr hn) he) (by positivity)
  refine ⟨κ,hk,?_⟩
  intro S v hs h
  have hs0 := zero_lt_one.trans_le hs
  have hlog := Real.log_le_log hs0 h
  rw [Real.log_pow] at hlog
  have ht : ε*v < (repeatCount ε v : ℝ)+1 := Nat.lt_floor_add_one _
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_mul
    (by positivity) (by positivity),Real.log_inv,Real.log_rpow hs0]
  have h₁ : -8 * κ * ((v : ℝ) * Real.log b) = Real.log (gain b) * (ε * v) := by
    unfold κ
    field_simp
  have h₂ := mul_le_mul_of_nonpos_left hlog (by linarith : -8*κ ≤ 0)
  rw [h₁] at h₂
  nlinarith [mul_le_mul_of_nonpos_left ht.le hn.le]

lemma fourth_extract {P S W K g κ : ℝ} (hp : 0 ≤ P) (hs : 0 < S) (hw : 0 ≤ W)
    (hk : 0 < K) (hg : 1 ≤ g)
    (h : P^4 ≤ (K * (S^κ * W))^4 * (g * S^(-8*κ))) :
    P ≤ K * g * W * S ^ (-κ) := by
  have hg0 := zero_lt_one.trans_le hg
  apply (pow_le_pow_iff_left₀ hp (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  apply h.trans
  have h₁ : (S^κ)^4 * S^(-8*κ) = (S^(-κ))^4 := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,← Real.rpow_mul_natCast hs.le]
    push_cast; ring_nf
  calc
    _ = (K*W)^4 * g * ((S^κ)^4 * S^(-8*κ)) := by ring
    _ ≤ (K*W)^4 * g^4 * (S^(-κ))^4 := by
      rw [h₁]
      have : g ≤ g^4 := by simpa using pow_le_pow_right₀ hg (by decide : 1 ≤ (4:ℕ))
      gcongr
    _ = _ := by ring

/-- The overlap gain is uniform in the shift and depends on the reduced scale. -/
theorem overlap_gain (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ (C R β : ℝ) (N : ℕ),
      1 ≤ C → 1 ≤ R →
      2*span b (R*C) + repeatCount ε (span b (R*C)) + 1 ≤ N →
      joint b C R β (whole b N) ≤ K * (R*C^2) * (R*C)^(-κ) := by
  obtain ⟨κ,hκ,hg⟩ := gain_power hb he
  obtain ⟨K,hK,h⟩ := overlap_budget hA hb hκ
  obtain ⟨hg0,hg1⟩ := gain_bounds hb
  refine ⟨κ,K * (gain b)⁻¹,hκ,by positivity,?_⟩
  intro C R β N hc hr hn
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hs' := zero_lt_one.trans_le hs
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := span_bounds hb hs
  apply fourth_extract (mean_nonneg fun x => seg_nonneg _ _ _ _ _) hs' (by positivity)
    hK (one_le_inv₀ hg0 |>.mpr hg1.le)
  exact (h C R β _ _ N hc hr h₁ h₂ (repeat_le he' _) hn).trans
    (mul_le_mul_of_nonneg_left (hg _ _ hs h₁) (by positivity))

end

end PalSieve
