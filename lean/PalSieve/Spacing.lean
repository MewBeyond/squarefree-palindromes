import PalSieve.Moments
import PalSieve.Gain

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma grid_unit {m h : ℕ} (i : h ∈ reduced m) :
    h/(m:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by
  obtain ⟨hh,h'⟩ := mem_Icc.mp (mem_filter.mp i).1
  have hm : 0 < m := hh.trans h'
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast h')⟩

lemma grid_spacing {m : ℕ} (hm : 0 < m) :
    Spaced (reduced m) (fun h => h/(m:ℝ)) m := by
  intro i _ j _ hn
  have h := one_le_abs_int (sub_ne_zero.mpr (show (i:ℤ) ≠ j by exact_mod_cast hn))
  push_cast at h
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),mul_div_cancel₀ _ (by positivity)]
  exact h

lemma farey_spacing {B S : ℝ} (hb : 0 < B) :
    Spaced (fractions B S) point (B^2) := by
  intro u hu v hv hn
  have h₁ := valid_of_mem hb.le hu
  have h₂ := valid_of_mem hb.le hv
  have he : Plane.det (translate v 0) (translate u 0) ≠ 0 :=
    fun he => hn (h₂.unique h₁ he).symm
  have h := one_le_abs_int he
  simp only [Plane.det,translate,zero_mul,add_zero] at h
  push_cast at h
  have hu' := h₁.pos
  have hv' := h₂.pos
  have ht : (v.1:ℝ)*u.2 - (v.2:ℝ)*u.1 = (u.1:ℝ)*v.1*(point u-point v) := by
    unfold point;field_simp
  rw [ht,abs_mul,abs_of_pos (mul_pos hu' hv')] at h
  rw [sq]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul h₁.size h₂.size hv'.le hb.le)
    (abs_nonneg _))

lemma pack_scale {b : ℕ} {δ S Y : ℝ} (hs : 1 ≤ S) (hy : 0 < Y)
    (h : Y ≤ (b:ℝ)^8 * S^6) (hd : 0 < δ) :
    Y^(δ/6) ≤ ((b:ℝ)^8)^(δ/6) * S^δ := by
  have hs' := zero_lt_one.trans_le hs
  apply (Real.rpow_le_rpow hy.le h (by positivity : 0 ≤ δ/6)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hs'.le]
  push_cast;ring_nf

lemma pack_sizes {b : ℕ} (hb : 2 ≤ b) {S : ℝ} (hs : 1 ≤ S) {L : ℕ}
    (h : 2*(L+1) ≤ 6 * span b S + 2) :
    (b:ℝ)^(2*(L+1)) ≤ (b:ℝ)^8 * S^6 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  calc
    _ ≤ (b:ℝ)^(6*span b S+2) := pow_le_pow_right₀ hb' h
    _ = ((b:ℝ)^span b S)^6 * b^2 := by rw [pow_add,mul_comm 6,pow_mul]
    _ ≤ ((b:ℝ)*S)^6 * b^2 := by gcongr;exact (span_bounds hb hs).2
    _ = _ := by ring

/-- The short terminal block uses the grid separately for each modulus. -/
theorem grid_moment {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ (P : ℕ) (K : ℝ), 0 < P ∧ 0 < K ∧ ∀ (C R β : ℝ) (L : ℕ),
      1 ≤ C → 1 ≤ R → span b (R*C) ≤ 2*(L+1) →
      2*(L+1) ≤ 6*span b (R*C)+2 →
      joint b C R β (fun x => whole b (L+2) x ^ P) ≤ K * (R*C^2) * (R*C)^δ := by
  obtain ⟨P,K,hP,hK,h⟩ := spaced_moment hb (by positivity : 0 < δ/6)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb'
  let F := ((b:ℝ)^8)^(δ/6)
  have hF : 0 < F := by unfold F;positivity
  refine ⟨P,2*K*F,hP,by positivity,?_⟩
  intro C R β L hc hr hlo hhi
  have hr0 := zero_lt_one.trans_le hr
  have hc0 := zero_lt_one.trans_le hc
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hs0 := zero_lt_one.trans_le hs
  have ha : R*C ≤ (b:ℝ)^(2*(L+1)) := (span_bounds hb hs).1.trans (pow_le_pow_right₀ hb' hlo)
  have hu := pack_scale hs (by positivity) (pack_sizes hb hs hhi) hd
  have hcard := (Nat.cast_le.mpr (card_le_card (unit_subset b C R))).trans
    (card_pairs hc0.le hr0.le)
  calc
    _ ≤ R*C * (K * (2*C) * (F*(R*C)^δ)) := by
      apply sum_budget _ hcard (by positivity)
      intro p hp
      have hm := modulus_pos (unit_subset b C R hp)
      apply (h L β (modulus p) (by positivity) (reduced (modulus p)) _
        (fun _ hi => grid_unit hi) (grid_spacing hm)).trans
      have he : (modulus p:ℝ)/(b:ℝ)^(2*(L+1)) ≤ C := by
        rw [div_le_iff₀ (by positivity)]
        apply (modulus_le (unit_subset _ _ _ hp)).trans
        rw [show R*C^2 = C*(R*C) by ring]
        exact mul_le_mul_of_nonneg_left ha hc0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK.le) hu
        (by positivity) (by positivity)
    _ = _ := by ring

/-- The complete block is tested on all reduced fractions at once. -/
theorem farey_moment {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ (P : ℕ) (K : ℝ), 0 < P ∧ 0 < K ∧ ∀ (C R β : ℝ) (L : ℕ),
      1 ≤ C → 1 ≤ R → 4*span b (R*C) ≤ 2*(L+1) →
      2*(L+1) ≤ 6*span b (R*C)+2 →
      joint b C R β (fun x => whole b (L+2) x ^ P) ≤ K * (R*C)^δ := by
  have hn : 0 < δ/2 := by positivity
  obtain ⟨P,K,hP,hK,h⟩ := spaced_moment hb (by positivity : 0 < δ/2/6)
  obtain ⟨J,hJ,hdiv⟩ := divisor_bound (by positivity : 0 < δ/4)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb'
  let F := ((b:ℝ)^8)^(δ/2/6)
  have hF : 0 < F := by unfold F;positivity
  refine ⟨P,J*2^(δ/4)*K*5*F,hP,by positivity,?_⟩
  intro C R β L hc hr hlo hhi
  let S := R*C
  let W := R*C^2
  have hr0 := zero_lt_one.trans_le hr
  have hc0 := zero_lt_one.trans_le hc
  have hs : 1 ≤ S := one_le_mul_of_one_le_of_one_le hr hc
  have hs0 := zero_lt_one.trans_le hs
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hc)
  have hw0 := zero_lt_one.trans_le hw
  have hB : 2 ≤ 2*W := by linarith
  have hw' : W ≤ S^2 := by
    unfold S W; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have ha : (2*W)^2/(b:ℝ)^(2*(L+1)) ≤ 4 := by
    have ht : S^4 ≤ (b:ℝ)^(2*(L+1)) := by
      apply (pow_le_pow_left₀ hs0.le (span_bounds hb hs).1 4).trans
      rw [← pow_mul,mul_comm _ 4]
      exact pow_le_pow_right₀ hb' hlo
    rw [div_le_iff₀ (by positivity),mul_pow]
    have hw2 := pow_le_pow_left₀ hw0.le hw' 2
    rw [← pow_mul] at hw2
    nlinarith [hw2.trans ht]
  have hu := pack_scale hs (by positivity) (pack_sizes hb hs hhi) hn
  have hdv (m : ℕ) (hm : 0 < m) (hm' : (m:ℝ) ≤ 2*W) :
      tau m ≤ J*2^(δ/4)*S^(δ/2) := by
    apply (hdiv m hm.ne').trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (hm'.trans
        (mul_le_mul_of_nonneg_left hw' (by norm_num))) (by positivity : 0 ≤ δ/4)) hJ.le).trans_eq
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hs0.le]
    push_cast;ring_nf
  let f := fun m : ℕ => ∑ j ∈ reduced m, whole b (L+2) (j/(m:ℝ)+β)^P
  have hf (m) : 0 ≤ f m := sum_nonneg fun _ _ => pow_nonneg (seg_nonneg _ _ _ _ _) _
  apply (joint_fibers (C := C) (R := R) (show W ≤ 2*W by linarith) hB b hdv hf).trans
  have ht := h L β ((2*W)^2) (by positivity) (fractions (2*W) S) point
    (fun _ hi => (valid_of_mem (by positivity) hi).unit) (farey_spacing (by positivity))
  rw [fractions,sum_sigma] at ht
  have ht' : (∑ m ∈ denominators (2*W) S, f m) ≤ K * 5 * (F*S^(δ/2)) :=
    ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK.le) hu
      (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq
  change _ = _ * S^δ
  rw [show S^δ = S^(δ/2)*S^(δ/2) by rw [← Real.rpow_add hs0];ring_nf]
  ring

end

end PalSieve
