import PalSieve.Interfaces
import PalSieve.Suprema

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- The convention allowing an arbitrary fixed constant in the range. -/
def ProductWithConstant (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧
    ∀ x D Q : ℝ, 1 ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ A*x^(θ-ε) →
      (∑ d ∈ band (mb b) D, ∑ q ∈ band (mb b) Q, plainSup b (q*d^2) x) ≤
        K * target σ x

lemma constant_onset {θ ε A x D Q : ℝ} (hx : 1 ≤ x) (he : 0 < ε)
    (h : D*Q ≤ A*x^(θ-ε)) (h' : x^(θ-ε/2) < D*Q) :
    x ≤ A^((ε/2)⁻¹) := by
  have hx' := zero_lt_one.trans_le hx
  have hw : x^(ε/2) ≤ A := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x^(θ-ε))
    rw [← Real.rpow_add hx',show ε/2+(θ-ε) = θ-ε/2 by ring]
    exact h'.le.trans h
  exact (Real.rpow_rpow_inv hx'.le (by positivity : ε/2 ≠ 0)).symm.le.trans
    (Real.rpow_le_rpow (by positivity) hw (by positivity))

lemma constant_small {b : ℕ} (hb : 2 ≤ b) {θ ε A T x D Q : ℝ}
    (ht : θ ≤ 1) (he : 0 < ε) (ha : 0 < A) (hx : 1 ≤ x) (hT : x ≤ T)
    (hd : 1 ≤ D) (hq : 1 ≤ Q) (h : D*Q ≤ A*x^(θ-ε)) :
    unweighted b x D Q ≤ (A*T * (4*b) * (T * Real.exp 1)) * target 1 x := by
  have hx0 := zero_lt_one.trans_le hx
  have hT0 := hx0.trans_le hT
  have hw : D*Q ≤ A*T :=
    h.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ-ε ≤ 1)).trans
        ((Real.rpow_one _).le.trans hT)) ha.le)
  have ht' := pow_save hx zero_le_one
  rw [Real.rpow_neg hx0.le,Real.rpow_one] at ht'
  have hs : 1 ≤ T * (Real.exp 1 * save 1 x) :=
    (mul_inv_cancel₀ hx0.ne').symm.le.trans (mul_le_mul hT ht' (by positivity) hT0.le)
  apply (unweighted_trivial hb hx hd hq).trans
  apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans
  apply (le_mul_of_one_le_right (by positivity) hs).trans_eq
  unfold target;ring

theorem product_iff {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (ht0 : 0 < θ) (ht : θ ≤ 1) :
    ProductLevel b θ ↔ ProductWithConstant b θ := by
  constructor
  · intro h ε A he ha
    obtain ⟨τ,J,hτ,hJ,h⟩ := h (min (ε/2) (θ/2)) (by positivity)
      ((min_le_right _ _).trans_lt (by linarith))
    let T := max 2 (A^((ε/2)⁻¹))
    let K := A*T * (4*b) * (T * Real.exp 1)
    have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hK : 0 < K := by unfold K T;positivity
    refine ⟨min τ 1,J+K,by positivity,by positivity,?_⟩
    intro x D Q hx1 hd hq hw
    have hx0 := zero_lt_one.trans_le hx1
    rw [← unweighted_eq b hx1]
    by_cases hT : 2 ≤ x ∧ D*Q ≤ x^(θ-ε/2)
    · have h' := hT.2.trans (Real.rpow_le_rpow_of_exponent_le hx1
        (sub_le_sub_left (min_le_left (ε/2) (θ/2)) θ))
      exact (h x D Q hT.1 hd hq h').trans (mul_le_mul
        (le_add_of_nonneg_right hK.le) (target_mono (min_le_left _ _) x)
        (target_pos _ hx0).le (by positivity))
    · have hT : x ≤ T := by
        rcases le_or_gt x 2 with hsmall|hbig
        · exact le_max_of_le_left hsmall
        · exact le_max_of_le_right (constant_onset hx1 he hw
            (lt_of_not_ge fun hw' => hT ⟨hbig.le,hw'⟩))
      exact (constant_small hb ht he ha hx1 hT hd hq hw).trans (mul_le_mul
        (le_add_of_nonneg_left hJ.le : K ≤ J+K) (target_mono (min_le_right _ _) x)
        (target_pos _ hx0).le (by positivity))
  · intro h ε he _
    obtain ⟨σ,K,hσ,hK,h⟩ := h ε 1 he zero_lt_one
    refine ⟨σ,K,hσ,hK,?_⟩
    intro x D Q hx hd hq hw
    rw [unweighted_eq b (by linarith)]
    exact h x D Q (by linarith) hd hq (by rwa [one_mul])

theorem proposition_107 {b : ℕ} (hb : 2 ≤ b) : ProductWithConstant b (1/5) :=
  (product_iff hb (by norm_num) (by norm_num)).mp (small_range hb)

theorem extended_108 (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) :
    ProductWithConstant b (1/4) :=
  (product_iff hb (by norm_num) (by norm_num)).mp (full_product hA hb)

theorem inputs_original {b : ℕ} (hb : 2 ≤ b) :
    TuxanidyInputs b ↔ ProductWithConstant b (1/5) ∧ FourierMaximum b ∧ OuterEstimate b := by
  rw [inputs_iff,product_iff hb (by norm_num) (by norm_num : (1:ℝ)/5 ≤ 1),medium_iff hb]

/-- Theorem 3 in the supremum notation of the paper. -/
theorem theorem_three (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R → 1 ≤ N →
      R*C ≤ (b:ℝ)^N →
      sSup (Set.range fun β : ℝ => joint b C R β (Phi b N)) ≤
        K * ((b : ℝ)^N)^(1+η) * (R*C^2) *
        (R*C / Real.sqrt ((b : ℝ)^N) + C ^ (-(1/4:ℝ))) := by
  obtain ⟨K,hK,h⟩ := joint_digits hA hb he
  refine ⟨K,hK,?_⟩
  intro C R N hc hr hn hrc
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  exact h C R β N hc hr hn hrc

end

end PalSieve
