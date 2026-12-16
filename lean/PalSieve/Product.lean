import PalSieve.Halving
import PalSieve.Transfer

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- The estimate in (114) expressed with an arbitrary upper bound for the
window. This convention also covers a window with no integer centre. -/
def MediumFourier (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∃ K : ℝ, 0 < K ∧
    ∀ x D Q : ℝ, 2 ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ x^((1:ℝ)/4-ε) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ (N : ℕ) (k : ℤ), x ^ ((1:ℝ)/2-ε) ≤ (b:ℝ)^N →
        (b : ℝ)^N ≤ Real.sqrt x → raw b D Q (shift b k) (Phi b N) ≤ A) →
      unweighted b x D Q ≤ K * (x^((1:ℝ)/2-ε/2) + logs x ^ 2 * A)

lemma class_pop (b y q a : ℕ) : classCount b y q a ≤ pop b y :=
  Nat.cast_le.mpr (card_le_card (filter_subset _ _))

lemma error_trivial {b q d : ℕ} {x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hq : 0 < q) (hd : 0 < d) : pairError b x q d ≤ 4*b*Real.sqrt x := by
  apply peak_le (by positivity)
  rintro ⟨a,y⟩ hz
  have hy := (mem_upto.mp (mem_product.mp hz).2).2
  change (y:ℝ) ≤ x at hy
  have hp := population hb hx hy
  change |classCount b y (q*d^2) a - pop b y / ((q:ℝ)*d^2)| ≤ _
  have hn : 0 ≤ classCount b y (q*d^2) a := Nat.cast_nonneg _
  have hm : 0 ≤ pop b y / ((q:ℝ)*d^2) := div_nonneg (pop_nonneg _ _) (by positivity)
  have ht : 1 ≤ (q:ℝ) * d^2 := by
    exact_mod_cast (show 1 ≤ q*d^2 from Nat.mul_pos hq (pow_pos hd _))
  have hm' := div_le_self (pop_nonneg b y) ht
  exact abs_le.mpr ⟨by linarith,by linarith [class_pop b y (q*d^2) a]⟩

lemma unweighted_trivial {b : ℕ} {x D Q : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hd : 1 ≤ D) (hq : 1 ≤ Q) :
    unweighted b x D Q ≤ D*Q * (4*b*Real.sqrt x) := by
  have hd' := zero_lt_one.trans_le hd
  have hq' := zero_lt_one.trans_le hq
  rw [mul_assoc D Q]
  exact sum_budget _ (card_band _ hd'.le) (by positivity) fun _ hh =>
    sum_budget _ (card_band _ hq'.le) (by positivity) fun _ hh' =>
      error_trivial hb hx (mem_block.mp (mem_band.mp hh').1).1
        (mem_block.mp (mem_band.mp hh).1).1

lemma bounded_onset {b : ℕ} {x D Q ε : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (he : 0 < ε) (hsmall : x ≤ onset b ε) (hd : 1 ≤ D) (hq : 1 ≤ Q)
    (hw : D*Q ≤ x^((1:ℝ)/4-ε)) :
    unweighted b x D Q ≤
      (onset b ε * (4*b) * (onset b ε * Real.exp 1)) * target 1 x := by
  have h := hw.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : (1:ℝ)/4-ε ≤ 1)).trans_eq (Real.rpow_one _))
  have hx0 := zero_lt_one.trans_le hx
  have ht := pow_save hx zero_le_one
  rw [Real.rpow_neg hx0.le,Real.rpow_one] at ht
  have hs : 1 ≤ onset b ε * (Real.exp 1 * save 1 x) := by
    exact (mul_inv_cancel₀ hx0.ne').symm.le.trans
      (mul_le_mul hsmall ht (by positivity) (hx0.trans_le hsmall).le)
  have hv := hx0.trans_le hsmall
  calc
    _ ≤ _ := unweighted_trivial hb hx hd hq
    _ ≤ onset b ε * (4*b*Real.sqrt x) * (onset b ε * (Real.exp 1 * save 1 x)) :=
      le_trans (mul_le_mul_of_nonneg_right (h.trans hsmall) (by positivity))
        (le_mul_of_one_le_right (by positivity) hs)
    _ = _ := by unfold target; ring

theorem large_window {b : ℕ} (hb : 2 ≤ b) {θ ε : ℝ} (htheta : θ ≤ 1/4)
    (hG : GainAt b θ) (hM : MediumFourier b) (he : 0 < ε) (he' : ε < θ) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ x D Q : ℝ,
      2 ≤ x → onset b ε ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ x^(θ-ε) →
      unweighted b x D Q ≤ K * target σ x := by
  obtain ⟨H,hH,hh⟩ := hM ε he (he'.trans_le htheta)
  obtain ⟨τ,L,hτ,hL,hl⟩ := raw_window hb htheta hG he he'
  obtain ⟨B,hB,hlog⟩ := absorb_logs 2 hτ
  let σ := min (ε/2) (τ/2)
  have hs : 0 < σ := by unfold σ; positivity
  refine ⟨σ,H * (Real.exp (ε/2) + L*B),hs,by positivity,?_⟩
  intro x D Q hx hx' hd hq hw
  have hx1 : 1 ≤ x := by linarith
  have ht := target_pos τ (zero_lt_one.trans_le hx1)
  apply (hh x D Q hx hd hq (hw.trans (larger_product htheta hx1)) _ (by positivity) (hl x D Q · · hx hx' hd hq hw)).trans
  rw [mul_assoc H,add_mul]
  apply mul_le_mul_of_nonneg_left _ hH.le
  apply add_le_add
  · exact (power_target hx1 (by positivity : 0 ≤ ε/2)).trans
      (mul_le_mul_of_nonneg_left (target_mono (min_le_left _ _) x) (by positivity))
  · rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hlog _ hx1).trans
      (mul_le_mul_of_nonneg_left (target_mono (min_le_right _ _) x) hB.le)) hL.le

theorem product_level_of_gain {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (htheta : θ ≤ 1/4)
    (hG : GainAt b θ) (hM : MediumFourier b) : ProductLevel b θ := by
  intro ε he he'
  obtain ⟨τ,K,hτ,hK,hh⟩ := large_window hb htheta hG hM he he'
  let H := onset b ε * (4*b) * (onset b ε * Real.exp 1)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hH : 0 < H := by unfold H onset; positivity
  refine ⟨min τ 1,K+H,by positivity,by positivity,?_⟩
  intro x D Q hx hd hq hw
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  rcases le_total (onset b ε) x with h|h
  · exact (hh x D Q hx h hd hq hw).trans
      (mul_le_mul (le_add_of_nonneg_right hH.le) (target_mono (min_le_left _ _) x)
        (target_pos _ hx0).le (by positivity))
  · exact (bounded_onset hb hx1 he h hd hq (hw.trans (larger_product htheta hx1))).trans
      (mul_le_mul (le_add_of_nonneg_left hK.le) (target_mono (min_le_right _ _) x)
        (target_pos _ hx0).le (by positivity))

/-- The full product range in Theorem 3, with (114) factored out. -/
theorem product_of_fourier (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b)
    (hM : MediumFourier b) : ProductLevel b (1/4) :=
  product_level_of_gain hb le_rfl (quarter_gain hA hb) hM

theorem eighth_of_fourier (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b)
    (hM : MediumFourier b) : SquarefreeLevel b (1/8) := by
  convert transfer hV hb (by norm_num) (product_of_fourier (sieve_input hV) hb hM) using 1
  norm_num

end

end PalSieve
