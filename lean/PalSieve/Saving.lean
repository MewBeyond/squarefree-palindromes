import PalSieve.Windows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def rootLog (x : ℝ) := Real.sqrt (Real.log x)

def save (σ x : ℝ) := Real.exp (-σ * rootLog x)

def target (σ x : ℝ) := Real.sqrt x * save σ x

lemma rootLog_nonneg (x : ℝ) : 0 ≤ rootLog x := Real.sqrt_nonneg _

lemma rootLog_sq {x : ℝ} (hx : 1 ≤ x) : rootLog x ^ 2 = Real.log x :=
  Real.sq_sqrt (Real.log_nonneg hx)

lemma save_pos (σ x : ℝ) : 0 < save σ x := Real.exp_pos _

lemma target_pos (σ : ℝ) {x : ℝ} (hx : 0 < x) : 0 < target σ x :=
  mul_pos (Real.sqrt_pos_of_pos hx) (save_pos _ _)

lemma save_mono {σ τ : ℝ} (h : τ ≤ σ) (x : ℝ) : save σ x ≤ save τ x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (rootLog_nonneg x))

lemma target_mono {σ τ : ℝ} (h : τ ≤ σ) (x : ℝ) : target σ x ≤ target τ x :=
  mul_le_mul_of_nonneg_left (save_mono h x) (Real.sqrt_nonneg x)

lemma pow_save {x η : ℝ} (hx : 1 ≤ x) (he : 0 ≤ η) :
    x ^ (-η) ≤ Real.exp η * save η x := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx),save,← Real.exp_add,Real.exp_le_exp]
  have h : rootLog x ≤ 1 + Real.log x := by nlinarith [rootLog_sq hx,sq_nonneg (rootLog x-1)]
  nlinarith

lemma power_target {x η : ℝ} (hx : 1 ≤ x) (he : 0 ≤ η) :
    x ^ ((1:ℝ)/2 - η) ≤ Real.exp η * target η x := by
  rw [sub_eq_add_neg,Real.rpow_add (zero_lt_one.trans_le hx),← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left (pow_save hx he) (Real.sqrt_nonneg x)).trans_eq
    (by unfold target; ring)

lemma one_target {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.exp (1/2) * target (1/2) x := by
  simpa using power_target hx (by norm_num : (0:ℝ) ≤ 1/2)

lemma log_envelope {x t : ℝ} (hx : 1 ≤ x) (ht : 0 < t) :
    logs x ≤ (1 + t⁻¹)^2 * Real.exp (2 * t * rootLog x) := by
  have hr := rootLog_nonneg x
  have h : 1 + rootLog x ≤ (1 + t⁻¹) * Real.exp (t * rootLog x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [add_mul, mul_add t⁻¹, ← mul_assoc, inv_mul_cancel₀ ht.ne']
    nlinarith [show 0 < t⁻¹ by positivity]
  calc
    _ ≤ (1 + rootLog x)^2 := by unfold logs; nlinarith [rootLog_sq hx]
    _ ≤ ((1 + t⁻¹) * Real.exp (t * rootLog x))^2 := by gcongr
    _ = _ := by rw [mul_pow,sq (Real.exp _),← Real.exp_add]; ring_nf

lemma absorb_logs (k : ℕ) {σ : ℝ} (hs : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      logs x ^ k * target σ x ≤ K * target (σ/2) x := by
  let t := σ / (4 * (k + 1 : ℝ))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨((1 + t⁻¹)^2)^k,by positivity,?_⟩
  intro x hx
  have hlog := logs_pos hx
  have ht' : 2 * (k : ℝ) * t ≤ σ/2 := by
    unfold t
    field_simp
    linarith
  have h : (k : ℝ) * (2*t*rootLog x) + -σ*rootLog x ≤ -(σ/2)*rootLog x := by
    nlinarith [mul_le_mul_of_nonneg_right ht' (rootLog_nonneg x)]
  calc
    _ ≤ ((1 + t⁻¹)^2 * Real.exp (2*t*rootLog x))^k * target σ x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog.le (log_envelope hx ht) k)
        (target_pos _ (zero_lt_one.trans_le hx)).le
    _ = ((1 + t⁻¹)^2)^k * (Real.sqrt x *
        Real.exp ((k : ℝ) * (2*t*rootLog x) + -σ*rootLog x)) := by
      rw [mul_pow, Real.exp_add, Real.exp_nat_mul,target,save]; ring
    _ ≤ _ := by unfold target save; gcongr

end

end PalSieve
