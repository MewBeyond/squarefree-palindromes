import PalSieve.Mobius
import Mathlib.NumberTheory.ZetaValues

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def mterm (n : ℕ) : ℝ := mu n / (n : ℝ)^2

lemma mterm_abs (n : ℕ) : |mterm n| ≤ 1 / (n : ℝ)^2 := by
  rw [mterm,abs_div,abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact div_le_div_of_nonneg_right (mu_abs n) (sq_nonneg _)

lemma mterm_summable : Summable mterm :=
  hasSum_zeta_two.summable.of_norm_bounded (fun n => by rw [Real.norm_eq_abs]; exact mterm_abs n)

def kernel (z : ℕ × ℕ) : ℝ := mterm z.1 * (1 / (z.2 : ℝ)^2)

lemma kernel_sum (n : ℕ) :
    (∑' z : {p : ℕ × ℕ // p.1 * p.2 = n}, kernel z) = if n = 1 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have hz (z : {p : ℕ × ℕ // p.1 * p.2 = 0}) : kernel z = 0 := by
      obtain ⟨⟨i,j⟩,h⟩ := z
      change i * j = 0 at h
      rcases mul_eq_zero.mp h with rfl|rfl <;> simp [kernel,mterm]
    simp [hz]
  have hs : {p : ℕ × ℕ | p.1 * p.2 = n} = ↑n.divisorsAntidiagonal := by
    ext
    simp [Nat.mem_divisorsAntidiagonal,hn]
  change (∑' z : ↥{p : ℕ × ℕ | p.1 * p.2 = n}, kernel z) = _
  rw [hs, Finset.tsum_subtype']
  calc
    _ = ∑ z ∈ n.divisorsAntidiagonal, mu z.1 / (n : ℝ)^2 := by
      apply sum_congr rfl
      intro z hz
      rw [kernel,mterm,div_mul_div_comm,mul_one,← mul_pow,← Nat.cast_mul,
        (Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = (if n = 1 then 1 else 0) / (n : ℝ)^2 := by
      rw [← sum_div,Nat.sum_divisorsAntidiagonal (fun i _ => mu i),mu_sum]
    _ = _ := by split <;> simp [*]

lemma kernel_summable : Summable kernel := by
  have hg := hasSum_zeta_two.summable
  exact Summable.of_norm (Summable.mul_norm (f := mterm)
    (g := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) mterm_summable.norm hg.norm)

lemma kernel_total : ∑' z, kernel z = 1 := by
  let F := fun z : ℕ × ℕ => z.1 * z.2
  let e := Equiv.sigmaFiberEquiv F
  have he : Summable (kernel ∘ e) := e.summable_iff.mpr kernel_summable
  calc
    _ = ∑' z, (kernel ∘ e) z := (e.tsum_eq kernel).symm
    _ = _ := he.tsum_sigma
    _ = ∑' n : ℕ, if n = 1 then (1 : ℝ) else 0 := tsum_congr kernel_sum
    _ = 1 := tsum_ite_eq _ _

theorem mobius_basel : ∑' n, mterm n = 6 / Real.pi ^ 2 := by
  have h := mterm_summable.tsum_mul_tsum hasSum_zeta_two.summable kernel_summable
  rw [hasSum_zeta_two.tsum_eq, ← mul_div_assoc] at h
  have hh : (∑' n, mterm n) * Real.pi ^ 2 / 6 = 1 := h.trans kernel_total
  rw [eq_div_iff (by positivity : Real.pi ^ 2 ≠ 0)]
  linarith only [hh]

end

end PalSieve
