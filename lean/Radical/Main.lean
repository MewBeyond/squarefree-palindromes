import Radical.Sampling

/-! The radical large sieve, with a constant independent of the interval shift,
the length, the radical cutoff and the denominator cutoff. -/
namespace RadicalSieve
noncomputable section
open scoped Real

def modulusSum (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) : ℝ :=
  ∑ a ∈ reduced b, ‖signal M N z ((a : ℝ) / b)‖ ^ 2

lemma modulus_nonneg (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) :
    0 ≤ modulusSum M N z b := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_nonneg (M : ℤ) (N : ℕ) (z : ℤ → ℂ) : 0 ≤ energy M N z := mass_nonneg _ _

/-- Theorem 1. In particular there is no power loss multiplying N. -/
theorem radical_large_sieve (hV : TruncatedVojtaMovingTargets) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B R : ℝ, 2 ≤ B → 1 ≤ R →
      ∀ (M : ℤ) (N : ℕ) (_ : 0 < N) (z : ℤ → ℂ),
      (∑ b ∈ denominators B R, modulusSum M N z b) ≤
        C * (N + B ^ (1+ε) * R) * energy M N z := by
  obtain ⟨K, hk, count⟩ := critical_count hV hε
  have hk' : (0 : ℝ) < K := by exact_mod_cast (hk : 0 < K)
  refine ⟨(1 + 4 * π) * K, by positivity, ?_⟩
  intro B R hb hr M N hn z
  let D := scaleBound B R ε
  have hd : 0 < D := zero_lt_one.trans_le (scaleBound_lower (by linarith) hr hε)
  have hvalid : ∀ w ∈ fractions B R, Valid B R w := fun _ hw => valid_of_mem (by linarith) hw
  have harc : ∀ a : ℝ, ∀ t : Finset Frac, t ⊆ fractions B R →
      (∀ i ∈ t, OnArc a (1/(N : ℝ)) (point i)) → (t.card : ℝ) ≤ K * (1 + D / N) := by
    intro a t hsub hin
    apply arc_card hd (fun θ => count B R θ D hb hr le_rfl)
      (fun w hw => hvalid _ (hsub hw)) a hin
  have hsum := gallagher_sampling hn (fractions B R) point (fun w hw => (hvalid w hw).unit)
    (by positivity : 0 ≤ (K : ℝ) * (1 + D/N)) harc M z
  rw [fractions, Finset.sum_sigma] at hsum
  apply hsum.trans
  apply le_of_eq
  have hn' : (N : ℝ) ≠ 0 := by positivity
  unfold D scaleBound
  field_simp

end
end RadicalSieve
