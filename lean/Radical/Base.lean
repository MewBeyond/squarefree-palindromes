import Radical.Numbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! The exact affine hypothesis. Every later use passes this proposition explicitly. -/

namespace RadicalSieve

def ht (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def coords {m : ℕ} (a : ℚ) (u : Fin m → ℚ) : Fin (m+1) → ℚ :=
  Fin.cons a u

def TruncatedVojtaMovingTargets : Prop :=
  ∀ m : ℕ, 4 ≤ m →
  ∃ (C : ℝ) (F : MvPolynomial (Fin (m+1)) ℚ), F ≠ 0 ∧
  ∀ (x y : ℤ) (s t : Fin m → ℤ),
    Int.gcd x y = 1 → x ≠ 0 → y ≠ 0 →
    (∀ j, Int.gcd (s j) (t j) = 1 ∧ t j ≠ 0 ∧ x * t j - y * s j ≠ 0) →
    MvPolynomial.eval (coords ((x : ℚ) / y) (fun j => (s j : ℚ) / t j)) F ≠ 0 →
    ((m : ℝ) - 1 / (m : ℝ)) * Real.log (ht x y) ≤
      Real.log (rad (x * y * ∏ j, (x * t j - y * s j)).natAbs : ℝ) +
      (1 + 1 / (m : ℝ)) * (∑ j, Real.log (ht (s j) (t j))) + C

lemma ht_left (x y : ℤ) : |(x : ℝ)| ≤ ht x y := le_max_left _ _
lemma ht_right (x y : ℤ) : |(y : ℝ)| ≤ ht x y := le_max_right _ _
lemma ht_le {x y : ℤ} {P : ℝ} (hx : |(x : ℝ)| ≤ P) (hy : |(y : ℝ)| ≤ P) :
    ht x y ≤ P := max_le hx hy

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma one_le_abs_int {x : ℤ} (hx : x ≠ 0) : 1 ≤ |(x : ℝ)| := by
  rw [← natAbs_real]
  exact_mod_cast (show 1 ≤ x.natAbs from Int.natAbs_pos.mpr hx)

lemma ht_one_le {x y : ℤ} (hy : y ≠ 0) : 1 ≤ ht x y :=
  (one_le_abs_int hy).trans (ht_right x y)

lemma ht_eq_of_ratio {x y u v : ℤ} (hxy : x.gcd y = 1) (huv : u.gcd v = 1)
    (hy : y ≠ 0) (hv : v ≠ 0) (he : (x : ℚ) / y = (u : ℚ) / v) : ht x y = ht u v := by
  have h : x * v = u * y := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hy : (y : ℚ) ≠ 0)
      (by exact_mod_cast hv : (v : ℚ) ≠ 0)).mp he
  obtain ⟨h₁, h₂⟩ := primitive_abs_eq hxy huv h
  simp only [ht, ← natAbs_real, h₁, h₂]

lemma ht_primitive_large {x y : ℤ} (hxy : x.gcd y = 1) (h : 1 < ht x y) :
    x ≠ 0 ∧ y ≠ 0 := by
  simp only [ht, ← natAbs_real] at h
  constructor
  · rintro rfl
    simp at hxy
    simp [hxy] at h
  · rintro rfl
    simp at hxy
    simp [hxy] at h

end RadicalSieve
