import Radical.Base

/-! Bounds on specializations use the actual total degree, even when cancellation occurs. -/
namespace RadicalSieve

open Polynomial

/-- Restricting to an affine line gives a univariate polynomial of bounded degree. -/
lemma restrict_line {σ : Type} (F : MvPolynomial σ ℚ) (g : σ → Polynomial ℚ)
    (hg : ∀ i, (g i).natDegree ≤ 1) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ F.totalDegree ∧
      ∀ w : ℚ, p.eval w = MvPolynomial.eval (fun i => (g i).eval w) F := by
  refine ⟨∑ d ∈ F.support, C (MvPolynomial.coeff d F) *
    ∏ i ∈ d.support, g i ^ d i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro d hd
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hd))
    apply Finset.sum_le_sum
    intro i _
    exact natDegree_pow_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (d i) (hg i))
  · intro w
    rw [MvPolynomial.eval_eq]
    simp only [eval_finset_sum, eval_mul, eval_C, eval_prod, eval_pow]

/-- A grid larger than the degree determines the entire specialization. -/
lemma grid_vanishing {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℚ)
    (a : ℚ) (S : Finset ℚ) (hsize : F.totalDegree < S.card)
    (hz : ∀ u : Fin m → ℚ, (∀ j, u j ∈ S) → MvPolynomial.eval (coords a u) F = 0) :
    ∀ u : Fin m → ℚ, MvPolynomial.eval (coords a u) F = 0 := by
  have extend : ∀ T : Finset (Fin m), ∀ u : Fin m → ℚ,
      (∀ j, j ∉ T → u j ∈ S) → MvPolynomial.eval (coords a u) F = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro u hu
      exact hz u fun j => hu j (Finset.notMem_empty j)
    | @insert j T _ ih =>
      intro u hu
      let g : Fin (m+1) → Polynomial ℚ :=
        Fin.cons (C a) (fun i => if i = j then X else C (u i))
      have hg : ∀ i, (g i).natDegree ≤ 1 := by
        intro i
        cases i using Fin.cases with
        | zero => simp [g]
        | succ i =>
          by_cases hi : i = j <;> simp [g, hi]
      obtain ⟨p, hp, hval⟩ := restrict_line F g hg
      have e (w : ℚ) : (fun i => (g i).eval w) = coords a (Function.update u j w) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [coords, g]
        | succ i =>
          by_cases hi : i = j <;> simp [g, coords, hi]
      have hzero : p = 0 := by
        apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
          (f := fun i : S => i.val) Subtype.val_injective
        · intro w
          rw [hval, e]
          apply ih
          intro k hk
          by_cases he : k = j
          · subst k
            simp
          · rw [Function.update_of_ne he]
            exact hu k (by simp [he, hk])
        · simpa using lt_of_le_of_lt hp hsize
      have h := hval (u j)
      rw [e, Function.update_eq_self, hzero, eval_zero] at h
      exact h.symm
  exact fun u => extend Finset.univ u (by simp)

/-- A nonzero multivariate polynomial admits a nonzero univariate slice
in its first coordinate. Its rational roots have bounded primitive height. -/
lemma exceptional_height {m : ℕ} {F : MvPolynomial (Fin (m+1)) ℚ} (hF : F ≠ 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x y : ℤ, x.gcd y = 1 → y ≠ 0 → M < ht x y →
      ∃ u : Fin m → ℚ, MvPolynomial.eval (coords ((x : ℚ) / y) u) F ≠ 0 := by
  have hw : ∃ w, MvPolynomial.eval w F ≠ 0 := by
    by_contra! h
    apply hF
    exact MvPolynomial.funext fun w => by rw [h w, map_zero]
  obtain ⟨w, hw⟩ := hw
  let g : Fin (m+1) → Polynomial ℚ := Fin.cons X (fun j => C (w j.succ))
  have hg : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    cases i using Fin.cases <;> simp [g]
  obtain ⟨p, _, hp⟩ := restrict_line F g hg
  have e (v : ℚ) : (fun i => (g i).eval v) = coords v (Fin.tail w) := by
    funext i
    cases i using Fin.cases <;> simp [coords, g, Fin.tail]
  have hp0 : p ≠ 0 := by
    have h := hp (w 0)
    rw [e, coords, Fin.cons_self_tail] at h
    intro he
    exact hw (h.symm.trans (by simp [he]))
  let height : ℚ → ℕ := fun q => max q.num.natAbs q.den
  refine ⟨max 1 ((p.roots.toFinset.sup height : ℕ) : ℝ), le_max_left _ _, ?_⟩
  intro x y hxy hy hlarge
  refine ⟨Fin.tail w, ?_⟩
  let q : ℚ := (x : ℚ) / y
  intro hz
  have hmem : q ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp0).mpr
    change p.eval q = 0
    rw [hp, e]
    exact hz
  have hprim : q.num.gcd (q.den : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact q.reduced
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have he : (x : ℚ) / y = (q.num : ℚ) / (q.den : ℤ) := by
    push_cast
    exact q.num_div_den.symm
  apply (not_le.mpr hlarge)
  rw [ht_eq_of_ratio hxy hprim hy hden he]
  apply le_max_of_le_right
  have hb : height q ≤ p.roots.toFinset.sup height := Finset.le_sup hmem
  rw [ht, ← natAbs_real, ← natAbs_real, Int.natAbs_natCast]
  exact_mod_cast hb

lemma grid_bound {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℚ) (a : ℚ) (S : Finset ℚ)
    (hn : ∃ u : Fin m → ℚ, MvPolynomial.eval (coords a u) F ≠ 0)
    (hz : ∀ u : Fin m → ℚ, (∀ j, u j ∈ S) → MvPolynomial.eval (coords a u) F = 0) :
    S.card ≤ F.totalDegree := by
  obtain ⟨u, hu⟩ := hn
  exact le_of_not_gt fun h => hu (grid_vanishing F a S h hz u)

end RadicalSieve
