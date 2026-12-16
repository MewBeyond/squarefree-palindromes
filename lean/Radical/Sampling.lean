import Radical.Arcs
import Radical.Variation

namespace RadicalSieve
noncomputable section
open scoped Real
open intervalIntegral

/-- Integrating on a grid telescopes, including the one-cell case. -/
lemma telescope_grid {N : ℕ} (hn : 0 < N) {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i ∈ Finset.range N, ∫ x in grid N i..grid N (i+1), f x) = ∫ x in (0:ℝ)..1, f x := by
  rw [sum_integral_adjacent_intervals (a := grid N) (fun _ _ => hf.intervalIntegrable _ _)]
  simp [grid, hn.ne']

def localCost (N : ℕ) (c : ℕ → ℂ) (i : ℕ) : ℝ :=
  N * (∫ x in grid N i..grid N (i+1), sizeSq N c x) +
  ∫ x in grid N i..grid N (i+1), |changeSq N c x|

lemma localCost_nonneg (N : ℕ) (c : ℕ → ℂ) (i : ℕ) : 0 ≤ localCost N c i :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg (grid_mono _ _) (fun _ _ => sq_nonneg _)))
    (integral_nonneg (grid_mono _ _) (fun _ _ => abs_nonneg _))

lemma localCost_bound {N : ℕ} (hn : 0 < N) (c : ℕ → ℂ) {i : ℕ} {w : ℝ}
    (hw : w ∈ cell N i) : sizeSq N c w ≤ localCost N c i :=
  local_average (a := grid N i) (b := grid N (i+1)) (n := (N : ℝ))
    (by exact_mod_cast hn) (by rw [grid_step]; ring)
    (size_cont N c) (change_cont N c) (deriv_sq N c) ⟨hw.1.le, hw.2⟩

lemma localCost_sum {N : ℕ} (hn : 0 < N) (c : ℕ → ℂ) :
    (∑ i ∈ Finset.range N, localCost N c i) ≤ (1 + 4 * π) * N * mass N c := by
  unfold localCost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, telescope_grid hn (size_cont N c),
    telescope_grid hn (change_cont N c).abs]
  have h : (∫ w in (0:ℝ)..1, sizeSq N c w) = mass N c := wave_integral N c
  rw [h]
  linarith only [change_integral hn c]

lemma partition_sum {N : ℕ} (hn : 0 < N) {ι : Type} (s : Finset ι) (X : ι → ℝ)
    (hx : ∀ w ∈ s, X w ∈ Set.Ioc (0 : ℝ) 1) (g : ι → ℝ)
    [∀ i : ℕ, DecidablePred (fun w => X w ∈ cell N i)] :
    (∑ w ∈ s, g w) =
      ∑ i ∈ Finset.range N, ∑ w ∈ s.filter (fun w => X w ∈ cell N i), g w := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨i, hi, hcell⟩ := cover_cells hn (hx _ hw)
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [hcell]
  · intro j _ hj
    exact if_neg (fun h => hj (unique_cell hn h hcell))

/-- Gallagher sampling on the circle. The indices need not be distinct points,
as long as the local occupancy estimate counts all multiplicities. -/
theorem gallagher_sampling {N : ℕ} (hn : 0 < N) {ι : Type} (s : Finset ι)
    (X : ι → ℝ) (hx : ∀ w ∈ s, X w ∈ Set.Ioc (0 : ℝ) 1)
    {L : ℝ} (hl : 0 ≤ L)
    (hcount : ∀ a : ℝ, ∀ t : Finset ι, t ⊆ s →
      (∀ i ∈ t, OnArc a (1/(N : ℝ)) (X i)) → (t.card : ℝ) ≤ L)
    (M : ℤ) (z : ℤ → ℂ) :
    (∑ w ∈ s, ‖signal M N z (X w)‖ ^ 2) ≤ (1 + 4 * π) * N * L * energy M N z := by
  classical
  let c := coeff M z
  have eq (w : ι) : ‖signal M N z (X w)‖ ^ 2 = sizeSq N c (X w) := by
    rw [signal_norm]
    rfl
  simp_rw [eq]
  rw [partition_sum hn s X hx]
  calc
    _ ≤ ∑ i ∈ Finset.range N, L * localCost N c i := by
      apply Finset.sum_le_sum
      intro i _
      let t := s.filter fun w => X w ∈ cell N i
      have hcell : ∀ w ∈ t, X w ∈ cell N i := fun _ hw => (Finset.mem_filter.mp hw).2
      have ht := hcount (grid N i) t (Finset.filter_subset _ _)
        (fun w hw => cell_arc (hcell w hw))
      have bound := Finset.sum_le_card_nsmul t (fun w => sizeSq N c (X w))
        (localCost N c i) (fun w hw => localCost_bound hn c (hcell w hw))
      rw [nsmul_eq_mul] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right ht (localCost_nonneg N c i))
    _ ≤ L * ((1 + 4 * π) * N * mass N c) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (localCost_sum hn c) hl
    _ = _ := by unfold energy c; ring

end
end RadicalSieve
