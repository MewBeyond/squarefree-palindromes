import Radical.Grid

/-! A nonzero exceptional polynomial cannot delete all admissible inputs.
The witnesses below even have all denominators equal to one. -/
namespace RadicalSieve

theorem admissible_unbounded {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℚ) (hF : F ≠ 0)
    (A : ℝ) :
    ∃ (x y : ℤ) (s t : Fin m → ℤ),
      A < ht x y ∧ Int.gcd x y = 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (∀ j, Int.gcd (s j) (t j) = 1 ∧ t j ≠ 0 ∧ x * t j - y * s j ≠ 0) ∧
      MvPolynomial.eval (coords ((x : ℚ) / y) (fun j => (s j : ℚ) / t j)) F ≠ 0 := by
  classical
  obtain ⟨M, hM, good⟩ := exceptional_height hF
  obtain ⟨n, hn⟩ := exists_nat_gt (max M A)
  let x : ℤ := n
  have hx : max M A < ht x 1 := hn.trans_le (by
    have h := (le_abs_self (x : ℝ)).trans (ht_left x 1)
    simpa [x] using h)
  have hm := (le_max_left M A).trans_lt hx
  have hx0 := (ht_primitive_large (x := x) (y := 1) (by simp) (hM.trans_lt hm)).1
  have hsp := good x 1 (by simp) one_ne_zero hm
  let f : ℕ → ℤ := fun i => x + (i : ℤ) + 1
  let S : Finset ℚ := (Finset.range (F.totalDegree+1)).image fun i => (f i : ℚ)
  have hcard : F.totalDegree < S.card := by
    have inj : Function.Injective (fun i : ℕ => (f i : ℚ)) := by
      intro i j hij
      have h : f i = f j := Int.cast_injective (α := ℚ) hij
      simp [f] at h
      exact h
    unfold S
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
    omega
  have hex : ∃ u : Fin m → ℚ, (∀ j, u j ∈ S) ∧
      MvPolynomial.eval (coords ((x : ℚ) / (1 : ℤ)) u) F ≠ 0 := by
    by_contra! h
    exact (not_le.mpr hcard) (grid_bound F _ S hsp h)
  obtain ⟨u, hu, ne⟩ := hex
  choose idx _ eq using (fun j => Finset.mem_image.mp (hu j))
  refine ⟨x, 1, fun j => f (idx j), fun _ => 1, (le_max_right M A).trans_lt hx,
    by simp, hx0, one_ne_zero, ?_, ?_⟩
  · intro j
    refine ⟨by simp, one_ne_zero, ?_⟩
    dsimp only [f]
    omega
  · have he : (fun j => (f (idx j) : ℚ) / (1 : ℤ)) = u := by
      funext j
      simpa using eq j
    rw [he]
    exact ne

end RadicalSieve
