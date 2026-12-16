import Radical.Grid
import Radical.Magnitude

namespace RadicalSieve

/-- A bounded integer box, used also for bounded families of lattice points. -/
noncomputable def box (B : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌈B⌉) ⌈B⌉ ×ˢ Finset.Icc (-⌈B⌉) ⌈B⌉

lemma mem_box {x y : ℤ} {B : ℝ} (hx : |(x : ℝ)| ≤ B) (hy : |(y : ℝ)| ≤ B) :
    (x,y) ∈ box B := by
  have bound (z : ℤ) (hz : |(z : ℝ)| ≤ B) : z ∈ Finset.Icc (-⌈B⌉) ⌈B⌉ := by
    rw [Finset.mem_Icc, ← abs_le]
    exact_mod_cast hz.trans (Int.le_ceil B)
  exact Finset.mem_product.mpr ⟨bound _ hx, bound _ hy⟩

/-- Distinct indices describe distinct rational projective directions. -/
def Separate {ι : Type} (s : Finset ι) (a b : ι → ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, a i * b j = a j * b i → i = j

lemma Separate.card_box {ι : Type} {s : Finset ι} {a b : ι → ℤ} {B : ℝ}
    (sep : Separate s a b) (hb : ∀ i ∈ s, ht (a i) (b i) ≤ B) :
    s.card ≤ (box B).card := by
  apply Finset.card_le_card_of_injOn fun i => (a i, b i)
  · intro i hi
    exact mem_box ((ht_left _ _).trans (hb i hi)) ((ht_right _ _).trans (hb i hi))
  · intro i hi j hj he
    obtain ⟨h, h'⟩ := Prod.mk.inj he
    apply sep i hi j hj
    rw [h, h']

lemma Separate.finite_targets {ι : Type} {s : Finset ι} {a b : ι → ℤ}
    (sep : Separate s a b) :
    s.card ≤ ((s.filter fun i => a i ≠ 0).image (fun i => (-(b i) : ℚ) / a i)).card + 1 := by
  classical
  have he : Set.InjOn (fun i => (-(b i) : ℚ) / a i)
      ↑(s.filter fun i => a i ≠ 0) := by
    intro i hi j hj h
    obtain ⟨hi', ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hc⟩ := Finset.mem_filter.mp hj
    have hz := (div_eq_div_iff (by exact_mod_cast ha : (a i : ℚ) ≠ 0)
      (by exact_mod_cast hc : (a j : ℚ) ≠ 0)).mp h
    apply sep i hi' j hj'
    simp only [neg_mul, neg_inj] at hz
    rw [mul_comm, mul_comm (a j)]
    exact_mod_cast hz.symm
  have hinf : (s.filter fun i => a i = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', h0⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', h1⟩ := Finset.mem_filter.mp hj
    exact sep i hi' j hj' (by simp [h0, h1])
  rw [Finset.card_image_of_injOn he]
  have hh := s.filter_card_add_filter_neg_card_eq_card (fun i => a i = 0)
  exact (hh.symm.trans (Nat.add_comm _ _)).le.trans (Nat.add_le_add_left hinf _)

structure GoodRow (x y : ℤ) (P R : ℝ) (a b : ℤ) : Prop where
  primitive : Int.gcd a b = 1
  size : ht a b ≤ P
  nonzero : x*a + y*b ≠ 0
  small : (rad (x*a + y*b).natAbs : ℝ) ≤ R

/-- One choice of the exceptional polynomial controls all tuples at once. -/
lemma moving_target_rows (hV : TruncatedVojtaMovingTargets) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (a b : ι → ℤ)
      (x y : ℤ) (W P R : ℝ), 1 ≤ W → 1 ≤ P → 1 ≤ R →
      x.gcd y = 1 → ht x y ≤ W ^ 2 → P ≤ W ^ 2 →
      P * R * W ^ l ≤ ht x y → Separate s a b →
      (∀ i ∈ s, GoodRow x y P R (a i) (b i)) → s.card ≤ K := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (20 + 20 / l)
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith [show (0 : ℝ) < 20/l by positivity]
    exact_mod_cast this
  obtain ⟨C, F, hF, hineq⟩ := hV m hm4
  obtain ⟨M, hM, good⟩ := exceptional_height hF
  let W₀ := max 1 (max (Real.exp (C/13)) (M ^ l⁻¹))
  refine ⟨max (box (W₀ ^ 2)).card (F.totalDegree + 1), ?_⟩
  intro ι s a b x y W P R hw hp hr hxy hH hP hlow sep rows
  by_cases hsmall : W ≤ W₀
  · apply le_max_of_le_left
    apply sep.card_box
    intro i hi
    exact (rows i hi).size.trans (hP.trans (pow_le_pow_left₀ (by linarith) hsmall 2))
  apply le_max_of_le_right
  obtain ⟨hw1, hc, hmW⟩ := (show 1 < W ∧ Real.exp (C/13) < W ∧ M ^ l⁻¹ < W from by
    simpa only [W₀, max_lt_iff] using lt_of_not_ge hsmall)
  have large : M < ht x y := by
    have h := Real.rpow_lt_rpow (by positivity : 0 ≤ M ^ l⁻¹) hmW hl
    rw [Real.rpow_inv_rpow (by linarith) hl.ne'] at h
    have h' : 1 ≤ P * R := one_le_mul_of_one_le_of_one_le hp hr
    exact h.trans_le ((le_mul_of_one_le_left (by positivity) h').trans hlow)
  obtain ⟨hx, hy⟩ := ht_primitive_large hxy (hM.trans_lt large)
  apply sep.finite_targets.trans
  apply Nat.add_le_add_right
  apply grid_bound F ((x : ℚ)/y) _ (good x y hxy hy large)
  intro u hu
  have chooseRow : ∀ j, ∃ i, i ∈ s ∧ a i ≠ 0 ∧ (-(b i) : ℚ) / a i = u j := by
    intro j
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (hu j)
    exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, he⟩
  choose idx hi hn hu' using chooseRow
  let t : Fin m → ℤ := fun j => a (idx j)
  let v : Fin m → ℤ := fun j => -b (idx j)
  have det (j) : x * t j - y * v j = x * a (idx j) + y * b (idx j) := by
    simp [v, t]
  have nz (j) : x * t j - y * v j ≠ 0 := by
    rw [det]
    exact (rows _ (hi j)).nonzero
  have small (j) : (rad (x * t j - y * v j).natAbs : ℝ) ≤ R := by
    rw [det]
    exact (rows _ (hi j)).small
  have ht' (j) : ht (v j) (t j) ≤ P := by
    simpa [v, t, ht, max_comm] using (rows _ (hi j)).size
  have huv : (fun j => (v j : ℚ) / t j) = u := by
    funext j
    simpa [v, t] using hu' j
  by_contra hz
  have hv := hineq x y v t hxy hx hy (fun j => ⟨by
    simpa only [v, t, Int.neg_gcd, Int.gcd_comm (b (idx j))] using (rows _ (hi j)).primitive,
    hn j, nz j⟩) (by rw [huv]; exact hz)
  exact moving_contradiction hl hm hw1 hc hp hr hlow hH hP
    (hv.trans (add_le_add_right (add_le_add (product_log_bound hx hy hr _ nz small)
      (mul_le_mul_of_nonneg_left (height_log_bound v t hn ht') (by positivity : 0 ≤ 1 + 1 / (m : ℝ)))) C))

end RadicalSieve
