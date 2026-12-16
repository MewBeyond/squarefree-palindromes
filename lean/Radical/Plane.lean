import Radical.Rows

/-! Integer coordinates of the lattice, with Euclidean geometry after the shear. -/
namespace RadicalSieve.Plane

noncomputable section

abbrev V := ℤ × ℤ

def det (p q : V) : ℤ := p.1 * q.2 - p.2 * q.1
def scale (c : ℤ) (p : V) : V := (c * p.1, c * p.2)
def part (p : V) : V := (p.1 / (p.1.gcd p.2 : ℤ), p.2 / (p.1.gcd p.2 : ℤ))
def Y (θ D : ℝ) (p : V) := D * ((p.2 : ℝ) - θ * p.1)
def len (θ D : ℝ) (p : V) := Real.sqrt ((p.1 : ℝ)^2 + Y θ D p ^ 2)
def dot (θ D : ℝ) (p q : V) := (p.1 : ℝ) * q.1 + Y θ D p * Y θ D q

lemma det_self (p : V) : det p p = 0 := by unfold det; ring

lemma scale_part (p : V) : scale (p.1.gcd p.2) (part p) = p := by
  exact Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _))

lemma gcd_pos {p : V} (hp : p ≠ 0) : 0 < p.1.gcd p.2 := by
  rw [Int.gcd_pos_iff]
  by_contra! h
  exact hp (Prod.ext h.1 h.2)

lemma part_primitive {p : V} (hp : p ≠ 0) : (part p).1.gcd (part p).2 = 1 :=
  Int.gcd_div_gcd_div_gcd (gcd_pos hp)

lemma part_ne {p : V} (hp : p ≠ 0) : part p ≠ 0 := by
  intro h
  have e := part_primitive hp
  simp [h] at e

lemma part_size {p : V} (hp : p ≠ 0) : ht (part p).1 (part p).2 ≤ ht p.1 p.2 := by
  have e : ht p.1 p.2 = (p.1.gcd p.2 : ℝ) * ht (part p).1 (part p).2 := by
    conv_lhs => rw [← scale_part p]
    simp [ht, scale, abs_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg (p.1.gcd p.2) : (0:ℝ) ≤ _)]
  rw [e]
  exact le_mul_of_one_le_left ((abs_nonneg _).trans (ht_left _ _))
    (by exact_mod_cast (gcd_pos hp : 1 ≤ p.1.gcd p.2))

lemma det_part_zero {p q : V} (h : det (part p) (part q) = 0) : det p q = 0 := by
  calc
    det p q = det (scale (p.1.gcd p.2) (part p)) (scale (q.1.gcd q.2) (part q)) := by
      rw [scale_part, scale_part]
    _ = (p.1.gcd p.2 : ℤ) * (q.1.gcd q.2 : ℤ) * det (part p) (part q) := by
      simp only [det, scale]
      ring
    _ = 0 := by rw [h, mul_zero]

variable (θ D : ℝ)

lemma len_nonneg (p : V) : 0 ≤ len θ D p := Real.sqrt_nonneg _

lemma len_sq (p : V) : len θ D p ^ 2 = (p.1 : ℝ)^2 + Y θ D p ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma fst_le (p : V) : |(p.1 : ℝ)| ≤ len θ D p := by
  apply le_of_sq_le_sq _ (len_nonneg _ _ _)
  rw [sq_abs, len_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma snd_le (p : V) : |Y θ D p| ≤ len θ D p := by
  apply le_of_sq_le_sq _ (len_nonneg _ _ _)
  rw [sq_abs, len_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma one_le_len (hD : 1 ≤ D) {p : V} (hp : p ≠ 0) : 1 ≤ len θ D p := by
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    apply le_trans _ (snd_le _ _ p)
    simpa [Y, hx, abs_mul, abs_of_pos (show 0 < D by linarith)] using
      one_le_mul_of_one_le_of_one_le hD (one_le_abs_int hy)
  · exact (one_le_abs_int hx).trans (fst_le _ _ p)

lemma len_scale (k : ℕ) (p : V) : len θ D (scale k p) = k * len θ D p := by
  apply (sq_eq_sq₀ (len_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (len_nonneg _ _ _))).mp
  rw [mul_pow, len_sq, len_sq]
  simp only [Y, scale, Int.cast_mul, Int.cast_natCast]
  ring

lemma area (p q : V) :
    D * det p q = (p.1 : ℝ) * Y θ D q - Y θ D p * q.1 := by
  simp only [det, Y, Int.cast_mul, Int.cast_sub]
  ring

lemma lagrange (p q : V) :
    (D * det p q) ^ 2 + dot θ D p q ^ 2 = (len θ D p * len θ D q)^2 := by
  rw [area θ, mul_pow, len_sq, len_sq, dot]
  ring

lemma area_le (p q : V) : |D * det p q| ≤ len θ D p * len θ D q := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _ _ _) (len_nonneg _ _ _))
  rw [sq_abs, ← lagrange]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma dot_le (p q : V) : dot θ D p q ≤ len θ D p * len θ D q := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _ _ _) (len_nonneg _ _ _))
  rw [← lagrange]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma len_add_le (p q : V) : len θ D (p+q) ≤ len θ D p + len θ D q := by
  have h : len θ D (p+q)^2 = len θ D p^2 + len θ D q^2 + 2 * dot θ D p q := by
    simp only [len_sq, Y, dot, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _ _ _) (len_nonneg _ _ _))
  nlinarith only [h, dot_le θ D p q]

lemma bounded_coordinates (hD : 1 ≤ D) (p : V) {r : ℝ} (hp : len θ D p ≤ r) :
    p ∈ box (r + |θ| * r) := by
  have hr := (len_nonneg _ _ p).trans hp
  have hx := (fst_le _ _ p).trans hp
  have hy : |(p.2 : ℝ) - θ * p.1| ≤ r := by
    have ha := (snd_le θ D p).trans hp
    rw [Y, abs_mul, abs_of_pos (show 0 < D by linarith)] at ha
    exact (le_mul_of_one_le_left (abs_nonneg _) hD).trans ha
  apply mem_box (hx.trans (le_add_of_nonneg_right (by positivity)))
  calc
    |(p.2 : ℝ)| = |((p.2 : ℝ) - θ * p.1) + θ * p.1| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hy
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

def Short (p : V) : Prop := p ≠ 0 ∧ ∀ q : V, q ≠ 0 → len θ D p ≤ len θ D q

lemma shortest (hD : 1 ≤ D) : ∃ p, Short θ D p := by
  let w : V := (0,1)
  let r := len θ D w
  let s := (box (r + |θ| * r)).erase (0 : V)
  have hw : w ∈ s := Finset.mem_erase.mpr ⟨by simp [w], bounded_coordinates θ D hD w le_rfl⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (len θ D) ⟨w,hw⟩
  refine ⟨p, (Finset.mem_erase.mp hp).1, ?_⟩
  intro q hq
  rcases le_total (len θ D q) r with h|h
  · exact hmin _ (Finset.mem_erase.mpr ⟨hq, bounded_coordinates θ D hD q h⟩)
  · exact (hmin _ hw).trans h

lemma Short.primitive {p : V} (hp : Short θ D p) (hD : 1 ≤ D) : p.1.gcd p.2 = 1 := by
  have mini := hp.2 _ (part_ne hp.1)
  have eq := len_scale θ D (p.1.gcd p.2) (part p)
  rw [scale_part] at eq
  have hl := one_le_len θ D hD (part_ne hp.1)
  have bound : (p.1.gcd p.2 : ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < len θ D (part p))
    rw [one_mul, ← eq]
    exact mini
  exact Nat.le_antisymm (by exact_mod_cast bound) (gcd_pos hp.1)

end

end RadicalSieve.Plane
