import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! Elementary facts about square-free kernels and primitive pairs. -/

namespace RadicalSieve

/-- Product of the distinct prime factors, extended by zero at zero. -/
def rad (n : ℕ) : ℕ := if n = 0 then 0 else ∏ p ∈ n.primeFactors, p

@[simp] lemma rad_zero : rad 0 = 0 := by simp [rad]
@[simp] lemma rad_one : rad 1 = 1 := by simp [rad]
@[simp] lemma rad_two : rad 2 = 2 := by simp [rad, Nat.prime_two.primeFactors]

lemma rad_pos {n : ℕ} (hn : n ≠ 0) : 0 < rad n := by
  rw [rad, if_neg hn]
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors h).ne_zero)

lemma rad_le (n : ℕ) : rad n ≤ n := by
  by_cases h : n = 0
  · simp [h]
  rw [rad, if_neg h]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd n)

lemma rad_mono {a b : ℕ} (hd : a ∣ b) (hb : b ≠ 0) : rad a ≤ rad b := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hd
  apply Nat.le_of_dvd (rad_pos hb)
  simp only [rad, if_neg ha, if_neg hb]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hb)

lemma rad_mul_le (a b : ℕ) : rad (a * b) ≤ rad a * rad b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  apply Nat.le_of_dvd (Nat.mul_pos (rad_pos ha) (rad_pos hb))
  simp only [rad, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb),
    Nat.primeFactors_mul ha hb]
  exact ⟨_, Finset.prod_union_inter.symm⟩

lemma rad_pow (n : ℕ) {h : ℕ} (hh : h ≠ 0) : rad (n ^ h) = rad n := by
  by_cases hn : n = 0
  · simp [hn, zero_pow hh]
  simp only [rad, if_neg hn, if_neg (pow_ne_zero h hn), Nat.primeFactors_pow n hh]

lemma rad_two_pow_le (s : ℕ) : rad (2 ^ s) ≤ 2 := by
  by_cases hs : s = 0
  · simp [hs]
  rw [rad_pow _ hs, rad_two]

lemma rad_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    rad (∏ j ∈ s, f j).natAbs ≤ ∏ j ∈ s, rad (f j).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul]
    exact (rad_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Every prime divisor occurs with multiplicity at least h. -/
def Full (h b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → p ^ h ∣ b

lemma Full.rad_pow_dvd {h b : ℕ} (hfull : Full h b) (hb : b ≠ 0) : rad b ^ h ∣ b := by
  rw [rad, if_neg hb, ← Finset.prod_pow]
  suffices ∀ s : Finset ℕ, s ⊆ b.primeFactors → (∏ p ∈ s, p ^ h) ∣ b from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hs
    have hp' := hs (Finset.mem_insert_self p s)
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hs' : s ⊆ b.primeFactors := fun _ hh => hs (Finset.mem_insert_of_mem hh)
    rw [Finset.prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hfull _ hpr (Nat.dvd_of_mem_primeFactors hp'))
      (ih hs')
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact ((Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors (hs' hq))).mpr
      (fun e => hp (e ▸ hq))).pow h h

lemma primitive_abs_eq {x y u v : ℤ} (hxy : x.gcd y = 1) (huv : u.gcd v = 1)
    (h : x * v = u * y) : x.natAbs = u.natAbs ∧ y.natAbs = v.natAbs := by
  have hx : x ∣ u := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [mul_comm y, ← h]; exact dvd_mul_right _ _) hxy
  have hu : u ∣ x := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [mul_comm v, h]; exact dvd_mul_right _ _) huv
  have hy : y ∣ v := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [h]; exact dvd_mul_left _ _) (by rw [Int.gcd_comm]; exact hxy)
  have hv : v ∣ y := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [← h]; exact dvd_mul_left _ _) (by rw [Int.gcd_comm]; exact huv)
  exact ⟨Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hx) (Int.natAbs_dvd_natAbs.mpr hu),
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hy) (Int.natAbs_dvd_natAbs.mpr hv)⟩

end RadicalSieve
