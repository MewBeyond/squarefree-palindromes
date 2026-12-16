import Radical.Base
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def upto (X : ℝ) : Finset ℕ := Icc 1 ⌊X⌋₊

def block (D : ℝ) : Finset ℕ := (upto D).filter fun d => D < 2 * (d : ℝ)

lemma mem_upto {X : ℝ} {d : ℕ} : d ∈ upto X ↔ 0 < d ∧ (d : ℝ) ≤ X := by
  rw [upto, mem_Icc]
  constructor
  · rintro ⟨hd,h⟩
    have hX := (Nat.one_le_floor_iff X).mp (hd.trans h)
    exact ⟨hd,(Nat.le_floor_iff (by linarith : 0 ≤ X)).mp h⟩
  · rintro ⟨hd,h⟩
    exact ⟨hd,Nat.le_floor h⟩

lemma mem_block {D : ℝ} {d : ℕ} :
    d ∈ block D ↔ 0 < d ∧ (d : ℝ) ≤ D ∧ D < 2 * (d : ℝ) := by
  rw [block, mem_filter, mem_upto, and_assoc]

lemma card_upto {X : ℝ} (hX : 0 ≤ X) : ((upto X).card : ℝ) ≤ X := by
  simpa [upto, Nat.card_Icc] using Nat.floor_le hX

lemma card_block {D : ℝ} (hD : 0 ≤ D) : ((block D).card : ℝ) ≤ D :=
  le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (card_upto hD)

lemma sum_budget {ι : Type*} (s : Finset ι) {f : ι → ℝ} {A B : ℝ}
    (hs : (s.card : ℝ) ≤ A) (hb : 0 ≤ B) (hf : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ≤ A * B := by
  calc
    _ ≤ ∑ _ ∈ s, B := sum_le_sum hf
    _ = (s.card : ℝ) * B := by simp
    _ ≤ _ := by gcongr

lemma sum_cover {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : κ → Finset ι)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i ∈ s, ∃ j ∈ t, i ∈ u j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, ∑ i ∈ u j, f i := by
  classical
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, if i ∈ u j then f i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hij⟩ := h i hi
      simpa only [if_pos hij] using single_le_sum
        (f := fun l => if i ∈ u l then f i else 0)
        (fun l _ => by exact ite_nonneg (hf i) le_rfl) hj
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => (mem_filter.mp hi).2) (fun i _ _ => hf i)

def tau (n : ℕ) : ℝ := n.divisors.card

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma small_prime_power {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (k : ℝ) + 1 ≤ (1 + (Real.log 2 * δ)⁻¹) * ((p : ℝ) ^ k) ^ δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let u := Real.log 2 * δ
  have hu : 0 < u := mul_pos hl hδ
  have h := Real.add_one_le_exp ((k : ℝ) * u)
  calc
    _ ≤ (1 + u⁻¹) * ((k : ℝ) * u + 1) := by
      rw [add_mul, inv_mul_eq_div, add_div, mul_div_cancel_right₀ _ hu.ne']
      nlinarith [show 0 < 1 / u by positivity, show (0 : ℝ) ≤ k by positivity]
    _ ≤ (1 + u⁻¹) * Real.exp ((k : ℝ) * u) := by gcongr
    _ = (1 + u⁻¹) * ((2 : ℝ) ^ k) ^ δ := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 ^ k), Real.log_pow]
      rw [show (k : ℝ) * u = (k : ℝ) * Real.log 2 * δ from (mul_assoc _ _ _).symm]
    _ ≤ _ := by unfold u; gcongr

/-- Uniform subpower divisor bound, with one constant for the small primes. -/
theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → tau n ≤ K * (n : ℝ) ^ δ := by
  let T := ⌈(2 : ℝ) ^ δ⁻¹⌉₊
  let A := 1 + (Real.log 2 * δ)⁻¹
  have hA : 1 ≤ A := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    exact le_add_of_nonneg_right (by positivity)
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨A ^ T, by positivity, ?_⟩
  intro n hn
  let f (p : ℕ) := (p : ℝ) ^ n.factorization p
  have hf (p) : 0 ≤ f p := by unfold f; positivity
  have prod_eq : ∏ p ∈ n.primeFactors, f p ^ δ = (n : ℝ) ^ δ := by
    rw [Real.finset_prod_rpow _ _ (fun p _ => hf p)]
    have hp := Nat.factorization_prod_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hp
    congr 1
    unfold f
    exact_mod_cast hp
  rw [tau, Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < T then A else 1) * f p ^ δ := by
      apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro p hp
      rw [Nat.cast_add, Nat.cast_one]
      split
      · exact small_prime_power hδ (Nat.prime_of_mem_primeFactors hp).two_le _
      next h =>
        have ht : (2 : ℝ) ^ δ⁻¹ ≤ p :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
        have h2 := (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hδ).mp ht
        rw [one_mul]
        unfold f
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm, Real.rpow_mul_natCast
          (Nat.cast_nonneg _)]
        exact le_trans (show (n.factorization p : ℝ) + 1 ≤ 2 ^ n.factorization p by
          exact_mod_cast (Nat.lt_two_pow_self (n := n.factorization p)))
          (pow_le_pow_left₀ (by norm_num) h2 _)
    _ = A ^ (n.primeFactors.filter (· < T)).card * (n : ℝ) ^ δ := by
      rw [prod_mul_distrib, prod_eq, ← prod_filter, prod_const]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ hA
      exact le_trans (card_le_card (t := range T)
        (fun _ h => mem_range.mpr (mem_filter.mp h).2)) (card_range T).le

end

end PalSieve
