import PalSieve.Euler
import PalSieve.Population
import PalSieve.Tail

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma inverse_square_step {a : ℝ} (ha : 0 < a) :
    1 / (a+1)^2 ≤ 1 / a - 1 / (a+1) := by
  field_simp
  linarith

lemma inverse_tail {f : ℕ → ℝ} (hs : Summable f)
    (hf : ∀ n, |f n| ≤ 1 / (n : ℝ)^2) {k : ℕ} (hk : 0 < k) :
    |(∑' n, f n) - ∑ n ∈ range (k+1), f n| ≤ 1 / (k : ℝ) := by
  rw [← hs.sum_add_tsum_nat_add (k+1), add_sub_cancel_left, ← Real.norm_eq_abs]
  have ht := ((summable_nat_add_iff (k+1)).mpr hs).norm
  apply (norm_tsum_le_tsum_norm ht).trans
  apply ht.tsum_le_of_sum_range_le
  intro n
  have h : (∑ i ∈ range n, ‖f (i+(k+1))‖) ≤ 1 / (k : ℝ) - 1 / ((n : ℝ)+k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, Real.norm_eq_abs]
      have ht' := (hf (n+(k+1))).trans
        (show 1 / (((n+(k+1) : ℕ) : ℝ))^2 ≤
          1 / ((n : ℝ)+k) - 1 / ((n : ℝ)+k+1) from by
            simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
              inverse_square_step (by positivity : 0 < (n : ℝ)+k))
      rw [show (n : ℝ)+1+k = (n : ℝ)+k+1 by ring]
      linarith only [ht', ih]
  exact h.trans (sub_le_self _ (by positivity))

lemma omit_truncate {m : ℕ} {U : ℝ} (hm : m ≠ 0) :
    (∑ n ∈ range (⌊U⌋₊+1), omitPrimes m.primeFactors n) =
    ∑ d ∈ cut m U, mterm d := by
  rw [cut,units,sum_filter]
  simp_rw [← omit_restrict hm]
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
  · intro n hn hn'
    have hn0 : n = 0 := by
      rw [upto,mem_Icc] at hn'
      rw [mem_range] at hn
      omega
    rw [hn0,omit_restrict hm]
    simp [mterm]

theorem euler_truncation {q m : ℕ} {U : ℝ} (hu : 1 ≤ U)
    (hq : 0 < q) (hm : 0 < m) (hg : q.Coprime m) :
    |6 * S m * S q / Real.pi ^ 2 - ∑ n ∈ cut (q*m) U, mterm n| ≤ 2 / U := by
  have hk : 0 < ⌊U⌋₊ := Nat.floor_pos.mpr hu
  rw [← euler_value hq.ne' hm.ne' hg,← omit_truncate (Nat.mul_pos hq hm).ne']
  apply (inverse_tail (omit_sum _) (omit_abs _) hk).trans
  rw [div_le_div_iff₀ (by positivity) (by linarith : 0 < U)]
  have hk1 : (1 : ℝ) ≤ ⌊U⌋₊ := by exact_mod_cast hk
  linarith [Nat.lt_floor_add_one U]

def bias (b y q a : ℕ) : ℝ :=
  |squarefreeCount b y q a -
    6 * S (mb b) * S q / (Real.pi ^ 2 * q) * pop b y|

def distribution (b : ℕ) (x Q : ℝ) : ℝ :=
  ∑ q ∈ cut (mb b) Q, maxUnit x q (fun a y => bias b y q a)

lemma error_sum (b y q a : ℕ) (s : Finset ℕ) :
    |(∑ d ∈ s, mu d * sqIn b y q a d) - pop b y / q * ∑ d ∈ s, mterm d|
      ≤ ∑ d ∈ s, termError b y q a d := by
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  have h : mu d * sqIn b y q a d - pop b y / q * mterm d =
      mu d * (sqIn b y q a d - pop b y / ((q : ℝ) * d^2)) := by
    simp only [mterm,div_eq_mul_inv,mul_inv_rev]; ring
  rw [h,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mu_abs d)

lemma main_term_tail {b y q : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (hx : 1 ≤ x) (hy : (y : ℝ) ≤ x) (hq : 0 < q) (hg : q.Coprime (mb b)) :
    |pop b y / q * (∑ d ∈ cut (q*mb b) (Real.sqrt x), mterm d) -
      6 * S (mb b) * S q / (Real.pi ^ 2 * q) * pop b y| ≤ 8 * b / (q : ℝ) := by
  have hx' := zero_lt_one.trans_le hx
  have hh := euler_truncation (root_between hx).1 hq (mb_pos hb) hg
  have he : 6 * S (mb b) * S q / (Real.pi ^ 2 * q) * pop b y =
      pop b y / q * (6 * S (mb b) * S q / Real.pi ^ 2) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [he,← mul_sub,abs_mul,abs_of_nonneg
    (div_nonneg (pop_nonneg b y) (Nat.cast_nonneg q)), abs_sub_comm]
  calc
    _ ≤ 4 * b * Real.sqrt x / (q : ℝ) * (2 / Real.sqrt x) := by
      have := pop_nonneg b y
      gcongr
      exact population hb hx hy
    _ = _ := by field_simp; ring

lemma bias_bound {b y a q : ℕ} {x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hy : (y : ℝ) ≤ x) (hq : 0 < q) (hg : q.Coprime (mb b)) (ha : a.Coprime q) :
    bias b y q a ≤ (∑ d ∈ cut (q * mb b) (Real.sqrt x), termError b y q a d)
      + 8 * b / (q : ℝ) := by
  rw [bias,squarefree_expand hy ha]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (error_sum _ _ _ _ _) (main_term_tail hb hx hy hq hg))

end

end PalSieve
