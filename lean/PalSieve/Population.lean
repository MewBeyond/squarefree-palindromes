import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def pairLengths (b y k : ℕ) := (pals b y).filter fun n => Nat.log b n / 2 = k

lemma pair_card {b : ℕ} (hb : 2 ≤ b) (y k : ℕ) :
    (pairLengths b y k).card ≤ 2 * b ^ (k+1) := by
  let f (n : ℕ) := (Nat.log b n % 2,n % b ^ (k+1))
  have h : (pairLengths b y k).card ≤ (range 2 ×ˢ range (b ^ (k+1))).card := by
    apply card_le_card_of_injOn f
    · intro n _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
        mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) _))⟩
    · intro n hn m hm he
      obtain ⟨hn,hl⟩ := mem_filter.mp hn
      obtain ⟨hm,hl'⟩ := mem_filter.mp hm
      obtain ⟨hmod,hdig⟩ := Prod.mk.inj he
      have hlog : Nat.log b m = Nat.log b n := by omega
      exact overlap_unique hb (mem_pals.mp hn).2.2.1 (mem_pals.mp hm).2.2.1
        rfl hlog hdig (by omega)
  simpa using h

lemma pair_cover {b y n : ℕ} {x : ℝ} (hb : 2 ≤ b) (hy : (y : ℝ) ≤ x)
    (hn : n ∈ pals b y) : ∃ k ∈ levels b (Real.sqrt x), n ∈ pairLengths b y k := by
  obtain ⟨hn0,hny,_⟩ := mem_pals.mp hn
  let k := Nat.log b n / 2
  have hh : (b ^ k) ^ 2 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ 2)).trans
      (Nat.pow_log_le_self b hn0.ne')
  have h : ((b ^ k : ℕ) : ℝ) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast hh.trans hny :
      ((b ^ k : ℕ) : ℝ)^2 ≤ y) hy)
  exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hb (Nat.le_floor h))),
    mem_filter.mpr ⟨hn,rfl⟩⟩

lemma pair_geometric {b : ℕ} (hb : 2 ≤ b) (J : ℕ) :
    (∑ k ∈ range (J+1), 2 * (b : ℝ) ^ (k+1)) ≤ 4 * b * (b : ℝ)^J := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  induction J with
  | zero => simp; linarith
  | succ J ih =>
    rw [sum_range_succ,pow_succ _ (J+1),pow_succ _ J]
    have h : 4 * (b : ℝ) ≤ 2 * b * b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (b : ℝ)^J)]

lemma population {b y : ℕ} {x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hy : (y : ℝ) ≤ x) :
    pop b y ≤ 4 * b * Real.sqrt x := by
  have hh : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  calc
    _ = ∑ _ ∈ pals b y, (1 : ℝ) := by simp [pop]
    _ ≤ _ := sum_cover (pals b y) (levels b (Real.sqrt x)) (pairLengths b y)
      (fun _ => zero_le_one) (fun _ hn => pair_cover hb hy hn)
    _ ≤ ∑ k ∈ levels b (Real.sqrt x), 2 * (b : ℝ) ^ (k+1) := by
      refine sum_le_sum fun k _ => ?_
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast pair_card hb y k
    _ ≤ _ := (pair_geometric hb _).trans
      (mul_le_mul_of_nonneg_left (depth_low b hh) (by positivity))

end

end PalSieve
