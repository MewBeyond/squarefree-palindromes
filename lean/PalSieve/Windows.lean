import PalSieve.Basics

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def depth (b : ℕ) (x : ℝ) := Nat.log b ⌊x⌋₊

def levels (b : ℕ) (x : ℝ) := range (depth b x + 1)

def logs (x : ℝ) := 1 + Real.log x

lemma logs_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logs x :=
  le_add_of_nonneg_right (Real.log_nonneg hx)

lemma logs_pos {x : ℝ} (hx : 1 ≤ x) : 0 < logs x := zero_lt_one.trans_le (logs_one hx)

lemma logs_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logs x ≤ logs y :=
  add_le_add_left (Real.log_le_log hx h) _

lemma depth_low (b : ℕ) {x : ℝ} (hx : 1 ≤ x) : (b : ℝ) ^ depth b x ≤ x := by
  have h := Nat.pow_log_le_self b (show ⌊x⌋₊ ≠ 0 from
    Nat.ne_of_gt ((Nat.one_le_floor_iff x).mpr hx))
  exact (show (b : ℝ) ^ depth b x ≤ ⌊x⌋₊ by exact_mod_cast h).trans
    (Nat.floor_le (by linarith))

lemma depth_high {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    x < (b : ℝ) ^ depth b x * b := by
  have h := Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self hb ⌊x⌋₊)
  simpa only [depth, Nat.cast_pow, pow_succ, Nat.cast_mul] using h

lemma depth_mono (b : ℕ) {x y : ℝ} (h : x ≤ y) : depth b x ≤ depth b y :=
  Nat.log_mono_right (Nat.floor_mono h)

lemma depth_bound {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) :
    (depth b x : ℝ) * Real.log b ≤ Real.log x := by
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  simpa using Real.log_le_log (by positivity) (depth_low b hx)

lemma log_two_lower : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma card_levels {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) :
    ((levels b x).card : ℝ) ≤ 2 * logs x := by
  have hb' := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ b by exact_mod_cast hb)
  simp only [levels, card_range, Nat.cast_add, Nat.cast_one, logs]
  nlinarith [depth_bound hb hx, log_two_lower, Nat.cast_nonneg (α := ℝ) (depth b x)]

lemma logs_power {δ : ℝ} (hd : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    logs x ≤ (1 + δ⁻¹) * x ^ δ := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [add_mul, inv_mul_eq_div, add_div, mul_div_cancel_right₀ _ hd.ne']
  unfold logs
  nlinarith [Real.log_nonneg hx, show 0 < 1 / δ by positivity]

def width (x : ℝ) (i : ℕ) := x / 2 ^ i

lemma width_le {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : width x i ≤ x :=
  div_le_self hx (one_le_pow₀ (by norm_num))

lemma one_le_width {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i ∈ levels 2 x) :
    1 ≤ width x i := by
  rw [width, le_div_iff₀ (by positivity),one_mul]
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := depth_low 2 hx
  push_cast at h
  exact (pow_le_pow_right₀ (by norm_num) hi').trans h

lemma dyadic_cover {x : ℝ} {n : ℕ} (hn : n ∈ upto x) :
    ∃ i ∈ levels 2 x, n ∈ block (width x i) := by
  obtain ⟨hn,hx⟩ := mem_upto.mp hn
  have hn' : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 := hn'.trans_le hx
  let i := depth 2 (x / n)
  have hi : i ≤ depth 2 x := depth_mono _ (div_le_self hx0.le hn1)
  have h := depth_low 2 ((one_le_div hn').mpr hx)
  have h' := depth_high (by decide : 2 ≤ 2) (x / n)
  push_cast at h h'
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi), mem_block.mpr ⟨hn,?_,?_⟩⟩
  · rw [width, le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hn').mp h
  · rw [width, div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hn').mp h').trans_eq (by unfold i; ring)

lemma sum_dyadic {x : ℝ} {f : ℕ → ℝ} {K : ℝ} (hx : 1 ≤ x)
    (hf : ∀ i, 0 ≤ f i) (hk : 0 ≤ K)
    (h : ∀ D : ℝ, 1 ≤ D → D ≤ x → (∑ n ∈ block D, f n) ≤ K) :
    (∑ n ∈ upto x, f n) ≤ 2 * logs x * K :=
  (sum_cover (upto x) (levels 2 x) (fun i => block (width x i)) hf
    (fun _ hn => dyadic_cover hn)).trans
    (sum_budget _ (card_levels (le_refl 2) hx) hk
      (fun i hi => h _ (one_le_width hx hi) (width_le (by linarith) i)))

end

end PalSieve
