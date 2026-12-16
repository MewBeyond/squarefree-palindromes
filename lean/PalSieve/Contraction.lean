import PalSieve.Digits

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma phase_interior {x : ℝ} (hx : 0 < x) (hx' : x < 1) : phase x ≠ 1 := by
  intro he
  obtain ⟨k,rfl⟩ := (phase_eq_one_iff _).mp he
  have h : (0 : ℤ) < k := by exact_mod_cast hx
  have h' : k < (1 : ℤ) := by exact_mod_cast hx'
  omega

lemma pair_contraction {x : ℝ} (h : phase x ≠ 1) : ‖1 + phase x‖ < 2 := by
  have hp : 0 < ‖(1:ℂ) - phase x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have h₁ : ‖(1:ℂ)+phase x‖^2 + ‖(1:ℂ)-phase x‖^2 = 4 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
      Complex.normSq_one,Complex.normSq_eq_norm_sq (phase x),phase_norm]
    ring
  nlinarith

lemma digit_strict {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (h : phase x ≠ 1) :
    digit b x < 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [digit,div_lt_one hb',digitSum]
  let f := fun i : ℕ => phase (i*x)
  have he : ∑ i ∈ range b, f i = (1+phase x) + ∑ i ∈ range (b-2), f (2+i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hb, sum_range_add]
    simp [f,sum_range_succ,phase_zero]
  rw [he]
  have ht := (norm_sum_le (range (b-2)) (fun i => f (2+i)))
  simp only [f,phase_norm,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub hb,
    Nat.cast_ofNat] at ht
  apply (norm_add_le _ _).trans_lt
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (pair_contraction h) ht) (by linarith)

lemma digit_continuous (b : ℕ) : Continuous (digit b) := by
  unfold digit digitSum phase
  fun_prop

def Near (d x : ℝ) := ∃ k : ℤ, |x-k| < d

lemma digit_contraction {b : ℕ} (hb : 2 ≤ b) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x : ℝ, ¬Near d x → digit b x ≤ ρ := by
  have hs : (Set.Icc d (1-d)).Nonempty := ⟨d,le_refl _,by linarith⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn hs (digit_continuous b).continuousOn
  have h := digit_strict hb
    (phase_interior (hd.trans_le hu.1) (hu.2.trans_lt (by linarith)))
  refine ⟨(digit b u+1)/2,by linarith [digit_nonneg b u],by linarith,?_⟩
  intro x hn
  have hf := Int.fract_add_floor x
  have h₁ := Int.fract_nonneg x
  have h₂ := Int.fract_lt_one x
  have hu' : Int.fract x ∈ Set.Icc d (1-d) := by
    constructor
    · by_contra! hl
      exact hn ⟨⌊x⌋,by rw [show x-(⌊x⌋:ℝ) = Int.fract x by linarith,abs_of_nonneg h₁];exact hl⟩
    · by_contra! hl
      exact hn ⟨⌊x⌋+1,by rw [abs_lt];push_cast;constructor <;> linarith⟩
  have he : phase x = phase (Int.fract x) := by
    calc
      _ = phase (Int.fract x + ⌊x⌋) := congrArg phase hf.symm
      _ = _ := by rw [phase_add,phase_int,mul_one]
  have he' : digit b x = digit b (Int.fract x) := by rw [digit,digit,digitSum_congr _ he]
  rw [he']
  exact (hmax hu').trans (by linarith)

def radius (b : ℕ) := 1 / (2 * (b : ℝ) * (b+1))

lemma radius_bounds {b : ℕ} (hb : 2 ≤ b) : 0 < radius b ∧ radius b ≤ 1/2 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  constructor
  · unfold radius; positivity
  · apply one_div_le_one_div_of_le (by norm_num)
    nlinarith

lemma near_difference {b : ℕ} (hb : 2 ≤ b) {x y : ℝ}
    (hx : Near (radius b) x) (hy : Near (radius b) y) :
    Near (1 / (2 * (b:ℝ))) (b*y-x) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨b*k-j,?_⟩
  push_cast
  rw [show (b:ℝ)*y-x-((b:ℝ)*k-j) = b*(y-k)-(x-j) by ring]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul,abs_of_pos hb0]
  exact (add_lt_add (mul_lt_mul_of_pos_left hk hb0) hj).trans_eq (by unfold radius;field_simp)

lemma near_chain {b : ℕ} (hb : 2 ≤ b) {x : ℝ} {k : ℕ}
    (h : ∀ i ≤ k, Near (1 / (2 * (b:ℝ))) ((b:ℝ)^i * x)) :
    ∃ a : ℤ, (b : ℝ)^k * |x-a| < 1 / (2 * (b:ℝ)) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hhalf := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (by linarith : 2 ≤ 2 * (b:ℝ))
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := h 0 le_rfl
    exact ⟨a,by simpa using ha⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨c,hc⟩ := h (k+1) le_rfl
    have hhalf' : (b : ℝ)^(k+1) * |x-a| < 1/2 := by
      rw [pow_succ',mul_assoc]
      exact (mul_lt_mul_of_pos_left ha hb0).trans_eq (by field_simp)
    have he : |(b : ℝ)^(k+1)*x - (b : ℝ)^(k+1)*a| < 1/2 := by
      rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (b:ℝ)^(k+1))]
      exact hhalf'
    have hca : c = (b:ℤ)^(k+1)*a := by
      by_contra hn
      have hge := one_le_abs_int (sub_ne_zero.mpr hn)
      push_cast at hge
      rw [abs_lt] at he hc
      rw [le_abs] at hge
      rcases hge with hge|hge <;> linarith
    refine ⟨a,?_⟩
    rw [hca] at hc
    push_cast at hc
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (b:ℝ)^(k+1))] at hc
    exact hc

end

end PalSieve
