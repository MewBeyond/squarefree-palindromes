import PalSieve.Strings

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def choices (b i : ℕ) : Finset (ℕ × ℕ) :=
  (range b ×ˢ range b).filter fun z => z.1 + z.2 = i

lemma choices_card {b i : ℕ} (hb : 2 ≤ b) :
    (choices b i).card = if i < b then i+1 else 2*b-1-i := by
  have hinj : Set.InjOn (fun z : ℕ × ℕ => z.1) ↑(choices b i) := by
    intro z hz w hw h
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hw).2
    change z.1 = w.1 at h
    exact Prod.ext h (by omega)
  have he : (choices b i).image Prod.fst = Icc (i+1-b) (min i (b-1)) := by
    ext j
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨⟨x,y⟩,hx,rfl⟩
      simp only [choices,mem_filter,mem_product,mem_range] at hx
      dsimp
      omega
    · intro hj
      refine ⟨(j,i-j),?_,rfl⟩
      simp only [choices,mem_filter,mem_product,mem_range]
      omega
  rw [← card_image_of_injOn hinj,he,Nat.card_Icc]
  split <;> omega

lemma sum_squares_shift (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ)+1)^2) = n * (n+1 : ℝ) * (2*n+1 : ℝ) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

lemma choices_energy {b : ℕ} (hb : 2 ≤ b) :
    (∑ i ∈ range (2*b-1), ((choices b i).card : ℝ)^2) =
      (b : ℝ) * (2*b^2 + 1 : ℝ) / 3 := by
  rw [show 2*b-1 = b+(b-1) by omega,sum_range_add]
  have h0 (i : ℕ) (hi : i ∈ range b) :
      ((choices b i).card : ℝ)^2 = ((i : ℝ)+1)^2 := by
    rw [choices_card hb,if_pos (mem_range.mp hi),Nat.cast_add,Nat.cast_one]
  have h1 (i : ℕ) (hi : i ∈ range (b-1)) : ((choices b (b+i)).card : ℝ)^2 =
      (((b-1-1-i : ℕ) : ℝ)+1)^2 := by
    rw [choices_card hb,if_neg (by omega : ¬b+i < b)]
    have h := mem_range.mp hi
    rw [show 2*b-1-(b+i) = (b-1-1-i)+1 by omega,Nat.cast_add,Nat.cast_one]
  rw [sum_congr rfl h0,sum_congr rfl h1,
    sum_range_reflect (fun i => ((i : ℝ)+1)^2) (b-1),sum_squares_shift,sum_squares_shift,
    Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  ring

lemma double_expansion {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    (∑ i ∈ range (2*b-1), ((choices b i).card : ℂ) * phase (i*x)) =
      digitSum b x ^ 2 := by
  let s := range b ×ˢ range b
  let f := fun z : ℕ × ℕ => z.1 + z.2
  have h (z : ℕ × ℕ) (hz : z ∈ s) : f z ∈ range (2*b-1) := by
    simp only [s,mem_product,mem_range] at hz
    rw [mem_range]; unfold f; omega
  calc
    _ = ∑ i ∈ range (2*b-1), ∑ z ∈ choices b i, phase (f z * x) := by
      apply sum_congr rfl
      intro i _
      have hh (z) (hz : z ∈ choices b i) : phase (f z * x) = phase (i*x) := by
        rw [show f z = i from (mem_filter.mp hz).2]
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
    _ = ∑ z ∈ s, phase (f z * x) :=
      sum_fiberwise_of_maps_to h (fun z => phase (f z * x))
    _ = _ := by
      simp only [s,f,sum_product,Nat.cast_add,add_mul,phase_add,digitSum,sq,sum_mul,mul_sum]
      exact sum_comm

/-- Probability weights for a digit or for the sum of two digits. -/
def law (b : ℕ) (double : Bool) (i : ℕ) : ℂ :=
  if double then (choices b i).card / (b : ℂ)^2
  else if i < b then (b : ℂ)⁻¹ else 0

def gain (b : ℕ) : ℝ := (2 * (b : ℝ)^2 + 1) / (3 * (b : ℝ)^2)

lemma gain_bounds {b : ℕ} (hb : 2 ≤ b) : 0 < gain b ∧ gain b < 1 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h : (0 : ℝ) < b := by linarith
  rw [gain,div_lt_one (by positivity)]
  exact ⟨by positivity,by nlinarith⟩

lemma range_small {b : ℕ} (hb : 2 ≤ b) :
    (range (2*b-1)).filter (· < b) = range b := by
  ext i
  simp only [mem_filter,mem_range]
  omega

lemma law_energy {b : ℕ} (hb : 2 ≤ b) (d : Bool) :
    (∑ i : Fin (2*b-1), ‖law b d i.val‖ ^ 2) =
      if d then gain b / b else 1 / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [← sum_range (fun j => ‖law b d j‖ ^ 2)]
  cases d
  · simp only [law,Bool.false_eq_true,if_false,apply_ite norm,norm_inv,Complex.norm_natCast,
      norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0), ← sum_filter, range_small hb,
      sum_const,card_range,nsmul_eq_mul]
    field_simp
  · simp only [law,if_true,norm_div,norm_pow,Complex.norm_natCast,div_pow,← sum_div]
    rw [choices_energy hb,gain]
    field_simp

lemma law_transform {b : ℕ} (hb : 2 ≤ b) (d : Bool) (x : ℝ) :
    ‖∑ i : Fin (2*b-1), law b d i.val * phase (i.val*x)‖ =
      if d then digit b x ^ 2 else digit b x := by
  rw [← sum_range (fun j => law b d j * phase (j*x))]
  cases d
  · simp only [law,Bool.false_eq_true,if_false,ite_mul,zero_mul,← sum_filter,range_small hb,
      ← mul_sum,norm_mul,norm_inv,Complex.norm_natCast]
    rw [digit,digitSum,div_eq_inv_mul]
  · simp only [law,if_true,div_mul_eq_mul_div,← sum_div]
    rw [double_expansion hb,norm_div,norm_pow,norm_pow,Complex.norm_natCast,digit,div_pow]

end

end PalSieve
