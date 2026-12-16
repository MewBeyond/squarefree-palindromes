import Radical.Main
import PalSieve.Windows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open scoped Real ComplexConjugate

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simpa [tone_phase] using tone_unit 1 x

lemma phase_int (n : ℤ) : phase n = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm,Complex.exp_int_mul_two_pi_mul_I]

lemma phase_nat (n : ℕ) : phase n = 1 := by
  simpa only [Int.cast_natCast] using phase_int n

lemma phase_scale (n : ℕ) (x : ℝ) : phase (n * x) = phase x ^ n := by
  rw [phase,phase,Complex.ofReal_mul,Complex.ofReal_natCast, mul_left_comm,Complex.exp_nat_mul]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase,phase,← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_eq_one_iff (x : ℝ) : phase x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · rw [phase,Complex.exp_eq_one_iff]
    rintro ⟨k,hk⟩
    have h : 2 * (π : ℂ) * Complex.I ≠ 0 := by
      have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    refine ⟨k,Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_left_cancel₀ h (hk.trans (mul_comm _ _))
  · rintro ⟨k,rfl⟩
    exact phase_int k

lemma phase_mod {m i j : ℕ} (hm : 0 < m) (h : i ≡ j [MOD m]) :
    phase ((i : ℝ)/m) = phase ((j : ℝ)/m) := by
  obtain ⟨k,hk⟩ := h.dvd
  have he : (j : ℝ) / m = (i : ℝ)/m + k := by
    have he' : (j : ℝ) - i = m * (k : ℝ) := by exact_mod_cast hk
    field_simp
    linarith
  rw [he,phase_add,phase_int,mul_one]

def digitSum (b : ℕ) (x : ℝ) : ℂ := ∑ a ∈ range b, phase (a*x)

def digit (b : ℕ) (x : ℝ) : ℝ := ‖digitSum b x‖ / b

lemma digitSum_congr (b : ℕ) {x y : ℝ} (h : phase x = phase y) :
    digitSum b x = digitSum b y := by simp only [digitSum,phase_scale,h]

lemma digit_nonneg (b : ℕ) (x : ℝ) : 0 ≤ digit b x := by unfold digit; positivity

lemma digitSum_bound (b : ℕ) (x : ℝ) : ‖digitSum b x‖ ≤ b := by
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma digit_le (b : ℕ) (x : ℝ) : digit b x ≤ 1 :=
  div_le_one_of_le₀ (digitSum_bound b x) (by positivity)

/-- The index j is the ordinary place, starting at one. -/
def weight (b N j : ℕ) := b^j + b^(2*N-j)

def seg (b N L M : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range M, digit b (weight b N (L+i+1) * x)

def whole (b N : ℕ) (x : ℝ) := seg b N 0 (N-1) x

def Phi (b N : ℕ) (x : ℝ) := (b : ℝ) ^ (N-1) * whole b N x

lemma seg_nonneg (b N L M : ℕ) (x : ℝ) : 0 ≤ seg b N L M x :=
  prod_nonneg fun _ _ => digit_nonneg _ _

lemma seg_le (b N L M : ℕ) (x : ℝ) : seg b N L M x ≤ 1 :=
  prod_le_one (fun _ _ => digit_nonneg _ _) (fun _ _ => digit_le _ _)

lemma phi_nonneg (b N : ℕ) (x : ℝ) : 0 ≤ Phi b N x :=
  mul_nonneg (by positivity) (seg_nonneg _ _ _ _ _)

lemma seg_phase {x y : ℝ} (h : phase x = phase y) (b N L M : ℕ) :
    seg b N L M x = seg b N L M y := by
  apply prod_congr rfl
  intro i _
  rw [digit, digit, digitSum_congr b (show phase (weight b N (L+i+1) * x) =
    phase (weight b N (L+i+1) * y) by rw [phase_scale,h,phase_scale])]

lemma seg_split (b N L R M : ℕ) (x : ℝ) :
    seg b N L (R+M) x = seg b N L R x * seg b N (L+R) M x := by
  simp only [seg, prod_range_add, add_assoc]

lemma weight_move {L M N : ℕ} (b : ℕ) (h : L + M ≤ N) :
    weight b N (L + M) = b^L * weight b (N-L) M := by
  have h₀ : 2*N - (L+M) = L + (2*(N-L)-M) := by omega
  rw [weight, weight,h₀,pow_add,pow_add,mul_add]

lemma seg_move {L M N : ℕ} (b : ℕ) (h : L+M ≤ N) (x : ℝ) :
    seg b N L M x = seg b (N-L) 0 M ((b : ℝ)^L*x) := by
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [zero_add, add_assoc,weight_move b (by omega : L+(i+1) ≤ N)]
  push_cast
  ring_nf

lemma tail_move {b N M : ℕ} (h : M < N) (x : ℝ) :
    whole b N x = seg b N 0 M x * whole b (N-M) ((b : ℝ)^M*x) := by
  unfold whole
  conv_lhs => rw [show N-1 = M+(N-M-1) by omega,seg_split,zero_add]
  rw [seg_move b (by omega : M+(N-M-1) ≤ N)]

def piece (b N L M : ℕ) (x : ℝ) : ℂ :=
  ∏ i ∈ range M, digitSum b (weight b N (L+i+1) * x)

lemma seg_eq (b N L M : ℕ) (x : ℝ) :
    seg b N L M x = ‖piece b N L M x‖ / (b : ℝ)^M := by
  rw [piece,norm_prod,seg]
  simp only [digit,prod_div_distrib,prod_const,card_range]

lemma phi_eq {b : ℕ} (hb : 0 < b) (N : ℕ) (x : ℝ) :
    Phi b N x = ‖piece b N 0 (N-1) x‖ := by
  rw [Phi,whole,seg_eq, mul_div_cancel₀ _ (by positivity)]

lemma phi_shift {x y : ℝ} (h : phase x = phase y) (b N : ℕ) :
    Phi b N x = Phi b N y := by rw [Phi,whole,seg_phase h,Phi,whole]

lemma phi_le {b : ℕ} (hb : 1 ≤ b) (N : ℕ) (x : ℝ) :
    Phi b N x ≤ (b : ℝ)^N * whole b N x :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hb)
    (Nat.sub_le N 1)) (seg_nonneg _ _ _ _ _)

end

end PalSieve
