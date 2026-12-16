import PalSieve.Means

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- A Fourier polynomial supported on arbitrary distinct nonnegative indices. -/
def fourier {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ i, a i * phase (n i * x)

def shifted {ι : Type} (n : ι → ℕ) (a : ι → ℂ) (β : ℝ) (z : ℤ) : ℂ :=
  Function.extend n (fun i => a i * phase (n i * β)) (fun _ => 0) z.toNat

section
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {T : ℕ}

lemma shifted_zero (a : ι → ℂ) (β : ℝ) {j : ℕ} (h : j ∉ n '' ↑(univ : Finset ι)) :
    shifted n a β (-1 + (j+1 : ℕ)) = 0 := by
  simp only [shifted,Nat.cast_add,Nat.cast_one,add_comm (j : ℤ),← add_assoc,
    neg_add_cancel,zero_add,Int.toNat_natCast]
  exact Function.extend_apply' _ _ _ (by simpa using h)

omit [Fintype ι] in
lemma shifted_at (hn : Function.Injective n) (a : ι → ℂ) (β : ℝ) (i : ι) :
    shifted n a β (-1 + (n i+1 : ℕ)) = a i * phase (n i * β) := by
  simp only [shifted,Nat.cast_add,Nat.cast_one,add_comm (n i : ℤ),← add_assoc,
    neg_add_cancel,zero_add,Int.toNat_natCast,hn.extend_apply]

lemma shifted_signal (hn : Function.Injective n) (ht : ∀ i, n i < T) (a : ι → ℂ)
    (β x : ℝ) : fourier n a (x+β) = signal (-1) T (shifted n a β) x := by
  rw [fourier,signal]
  apply sum_of_injOn n hn.injOn (fun i _ => mem_range.mpr (ht i))
  · intro j _ hj
    rw [shifted_zero _ _ hj,zero_mul]
  · intro i _
    rw [shifted_at hn,mul_add,phase_add]
    push_cast
    rw [show (-1:ℝ) + (n i + 1) = (n i : ℝ) by ring]
    ring

lemma shifted_energy (hn : Function.Injective n) (ht : ∀ i, n i < T) (a : ι → ℂ)
    (β : ℝ) : energy (-1) T (shifted n a β) = ∑ i, ‖a i‖ ^ 2 := by
  rw [energy,mass]
  symm
  apply sum_of_injOn n hn.injOn (fun i _ => mem_range.mpr (ht i))
  · intro j _ hj
    rw [coeff,shifted_zero _ _ hj,norm_zero]; norm_num
  · intro i _
    rw [coeff,shifted_at hn,norm_mul,phase_norm,mul_one]

end

lemma fiber_card {b m : ℕ} {C R : ℝ} (hm : 0 < m) :
    (((unitPairs b C R).filter (fun p => modulus p = m)).card : ℝ) ≤ tau m := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    have he := (mem_filter.mp hp).2
    apply Nat.mem_divisors.mpr
    exact ⟨he ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _,hm.ne'⟩
  · intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have h₀ := (mem_pairs.mp (unit_subset b C R h₁)).1.1
    have hh := h₂.trans (mem_filter.mp hq).2.symm
    rw [modulus,modulus,← he] at hh
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_right (pow_pos h₀ _) hh)

lemma joint_spectrum {ι : Type} [Fintype ι] {n : ι → ℕ} {T : ℕ}
    (hn : Function.Injective n) (ht : ∀ i, n i < T) (a : ι → ℂ) (b : ℕ) (C R β : ℝ) :
    joint b C R β (fun x => ‖fourier n a x‖^2) =
      ∑ p ∈ unitPairs b C R, modulusSum (-1) T (shifted n a β) (modulus p) := by
  simp only [joint,mean,modulusSum,shifted_signal hn ht]

lemma joint_fibers {B C R : ℝ} (hw : R * C^2 ≤ B) (hb : 2 ≤ B) (b : ℕ)
    {A : ℝ} (hA : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ B → tau m ≤ A)
    {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    (∑ p ∈ unitPairs b C R, f (modulus p)) ≤
      A * ∑ m ∈ denominators B (R*C), f m := by
  have hb' : 0 ≤ B := by linarith
  have h (p) (hp : p ∈ unitPairs b C R) : modulus p ∈ denominators B (R*C) := by
    have h₁ := unit_subset b C R hp
    exact (mem_denominators hb').mpr
      ⟨⟨modulus_pos h₁,(modulus_le h₁).trans hw⟩,rad_modulus_le h₁⟩
  rw [← sum_fiberwise_of_maps_to h, mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨⟨h₁,h₂⟩,_⟩ := (mem_denominators hb').mp hm
  exact sum_budget _ ((fiber_card h₁).trans (hA m h₁ h₂)) (hf m)
    fun p hp => ((congrArg f (mem_filter.mp hp).2)).le

/-- Statement of the sieve. Its proof from the affine input is part of the build. -/
def RadicalEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ B R : ℝ, 2 ≤ B → 1 ≤ R →
    ∀ (M : ℤ) (N : ℕ), 0 < N → ∀ z : ℤ → ℂ,
      (∑ m ∈ denominators B R, modulusSum M N z m) ≤
        K * (N + B ^ (1+ε) * R) * energy M N z

theorem sieve_input (hV : TruncatedVojtaMovingTargets) : RadicalEstimate :=
  radical_large_sieve hV

lemma sieve_loss {W S Y δ : ℝ} (hw : 1 ≤ W) (hs : 1 ≤ S) (hy : 1 ≤ Y)
    (h : W ≤ Y^2) (hd : 0 < δ) (N : ℕ) :
    (2*W) ^ (δ/4) * (N + (2*W) ^ (1+δ/4) * S) ≤
      2 * (2:ℝ)^(δ/2) * Y ^ δ * (N + W*S) := by
  have hw0 := zero_lt_one.trans_le hw
  have hy0 := zero_lt_one.trans_le hy
  have hs0 := zero_lt_one.trans_le hs
  let F := (2*W)^(δ/4)
  have hf : 1 ≤ F := Real.one_le_rpow (by linarith) (by positivity)
  have hf0 := zero_lt_one.trans_le hf
  have hh : F^2 ≤ (2:ℝ)^(δ/2) * Y^δ := by
    unfold F
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*W)]
    push_cast
    rw [show δ/4*2 = δ/2 by ring,Real.mul_rpow (by norm_num) hw0.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.rpow_le_rpow hw0.le h (by positivity : 0 ≤ δ/2)).trans_eq
    rw [← Real.rpow_natCast_mul hy0.le]
    push_cast; ring_nf
  rw [Real.rpow_add (by positivity : 0 < 2*W),Real.rpow_one]
  calc
    _ ≤ F * (2*F * N + 2*W*F*S) := by
      apply mul_le_mul_of_nonneg_left _ hf0.le
      exact add_le_add (le_mul_of_one_le_left (by positivity) (by linarith)) le_rfl
    _ = 2 * F^2 * (N+W*S) := by ring
    _ ≤ _ := by rw [mul_assoc 2 ((2:ℝ)^(δ/2))]; gcongr

theorem joint_sieve (hA : RadicalEstimate) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℕ) (C R Y β : ℝ), 1 ≤ C → 1 ≤ R → R*C ≤ Y →
      ∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℂ) (T : ℕ),
      0 < T → Function.Injective n → (∀ i, n i < T) →
      joint b C R β (fun x => ‖fourier n a x‖^2) ≤
        K * Y^δ * (T + R*C^2*(R*C)) * ∑ i, ‖a i‖^2 := by
  have he : 0 < δ/4 := by positivity
  obtain ⟨L,hL,hl⟩ := divisor_bound he
  obtain ⟨J,hJ,hj⟩ := hA _ he
  refine ⟨L * J * (2 * (2:ℝ)^(δ/2)),by positivity,?_⟩
  intro b C R Y β hc hr h ι _ n a T ht hn hT
  let W := R*C^2
  let B := 2*W
  have hc0 := zero_lt_one.trans_le hc
  have hr0 := zero_lt_one.trans_le hr
  have hs := one_le_mul_of_one_le_of_one_le hr hc
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hc)
  have hb : 2 ≤ B := by unfold B; linarith
  have hb0 : 0 < B := by linarith
  have hy := hs.trans h
  have hw' : W ≤ Y^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
    rw [mul_pow];exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hdv (m : ℕ) (hm : 0 < m) (hle : (m : ℝ) ≤ B) :
      tau m ≤ L * B ^ (δ/4) := (hl m hm.ne').trans (by gcongr)
  rw [joint_spectrum hn hT]
  let z := shifted n a β
  apply (joint_fibers (C := C) (R := R) (show W ≤ B by unfold B;linarith) hb b hdv
    (modulus_nonneg (-1) T z)).trans
  apply (mul_le_mul_of_nonneg_left (hj B (R*C) hb hs (-1) T ht z) (by positivity)).trans
  rw [show energy (-1) T z = _ from shifted_energy hn hT a β]
  calc
    _ = L * J * (B^(δ/4) * (T + B^(1+δ/4) * (R*C))) * ∑ i, ‖a i‖^2 := by ring
    _ ≤ L * J * (2 * (2:ℝ)^(δ/2) * Y ^ δ * (T + W*(R*C))) * ∑ i, ‖a i‖^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sieve_loss hw hs hy hw' hd T) (by positivity))
        (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by unfold W; ring

end

end PalSieve
