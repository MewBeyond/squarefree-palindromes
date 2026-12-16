import PalSieve.Fifth

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- The source estimates as reusable statements. All fields are proved below.
Lemma 8.7 is a change of variables, proved separately in terminal_shift. -/
structure TuxanidyInputs (b : ℕ) : Prop where
  small_range : ProductLevel b (1/5)
  medium_fourier : MediumFourier b
  lemma_8_6 : OuterEstimate b

theorem tuxanidy_inputs {b : ℕ} (hb : 2 ≤ b) : TuxanidyInputs b :=
  ⟨small_range hb,medium_fourier hb,outer_estimate hb⟩

theorem inputs_nonempty {b : ℕ} (hb : 2 ≤ b) : Nonempty (TuxanidyInputs b) :=
  ⟨tuxanidy_inputs hb⟩

theorem inputs_iff {b : ℕ} :
    TuxanidyInputs b ↔ ProductLevel b (1/5) ∧ MediumFourier b ∧ OuterEstimate b :=
  ⟨fun t => ⟨t.small_range,t.medium_fourier,t.lemma_8_6⟩,fun t => ⟨t.1,t.2.1,t.2.2⟩⟩

theorem inputs_iff_small {b : ℕ} (hb : 2 ≤ b) :
    TuxanidyInputs b ↔ ProductLevel b (1/5) :=
  ⟨fun t => t.small_range,fun h => ⟨h,medium_fourier hb,outer_estimate hb⟩⟩

lemma shift_period {b : ℕ} (hb : 2 ≤ b) (k : ℤ) :
    phase (shift b k) = phase (shift b (representative k (mb b))) := by
  have hm := mb_pos hb
  have he : (representative k (mb b) : ℤ) = k % mb b :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
  have hs : shift b k = shift b (representative k (mb b)) + ((k/mb b : ℤ):ℝ) := by
    rw [shift,shift,he,div_add' _ _ _ (by positivity),div_left_inj' (by positivity), mul_comm _ (mb b:ℝ)]
    exact_mod_cast (Int.emod_add_mul_ediv k (mb b)).symm
  rw [hs,phase_add,phase_int,mul_one]

lemma raw_period {b : ℕ} (hb : 2 ≤ b) (D Q : ℝ) (N : ℕ) (k : ℤ) :
    raw b D Q (shift b k) (Phi b N) =
    raw b D Q (shift b (representative k (mb b))) (Phi b N) := by
  unfold raw
  apply congrArg (· / (Q*D^2))
  apply sum_congr rfl
  intro e _
  exact phi_circular _ _ (by rw [phase_add,phase_add,shift_period hb k])

def centres (b : ℕ) (x ε : ℝ) :=
  (levels b (Real.sqrt x)).filter fun i => x ^ ((1:ℝ)/2-ε) ≤ (b:ℝ)^i

lemma mem_centres {b N : ℕ} {x ε : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) :
    N ∈ centres b x ε ↔ x^((1:ℝ)/2-ε) ≤ (b:ℝ)^N ∧ (b:ℝ)^N ≤ Real.sqrt x := by
  rw [centres,mem_filter]
  refine ⟨fun h => ⟨h.2,levels_bound hb hx h.1⟩,fun h => ⟨?_,h.1⟩⟩
  rw [levels,mem_range,Nat.lt_succ_iff,depth]
  apply Nat.le_log_of_pow_le hb
  exact Nat.le_floor (by rw [Nat.cast_pow]; exact h.2)

def windowMax (b : ℕ) (x D Q ε : ℝ) :=
  peak (centres b x ε ×ˢ range (mb b)) fun p => raw b D Q (shift b p.2) (Phi b p.1)

theorem window_iff {b : ℕ} {x D Q ε A : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) :
    windowMax b x D Q ε ≤ A ↔ 0 ≤ A ∧
      ∀ (N : ℕ) (k : ℤ), x^((1:ℝ)/2-ε) ≤ (b:ℝ)^N →
      (b:ℝ)^N ≤ Real.sqrt x → raw b D Q (shift b k) (Phi b N) ≤ A := by
  constructor
  · intro h
    refine ⟨(peak_nonneg _ _).trans h,?_⟩
    intro N k h₁ h₂
    rw [raw_period hb D Q N k]
    apply le_trans _ h
    exact le_peak (i := (N,representative k (mb b)))
      (mem_product.mpr ⟨(mem_centres hb hx).mpr ⟨h₁,h₂⟩,
        mem_range.mpr (rep_facts k (mb_pos hb)).1⟩) (fun p => raw b D Q (shift b p.2) (Phi b p.1))
  · rintro ⟨ha,h⟩
    refine peak_le ha fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := (mem_centres hb hx).mp (mem_product.mp hp).1
    exact h p.1 p.2 h₁ h₂

def FourierMaximum (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∃ K : ℝ, 0 < K ∧
    ∀ x D Q : ℝ, 2 ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ x^((1:ℝ)/4-ε) →
      unweighted b x D Q ≤ K *
        (x^((1:ℝ)/2-ε/2) + logs x ^ 2 * windowMax b x D Q ε)

/-- Equation (114) with a literal finite maximum and its upper-bound formulation. -/
theorem medium_iff {b : ℕ} (hb : 2 ≤ b) : MediumFourier b ↔ FourierMaximum b := by
  constructor
  · intro h ε he he'
    obtain ⟨K,hK,h⟩ := h ε he he'
    refine ⟨K,hK,?_⟩
    intro x D Q hx hd hq hw
    have hh := (window_iff (D := D) (Q := Q) (ε := ε) hb (show 1 ≤ x by linarith)).mp le_rfl
    exact h x D Q hx hd hq hw _ hh.1 hh.2
  · intro h ε he he'
    obtain ⟨K,hK,h⟩ := h ε he he'
    refine ⟨K,hK,?_⟩
    intro x D Q hx hd hq hw A ha hA
    have hh := (window_iff hb (show 1 ≤ x by linarith)).mpr ⟨ha,hA⟩
    exact (h x D Q hx hd hq hw).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _))) hK.le)

theorem centre_witness {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    (N,0) ∈ centres b (((b:ℝ)^N)^2) ε ×ˢ range (mb b) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hx : (1:ℝ) ≤ ((b:ℝ)^N)^2 := one_le_pow₀ (one_le_pow₀ hb')
  refine mem_product.mpr ⟨(mem_centres hb hx).mpr ⟨?_,?_⟩,mem_range.mpr (mb_pos hb)⟩
  · apply (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith : (1:ℝ)/2-ε ≤ 1/2)).trans_eq
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
  · rw [Real.sqrt_sq (by positivity)]

end

end PalSieve
