import PalSieve.Dense

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- Padded decimal strings with a single 2 in the centre. -/
lemma decimal_centre (k : ℕ) : 2*10^k ∈ frames 10 (2*k) := by
  induction k with
  | zero => simp [frames_zero]
  | succ k ih =>
    have ht := (mem_frames.mp ih).1
    have h := (wrap_frame (by decide : 2 ≤ 10) (by decide : 0 < 10) ht).mpr ih
    rw [show 2*(k+1) = 2*k+2 by omega,show 2*10^(k+1)=wrap 10 (2*k) 0 (2*10^k) by
      rw [wrap,pow_succ];ring]
    exact h

lemma decimal_palindrome (k : ℕ) : Pal 10 ((10^(k+1)+1)^2) := by
  have hi := decimal_centre k
  have ht := (mem_frames.mp hi).1
  have hh := (wrap_frame (by decide : 2 ≤ 10) (by decide : 1 < 10) ht).mpr hi
  have he : (10^(k+1)+1)^2=wrap 10 (2*k) 1 (2*10^k) := by
    rw [wrap, pow_add _ (2*k),mul_comm 2 k,pow_mul,pow_succ]
    ring
  rw [he]
  obtain ⟨hu,hp⟩ := mem_frames.mp hh
  have hl : 10^(2*k+2) ≤ wrap 10 (2*k) 1 (2*10^k) := by rw [wrap,mul_one];omega
  rw [Pal,Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  exact hp

def witnessRoot (j : ℕ) := 10^(2*(j+1))+1

lemma witness_unit (j : ℕ) : (witnessRoot j).Coprime (mb 10) := by
  have ht : (witnessRoot j).Coprime 10 := by
    have hp : 10 ∣ 10^(2*(j+1)) := dvd_pow_self _ (by omega)
    exact Nat.Coprime.of_dvd_right hp (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  have h : 10^2 ≡ 1 [MOD 99] := by decide
  have hq : witnessRoot j ≡ 2 [MOD 99] := by
    rw [witnessRoot,pow_mul]
    simpa using (h.pow (j+1)).add_right 1
  exact ht.mul_right (show (witnessRoot j).Coprime 99 from
    hq.gcd_eq.trans (by decide : Nat.gcd 2 99 = 1))

lemma witness_pal (j : ℕ) : witnessRoot j ^ 2 ∈ pals 10 (witnessRoot j ^ 2) := by
  apply mem_pals.mpr
  refine ⟨by unfold witnessRoot;positivity,le_rfl,?_,(witness_unit j).pow_left 2⟩
  rw [witnessRoot,show 2*(j+1)= (2*j+1)+1 by omega]
  exact decimal_palindrome _

lemma root_large (T : ℝ) : ∃ j : ℕ, T < (witnessRoot j:ℝ) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ) < 10)
  refine ⟨j,?_⟩
  rw [witnessRoot]
  push_cast
  exact hj.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
    (by omega : j ≤ 2*(j+1))).trans (le_add_of_nonneg_right zero_le_one))

lemma square_quotient {x u : ℝ} (hu : 0 < u) (hx : x = u^2) :
    Real.sqrt (x/u) = x ^ ((1:ℝ)/4) := by
  have hx0 : 0 < x := hx.symm ▸ (by positivity : 0 < u^2)
  have he : x^((1:ℝ)/2) = u := by rw [← Real.sqrt_eq_rpow,hx,Real.sqrt_sq hu.le]
  rw [show x/u = u by rw [hx,sq,mul_div_cancel_right₀ _ hu.ne'],Real.sqrt_eq_rpow,
    ← he,← Real.rpow_mul hx0.le]
  norm_num

lemma contradiction_cost {x K J η ρ : ℝ} (hx : 0 < x)
    (he : 2*ρ+η = 1/4) (h : 4*J*K < x^ρ) :
    4*(J*x^ρ)*(K*x^((1:ℝ)/2+η)*x^((1:ℝ)/4)) < x := by
  calc
    _ = (4*J*K) * (x^ρ * x^((1:ℝ)/2+η) * x^((1:ℝ)/4)) := by ring
    _ < x^ρ * (x^ρ * x^((1:ℝ)/2+η) * x^((1:ℝ)/4)) :=
      mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
        show ρ+(ρ+(1/2+η)+1/4) = 1 by linarith,Real.rpow_one]

/-- No uniform constant can remove the Q term of Proposition 2(b) on the
full parameter box. The examples have Q = x and D = sqrt x. -/
theorem tail_obstruction {η : ℝ} (he : η < 1/4) (K : ℝ) (hK : 0 < K) (X : ℝ) :
    ∃ x D : ℝ, 2 ≤ x ∧ X < x ∧ 1 ≤ D ∧ D = Real.sqrt x ∧ x < x*D ∧
      K * x^((1:ℝ)/2+η) * Real.sqrt (x/D) < sqTail 10 x x D := by
  let ρ := ((1:ℝ)/4-η)/2
  have hr : 0 < ρ := by unfold ρ;linarith
  obtain ⟨J,hJ,hdiv⟩ := divisor_bound hr
  obtain ⟨j,hj⟩ := root_large (max (8*(mb 10:ℝ)) (max X ((4*J*K)^ρ⁻¹)))
  let u := witnessRoot j
  let v := mb 10*u
  let n := u^2
  let x := (n:ℝ)
  have hn : 8*mb 10 < u := by exact_mod_cast (max_lt_iff.mp hj).1
  have hu : 1 < u := by
    have : 1 ≤ 8*mb 10 := by decide
    exact this.trans_lt hn
  have hu0 : 0 < u := by omega
  have hu1 : (1:ℝ) < u := by exact_mod_cast hu
  have hu' := zero_lt_one.trans hu1
  have hx : x = (u:ℝ)^2 := Nat.cast_pow _ _
  have hux : (u:ℝ) ≤ x := by rw [hx,sq];exact le_mul_of_one_le_right hu'.le hu1.le
  have hx0 := hu'.trans_le hux
  have hv : 0 < v := Nat.mul_pos (mb_pos (by decide)) hu0
  have hh : 8*v ≤ n := by
    unfold v;rw [← mul_assoc]
    exact (Nat.mul_le_mul_right u hn.le).trans_eq (sq _).symm
  have hvx : (v:ℝ) ≤ x := Nat.cast_le.mpr (by omega : v ≤ n)
  have hxK := (max_lt_iff.mp (max_lt_iff.mp hj).2).2.trans_le hux
  have hbig : 4*J*K < x^ρ := by
    apply lt_of_eq_of_lt (Real.rpow_inv_rpow (by positivity : 0 ≤ 4*J*K) hr.ne').symm
    exact Real.rpow_lt_rpow (by positivity) hxK hr
  have ht : tau v ≤ J*x^ρ := (hdiv v hv.ne').trans (by gcongr)
  refine ⟨x,u,(show (2:ℝ) ≤ u by exact_mod_cast hu).trans hux,
    (max_lt_iff.mp (max_lt_iff.mp hj).2).1.trans_le hux,hu1.le,
    by rw [hx,Real.sqrt_sq hu'.le],lt_mul_of_one_lt_right hx0 hu1,?_⟩
  rw [square_quotient hu' hx]
  by_contra! h
  have hl := band_lower hv hh
  have hl' : x ≤ 4*tau v * sqTail 10 x x u :=
    hl.trans (mul_le_mul_of_nonneg_left (count_squares hu0 (witness_pal j))
      (mul_nonneg (by norm_num) (tau_nonneg _)))
  apply (contradiction_cost hx0 (show 2*ρ+η=1/4 by unfold ρ;ring) hbig).not_ge
  exact hl'.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) h
    (sum_nonneg fun _ _ => maxUnit_nonneg _ _ _) (by positivity))

end

end PalSieve
