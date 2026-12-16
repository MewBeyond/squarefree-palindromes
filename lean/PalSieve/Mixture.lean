import PalSieve.Coefficients
import PalSieve.Spectrum

namespace PalSieve

noncomputable section

open Finset RadicalSieve

abbrev Word (b v : ℕ) := Fin v → Fin (2*b-1)

def amplitude (b v t : ℕ) (z : Word b v) : ℂ :=
  ∏ i : Fin v, law b (decide (v-t ≤ i.val)) (z i).val

def mixed (b v t : ℕ) (x : ℝ) : ℝ :=
  seg b (v+1) 0 (v-t) x * seg b (v+1) (v-t) t x ^ 2

lemma prod_tail {v t : ℕ} (h : t ≤ v) (f g : ℕ → ℝ) :
    (∏ i : Fin v, if v-t ≤ i.val then g i.val else f i.val) =
      (∏ i ∈ range (v-t), f i) * ∏ i ∈ range t, g (v-t+i) := by
  rw [← prod_range (fun j => if v-t ≤ j then g j else f j)]
  let w := fun j : ℕ => if v-t ≤ j then g j else f j
  have he : (∏ i ∈ range v, w i) =
      (∏ i ∈ range (v-t), w i) * ∏ i ∈ range t, w (v-t+i) := by
    rw [← prod_range_add,Nat.sub_add_cancel h]
  apply he.trans
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    exact fun i hi => if_neg (not_le.mpr (mem_range.mp hi))
  · apply prod_congr rfl
    exact fun i _ => if_pos (Nat.le_add_right _ _)

theorem amplitude_energy {b v t : ℕ} (hb : 2 ≤ b) (ht : t ≤ v) :
    (∑ z : Word b v, ‖amplitude b v t z‖^2) = gain b ^ t / (b : ℝ)^v := by
  let f := fun i : Fin v => fun a : Fin (2*b-1) => ‖law b (decide (v-t ≤ i.val)) a.val‖^2
  calc
    _ = ∑ z : Word b v, ∏ i, f i (z i) := by
      simp only [f,amplitude,norm_prod,prod_pow]
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ = (∏ i : Fin v, if v-t ≤ i.val then gain b / b else 1 / (b : ℝ)) := by
      simp only [f,law_energy hb,decide_eq_true_eq]
    _ = _ := by
      rw [prod_tail ht (fun _ => 1 / (b : ℝ)) (fun _ => gain b / b)]
      simp only [prod_const,card_range,div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add,
        Nat.sub_add_cancel ht]

lemma amplitude_expand (b v t : ℕ) (x : ℝ) :
    fourier (index b (v+1) 0) (amplitude b v t) x =
      ∏ i : Fin v, ∑ a : Fin (2*b-1), law b (decide (v-t ≤ i.val)) a.val *
        phase (a.val * (weight b (v+1) (0+i.val+1)*x)) := by
  rw [Fintype.prod_sum]
  simp only [fourier,amplitude,index_phase,prod_mul_distrib]

theorem amplitude_norm {b v t : ℕ} (hb : 2 ≤ b) (ht : t ≤ v) (x : ℝ) :
    ‖fourier (index b (v+1) 0) (amplitude b v t) x‖ = mixed b v t x := by
  let f := fun j : ℕ => digit b (weight b (v+1) (0+j+1)*x)
  rw [amplitude_expand,norm_prod]
  simp only [law_transform hb,decide_eq_true_eq]
  rw [prod_tail ht f (fun j => f j ^ 2),prod_pow]
  simp only [mixed,seg,f,zero_add]

lemma mixed_zero (b v : ℕ) (x : ℝ) : mixed b v 0 x = whole b (v+1) x := by
  simp [mixed,whole,seg]

lemma mixed_nonneg (b v t : ℕ) (x : ℝ) : 0 ≤ mixed b v t x :=
  mul_nonneg (seg_nonneg _ _ _ _ _) (sq_nonneg _)

lemma length_factor {b : ℕ} (hb : 2 ≤ b) (v : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    ((2 * b ^ (2*(v+1)) : ℕ) : ℝ) + A ≤
      2 * (b : ℝ)^2 * (((b : ℝ)^v)^2 + A) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  push_cast
  rw [mul_comm 2 (v+1),pow_mul,pow_succ _ v]
  have h : A ≤ 2 * (b : ℝ)^2 * A :=
    le_mul_of_one_le_left ha (by nlinarith)
  linarith

theorem mixed_mean (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R Y β : ℝ) (v t : ℕ), 1 ≤ C → 1 ≤ R → R*C ≤ Y → t ≤ v →
      joint b C R β (fun x => mixed b v t x ^ 2) ≤
        K * Y^δ * (((b : ℝ)^v)^2 + R*C^2*(R*C)) * (gain b ^ t / (b : ℝ)^v) := by
  obtain ⟨L,hL,h⟩ := joint_sieve hA hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨L * (2 * (b : ℝ)^2),by positivity,?_⟩
  intro C R Y β v t hc hr hy ht
  have hc' := zero_lt_one.trans_le hc
  have hr' := zero_lt_one.trans_le hr
  have hy' := lt_of_lt_of_le (mul_pos hr' hc') hy
  have hg := (gain_bounds hb).1
  have hz : 0+v < v+1 := by omega
  have hh : 2*b-1+1 ≤ 2*b := by omega
  have hh' := h b C R Y β hc hr hy (index b (v+1) 0) (amplitude b v t)
    (2 * b ^ (2*(v+1))) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
    (index_injective hb hh hz) (index_bound hb hh hz)
  simp_rw [amplitude_norm hb ht, amplitude_energy hb ht] at hh'
  apply hh'.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left
    (length_factor hb v (by positivity : 0 ≤ R*C^2*(R*C))) (by positivity :
      0 ≤ L * Y^δ)).trans_eq (by ring)

theorem inner_mean (hA : RadicalEstimate) {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R Y β : ℝ) (J : ℕ), 1 ≤ C → 1 ≤ R → R*C ≤ Y → 1 ≤ J →
      joint b C R β (fun x => whole b J x ^ 2) ≤
        K * Y^δ * (R*C^2) * ((b : ℝ)^J/(R*C^2) + R*C/(b : ℝ)^J) := by
  obtain ⟨K,hK,h⟩ := mixed_mean hA hb hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨K * b, by positivity,?_⟩
  intro C R Y β J hc hr hy hJ
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hJ)
  have hc' := zero_lt_one.trans_le hc
  have hr' := zero_lt_one.trans_le hr
  have hy' := lt_of_lt_of_le (mul_pos hr' hc') hy
  have hz := h C R Y β v 0 hc hr hy (Nat.zero_le _)
  simp_rw [mixed_zero,pow_zero] at hz
  apply hz.trans
  rw [pow_succ (b : ℝ) v]
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hh : 1 ≤ (b : ℝ)^2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ((b : ℝ)^v))]

end

end PalSieve
