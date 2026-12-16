import PalSieve.Strings
import PalSieve.Orthogonal
import PalSieve.Means

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def response (C R β : ℝ) (z : ℤ) : ℂ :=
  ∑ p ∈ pairs C R, ∑ h ∈ classes (modulus p),
    phase ((z : ℝ) * (h / (modulus p : ℝ) + β))

lemma pair_divisors {n : ℕ} (hn : n ≠ 0) {C R : ℝ} :
    (((pairs C R).filter (fun p => modulus p ∣ n)).card : ℝ) ≤ tau n ^ 2 := by
  have hs : (pairs C R).filter (fun p => modulus p ∣ n) ⊆ n.divisors ×ˢ n.divisors := by
    intro p hp
    obtain ⟨_,h⟩ := mem_filter.mp hp
    exact mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide :
          2 ≠ 0)) _) h,hn⟩,Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) h,hn⟩⟩
  have h := card_le_card hs
  rw [card_product] at h
  rw [tau,sq]
  exact_mod_cast h

lemma response_le {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) (β : ℝ) (z : ℤ) :
    ‖response C R β z‖ ≤
      ((if z = 0 then R*C else 0) + tau z.natAbs ^ 2) * (R*C^2) := by
  apply (norm_sum_le _ _).trans
  have he (p) (hp : p ∈ pairs C R) := complete_shift z β (modulus_pos hp)
  unfold classes
  rw [sum_congr rfl he,← sum_filter]
  apply sum_budget _ _ (by positivity) (fun p hp => modulus_le (mem_filter.mp hp).1)
  split
  next h =>
    exact le_trans ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (card_pairs hc hr)) (le_add_of_nonneg_right (sq_nonneg _))
  next h => rw [zero_add]; exact pair_divisors (Int.natAbs_pos.mpr h).ne'

lemma full_square_expand {ι : Type} (s : Finset ι) (f : ι → ℕ) (C R β : ℝ) :
    ((full C R β (fun x => ‖∑ t ∈ s, phase (f t * x)‖ ^ 2) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, response C R β (f i - (f j : ℤ)) := by
  simp only [full,mean,Complex.ofReal_sum,norm_square_expand,response]
  apply Eq.symm
  simp_rw [sum_comm (s := s) (t := pairs C R)]
  apply sum_congr rfl
  intro p _
  simp_rw [sum_comm (s := s) (t := classes (modulus p))]

lemma double_loss {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 0 < Y → ∀ n : ℕ, (n : ℝ) ≤ 4 * Y^2 →
      tau n ^ 2 ≤ K * Y ^ δ := by
  let ε := δ/4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hdiv⟩ := divisor_bound he
  refine ⟨(K * (4:ℝ)^ε)^2,by positivity,?_⟩
  intro Y hY n hn
  by_cases h : n = 0
  · simp only [h,tau,Nat.divisors_zero,card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hh : tau n ≤ K * (4 * Y ^ 2) ^ ε :=
    (hdiv _ h).trans (by gcongr)
  apply (pow_le_pow_left₀ (tau_nonneg _) hh 2).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg Y), ← mul_assoc,mul_pow]
  rw [← Real.rpow_natCast_mul hY.le,← Real.rpow_mul_natCast hY.le]
  unfold ε
  push_cast
  ring_nf

lemma index_dist {b N L M : ℕ} (hb : 2 ≤ b) (h : L+M < N)
    (x y : Fin M → Fin b) :
    (((index b N L x : ℤ) - index b N L y).natAbs : ℝ) ≤ 4 * ((b : ℝ) ^ N)^2 := by
  have hx := index_bound hb (by omega : b+1 ≤ 2*b) h x
  have hy := index_bound hb (by omega : b+1 ≤ 2*b) h y
  have hh := Int.natAbs_sub_le (index b N L x) (index b N L y)
  simp only [Int.natAbs_natCast] at hh
  rw [← pow_mul,mul_comm N 2]
  exact_mod_cast (show ((index b N L x : ℤ) - index b N L y).natAbs ≤
    4 * b ^ (2*N) by omega)

lemma diag_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (S K W : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ((if i = j then S else 0) + K) * W) =
    s.card * (S + s.card * K) * W := by
  simp [← sum_mul,sum_add_distrib,mul_add]

/-- Normalized version of the first assertion in Lemma 8.6, including
the initial segment and the empty segment. -/
def OuterEstimate (b : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ (C R β : ℝ) (N L M : ℕ), 1 ≤ C → 1 ≤ R → L+M < N →
      full C R β (fun x => seg b N L M x ^ 2) ≤
        R*C^2 * (R*C / (b : ℝ)^M + K * ((b : ℝ)^N)^δ)

lemma piece_mean {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R β : ℝ) (N L M : ℕ), 1 ≤ C → 1 ≤ R → L+M < N →
      full C R β (fun x => ‖piece b N L M x‖ ^ 2) ≤
        (b : ℝ)^M * (R*C + (b : ℝ)^M * (K * ((b : ℝ)^N)^δ)) * (R*C^2) := by
  obtain ⟨K,hK,hk⟩ := double_loss hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨K,hK,?_⟩
  intro C R β N L M hC hR h
  have hc := (zero_lt_one.trans_le hC).le
  have hr := (zero_lt_one.trans_le hR).le
  let s := (univ : Finset (Fin M → Fin b))
  let f := index b N L (M := M) (a := b)
  let A := K * ((b : ℝ)^N)^δ
  have hinj : Function.Injective f := index_injective hb (by omega) h
  have hcard : (s.card : ℝ) = (b : ℝ)^M := by simp [s]
  have hresp (i j : Fin M → Fin b) :
      ‖response C R β ((f i : ℤ) - f j)‖ ≤
        ((if i = j then R*C else 0) + A) * (R*C^2) := by
    apply (response_le hc hr _ _).trans
    have ht := hk _ (by positivity) _ (index_dist hb h i j)
    have hz : (f i : ℤ) - f j = 0 ↔ i = j := by rw [sub_eq_zero,Int.ofNat_inj,hinj.eq_iff]
    simp only [hz]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (by positivity)
  simp_rw [piece_expand]
  let T := full C R β (fun x => ‖∑ i ∈ s, phase (f i * x)‖ ^ 2)
  have hT : 0 ≤ T := mean_nonneg (fun _ => sq_nonneg _)
  calc
    T = ‖(T : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT]
    _ = ‖∑ i ∈ s, ∑ j ∈ s, response C R β ((f i : ℤ) - f j)‖ := by
      rw [show (T : ℂ) = _ from full_square_expand s f C R β]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i=j then R*C else 0)+A) * (R*C^2) :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (sum_le_sum fun j _ => hresp i j))
    _ = _ := by rw [diag_sum,hcard]

theorem outer_estimate {b : ℕ} (hb : 2 ≤ b) : OuterEstimate b := by
  intro δ hd
  obtain ⟨K,hK,h⟩ := piece_mean hb hd
  refine ⟨K,hK,?_⟩
  intro C R β N L M hc hr hl
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  simp only [seg_eq,div_pow,full,mean_div]
  apply (div_le_div_of_nonneg_right (h C R β N L M hc hr hl) (sq_nonneg _)).trans_eq
  field_simp

end

end PalSieve
