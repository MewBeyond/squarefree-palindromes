import PalSieve.Packing

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma weight_reverse {b j N : ℕ} (hb : 2 ≤ b) (hj : j+2 ≤ N) :
    (b : ℝ)*weight b N (j+1) - weight b N (j+2) =
      b ^ (2*N-j-3) * (mb b:ℝ) := by
  have h : b ≤ b^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ (3:ℕ))
  rw [weight,weight,mb,Nat.cast_sub h]
  push_cast
  rw [show 2*N-(j+1) = 2*N-j-3+2 by omega,show 2*N-(j+2) = 2*N-j-3+1 by omega,
    pow_add,pow_add,pow_add,pow_add]
  ring

lemma adjacent_digit {b p : ℕ} (hb : 2 ≤ b) {u ρ : ℝ} (hu : u ≤ 1)
    (hd : ∀ x : ℝ, ¬ Near (radius b) x → digit b x ≤ ρ)
    (hp : ρ^p ≤ u) (x y : ℝ) :
    (digit b x * digit b y)^p ≤ cost u (carry b ((b:ℝ)*y - x)) := by
  by_cases hx : Near (radius b) x ∧ Near (radius b) y
  · rw [carry_zero hb (near_difference hb hx.1 hx.2),cost,if_pos rfl]
    exact pow_le_one₀ (mul_nonneg (digit_nonneg _ _) (digit_nonneg _ _))
      (mul_le_one₀ (digit_le _ _) (digit_nonneg _ _) (digit_le _ _))
  have h : digit b x * digit b y ≤ ρ := by
    by_cases h : Near (radius b) x
    · exact (mul_le_of_le_one_left (digit_nonneg _ _) (digit_le _ _)).trans
        (hd _ (fun hy => hx ⟨h,hy⟩))
    exact (mul_le_of_le_one_right (digit_nonneg _ _) (digit_le _ _)).trans (hd _ h)
  exact ((pow_le_pow_left₀ (mul_nonneg (digit_nonneg _ _) (digit_nonneg _ _)) h p).trans hp).trans
    (cost_lower hu _)

lemma adjacent_product {b L : ℕ} (p : ℕ) (x : ℝ) :
    whole b (L+2) x ^ (2*p) ≤
    ∏ j ∈ range L, (digit b ((weight b (L+2) (j+1):ℝ)*x) *
      digit b ((weight b (L+2) (j+2):ℝ)*x))^p := by
  have he : whole b (L+2) x = seg b (L+2) 0 (L+1) x := by rfl
  have h₁ : whole b (L+2) x ≤ seg b (L+2) 0 L x := by
    rw [he,seg_split]
    exact mul_le_of_le_one_right (seg_nonneg _ _ _ _ _) (seg_le _ _ _ _ _)
  have h₂ : whole b (L+2) x ≤ seg b (L+2) 1 L x := by
    rw [he,add_comm L 1,seg_split,zero_add]
    exact mul_le_of_le_one_left (seg_nonneg _ _ _ _ _) (seg_le _ _ _ _ _)
  rw [pow_mul,sq,prod_pow,prod_mul_distrib]
  apply pow_le_pow_left₀ (mul_nonneg (seg_nonneg _ _ _ _ _) (seg_nonneg _ _ _ _ _))
  apply (mul_le_mul h₁ h₂ (seg_nonneg _ _ _ _ _) (seg_nonneg _ _ _ _ _)).trans_eq
  simp only [seg,zero_add,show ∀ j : ℕ, 1+j+1 = j+2 from fun j => by omega]

lemma ends_cost {L : ℕ} {f : ℕ → ℝ} {u : ℝ} (hu : 0 < u) (h : ∀ j, u ≤ f j) :
    u^2*((∏ j ∈ range L, f j) * ∏ j ∈ range L, f (2*L+1-j)) ≤
      ∏ j ∈ range (2*(L+1)), f j := by
  rw [show 2*(L+1) = L+2+L by omega,prod_range_add,prod_range_add]
  have he : (∏ j ∈ range L, f (2*L+1-j)) = ∏ j ∈ range L, f (L+2+j) := by
    rw [← prod_range_reflect (fun j => f (L+2+j))]
    exact prod_congr rfl fun j hj => by rw [show 2*L+1-j=L+2+(L-1-j) by
      have := mem_range.mp hj
      omega]
  have hf (s : Finset ℕ) (g : ℕ → ℕ) : 0 ≤ ∏ j ∈ s, f (g j) :=
    prod_nonneg fun _ _ => hu.le.trans (h _)
  rw [he,← mul_assoc,mul_comm (u^2)]
  apply mul_le_mul_of_nonneg_right _ (hf _ _)
  apply mul_le_mul_of_nonneg_left _ (hf _ id)
  simp only [prod_range_succ,prod_range_zero,one_mul,sq]
  exact mul_le_mul (h _) (h _) hu.le (hu.le.trans (h _))

lemma moment_pointwise {b : ℕ} (hb : 2 ≤ b) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ P : ℕ, 0 < P ∧ ∀ (L : ℕ) (x : ℝ),
      u^2 * whole b (L+2) x ^ P ≤ codeCost u (word b (2*(L+1)) (mb b*x)) := by
  obtain ⟨ρ,hρ,hρ',hd⟩ := digit_contraction hb (radius_bounds hb).1 (radius_bounds hb).2
  obtain ⟨q,hq⟩ := exists_pow_lt_of_lt_one hu hρ'
  let p := q+1
  have hp : ρ^p ≤ u := (pow_le_pow_of_le_one hρ.le hρ'.le (Nat.le_succ q)).trans hq.le
  refine ⟨2*p+2*p,by unfold p;omega,?_⟩
  intro L x
  let f := fun j : ℕ => cost u (carry b ((b:ℝ)^j * (mb b*x)))
  have hl (j : ℕ) (hj : j ∈ range L) :
      (digit b ((weight b (L+2) (j+1):ℝ)*x) *
      digit b ((weight b (L+2) (j+2):ℝ)*x))^p ≤ f j := by
    have h := adjacent_digit hb hu' hd hp ((weight b (L+2) (j+1):ℝ)*x)
      ((weight b (L+2) (j+2):ℝ)*x)
    rw [← mul_assoc,← sub_mul,weight_difference hb (by have := mem_range.mp hj;omega),
      mul_assoc] at h
    exact h
  have hr (j : ℕ) (hj : j ∈ range L) :
      (digit b ((weight b (L+2) (j+1):ℝ)*x) *
      digit b ((weight b (L+2) (j+2):ℝ)*x))^p ≤ f (2*L+1-j) := by
    have h := adjacent_digit hb hu' hd hp ((weight b (L+2) (j+2):ℝ)*x)
      ((weight b (L+2) (j+1):ℝ)*x)
    rw [← mul_assoc,← sub_mul,weight_reverse hb (by have := mem_range.mp hj;omega),
      mul_assoc,show 2*(L+2)-j-3 = 2*L+1-j by omega,mul_comm (digit _ _)] at h
    exact h
  have he : codeCost u (word b (2*(L+1)) (mb b*x)) = ∏ i ∈ range (2*(L+1)), f i :=
    Fin.prod_univ_eq_prod_range f _
  rw [he,pow_add]
  apply le_trans _ (ends_cost hu (fun j => cost_lower hu' _ : ∀ j, u ≤ f j))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hn (j : ℕ) (_ : j ∈ range L) : 0 ≤
      (digit b ((weight b (L+2) (j+1):ℝ)*x) * digit b ((weight b (L+2) (j+2):ℝ)*x))^p :=
    pow_nonneg (mul_nonneg (digit_nonneg _ _) (digit_nonneg _ _)) _
  exact mul_le_mul ((adjacent_product p x).trans (prod_le_prod hn hl))
    ((adjacent_product p x).trans (prod_le_prod hn hr))
    (pow_nonneg (seg_nonneg _ _ _ _ _) _) (prod_nonneg fun _ _ => cost_nonneg hu _)

/-- A high moment bound for every separated family of sample points.
The power depends only on the base and the allowed exponent loss. -/
theorem spaced_moment {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ (P : ℕ) (K : ℝ), 0 < P ∧ 0 < K ∧ ∀ (L : ℕ) (β Z : ℝ), 0 < Z →
      ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      (∀ i ∈ s, f i ∈ Set.Ioc (0:ℝ) 1) → Spaced s f Z →
      (∑ i ∈ s, whole b (L+2) (f i+β) ^ P) ≤
        K * (1+Z/(b:ℝ)^(2*(L+1))) * ((b:ℝ)^(2*(L+1)))^δ := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hb0 := zero_lt_one.trans hb'
  have hp := Real.one_lt_rpow hb' hd
  let u := min 1 (((b:ℝ)^δ-1)/(2*b))
  have hu : 0 < u := lt_min zero_lt_one (div_pos (sub_pos.mpr hp) (by positivity))
  have h₁ : 1 + 2*(b:ℝ)*u ≤ (b:ℝ)^δ := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*b)).mp (min_le_right
      (1:ℝ) (((b:ℝ)^δ-1)/(2*b)))
    unfold u;linarith
  obtain ⟨P,hP,h⟩ := moment_pointwise hb hu (min_le_left _ _)
  refine ⟨P,((mb b:ℝ)+1)/u^2,hP,by positivity,?_⟩
  intro L β Z hz ι s f hs hsep
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_comm (∑ _ ∈ _, _),mul_sum]
  apply (sum_le_sum (fun i _ => h L (f i+β))).trans
  apply (word_packing hb hz hu hs hsep _ β).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans_eq
  rw [← Real.rpow_mul_natCast hb0.le,← Real.rpow_natCast_mul hb0.le,mul_comm δ]

end

end PalSieve
