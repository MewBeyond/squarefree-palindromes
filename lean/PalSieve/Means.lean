import PalSieve.Digits
import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve

abbrev Pair := ℕ × ℕ

def modulus (p : Pair) : ℕ := p.2 * p.1 ^ 2

def pairs (C R : ℝ) := upto C ×ˢ upto R

def unitPairs (b : ℕ) (C R : ℝ) := cut b C ×ˢ cut b R

def classes (m : ℕ) := Icc 1 m

def mean (s : Finset Pair) (H : ℕ → Finset ℕ) (β : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ s, ∑ h ∈ H (modulus p), f (h / (modulus p : ℝ) + β)

def full (C R β : ℝ) (f : ℝ → ℝ) := mean (pairs C R) classes β f

def joint (b : ℕ) (C R β : ℝ) (f : ℝ → ℝ) := mean (unitPairs b C R) reduced β f

lemma mem_pairs {C R : ℝ} {p : Pair} : p ∈ pairs C R ↔
    (0 < p.1 ∧ (p.1 : ℝ) ≤ C) ∧ (0 < p.2 ∧ (p.2 : ℝ) ≤ R) := by
  rw [pairs,mem_product,mem_upto,mem_upto]

lemma unit_subset (b : ℕ) (C R : ℝ) : unitPairs b C R ⊆ pairs C R :=
  product_subset_product (filter_subset _ _) (filter_subset _ _)

lemma modulus_pos {C R : ℝ} {p : Pair} (h : p ∈ pairs C R) : 0 < modulus p := by
  obtain ⟨⟨hc,_⟩,hr,_⟩ := mem_pairs.mp h
  exact Nat.mul_pos hr (pow_pos hc _)

lemma modulus_unit {b : ℕ} {C R : ℝ} {p : Pair} (h : p ∈ unitPairs b C R) :
    b.Coprime (modulus p) := by
  obtain ⟨hc,hr⟩ := mem_product.mp h
  exact (mem_cut.mp hr).2.symm.mul_right ((mem_cut.mp hc).2.symm.pow_right 2)

lemma modulus_le {C R : ℝ} {p : Pair} (h : p ∈ pairs C R) :
    (modulus p : ℝ) ≤ R * C^2 := by
  obtain ⟨⟨_,hc⟩,_,hr⟩ := mem_pairs.mp h
  rw [modulus,Nat.cast_mul,Nat.cast_pow]
  gcongr
  exact (Nat.cast_nonneg _).trans hr

lemma rad_modulus_le {C R : ℝ} {p : Pair} (h : p ∈ pairs C R) :
    (rad (modulus p) : ℝ) ≤ R * C := by
  obtain ⟨⟨_,hc⟩,_,hr⟩ := mem_pairs.mp h
  have hh : rad (modulus p) ≤ p.2 * p.1 := by
    apply (rad_mul_le _ _).trans
    rw [rad_pow _ (by decide : 2 ≠ 0)]
    exact Nat.mul_le_mul (rad_le _) (rad_le _)
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_mul]
  gcongr
  exact (Nat.cast_nonneg _).trans hr

lemma card_pairs {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) :
    ((pairs C R).card : ℝ) ≤ R*C := by
  rw [pairs,card_product,Nat.cast_mul,mul_comm]
  exact mul_le_mul (card_upto hr) (card_upto hc) (by positivity) hr

variable {s t : Finset Pair} {H G : ℕ → Finset ℕ} {β : ℝ} {f g : ℝ → ℝ}

lemma mean_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean s H β f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _

lemma mean_mono (h : ∀ x, f x ≤ g x) : mean s H β f ≤ mean s H β g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

lemma mean_enlarge (hf : ∀ x, 0 ≤ f x) (hs : s ⊆ t) (hh : ∀ m, H m ⊆ G m) :
    mean s H β f ≤ mean t G β f := by
  refine le_trans (b := mean t H β f)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg (fun _ _ => hf _))) ?_
  exact sum_le_sum fun p _ =>
    sum_le_sum_of_subset_of_nonneg (hh (modulus p)) (fun _ _ _ => hf _)

lemma joint_full {C R : ℝ} {b : ℕ} (hf : ∀ x, 0 ≤ f x) :
    joint b C R β f ≤ full C R β f :=
  mean_enlarge hf (unit_subset _ _ _) (fun _ => filter_subset _ _)

lemma mean_mul (s : Finset Pair) (H : ℕ → Finset ℕ) (β A : ℝ) (f : ℝ → ℝ) :
    mean s H β (fun x => A * f x) = A * mean s H β f := by simp only [mean,mul_sum]

lemma mean_div (s : Finset Pair) (H : ℕ → Finset ℕ) (β A : ℝ) (f : ℝ → ℝ) :
    mean s H β (fun x => f x / A) = mean s H β f / A := by simp only [mean,sum_div]

lemma mean_cauchy (s : Finset Pair) (H : ℕ → Finset ℕ) (β : ℝ) (f g : ℝ → ℝ) :
    mean s H β (fun x => f x * g x) ^ 2 ≤
      mean s H β (fun x => f x ^ 2) * mean s H β (fun x => g x ^ 2) := by
  let eval (u : ℝ → ℝ) (w : Σ _ : Pair, ℕ) :=
    u (w.2 / (modulus w.1 : ℝ) + β)
  have h := sum_mul_sq_le_sq_mul_sq (s.sigma (fun p => H (modulus p))) (eval f) (eval g)
  simpa only [sum_sigma,eval,mean] using h

lemma full_trivial {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) (hf : ∀ x, f x ≤ 1) :
    full C R β f ≤ R*C*(R*C^2) := by
  apply sum_budget _ (card_pairs hc hr) (by positivity)
  intro p hp
  apply sum_budget _ _ zero_le_one (fun _ _ => hf _ ) |>.trans
  · rw [mul_one]
  · simp only [classes,Nat.card_Icc, Nat.add_sub_cancel]
    exact modulus_le hp

end

end PalSieve
