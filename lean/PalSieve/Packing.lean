import PalSieve.Carries
import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve


def Spaced {ι : Type*} (s : Finset ι) (f : ι → ℝ) (Z : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ Z * |f i - f j|

lemma spaced_card {ι : Type*} {s : Finset ι} {f : ι → ℝ} {Z B : ℝ}
    (hz : 0 < Z) (hb : 0 < B) (h : Spaced s f Z)
    (ht : ∀ i ∈ s, ∀ j ∈ s, |f i - f j| ≤ 1/B) :
    (s.card : ℝ) ≤ 1 + Z/B := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [card_empty,Nat.cast_zero];positivity
  obtain ⟨a,ha,hm⟩ := exists_min_image s f hs
  let F := fun i => Z*(f i-f a)
  have hf (i) (hi : i ∈ s) : 0 ≤ F i :=
    mul_nonneg hz.le (sub_nonneg.mpr (hm _ hi))
  have hc : s.card ≤ (range (⌊Z/B⌋₊+1)).card := by
    refine card_le_card_of_injOn (fun i => ⌊F i⌋₊) ?_ ?_
    · intro i hi
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ht i hi a ha)) hz.le
    · intro i hi j hj he
      change ⌊F i⌋₊ = ⌊F j⌋₊ at he
      by_contra hn
      have hh := h i hi j hj hn
      have he' : Z * |f i - f j| = |F i - F j| := by
        rw [← abs_of_pos hz,← abs_mul];congr 1;unfold F;ring
      rw [he',le_abs] at hh
      have h₁ := Nat.floor_le (hf i hi)
      have h₂ := Nat.floor_le (hf j hj)
      have h₃ := Nat.lt_floor_add_one (F i)
      have h₄ := Nat.lt_floor_add_one (F j)
      rw [he] at h₁ h₃
      rcases hh with hh|hh <;> linarith
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add le_rfl (Nat.floor_le (by positivity))

def starts (b : ℕ) (β : ℝ) : Finset ℤ :=
  Icc (round ((mb b:ℝ)*β)) (round ((mb b:ℝ)*β) + mb b)

lemma starts_card (b : ℕ) (β : ℝ) : (starts b β).card = mb b + 1 := by
  rw [starts,Int.card_Icc];omega

lemma starts_mem (b : ℕ) (β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    round ((mb b:ℝ)*(x+β)) ∈ starts b β := by
  rw [starts,mem_Icc,← round_add_natCast]
  simp only [round_eq]
  constructor <;> apply Int.floor_mono <;>
    nlinarith [hx.1,hx.2,Nat.cast_nonneg (α := ℝ) (mb b)]

theorem word_packing {ι : Type*} {s : Finset ι} {f : ι → ℝ} {Z u : ℝ}
    {b : ℕ} (hb : 2 ≤ b) (hz : 0 < Z) (hu : 0 < u)
    (hs : ∀ i ∈ s, f i ∈ Set.Ioc (0:ℝ) 1) (h : Spaced s f Z) (n : ℕ) (β : ℝ) :
    (∑ i ∈ s, codeCost u (word b n ((mb b:ℝ)*(f i+β)))) ≤
      ((mb b:ℝ)+1) * (1+Z/(b:ℝ)^n) * (1+2*b*u)^n := by
  classical
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let v := fun i => (mb b:ℝ)*(f i+β)
  let g := fun i => (round (v i),word b n (v i))
  let T := starts b β ×ˢ alphabet b n
  have hit (i) (hi : i ∈ s) : g i ∈ T :=
    mem_product.mpr ⟨starts_mem _ _ (hs _ hi),word_mem hb _ _⟩
  have hc (p) : ((s.filter fun i => g i = p).card : ℝ) ≤ 1+Z/(b:ℝ)^n := by
    apply spaced_card hz (by positivity)
    · exact fun i hi j hj => h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact word_width hb (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [← sum_fiberwise_of_maps_to hit]
  calc
    _ ≤ ∑ p ∈ T, (1+Z/(b:ℝ)^n)*codeCost u p.2 := by
      apply sum_le_sum
      intro p _
      refine sum_budget _ (hc p) (prod_nonneg fun _ _ => cost_nonneg hu _) ?_
      intro i hi
      exact le_of_eq (congrArg (fun q => codeCost u q.2) (mem_filter.mp hi).2)
    _ = _ := by
      rw [← mul_sum]
      unfold T
      rw [sum_product]
      simp only [code_sum,sum_const,nsmul_eq_mul,starts_card,Nat.cast_add,Nat.cast_one]
      ring

end

end PalSieve
