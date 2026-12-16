import PalSieve.Contraction
import PalSieve.Mirror

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def shift (b : ℕ) (k : ℤ) : ℝ := (k : ℝ) / mb b

lemma weight_difference {b j N : ℕ} (hb : 2 ≤ b) (hj : j+2 ≤ N) :
    (b : ℝ) * weight b N (j+2) - weight b N (j+1) = b ^ j * (mb b : ℝ) := by
  have h : b ≤ b^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ (3:ℕ))
  rw [weight,weight,mb,Nat.cast_sub h]
  push_cast
  rw [show 2*N-(j+1) = 2*N-(j+2)+1 by omega,pow_succ _ (2*N-(j+2)),pow_add,pow_add]
  ring

lemma separated {b m h : ℕ} (hb : 2 ≤ b) (hm : 1 < m) (hg : m.Coprime (mb b))
    (hh : h.Coprime m) (k a : ℤ) (L : ℕ) :
    1 ≤ (m : ℝ) * |(b : ℝ)^L * mb b * (h / (m : ℝ) + shift b k) - a| := by
  have hmb := mb_pos hb
  have hm0 : 0 < m := by omega
  have hp : m.Coprime (b^L * mb b * h) :=
    (((base_unit hg).pow_right L).mul_right hg).mul_right hh.symm
  let t : ℤ := (b : ℤ)^L*k - a
  let z : ℤ := (b^L * mb b * h : ℕ) + m*t
  have hz : z ≠ 0 := by
    intro he
    have hh' : (m : ℤ) ∣ ((b^L * mb b * h : ℕ) : ℤ) := by
      exact ⟨-t, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩
    exact hm.ne' (hp.eq_one_of_dvd (Int.natCast_dvd_natCast.mp hh'))
  have he : (z : ℝ) = m * ((b : ℝ)^L * mb b * (h / (m : ℝ) + shift b k) - a) := by
    unfold z t shift
    push_cast
    field_simp
    ring
  have h₀ := one_le_abs_int hz
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at h₀
  exact h₀

lemma gap_digit {b N m h L s : ℕ} (hb : 2 ≤ b) (hm : 1 < m) (hg : m.Coprime (mb b))
    (hh : h.Coprime m) (k : ℤ) (hL : L+(s+2) ≤ N) (hs : m ≤ b^s) :
    ∃ i ∈ range (s+2), ¬Near (radius b)
      ((weight b N (L+i+1) : ℝ) * (h / (m : ℝ) + shift b k)) := by
  by_contra! hn
  let x := h / (m : ℝ) + shift b k
  have ha (i) (hi : i ≤ s) :
      Near (1 / (2 * (b:ℝ))) ((b:ℝ)^i * ((b:ℝ)^L*mb b*x)) := by
    have h₁ := hn i (mem_range.mpr (by omega))
    have h₂ := hn (i+1) (mem_range.mpr (by omega))
    have hu := near_difference hb h₁ h₂
    rw [show L+(i+1)+1 = L+i+2 by omega, ← mul_assoc, ← sub_mul,
      weight_difference hb (by omega), pow_add] at hu
    rw [show (b:ℝ)^i * ((b:ℝ)^L*mb b*x) = b^L * (b:ℝ)^i * mb b*x by ring]
    exact hu
  obtain ⟨a,ha'⟩ := near_chain hb ha
  have h₀ := separated hb hm hg hh k a L
  have h₁ : (m : ℝ) ≤ (b : ℝ)^s := by exact_mod_cast hs
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : (1 : ℝ) ≤ 2*b := by linarith
  have h₃ := (mul_le_mul_of_nonneg_right h₁
    (abs_nonneg ((b:ℝ)^L * mb b*x - a))).trans_lt ha'
  exact (h₀.trans_lt h₃).not_ge (one_div_le_one_div_of_le zero_lt_one h₂ |>.trans
    (by norm_num))

lemma seg_bound_at {b N L M i : ℕ} {x : ℝ} (hi : i ∈ range M) :
    seg b N L M x ≤ digit b (weight b N (L+i+1)*x) := by
  rw [seg,← prod_erase_mul _ _ hi]
  exact mul_le_of_le_one_left (digit_nonneg _ _)
    (prod_le_one (fun _ _ => digit_nonneg _ _) (fun _ _ => digit_le _ _))

lemma seg_many {b N P : ℕ} {ρ x : ℝ} (hr : 0 ≤ ρ)
    (h : ∀ L, L + P ≤ N → seg b N L P x ≤ ρ) (n : ℕ) (hn : n*P ≤ N) :
    seg b N 0 (n*P) x ≤ ρ^n := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [Nat.succ_mul] at hn ⊢
    rw [seg_split,zero_add,pow_succ]
    exact mul_le_mul (ih (by omega)) (h _ hn) (seg_nonneg _ _ _ _ _) (pow_nonneg hr _)

lemma whole_many {b N P : ℕ} {ρ x : ℝ} (hr : 0 ≤ ρ)
    (h : ∀ L, L + P ≤ N → seg b N L P x ≤ ρ) :
    whole b N x ≤ ρ ^ ((N-1)/P) := by
  have ht := Nat.div_mul_le_self (N-1) P
  rw [whole]
  conv_lhs => rw [← Nat.add_sub_of_le ht,seg_split]
  exact (mul_le_of_le_one_right (seg_nonneg _ _ _ _ _) (seg_le _ _ _ _ _)).trans
    (seg_many hr h _ (ht.trans (Nat.sub_le _ _)))

/-- The rational-shift decay, first in exact block form. -/
theorem col_blocks {b : ℕ} (hb : 2 ≤ b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (m h N s : ℕ) (k : ℤ),
      1 < m → m.Coprime (mb b) → h.Coprime m → m ≤ b^s →
      whole b N (h / (m : ℝ) + shift b k) ≤ ρ ^ ((N-1)/(s+2)) := by
  obtain ⟨ρ,hρ,hρ',h⟩ := digit_contraction hb (radius_bounds hb).1 (radius_bounds hb).2
  refine ⟨ρ,hρ,hρ',?_⟩
  intro m a N s k hm hg ha hs
  apply whole_many hρ.le
  intro L hL
  obtain ⟨i,hi,hg'⟩ := gap_digit hb hm hg ha k hL hs
  exact (seg_bound_at hi).trans (h _ hg')

end

end PalSieve
