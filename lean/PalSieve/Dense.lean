import PalSieve.Frames
import PalSieve.Tail

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma totient_lower {v : ℕ} (hv : 0 < v) : v ≤ v.divisors.card * v.totient := by
  calc
    v = ∑ d ∈ v.divisors, d.totient := (Nat.sum_totient v).symm
    _ ≤ ∑ _ ∈ v.divisors, v.totient := sum_le_sum fun _ h =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hv) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors h))
    _ = _ := by simp

def completeBlocks (n v : ℕ) := Ico (n/v/2 + 1) (n/v)

lemma complete_card {n v : ℕ} (hv : 0 < v) (hn : 8*v ≤ n) :
    n ≤ 4 * (completeBlocks n v).card * v := by
  have h : 8 ≤ n/v := (Nat.le_div_iff_mul_le hv).mpr hn
  have ht := Nat.lt_div_mul_add (a := n) hv
  rw [completeBlocks,Nat.card_Ico]
  apply le_trans _ (Nat.mul_le_mul_right v
    (show n/v+1 ≤ 4*(n/v-(n/v/2+1)) by omega))
  rw [Nat.succ_mul];exact ht.le

lemma complete_mem {n v i a : ℕ} (hv : 0 < v) (hi : i ∈ completeBlocks n v)
    (ha : a < v) : a+i*v ∈ block n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have hb : n < i*(v*2) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity),← Nat.div_div_eq_div_mul]
    exact hl
  have he : a+i*v ≤ n :=
    calc
      _ ≤ (i+1)*v := by rw [Nat.succ_mul];omega
      _ ≤ n := (Nat.le_div_iff_mul_le hv).mp hu
  have h : n < 2*(a+i*v) := by nlinarith
  exact mem_block.mpr ⟨by omega,by exact_mod_cast he,by exact_mod_cast h⟩

lemma complete_band {n v : ℕ} (hv : 0 < v) :
    (completeBlocks n v).card * v.totient ≤ (band v n).card := by
  rw [Nat.totient_eq_card_coprime,← card_product]
  apply card_le_card_of_injOn fun p : ℕ × ℕ => p.2 + p.1*v
  · intro p hp
    obtain ⟨hi,ha⟩ := mem_product.mp hp
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    apply mem_band.mpr
    exact ⟨complete_mem hv hi (mem_range.mp ha),
      (Nat.gcd_add_mul_right_left v p.2 p.1).trans hg.symm⟩
  · intro p hp q hq he
    change p.2+p.1*v=q.2+q.1*v at he
    have hp' := mem_range.mp (mem_filter.mp (mem_product.mp hp).2).1
    have hq' := mem_range.mp (mem_filter.mp (mem_product.mp hq).2).1
    have he' := congrArg (· % v) he
    dsimp only at he'
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hp',
      Nat.mod_eq_of_lt hq'] at he'
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hv (by omega)) he'

theorem band_lower {n v : ℕ} (hv : 0 < v) (hn : 8*v ≤ n) :
    (n:ℝ) ≤ 4 * tau v * ((band v n).card:ℝ) := by
  have h := complete_card hv hn
  have he (k : ℕ) : 4*k*v ≤ 4*v.divisors.card*(k*v.totient) :=
    (Nat.mul_le_mul_left _ (totient_lower hv)).trans_eq (by ring)
  have hh := (h.trans (he _)).trans
    (Nat.mul_le_mul_left _ (complete_band (n := n) hv))
  unfold tau
  exact_mod_cast hh

lemma one_square {b u q : ℕ} (hu : 0 < u) (hn : u^2 ∈ pals b (u^2))
    (hq : q ∈ band (mb b * u) (u^2:ℕ)) :
    1 ≤ maxUnit ((u^2:ℕ):ℝ) q (fun a y =>
      ∑ d ∈ band (q*mb b) u, sqIn b y q a d) := by
  obtain ⟨hq,hg⟩ := mem_band.mp hq
  have hq' := (mem_block.mp hq).1
  have hu' := (Nat.coprime_mul_iff_right.mp hg).2.symm
  have hcop := (mem_pals.mp hn).2.2.2.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))
  have ha : (u^2%q).Coprime q := (Nat.mod_modEq _ q).gcd_eq.trans (hu'.pow_left 2)
  have hy : u^2 ∈ upto ((u^2:ℕ):ℝ) := mem_upto.mpr ⟨pow_pos hu _,le_rfl⟩
  have hu0 : (0:ℝ) < u := by positivity
  have hv : u ∈ band (q*mb b) u := mem_band.mpr
    ⟨mem_block.mpr ⟨hu,le_rfl,by linarith⟩,hu'.mul_right hcop⟩
  apply le_trans _ (le_maxUnit (Nat.mod_lt _ hq') ha hy _)
  apply le_trans _ (single_le_sum (fun _ _ => sqIn_nonneg _ _ _ _ _) hv)
  unfold sqIn
  rw [Nat.one_le_cast]
  exact card_pos.mpr ⟨u^2,mem_filter.mpr
    ⟨mem_filter.mpr ⟨hn,(Nat.mod_modEq _ _).symm⟩,dvd_refl _⟩⟩

lemma count_squares {b u : ℕ} (hu : 0 < u) (hn : u^2 ∈ pals b (u^2)) :
    ((band (mb b*u) (u^2:ℕ)).card:ℝ) ≤ sqTail b (u^2:ℕ) (u^2:ℕ) u := by
  have hs : band (mb b*u) (u^2:ℕ) ⊆ band (mb b) (u^2:ℕ) := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_band.mp hq
    exact mem_band.mpr ⟨h,(Nat.coprime_mul_iff_right.mp h').1⟩
  rw [sqTail]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => maxUnit_nonneg _ _ _))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (fun q hq => one_square hu hn hq)

end

end PalSieve
