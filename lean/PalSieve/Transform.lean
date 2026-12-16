import PalSieve.OddLengths
import PalSieve.Orthogonal
import PalSieve.Reduction

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma residue_test {m : ℕ} (hm : 0 < m) (n a : ℕ) :
    (∑ h ∈ range m, phase (-((a : ℝ)*(h/(m:ℝ)))) * phase (n*(h/(m:ℝ)))) =
      if n ≡ a [MOD m] then (m:ℂ) else 0 := by
  have he (h : ℕ) : phase (-((a : ℝ)*(h/(m:ℝ)))) * phase (n*(h/(m:ℝ))) =
      phase ((((n:ℤ)-a:ℤ):ℝ)*(h/(m:ℝ))) := by
    rw [← phase_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    congr 1;ring
  simp_rw [he]
  have h : m ∣ ((n:ℤ)-a).natAbs ↔ n ≡ a [MOD m] := by
    rw [← Int.natCast_dvd,← Nat.modEq_iff_dvd,Nat.ModEq.comm]
  simp only [orthogonality _ hm,h]

def additive (s : Finset ℕ) (m a : ℕ) (x : ℝ) :=
  characterSum (s.filter fun n => n ≡ a [MOD m]) x

lemma inverse_transform {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (a : ℕ) (x : ℝ) :
    (m:ℂ)*additive s m a x =
    ∑ h ∈ range m, phase (-((a:ℝ)*(h/(m:ℝ)))) * characterSum s (h/(m:ℝ)+x) := by
  unfold additive characterSum
  simp only [mul_add,phase_add,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,residue_test hm,ite_mul,zero_mul,sum_filter]

lemma range_partition {m : ℕ} (hm : 0 < m) : range m = insert 0 (nonzeroClasses m) := by
  ext i
  rw [mem_range,mem_insert,nonzeroClasses,mem_Ico]
  omega

lemma character_zero (s : Finset ℕ) : characterSum s 0 = (s.card : ℂ) := by
  simp [characterSum,phase_zero]

lemma discrepancy_bound {m : ℕ} (hm : 0 < m) (b y a : ℕ) :
    |classCount b y m a - pop b y / m| ≤
      (∑ h ∈ nonzeroClasses m, ‖characterSum (pals b y) (h/(m:ℝ))‖) / (m:ℝ) := by
  have h := inverse_transform hm (pals b y) a 0
  rw [range_partition hm,sum_insert (by simp [nonzeroClasses]),
    additive,character_zero] at h
  simp only [Nat.cast_zero,zero_div,mul_zero,neg_zero,phase_zero,one_mul,
    character_zero,add_zero] at h
  have hc : ((classCount b y m a : ℝ) : ℂ) = additive (pals b y) m a 0 := by
    rw [additive,character_zero,classCount,members,Complex.ofReal_natCast]
  rw [additive,character_zero] at hc
  rw [← hc] at h
  rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    ← abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),mul_sub,mul_div_cancel₀ _ (by positivity),← Real.norm_eq_abs,
    ← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
    pop,Complex.ofReal_natCast,h,add_sub_cancel_left]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [norm_mul,phase_norm,one_mul])

lemma split_units {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (x : ℝ) :
    characterSum (units m s) x = ∑ a ∈ units m (range m), additive s m a x := by
  have hg (n : ℕ) : (n%m).Coprime m ↔ n.Coprime m := by
    rw [Nat.Coprime,Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
  have h (n) (hn : n ∈ units m s) : n%m ∈ units m (range m) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hm),(hg n).mpr (mem_filter.mp hn).2⟩
  rw [characterSum,← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha,hg'⟩ := mem_filter.mp ha
  have he : (units m s).filter (fun n => n%m = a) =
      s.filter (fun n => n ≡ a [MOD m]) := by
    ext n
    simp only [units,mem_filter,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp ha)]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(hg n).mp (h.2.symm ▸ hg')⟩,h.2⟩⟩
  rw [he]
  rfl

lemma units_norm {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (x : ℝ) :
    ‖characterSum (units m s) x‖ ≤ ∑ h ∈ range m, ‖characterSum s (h/(m:ℝ)+x)‖ := by
  rw [split_units hm]
  apply (norm_sum_le _ _).trans
  have hcard : ((units m (range m)).card : ℝ) ≤ m :=
    Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
  refine (sum_budget _ hcard
    (show 0 ≤ (∑ h ∈ range m, ‖characterSum s (h/(m:ℝ)+x)‖) / (m:ℝ) by positivity)
    ?_).trans_eq (mul_div_cancel₀ _ (by positivity))
  intro a _
  rw [le_div_iff₀ (by positivity),mul_comm,← Complex.norm_natCast,← norm_mul,
    inverse_transform hm,Complex.norm_natCast]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [norm_mul,phase_norm,one_mul])

def envelope (b : ℕ) (x α : ℝ) : ℝ :=
  ∑ k ∈ range (mb b), ∑ L ∈ levels b (Real.sqrt x), levelBound b L (α+shift b k)

lemma envelope_nonneg (b : ℕ) (x α : ℝ) : 0 ≤ envelope b x α :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => phi_nonneg _ _ _)

theorem envelope_bound {b y : ℕ} {x : ℝ} (hb : 2 ≤ b) (hy : (y : ℝ) ≤ x) (α : ℝ) :
    ‖characterSum (pals b y) α‖ ≤ envelope b x α := by
  rw [odd_members hb]
  apply (units_norm (mb_pos hb) _ _).trans
  apply sum_le_sum
  intro k _
  rw [add_comm,shift,Int.cast_natCast]
  exact incomplete_sum hb hy _

end

end PalSieve
