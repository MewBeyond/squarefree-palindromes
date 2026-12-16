import PalSieve.Truncation

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma square_crt (b y a : ℕ) {q d : ℕ} (hqd : q.Coprime d) :
    sqIn b y q a d =
    classCount b y (q * d ^ 2) (Nat.chineseRemainder (hqd.pow_right 2) a 0) := by
  let z := Nat.chineseRemainder (hqd.pow_right 2) a 0
  have hs : ((members b y q a).filter fun n => d ^ 2 ∣ n) =
      members b y (q * d^2) z := by
    ext n
    rw [mem_filter,mem_members,mem_members,and_assoc,← Nat.modEq_zero_iff_dvd]
    apply and_congr_right
    intro _
    exact ⟨fun h => Nat.chineseRemainder_modEq_unique _ h.1 h.2,fun h => by
      obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (hqd.pow_right 2)).mpr h
      exact ⟨h₁.trans z.property.1,h₂.trans z.property.2⟩⟩
  rw [sqIn,hs]
  rfl

lemma term_pair {b y q d : ℕ} (a : ℕ) {x : ℝ} (hy : y ∈ upto x)
    (hq : 0 < q) (hd : 0 < d) (hqd : q.Coprime d) :
    termError b y q a d ≤ pairError b x q d := by
  rw [termError,square_crt b y a hqd]
  have ht := Nat.chineseRemainder_lt_mul (hqd.pow_right 2) a 0 hq.ne' (pow_ne_zero 2 hd.ne')
  exact le_maxAll ht hy (fun c z =>
    |classCount b z (q*d^2) c - pop b z / ((q : ℝ)*d^2)|)

theorem pair_to_fourier (b : ℕ) (x Q D : ℝ) : pairBlock b x Q D ≤ unweighted b x D Q := by
  rw [unweighted, sum_comm]
  apply sum_le_sum
  intro q hq
  have hp := (mem_block.mp (mem_band.mp hq).1).1
  apply maxUnit_le (sum_nonneg fun _ _ => pairError_nonneg _ _ _ _)
  intro a y _ hy
  have hd {d} (h : d ∈ band (q * mb b) D) :=
    Nat.coprime_mul_iff_right.mp (mem_band.mp h).2
  refine (sum_le_sum (g := pairError b x q) (fun d h =>
    term_pair a hy hp (mem_block.mp (mem_band.mp h).1).1 (hd h).1.symm)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_band.mpr ⟨(mem_band.mp h).1,(hd h).2⟩)
    (fun _ _ _ => pairError_nonneg _ _ _ _)

lemma band_main {b q y : ℕ} {x Q D : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hy : (y : ℝ) ≤ x) (hQ : 0 < Q) (hD : 0 < D) (hq : q ∈ block Q) :
    (∑ d ∈ band (q * mb b) D, pop b y / ((q : ℝ) * d^2)) ≤
      32 * b * Real.sqrt x / (Q * D) := by
  obtain ⟨hq0,_,hq2⟩ := mem_block.mp hq
  have hx' := zero_lt_one.trans_le hx
  calc
    _ ≤ D * (4 * b * Real.sqrt x / (Q/2 * (D/2)^2)) := by
      apply sum_budget _ (card_band _ hD.le) (by positivity)
      intro d hd
      obtain ⟨hd0,_,hd2⟩ := mem_block.mp (mem_band.mp hd).1
      apply div_le_div₀ (by positivity) (population hb hx hy) (by positivity)
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by positivity) (by positivity)
    _ = _ := by field_simp; ring

theorem pair_to_tail {b : ℕ} {x Q D : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hQ : 0 < Q) (hD : 0 < D) :
    pairBlock b x Q D ≤ sqTail b x Q D + 32 * b * Real.sqrt x / D := by
  have hx' := zero_lt_one.trans_le hx
  let M := 32 * b * Real.sqrt x / (Q * D)
  have hm : 0 ≤ M := by unfold M; positivity
  let f (q : ℕ) := maxUnit x q fun a y => ∑ d ∈ band (q * mb b) D, sqIn b y q a d
  calc
    _ ≤ ∑ q ∈ band (mb b) Q, (f q + M) := by
      apply sum_le_sum
      intro q hq
      apply peak_le (add_nonneg (maxUnit_nonneg _ _ _) hm)
      rintro ⟨a,y⟩ hz
      obtain ⟨ha,hy⟩ := mem_product.mp hz
      obtain ⟨ha,hg⟩ := mem_filter.mp ha
      refine le_trans (sum_le_sum (g := fun d =>
        sqIn b y q a d + pop b y / ((q : ℝ)*d^2)) (fun d _ => ?_)) ?_
      · apply (abs_sub _ _).trans
        rw [abs_of_nonneg (sqIn_nonneg _ _ _ _ _),
          abs_of_nonneg (div_nonneg (pop_nonneg _ _) (by positivity))]
      · rw [sum_add_distrib]
        exact add_le_add (le_maxUnit (mem_range.mp ha) hg hy
          (fun z w => ∑ d ∈ band (q * mb b) D, sqIn b w q z d))
          (band_main hb hx (mem_upto.mp hy).2 hQ hD (mem_band.mp hq).1)
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add le_rfl
      exact (sum_budget _ (card_band _ hQ.le) hm (fun _ _ => le_rfl)).trans_eq
        (by unfold M; field_simp)

def localBlock (b : ℕ) (x : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  maxUnit x q fun a y => ∑ d ∈ band (q * mb b) D, termError b y q a d

lemma bias_blocks {b q : ℕ} {x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x)
    (hq : 0 < q) (hg : q.Coprime (mb b)) :
    maxUnit x q (fun a y => bias b y q a) ≤
      (∑ i ∈ levels 2 (Real.sqrt x), localBlock b x q (width (Real.sqrt x) i))
      + 8 * b / (q : ℝ) := by
  apply peak_le (add_nonneg (sum_nonneg (fun _ _ => maxUnit_nonneg _ _ _)) (by positivity))
  rintro ⟨a,y⟩ hz
  obtain ⟨ha,hy⟩ := mem_product.mp hz
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  apply (bias_bound hb hx (mem_upto.mp hy).2 hq hg ha').trans
  apply add_le_add_right
  let u (i : ℕ) := band (q * mb b) (width (Real.sqrt x) i)
  refine (sum_cover _ (levels 2 (Real.sqrt x)) u
    (f := termError b y q a) (fun _ => abs_nonneg _) ?_).trans ?_
  · intro d hd
    obtain ⟨hd,hg'⟩ := mem_cut.mp hd
    obtain ⟨i,hi,hd⟩ := dyadic_cover hd
    exact ⟨i,hi,mem_band.mpr ⟨hd,hg'⟩⟩
  · apply sum_le_sum
    intro i _
    exact le_maxUnit (mem_range.mp ha) ha' hy (fun z w => ∑ d ∈ u i, termError b w q z d)

lemma bias_band {b : ℕ} {x Q M : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hq : 1 ≤ Q)
    (hm : 0 ≤ M) (hu : ∀ D : ℝ, 1 ≤ D → D ≤ Real.sqrt x → pairBlock b x Q D ≤ M) :
    (∑ q ∈ band (mb b) Q, maxUnit x q fun a y => bias b y q a)
      ≤ 2 * logs x * M + 16 * b := by
  have hq0 := zero_lt_one.trans_le hq
  apply le_trans (sum_le_sum (fun q h =>
    bias_blocks hb hx (mem_block.mp (mem_band.mp h).1).1 (mem_band.mp h).2))
  rw [sum_add_distrib,sum_comm]
  apply add_le_add
  · exact sum_budget _ ((card_levels (le_refl 2) (root_between hx).1).trans
      (mul_le_mul_of_nonneg_left (logs_mono (zero_lt_one.trans_le (root_between hx).1)
        (root_between hx).2) (by norm_num))) hm
      (fun i hi => hu _ (one_le_width (root_between hx).1 hi) (width_le (Real.sqrt_nonneg x) i))
  · calc
      _ ≤ Q * (16 * b / Q) := by
        apply sum_budget _ (card_band _ hq0.le) (by positivity)
        intro q h
        obtain ⟨hp,_,h'⟩ := mem_block.mp (mem_band.mp h).1
        rw [div_le_div_iff₀ (by positivity) hq0]
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
      _ = _ := by field_simp

theorem distribution_blocks {b : ℕ} {x Q M : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hq : 1 ≤ Q)
    (hm : 0 ≤ M) (hu : ∀ R D : ℝ, 1 ≤ R → R ≤ Q → 1 ≤ D → D ≤ Real.sqrt x →
      pairBlock b x R D ≤ M) :
    distribution b x Q ≤ 2 * logs Q * (2 * logs x * M + 16 * b) := by
  have := logs_pos hx
  exact sum_bands hq (fun _ => maxUnit_nonneg _ _ _) (by positivity)
    (fun R hr hR => bias_band hb hx hr hm (fun D => hu R D hr hR))

end

end PalSieve
