import PalSieve.Basics
import Radical.Rows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def sqDivs (D : ℝ) (z : ℤ) : Finset ℕ :=
  (block D).filter fun d => z ≠ 0 ∧ d ^ 2 ∣ z.natAbs

def sqCount (D : ℝ) (z : ℤ) : ℝ := (sqDivs D z).card

lemma sqCount_nonneg (D : ℝ) (z : ℤ) : 0 ≤ sqCount D z := Nat.cast_nonneg _

lemma sqCount_le (D : ℝ) (z : ℤ) : sqCount D z ≤ tau z.natAbs := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨_,hn,hq⟩ := mem_filter.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) hq,
    (Int.natAbs_pos.mpr hn).ne'⟩

lemma rad_mul_square {d m : ℕ} (h : d ^ 2 ∣ m) : rad m * d ≤ m := by
  obtain ⟨n,rfl⟩ := h
  calc
    _ ≤ rad (d^2) * rad n * d := Nat.mul_le_mul_right d (rad_mul_le _ _)
    _ ≤ d * n * d := by rw [rad_pow d (by decide : 2 ≠ 0)]; gcongr <;> apply rad_le
    _ = _ := by ring

lemma small_rad {D T : ℝ} (hd : 0 < D) {z : ℤ} (hz : |(z : ℝ)| ≤ T)
    (h : (sqDivs D z).Nonempty) :
    z ≠ 0 ∧ 1 ≤ 2 * T / D ∧ (rad z.natAbs : ℝ) ≤ 2 * T / D := by
  obtain ⟨d,hh⟩ := h
  obtain ⟨hh,hn,hq⟩ := mem_filter.mp hh
  have hr : (1 : ℝ) ≤ rad z.natAbs := by
    exact_mod_cast (show 1 ≤ rad z.natAbs from rad_pos (Int.natAbs_pos.mpr hn).ne')
  have hl : (rad z.natAbs : ℝ) * d ≤ T :=
    le_trans (by exact_mod_cast rad_mul_square hq :
      (rad z.natAbs : ℝ) * d ≤ (z.natAbs : ℝ)) ((natAbs_real z).le.trans hz)
  have hD := (mem_block.mp hh).2.2
  have h' : (rad z.natAbs : ℝ) ≤ 2 * T / D :=
    (le_div_iff₀ hd).mpr (by nlinarith)
  exact ⟨hn,hr.trans h',h'⟩

def ap (u A : ℤ) (t : ℕ) : ℤ := u + A * t

lemma ap_shift (u A : ℤ) (t j : ℕ) :
    ap u A j * 1 + A * ((t : ℤ) - j) = ap u A t := by
  unfold ap
  ring

lemma close_indices {P : ℝ} (hp : 0 < P) {i j : ℕ}
    (he : ⌊(i : ℝ) / P⌋₊ = ⌊(j : ℝ) / P⌋₊) :
    |(((i : ℤ) - j : ℤ) : ℝ)| ≤ P := by
  push_cast
  have pair (a b : ℕ) (h : ⌊(a : ℝ) / P⌋₊ = ⌊(b : ℝ) / P⌋₊) :
      (a : ℝ) ≤ b + P := by
    have ha := Nat.lt_floor_add_one ((a : ℝ) / P)
    rw [h] at ha
    have hb := Nat.floor_le (by positivity : 0 ≤ (b : ℝ) / P)
    have ht : (a : ℝ) / P ≤ (b : ℝ) / P + 1 := by linarith
    field_simp at ht
    linarith
  exact abs_le.mpr ⟨by linarith [pair j i he.symm], by linarith [pair i j he]⟩

/-- Distinct contributing positions in any interval of length P. -/
lemma short_positions (hV : TruncatedVojtaMovingTargets) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℕ, ∀ (D W P : ℝ) (u A : ℤ) (s : Finset ℕ),
      0 < D → 1 ≤ W → 1 ≤ P → P ≤ W ^ 2 → P * 2 * W ^ l ≤ D →
      Int.gcd u A = 1 → |(A : ℝ)| ≤ W ^ 2 →
      (∀ t ∈ s, |(ap u A t : ℝ)| ≤ W ^ 2) →
      (∀ i ∈ s, ∀ j ∈ s, |(((i : ℤ) - j : ℤ) : ℝ)| ≤ P) →
      (∀ i ∈ s, (sqDivs D (ap u A i)).Nonempty) → s.card ≤ K := by
  obtain ⟨K,hK⟩ := moving_target_rows hV hl
  refine ⟨K, ?_⟩
  intro D W P u A s hd hw hp hpw hpd hg hA hf hclose hs
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => |(ap u A i : ℝ)|) h
  let T := ht (ap u A j) A
  have hT : T ≤ W ^ 2 := ht_le (hf _ hj) hA
  have hgood (i) (hi : i ∈ s) := small_rad hd
    ((hmax _ hi).trans (ht_left (ap u A j) A)) (hs _ hi)
  have hprim : (ap u A j).gcd A = 1 := by rw [ap, Int.gcd_add_mul_left_left, hg]
  apply hK s (fun _ => 1) (fun t => (t : ℤ) - j) (ap u A j) A W P (2 * T / D)
    hw hp (hgood j hj).2.1 hprim hT hpw
  · have hT0 : 0 ≤ T := (abs_nonneg _).trans (ht_left _ _)
    change P * (2 * T / D) * W ^ l ≤ T
    calc
      _ = (P * 2 * W ^ l) * T / D := by ring
      _ ≤ D * T / D := by gcongr
      _ = T := by field_simp
  · intro i _ k _ he
    simpa using he.symm
  · intro i hi
    have hi' := hgood i hi
    refine ⟨Int.gcd_one_left _, ht_le (by simpa using hp) (hclose _ hi _ hj), ?_, ?_⟩
    · rw [ap_shift]; exact hi'.1
    · rw [ap_shift]; exact hi'.2.2

lemma sqCount_uniform {C ρ : ℝ} (hC : 0 < C) (hr : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → ∀ z : ℤ, |(z : ℝ)| ≤ X ^ C →
      ∀ D : ℝ, sqCount D z ≤ K * X ^ ρ := by
  obtain ⟨K,hK,h⟩ := divisor_bound (div_pos hr hC)
  refine ⟨K,hK,?_⟩
  intro X hX z hz D
  have hx : 0 < X := by linarith
  by_cases h0 : z = 0
  · simp [h0, sqCount, sqDivs]
    positivity
  rw [← natAbs_real] at hz
  calc
    _ ≤ _ := (sqCount_le D z).trans (h _ (Int.natAbs_pos.mpr h0).ne')
    _ ≤ K * (X ^ C) ^ (ρ / C) := by gcongr
    _ = _ := by rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hC.ne']

lemma step_le {H : ℕ} {Z : ℝ} {u A : ℤ} (hH : 1 < H)
    (h : ∀ t ∈ range H, |(ap u A t : ℝ)| ≤ Z) : |(A : ℝ)| ≤ 2 * Z := by
  have h₀ := abs_le.mp (h 0 (mem_range.mpr (by omega)))
  have h₁ := abs_le.mp (h 1 (mem_range.mpr hH))
  simp only [ap, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one, Int.cast_add]
    at h₀ h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma short_count (hV : TruncatedVojtaMovingTargets) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (D W P : ℝ) (u A : ℤ) (H : ℕ),
      0 < D → 1 ≤ W → 0 < P → P ≤ W ^ 2 → P * 2 * W ^ l ≤ D →
      Int.gcd u A = 1 → (∀ t ∈ range H, 2 * |(ap u A t : ℝ)| ≤ W ^ 2) →
      (((range H).filter fun i => (sqDivs D (ap u A i)).Nonempty).card : ℝ)
        ≤ K * (1 + H / P) := by
  classical
  obtain ⟨K,hK⟩ := short_positions hV hl
  refine ⟨(K : ℝ) + 1, by simp, ?_⟩
  intro D W P u A H hd hw hp hpw hpd hg hf
  let s := (range H).filter fun i => (sqDivs D (ap u A i)).Nonempty
  have htriv : (s.card : ℝ) ≤ H := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_range H).le
  have hc : 1 ≤ (K : ℝ) + 1 := by simp
  have hp0 : (0 : ℝ) ≤ H / P := by positivity
  by_cases small : H ≤ 1 ∨ P < 1
  · apply htriv.trans
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hc)
    rcases small with h|h
    · have : (H : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    · have : (H : ℝ) ≤ H / P := (le_div_iff₀ hp).mpr
        (mul_le_of_le_one_right (by positivity) h.le)
      linarith
  push Not at small
  have hstep := step_le (u := u) (A := A) (Z := W^2 / 2) small.1
    (fun i hi => by linarith [hf i hi])
  let T := range (⌊(H : ℝ) / P⌋₊ + 1)
  let sets := fun k : ℕ => s.filter fun i : ℕ => ⌊(i : ℝ) / P⌋₊ = k
  have cover (i) (hi : i ∈ s) : ∃ k ∈ T, i ∈ sets k := by
    refine ⟨⌊(i : ℝ) / P⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_), mem_filter.mpr ⟨hi,rfl⟩⟩
    have hii := (mem_range.mp (mem_filter.mp hi).1).le
    gcongr
  have ht : (T.card : ℝ) ≤ 1 + H / P := by
    simp only [T,card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le hp0]
  have hcK : ∀ k ∈ T, (∑ _ ∈ sets k, (1 : ℝ)) ≤ (K : ℝ) + 1 := by
    intro k _
    have hm {i} (hi : i ∈ sets k) := mem_filter.mp (mem_filter.mp hi).1
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply Nat.cast_le.mpr
    apply hK D W P u A (sets k) hd hw small.2 hpw hpd hg (by linarith)
    · intro i hi
      linarith [hf i (hm hi).1, abs_nonneg (ap u A i : ℝ)]
    · intro i hi j hj
      exact close_indices hp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · exact fun i hi => (hm hi).2
  rw [mul_comm]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    (sum_cover s T sets (fun _ => zero_le_one) cover).trans (sum_budget T ht (by positivity) hcK)

lemma ap_budget {D H U : ℝ} (hd : 0 < D) (hu : 1 ≤ U) :
    (1 + H / (D / (2 * U))) * U ≤ 2 * U ^ 2 * (1 + H / D) := by
  have hu0 := zero_lt_one.trans_le hu
  rw [div_div_eq_mul_div]
  field_simp
  nlinarith

/-- Proposition 2(a). Both zero values and the single-term case are allowed. -/
theorem progression_tail (hV : TruncatedVojtaMovingTargets) {C η : ℝ}
    (hc : 1 ≤ C) (he : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (X D : ℝ) (u A : ℤ) (H : ℕ),
      2 ≤ X → 1 ≤ D → D ≤ X ^ (2 * C) → Int.gcd u A = 1 →
      (∀ t ∈ range H, |(ap u A t : ℝ)| ≤ X ^ C) →
      (∑ t ∈ range H, sqCount D (ap u A t)) ≤ B * X ^ η * (1 + H / D) := by
  classical
  let ρ := η / 2
  have hc0 := zero_lt_one.trans_le hc
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨L,hL,hdiv⟩ := sqCount_uniform hc0 hr
  obtain ⟨K,hK,hcount⟩ := short_count hV (div_pos hr hc0)
  have hk := zero_lt_one.trans_le hK
  refine ⟨K * L * 2,by positivity,?_⟩
  intro X D u A H hx hd hdx hg hf
  have hx1 : 1 ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hd0 := zero_lt_one.trans_le hd
  let W := X ^ C
  let U := X ^ ρ
  let P := D / (2 * U)
  have hw : 2 ≤ W := hx.trans (Real.self_le_rpow_of_one_le hx1 hc)
  have hu : 1 ≤ U := Real.one_le_rpow hx1 hr.le
  have hu0 := zero_lt_one.trans_le hu
  have hW : W ^ (ρ / C) = U := by
    unfold W U
    rw [← Real.rpow_mul hx0.le,mul_div_cancel₀ _ hc0.ne']
  have hx2 : X ^ (2 * C) = W ^ 2 := by
    unfold W
    rw [mul_comm, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hp : P ≤ W ^ 2 :=
    (div_le_self hd0.le (by linarith : 1 ≤ 2 * U)).trans (hdx.trans hx2.le)
  have hlen : P * 2 * W ^ (ρ / C) ≤ D := by
    rw [hW]; unfold P; exact le_of_eq (by field_simp)
  have hbig (t) (ht : t ∈ range H) : 2 * |(ap u A t : ℝ)| ≤ W ^ 2 := by
    have ht' : |(ap u A t : ℝ)| ≤ W := hf t ht
    nlinarith
  let s := (range H).filter fun i => (sqDivs D (ap u A i)).Nonempty
  have hs : (s.card : ℝ) ≤ K * (1 + H / P) :=
    hcount D W P u A H hd0 (by linarith) (by unfold P; positivity) hp hlen hg hbig
  have hu2 : U ^ 2 = X ^ η := by
    unfold U ρ
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  calc
    _ = ∑ t ∈ s, sqCount D (ap u A t) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht ht'
      have : ¬ (sqDivs D (ap u A t)).Nonempty :=
        fun h => ht' (mem_filter.mpr ⟨ht,h⟩)
      simp [sqCount, not_nonempty_iff_eq_empty.mp this]
    _ ≤ K * (1 + H / P) * (L * U) := sum_budget s hs (by positivity)
      (fun t ht => hdiv X hx _ (hf t (mem_filter.mp ht).1) D)
    _ = K * L * ((1 + H / P) * U) := by ring
    _ ≤ K * L * (2 * U ^ 2 * (1 + H / D)) :=
      mul_le_mul_of_nonneg_left (ap_budget hd0 (H := H) hu) (by positivity)
    _ = _ := by rw [hu2]; ring

end

end PalSieve
