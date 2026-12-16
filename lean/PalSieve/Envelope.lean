import PalSieve.Tail
import PalSieve.Transform

namespace PalSieve

noncomputable section

open Finset RadicalSieve


lemma source_units {b : ℕ} {D Q : ℝ} :
    sourcePairs b D Q ⊆ unitPairs b D Q := by
  intro p hp
  obtain ⟨hd,hq⟩ := mem_product.mp hp
  have h {u : ℕ} {V : ℝ} (hu : u ∈ band (mb b) V) : u ∈ cut b V :=
    mem_cut.mpr ⟨(mem_filter.mp (mem_band.mp hu).1).1,base_unit (mem_band.mp hu).2⟩
  exact mem_product.mpr ⟨h hd,h hq⟩

lemma inverse_size {b : ℕ} {p : Pair} {D Q : ℝ} (hD : 1 ≤ D) (hQ : 1 ≤ Q)
    (hp : p ∈ sourcePairs b D Q) : 1 / (modulus p : ℝ) ≤ 8 / (Q * D^2) := by
  obtain ⟨hd,hq⟩ := mem_product.mp hp
  obtain ⟨hd,_,hd'⟩ := mem_block.mp (mem_band.mp hd).1
  obtain ⟨hq,_,hq'⟩ := mem_block.mp (mem_band.mp hq).1
  have hD' := zero_lt_one.trans_le hD
  have hQ' := zero_lt_one.trans_le hQ
  rw [modulus,Nat.cast_mul,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2*(p.2:ℝ))*(2*(p.1:ℝ))^2 := by gcongr
    _ = _ := by ring

lemma pair_envelope {b : ℕ} {p : Pair} {D Q : ℝ} (hb : 2 ≤ b)
    (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hp : p ∈ sourcePairs b D Q) (x : ℝ) :
    pairError b x p.2 p.1 ≤
      (8 / (Q * D^2)) * ∑ h ∈ nonzeroClasses (modulus p),
        envelope b x (h/(modulus p:ℝ)) := by
  have hm := modulus_pos (unit_subset _ _ _ (source_units hp))
  have hQ' := zero_lt_one.trans_le hQ
  have hs := sum_nonneg (s := nonzeroClasses (modulus p))
    (fun i _ => envelope_nonneg b x (i/(modulus p:ℝ)))
  apply peak_le (mul_nonneg (by positivity) hs)
  rintro ⟨a,y⟩ hz
  have hy : (y:ℝ) ≤ x := (mem_upto.mp (mem_product.mp hz).2).2
  have he : ((p.2:ℝ) * (p.1:ℝ)^2) = modulus p := by rw [modulus,Nat.cast_mul,Nat.cast_pow]
  change |classCount b y (modulus p) a - pop b y / ((p.2:ℝ)*p.1^2)| ≤ _
  rw [he]
  apply (discrepancy_bound hm b y a).trans
  rw [div_eq_inv_mul,← one_div]
  exact mul_le_mul (inverse_size hD hQ hp) (sum_le_sum fun _ _ => envelope_bound hb hy _)
    (by positivity) (by positivity)

lemma unweighted_envelope {b : ℕ} {D Q : ℝ} (hb : 2 ≤ b)
    (hD : 1 ≤ D) (hQ : 1 ≤ Q) (x : ℝ) :
    unweighted b x D Q ≤
      (8 / (Q * D^2)) * ∑ e ∈ source b D Q, envelope b x (fraction e) := by
  have he : unweighted b x D Q = ∑ p ∈ sourcePairs b D Q, pairError b x p.2 p.1 := by
    rw [sourcePairs,sum_product];rfl
  rw [he,source,sum_sigma,mul_sum]
  exact sum_le_sum fun _ hp => pair_envelope hb hD hQ hp x

lemma source_permute (b i j : ℕ) (D Q : ℝ) (k : ℤ) :
    (∑ e ∈ source b D Q, Phi b i ((b:ℝ)^j * (fraction e + shift b k))) =
    ∑ e ∈ source b D Q, Phi b i (fraction e + shift b ((b:ℤ)^j*k)) := by
  have he : shift b ((b:ℤ)^j*k) = ((b^j:ℕ):ℝ)*shift b k := by
    rw [shift,shift,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,mul_div_assoc]
  rw [source,sum_sigma,sum_sigma,he,← Nat.cast_pow]
  apply sum_congr rfl
  intro p hp
  have hu := source_units hp
  have hm := modulus_pos (unit_subset _ _ _ hu)
  have ha := (modulus_unit hu).pow_left j
  exact permute_classes (phi_circular b i) hm ha (nonzero_subset _)
    (fun _ hh => rep_nonzero hm ha hh) (shift b k)

lemma levels_bound {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) {i : ℕ}
    (hi : i ∈ levels b (Real.sqrt x)) : (b:ℝ)^i ≤ Real.sqrt x := by
  apply le_trans _ (depth_low b (root_between hx).1)
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega))
    (Nat.le_of_lt_succ (mem_range.mp hi))

lemma level_budget {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) :
    ((levels b (Real.sqrt x)).card:ℝ) ≤ 2 * logs x := by
  obtain ⟨h,h'⟩ := root_between hx
  exact (card_levels hb h).trans
    (mul_le_mul_of_nonneg_left (logs_mono (zero_lt_one.trans_le h) h') (by norm_num))

theorem sum_envelope {b : ℕ} (hb : 2 ≤ b) {x D Q A : ℝ} (hx : 1 ≤ x)
    (hd : 1 ≤ D) (hq : 1 ≤ Q) (ha : 0 ≤ A)
    (hA : ∀ (i : ℕ) (k : ℤ), (b : ℝ)^i ≤ Real.sqrt x →
      raw b D Q (shift b k) (Phi b i) ≤ A) :
    (∑ e ∈ source b D Q, envelope b x (fraction e)) ≤
      (mb b:ℝ) * ((2*logs x) * ((b:ℝ)^2 * ((2*logs x) * (A * (Q*D^2))))) := by
  have hd' := zero_lt_one.trans_le hd
  have hq' := zero_lt_one.trans_le hq
  have hl := logs_pos hx
  unfold envelope
  rw [sum_comm]
  apply sum_budget _ (by rw [card_range]) (by positivity)
  intro k _
  rw [sum_comm]
  apply sum_budget _ (level_budget hb hx) (by positivity)
  intro L hL
  unfold levelBound
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs : range (L+1) ⊆ levels b (Real.sqrt x) :=
    range_mono (show L+1 ≤ depth b (Real.sqrt x)+1 from mem_range.mp hL)
  apply sum_budget _ ((Nat.cast_le.mpr (card_le_card hs)).trans (level_budget hb hx))
    (by positivity)
  intro i hi
  rw [source_permute]
  exact (div_le_iff₀ (by positivity)).mp
    (hA i _ (levels_bound hb hx (hs hi)))

theorem unweighted_all {b : ℕ} (hb : 2 ≤ b) {x D Q A : ℝ} (hx : 1 ≤ x)
    (hd : 1 ≤ D) (hq : 1 ≤ Q) (ha : 0 ≤ A)
    (hA : ∀ (i : ℕ) (k : ℤ), (b : ℝ)^i ≤ Real.sqrt x →
      raw b D Q (shift b k) (Phi b i) ≤ A) :
    unweighted b x D Q ≤ 32*(b:ℝ)^2*mb b * (logs x ^ 2 * A) := by
  have hd' := zero_lt_one.trans_le hd
  have hq' := zero_lt_one.trans_le hq
  apply (unweighted_envelope hb hd hq x).trans
  apply (mul_le_mul_of_nonneg_left (sum_envelope hb hx hd hq ha hA) (by positivity)).trans_eq
  field_simp
  ring

end

end PalSieve
