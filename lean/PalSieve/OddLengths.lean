import PalSieve.Complete
import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open scoped Classical

def oddLengths (b y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter fun n => Pal b n ∧ Nat.log b n % 2 = 0

lemma odd_members {b : ℕ} (hb : 2 ≤ b) (y : ℕ) :
    pals b y = units (mb b) (oddLengths b y) := by
  ext n
  simp only [pals,units,oddLengths,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hn,hy⟩,hp,hg⟩
    refine ⟨⟨⟨hn,hy⟩,hp,?_⟩,hg⟩
    by_contra h
    let v := Nat.log b n / 2
    have hv : 2*v+1 = Nat.log b n := by unfold v;omega
    have hf : n ∈ frames b (2*v+1) := by
      rw [hv,mem_frames]
      exact ⟨Nat.lt_pow_succ_log_self hb n,hp⟩
    have he := Nat.eq_one_of_dvd_coprimes hg (even_frame_dvd hb v hf) (plus_dvd_mb hb)
    omega
  · rintro ⟨⟨hn,hp,_⟩,hg⟩
    exact ⟨hn,hp,hg⟩

lemma truncation_level {b : ℕ} (hb : 2 ≤ b) (y L : ℕ) :
    (oddLengths b y).filter (fun n => Nat.log b n / 2 = L) =
      truncated b L y (Ico 1 b) := by
  ext n
  rw [oddLengths,truncated,mem_filter,mem_filter,mem_Icc,mem_filter,mem_Ico]
  have hp : 0 < b^(2*L) := pow_pos (by omega) _
  constructor
  · rintro ⟨⟨⟨hn,hy⟩,hf,he⟩,hl⟩
    have h : Nat.log b n = 2*L := by omega
    have hm : n ∈ frames b (2*L) := by
      rw [← h,mem_frames];exact ⟨Nat.lt_pow_succ_log_self hb _,hf⟩
    refine ⟨hm,⟨?_, frame_digit hb hm⟩,hy⟩
    rw [Nat.le_div_iff_mul_le hp, one_mul,← h]
    exact Nat.pow_log_le_self b (by omega)
  · rintro ⟨hm,⟨hl,_⟩,hy⟩
    rw [Nat.le_div_iff_mul_le hp,one_mul] at hl
    obtain ⟨ht,hp'⟩ := mem_frames.mp hm
    have hn := Nat.log_eq_of_pow_le_of_lt_pow hl ht
    exact ⟨⟨⟨hp.trans_le hl,hy⟩,by rw [Pal,hn];exact hp',by omega⟩,by omega⟩

lemma odd_split {b : ℕ} (hb : 2 ≤ b) {y : ℕ} {x : ℝ} (hy : (y : ℝ) ≤ x) (α : ℝ) :
    characterSum (oddLengths b y) α =
      ∑ L ∈ levels b (Real.sqrt x), characterSum (truncated b L y (Ico 1 b)) α := by
  have h (n) (hn : n ∈ oddLengths b y) :
      Nat.log b n / 2 ∈ levels b (Real.sqrt x) := by
    obtain ⟨hn,_,he⟩ := mem_filter.mp hn
    obtain ⟨hn,hy'⟩ := mem_Icc.mp hn
    have ht : (b^(Nat.log b n / 2))^2 ≤ y := by
      rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)]
      exact (Nat.pow_log_le_self _ (by omega)).trans hy'
    have h' : ((b^(Nat.log b n/2) : ℕ) : ℝ) ≤ Real.sqrt x :=
      Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast ht :
        ((b^(Nat.log b n/2) : ℕ) : ℝ)^2 ≤ y) hy)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hb (Nat.le_floor h')))
  rw [characterSum,← sum_fiberwise_of_maps_to h]
  simp_rw [truncation_level hb]
  rfl

theorem incomplete_sum {b : ℕ} (hb : 2 ≤ b) {y : ℕ} {x : ℝ}
    (hy : (y : ℝ) ≤ x) (α : ℝ) :
    ‖characterSum (oddLengths b y) α‖ ≤
      ∑ L ∈ levels b (Real.sqrt x), levelBound b L α := by
  rw [odd_split hb hy]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => truncate_bound hb _ _ _ _)

end

end PalSieve
