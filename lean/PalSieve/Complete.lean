import PalSieve.Frames

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def characterSum (s : Finset ℕ) (x : ℝ) := ∑ n ∈ s, phase (n*x)

def lead (b L : ℕ) : ℕ := 1 + b^(2*L)

lemma wrap_phase (b L a u : ℕ) (x : ℝ) :
    phase (wrap b (2*L) a u * x) =
      phase (a * (lead b (L+1)*x)) * phase (u*(b*x)) := by
  rw [← phase_add]
  unfold wrap lead
  push_cast
  rw [show 2*(L+1) = 2*L+2 by omega]
  congr 1
  ring

lemma frame_char {b : ℕ} (hb : 2 ≤ b) (L : ℕ) (x : ℝ) :
    characterSum (frames b (2*(L+1))) x =
      digitSum b (lead b (L+1)*x) * characterSum (frames b (2*L)) (b*x) := by
  rw [characterSum,show 2*(L+1) = 2*L+2 by omega, frame_sum hb, digitSum,characterSum]
  simp only [wrap_phase,sum_mul,mul_sum]
  exact sum_comm

lemma piece_head (b L : ℕ) (x : ℝ) :
    piece b (L+2) 0 (L+1) x =
      digitSum b (lead b (L+1)*(b*x)) * piece b (L+1) 0 L (b*x) := by
  rw [piece, prod_range_succ',mul_comm,piece]
  apply congrArg₂ (· * ·)
  · have he : weight b (L+2) (0+0+1) = lead b (L+1) * b := by
      rw [weight,lead,show 2*(L+2)-(0+0+1) = 2*(L+1)+1 by omega,pow_succ b (2*(L+1))]
      simp only [zero_add,pow_one,add_mul,one_mul]
    rw [he,Nat.cast_mul,mul_assoc]
  · apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [zero_add,zero_add,show i+1+1 = 1+(i+1) by omega,
      weight_move b (by omega : 1+(i+1) ≤ L+2),pow_one]
    simp only [show L+2-1=L+1 by omega,Nat.cast_mul]
    rw [mul_comm (b : ℝ),mul_assoc]

lemma complete_char {b : ℕ} (hb : 2 ≤ b) (L : ℕ) (x : ℝ) :
    characterSum (frames b (2*L)) (b*x) =
      piece b (L+1) 0 L x * digitSum b ((b:ℝ)^(L+1)*x) := by
  induction L generalizing x with
  | zero => simp [frames_zero,characterSum,piece,digitSum]
  | succ L ih =>
    rw [frame_char hb,ih (b*x),piece_head,← mul_assoc,pow_succ _ (L+1),mul_assoc _ (b:ℝ)]

lemma complete_bound {b : ℕ} (hb : 2 ≤ b) (L : ℕ) (x : ℝ) :
    ‖characterSum (frames b (2*L)) (b*x)‖ ≤ (b : ℝ)*Phi b (L+1) x := by
  rw [complete_char hb,norm_mul,phi_eq (by omega : 0 < b),Nat.add_sub_cancel,mul_comm]
  exact mul_le_mul_of_nonneg_right (digitSum_bound b _) (norm_nonneg _)

def truncated (b L y : ℕ) (s : Finset ℕ) :=
  (frames b (2*L)).filter fun n => n / b^(2*L) ∈ s ∧ n ≤ y

def slice (b L y a : ℕ) (x : ℝ) :=
  ∑ u ∈ frames b (2*L), if wrap b (2*L) a u ≤ y then phase (wrap b (2*L) a u*x) else 0

lemma truncate_split {b : ℕ} (hb : 2 ≤ b) (L y : ℕ) (s : Finset ℕ) (x : ℝ) :
    characterSum (truncated b (L+1) y s) x =
      ∑ a ∈ range b, if a ∈ s then slice b L y a x else 0 := by
  rw [characterSum,truncated,sum_filter,show 2*(L+1) = 2*L+2 by omega,frame_sum hb]
  apply sum_congr rfl
  intro a ha
  change (∑ u ∈ frames b (2*L), if wrap b (2*L) a u / b^(2*L+2) ∈ s ∧
    wrap b (2*L) a u ≤ y then phase (wrap b (2*L) a u*x) else 0) = _
  by_cases ha' : a ∈ s
  · rw [if_pos ha',slice]
    apply sum_congr rfl
    intro u hu
    simp [wrap_high hb (mem_range.mp ha) (mem_frames.mp hu).1, ha']
  · rw [if_neg ha']
    apply sum_eq_zero
    intro u hu
    simp [wrap_high hb (mem_range.mp ha) (mem_frames.mp hu).1,ha']

lemma slice_full {b L a y : ℕ} (hb : 2 ≤ b) (ha : a < b)
    (h : a < y / b^(2*L+2)) (x : ℝ) :
    ‖slice b L y a x‖ ≤ (b:ℝ) * Phi b (L+1) x := by
  have he : slice b L y a x = phase (a*(lead b (L+1)*x)) *
      characterSum (frames b (2*L)) (b*x) := by
    rw [slice,characterSum,mul_sum]
    apply sum_congr rfl
    intro u hu
    have hle : wrap b (2*L) a u ≤ y := by
      by_contra! hl
      have h' := Nat.div_le_div_right hl.le (c := b^(2*L+2))
      rw [wrap_high hb ha (mem_frames.mp hu).1] at h'
      omega
    rw [if_pos hle,wrap_phase]
  rw [he,norm_mul,phase_norm,one_mul]
  exact complete_bound hb L x

lemma slice_empty {b L a y : ℕ} (hb : 2 ≤ b) (ha : a < b)
    (h : y / b^(2*L+2) < a) (x : ℝ) : slice b L y a x = 0 := by
  apply sum_eq_zero
  intro u hu
  apply if_neg
  intro h'
  have hle := Nat.div_le_div_right h' (c := b^(2*L+2))
  rw [wrap_high hb ha (mem_frames.mp hu).1] at hle
  exact h.not_ge hle

lemma slice_partial {b : ℕ} (hb : 2 ≤ b) (L a y : ℕ) (x : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z, ‖characterSum (truncated b L z (range b)) (b*x)‖ ≤ A) :
    ‖slice b L y a x‖ ≤ A := by
  let r := a + b^(2*L+2)*a
  have hw (u : ℕ) : wrap b (2*L) a u = r + u*b := by unfold wrap r;ring
  by_cases hr : r ≤ y
  · let z := (y-r)/b
    have he : slice b L y a x = phase (a*(lead b (L+1)*x)) *
        characterSum (truncated b L z (range b)) (b*x) := by
      rw [slice,characterSum,truncated,sum_filter,mul_sum]
      apply sum_congr rfl
      intro u hu
      have hd := mem_range.mpr (frame_digit hb hu)
      have hle : wrap b (2*L) a u ≤ y ↔ u ≤ z := by
        rw [hw,show z = (y-r)/b by rfl,Nat.le_div_iff_mul_le (by omega)]
        omega
      simp only [hle,hd,true_and,wrap_phase,mul_ite,mul_zero]
    rw [he,norm_mul,phase_norm,one_mul]
    exact h z
  · have he : slice b L y a x = 0 := by
      apply sum_eq_zero
      intro u _
      exact if_neg (by rw [hw];omega)
    rw [he,norm_zero]
    exact hA

lemma truncate_step {b : ℕ} (hb : 2 ≤ b) (L y : ℕ) (s : Finset ℕ) (x : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ z, ‖characterSum (truncated b L z (range b)) (b*x)‖ ≤ A) :
    ‖characterSum (truncated b (L+1) y s) x‖ ≤ (b:ℝ)^2 * Phi b (L+1) x + A := by
  let k := y / b^(2*L+2)
  let B := (b:ℝ) * Phi b (L+1) x
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (phi_nonneg _ _ _)
  rw [truncate_split hb]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ range b, (B + if a = k then A else 0) := by
      apply sum_le_sum
      intro a ha
      have hh := mem_range.mp ha
      split
      next =>
        rcases lt_trichotomy a k with hlt|he|hgt
        · rw [if_neg hlt.ne,add_zero]
          exact slice_full hb hh hlt x
        · rw [if_pos he]
          exact (slice_partial hb L a y x hA h).trans (le_add_of_nonneg_left hB)
        · rw [if_neg hgt.ne',add_zero,slice_empty hb hh hgt,norm_zero]
          exact hB
      next =>
        rw [norm_zero]
        exact add_nonneg hB (ite_nonneg hA le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq']
      apply add_le_add
      · exact le_of_eq (by unfold B;ring)
      · split <;> [exact le_rfl;exact hA]

def levelBound (b L : ℕ) (x : ℝ) : ℝ :=
  (b:ℝ)^2 * ∑ i ∈ range (L+1), Phi b i ((b:ℝ)^(L-i) * x)

lemma levelBound_nonneg (b L : ℕ) (x : ℝ) : 0 ≤ levelBound b L x :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => phi_nonneg _ _ _)

lemma levelBound_succ (b L : ℕ) (x : ℝ) :
    levelBound b (L+1) x = (b:ℝ)^2 * Phi b (L+1) x + levelBound b L (b*x) := by
  rw [levelBound,levelBound,sum_range_succ,Nat.sub_self,pow_zero,one_mul,mul_add,add_comm]
  apply congrArg (fun y => (b:ℝ)^2 * Phi b (L+1) x + (b:ℝ)^2*y)
  refine sum_congr rfl ?_
  intro i hi
  have h := mem_range.mp hi
  rw [show L+1-i = L-i+1 by omega,pow_succ,mul_assoc]

theorem truncate_bound {b : ℕ} (hb : 2 ≤ b) (L y : ℕ) (s : Finset ℕ) (x : ℝ) :
    ‖characterSum (truncated b L y s) x‖ ≤ levelBound b L x := by
  induction L generalizing y s x with
  | zero =>
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    rw [characterSum]
    apply (norm_sum_le _ _).trans
    simp only [truncated,Nat.mul_zero,frames_zero,phase_norm,sum_const,nsmul_eq_mul,
      mul_one,levelBound,Nat.zero_add,sum_range_one,Phi,whole,seg,Nat.zero_sub,pow_zero,
      range_zero,prod_empty,one_mul]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (by rw [card_range];nlinarith)
  | succ L ih =>
    rw [levelBound_succ]
    exact truncate_step hb L y s x (levelBound_nonneg _ _ _) (fun z => ih z _ _)

end

end PalSieve
