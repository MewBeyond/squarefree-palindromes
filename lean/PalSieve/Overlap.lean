import PalSieve.Joint

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma overlap_cauchy (s : Finset Pair) (H : ℕ → Finset ℕ) (β : ℝ)
    (A B T Z : ℝ → ℝ) (hb : ∀ x, B x ≤ 1) (hb0 : ∀ x, 0 ≤ B x) :
    mean s H β (fun x => A x * (B x * (T x * Z x))) ^ 4 ≤
      mean s H β (fun x => A x ^ 2) ^ 2 *
      mean s H β (fun x => (B x * T x) ^ 2) *
      mean s H β (fun x => (T x * Z x ^ 2) ^ 2) := by
  have h₁ := mean_cauchy s H β A (fun x => B x * (T x * Z x))
  have h₂ := mean_cauchy s H β (fun x => B x ^ 2 * T x) (fun x => T x * Z x ^ 2)
  have he : (fun x => B x ^ 2 * T x * (T x * Z x ^ 2)) =
      (fun x => (B x * (T x * Z x)) ^ 2) := by funext x; ring
  rw [he] at h₂
  have hm : ∀ x, (B x ^ 2 * T x) ^ 2 ≤ (B x * T x) ^ 2 := by
    intro x
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [hb x,hb0 x]) 2) (sq_nonneg _)
  rw [show 4 = 2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_right (mean_mono hm) (mean_nonneg (fun _ => sq_nonneg _))))
    (sq_nonneg _)

lemma seg_translate {b N L M A : ℕ} (h : A+L+M ≤ N) (x : ℝ) :
    seg b N (A+L) M x = seg b (N-A) L M ((b : ℝ)^A*x) := by
  rw [seg_move b h,seg_move b (show L+M ≤ N-A by omega)]
  rw [Nat.sub_sub,add_comm A L,pow_add,mul_assoc]

lemma reduce_centre {b N J : ℕ} (h : J ≤ N) (hj : 1 ≤ J) (C R β : ℝ) :
    joint b C R β (whole b N) ≤ joint b C R ((b : ℝ)^(N-J)*β) (whole b J) := by
  have hh : Circular (whole b J) := seg_circular _ _ _ _
  rw [← joint_move _ _ _ _ hh]
  apply mean_mono
  intro x
  rw [tail_move (by omega : N-J < N),Nat.sub_sub_self h]
  exact mul_le_of_le_one_left (seg_nonneg _ _ _ _ _) (seg_le _ _ _ _ _)

lemma overlap_factor {v t : ℕ} (ht : t ≤ v) (b : ℕ) (x : ℝ) :
    whole b (2*v+t+1) x =
      seg b (2*v+t+1) 0 v x *
        (seg b (2*v+t+1) v t x *
          (seg b (2*v+t+1) (v+t) (v-t) x * seg b (2*v+t+1) (2*v) t x)) := by
  rw [whole,show 2*v+t+1-1 = v+(t+(v-t+t)) by omega,
    seg_split,zero_add,seg_split,seg_split,show v+t+(v-t) = 2*v by omega]

lemma overlap_end {v t : ℕ} (ht : t ≤ v) (b : ℕ) (x : ℝ) :
    seg b (2*v+t+1) (v+t) (v-t) x * seg b (2*v+t+1) (2*v) t x ^ 2 =
      mixed b v t ((b : ℝ)^(v+t)*x) := by
  have h := seg_translate (b := b) (A := v+t) (L := v-t) (M := t)
    (N := 2*v+t+1) (by omega) x
  rw [show v+t+(v-t) = 2*v by omega,show 2*v+t+1-(v+t) = v+1 by omega] at h
  rw [h,seg_move b (by omega : v+t+(v-t) ≤ 2*v+t+1),
    show 2*v+t+1-(v+t) = v+1 by omega,mixed]

theorem overlap_fourth {v t : ℕ} (ht : t ≤ v) (b : ℕ) (C R β : ℝ) :
    joint b C R β (whole b (2*v+t+1)) ^ 4 ≤
      joint b C R β (fun x => seg b (2*v+t+1) 0 v x ^ 2) ^ 2 *
      joint b C R β (fun x => seg b (2*v+t+1) v v x ^ 2) *
      joint b C R ((b : ℝ)^(v+t)*β) (fun x => mixed b v t x ^ 2) := by
  let N := 2*v+t+1
  have h := overlap_cauchy (unitPairs b C R) reduced β (seg b N 0 v)
    (seg b N v t) (seg b N (v+t) (v-t)) (seg b N (2*v) t) (seg_le _ _ _ _)
    (seg_nonneg _ _ _ _)
  have hcirc : Circular (mixed b v t) :=
    (seg_circular _ _ _ _).mul (seg_circular _ _ _ _).sq
  have h₁ : whole b N = fun x => seg b N 0 v x *
      (seg b N v t x * (seg b N (v+t) (v-t) x * seg b N (2*v) t x)) :=
    funext (overlap_factor ht b)
  have h₂ (x) : seg b N v t x * seg b N (v+t) (v-t) x = seg b N v v x := by
    rw [← seg_split,Nat.add_sub_of_le ht]
  rw [← joint_move _ _ _ _ hcirc.sq]
  simp_rw [← h₁,h₂] at h
  simp_rw [show ∀ x, seg b N (v+t) (v-t) x * seg b N (2*v) t x ^ 2 =
    mixed b v t ((b : ℝ)^(v+t)*x) from overlap_end ht b] at h
  exact h

end

end PalSieve
