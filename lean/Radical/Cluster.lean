import Radical.Fractions

/-! A uniform bound for an arbitrary finite subfamily of hits on the circle. -/
namespace RadicalSieve

open Plane

noncomputable section

def scaleBound (B R ε : ℝ) := B ^ (1 + ε) * R

lemma scaleBound_lower {B R ε : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R) (hε : 0 < ε) :
    1 ≤ scaleBound B R ε :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB (by positivity)) hR

/-- A real representative can be translated by any integer into the target interval. -/
def Hit (θ D w : ℝ) : Prop := ∃ k : ℤ, |w + k - θ| ≤ 1 / D

lemma independent_hit {θ D B R : ℝ} (b : Basis θ D) {s : Finset Frac}
    (hs : ∀ w ∈ s, Valid B R w) (hc : 1 < s.card) (k : Frac → ℤ) :
    ∃ w ∈ s, det b.e (translate w (k w)) ≠ 0 := by
  by_contra! h
  obtain ⟨p, hp, q, hq, he⟩ := Finset.one_lt_card.mp hc
  apply he
  apply (hs p hp).unique (hs q hq) (k := k p) (l := k q)
  have hdet : b.d * det (translate p (k p)) (translate q (k q)) = 0 := by
    rw [← b.row_det, det]
    simp [Basis.row, h p hp, h q hq]
  exact (mul_eq_zero.mp hdet).resolve_left b.d_pos.ne'

/-- The critical-scale counting lemma. It allows R greater than B and all positive
epsilons without a change of scale. -/
theorem critical_count (hV : TruncatedVojtaMovingTargets) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ B R θ D : ℝ, 2 ≤ B → 1 ≤ R → scaleBound B R ε ≤ D →
      ∀ s : Finset Frac, (∀ w ∈ s, Valid B R w) →
      (∀ w ∈ s, Hit θ D (point w)) → s.card ≤ K := by
  classical
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨K, rows⟩ := moving_target_rows hV hp
  let T : ℝ := max 4 (40 ^ (ε / 2)⁻¹)
  refine ⟨max 1 (max (box T).card K), le_max_left _ _, ?_⟩
  intro B R θ D hB hR hscale s hs hit
  rcases le_or_gt s.card 1 with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  rcases le_or_gt B T with hsm|hsm
  · exact le_max_of_le_left (small_card hs hsm)
  apply le_max_of_le_right
  obtain ⟨hb4,hB'⟩ := (show 4 < B ∧ 40 ^ (ε / 2)⁻¹ < B from max_lt_iff.mp hsm)
  have hb : 1 ≤ B := by linarith
  have hbig : 40 ≤ B ^ (ε/2) := by
    have a := Real.rpow_lt_rpow (by positivity) hB' hp
    rw [Real.rpow_inv_rpow (by norm_num) hp.ne'] at a
    exact a.le
  have hD : 1 ≤ D := (scaleBound_lower hb hR hε).trans hscale
  have dpos := zero_lt_one.trans_le hD
  obtain ⟨b⟩ := basis_exists θ D hD
  have chooseK : ∀ w : Frac, ∃ k : ℤ, w ∈ s → |point w + k - θ| ≤ 1 / D := by
    intro w
    by_cases hw : w ∈ s
    · obtain ⟨k, hk⟩ := hit w hw
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun he => False.elim (hw he)⟩
  choose k hk using chooseK
  let v := fun w => translate w (k w)
  have hlen : ∀ w ∈ s, len θ D (v w) ≤ 3 * B / 2 :=
    fun w hw => (hs w hw).short dpos (hk w hw)
  obtain ⟨w, hw, hi⟩ := independent_hit b hs h k
  have hrho := b.rho_bound hD hi (hlen _ hw)
  obtain ⟨hp1, hp2, hH⟩ := b.bounds hD hb4.le hrho
  let u := fun i => part (b.row (v i))
  apply rows s (fun i => (u i).1) (fun i => (u i).2) b.x b.y B (b.P B) (2 * R)
    hb hp1 (by linarith) b.primitive hH hp2 (b.bridge hD hb hR hbig hscale)
  · intro i hi j hj he
    apply (hs i hi).unique (hs j hj) (k := k i) (l := k j)
    apply b.row_distinct
    change det (u i) (u j) = 0
    rw [det, sub_eq_zero, mul_comm (u i).2]
    exact he
  · intro i hi
    have hb' := hs i hi
    apply b.row_good hD (by linarith) (hlen _ hi)
    · change (i.1 : ℤ) ≠ 0
      exact_mod_cast (Nat.ne_of_gt (hb'.den : 0 < i.1))
    · simpa [v, translate] using hb'.small

end
end RadicalSieve
