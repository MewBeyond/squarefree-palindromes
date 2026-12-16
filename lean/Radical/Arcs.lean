import Radical.Cluster

/-! Arc covering and an exact disjoint grid of sampling cells. -/
namespace RadicalSieve

noncomputable section

def OnArc (a L w : ℝ) : Prop := ∃ k : ℤ, w + k ∈ Set.Icc a (a + L)

/-- An explicit cover, with an extra piece allowed at an exact integral endpoint. -/
theorem cover_arc {a D w : ℝ} {N : ℕ} (hd : 0 < D)
    (hw : OnArc a (1 / (N : ℝ)) w) :
    ∃ i ∈ Finset.range (⌊D / N⌋₊ + 1), Hit (a + i / D) D w := by
  obtain ⟨k, hlo, hhi⟩ := hw
  let z := (w + k - a) * D
  have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hlo) hd.le
  have hu : z ≤ D / N := by
    rw [← mul_one_div, mul_comm D]
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  refine ⟨⌊z⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hu)), k, ?_⟩
  have h₁ : (⌊z⌋₊ : ℝ) / D ≤ w + k - a := (div_le_iff₀ hd).mpr (Nat.floor_le hz)
  have h₂ : w + k - a < ((⌊z⌋₊ : ℝ) + 1) / D := (lt_div_iff₀ hd).mpr (Nat.lt_floor_add_one z)
  rw [add_div] at h₂
  apply abs_le.mpr
  constructor <;> linarith [show 0 < 1/D by positivity]

/-- In a circular interval of length 1/N the occupancy is at most K(1 + D/N). -/
lemma arc_card {B R D : ℝ} {N K : ℕ} (hd : 0 < D)
    (count : ∀ θ : ℝ, ∀ t : Finset Frac, (∀ w ∈ t, Valid B R w) →
      (∀ w ∈ t, Hit θ D (point w)) → t.card ≤ K)
    {s : Finset Frac} (hs : ∀ w ∈ s, Valid B R w)
    (a : ℝ) (ha : ∀ w ∈ s, OnArc a (1 / (N : ℝ)) (point w)) :
    (s.card : ℝ) ≤ K * (1 + D / N) := by
  classical
  let I := Finset.range (⌊D / N⌋₊ + 1)
  let T (i : ℕ) := s.filter fun w => Hit (a + i / D) D (point w)
  have sub : s ⊆ I.biUnion T := by
    intro w hw
    obtain ⟨i, hi, hh⟩ := cover_arc hd (ha w hw)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hw, hh⟩⟩
  have bound (i : ℕ) : (T i).card ≤ K :=
    count (a + i/D) (T i) (fun w hw => hs w (Finset.mem_filter.mp hw).1)
      (fun _ hw => (Finset.mem_filter.mp hw).2)
  have hcard : s.card ≤ (⌊D/N⌋₊ + 1) * K := by
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    simpa [I] using (Finset.sum_le_sum (s := I) (f := fun i => (T i).card)
      (g := fun _ => K) (fun i _ => bound i))
  have h : (s.card : ℝ) ≤ ((⌊D/N⌋₊ : ℝ) + 1) * K := by exact_mod_cast hcard
  apply h.trans
  rw [mul_comm _ (K : ℝ), add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ D/N)) 1)
    (Nat.cast_nonneg _)

def grid (N i : ℕ) : ℝ := (i : ℝ) / N

def cell (N i : ℕ) : Set ℝ := Set.Ioc (grid N i) (grid N (i+1))

lemma grid_step (N i : ℕ) : grid N (i+1) = grid N i + 1 / (N : ℝ) := by
  simp [grid, add_div]

lemma grid_mono (N i : ℕ) : grid N i ≤ grid N (i+1) := by
  rw [grid_step]
  exact le_add_of_nonneg_right (by positivity)

lemma cell_arc {N i : ℕ} {w : ℝ} (hw : w ∈ cell N i) :
    OnArc (grid N i) (1 / (N : ℝ)) w := by
  refine ⟨0, ?_⟩
  rw [Int.cast_zero, add_zero, ← grid_step]
  exact ⟨hw.1.le, hw.2⟩

lemma cover_cells {N : ℕ} (hn : 0 < N) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i ∈ Finset.range N, w ∈ cell N i := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hn
  let j := ⌈w * N⌉₊
  have hp : 0 < j := Nat.ceil_pos.mpr (mul_pos hw.1 n0)
  have hj : j ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left n0.le hw.2)
  refine ⟨j-1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · exact (div_lt_iff₀ n0).mpr (Nat.lt_ceil.mp (show j - 1 < j by omega))
  · rw [grid, Nat.sub_add_cancel hp]
    exact (le_div_iff₀ n0).mpr (Nat.le_ceil _)

lemma unique_cell {N i j : ℕ} (hn : 0 < N) {w : ℝ}
    (hi : w ∈ cell N i) (hj : w ∈ cell N j) : i = j := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hn
  have a : (i : ℝ) < ↑(j+1) := (div_lt_div_iff_of_pos_right n0).mp (hi.1.trans_le hj.2)
  have b : (j : ℝ) < ↑(i+1) := (div_lt_div_iff_of_pos_right n0).mp (hj.1.trans_le hi.2)
  have : i < j+1 := by exact_mod_cast a
  have : j < i+1 := by exact_mod_cast b
  omega

end
end RadicalSieve
