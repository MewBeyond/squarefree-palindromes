import Radical.Scale

namespace RadicalSieve
open Plane

noncomputable section

/-- The denominator comes first, so summation over these pairs is a nested sum. -/
abbrev Frac := Σ _ : ℕ, ℕ

def denominators (B R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊B⌋₊).filter fun b => (rad b : ℝ) ≤ R

def reduced (b : ℕ) : Finset ℕ := (Finset.Icc 1 b).filter fun a => a.Coprime b

def fractions (B R : ℝ) : Finset Frac := (denominators B R).sigma reduced

def point (w : Frac) : ℝ := (w.2 : ℝ) / w.1

def translate (w : Frac) (k : ℤ) : V := (w.1, w.2 + k * w.1)

structure Valid (B R : ℝ) (w : Frac) : Prop where
  den : 1 ≤ w.1
  size : (w.1 : ℝ) ≤ B
  small : (rad w.1 : ℝ) ≤ R
  num : 1 ≤ w.2
  upper : w.2 ≤ w.1
  prime : w.2.Coprime w.1

variable {B R θ D : ℝ} {w v : Frac}

lemma mem_denominators (hB : 0 ≤ B) {b : ℕ} :
    b ∈ denominators B R ↔ (1 ≤ b ∧ (b : ℝ) ≤ B) ∧ (rad b : ℝ) ≤ R := by
  simp only [denominators, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hB]

lemma valid_of_mem (hB : 0 ≤ B) (hw : w ∈ fractions B R) : Valid B R w := by
  obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hw
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (mem_denominators hB).mp hd
  obtain ⟨he, h₄⟩ := Finset.mem_filter.mp hn
  exact ⟨h₁, h₂, h₃, (Finset.mem_Icc.mp he).1, (Finset.mem_Icc.mp he).2, h₄⟩

lemma Valid.pos (hw : Valid B R w) : (0 : ℝ) < w.1 := by
  exact_mod_cast (hw.den : 0 < w.1)

lemma Valid.unit (hw : Valid B R w) : point w ∈ Set.Ioc (0 : ℝ) 1 := by
  exact ⟨div_pos (by exact_mod_cast (hw.num : 0 < w.2)) hw.pos,
    (div_le_one hw.pos).mpr (by exact_mod_cast hw.upper)⟩

lemma Valid.trans_primitive (hw : Valid B R w) (k : ℤ) :
    (translate w k).1.gcd (translate w k).2 = 1 := by
  have init : (w.1 : ℤ).gcd w.2 = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hw.prime.symm
  apply Int.gcd_eq_one_iff.mpr
  intro c hc hd
  apply Int.gcd_eq_one_iff.mp init c hc
  exact (dvd_add_left (dvd_mul_of_dvd_right hc k)).mp hd

lemma Valid.unique (hw : Valid B R w) (hv : Valid B R v) {k l : ℤ}
    (hd : det (translate w k) (translate v l) = 0) : w = v := by
  have he : (translate w k).1 * (translate v l).2 =
      (translate v l).1 * (translate w k).2 := by
    rw [mul_comm (translate v l).1]
    exact sub_eq_zero.mp hd
  have hb := (primitive_abs_eq (hw.trans_primitive k) (hv.trans_primitive l) he).1
  simp only [translate, Int.natAbs_natCast] at hb
  simp only [translate, hb] at he
  have hd0 : (0 : ℤ) < v.1 := by exact_mod_cast (hv.den : 0 < v.1)
  have hi := mul_left_cancel₀ hd0.ne' he
  have h₁ : (1 : ℤ) ≤ w.2 := by exact_mod_cast hw.num
  have h₂ : (1 : ℤ) ≤ v.2 := by exact_mod_cast hv.num
  have h₃ : (w.2 : ℤ) ≤ v.1 := by exact_mod_cast (hw.upper.trans_eq hb)
  have h₄ : (v.2 : ℤ) ≤ v.1 := by exact_mod_cast hv.upper
  have e : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · have hkl : k + 1 ≤ l := by omega
      nlinarith only [hi, h₂, h₃, mul_le_mul_of_nonneg_right hkl hd0.le]
    · exact h
    · have hkl : l + 1 ≤ k := by omega
      nlinarith only [hi, h₁, h₄, mul_le_mul_of_nonneg_right hkl hd0.le]
  rw [e] at hi
  exact Sigma.ext hb (heq_of_eq (Int.natCast_inj.mp (add_right_cancel hi).symm))

lemma Valid.short (hw : Valid B R w) (hD : 0 < D) {k : ℤ}
    (h : |point w + k - θ| ≤ 1 / D) :
    len θ D (translate w k) ≤ 3 * B / 2 := by
  have hb := hw.pos
  have bp : 0 < B := hb.trans_le hw.size
  have eid : Y θ D (translate w k) = D * (point w + k - θ) * w.1 := by
    simp only [Y, translate, point, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hy : |Y θ D (translate w k)| ≤ B := by
    rw [eid, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hb]
    have hk : D * |point w + k - θ| ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hD).mp h
    exact (mul_le_of_le_one_left hb.le hk).trans hw.size
  have hx : |((translate w k).1 : ℝ)| ≤ B := by
    simpa [translate, abs_of_pos hb] using hw.size
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq]
  nlinarith only [sq_le_sq.mpr (hx.trans (le_abs_self _)),
    sq_le_sq.mpr (hy.trans (le_abs_self _)), sq_nonneg B]

lemma small_card {s : Finset Frac} (hs : ∀ w ∈ s, Valid B R w)
    {T : ℝ} (ht : B ≤ T) : s.card ≤ (box T).card := by
  apply Finset.card_le_card_of_injOn (fun w => translate w 0)
  · intro w hw
    have h := hs w hw
    have ha : (w.2 : ℝ) ≤ w.1 := by exact_mod_cast h.upper
    have hh := h.size.trans ht
    simpa [translate] using (mem_box (x := (w.1 : ℤ)) (y := (w.2 : ℤ)) (B := T)
      (by simpa using hh) (by simpa using ha.trans hh))
  · intro w hw v hv he
    apply (hs w hw).unique (hs v hv) (k := 0) (l := 0)
    change translate w 0 = translate v 0 at he
    rw [he, det_self]

end
end RadicalSieve
