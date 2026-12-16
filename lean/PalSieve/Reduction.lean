import PalSieve.Fibers

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma reduced_sizes {b g s c r q : ℕ} {D Q : ℝ}
    (hg : 0 < g) (hc : 0 < c) (hr : 0 < r) (he : s*r = q*g)
    (hd : g*c ∈ band (mb b) D) (hq : q ∈ band (mb b) Q) (hcr : 1 < c*r) :
    (c,r) ∈ cells b D Q ∧ (g,q) ∈ prePairs D Q c r := by
  obtain ⟨hd,hdu⟩ := mem_band.mp hd
  obtain ⟨hq,hqu⟩ := mem_band.mp hq
  obtain ⟨hd0,hD,_⟩ := mem_block.mp hd
  obtain ⟨hq0,hQ,_⟩ := mem_block.mp hq
  have hD0 := (Nat.cast_nonneg _).trans hD
  have hc' : c ∣ g*c := dvd_mul_left _ _
  have hr' : r ∣ q*g := he ▸ dvd_mul_left _ _
  have hcu := hdu.of_dvd_left hc'
  have hru := (hqu.mul_left (hdu.of_dvd_left (dvd_mul_right g c))).of_dvd_left hr'
  have hcle := (Nat.cast_le.mpr (Nat.le_of_dvd hd0 hc')).trans hD
  have hrle := Nat.le_of_dvd (Nat.mul_pos hq0 hg) hr'
  have hcr' : (c : ℝ)*r ≤ D*Q := by
    have h' : c*r ≤ g*c*q := (Nat.mul_le_mul_left c hrle).trans_eq (by ring)
    exact (show (c : ℝ)*r ≤ ((g*c : ℕ):ℝ)*q by exact_mod_cast h').trans
      (mul_le_mul hD hQ (by positivity) hD0)
  have hle : (r : ℝ) ≤ D*Q := (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast hc : (1:ℝ) ≤ c)).trans hcr'
  refine ⟨mem_cells.mpr ⟨mem_cut.mpr ⟨mem_upto.mpr ⟨hc,hcle⟩,hcu⟩,
    mem_cut.mpr ⟨mem_upto.mpr ⟨hr,hle⟩,hru⟩,hcr,hcr'⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_upto.mpr ⟨hg,?_⟩,
      mem_upto.mpr ⟨hq0,hQ⟩⟩,hr'⟩⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ) < c),← Nat.cast_mul]
  exact hD

theorem lift_fraction {b : ℕ} {D Q : ℝ} (e : Entry) (he : e ∈ source b D Q) :
    ∃ w ∈ lifts b D Q, recover w = e ∧ fraction e = fraction w.1 := by
  rcases e with ⟨⟨d,q⟩,h⟩
  obtain ⟨hp,hh⟩ := mem_sigma.mp he
  obtain ⟨hd,hq⟩ := mem_product.mp hp
  obtain ⟨hh0,hlt⟩ := mem_Ico.mp hh
  change h < q*d^2 at hlt
  have hd0 := (mem_block.mp (mem_band.mp hd).1).1
  have hq0 := (mem_block.mp (mem_band.mp hq).1).1
  obtain ⟨g,u,c,hg,hu,hc,hu',hc',huc⟩ := cancel_common hh0 hd0
  change g*c = d at hc'
  change g*u = h at hu'
  obtain ⟨s,a,r,hs,ha,hr,hsa,hsr,har⟩ := cancel_common hu (Nat.mul_pos hq0 hg)
  have h₁ : a.Coprime (r*c^2) :=
    har.mul_right ((huc.of_dvd_left (show a ∣ u from hsa ▸ dvd_mul_left _ _)).pow_right 2)
  have h₂ : a < r*c^2 := by
    apply (Nat.mul_lt_mul_left (Nat.mul_pos hg hs)).mp
    calc
      _ = h := by rw [mul_assoc,hsa,hu']
      _ < _ := hlt
      _ = g*s*(r*c^2) := by
        rw [← hc']
        calc
          _ = g*(q*g)*c^2 := by ring
          _ = _ := by rw [← hsr];ring
  have hcr : 1 < c*r := by
    by_contra! h
    have hh' : c*r = 1 := le_antisymm h (Nat.mul_pos hc hr)
    obtain ⟨h₃,h₄⟩ : c = 1 ∧ r = 1 := by simpa using hh'
    rw [h₃,h₄] at h₂
    simp at h₂
    omega
  have hdc : g*c ∈ band (mb b) D := by rw [hc']; exact hd
  obtain ⟨hm,hpre⟩ := reduced_sizes hg hc hr hsr hdc hq hcr
  refine ⟨⟨⟨(c,r),a⟩,(g,q)⟩,mem_sigma.mpr ⟨mem_sigma.mpr ⟨hm,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,h₂.le⟩,h₁⟩⟩,hpre⟩,?_,?_⟩
  · have h₀ : q*g/r = s := by rw [← hsr,mul_comm s, Nat.mul_div_cancel_left _ hr]
    simp only [recover,h₀,mul_assoc,hsa,hu',hc']
  · change fraction ⟨(d,q),h⟩ = _
    rw [← hc',← hu',← hsa]
    exact fraction_cancel hg hs hsr

def unitSum (β : ℝ) (f : ℝ → ℝ) (p : Pair) :=
  ∑ a ∈ reduced (modulus p), f (a / (modulus p : ℝ) + β)

def cellCost (D β : ℝ) (f : ℝ → ℝ) (p : Pair) :=
  tau p.2 * unitSum β f p / ((p.1 : ℝ) * D * p.2)

lemma unitSum_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (β : ℝ) (p : Pair) :
    0 ≤ unitSum β f p := sum_nonneg fun _ _ => hf _

lemma cellCost_nonneg {D : ℝ} (hd : 0 ≤ D) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (β : ℝ) (p : Pair) : 0 ≤ cellCost D β f p :=
  div_nonneg (mul_nonneg (tau_nonneg _) (unitSum_nonneg hf _ _)) (by positivity)

lemma sum_lifts (b : ℕ) (D Q β : ℝ) (f : ℝ → ℝ) :
    (∑ w ∈ lifts b D Q, f (fraction w.1 + β)) =
      ∑ p ∈ cells b D Q, ((prePairs D Q p.1 p.2).card : ℝ) * unitSum β f p := by
  simp only [lifts,sum_sigma,sum_const,nsmul_eq_mul,unitSum,fraction,mul_sum]

theorem raw_cells (b : ℕ) {D Q : ℝ} (hD : 0 < D) (hQ : 0 < Q) (β : ℝ)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    raw b D Q β f ≤ ∑ p ∈ cells b D Q, cellCost D β f p := by
  have h : (∑ e ∈ source b D Q, f (fraction e + β)) ≤
      ∑ w ∈ lifts b D Q, f (fraction w.1 + β) := by
    apply sum_by_preimage recover (fun _ _ => hf _)
    intro e he
    obtain ⟨w,hw,hr,h⟩ := lift_fraction e he
    exact ⟨w,hw,hr,by rw [h]⟩
  rw [sum_lifts] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ Q * D^2)).trans
  rw [sum_div]
  apply sum_le_sum
  rintro ⟨c,r⟩ hp
  obtain ⟨hc,hr,_⟩ := mem_cells.mp hp
  have hc0 := (mem_upto.mp (mem_cut.mp hc).1).1
  have hr0 := (mem_upto.mp (mem_cut.mp hr).1).1
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pre_card hD hQ hc0 hr0) (unitSum_nonneg hf _ _))
    (by positivity : 0 ≤ Q*D^2)).trans_eq
  simp only [cellCost]
  field_simp

end

end PalSieve
