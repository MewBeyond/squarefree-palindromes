import PalSieve.Window

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def multiples (U : ℝ) (d : ℕ) := (upto U).filter fun n => d ∣ n

lemma multiples_card {U : ℝ} {d : ℕ} (hu : 0 ≤ U) (hd : 0 < d) :
    ((multiples U d).card : ℝ) ≤ U / d := by
  apply le_trans _ (card_upto (by positivity : 0 ≤ U / d))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn fun n => n / d
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨hp,hs⟩ := mem_upto.mp hn
    refine mem_upto.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h) hd,?_⟩
    rw [le_div_iff₀ (by positivity),← Nat.cast_mul,Nat.div_mul_cancel h]
    exact hs
  · intro i hi j hj he
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))

lemma factor_multiple {r g q : ℕ} (hr : 0 < r) (h : r ∣ q*g) :
    ∃ j ∈ r.divisors, j ∣ g ∧ r/j ∣ q := by
  let j := Nat.gcd r g
  have hj : 0 < j := Nat.gcd_pos_of_pos_left _ hr
  have hjr : j ∣ r := Nat.gcd_dvd_left r g
  have hjg : j ∣ g := Nat.gcd_dvd_right r g
  refine ⟨j,Nat.mem_divisors.mpr ⟨hjr,hr.ne'⟩,hjg,?_⟩
  apply (Nat.coprime_div_gcd_div_gcd hj).dvd_of_dvd_mul_right
  rw [← Nat.mul_div_assoc _ hjg]
  exact (Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_right hjg q)).mpr
    ((Nat.mul_div_cancel' hjr).symm ▸ h)

def prePairs (D Q : ℝ) (c r : ℕ) :=
  (upto (D/c) ×ˢ upto Q).filter fun p => r ∣ p.2*p.1

lemma pre_card {D Q : ℝ} {c r : ℕ} (hD : 0 < D) (hQ : 0 < Q)
    (hc : 0 < c) (hr : 0 < r) :
    ((prePairs D Q c r).card : ℝ) ≤ tau r * (D*Q / ((c : ℝ)*r)) := by
  let sets := fun j => multiples (D/c) j ×ˢ multiples Q (r/j)
  have cov (p) (hp : p ∈ prePairs D Q c r) : ∃ j ∈ r.divisors, p ∈ sets j := by
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨hg,hq⟩ := mem_product.mp hp
    obtain ⟨j,hj,hg',hq'⟩ := factor_multiple hr h
    exact ⟨j,hj,mem_product.mpr ⟨mem_filter.mpr ⟨hg,hg'⟩,mem_filter.mpr ⟨hq,hq'⟩⟩⟩
  have h (j) (hj : j ∈ r.divisors) :
      (∑ _ ∈ sets j, (1:ℝ)) ≤ D*Q / ((c:ℝ)*r) := by
    have hj' := Nat.pos_of_mem_divisors hj
    have hd := Nat.dvd_of_mem_divisors hj
    have ht := Nat.div_pos (Nat.le_of_dvd hr hd) hj'
    have he : ((r/j : ℕ) : ℝ)*j = r := by exact_mod_cast Nat.div_mul_cancel hd
    simp only [sets,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
    apply (mul_le_mul (multiples_card (by positivity) hj') (multiples_card hQ.le ht)
      (by positivity) (by positivity)).trans_eq
    field_simp
    linarith
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_cover _ _ sets (fun _ => zero_le_one) cov).trans
      (sum_budget _ (le_refl (tau r)) (by positivity) h)

lemma sum_by_preimage {ι κ : Type} [DecidableEq ι] {s : Finset ι} {t : Finset κ}
    (g : κ → ι) {f : ι → ℝ} {F : κ → ℝ} (hF : ∀ j ∈ t, 0 ≤ F j)
    (h : ∀ i ∈ s, ∃ j ∈ t, g j = i ∧ f i ≤ F j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, F j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t with g j = i, F j := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,he,hle⟩ := h i hi
      exact hle.trans (single_le_sum (fun k hk => hF k (mem_filter.mp hk).1)
        (mem_filter.mpr ⟨hj,he⟩))
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hF j hj

abbrev Entry := Σ _ : Pair, ℕ

abbrev Lifted := Σ _ : Entry, Pair

def sourcePairs (b : ℕ) (D Q : ℝ) := band (mb b) D ×ˢ band (mb b) Q

def source (b : ℕ) (D Q : ℝ) : Finset Entry :=
  (sourcePairs b D Q).sigma fun p => nonzeroClasses (modulus p)

def cells (b : ℕ) (D Q : ℝ) : Finset Pair :=
  (cut (mb b) D ×ˢ cut (mb b) (D*Q)).filter fun p =>
    1 < p.1*p.2 ∧ (p.1 : ℝ)*p.2 ≤ D*Q

def lifts (b : ℕ) (D Q : ℝ) : Finset Lifted :=
  ((cells b D Q).sigma (fun p => reduced (modulus p))).sigma
    fun w => prePairs D Q w.1.1 w.1.2

def recover (w : Lifted) : Entry :=
  let c := w.1.1.1
  let r := w.1.1.2
  let g := w.2.1
  let q := w.2.2
  ⟨(g*c,q),g*(q*g/r)*w.1.2⟩

def fraction (e : Entry) : ℝ := e.2 / (modulus e.1 : ℝ)

def raw (b : ℕ) (D Q β : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ e ∈ source b D Q, f (fraction e + β)) / (Q * D^2)

lemma mem_cells {b c r : ℕ} {D Q : ℝ} :
    (c,r) ∈ cells b D Q ↔ c ∈ cut (mb b) D ∧ r ∈ cut (mb b) (D*Q) ∧
      1 < c*r ∧ (c : ℝ)*r ≤ D*Q := by
  rw [cells,mem_filter,mem_product,and_assoc]

lemma cancel_common {h d : ℕ} (hh : 0 < h) (hd : 0 < d) :
    ∃ g u c : ℕ, 0 < g ∧ 0 < u ∧ 0 < c ∧ g*u = h ∧ g*c = d ∧ u.Coprime c := by
  have hg := Nat.gcd_pos_of_pos_left d hh
  refine ⟨_,_,_,hg, Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h d)) hg,
    Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right h d)) hg,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left h d), Nat.mul_div_cancel' (Nat.gcd_dvd_right h d),
    Nat.coprime_div_gcd_div_gcd hg⟩

lemma fraction_cancel {g s c r a q : ℕ} (hg : 0 < g) (hs : 0 < s)
    (he : s*r = q*g) :
    fraction ⟨(g*c,q),g*(s*a)⟩ = fraction ⟨(c,r),a⟩ := by
  have h : q*(g*c)^2 = g*s*(r*c^2) := by
    calc
      _ = g*(q*g)*c^2 := by ring
      _ = _ := by rw [← he]; ring
  simp only [fraction,modulus,h,Nat.cast_mul]
  have hh : (g : ℝ)*((s:ℝ)*a) = (g:ℝ)*s*a := (mul_assoc _ _ _).symm
  rw [hh,mul_div_mul_left _ _ (by positivity : (g:ℝ)*s ≠ 0)]

end

end PalSieve
