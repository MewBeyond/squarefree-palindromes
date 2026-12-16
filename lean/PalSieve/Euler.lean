import PalSieve.Basel

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open ArithmeticFunction

def localFactor (p : ℕ) : ℝ := (1 - 1 / (p : ℝ)^2)⁻¹

def S (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, localFactor p

def omitPrimes (s : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ s, ¬ p ∣ n then mterm n else 0

lemma omit_abs (s : Finset ℕ) (n : ℕ) :
    |omitPrimes s n| ≤ 1 / (n : ℝ)^2 := by
  rw [omitPrimes]
  split
  · exact mterm_abs n
  · rw [abs_zero]; positivity

lemma omit_sum (s : Finset ℕ) : Summable (omitPrimes s) :=
  hasSum_zeta_two.summable.of_norm_bounded (fun n => by
    rw [Real.norm_eq_abs]; exact omit_abs s n)

lemma omit_restrict {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    omitPrimes m.primeFactors n = if n.Coprime m then mterm n else 0 := by
  have h : (∀ p ∈ m.primeFactors, ¬ p ∣ n) ↔ n.Coprime m := by
    constructor
    · intro ha
      exact Nat.coprime_of_dvd fun k hk hkn hkm =>
        ha k (Nat.mem_primeFactors.mpr ⟨hk,hkm,hm⟩) hkn
    · intro hg k hk hkn
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hk
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hg hkn hd)
  simp only [omitPrimes,h]

lemma omit_mul {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hs : ∀ l ∈ s, Nat.Prime l)
    (hps : p ∉ s) (n : ℕ) :
    omitPrimes s (p*n) - omitPrimes (insert p s) (p*n) =
      -omitPrimes (insert p s) n / (p : ℝ)^2 := by
  have hzero : omitPrimes (insert p s) (p*n) = 0 :=
    if_neg fun h => h p (mem_insert_self _ _) (dvd_mul_right _ _)
  have he : (∀ l ∈ s, ¬ l ∣ p*n) ↔ ∀ l ∈ s, ¬ l ∣ n := by
    refine ⟨fun h l hl hd => h l hl (dvd_mul_of_dvd_right hd _),?_⟩
    intro h l hl hd
    rcases (hs l hl).dvd_mul.mp hd with h'|h'
    · exact hps (((hp.dvd_iff_eq (hs l hl).ne_one).mp h').symm ▸ hl)
    · exact h l hl h'
  rw [hzero,sub_zero,omitPrimes,omitPrimes]
  simp only [he,forall_mem_insert]
  by_cases hpn : p ∣ n
  · have hns : ¬Squarefree (p*n) := fun h =>
      hp.ne_one (Nat.isUnit_iff.mp (h p (mul_dvd_mul_left p hpn)))
    simp [hpn,mterm,mu,moebius_eq_zero_of_not_squarefree hns]
  have hm := isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hpn)
  simp only [hpn,not_false_eq_true,true_and]
  split
  · rw [mterm,mu,hm,moebius_apply_prime hp,mterm,mu,Int.cast_mul,Int.cast_neg,
      Int.cast_one,Nat.cast_mul,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp

lemma omit_step {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hs : ∀ l ∈ s, Nat.Prime l)
    (hps : p ∉ s) :
    (∑' n, omitPrimes (insert p s) n) = localFactor p * ∑' n, omitPrimes s n := by
  let f (n : ℕ) := omitPrimes s n - omitPrimes (insert p s) n
  have hinj : Function.Injective (fun n => p * n) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have hsub : Function.support f ⊆ Set.range (fun n => p*n) := by
    intro n hn
    have hpn : p ∣ n := by
      by_contra h
      exact hn (by simp [f,omitPrimes,h])
    exact ⟨_,hpn.choose_spec.symm⟩
  have h : (∑' n, omitPrimes s n) - (∑' n, omitPrimes (insert p s) n) =
      -(∑' n, omitPrimes (insert p s) n) / (p : ℝ)^2 := by
    calc
      _ = ∑' n, f n := ((omit_sum _).tsum_sub (omit_sum _)).symm
      _ = ∑' n, f (p*n) := (hinj.tsum_eq hsub).symm
      _ = ∑' n, -omitPrimes (insert p s) n / (p : ℝ)^2 :=
        tsum_congr (omit_mul hp hs hps)
      _ = _ := by rw [tsum_div_const,tsum_neg]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : 1 - 1 / (p : ℝ)^2 ≠ 0 := by
    have hh : (1 : ℝ) < (p : ℝ)^2 := by nlinarith
    exact (sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < (p : ℝ)^2)).mpr hh)).ne'
  rw [localFactor,← div_eq_inv_mul,eq_div_iff hne]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

lemma euler_finite (s : Finset ℕ) (hs : ∀ l ∈ s, Nat.Prime l) :
    ∑' n, omitPrimes s n = 6 / Real.pi ^ 2 * ∏ p ∈ s, localFactor p := by
  induction s using Finset.induction_on with
  | empty => simpa [omitPrimes] using mobius_basel
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' := fun l hl => hs l (mem_insert_of_mem hl)
    rw [omit_step hp hs' hps, ih hs',prod_insert hps]; ring

lemma S_mul {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (hg : q.Coprime m) :
    S (q*m) = S q * S m := by
  rw [S,S,S,Nat.primeFactors_mul hq hm]
  apply prod_union
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hh.ne_one (Nat.eq_one_of_dvd_coprimes hg hd (Nat.mem_primeFactors.mp hp').2.1)

lemma euler_value {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (hg : q.Coprime m) :
    (∑' n, omitPrimes (q*m).primeFactors n) = 6 * S m * S q / Real.pi ^ 2 := by
  rw [euler_finite _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  change 6 / Real.pi ^ 2 * S (q*m) = _
  rw [S_mul hq hm hg]; ring

end

end PalSieve
