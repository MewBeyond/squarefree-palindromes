import PalSieve.Maxima

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open ArithmeticFunction

def mu (n : ℕ) : ℝ := moebius n

lemma mu_abs (n : ℕ) : |mu n| ≤ 1 := by
  rw [mu, ← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma mu_sum (n : ℕ) : (∑ d ∈ n.divisors, mu d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply,mu] using h

lemma mu_sq (n : ℕ) : mu n ^ 2 = if Squarefree n then 1 else 0 := by
  rw [mu, ← Int.cast_pow, moebius_sq]
  split <;> simp

/-- The largest square divisor of a nonzero integer. -/
lemma root_factor {n : ℕ} (hn : n ≠ 0) :
    ∃ g : ℕ, g ≠ 0 ∧ (∀ d : ℕ, d ^ 2 ∣ n ↔ d ∣ g) ∧ (Squarefree n ↔ g = 1) := by
  let f := Finsupp.mapRange (fun e : ℕ => e / 2) (by decide) n.factorization
  have hprime (p) (hp : p ∈ f.support) : Nat.Prime p := by
    apply Nat.prime_of_mem_primeFactors (n := n)
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff] at hp
    exact fun h => hp (by simp [f,h])
  let g := f.prod fun p k => p ^ k
  have hg : g ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  have hfac : g.factorization = f := Nat.prod_pow_factorization_eq_self hprime
  have hh (d : ℕ) : d ^ 2 ∣ n ↔ d ∣ g := by
    by_cases hd : d = 0
    · simp [hd,hn,hg]
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn,
      ← Nat.factorization_le_iff_dvd hd hg,hfac,Nat.factorization_pow,Finsupp.le_def,
      Finsupp.le_def]
    simp only [f,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul]
    exact forall_congr' fun p => by omega
  refine ⟨g,hg,hh,?_⟩
  constructor
  · intro hs
    exact Nat.isUnit_iff.mp (hs g (by rw [← sq]; exact (hh g).mpr (dvd_refl g)))
  · intro h d hd
    rw [← sq,hh,h] at hd
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one hd)

lemma mu_inversion {n m : ℕ} {x : ℝ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x)
    (hm : n.Coprime m) :
    mu n ^ 2 = ∑ d ∈ (cut m (Real.sqrt x)).filter (fun d => d ^ 2 ∣ n), mu d := by
  obtain ⟨g,hg,hdiv,hs⟩ := root_factor hn.ne'
  have hset : (cut m (Real.sqrt x)).filter (fun d => d ^ 2 ∣ n) = g.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨(hdiv _).mp h.2,hg⟩
    · rintro ⟨hd,_⟩
      have h := (hdiv _).mpr hd
      have hdn := Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) h
      refine ⟨mem_cut.mpr ⟨mem_upto.mpr ⟨Nat.pos_of_dvd_of_pos hdn hn,?_⟩,
        hm.of_dvd_left hdn⟩,h⟩
      exact Real.le_sqrt_of_sq_le ((show (d : ℝ)^2 ≤ n by
        exact_mod_cast Nat.le_of_dvd hn h).trans hnx)
  simp only [hset,mu_sum,mu_sq,hs]

def squarefreeCount (b y q a : ℕ) : ℝ := ∑ n ∈ members b y q a, mu n ^ 2

lemma squarefree_expand {b y q a : ℕ} {x : ℝ} (hy : (y : ℝ) ≤ x) (ha : a.Coprime q) :
    squarefreeCount b y q a =
      ∑ d ∈ cut (q * mb b) (Real.sqrt x), mu d * sqIn b y q a d := by
  let s := cut (q * mb b) (Real.sqrt x)
  calc
    _ = ∑ n ∈ members b y q a, ∑ d ∈ s, if d ^ 2 ∣ n then mu d else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hp,hnq⟩ := mem_members.mp hn
      obtain ⟨hn0,hny,_,hnb⟩ := mem_pals.mp hp
      have hq : n.Coprime q := hnq.gcd_eq.trans ha
      rw [← sum_filter]
      exact mu_inversion hn0 ((Nat.cast_le.mpr hny).trans hy) (hq.mul_right hnb)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

end

end PalSieve
