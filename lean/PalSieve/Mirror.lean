import PalSieve.Basics
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ChineseRemainder

namespace PalSieve

noncomputable section

open Finset RadicalSieve

open scoped Classical

def mb (b : ℕ) : ℕ := b ^ 3 - b

lemma mb_factor (b : ℕ) : mb b = b * (b^2 - 1) := by
  rw [mb,Nat.mul_sub,mul_one,pow_succ']

lemma mb_pos {b : ℕ} (hb : 2 ≤ b) : 0 < mb b := by
  rw [mb_factor]
  have h : 2 ^ 2 ≤ b ^ 2 := by gcongr
  exact Nat.mul_pos (by omega) (by omega)

lemma base_unit {n b : ℕ} (h : n.Coprime (mb b)) : n.Coprime b := by
  rw [mb_factor] at h
  exact Nat.Coprime.of_dvd_right (dvd_mul_right _ _) h

def Pal (b n : ℕ) : Prop :=
  ∀ j ≤ Nat.log b n, n / b ^ j % b = n / b ^ (Nat.log b n - j) % b

def pals (b y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter fun n => Pal b n ∧ n.Coprime (mb b)

lemma mem_pals {b y n : ℕ} :
    n ∈ pals b y ↔ 0 < n ∧ n ≤ y ∧ Pal b n ∧ n.Coprime (mb b) := by
  simp only [pals, mem_filter, mem_Icc, and_assoc, Nat.succ_le_iff]

lemma mem_pals_mono {b x y n : ℕ} (hn : n ∈ pals b y) (hy : y ≤ x) :
    n ∈ pals b x := by
  obtain ⟨hp,hq,hr,hs⟩ := mem_pals.mp hn
  exact mem_pals.mpr ⟨hp,hq.trans hy,hr,hs⟩

lemma reflect_prefix {b n m L k : ℕ} (hb : 2 ≤ b)
    (hn : Pal b n) (hm : Pal b m) (hln : Nat.log b n = L) (hlm : Nat.log b m = L)
    (hk : k ≤ L + 1) (he : n ≡ m [MOD b ^ k]) :
    n / b ^ (L + 1 - k) = m / b ^ (L + 1 - k) := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, Nat.div_eq_of_lt, Nat.div_eq_of_lt]
    · rw [← hlm]; exact Nat.lt_pow_succ_log_self hb _
    · rw [← hln]; exact Nat.lt_pow_succ_log_self hb _
  | succ k ih =>
    have he' := he.of_dvd (pow_dvd_pow b (Nat.le_succ k))
    have hprev := ih (by omega) he'
    have ha : L + 1 - k = (L - k) + 1 := by omega
    rw [ha, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hprev
    have heq : n / b ^ k % b = m / b ^ k % b := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
      exact congrArg (fun t : ℕ => t / b ^ k) (show n % (b^k*b) = m % (b^k*b) by
        simpa only [Nat.ModEq, pow_succ] using he)
    rw [hn k (by omega), hm k (by omega), hln, hlm] at heq
    rw [Nat.add_sub_add_right]
    exact (Nat.div_add_mod _ b).symm.trans (by rw [hprev,heq,Nat.div_add_mod])

lemma mirror_gap {b n m L k : ℕ} (hb : 2 ≤ b) (hn0 : 0 < n)
    (hn : Pal b n) (hm : Pal b m) (hln : Nat.log b n = L) (hlm : Nat.log b m = L)
    (he : n ≡ m [MOD b ^ k]) :
    (m - n) * b ^ k ≤ b * n := by
  by_cases hk : k ≤ L+1
  · have h := reflect_prefix hb hn hm hln hlm hk he
    have h₀ : 0 < b ^ (L+1-k) := pow_pos (by omega) _
    have h₁ := Nat.lt_div_mul_add (a := m) h₀
    rw [← h] at h₁
    have h₂ := Nat.div_mul_le_self n (b ^ (L+1-k))
    have h₃ : m - n ≤ b ^ (L+1-k) := by omega
    apply (Nat.mul_le_mul_right (b ^ k) h₃).trans
    rw [← pow_add, Nat.sub_add_cancel hk, pow_succ',← hln]
    exact Nat.mul_le_mul_left b (Nat.pow_log_le_self _ hn0.ne')
  · have h := reflect_prefix hb hn hm hln hlm (le_refl (L+1))
      (he.of_dvd (pow_dvd_pow _ (le_of_not_ge hk)))
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at h
    simp [h]

lemma overlap_unique {b n m L k : ℕ} (hb : 2 ≤ b)
    (hn : Pal b n) (hm : Pal b m) (hln : Nat.log b n = L) (hlm : Nat.log b m = L)
    (he : n ≡ m [MOD b ^ k]) (hover : L < 2 * k) : n = m := by
  let u := min k (L + 1)
  have hu : L + 1 - u ≤ k := by unfold u; omega
  have h := reflect_prefix hb hn hm hln hlm (min_le_right k (L+1))
    (he.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
  have he' : n % b ^ (L+1-u) = m % b ^ (L+1-u) :=
    he.of_dvd (pow_dvd_pow b hu)
  change n / b ^ (L+1-u) = m / b ^ (L+1-u) at h
  exact (Nat.div_add_mod n (b ^ (L+1-u))).symm.trans (by rw [h,he',Nat.div_add_mod])

def members (b y q a : ℕ) := (pals b y).filter (fun n => n ≡ a [MOD q])

lemma mem_members {b y q a n : ℕ} :
    n ∈ members b y q a ↔ n ∈ pals b y ∧ n ≡ a [MOD q] := mem_filter

lemma member_unit {b y q a n k : ℕ} (hn : n ∈ members b y q a) (ha : a.Coprime q) :
    n.Coprime (q * b ^ k) := by
  obtain ⟨h,h'⟩ := mem_members.mp hn
  exact Nat.coprime_mul_iff_right.mpr ⟨h'.gcd_eq.trans ha,
    (base_unit (mem_pals.mp h).2.2.2).pow_right k⟩

lemma member_mod {b y q a n m k : ℕ} (hn : n ∈ members b y q a)
    (hm : m ∈ members b y q a) (hq : q.Coprime (mb b)) (he : n % b ^ k = m % b ^ k) :
    n ≡ m [MOD q * b ^ k] :=
  (Nat.modEq_and_modEq_iff_modEq_mul ((base_unit hq).pow_right k)).mp
    ⟨(mem_members.mp hn).2.trans (mem_members.mp hm).2.symm,he⟩

end

end PalSieve
