import PalSieve.Ranges
import PalSieve.Counterexample
import Mathlib.Data.Nat.Digits.Lemmas

/-! A second presentation of the main statements using list reversal, the
square-free predicate, pair counts and unnormalized exponential sums. -/

namespace PalSieve.Conventions

noncomputable section

open Finset

/-- Read one place in the little-endian digit list. -/
theorem place {b n i : ℕ} (hb : 2 ≤ b) (h : i < (Nat.digits b n).length) :
    (Nat.digits b n)[i] = n / b ^ i % b := by
  induction i generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn] at h
    rw [getElem_congr (Nat.digits_eq_cons_digits_div hb hn) rfl]
    simp
  | succ i ih =>
    by_cases hn : n = 0
    · simp [hn] at h
    have e := Nat.digits_eq_cons_digits_div hb hn
    have h' : i < (Nat.digits b (n / b)).length := by simpa [e] using h
    rw [getElem_congr e rfl, List.getElem_cons_succ, ih h', Nat.div_div_eq_div_mul, pow_succ']

theorem reverse_iff {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    (Nat.digits b n).reverse = Nat.digits b n ↔ PalSieve.Pal b n := by
  have hl := Nat.digits_len b n hb hn.ne'
  constructor
  · intro h i hi
    have hi' : i < (Nat.digits b n).length := by omega
    have hrev : i < (Nat.digits b n).reverse.length := by rwa [List.length_reverse]
    have r := getElem_congr h (i := i) rfl hrev
    rw [List.getElem_reverse, place hb, place hb, hl, Nat.add_sub_cancel] at r
    exact r.symm
  · intro h
    apply List.ext_getElem (List.length_reverse)
    intro i h₁ h₂
    rw [List.getElem_reverse, place hb, place hb, hl, Nat.add_sub_cancel]
    exact (h i (by omega)).symm

/-- The positive palindromes coprime to the fixed base factor. -/
def numbers (b : ℕ) (y : ℝ) :=
  (Icc 1 ⌊y⌋₊).filter fun n =>
    (Nat.digits b n).reverse = Nat.digits b n ∧ n.Coprime (b^3-b)

theorem numbers_eq {b : ℕ} (hb : 2 ≤ b) (y : ℝ) :
    numbers b y = PalSieve.palsAt b y := by
  ext n
  by_cases hn : 0 < n
  · simp only [numbers, PalSieve.palsAt, PalSieve.pals, PalSieve.mb, mem_filter, reverse_iff hb hn]
  · have he : n = 0 := by omega
    simp [numbers, PalSieve.palsAt, PalSieve.pals, he]

def inClass (b q : ℕ) (a : ℤ) (y : ℝ) :=
  (numbers b y).filter fun n : ℕ => (n:ℤ) % q = a % q

def correction (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1/(p:ℝ)^2)⁻¹

/-- Here the square-free restriction is imposed by a predicate. -/
def trueError (b q : ℕ) (a : ℤ) (y : ℝ) : ℝ :=
  |(((inClass b q a y).filter Squarefree).card:ℝ) -
   6 * correction (b^3-b) * correction q / (Real.pi^2 * q) * (numbers b y).card|

theorem exact_error {b : ℕ} (hb : 2 ≤ b) (q : ℕ) (a : ℤ) (y : ℝ) :
    trueError b q a y = PalSieve.squareError b q a y := by
  have eh : inClass b q a y = PalSieve.residueAt b q a y := by
    unfold inClass
    rw [numbers_eq hb]
    rfl
  unfold trueError
  rw [numbers_eq hb,eh]
  have hc (s : Finset ℕ) : ((s.filter Squarefree).card:ℝ) =
      ∑ n ∈ s, (ArithmeticFunction.moebius n:ℝ)^2 := by
    have f (n : ℕ) : (ArithmeticFunction.moebius n:ℝ)^2 =
        if Squarefree n then 1 else 0 := by
      rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
      split <;> simp
    simp_rw [f]
    rw [← sum_filter]
    simp
  rw [hc]
  rfl

def countsAt (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧
  ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q → Q ≤ x^(θ-ε) →
    (∑ q ∈ (Icc 1 ⌊Q⌋₊).filter (fun q => q.Coprime (b^3-b)),
      sSup {z | ∃ (a : ℤ) (y : ℝ), Int.gcd a q = 1 ∧ 1 ≤ y ∧ y ≤ x ∧
              z = trueError b q a y}) ≤
        K * (Real.sqrt x * Real.exp (-σ * Real.sqrt (Real.log x)))

/-- Switching to the usual digit list and a set cardinality preserves the level. -/
theorem count_equivalence {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} :
    countsAt b θ ↔ PalSieve.SquarefreeLevel b θ := by
  unfold countsAt PalSieve.SquarefreeLevel
  simp_rw [exact_error hb]
  constructor
  · intro h ε he he'
    obtain ⟨σ,K,hs,hK,hh⟩ := h ε he he'
    refine ⟨σ,K,hs,hK,?_⟩
    intro x Q hx hq h
    rw [PalSieve.distribution_eq b (show 1 ≤ x by linarith)]
    exact hh x Q hx hq h
  · intro h ε he he'
    obtain ⟨σ,K,hs,hK,hh⟩ := h ε he he'
    refine ⟨σ,K,hs,hK,?_⟩
    intro x Q hx hq h
    have hh' := hh x Q hx hq h
    rw [PalSieve.distribution_eq b (show 1 ≤ x by linarith)] at hh'
    exact hh'

theorem squarefree_list_version (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) : countsAt b (1/8) ∧ countsAt b (1/10) :=
  ⟨(count_equivalence hb).mpr (PalSieve.one_eighth hV hb),
   (count_equivalence hb).mpr (PalSieve.one_tenth_direct hV hb)⟩

def blockOf (b : ℕ) (X : ℝ) :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => X < 2*(n:ℝ)).filter fun n => n.Coprime (b^3-b)

/-- Every pair has its own unrestricted residue and endpoint. -/
def blockError (b : ℕ) (D Q x : ℝ) : ℝ :=
  ∑ d ∈ blockOf b D, ∑ q ∈ blockOf b Q,
    sSup {z | ∃ (a : ℤ) (y : ℝ), 1 ≤ y ∧ y ≤ x ∧
      z = |((inClass b (q*d^2) a y).card:ℝ) - (numbers b y).card / ((q*d^2:ℕ):ℝ)|}

theorem block_eq {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) (D Q : ℝ) :
    blockError b D Q x = PalSieve.unweighted b x D Q := by
  rw [PalSieve.unweighted_eq b hx]
  unfold blockError inClass
  simp_rw [numbers_eq hb]
  rfl

def productsAt (b : ℕ) (θ : ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧
    ∀ x D Q : ℝ, 1 ≤ x → 1 ≤ D → 1 ≤ Q → D*Q ≤ A*x^(θ-ε) →
      blockError b D Q x ≤ K * (Real.sqrt x * Real.exp (-σ * Real.sqrt (Real.log x)))

theorem check_products {b : ℕ} (hb : 2 ≤ b) {θ : ℝ}
    (h : PalSieve.ProductWithConstant b θ) : productsAt b θ := by
  intro ε A he ha
  obtain ⟨σ,K,hs,hK,hh⟩ := h ε A he ha
  refine ⟨σ,K,hs,hK,?_⟩
  intro x D Q hx hd hq h
  rw [block_eq hb hx, PalSieve.unweighted_eq b hx]
  exact hh x D Q hx hd hq h

theorem old_product {b : ℕ} (hb : 2 ≤ b) : productsAt b (1/5) :=
  check_products hb (PalSieve.proposition_107 hb)

theorem new_product (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) : productsAt b (1/4) :=
  check_products hb (PalSieve.extended_108 (PalSieve.sieve_input hV) hb)

/-- Write out every digit sum with its original normalization. -/
def ordinary (b N : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range (N-1), ‖∑ a ∈ range b,
    Complex.exp (2 * Real.pi * Complex.I *
      (((a:ℝ) * (((b^(i+1) + b^(2*N-(i+1)) : ℕ) : ℝ) * x) : ℝ) : ℂ))‖

theorem phi_eq {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    PalSieve.Phi b N = ordinary b N := by
  funext x
  unfold PalSieve.Phi PalSieve.whole PalSieve.seg PalSieve.digit
  rw [prod_div_distrib, prod_const, card_range]
  have hb' : (b:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hb')]
  simp only [zero_add]
  rfl

def toBase (b : ℕ) (X : ℝ) := (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime b)

def average (b N : ℕ) (C R β : ℝ) : ℝ :=
  ∑ c ∈ toBase b C, ∑ r ∈ toBase b R,
    ∑ h ∈ (Icc 1 (r*c^2)).filter (fun h => h.Coprime (r*c^2)),
       ordinary b N (h / ((r*c^2:ℕ):ℝ) + β)

theorem average_eq {b : ℕ} (hb : 2 ≤ b) (N : ℕ) (C R β : ℝ) :
    average b N C R β = PalSieve.joint b C R β (PalSieve.Phi b N) := by
  rw [phi_eq hb]
  unfold PalSieve.joint PalSieve.mean PalSieve.unitPairs
  rw [sum_product]
  rfl

theorem digit_bound (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R : ℝ) (N : ℕ), 1 ≤ C → 1 ≤ R → 1 ≤ N →
      R*C ≤ (b:ℝ)^N →
      sSup (Set.range (average b N C R)) ≤
        K * ((b:ℝ)^N)^(1+η) * (R*C^2) *
        (R*C / Real.sqrt ((b:ℝ)^N) + C ^ (-(1/4:ℝ))) := by
  obtain ⟨K,hK,h⟩ := PalSieve.theorem_three (PalSieve.sieve_input hV) hb he
  refine ⟨K,hK,?_⟩
  intro C R N hc hr hn hrc
  rw [show average b N C R = (fun β => PalSieve.joint b C R β (PalSieve.Phi b N)) from
    funext (average_eq hb N C R)]
  exact h C R N hc hr hn hrc

def interval (D : ℝ) := (Icc 1 ⌊D⌋₊).filter fun n : ℕ => D < 2*(n:ℝ)

/-- The omitted zero is tested inside the set of ordered pairs. -/
def pairs (u A : ℤ) (H : ℕ) (D : ℝ) :=
  (range H ×ˢ interval D).filter fun p =>
    (u+A*(p.1:ℤ)) ≠ 0 ∧ p.2^2 ∣ (u+A*(p.1:ℤ)).natAbs

theorem pair_count (u A : ℤ) (H : ℕ) (D : ℝ) :
    ((pairs u A H D).card:ℝ) =
    ∑ t ∈ range H, PalSieve.sqCount D (PalSieve.ap u A t) := by
  unfold pairs PalSieve.sqCount PalSieve.sqDivs PalSieve.ap
  simp only [card_filter, sum_product, Nat.cast_sum]
  rfl

theorem progression (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {C η : ℝ} (hc : 1 ≤ C) (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X D : ℝ) (u A : ℤ) (H : ℕ),
      2 ≤ X → 1 ≤ D → D ≤ X^(2*C) → Int.gcd u A = 1 →
      (∀ t ∈ range H, |((u+A*(t:ℤ):ℤ):ℝ)| ≤ X^C) →
      ((pairs u A H D).card:ℝ) ≤ K * X^η * (1 + H/D) := by
  simp_rw [pair_count]
  exact PalSieve.progression_tail hV hc he

/-- One residue and one endpoint per modulus throughout the sum over divisors. -/
def trueTail (b : ℕ) (x Q D : ℝ) : ℝ :=
  ∑ q ∈ blockOf b Q, sSup {z | ∃ (a : ℤ) (y : ℝ), Int.gcd a q = 1 ∧ 1 ≤ y ∧ y ≤ x ∧
    z = ∑ d ∈ (interval D).filter (fun d => d.Coprime (q*(b^3-b))),
      (((inClass b q a y).filter fun n => d^2 ∣ n).card:ℝ)}

theorem tail_identity {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 1 ≤ x) (Q D : ℝ) :
    trueTail b x Q D = PalSieve.sqTail b x Q D := by
  unfold trueTail inClass
  simp_rw [numbers_eq hb]
  exact (PalSieve.tail_eq b hx Q D).symm

theorem tail (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ x Q D : ℝ, 2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ Real.sqrt x →
    trueTail b x Q D ≤ K*x^η*(Q+Real.sqrt (x*Q/D)) := by
  obtain ⟨K,hK,h⟩ := PalSieve.palindrome_tail hV he hb
  refine ⟨K,hK,?_⟩
  intro x Q D hx hq hd hD
  rw [tail_identity hb (show 1 ≤ x by linarith)]
  exact h x Q D hx hq hd hD

theorem tail_in_range (hV : RadicalSieve.TruncatedVojtaMovingTargets)
    {b : ℕ} (hb : 2 ≤ b) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ x Q D : ℝ, 2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ Real.sqrt x →
    Q * D ≤ x → trueTail b x Q D ≤ K * x ^ ((1:ℝ)/2 + η) * Real.sqrt (Q / D) := by
  obtain ⟨K,hK,h⟩ := PalSieve.palindrome_tail_product hV he hb
  refine ⟨K,hK,?_⟩
  intro x Q D hx hq hd hD hw
  rw [tail_identity hb (show 1 ≤ x by linarith)]
  exact h x Q D hx hq hd hD hw

theorem tail_counterexample {η : ℝ} (he : η < 1/4) (K : ℝ) (hK : 0 < K) (X : ℝ) :
    ∃ x D : ℝ, 2 ≤ x ∧ X < x ∧ 1 ≤ D ∧ D = Real.sqrt x ∧ x < x * D ∧
      K * x ^ ((1:ℝ)/2 + η) * Real.sqrt (x / D) < trueTail 10 x x D := by
  obtain ⟨x,D,hx,hX,hd,hD,hw,hh⟩ := PalSieve.tail_obstruction he K hK X
  refine ⟨x,D,hx,hX,hd,hD,hw,?_⟩
  rwa [tail_identity (by norm_num : 2 ≤ 10) (show 1 ≤ x by linarith)]

end

end PalSieve.Conventions
