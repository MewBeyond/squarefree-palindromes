import PalSieve.Fourier

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- A maximum of nonnegative values can also be expressed as a real supremum. -/
lemma peak_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ) (T : Set ℝ)
    (ht : ∃ v ∈ T, 0 ≤ v)
    (h : ∀ v ∈ T, ∃ i ∈ s, v = f i) (h' : ∀ i ∈ s, f i ∈ T) :
    peak s f = sSup T := by
  obtain ⟨v,hv,hv'⟩ := ht
  have hup (z) (hz : z ∈ T) : z ≤ peak s f := by
    obtain ⟨i,hi,rfl⟩ := h z hz
    exact le_peak hi f
  have hb : BddAbove T := ⟨_,fun _ hz => hup _ hz⟩
  exact le_antisymm (peak_le (hv'.trans (le_csSup hb hv)) fun i hi =>
    le_csSup hb (h' i hi)) (csSup_le ⟨v,hv⟩ hup)

lemma representative_id {a q : ℕ} (ha : a < q) : representative a q = a := by
  rw [representative,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha),Int.toNat_natCast]

theorem unit_sup {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    {f : ℕ → ℕ → ℝ} {F : ℤ → ℝ → ℝ} (hp : 0 ≤ F 1 1)
    (hf : ∀ a y, 1 ≤ y → F a y = f (representative a q) ⌊y⌋₊) :
    maxUnit x q f = sSup {v | ∃ (a : ℤ) (y : ℝ),
      Int.gcd a q = 1 ∧ 1 ≤ y ∧ y ≤ x ∧ v = F a y} := by
  apply peak_sup
  · exact ⟨_,⟨1,1,Int.gcd_one_left _,le_rfl,hx,rfl⟩,hp⟩
  · rintro v ⟨a,y,hg,hy,hxy,rfl⟩
    obtain ⟨ha,he,_⟩ := rep_facts a hq
    exact ⟨(representative a q,⌊y⌋₊),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr ha,he.trans hg⟩,floor_endpoint hy hxy⟩,hf a y hy⟩
  · rintro ⟨a,y⟩ hi
    obtain ⟨ha,hy⟩ := mem_product.mp hi
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    obtain ⟨hy,hxy⟩ := mem_upto.mp hy
    have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
    refine ⟨a,y,(Int.gcd_natCast_natCast a q).trans hg,hy',hxy,?_⟩
    rw [hf _ _ hy',Nat.floor_natCast,representative_id (mem_range.mp ha)]

theorem all_sup {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    {f : ℕ → ℕ → ℝ} {F : ℤ → ℝ → ℝ} (hp : 0 ≤ F 1 1)
    (hf : ∀ a y, 1 ≤ y → F a y = f (representative a q) ⌊y⌋₊) :
    maxAll x q f = sSup {v | ∃ (a : ℤ) (y : ℝ), 1 ≤ y ∧ y ≤ x ∧ v = F a y} := by
  apply peak_sup
  · exact ⟨_,⟨1,1,le_rfl,hx,rfl⟩,hp⟩
  · rintro v ⟨a,y,hy,hxy,rfl⟩
    exact ⟨(representative a q,⌊y⌋₊),mem_product.mpr
      ⟨mem_range.mpr (rep_facts a hq).1,floor_endpoint hy hxy⟩,hf a y hy⟩
  · rintro ⟨a,y⟩ hi
    obtain ⟨ha,hy⟩ := mem_product.mp hi
    obtain ⟨hy,hxy⟩ := mem_upto.mp hy
    have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
    refine ⟨a,y,hy',hxy,?_⟩
    rw [hf _ _ hy',Nat.floor_natCast,representative_id (mem_range.mp ha)]

def palsAt (b : ℕ) (y : ℝ) := pals b ⌊y⌋₊

lemma mem_palsAt {n b : ℕ} {y : ℝ} (hy : 1 ≤ y) :
    n ∈ palsAt b y ↔ 0 < n ∧ (n:ℝ) ≤ y ∧ Pal b n ∧ n.Coprime (mb b) := by
  rw [palsAt,mem_pals,Nat.le_floor_iff (by linarith : 0 ≤ y)]

def residueAt (b q : ℕ) (a : ℤ) (y : ℝ) :=
  (palsAt b y).filter (fun n : ℕ => (n:ℤ) % q = a % q)

lemma residueAt_eq {q : ℕ} (hq : 0 < q) (b : ℕ) (a : ℤ) (y : ℝ) :
    residueAt b q a y = members b ⌊y⌋₊ q (representative a q) := by
  ext n
  rw [residueAt,palsAt,members,mem_filter,mem_filter,(rep_facts a hq).2.2]

def squareError (b q : ℕ) (a : ℤ) (y : ℝ) : ℝ :=
  |(∑ n ∈ residueAt b q a y, (ArithmeticFunction.moebius n : ℝ)^2) -
    6 * S (mb b) * S q / (Real.pi ^ 2 * q) * (palsAt b y).card|

def squareSup (b q : ℕ) (x : ℝ) : ℝ :=
  sSup {v | ∃ (a : ℤ) (y : ℝ), Int.gcd a q = 1 ∧ 1 ≤ y ∧ y ≤ x ∧
    v = squareError b q a y}

theorem distribution_eq (b : ℕ) {x : ℝ} (hx : 1 ≤ x) (Q : ℝ) :
    distribution b x Q = ∑ q ∈ cut (mb b) Q, squareSup b q x := by
  apply sum_congr rfl
  intro q hq
  apply unit_sup hx (mem_upto.mp (mem_cut.mp hq).1).1 (F := squareError b q) (abs_nonneg _)
  intro a y _
  rw [squareError,residueAt_eq (mem_upto.mp (mem_cut.mp hq).1).1]
  rfl

def plainError (b m : ℕ) (a : ℤ) (y : ℝ) : ℝ :=
  |((residueAt b m a y).card:ℝ) - (palsAt b y).card / (m:ℝ)|

def plainSup (b m : ℕ) (x : ℝ) : ℝ :=
  sSup {v | ∃ (a : ℤ) (y : ℝ), 1 ≤ y ∧ y ≤ x ∧ v = plainError b m a y}

theorem unweighted_eq (b : ℕ) {x : ℝ} (hx : 1 ≤ x) (D Q : ℝ) :
    unweighted b x D Q =
    ∑ d ∈ band (mb b) D, ∑ q ∈ band (mb b) Q, plainSup b (q*d^2) x := by
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  have hm : 0 < q*d^2 := Nat.mul_pos (mem_block.mp (mem_band.mp hq).1).1
    (pow_pos (mem_block.mp (mem_band.mp hd).1).1 _)
  apply all_sup hx hm (F := plainError b (q*d^2)) (abs_nonneg _)
  intro a y _
  rw [plainError,residueAt_eq hm,Nat.cast_mul,Nat.cast_pow]
  rfl

def squareBlockAt (b q : ℕ) (D : ℝ) (a : ℤ) (y : ℝ) : ℝ :=
  ∑ d ∈ band (q * mb b) D, (((residueAt b q a y).filter fun n => d^2 ∣ n).card:ℝ)

theorem tail_eq (b : ℕ) {x : ℝ} (hx : 1 ≤ x) (Q D : ℝ) :
    sqTail b x Q D = ∑ q ∈ band (mb b) Q, sSup {v | ∃ (a : ℤ) (y : ℝ),
      Int.gcd a q = 1 ∧ 1 ≤ y ∧ y ≤ x ∧ v = squareBlockAt b q D a y} := by
  apply sum_congr rfl
  intro q hq
  have hm := (mem_block.mp (mem_band.mp hq).1).1
  apply unit_sup hx hm (F := squareBlockAt b q D) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  intro a y _
  rw [squareBlockAt,residueAt_eq hm];rfl

/-- Theorem 1 with the supremum over integer residues and real endpoints. -/
theorem theorem_one (hV : TruncatedVojtaMovingTargets) {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/8) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ x Q : ℝ,
      2 ≤ x → 1 ≤ Q → Q ≤ x^((1:ℝ)/8-ε) →
      (∑ q ∈ cut (mb b) Q, sSup {v | ∃ (a : ℤ) (y : ℝ), Int.gcd a q = 1 ∧
        1 ≤ y ∧ y ≤ x ∧ v =
          |(∑ n ∈ residueAt b q a y, (ArithmeticFunction.moebius n : ℝ)^2) -
            6 * S (mb b) * S q / (Real.pi ^ 2 * q) * (palsAt b y).card|}) ≤
      K * (Real.sqrt x * Real.exp (-σ * Real.sqrt (Real.log x))) := by
  obtain ⟨σ,K,hσ,hK,h⟩ := one_eighth hV hb ε he he'
  refine ⟨σ,K,hσ,hK,?_⟩
  intro x Q hx hq hQ
  have hr := h x Q hx hq hQ
  rw [distribution_eq b (by linarith)] at hr
  exact hr

end

end PalSieve
