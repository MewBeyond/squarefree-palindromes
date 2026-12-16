import PalSieve.Mirror
import PalSieve.Windows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

def units (m : ℕ) (s : Finset ℕ) := s.filter fun q => q.Coprime m

abbrev cut (m : ℕ) (X : ℝ) := units m (upto X)

abbrev band (m : ℕ) (X : ℝ) := units m (block X)

lemma mem_band {m q : ℕ} {X : ℝ} :
    q ∈ band m X ↔ q ∈ block X ∧ q.Coprime m := mem_filter

lemma mem_cut {m q : ℕ} {X : ℝ} :
    q ∈ cut m X ↔ q ∈ upto X ∧ q.Coprime m := mem_filter

lemma card_band (m : ℕ) {X : ℝ} (hx : 0 ≤ X) :
    ((band m X).card : ℝ) ≤ X :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (card_block hx)

lemma sum_bands {m : ℕ} {x : ℝ} {f : ℕ → ℝ} {K : ℝ} (hx : 1 ≤ x)
    (hf : ∀ i, 0 ≤ f i) (hk : 0 ≤ K)
    (h : ∀ D : ℝ, 1 ≤ D → D ≤ x → (∑ n ∈ band m D, f n) ≤ K) :
    (∑ n ∈ cut m x, f n) ≤ 2 * logs x * K := by
  simp only [cut,band,units,sum_filter] at h ⊢
  exact sum_dyadic hx (fun i => ite_nonneg (hf i) le_rfl) hk h

def peak {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (insert 0 (s.image f)).max' (insert_nonempty _ _)

lemma peak_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : 0 ≤ peak s f :=
  le_max' _ _ (mem_insert_self _ _)

lemma le_peak {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s) (f : ι → ℝ) :
    f i ≤ peak s f := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f hi))

lemma peak_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ i ∈ s, f i ≤ M) : peak s f ≤ M := by
  rw [peak,max'_le_iff]
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact h i hi

/-- The two finite maxima differ only in the residue restriction.
The endpoint coordinate is the integer part of the real endpoint. -/
def maxUnit (x : ℝ) (q : ℕ) (f : ℕ → ℕ → ℝ) :=
  peak (units q (range q) ×ˢ upto x) (fun z => f z.1 z.2)

def maxAll (x : ℝ) (q : ℕ) (f : ℕ → ℕ → ℝ) :=
  peak (range q ×ˢ upto x) (fun z => f z.1 z.2)

lemma maxUnit_nonneg (x : ℝ) (q : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ maxUnit x q f :=
  peak_nonneg _ _

lemma maxAll_nonneg (x : ℝ) (q : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ maxAll x q f :=
  peak_nonneg _ _

lemma maxUnit_le {x A : ℝ} {q : ℕ} {f : ℕ → ℕ → ℝ} (hA : 0 ≤ A)
    (h : ∀ a y : ℕ, a.Coprime q → y ∈ upto x → f a y ≤ A) : maxUnit x q f ≤ A := by
  apply peak_le hA
  rintro ⟨a,y⟩ hz
  obtain ⟨ha,hy⟩ := mem_product.mp hz
  exact h a y (mem_filter.mp ha).2 hy

lemma le_maxUnit {x : ℝ} {a y q : ℕ} (ha : a < q) (hg : a.Coprime q)
    (hy : y ∈ upto x) (f : ℕ → ℕ → ℝ) : f a y ≤ maxUnit x q f :=
  le_peak (i := (a,y)) (s := units q (range q) ×ˢ upto x) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ha,hg⟩,hy⟩) (fun z => f z.1 z.2)

lemma le_maxAll {x : ℝ} {a y q : ℕ} (ha : a < q) (hy : y ∈ upto x)
    (f : ℕ → ℕ → ℝ) : f a y ≤ maxAll x q f :=
  le_peak (i := (a,y)) (mem_product.mpr ⟨mem_range.mpr ha,hy⟩) (fun z => f z.1 z.2)

def representative (a : ℤ) (q : ℕ) : ℕ := (a % q).toNat

lemma rep_facts (a : ℤ) {q : ℕ} (hq : 0 < q) :
    representative a q < q ∧
    (representative a q).gcd q = Int.gcd a q ∧
    ∀ n : ℕ, n ≡ representative a q [MOD q] ↔ (n : ℤ) % q = a % q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hh : (representative a q : ℤ) = a % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hq'.ne')
  have h : representative a q < q := Int.ofNat_lt.mp (hh.trans_lt (Int.emod_lt_of_pos a hq'))
  refine ⟨h,?_,?_⟩
  · rw [← Int.gcd_natCast_natCast,hh,Int.emod_def,sub_eq_add_neg,← mul_neg,
      Int.gcd_add_mul_left_left]
  · intro n
    rw [Nat.ModEq,Nat.mod_eq_of_lt h,← hh,← Int.natCast_emod,Int.ofNat_inj]

lemma floor_endpoint {y x : ℝ} (hy : 1 ≤ y) (hx : y ≤ x) : ⌊y⌋₊ ∈ upto x :=
  mem_upto.mpr ⟨(Nat.one_le_floor_iff y).mpr hy,
    (Nat.floor_le (by linarith : 0 ≤ y)).trans hx⟩

def pop (b y : ℕ) : ℝ := (pals b y).card

lemma pop_nonneg (b y : ℕ) : 0 ≤ pop b y := Nat.cast_nonneg _

def classCount (b y q a : ℕ) : ℝ := (members b y q a).card

def sqIn (b y q a d : ℕ) : ℝ :=
  ((members b y q a).filter fun n => d ^ 2 ∣ n).card

lemma sqIn_nonneg (b y q a d : ℕ) : 0 ≤ sqIn b y q a d := Nat.cast_nonneg _

def sqTail (b : ℕ) (x Q D : ℝ) : ℝ :=
  ∑ q ∈ band (mb b) Q, maxUnit x q fun a y =>
    ∑ d ∈ band (q * mb b) D, sqIn b y q a d

def pairError (b : ℕ) (x : ℝ) (q d : ℕ) : ℝ :=
  maxAll x (q * d ^ 2) fun a y =>
    |classCount b y (q * d ^ 2) a - pop b y / ((q : ℝ) * d ^ 2)|

def unweighted (b : ℕ) (x D Q : ℝ) : ℝ :=
  ∑ d ∈ band (mb b) D, ∑ q ∈ band (mb b) Q, pairError b x q d

def termError (b y q a d : ℕ) : ℝ :=
  |sqIn b y q a d - pop b y / ((q : ℝ) * d ^ 2)|

def pairBlock (b : ℕ) (x Q D : ℝ) : ℝ :=
  ∑ q ∈ band (mb b) Q, maxUnit x q fun a y =>
    ∑ d ∈ band (q * mb b) D, termError b y q a d

lemma pairError_nonneg (b : ℕ) (x : ℝ) (q d : ℕ) : 0 ≤ pairError b x q d :=
  maxAll_nonneg _ _ _

lemma unweighted_nonneg (b : ℕ) (x D Q : ℝ) : 0 ≤ unweighted b x D Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pairError_nonneg _ _ _ _

lemma pairBlock_nonneg (b : ℕ) (x Q D : ℝ) : 0 ≤ pairBlock b x Q D :=
  sum_nonneg fun _ _ => maxUnit_nonneg _ _ _

end

end PalSieve
