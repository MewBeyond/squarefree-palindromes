import PalSieve.Mirror
import PalSieve.Digits

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- Fixed width palindromes, allowing leading zeroes. L is the highest place. -/
def frames (b L : ℕ) : Finset ℕ :=
  (range (b^(L+1))).filter fun n =>
    ∀ j ≤ L, n / b^j % b = n / b^(L-j) % b

lemma mem_frames {b L n : ℕ} : n ∈ frames b L ↔
    n < b^(L+1) ∧ ∀ j ≤ L, n / b^j % b = n / b^(L-j) % b := by
  rw [frames,mem_filter,mem_range]

lemma frames_zero (b : ℕ) : frames b 0 = range b := by
  ext n
  simp [mem_frames]

def wrap (b L a u : ℕ) : ℕ := a + b*u + b^(L+2)*a

lemma wrap_low {b L a u : ℕ} (ha : a < b) (hu : u < b^(L+1)) :
    a + b*u < b^(L+2) := by
  have h := Nat.mul_le_mul_left b (show u+1 ≤ b^(L+1) from hu)
  rw [pow_succ' b (L+1)]
  rw [mul_add,mul_one] at h
  omega

lemma wrap_high {b L a u : ℕ} (hb : 2 ≤ b) (ha : a < b) (hu : u < b^(L+1)) :
    wrap b L a u / b^(L+2) = a := by
  rw [wrap,Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < b) _),
    Nat.div_eq_of_lt (wrap_low ha hu), zero_add]

lemma wrap_size {b L a u : ℕ} (hb : 2 ≤ b) (ha : a < b) (hu : u < b^(L+1)) :
    wrap b L a u < b^(L+2+1) := by
  rw [pow_succ' b (L+2),← Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < b) _),
    wrap_high hb ha hu]
  exact ha

lemma wrap_first {b a : ℕ} (ha : a < b) (L u : ℕ) :
    wrap b L a u % b = a := by
  have h : wrap b L a u = a + b*(u + b^(L+1)*a) := by
    rw [wrap,pow_succ' b (L+1)]; ring
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

lemma wrap_digit {b a j L : ℕ} (hb : 2 ≤ b) (ha : a < b) (u : ℕ) (hj : j ≤ L) :
    wrap b L a u / b^(j+1) % b = u / b^j % b := by
  have hd : b^(j+1)*b ∣ b^(L+2)*a :=
    dvd_mul_of_dvd_left (by rw [← pow_succ];exact pow_dvd_pow b (by omega)) _
  have he : a + b*u ≡ wrap b L a u [MOD b^(j+1)*b] := by
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left]
    exact hd
  rw [← Nat.mod_mul_right_div_self, ← show (a + b*u) % (b^(j+1)*b) =
    wrap b L a u % (b^(j+1)*b) from he,Nat.mod_mul_right_div_self,
    pow_succ' b j,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha,zero_add]

lemma wrap_frame {b a L u : ℕ} (hb : 2 ≤ b) (ha : a < b) (hu : u < b^(L+1)) :
    wrap b L a u ∈ frames b (L+2) ↔ u ∈ frames b L := by
  rw [mem_frames,mem_frames]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hu,?_⟩
    intro i hi
    have he := h (i+1) (by omega)
    rw [show L+2-(i+1) = L-i+1 by omega,wrap_digit hb ha _ hi,
      wrap_digit hb ha _ (Nat.sub_le _ _)] at he
    exact he
  · rintro ⟨_,h⟩
    refine ⟨wrap_size hb ha hu,?_⟩
    intro j hj
    rcases eq_or_ne j 0 with rfl|hj0
    · rw [pow_zero,Nat.div_one,Nat.sub_zero,wrap_first ha,wrap_high hb ha hu,Nat.mod_eq_of_lt ha]
    by_cases he : j = L+2
    · rw [he,Nat.sub_self,wrap_high hb ha hu,Nat.mod_eq_of_lt ha,pow_zero,Nat.div_one,wrap_first ha]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hi : i ≤ L := by omega
    rw [show L+2-(i+1) = L-i+1 by omega,wrap_digit hb ha _ hi,
      wrap_digit hb ha _ (Nat.sub_le _ _)]
    exact h i hi

lemma peel_frame {b L n : ℕ} (hb : 2 ≤ b) (hn : n ∈ frames b (L+2)) :
    ∃ a < b, ∃ u ∈ frames b L, n = wrap b L a u := by
  obtain ⟨hlt,hpal⟩ := mem_frames.mp hn
  have hb0 : 0 < b := by omega
  let a := n / b^(L+2)
  let u := n / b % b^(L+1)
  have ha : a < b := (Nat.div_lt_iff_lt_mul (pow_pos hb0 _)).mpr
    (hlt.trans_eq (pow_succ' b (L+2)))
  have hu : u < b^(L+1) := Nat.mod_lt _ (pow_pos hb0 _)
  have hlow : n % b = a := by
    have h := hpal 0 (Nat.zero_le _)
    rw [pow_zero,Nat.div_one,Nat.sub_zero,Nat.mod_eq_of_lt ha] at h
    exact h
  have he : n = wrap b L a u := by
    have h : u + b^(L+1)*a = n/b := by
      unfold u a
      conv_rhs => rw [← Nat.mod_add_div (n/b) (b^(L+1))]
      rw [Nat.div_div_eq_div_mul,← pow_succ' b (L+1)]
    calc
      n = n%b + b*(n/b) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hlow,← h,wrap,pow_succ' b (L+1)];ring
  exact ⟨a,ha,u,(wrap_frame hb ha hu).mp (he ▸ hn),he⟩

lemma frame_digit {b L n : ℕ} (hb : 2 ≤ b) (hn : n ∈ frames b L) :
    n / b^L < b := (Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < b) _)).mpr
      ((mem_frames.mp hn).1.trans_eq (pow_succ' b L))

lemma wrap_injective {b L : ℕ} (hb : 2 ≤ b) :
    Set.InjOn (fun z : ℕ × ℕ => wrap b L z.1 z.2) ↑(range b ×ˢ frames b L) := by
  rintro ⟨a,u⟩ ha ⟨c,v⟩ hc he
  simp only [mem_coe,mem_product,mem_range] at ha hc
  change wrap b L a u = wrap b L c v at he
  have h : a = c := by
    have hf := congrArg (· % b) he
    simpa only [wrap_first ha.1, wrap_first hc.1] using hf
  subst c
  rw [wrap,wrap,add_left_inj,add_right_inj] at he
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) he)

lemma frame_sum {b : ℕ} (hb : 2 ≤ b) (L : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ frames b (L+2), f n) =
      ∑ a ∈ range b, ∑ u ∈ frames b L, f (wrap b L a u) := by
  let g := fun z : ℕ × ℕ => wrap b L z.1 z.2
  have he : frames b (L+2) = (range b ×ˢ frames b L).image g := by
    ext n
    constructor
    · intro hn
      obtain ⟨a,ha,u,hu,h⟩ := peel_frame hb hn
      exact mem_image.mpr ⟨(a,u),mem_product.mpr ⟨mem_range.mpr ha,hu⟩,h.symm⟩
    · intro hn
      obtain ⟨⟨a,u⟩,h,rfl⟩ := mem_image.mp hn
      obtain ⟨ha,hu⟩ := mem_product.mp h
      exact (wrap_frame hb (mem_range.mp ha) (mem_frames.mp hu).1).mpr hu
  rw [he,sum_image (wrap_injective hb),sum_product]

lemma plus_dvd_mb {b : ℕ} (hb : 2 ≤ b) : b+1 ∣ mb b := by
  rw [mb_factor]
  apply dvd_mul_of_dvd_right
  refine ⟨b-1,?_⟩
  have h : 1 ≤ b := by omega
  have he : (b+1)*(b-1)+1 = b^2 := by
    have he := congrArg (fun t : ℕ => (b+1)*t) (Nat.sub_add_cancel h)
    dsimp at he
    nlinarith
  omega

lemma odd_power {b : ℕ} (hb : 2 ≤ b) (v : ℕ) : b+1 ∣ 1+b^(2*v+1) := by
  have hh : 1 ≡ b^2 [MOD b+1] := by
    have h₁ : 1 ≤ b^2 := one_le_pow₀ (by omega)
    rw [Nat.modEq_iff_dvd' h₁]
    refine ⟨b-1,?_⟩
    have he := congrArg (fun t : ℕ => (b+1)*t) (Nat.sub_add_cancel (by omega : 1 ≤ b))
    dsimp at he
    have he' : (b+1)*(b-1)+1 = b^2 := by nlinarith
    omega
  have h := (hh.pow v).mul_right b
  rw [one_pow,one_mul,← pow_mul,← pow_succ] at h
  rw [← Nat.modEq_zero_iff_dvd]
  exact (h.symm.add_left 1).trans (by simp [Nat.ModEq,add_comm])

theorem even_frame_dvd {b : ℕ} (hb : 2 ≤ b) (v : ℕ) {n : ℕ}
    (hn : n ∈ frames b (2*v+1)) : b+1 ∣ n := by
  induction v generalizing n with
  | zero =>
    change n ∈ frames b 1 at hn
    have h := (mem_frames.mp hn).2 0 (by omega)
    have h₁ := frame_digit hb hn
    rw [pow_zero,Nat.div_one,Nat.sub_zero,Nat.mod_eq_of_lt h₁,pow_one] at h
    exact ⟨n/b,by have h₂ := Nat.mod_add_div n b;rw [h] at h₂; linarith⟩
  | succ v ih =>
    rw [show 2*(v+1)+1 = (2*v+1)+2 by omega] at hn
    obtain ⟨a,_,u,hu,rfl⟩ := peel_frame hb hn
    have he : wrap b (2*v+1) a u = (1+b^(2*(v+1)+1))*a + b*u := by
      rw [wrap,show 2*(v+1)+1 = 2*v+1+2 by omega]; ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (odd_power hb _) _) (dvd_mul_of_dvd_right (ih hu) _)

end

end PalSieve
