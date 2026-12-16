import PalSieve.Col

namespace PalSieve

noncomputable section

open Finset RadicalSieve


/-- A nearest-integer digit. Ties are resolved by the floor convention. -/
def carry (b : ℕ) (u : ℝ) : ℤ := round ((b:ℝ)*u) - b * round u

lemma carry_range {b : ℕ} (hb : 2 ≤ b) (u : ℝ) :
    carry b u ∈ Icc (-(b:ℤ)) b := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : |(carry b u : ℝ)| ≤ b := by
    rw [carry,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      show (round ((b:ℝ)*u):ℝ)-b*round u =
        b*(u-round u) - (b*u-round (b*u)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [abs_sub_round u,abs_sub_round (b*u)]
  rw [mem_Icc]
  exact_mod_cast abs_le.mp h

lemma round_near {x : ℝ} {a : ℤ} (h : |x-a| < 1/2) : round x = a := by
  by_contra hn
  have ht := one_le_abs_int (sub_ne_zero.mpr hn)
  rw [Int.cast_sub,le_abs] at ht
  rw [abs_lt] at h
  obtain ⟨_,_⟩ := abs_le.mp (abs_sub_round x)
  rcases ht with ht|ht <;> linarith

lemma carry_zero {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (h : Near (1 / (2*(b:ℝ))) x) : carry b x = 0 := by
  obtain ⟨a,ha⟩ := h
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have h₀ := round_near (ha.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith)))
  have h₁ : |(b:ℝ)*x - ((b*a:ℤ):ℝ)| < 1/2 := by
    rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,abs_of_pos hb0]
    exact (mul_lt_mul_of_pos_left ha hb0).trans_eq (by field_simp)
  rw [carry,h₀,round_near h₁,sub_self]

def cost (u : ℝ) (a : ℤ) : ℝ := if a = 0 then 1 else u

lemma cost_nonneg {u : ℝ} (hp : 0 < u) (a : ℤ) : 0 ≤ cost u a :=
  ite_nonneg zero_le_one hp.le

lemma cost_lower {u : ℝ} (hl : u ≤ 1) (a : ℤ) : u ≤ cost u a := by
  unfold cost;split <;> simp_all

lemma cost_sum (b : ℕ) (u : ℝ) :
    (∑ a ∈ Icc (-(b:ℤ)) b, cost u a) = 1 + 2*b*u := by
  have h : (0:ℤ) ∈ Icc (-(b:ℤ)) b := by simp
  have he (a : ℤ) : cost u a = (if a = 0 then 1-u else 0) + u := by
    rw [cost];split <;> ring
  simp only [he,sum_add_distrib,sum_ite_eq',if_pos h,sum_const,nsmul_eq_mul,Int.card_Icc]
  rw [show ((b:ℤ)+1- -b).toNat = 2*b+1 by omega]
  push_cast;ring

def word (b n : ℕ) (u : ℝ) (i : Fin n) := carry b ((b:ℝ)^i.val*u)

def alphabet (b n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(b:ℤ)) b

lemma word_mem {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (u : ℝ) :
    word b n u ∈ alphabet b n :=
  Fintype.mem_piFinset.mpr fun _ => carry_range hb _

def codeCost {n : ℕ} (u : ℝ) (w : Fin n → ℤ) := ∏ i, cost u (w i)

lemma code_sum (b n : ℕ) (u : ℝ) :
    (∑ w ∈ alphabet b n, codeCost u w) = (1 + 2*b*u)^n := by
  have h := prod_univ_sum (fun _ : Fin n => Icc (-(b:ℤ)) b)
    (fun _ a => cost u a)
  simp only [cost_sum,prod_const,card_univ,Fintype.card_fin] at h
  exact h.symm

lemma same_word {b n : ℕ} {x y : ℝ} (h₀ : round x = round y)
    (h : word b n x = word b n y) :
    round ((b:ℝ)^n*x) = round ((b:ℝ)^n*y) := by
  suffices ∀ j ≤ n, round ((b:ℝ)^j*x) = round ((b:ℝ)^j*y) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    have he := congrFun h ⟨j,hj⟩
    change carry b ((b:ℝ)^j*x) = carry b ((b:ℝ)^j*y) at he
    rw [carry,carry,ih (by omega),sub_left_inj] at he
    rw [pow_succ',mul_assoc,mul_assoc]
    exact he

lemma word_width {b n : ℕ} (hb : 2 ≤ b) {β x y : ℝ}
    (h₀ : round ((mb b:ℝ)*(x+β)) = round ((mb b:ℝ)*(y+β)))
    (h : word b n ((mb b:ℝ)*(x+β)) = word b n ((mb b:ℝ)*(y+β))) :
    |x-y| ≤ 1 / (b:ℝ)^n := by
  have he := same_word h₀ h
  have h₁ := abs_sub_round ((b:ℝ)^n*((mb b:ℝ)*(x+β)))
  have h₂ := abs_sub_round ((b:ℝ)^n*((mb b:ℝ)*(y+β)))
  rw [he] at h₁
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hm : (1:ℝ) ≤ mb b := by exact_mod_cast mb_pos hb
  rw [le_div_iff₀ (by positivity),← abs_of_pos (pow_pos hp n),← abs_mul]
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hm)
  rw [← abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ mb b),← abs_mul,abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

end

end PalSieve
