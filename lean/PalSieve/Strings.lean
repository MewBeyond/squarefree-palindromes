import PalSieve.Digits

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- A reflected digit string with the central place left empty. -/
def code (b k : ℕ) {M a : ℕ} (z : Fin M → Fin a) : ℕ :=
  ∑ i : Fin M, (z i).val * (b ^ i.val + b ^ (2*k-i.val))

def index (b N L : ℕ) {M a : ℕ} (z : Fin M → Fin a) : ℕ :=
  ∑ i : Fin M, (z i).val * weight b N (L+i.val+1)

lemma code_head (b k : ℕ) {M a : ℕ} (hm : M ≤ k) (z : Fin (M+1) → Fin a) :
    code b (k+1) z = (z 0).val * (1 + b ^ (2*k+2)) +
      b * code b k (fun i : Fin M => z i.succ) := by
  rw [code,Fin.sum_univ_succ,code,mul_sum]
  apply congrArg₂ (· + ·)
  · simp [mul_add]
  · apply sum_congr rfl
    intro i _
    rw [Fin.val_succ,show 2*(k+1)-(i.val+1) = (2*k-i.val)+1 by omega,
      pow_succ',pow_succ' b (2*k-i.val)]
    ring

lemma code_bound {b k a M : ℕ} (hb : 2 ≤ b) (ha : a+1 ≤ 2*b)
    (hm : M ≤ k) (z : Fin M → Fin a) :
    code b k z + 2 ≤ 2 * b ^ (2*k+1) := by
  induction M generalizing k with
  | zero =>
    have hh := one_le_pow₀ (n := 2*k+1) (by omega : 1 ≤ b)
    simp only [code,Finset.univ_eq_empty, sum_empty,zero_add]
    omega
  | succ M ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h := Nat.mul_le_mul_left b (ih (k := k) (by omega) (fun i => z i.succ))
    have h' := Nat.mul_le_mul_right (1 + b ^ (2*k+2))
      (show (z 0).val + 2 ≤ 2*b by omega)
    rw [code_head b k (by omega),show 2*(k+1)+1 = 2*k+2+1 by omega,pow_succ b (2*k+2)]
    rw [pow_succ b (2*k+1)] at h' ⊢
    nlinarith only [h,h']

lemma code_top {b k a M : ℕ} (hb : 2 ≤ b) (ha : a+1 ≤ 2*b)
    (hm : M ≤ k) (x y : Fin (M+1) → Fin a)
    (he : code b (k+1) x = code b (k+1) y) :
    (y 0).val < (x 0).val + 2 := by
  have h := Nat.mul_le_mul_left b (code_bound hb ha hm (fun i : Fin M => x i.succ))
  rw [code_head _ _ hm,code_head _ _ hm] at he
  by_contra! hn
  have hh := Nat.mul_le_mul_right (1 + b^(2*k+2)) hn
  rw [pow_succ b (2*k+1)] at he hh
  nlinarith only [hh,h,he,Nat.zero_le (b * code b k (fun i : Fin M => y i.succ))]

lemma code_low {b k a M : ℕ} (hm : M ≤ k) (x : Fin (M+1) → Fin a) :
    code b (k+1) x ≡ (x 0).val [MOD b] := by
  rw [code_head _ _ hm,mul_add,mul_one,add_assoc]
  apply Nat.modEq_iff_dvd.mpr
  have hd : b ∣ (x 0).val * b^(2*k+2) +
      b * code b k (fun i : Fin M => x i.succ) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) (dvd_mul_right _ _)
  push_cast
  simpa using (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd))

lemma close_residues {b u v : ℕ} (hb : 2 ≤ b) (h : u ≡ v [MOD b])
    (hu : u < v+2) (hv : v < u+2) : u = v := by
  rcases lt_trichotomy u v with hl|he|hg
  · have hh := Nat.le_of_dvd (show 0 < v-u by omega) ((Nat.modEq_iff_dvd' hl.le).mp h)
    omega
  · exact he
  · have hh := Nat.le_of_dvd (show 0 < u-v by omega) ((Nat.modEq_iff_dvd' hg.le).mp h.symm)
    omega

lemma code_injective {b k a M : ℕ} (hb : 2 ≤ b) (ha : a+1 ≤ 2*b) (hm : M ≤ k) :
    Function.Injective (code b k (M := M) (a := a)) := by
  induction M generalizing k with
  | zero => intro x y _; exact Subsingleton.elim x y
  | succ M ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    intro x y he
    have hm' : M ≤ k := by omega
    have hg := (code_low (b := b) hm' x).symm.trans
      ((show code b (k+1) x ≡ code b (k+1) y [MOD b] from he ▸ Nat.ModEq.refl _).trans
        (code_low hm' y))
    have heq := close_residues hb hg (code_top hb ha hm' y x he.symm)
      (code_top hb ha hm' x y he)
    rw [code_head _ _ hm',code_head _ _ hm',heq] at he
    have ht := ih hm' (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
      (Nat.add_left_cancel he))
    funext i
    refine Fin.cases (Fin.ext heq) ?_ i
    intro j
    exact congrFun ht j

lemma index_code {b N L M a : ℕ} (h : L+M < N) (z : Fin M → Fin a) :
    index b N L z = b^(L+1) * code b (N-L-1) z := by
  rw [index,code,mul_sum]
  apply sum_congr rfl
  intro i _
  have h₁ : L+i.val+1 = (L+1) + i.val := by omega
  have h₂ : 2*N-(L+i.val+1) = (L+1) + (2*(N-L-1)-i.val) := by omega
  rw [weight,h₂,h₁,pow_add,pow_add]
  ring

lemma index_injective {b N L M a : ℕ} (hb : 2 ≤ b) (ha : a+1 ≤ 2*b)
    (h : L + M < N) : Function.Injective (index b N L (M := M) (a := a)) := by
  intro x y he
  rw [index_code h,index_code h] at he
  exact code_injective hb ha (by omega : M ≤ N-L-1)
    (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < b) _) he)

lemma index_bound {b N L M a : ℕ} (hb : 2 ≤ b) (ha : a+1 ≤ 2*b)
    (h : L+M < N) (z : Fin M → Fin a) : index b N L z < 2 * b ^ (2*N) := by
  have hp : 0 < b := by omega
  have hc := code_bound hb ha (by omega : M ≤ N-L-1) z
  rw [index_code h]
  calc
    _ < b^(L+1) * (2 * b ^ (2*(N-L-1)+1)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp _)
    _ = 2 * b ^ (L+1 + (2*(N-L-1)+1)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))

lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,phase_add,ih]

lemma index_phase {M a : ℕ} (b N L : ℕ) (z : Fin M → Fin a) (x : ℝ) :
    phase (index b N L z * x) =
      ∏ i, phase ((z i).val * (weight b N (L+i.val+1) * x)) := by
  simp only [index,Nat.cast_sum,Nat.cast_mul,sum_mul,phase_sum,mul_assoc]

lemma piece_expand (b N L M : ℕ) (x : ℝ) :
    piece b N L M x =
      ∑ z : Fin M → Fin b, phase (index b N L z * x) := by
  simp only [piece,prod_range,digitSum,sum_range,index_phase]
  exact Fintype.prod_sum (κ := fun _ : Fin M => Fin b)
    (fun i a => phase (a.val * (weight b N (L+i.val+1) * x)))

end

end PalSieve
