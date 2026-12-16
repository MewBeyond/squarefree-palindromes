import PalSieve.Means

namespace PalSieve

noncomputable section

open Finset RadicalSieve

/-- Functions on the circle, with equality tested by the basic character. -/
def Circular (f : ℝ → ℝ) : Prop := ∀ ⦃x y : ℝ⦄, phase x = phase y → f x = f y

lemma Circular.sq {f : ℝ → ℝ} (h : Circular f) : Circular (fun x => f x ^ 2) :=
  fun _ _ e => congrArg (· ^ 2) (h e)

lemma Circular.mul {f g : ℝ → ℝ} (h : Circular f) (k : Circular g) :
    Circular (fun x => f x * g x) := fun _ _ e => congrArg₂ (· * ·) (h e) (k e)

lemma seg_circular (b N L M : ℕ) : Circular (seg b N L M) :=
  fun _ _ h => seg_phase h _ _ _ _

lemma phi_circular (b N : ℕ) : Circular (Phi b N) :=
  fun _ _ h => phi_shift h _ _

def rep (m a : ℕ) := if a % m = 0 then m else a % m

lemma rep_mem {m : ℕ} (hm : 0 < m) (a : ℕ) : rep m a ∈ classes m := by
  rw [classes,mem_Icc,rep]
  have := Nat.mod_lt a hm
  split <;> omega

lemma rep_mod (m a : ℕ) : rep m a ≡ a [MOD m] := by
  rw [rep]
  split
  next h => simp [Nat.ModEq,h]
  next => exact Nat.mod_modEq a m

def nonzeroClasses (m : ℕ) := Ico 1 m

lemma nonzero_subset (m : ℕ) : nonzeroClasses m ⊆ classes m :=
  fun _ h => mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩

lemma rep_reduced {A m i : ℕ} (hm : 0 < m) (hA : A.Coprime m) (hi : i ∈ reduced m) :
    rep m (A*i) ∈ reduced m :=
  mem_filter.mpr ⟨rep_mem hm _,(rep_mod m _).gcd_eq.trans
    (hA.mul_left (mem_filter.mp hi).2)⟩

lemma rep_nonzero {A m i : ℕ} (hm : 0 < m) (hA : A.Coprime m)
    (hi : i ∈ nonzeroClasses m) : rep m (A*i) ∈ nonzeroClasses m := by
  obtain ⟨hi0,him⟩ := mem_Ico.mp hi
  have h : A*i % m ≠ 0 := by
    intro he
    have hd := hA.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero he)
    exact him.not_ge (Nat.le_of_dvd hi0 hd)
  rw [rep,if_neg h,nonzeroClasses,mem_Ico]
  exact ⟨Nat.pos_of_ne_zero h, Nat.mod_lt _ hm⟩

lemma permute_classes {f : ℝ → ℝ} (hf : Circular f) {A m : ℕ} (hm : 0 < m)
    (hA : A.Coprime m) {s : Finset ℕ} (hs : s ⊆ classes m)
    (h : ∀ i ∈ s, rep m (A*i) ∈ s) (β : ℝ) :
    (∑ i ∈ s, f (A * (i / (m : ℝ) + β))) =
      ∑ i ∈ s, f (i / (m : ℝ) + A * β) := by
  let g (i : ℕ) := rep m (A*i)
  have hinj : Set.InjOn g ↑s := by
    intro i hi j hj he
    have hmod : A * i ≡ A * j [MOD m] :=
      (rep_mod m _).symm.trans ((show g i ≡ g j [MOD m] from he ▸ Nat.ModEq.refl _).trans
        (rep_mod m _))
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp (hs hi)
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp (hs hj)
    exact (hmod.cancel_left_of_coprime hA.symm).eq_of_abs_lt (by rw [abs_lt]; omega)
  have heq : s.image g = s := eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injOn hinj).ge
  conv_rhs => rw [← heq,sum_image hinj]
  refine sum_congr rfl fun i _ => hf ?_
  rw [mul_add,← mul_div_assoc,phase_add,phase_add]
  have hu := phase_mod hm (rep_mod m (A*i))
  rw [Nat.cast_mul] at hu
  rw [← hu]

lemma joint_move {b : ℕ} (C R β : ℝ) (M : ℕ) {f : ℝ → ℝ} (hf : Circular f) :
    joint b C R β (fun x => f ((b : ℝ)^M*x)) = joint b C R ((b : ℝ)^M*β) f := by
  apply sum_congr rfl
  intro p hp
  have hm := modulus_pos (unit_subset b C R hp)
  have hA := (modulus_unit hp).pow_left M
  simpa only [Nat.cast_pow] using permute_classes hf hm hA (s := reduced (modulus p))
    (filter_subset _ _) (fun _ hi => rep_reduced hm hA hi) β

/-- Permutation and the terminal segment factorization, with a real exponent. -/
theorem terminal_shift {m b N M : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hbm : b.Coprime m) (h : M ≤ N) (β δ : ℝ) :
    (∑ i ∈ reduced m,
      ‖piece b N M (N-M-1) (i / (m : ℝ) + β)‖ ^ δ) =
      ∑ i ∈ reduced m, Phi b (N-M) (i / (m : ℝ) + (b : ℝ)^M*β) ^ δ := by
  have hf : Circular (fun x => Phi b (N-M) x ^ δ) :=
    fun _ _ e => congrArg (fun y : ℝ => y ^ δ) (phi_shift e _ _)
  have hA := hbm.pow_left M
  have hp := permute_classes hf hm hA (s := reduced m) (filter_subset _ _)
    (fun _ hi => rep_reduced hm hA hi) β
  rw [Nat.cast_pow] at hp
  refine Eq.trans ?_ hp
  apply sum_congr rfl
  intro i _
  have hseg := seg_move b (by omega : M+(N-M-1) ≤ N) (i / (m : ℝ) + β)
  rw [seg_eq,seg_eq] at hseg
  rw [phi_eq hb]
  exact congrArg (fun z : ℝ => z ^ δ)
    (div_left_inj' (by positivity : (b : ℝ)^(N-M-1) ≠ 0) |>.mp hseg)

end

end PalSieve
