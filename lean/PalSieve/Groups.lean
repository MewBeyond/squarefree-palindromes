import PalSieve.Short
import PalSieve.Mirror
import PalSieve.Windows

namespace PalSieve

noncomputable section

open Finset RadicalSieve

lemma covered_ap {A u v : ℕ} (hA : 0 < A)
    (s : Finset ℕ) (hmin : ∀ n ∈ s, u ≤ n) (hmax : ∀ n ∈ s, n ≤ v)
    (he : ∀ n ∈ s, u ≡ n [MOD A])
    (h : ℕ) (hv : v = u + A * h) (D : ℝ) :
    (∑ n ∈ s, sqCount D n) ≤ (∑ t ∈ range (h+1), sqCount D (ap u A t)) := by
  let f (t : ℕ) := u + A * t
  have hsub : s ⊆ (range (h+1)).image f := by
    intro n hn
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (hmin n hn)).mp (he n hn)
    have hh := hmax n hn
    have h₀ := hmin n hn
    have ht' : A * t ≤ A * h := by omega
    exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.mul_le_mul_left_iff hA).mp ht')),by unfold f; omega⟩
  have hinj : Set.InjOn f ↑(range (h+1)) := by
    intro t _ z _ hz
    exact Nat.eq_of_mul_eq_mul_left hA (Nat.add_left_cancel hz)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sqCount_nonneg _ _)).trans ?_
  rw [sum_image hinj]
  exact sum_le_sum fun i _ => by simp [f, ap]

lemma real_length {x Q D B b q h : ℝ}
    (hx : 0 < x) (hq : 0 < q) (hb : 0 < b) (hB : 0 < B)
    (hQ : 0 < Q) (hD : 0 < D) (hle : Q < 2*q)
    (hscale : Real.sqrt (x / (Q*D)) ≤ B*b)
    (hgap : q * B * h * B ≤ b * x) :
    h ≤ 2 * b^3 * D := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hscale 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q * B ^ 2)
  calc
    _ = q * B * h * B := by ring
    _ ≤ b * x := hgap
    _ ≤ b * ((B*b) ^ 2 * (Q*D)) := by gcongr
    _ ≤ b * ((B*b) ^ 2 * (2*q*D)) := by gcongr
    _ = _ := by ring

def quasi (b y q a k L r : ℕ) : Finset ℕ :=
  (members b y q a).filter fun n => Nat.log b n = L ∧ n % b ^ k = r

lemma quasi_span {b y q a k L r : ℕ} (hb : 2 ≤ b) (hq : q.Coprime (mb b)) {u v : ℕ}
    (hu : u ∈ quasi b y q a k L r) (hv : v ∈ quasi b y q a k L r) :
    u ≡ v [MOD q * b ^ k] ∧ (v - u) * b ^ k ≤ b * u := by
  obtain ⟨hu,hl,he⟩ := mem_filter.mp hu
  obtain ⟨hv,hl',he'⟩ := mem_filter.mp hv
  obtain ⟨h,h'⟩ := And.intro (mem_pals.mp (mem_members.mp hu).1)
    (mem_pals.mp (mem_members.mp hv).1)
  exact ⟨member_mod hu hv hq (he.trans he'.symm),
    mirror_gap hb h.1 h.2.2.1 h'.2.2.1 hl hl' (he.trans he'.symm)⟩

lemma quasi_bound (hV : TruncatedVojtaMovingTargets) {η : ℝ} (he : 0 < η)
    {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x Q D : ℝ) (y q a k L r : ℕ),
      2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ x ^ 2 → (y : ℝ) ≤ x →
      q ∈ block Q → q.Coprime (mb b) → a.Coprime q →
      Real.sqrt (x / (Q * D)) ≤ (b : ℝ)^k * b →
      (∑ n ∈ quasi b y q a k L r, sqCount D n) ≤ K * x ^ η := by
  obtain ⟨K,hK,hap⟩ := progression_tail hV (le_refl 1) he
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨K * (2 + 2 * (b : ℝ)^3),by positivity,?_⟩
  intro x Q D y q a k L r hx hQ hD hDx hy hq hq' ha hscale
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hD0 : 0 < D := by linarith
  let s := quasi b y q a k L r
  rcases s.eq_empty_or_nonempty with h|h
  · rw [show quasi b y q a k L r = ∅ from h,sum_empty]
    positivity
  let u := s.min' h
  let v := s.max' h
  have hu : u ∈ s := s.min'_mem h
  have hv : v ∈ s := s.max'_mem h
  have huv : u ≤ v := s.min'_le _ hv
  have hvy := (mem_pals.mp (mem_members.mp (mem_filter.mp hv).1).1).2.1
  have hvx := (Nat.cast_le.mpr hvy).trans hy
  have hux := (Nat.cast_le.mpr huv).trans hvx
  obtain ⟨hmod,hgap⟩ := quasi_span hb hq' hu hv
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' huv).mp hmod
  let A := q * b ^ k
  have hg : Int.gcd u A = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact member_unit (mem_filter.mp hu).1 ha
  obtain ⟨hq0,_,hq2⟩ := mem_block.mp hq
  have hA : 0 < A := Nat.mul_pos hq0 (pow_pos (by omega) _)
  have hv' : v = u + A * t := by unfold A; omega
  have hz : ∀ i ∈ range (t+1), |(ap u A i : ℝ)| ≤ x ^ (1 : ℝ) := by
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hle : u + A * i ≤ v := hv' ▸ by gcongr
    simp only [ap,Int.cast_add,Int.cast_mul,Int.cast_natCast,Real.rpow_one]
    rw [abs_of_nonneg (by positivity)]
    exact (show (u : ℝ) + A * i ≤ v by exact_mod_cast hle).trans hvx
  have ht' : (t : ℝ) ≤ 2 * (b : ℝ)^3 * D := by
    apply real_length hx0 (by positivity : (0 : ℝ) < q) hb'
      (by positivity : (0 : ℝ) < (b : ℝ)^k) hQ0 hD0 hq2 hscale
    rw [ht] at hgap
    exact le_trans (by exact_mod_cast hgap :
      (q : ℝ) * b^k * t * b^k ≤ (b : ℝ) * u) (by gcongr)
  have hcost : 1 + ((t+1 : ℕ) : ℝ) / D ≤ 2 + 2 * (b : ℝ)^3 := by
    push_cast
    rw [← le_sub_iff_add_le',div_le_iff₀ hD0]
    linarith
  have hdc : D ≤ x ^ (2 * (1 : ℝ)) := by norm_num; exact hDx
  calc
    _ ≤ _ := covered_ap hA s (fun n hn => s.min'_le n hn) (fun n hn => s.le_max' n hn)
      (fun n hn => (quasi_span hb hq' hu hn).1) t hv' D
    _ ≤ _ := hap x D u A (t+1) hx hD hdc hg hz
    _ ≤ K * x ^ η * (2 + 2 * (b : ℝ)^3) := by gcongr
    _ = _ := by ring

lemma depth_upper {b : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (b : ℝ) ^ depth b x ≤ 1 + x := by
  rcases le_or_gt 1 x with h|h
  · exact (depth_low _ h).trans (by linarith)
  · rw [depth,Nat.floor_eq_zero.mpr h,show Nat.log b 0 = 0 by simp,pow_zero]
    linarith

lemma members_bound (hV : TruncatedVojtaMovingTargets) {η : ℝ} (he : 0 < η)
    {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x Q D : ℝ) (y q a : ℕ),
      2 ≤ x → 1 ≤ Q → 1 ≤ D → D ≤ x ^ 2 → (y : ℝ) ≤ x →
      q ∈ block Q → q.Coprime (mb b) → a.Coprime q →
      (∑ n ∈ members b y q a, sqCount D n) ≤
        K * x ^ η * (1 + Real.sqrt (x / (Q * D))) := by
  let ρ := η / 2
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨K,hK,hquasi⟩ := quasi_bound hV hr hb
  refine ⟨2 * (1 + ρ⁻¹) * K,by positivity,?_⟩
  intro x Q D y q a hx hQ hD hDx hy hq hq' ha
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  let Z := Real.sqrt (x / (Q * D))
  have hz : 0 ≤ Z := Real.sqrt_nonneg _
  let k := depth b Z
  let s := members b y q a
  let U (L : ℕ) := s.filter fun n => Nat.log b n = L
  have cover (n) (hn : n ∈ s) : ∃ L ∈ levels b x, n ∈ U L := by
    have hny := (mem_pals.mp (mem_members.mp hn).1).2.1
    exact ⟨Nat.log b n, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (hny.trans (Nat.le_floor hy)))), mem_filter.mpr ⟨hn,rfl⟩⟩
  have one (L : ℕ) : (∑ n ∈ U L, sqCount D n) ≤ (1 + Z) * (K * x ^ ρ) := by
    have cov (n) (hn : n ∈ U L) : ∃ r ∈ range (b^k), n ∈ quasi b y q a k L r := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact ⟨_,mem_range.mpr (Nat.mod_lt n (pow_pos (by omega : 0 < b) k)),
        mem_filter.mpr ⟨h₁,h₂,rfl⟩⟩
    refine (sum_cover (U L) (range (b^k)) (quasi b y q a k L)
      (f := fun n => sqCount D n) (fun _ => sqCount_nonneg _ _) cov).trans ?_
    apply sum_budget _ _ (by positivity)
    · exact fun r _ => hquasi x Q D y q a k L r hx hQ hD hDx hy hq hq' ha
        (depth_high hb Z).le
    · rw [card_range,Nat.cast_pow]
      exact depth_upper hz
  calc
    _ ≤ _ := sum_cover s _ U (f := fun n => sqCount D n)
      (fun n => sqCount_nonneg _ _) cover
    _ ≤ 2 * logs x * ((1 + Z) * (K * x ^ ρ)) :=
      sum_budget _ (card_levels hb hx1) (by positivity) (fun L _ => one L)
    _ ≤ 2 * ((1 + ρ⁻¹) * x ^ ρ) * ((1 + Z) * (K * x ^ ρ)) :=
      mul_le_mul_of_nonneg_right (by gcongr; exact logs_power hr hx1) (by positivity)
    _ = _ := by
      rw [show x ^ η = x ^ ρ * x ^ ρ by rw [← Real.rpow_add hx0]; unfold ρ; ring_nf]
      unfold Z
      ring

end

end PalSieve
