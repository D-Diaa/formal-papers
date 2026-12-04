module

public import PaperLib.Combinatorics.SetFamily.ShallowPacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real-Exponent Primal-Shatter and Shallow Packing Lemma

This module extends `PaperLib.Combinatorics.SetFamily.ShallowPacking` to arbitrary non-negative
real trace exponents `p : ℝ` (`0 ≤ p`): whenever `𝒜 ⊆ X.powerset` has `𝒜.vcDim ≤ d` and
satisfies `(#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁` for every `U ⊆ X` (with `0 ≤ C₀`,
`1 ≤ C₁`), every `s`-Hamming-separated subfamily has size at most
`max 1 (shallowPackingConstReal d p C₀ C₁ * (#X / s) ^ p)`, and any indexed family into
`X.powerset` admits a partition into at most `shallowPackingConstReal d p C₀ C₁ * (#X / s) ^ p`
parts of symmetric-difference diameter at most `2 * s` when `0 < s ≤ #X`.

## Main declarations

- `Finset.shallowPackingConstReal`, `Finset.shallowPackingConstReal_def`,
  `Finset.shallowPackingConstReal_nonneg`, `Finset.shallowPackingConstReal_pos`,
  `Finset.one_le_shallowPackingConstReal`: explicit constant `2 * (C₀ + C₁) * (8 * d + 4) ^ p`.
- `Finset.card_le_max_one_of_vcDim_le_of_card_trace_le_rpow`,
  `Finset.card_le_of_vcDim_le_of_card_trace_le_rpow`,
  `Finset.IsHammingSeparated.card_le_max_one_of_vcDim_le_of_card_trace_le_rpow`,
  `Finset.IsHammingSeparated.card_le_of_vcDim_le_of_card_trace_le_rpow`: real-exponent
  primal-shatter / shallow packing bounds.
- `Finset.exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_rpow`,
  `Finset.exists_subset_isHammingSeparated_card_le_of_card_trace_le_rpow`,
  `Finset.exists_partition_card_symmDiff_le_of_card_trace_le_rpow`: greedy `s`-packing cover and
  `2s`-diameter partition theorems for real exponents `p ≥ 0`.
- `Finset.exists_shallowPackingReal_witness_fin_four`: concrete joint non-vacuity witness at
  fractional exponent `p = 3 / 2` on `Fin 4`.
-/

@[expose] public section

namespace Finset

/-! ### 1. Explicit real-exponent shallow-packing constant -/

section Constant

/-- Explicit constant `2 * (C₀ + C₁) * (8 * d + 4) ^ p` in the primal-shatter (shallow) packing
bound for set families of VC-dimension at most `d` and real-exponent trace growth
`C₀ * (#U) ^ p + C₁` (`0 ≤ p`). -/
noncomputable def shallowPackingConstReal (d : ℕ) (p C₀ C₁ : ℝ) : ℝ :=
  2 * (C₀ + C₁) * (8 * (d : ℝ) + 4) ^ p

/-- Definitional unfolding of `Finset.shallowPackingConstReal`. -/
theorem shallowPackingConstReal_def (d : ℕ) (p C₀ C₁ : ℝ) :
    shallowPackingConstReal d p C₀ C₁ = 2 * (C₀ + C₁) * (8 * (d : ℝ) + 4) ^ p :=
  rfl

/-- Nonnegativity of `Finset.shallowPackingConstReal` when `0 ≤ C₀` and `0 ≤ C₁`. -/
theorem shallowPackingConstReal_nonneg {d : ℕ} {p C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    0 ≤ shallowPackingConstReal d p C₀ C₁ := by
  rw [shallowPackingConstReal_def]
  positivity

/-- Strict positivity of `Finset.shallowPackingConstReal` when `0 ≤ C₀` and `0 < C₁`. -/
theorem shallowPackingConstReal_pos {d : ℕ} {p C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) :
    0 < shallowPackingConstReal d p C₀ C₁ := by
  rw [shallowPackingConstReal_def]
  positivity

/-- Unit lower bound `1 ≤ shallowPackingConstReal d p C₀ C₁` when `0 ≤ p`, `0 ≤ C₀`, and
`1 ≤ C₁`. -/
theorem one_le_shallowPackingConstReal {d : ℕ} {p C₀ C₁ : ℝ}
    (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) :
    1 ≤ shallowPackingConstReal d p C₀ C₁ := by
  rw [shallowPackingConstReal_def]
  have hpow : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) ^ p :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) d]) hp
  nlinarith

end Constant

/-! ### 2. Real-exponent shallow packing theorems -/

section ShallowPackingReal

variable {α : Type*} [DecidableEq α]

/-- **Mustafa–Chazelle–Welzl Primal-Shatter (Shallow) Packing Lemma** for non-negative real
exponents `p ≥ 0` (general `max 1` form for all `0 < s`): if `𝒜 ⊆ X.powerset` has VC-dimension at
most `d`, satisfies `(#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁` for every `U ⊆ X` with `0 ≤ C₀`
and `1 ≤ C₁`, and has pairwise symmetric difference at least `s > 0`, then
`(#𝒜 : ℝ) ≤ max 1 (shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p)`. -/
theorem card_le_max_one_of_vcDim_le_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ max 1 (shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p) := by
  by_cases hcard1 : #𝒜 ≤ 1
  · exact le_trans (by exact_mod_cast hcard1) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right 1 _)
    rw [shallowPackingConstReal_def]
    have htrace_X : 𝒜.trace X = 𝒜 := by
      ext A; simp only [mem_trace]
      exact ⟨fun ⟨B, hB, h⟩ ↦ by rwa [← h, inter_eq_right.mpr (mem_powerset.mp (hsub hB))],
        fun hA ↦ ⟨A, hA, inter_eq_right.mpr (mem_powerset.mp (hsub hA))⟩⟩
    have hsX : s ≤ (#X : ℝ) := by
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #𝒜)
      exact (hsep hA hB hAB).trans (Nat.cast_le.mpr (card_le_card
        (symmDiff_subset_union.trans (union_subset (mem_powerset.mp (hsub hA))
          (mem_powerset.mp (hsub hB))))))
    have hX_pos : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le hs hsX
    have h8d4_pos : (0 : ℝ) < 8 * (d : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hdiv_ge_one : (1 : ℝ) ≤ (#X : ℝ) / s := (one_le_div hs).mpr hsX
    have hbase_ge_one : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by nlinarith
    have hone_le_pow : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
      rw [← Real.mul_rpow h8d4_pos.le (by positivity)]
      exact Real.one_le_rpow hbase_ge_one hp
    by_cases hs_small : s ≤ 8 * (d : ℝ) + 4
    · have hX_le_base : (#X : ℝ) ≤ (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by
        have h1 : (1 : ℝ) ≤ (8 * (d : ℝ) + 4) / s := (one_le_div hs).mpr hs_small
        calc
          (#X : ℝ) = (#X : ℝ) * 1 := (mul_one _).symm
          _ ≤ (#X : ℝ) * ((8 * (d : ℝ) + 4) / s) := mul_le_mul_of_nonneg_left h1 hX_pos.le
          _ = (8 * (d : ℝ) + 4) * ((#X : ℝ) / s) := by ring
      have hXpow : (#X : ℝ) ^ p ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
        rw [← Real.mul_rpow h8d4_pos.le (by positivity)]
        exact Real.rpow_le_rpow hX_pos.le hX_le_base hp
      have hA_le : (#𝒜 : ℝ) ≤ C₀ * (#X : ℝ) ^ p + C₁ := by
        simpa only [htrace_X] using htrace X subset_rfl
      have hprod_nonneg : 0 ≤ (C₀ + C₁) * ((8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p) := by
        positivity
      nlinarith
    · push Not at hs_small
      set r : ℝ := (8 * (d : ℝ) + 4) * ((#X : ℝ) / s)
      set k : ℕ := Nat.ceil r
      have hr_pos : 0 < r := by positivity
      have hr_lt_X : r < (#X : ℝ) := by
        have h1 : (8 * (d : ℝ) + 4) / s < 1 := (div_lt_one hs).mpr hs_small
        calc
          r = ((8 * (d : ℝ) + 4) / s) * (#X : ℝ) := by simp only [r]; ring
          _ < 1 * (#X : ℝ) := mul_lt_mul_of_pos_right h1 hX_pos
          _ = (#X : ℝ) := one_mul _
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hr_pos)
      have hkX : k ≤ #X := Nat.ceil_le.mpr hr_lt_X.le
      have hk_ge_r : r ≤ (k : ℝ) := Nat.le_ceil r
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm1_lt_r : ((k - 1 : ℕ) : ℝ) < r := by
        have hlt := Nat.ceil_lt_add_one hr_pos.le
        rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      let B : ℝ := C₀ * ((k - 1 : ℕ) : ℝ) ^ p + C₁
      have hB : ∀ U ∈ X.powersetCard (k - 1), (#(𝒜.trace U) : ℝ) ≤ B := fun U hU ↦ by
        obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
        simpa only [B, hUcard] using htrace U hUX
      have hdc := shallow_double_count_ineq hsub hvc hs.le hsep hk1 hkX hB
      have hcoef : s / 4 ≤ s / 2 - (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) := by
        have hnum : ((#X - k + 1 : ℕ) : ℝ) ≤ (#X : ℝ) := by exact_mod_cast (by omega)
        have h1 : (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) ≤ ((#X : ℝ) / r) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hnum hk_pos.le).trans
            (div_le_div_of_nonneg_left hX_pos.le hr_pos hk_ge_r)) (Nat.cast_nonneg d)
        have h2 : ((#X : ℝ) / r) * (d : ℝ) = (d : ℝ) * s / (8 * (d : ℝ) + 4) := by
          simp only [r]; field_simp
        have h3 : (d : ℝ) * s / (8 * (d : ℝ) + 4) ≤ s / 4 := by
          rw [div_le_div_iff₀ h8d4_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d, hs.le]
        linarith
      have hA_le_2B : (#𝒜 : ℝ) ≤ 2 * B := by
        have h1 : (s / 4) * (#𝒜 : ℝ) ≤ (s / 2) * B :=
          (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hdc
        exact le_of_mul_le_mul_left (by linarith : s * (#𝒜 : ℝ) ≤ s * (2 * B)) hs
      have hkm1_pow : ((k - 1 : ℕ) : ℝ) ^ p ≤ (8 * (d : ℝ) + 4) ^ p * ((#X : ℝ) / s) ^ p := by
        rw [← Real.mul_rpow h8d4_pos.le (by positivity)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hkm1_lt_r.le hp
      dsimp only [B] at hA_le_2B
      nlinarith

/-- **Mustafa–Chazelle–Welzl Primal-Shatter (Shallow) Packing Lemma** for non-negative real
exponents `p ≥ 0` under `0 < s ≤ #X`. -/
theorem card_le_of_vcDim_le_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ))
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
  have h1 : (1 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
    have hpow : (1 : ℝ) ≤ ((#X : ℝ) / s) ^ p := Real.one_le_rpow ((one_le_div hs).mpr hsX) hp
    have hC : (1 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ :=
      one_le_shallowPackingConstReal hp hC₀ hC₁
    nlinarith
  exact (card_le_max_one_of_vcDim_le_of_card_trace_le_rpow hsub hvc hp hC₀ hC₁ htrace hs hsep).trans
    (max_le h1 le_rfl)

/-- **Real-exponent Primal-Shatter Packing Lemma** for strictly `s`-Hamming-separated families
(general `max 1` form for all `0 < s`). -/
theorem IsHammingSeparated.card_le_max_one_of_vcDim_le_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d)
    (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s) :
    (#𝒜 : ℝ) ≤ max 1 (shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p) :=
  Finset.card_le_max_one_of_vcDim_le_of_card_trace_le_rpow hsub hvc hp hC₀ hC₁ htrace hs
    hsep.pairwise_le

/-- **Real-exponent Primal-Shatter Packing Lemma** for strictly `s`-Hamming-separated families
under `0 < s ≤ #X`. -/
theorem IsHammingSeparated.card_le_of_vcDim_le_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d)
    (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    (#𝒜 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p :=
  Finset.card_le_of_vcDim_le_of_card_trace_le_rpow hsub hvc hp hC₀ hC₁ htrace hs hsX
    hsep.pairwise_le

end ShallowPackingReal

/-! ### 3. Real-exponent greedy `s`-net and `2s`-diameter partition corollaries -/

section GreedyNetReal

variable {α : Type*} [DecidableEq α]

private lemma card_symmDiff_triangle_real (A B C : Finset α) :
    #(symmDiff A C) ≤ #(symmDiff A B) + #(symmDiff B C) := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := fun x hx ↦ by
    simp only [mem_symmDiff, mem_union] at hx ⊢; by_cases hxB : x ∈ B <;> tauto
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- **Shallow `s`-net / maximal packing cover** for real exponents `p ≥ 0` (general `max 1` form
for all `0 < s`). -/
theorem exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁) (hs : 0 < s) :
    ∃ ℳ ⊆ 𝒜, IsHammingSeparated s ℳ ∧
      (#ℳ : ℝ) ≤ max 1 (shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p) ∧
      ∀ A ∈ 𝒜, ∃ M ∈ ℳ, (#(symmDiff A M) : ℝ) ≤ s := by
  obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcov⟩ :=
    exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜 hs
  have hℳtrace : ∀ U ⊆ X, (#(ℳ.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁ := fun U hUX ↦
    (Nat.cast_le.mpr (card_le_card (trace_mono_left hℳ𝒜 U))).trans (htrace U hUX)
  exact ⟨ℳ, hℳ𝒜, hℳsep, hℳsep.card_le_max_one_of_vcDim_le_of_card_trace_le_rpow
    (hℳ𝒜.trans hsub) ((vcDim_mono hℳ𝒜).trans hvc) hp hC₀ hC₁ hℳtrace hs, hℳcov⟩

/-- **Shallow `s`-net / maximal packing cover** for real exponents `p ≥ 0` under `0 < s ≤ #X`. -/
theorem exists_subset_isHammingSeparated_card_le_of_card_trace_le_rpow
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    ∃ ℳ ⊆ 𝒜, IsHammingSeparated s ℳ ∧
      (#ℳ : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p ∧
      ∀ A ∈ 𝒜, ∃ M ∈ ℳ, (#(symmDiff A M) : ℝ) ≤ s := by
  obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcard, hℳcov⟩ :=
    exists_subset_isHammingSeparated_card_le_max_one_of_card_trace_le_rpow
      hsub hvc hp hC₀ hC₁ htrace hs
  have h1 : (1 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p := by
    have hpow : (1 : ℝ) ≤ ((#X : ℝ) / s) ^ p := Real.one_le_rpow ((one_le_div hs).mpr hsX) hp
    have hC : (1 : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ :=
      one_le_shallowPackingConstReal hp hC₀ hC₁
    nlinarith
  exact ⟨ℳ, hℳ𝒜, hℳsep, hℳcard.trans (max_le h1 le_rfl), hℳcov⟩

/-- **Shallow `2s`-diameter partition theorem** for real exponents `p ≥ 0`: whenever `0 < s ≤ #X`
and `univ.image N ⊆ X.powerset` has VC-dimension at most `d` and real-exponent trace growth
`C₀ * (#U) ^ p + C₁`, `V` admits a partition into
`m ≤ shallowPackingConstReal d p C₀ C₁ * (#X / s) ^ p` parts of symmetric-difference diameter at
most `2 * s`. -/
theorem exists_partition_card_symmDiff_le_of_card_trace_le_rpow
    {V : Type*} [Fintype V] {X : Finset α} {N : V → Finset α} {d : ℕ} {p C₀ C₁ s : ℝ}
    (hsub : ∀ v, N v ⊆ X) (hvc : (univ.image N).vcDim ≤ d) (hp : 0 ≤ p)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (htrace : ∀ U ⊆ X, (#((univ.image N).trace U) : ℝ) ≤ C₀ * (#U : ℝ) ^ p + C₁)
    (hs : 0 < s) (hsX : s ≤ (#X : ℝ)) :
    ∃ (m : ℕ) (part : V → Fin m),
      (m : ℝ) ≤ shallowPackingConstReal d p C₀ C₁ * ((#X : ℝ) / s) ^ p ∧
      ∀ u v, part u = part v → (#(symmDiff (N u) (N v)) : ℝ) ≤ 2 * s := by
  classical
  let 𝒜 : Finset (Finset α) := univ.image N
  have h𝒜sub : 𝒜 ⊆ X.powerset := fun A hA ↦ by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA; exact mem_powerset.mpr (hsub v)
  obtain ⟨ℳ, _, _, hℳcard, hℳcov⟩ :=
    exists_subset_isHammingSeparated_card_le_of_card_trace_le_rpow
      h𝒜sub hvc hp hC₀ hC₁ htrace hs hsX
  have hcenter : ∀ v : V, ∃ M ∈ ℳ, (#(symmDiff (N v) M) : ℝ) ≤ s := fun v ↦
    hℳcov (N v) (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
  let c : V → ℳ := fun v ↦ ⟨Classical.choose (hcenter v), (Classical.choose_spec (hcenter v)).1⟩
  let e : ℳ ≃ Fin #ℳ := ℳ.equivFin
  refine ⟨#ℳ, fun v ↦ e (c v), hℳcard, fun u v huv ↦ ?_⟩
  have hc_eq : (c u : Finset α) = (c v : Finset α) := congrArg Subtype.val (e.injective huv)
  have hu : (#(symmDiff (N u) (c u : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter u)).2
  have hv : (#(symmDiff (N v) (c v : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter v)).2
  have htri : (#(symmDiff (N u) (N v)) : ℝ) ≤
      (#(symmDiff (N u) (c u : Finset α)) : ℝ) + (#(symmDiff (c u : Finset α) (N v)) : ℝ) := by
    exact_mod_cast card_symmDiff_triangle_real (N u) (c u : Finset α) (N v)
  rw [hc_eq] at hu htri; rw [symmDiff_comm (c v : Finset α) (N v)] at htri; linarith

end GreedyNetReal

/-! ### 4. Joint non-vacuity witness at fractional exponent `p = 3 / 2` -/

section Witness

/-- Concrete joint non-vacuity witness on `Fin 4` at fractional exponent `p = 3 / 2`:
the 4-element singleton family `𝒜 = {{0}, {1}, {2}, {3}}` on `X = univ` satisfies `#𝒜 = 4`,
`𝒜.vcDim = 1`, strict `1`-Hamming separation, `1 ≤ #X`, and
`#(𝒜.trace U) ≤ (#U) ^ (3 / 2 : ℝ) + 1` for all `U ⊆ X`, together with the real-exponent
shallow-packing conclusion. -/
theorem exists_shallowPackingReal_witness_fin_four :
    ∃ (X : Finset (Fin 4)) (𝒜 : Finset (Finset (Fin 4))),
      𝒜 ⊆ X.powerset ∧ #𝒜 = 4 ∧ 𝒜.vcDim = 1 ∧ IsHammingSeparated 1 𝒜 ∧ (1 : ℝ) ≤ (#X : ℝ) ∧
      (∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ 1 * (#U : ℝ) ^ (3 / 2 : ℝ) + 1) ∧
      (#𝒜 : ℝ) ≤ shallowPackingConstReal 1 (3 / 2 : ℝ) 1 1 * ((#X : ℝ) / 1) ^ (3 / 2 : ℝ) := by
  obtain ⟨X, 𝒜, hsub, hcard, hvc, hsep, hX1, htrace1, _⟩ :=
    exists_shallowPacking_witness_fin_four
  have htrace : ∀ U ⊆ X, (#(𝒜.trace U) : ℝ) ≤ 1 * (#U : ℝ) ^ (3 / 2 : ℝ) + 1 := by
    intro U hUX
    have h1 := htrace1 U hUX
    have hpow1 : (#U : ℝ) ^ (1 : ℝ) ≤ (#U : ℝ) ^ (3 / 2 : ℝ) := by
      by_cases hU0 : #U = 0
      · simp [hU0]
      · have h1U : (1 : ℝ) ≤ (#U : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hU0)
        exact Real.rpow_le_rpow_of_exponent_le h1U (by norm_num)
    rw [Real.rpow_one] at hpow1
    linarith
  exact ⟨X, 𝒜, hsub, hcard, hvc, hsep, hX1, htrace,
    hsep.card_le_of_vcDim_le_of_card_trace_le_rpow hsub hvc.le (by norm_num)
      (by norm_num) (by norm_num) htrace (by norm_num) hX1⟩

end Witness

end Finset
