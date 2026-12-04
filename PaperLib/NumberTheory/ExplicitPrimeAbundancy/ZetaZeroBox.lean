module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert

/-!
# Box-Counting Vanishing and Height-Certified Bounds for Zeta Zeros

This module provides definitional, vanishing, height-certification, and non-degeneracy results for
`RiemannZeta.zetaZeroCount` and `RiemannZeta.zetaZerosInBox` under standard Lean axioms.

## Main declarations

- `RiemannZeta.zetaZeroCount_def`, `RiemannZeta.zetaZeroCount_eq_zero_iff`,
  `RiemannZeta.zetaZeroCount_pos_iff`, `RiemannZeta.zetaZeroCount_eq_zero_of_forall`,
  `RiemannZeta.zetaZeroCount_of_lt_zero`, `RiemannZeta.zetaZeroCount_of_one_le`,
  `RiemannZeta.zetaZeroCount_one_eq_zero`:
  definitional and vanishing API for `RiemannZeta.zetaZeroCount`.
- `RiemannZeta.abs_im_gt_of_strip_zero`,
  `RiemannZeta.zetaZeroCount_eq_zero_of_le_twenty_seven_halves`,
  `RiemannZeta.zetaZeroCount_eq_zero_of_half_lt_of_le_top`,
  `RiemannZeta.zetaZeroCount_half_top_ge`, `RiemannZeta.zetaZeroCount_half_top_ge_two_mul`:
  critical-strip nonvanishing height bound, low-height vanishing for $T \le 27/2$ and off-line
  vanishing for $\sigma > 1/2$ with $T \le 4005/2$, and positive non-degeneracy witness
  $3038 \le N(1/2, 4005/2)$.
-/

public section

open Complex Real Filter Set Finset

namespace RiemannZeta

/-- Definitional expansion of `RiemannZeta.zetaZeroCount`. -/
theorem zetaZeroCount_def (σ T : ℝ) :
    zetaZeroCount σ T = ∑ ρ ∈ zetaZerosInBox σ T, zetaZeroOrder ρ :=
  rfl

/-- `RiemannZeta.zetaZeroCount σ T = 0` if and only if `zetaZerosInBox σ T = ∅`. -/
theorem zetaZeroCount_eq_zero_iff {σ T : ℝ} :
    zetaZeroCount σ T = 0 ↔ zetaZerosInBox σ T = ∅ := by
  rw [zetaZeroCount_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    have hζ := (mem_zetaZerosInBox.mp hρ).1
    have hρ1 : ρ ≠ 1 := fun h1 ↦ riemannZeta_one_ne_zero (h1 ▸ hζ)
    exact (zetaZeroOrder_pos_of_eq_zero hζ hρ1).ne' (h ρ hρ)
  · intro h ρ hρ
    rw [h] at hρ
    simp at hρ

/-- `0 < RiemannZeta.zetaZeroCount σ T` if and only if `zetaZerosInBox σ T` is nonempty. -/
theorem zetaZeroCount_pos_iff {σ T : ℝ} :
    0 < zetaZeroCount σ T ↔ (zetaZerosInBox σ T).Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, zetaZeroCount_eq_zero_iff, Finset.nonempty_iff_ne_empty]

/-- Sufficient condition for `RiemannZeta.zetaZeroCount σ T = 0`: no zero of `riemannZeta`
lies in `[σ, 1] × [-T, T]`. -/
theorem zetaZeroCount_eq_zero_of_forall {σ T : ℝ}
    (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ ≤ ρ.re → ρ.re ≤ 1 → ¬ |ρ.im| ≤ T) :
    zetaZeroCount σ T = 0 := by
  rw [zetaZeroCount_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
  exact h ρ hζ hlo hhi him

/-- For `T < 0`, the box `[σ, 1] × [-T, T]` is empty, so `RiemannZeta.zetaZeroCount σ T = 0`. -/
@[simp]
theorem zetaZeroCount_of_lt_zero {σ T : ℝ} (hT : T < 0) :
    zetaZeroCount σ T = 0 :=
  zetaZeroCount_eq_zero_of_forall fun ρ _ _ _ him ↦
    not_le_of_gt hT ((abs_nonneg ρ.im).trans him)

/-- For all `1 ≤ σ` and `T : ℝ`, `RiemannZeta.zetaZeroCount σ T = 0` by nonvanishing on
`Re s ≥ 1`. -/
theorem zetaZeroCount_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    zetaZeroCount σ T = 0 :=
  zetaZeroCount_eq_zero_of_forall fun _ hζ hlo _ _ ↦
    riemannZeta_ne_zero_of_one_le_re (hσ.trans hlo) hζ

/-- Boundary case `σ = 1`: `RiemannZeta.zetaZeroCount 1 T = 0` for every `T : ℝ`. -/
@[simp]
theorem zetaZeroCount_one_eq_zero (T : ℝ) : zetaZeroCount 1 T = 0 :=
  zetaZeroCount_of_one_le le_rfl T

/-- On the open critical strip `0 < ρ.re < 1`, `TauCeti.LFunctions.zetaEntireCompletion ρ = 0`
if and only if `riemannZeta ρ = 0`. -/
private lemma zetaEntireCompletion_eq_zero_iff_of_strip {ρ : ℂ}
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    TauCeti.LFunctions.zetaEntireCompletion ρ = 0 ↔ riemannZeta ρ = 0 := by
  have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hre0; exact lt_irrefl _ hre0
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre1; exact lt_irrefl _ hre1
  have hΓ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hρ0 hρ1, riemannZeta_def_of_ne_zero hρ0]
  simp only [mul_eq_zero, sub_eq_zero, hρ0, hρ1, false_or, div_eq_zero_iff, hΓ, or_false]

/-- Every critical-strip zero `ρ` of `riemannZeta` satisfies `(27 / 2 : ℝ) < |ρ.im|`. -/
theorem abs_im_gt_of_strip_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) : (27 / 2 : ℝ) < |ρ.im| := by
  have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
    (zetaEntireCompletion_eq_zero_iff_of_strip hre0 hre1).mpr hζ
  have hmem : ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mpr hξ
  exact Nat.ExplicitPrimeAbundancy.abs_im_gt_of_zetaZeroSupport ⟨ρ, hmem⟩

/-- Low-height base case: `RiemannZeta.zetaZeroCount σ T = 0` whenever `0 ≤ σ` and
`T ≤ 27 / 2`. -/
theorem zetaZeroCount_eq_zero_of_le_twenty_seven_halves {σ T : ℝ}
    (hσ : 0 ≤ σ) (hT : T ≤ 27 / 2) : zetaZeroCount σ T = 0 := by
  rw [zetaZeroCount_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox hσ hρ
  obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
  have hgt := abs_im_gt_of_strip_zero hζ hre0 hre1
  linarith

/-- Off-critical-line vanishing up to height `4005 / 2`: by `riemannHypothesis_up_to_top`,
`RiemannZeta.zetaZeroCount σ T = 0` whenever `1 / 2 < σ` and `T ≤ 4005 / 2`. -/
theorem zetaZeroCount_eq_zero_of_half_lt_of_le_top {σ T : ℝ}
    (hσ : 1 / 2 < σ) (hT : T ≤ 4005 / 2) : zetaZeroCount σ T = 0 := by
  rw [zetaZeroCount_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox (by linarith) hρ
  obtain ⟨hζ, hlo, _, him⟩ := mem_zetaZerosInBox.mp hρ
  have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
    (zetaEntireCompletion_eq_zero_iff_of_strip hre0 hre1).mpr hζ
  have hmem : ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mpr hξ
  have hrh := Nat.ExplicitPrimeAbundancy.riemannHypothesis_up_to_top
    (ρ := ⟨ρ, hmem⟩) (him.trans hT)
  linarith [hrh.1]

/-- Positive non-degeneracy witness including upper and lower half-plane critical-line zeros:
`3038 ≤ RiemannZeta.zetaZeroCount (1 / 2) (4005 / 2)`. -/
theorem zetaZeroCount_half_top_ge_two_mul :
    3038 ≤ zetaZeroCount (1 / 2) (4005 / 2) := by
  classical
  obtain ⟨zA, hcardA, hmemA⟩ := Nat.ExplicitPrimeAbundancy.tableA_hardyZ_zeros
  obtain ⟨zB, hcardB, hmemB⟩ := Nat.ExplicitPrimeAbundancy.tableB_hardyZ_zeros
  have hdisjAB : Disjoint zA zB := by
    rw [Finset.disjoint_left]
    intro t htA htB
    linarith [(hmemA t htA).2.1, (hmemB t htB).1]
  set zAB : Finset ℝ := zA ∪ zB
  have hcardAB : zAB.card = 1519 := by
    rw [Finset.card_union_of_disjoint hdisjAB, hcardA, hcardB]
  have hmemAB : ∀ t ∈ zAB, (27 / 2 : ℝ) < t ∧ t < 4005 / 2 ∧ hardyZ t = 0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with hA | hB
    · have h := hmemA t hA; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
    · have h := hmemB t hB; exact ⟨by linarith [h.1], h.2.1, h.2.2⟩
  set zNeg : Finset ℝ := zAB.image Neg.neg
  have hdisjNeg : Disjoint zAB zNeg := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht2
    linarith [(hmemAB (-u) ht1).1, (hmemAB u hu).1]
  set zAll : Finset ℝ := zAB ∪ zNeg
  have hcardNeg : zNeg.card = 1519 := by
    rw [Finset.card_image_of_injective _ neg_injective, hcardAB]
  have hcardAll : zAll.card = 3038 := by
    rw [Finset.card_union_of_disjoint hdisjNeg, hcardAB, hcardNeg]
  have hmemAll : ∀ t ∈ zAll, |t| ≤ 4005 / 2 ∧ hardyZ t = 0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with hpos | hneg
    · have h := hmemAB t hpos
      rw [abs_of_pos (by linarith [h.1])]
      exact ⟨h.2.1.le, h.2.2⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hneg
      have h := hmemAB u hu
      rw [abs_neg, abs_of_pos (by linarith [h.1]), hardyZ_neg]
      exact ⟨h.2.1.le, h.2.2⟩
  let emb : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I
  have hemb_inj : Function.Injective emb := by
    intro t₁ t₂ heq
    have him := congrArg Complex.im heq
    simpa [emb] using him
  set S : Finset ℂ := zAll.image emb
  have hS_card : S.card = 3038 := by
    rw [Finset.card_image_of_injective _ hemb_inj, hcardAll]
  have hS_sub : S ⊆ zetaZerosInBox (1 / 2) (4005 / 2) := by
    intro ρ hρ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨him, hZ⟩ := hmemAll t ht
    have hre : (emb t).re = 1 / 2 := by simp [emb]
    have him' : (emb t).im = t := by simp [emb]
    rw [mem_zetaZerosInBox]
    exact ⟨(hardyZ_eq_zero_iff t).mp hZ, by linarith, by linarith, by rwa [him']⟩
  rw [zetaZeroCount_def]
  calc 3038 = S.card := hS_card.symm
    _ = ∑ _ρ ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ ρ ∈ S, zetaZeroOrder ρ := by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hζ := (mem_zetaZerosInBox.mp (hS_sub hρ)).1
        have hρ1 : ρ ≠ 1 := fun h1 ↦ riemannZeta_one_ne_zero (h1 ▸ hζ)
        exact zetaZeroOrder_pos_of_eq_zero hζ hρ1
    _ ≤ ∑ ρ ∈ zetaZerosInBox (1 / 2) (4005 / 2), zetaZeroOrder ρ :=
        Finset.sum_le_sum_of_subset hS_sub

/-- Positive non-degeneracy witness: `1519 ≤ RiemannZeta.zetaZeroCount (1 / 2) (4005 / 2)` (while
`RiemannZeta.zetaZeroCount 1 (4005 / 2) = 0`). -/
theorem zetaZeroCount_half_top_ge : 1519 ≤ zetaZeroCount (1 / 2) (4005 / 2) :=
  (by norm_num : 1519 ≤ 3038).trans zetaZeroCount_half_top_ge_two_mul

end RiemannZeta

end
