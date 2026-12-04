/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring

/-!
# Subtype Restriction of Bounded Variation and Compact-Interval Lipschitz Embeddings

This module develops two structural tools for pointwise bounded variation spaces
`BoundedVariationFun` under standard Lean axioms:

1. **Subtype restriction on linearly ordered domains**: restricting `f : α → E` to any subset
   `s : Set α` preserves `eVariationOn` and `BoundedVariationOn`, inducing a canonical restriction
   `boundedVariationFunRestrict f hf : BoundedVariationFun s E` that preserves extended variation,
   real variation, supremum norm, and pointwise multiplication on `ℝ`-valued functions, alongside
   Lebesgue almost-everywhere differentiability on compact real intervals `[a, b]`.
2. **Quantitative Lipschitz-into-BV embedding on compact intervals**: every `K`-Lipschitz map
   `f : ℝ → E` on `[a, b]` satisfies `eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a))`
   and canonically embeds into `BoundedVariationFun (Set.Icc a b) E` with real variation at most
   `K * (b - a)` whenever `a ≤ b`.

## Main definitions

- `PaperLib.Analysis.BoundedVariation.boundedVariationFunRestrict`: canonical restriction of a map
  `f : α → E` with `BoundedVariationOn f s` to `BoundedVariationFun s E`.
- `PaperLib.Analysis.BoundedVariation.lipschitzOnIccToBoundedVariationFun`: canonical embedding of
  a map `f : ℝ → E` satisfying `LipschitzOnWith K f (Set.Icc a b)` into
  `BoundedVariationFun (Set.Icc a b) E`.

## Main results

- `PaperLib.Analysis.BoundedVariation.eVariationOn_subtypeVal_univ`,
  `PaperLib.Analysis.BoundedVariation.boundedVariationOn_subtypeVal_univ_iff`: invariance of
  extended variation and `BoundedVariationOn` under restriction to `s : Set α`.
- `PaperLib.Analysis.BoundedVariation.eVariationOn_boundedVariationFunRestrict`,
  `PaperLib.Analysis.BoundedVariation.variation_boundedVariationFunRestrict`,
  `PaperLib.Analysis.BoundedVariation.supNorm_boundedVariationFunRestrict`,
  `PaperLib.Analysis.BoundedVariation.boundedVariationFunRestrict_mul`: norm, variation, and
  multiplicative compatibility of `boundedVariationFunRestrict`.
- `PaperLib.Analysis.BoundedVariation.ae_differentiableAt_of_boundedVariationOn_Icc`: Lebesgue
  almost-everywhere differentiability on `[a, b]` (`a ≤ b`) for vector-valued functions of bounded
  variation in finite dimensions.
- `PaperLib.Analysis.BoundedVariation.eVariationOn_Icc_le_of_lipschitzOnWith`,
  `PaperLib.Analysis.BoundedVariation.boundedVariationOn_Icc_of_lipschitzOnWith`,
  `PaperLib.Analysis.BoundedVariation.variation_lipschitzOnIccToBoundedVariationFun_le`:
  quantitative total variation bounds `≤ K * (b - a)` for Lipschitz maps on `[a, b]`.

## References

- L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Mathematical Monographs, Clarendon Press, Oxford, 2000, Chapter 3,
  ISBN 978-0-19-850245-6.
- G. Leoni, *A First Course in Sobolev Spaces*, 2nd Edition, Graduate Studies in Mathematics 181,
  American Mathematical Society, Providence, RI, 2017, Chapter 2, doi:10.1090/gsm/181.

## Tags

bounded variation, Lipschitz continuity, compact interval, Banach algebra, total variation
-/

public section

namespace PaperLib.Analysis.BoundedVariation

open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Section 1: Subtype Restriction of Pointwise Variation -/

section SubtypeRestriction

/-- Restricting a function `f : α → E` to a subtype `s : Set α` preserves `eVariationOn`. -/
theorem eVariationOn_subtypeVal_univ {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    (f : α → E) (s : Set α) :
    eVariationOn (fun x : s ↦ f x) Set.univ = eVariationOn f s := by
  have h := eVariationOn.comp_eq_of_monotoneOn f (Subtype.val : s → α)
    (fun _ _ _ _ hle ↦ hle) (t := Set.univ)
  simpa only [Function.comp_def, Set.image_univ, Subtype.range_coe] using h

/-- Restricting `f : α → E` to a subtype `s : Set α` preserves `BoundedVariationOn`. -/
theorem boundedVariationOn_subtypeVal_univ_iff {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    {f : α → E} {s : Set α} :
    BoundedVariationOn (fun x : s ↦ f x) Set.univ ↔ BoundedVariationOn f s := by
  simp only [BoundedVariationOn, eVariationOn_subtypeVal_univ]

/-- Canonical restriction of `f : α → E` with `BoundedVariationOn f s` to an element of
`BoundedVariationFun s E`. -/
noncomputable def boundedVariationFunRestrict {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]
    {s : Set α} (f : α → E) (hf : BoundedVariationOn f s) :
    BoundedVariationFun s E :=
  ⟨fun x ↦ f x, boundedVariationOn_subtypeVal_univ_iff.mpr hf⟩

@[simp]
theorem boundedVariationFunRestrict_apply {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]
    {s : Set α} (f : α → E) (hf : BoundedVariationOn f s) (x : s) :
    boundedVariationFunRestrict f hf x = f x := by rfl

/-- Extended variation of `boundedVariationFunRestrict f hf` over `Set.univ` equals
`eVariationOn f s`. -/
@[simp]
theorem eVariationOn_boundedVariationFunRestrict {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {s : Set α} (f : α → E) (hf : BoundedVariationOn f s) :
    eVariationOn (boundedVariationFunRestrict f hf) Set.univ = eVariationOn f s := by
  have hcoe : (⇑(boundedVariationFunRestrict f hf)) = fun x : s ↦ f x :=
    funext fun x ↦ boundedVariationFunRestrict_apply f hf x
  rw [hcoe, eVariationOn_subtypeVal_univ]

/-- Real variation of `boundedVariationFunRestrict f hf` equals `(eVariationOn f s).toReal`. -/
@[simp]
theorem variation_boundedVariationFunRestrict {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {s : Set α} (f : α → E) (hf : BoundedVariationOn f s) :
    (boundedVariationFunRestrict f hf).variation = (eVariationOn f s).toReal := by
  rw [BoundedVariationFun.variation_def, eVariationOn_boundedVariationFunRestrict]

/-- Supremum norm of `boundedVariationFunRestrict f hf` equals `⨆ x : s, ‖f x‖`. -/
theorem supNorm_boundedVariationFunRestrict {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {s : Set α} (f : α → E) (hf : BoundedVariationOn f s) :
    (boundedVariationFunRestrict f hf).supNorm = ⨆ x : s, ‖f x‖ := by
  rw [BoundedVariationFun.supNorm_def]
  simp_rw [boundedVariationFunRestrict_apply]

/-- Multiplicative compatibility between `BoundedVariationOn.mul` on `s : Set α` and the Banach
algebra product on `BoundedVariationFun s ℝ`. -/
theorem boundedVariationFunRestrict_mul {α : Type*} [LinearOrder α] {s : Set α} {f g : α → ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    boundedVariationFunRestrict (f * g) (hf.mul hg) =
      boundedVariationFunRestrict f hf * boundedVariationFunRestrict g hg := by
  ext x
  simp

/-- Every function `f : ℝ → E` into a finite-dimensional real normed space having bounded variation
on `[a, b]` (`a ≤ b`) is Lebesgue almost-everywhere differentiable on `[a, b]`. -/
theorem ae_differentiableAt_of_boundedVariationOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    ∀ᵐ x ∂volume, x ∈ Set.Icc a b → DifferentiableAt ℝ f x := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  rw [← huIcc]
  exact (huIcc.symm ▸ hf).ae_differentiableAt_of_mem_uIcc

end SubtypeRestriction

/-! ### Section 2: Quantitative Lipschitz-into-BV Embedding on Compact Intervals -/

section LipschitzInterval

/-- Total variation bound on `[a, b]` for a `K`-Lipschitz map:
`eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a))`. -/
theorem eVariationOn_Icc_le_of_lipschitzOnWith {E : Type*} [PseudoEMetricSpace E]
    {K : ℝ≥0} {f : ℝ → E} {a b : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal ((K : ℝ) * (b - a)) := by
  refine iSup_le fun ⟨n, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) := fun i _ ↦ by
    have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
    have hsub : 0 ≤ u (i + 1) - u i := sub_nonneg.mpr hle
    have hed : edist (u (i + 1)) (u i) = ENNReal.ofReal (u (i + 1) - u i) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg hsub]
    rw [← hed]
    exact hf (hu_mem (i + 1)) (hu_mem i)
  have htele : ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) =
      ENNReal.ofReal (u n - u 0) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i))),
      Finset.sum_range_sub u n]
  have hdiff : u n - u 0 ≤ b - a := sub_le_sub (hu_mem n).2 (hu_mem 0).1
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) :=
        Finset.sum_le_sum hstep
    _ = (K : ℝ≥0∞) * ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := by
        rw [Finset.mul_sum]
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (u n - u 0) := by rw [htele]
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiff) _
    _ = ENNReal.ofReal ((K : ℝ) * (b - a)) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Every Lipschitz map on a compact interval `[a, b]` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_Icc_of_lipschitzOnWith {E : Type*} [PseudoEMetricSpace E]
    {K : ℝ≥0} {f : ℝ → E} {a b : ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a b)) :
    BoundedVariationOn f (Set.Icc a b) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_Icc_le_of_lipschitzOnWith hf)

/-- Canonical embedding producing a `BoundedVariationFun (Set.Icc a b) E` from
`LipschitzOnWith K f (Set.Icc a b)`. -/
noncomputable def lipschitzOnIccToBoundedVariationFun {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {f : ℝ → E} {a b : ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) :
    BoundedVariationFun (Set.Icc a b) E :=
  boundedVariationFunRestrict f (boundedVariationOn_Icc_of_lipschitzOnWith hf)

@[simp]
theorem lipschitzOnIccToBoundedVariationFun_apply {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {f : ℝ → E} {a b : ℝ} (hf : LipschitzOnWith K f (Set.Icc a b))
    (x : Set.Icc a b) :
    lipschitzOnIccToBoundedVariationFun hf x = f x := by rfl

/-- Quantitative variation bound `(lipschitzOnIccToBoundedVariationFun hf).variation ≤ K * (b - a)`
whenever `a ≤ b`. -/
theorem variation_lipschitzOnIccToBoundedVariationFun_le {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Set.Icc a b)) :
    (lipschitzOnIccToBoundedVariationFun hf).variation ≤ (K : ℝ) * (b - a) := by
  have hnonneg : 0 ≤ (K : ℝ) * (b - a) := mul_nonneg K.coe_nonneg (sub_nonneg.mpr hab)
  rw [lipschitzOnIccToBoundedVariationFun, variation_boundedVariationFunRestrict]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eVariationOn_Icc_le_of_lipschitzOnWith hf)).trans_eq (ENNReal.toReal_ofReal hnonneg)

end LipschitzInterval

section NonVacuity

private theorem lipschitzOnIccToBoundedVariationFun_id_unitInterval :
    let bv : BoundedVariationFun (Set.Icc (0 : ℝ) 1) ℝ :=
      lipschitzOnIccToBoundedVariationFun
        ((LipschitzWith.id (α := ℝ)).lipschitzOnWith (s := Set.Icc (0 : ℝ) 1))
    bv.variation = 1 ∧ bv.supNorm = 1 ∧ ‖bv‖ = 2 ∧ ‖bv * bv‖ ≤ ‖bv‖ * ‖bv‖ := by
  let bv : BoundedVariationFun (Set.Icc (0 : ℝ) 1) ℝ :=
    lipschitzOnIccToBoundedVariationFun
      ((LipschitzWith.id (α := ℝ)).lipschitzOnWith (s := Set.Icc (0 : ℝ) 1))
  have hvar_le : bv.variation ≤ 1 := by
    simpa [bv] using variation_lipschitzOnIccToBoundedVariationFun_le (zero_le_one : (0 : ℝ) ≤ 1)
      ((LipschitzWith.id (α := ℝ)).lipschitzOnWith (s := Set.Icc (0 : ℝ) 1))
  have hvar_ge : 1 ≤ bv.variation := by
    have h := bv.dist_apply_le_variation ⟨1, right_mem_Icc.mpr zero_le_one⟩
      ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simpa [bv] using h
  have hvar : bv.variation = 1 := le_antisymm hvar_le hvar_ge
  have hsup_le : bv.supNorm ≤ 1 :=
    (BoundedVariationFun.supNorm_le_iff zero_le_one).mpr fun x ↦ by
      dsimp only [bv]
      rw [lipschitzOnIccToBoundedVariationFun_apply]
      simpa [Real.norm_of_nonneg x.2.1] using x.2.2
  have hsup_ge : 1 ≤ bv.supNorm := by
    have h := bv.norm_apply_le_supNorm ⟨1, right_mem_Icc.mpr zero_le_one⟩
    simpa [bv] using h
  have hsup : bv.supNorm = 1 := le_antisymm hsup_le hsup_ge
  have hnorm : ‖bv‖ = 2 := by
    rw [BoundedVariationFun.norm_def, hsup, hvar]; norm_num
  exact ⟨hvar, hsup, hnorm, BoundedVariationFun.norm_mul_le bv bv⟩

end NonVacuity

end PaperLib.Analysis.BoundedVariation
