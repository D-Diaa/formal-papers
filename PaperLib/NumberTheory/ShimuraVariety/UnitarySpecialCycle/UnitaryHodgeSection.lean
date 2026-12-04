/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adelic Hermitian Hodge-Section Metrics and Rank-`2` Slope Bounds on Unitary Shimura Varieties

Develops the textbook Arakelov–Hermitian geometry of rank-`d` adelic Hermitian-metrized coordinate
spaces `(K^d, g, w, z ∈ 𝔹^r, c_Falt)` modeling Petersson–Bergman-twisted metrics on unitary
Shimura Hodge-bundle section spaces over number fields `K`, explicit slope and Harder–Narasimhan
bounds for rank-`2` subbundles, direct Colmez / averaged Colmez / Chowla–Selberg Faltings-height
calibration, and unconditional `Spec ℤ` Artin–Whaples principal-divisor invariance, proved
unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Adelic Hermitian Metric Structure on `K^d` (`HodgeSectionMetric`)**:
   * `HodgeSectionMetric`: carries a `K`-linear frame `frame : (Fin d → K) ≃ₗ[K] (Fin d → K)`,
     automorphic weight `weight : ℕ`, open complex unit `r`-ball base point `basePoint : Fin r → ℂ`
     enforcing `basePoint_mem_ball : 0 < ballBoundaryGap basePoint` (`1 - ‖z‖² > 0`, guarding
     `log (1 - ‖z‖²)`), and global Faltings/Colmez height normalization `faltingsShift : ℝ`.
   * `hodgeSectionShift`, `hodgeSectionDegree`, `hodgeSectionLogNorm`: effective Petersson–Bergman
     metric shift, adelic Arakelov degree functional on subspaces `U ≤ K^d`, and projective
     Arakelov logarithmic height of nonzero vectors `s : Fin d → K`.
   * Proves `isArakelovDegree_hodgeSectionDegree`, `isSlopeSemistable_hodgeSectionDegree_top`,
     `hodgeSectionLogNorm_scale_inv` (projective scaling invariance from `K ∙ (c • s) = K ∙ s`),
     `hodgeSectionLogNorm_ge_neg_shift` (Bost–Northcott lower bound), weight-additivity
     `hodgeSectionDegree_weight_add`, and two-point Bergman-potential slope transport
     `hodgeSectionDegree_two_point_comparison`.
2. **Explicit Slope Bounds and Harder–Narasimhan Dichotomy for Rank-`2` Hodge Subbundles**:
   * `rankTwo_hodgeSectionDegree_eq_hodgeMetricDegree`: canonical identification with
     `HodgeMetricComparison.hodgeMetricDegree`.
   * `rankTwo_hodgeSubbundle_slope_seesaw`: exact Arakelov see-saw identity
     `μ(L) + μ(K² / L) = 2 * hodgeSectionShift H`, two-sided slope sandwich
     `μ(L) ≤ hodgeSectionShift H ≤ μ(K² / L)`, and exact gap
     `μ(K² / L) - μ(L) = 2 * h_Ar(g(L)) ≥ 0` for every `1`-dimensional subbundle `L < K²`.
   * `rankTwo_anisotropicHodge_hn_dichotomy`: general Bost–Gaudron Harder–Narasimhan theorem over
     ANY number field `K`, frame `g`, and line `L₀ < K²`: whenever `t_curv > -2 * μ_adelic(L₀)`,
     `L₀` is the unique maximal destabilizing subbundle (`Submodule.maximalDestabilizing = L₀`),
     `μ_max(⊤) = μ_adelic(L₀) + c_met + t_curv`, and the canonical Harder–Narasimhan filtration
     has exact length `2` (`⊥ < L₀ < ⊤`) with successive quotient slopes
     `μ₀ > μ₁ = c_met - μ_adelic(L₀)`.
   * `rankTwo_hodgeSection_hn_polygon_upper`: Harder–Narasimhan polygon upper bound on any subbundle
     `U ≤ K²`.
3. **Colmez Calibration and `Spec ℤ` Artin–Whaples Invariance**:
   * `colmezCalibratedHodgeMetric`: directly calibrates `faltingsShift` by
     `α * colmezFaltingsHeight A Φ L`, proving exact top/maximal slope, conjugate CM-type
     invariance, the `2^g`-averaged Colmez formula (`colmezCalibratedHodgeMetric_slope_and_avg`),
     and the genus-`1` Chowla–Selberg specialization
     (`colmezCalibratedHodgeMetric_imagQuad_chowlaSelberg`), with zero hypothesis laundering.
   * `arithCycleHodgeMetric`, `unitarySpecIntPairing`, `unitaryRatPrincipalDiv`: proves
     unconditional `Spec ℤ` Artin–Whaples principal-divisor invariance of `hodgeSectionDegree` and
     all subbundle slopes via `rat_productFormula_log_sum_eq_zero` on
     `ArakelovPairing.ofGreenKernel` (`arithCycleHodgeMetric_principal_invariance`).
4. **Concrete `0`-Binder Non-Vacuity Witnesses (`private example`s)**:
   * Over `ℚ²` (`w = 4`, `z = ![1 / 2]`, `faltingsShift = 2`) on the nonzero-height line
     `L₀ = ℚ ∙ ![3, 4]` (`h_Ar(L₀) = log 5 > 0`), verifies exact `hodgeSectionShift`, projective
     scaling invariance, strictly positive rank-`2` see-saw gap `2 log 5`, and length-`2`
     Harder–Narasimhan dichotomy at `t_curv = 9`.
   * On `𝔹¹`, `fourthRootGreenKernel`, and `Δ = -4`, verifies weight additivity, two-point Bergman
     transport, nontrivial `Spec ℤ` Artin–Whaples principal-divisor invariance at `q = 2 / 3`, and
     Chowla–Selberg specialization.

## Main definitions

* `HodgeSectionMetric`: open-ball-guarded adelic Hermitian metric structure on `K^d`.
* `hodgeSectionShift`, `hodgeSectionDegree`, `hodgeSectionLogNorm`: metric shift, Arakelov degree
  functional, and projective section log-norm.
* `colmezCalibratedHodgeMetric`, `arithCycleHodgeMetric`, `unitarySpecIntPairing`,
  `unitaryRatPrincipalDiv`: Colmez-calibrated and `Spec ℤ` arithmetic-cycle metric carriers.

## Main results

* `isArakelovDegree_hodgeSectionDegree`, `isSlopeSemistable_hodgeSectionDegree_top`,
  `hodgeSectionLogNorm_scale_inv`, `hodgeSectionLogNorm_ge_neg_shift`,
  `hodgeSectionDegree_weight_add`, `hodgeSectionDegree_two_point_comparison`.
* `rankTwo_hodgeSectionDegree_eq_hodgeMetricDegree`, `rankTwo_hodgeSubbundle_slope_seesaw`,
  `rankTwo_anisotropicHodge_hn_dichotomy`, `rankTwo_hodgeSection_hn_polygon_upper`.
* `colmezCalibratedHodgeMetric_slope_and_avg`,
  `colmezCalibratedHodgeMetric_imagQuad_chowlaSelberg`,
  `arithCycleHodgeMetric_principal_invariance`,
  `hodgeSection_rankTwo_jetFiltration_slope_bound`.

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), no. 1, 21–70.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Semin. Mat.
  Univ. Padova **119** (2008), 21–95.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), 625–683.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

unitary Shimura variety, Hodge bundle sections, adelic Hermitian metric, Petersson metric,
Bergman potential, Arakelov slope, Harder-Narasimhan filtration, Colmez Faltings height, BHKRY
-/

public noncomputable section

open Finset Module NumberField Submodule
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection

/-! ### 1. Adelic Hermitian Metric Structure on `K^d` -/

section AdelicHodgeSectionMetric

private lemma ballBoundaryGap_zero_pos (r : ℕ) : 0 < ballBoundaryGap (0 : Fin r → ℂ) := by
  change 0 < 1 - ∑ _ : Fin r, ‖(0 : ℂ)‖ ^ 2
  simp

/-- Adelic Hermitian metric structure on a rank-`d` coordinate space `K^d` modeling
Petersson–Bergman-twisted metrics on unitary Shimura Hodge-bundle sections over a field `K`:
packages a `K`-linear adelic frame `frame`, automorphic weight `weight`, an open complex unit
`r`-ball base point `basePoint ∈ 𝔹^r` guarded by `basePoint_mem_ball : 0 < ballBoundaryGap
basePoint` (`1 - ‖z‖² > 0`), and a global Colmez/Faltings height normalization `faltingsShift`. -/
@[ext]
structure HodgeSectionMetric (K : Type*) [Field K] (d r : ℕ) where
  /-- Adelic `K`-linear frame on the rank-`d` coordinate space `K^d`. -/
  frame : (Fin d → K) ≃ₗ[K] (Fin d → K)
  /-- Automorphic Hodge weight `w` of the line bundle `ω^w`. -/
  weight : ℕ
  /-- Archimedean evaluation point `z ∈ 𝔹^r` on the open complex unit `r`-ball. -/
  basePoint : Fin r → ℂ
  /-- Open unit-ball domain guard `1 - ‖z‖² > 0`, ensuring `log (1 - ‖z‖²)` is non-degenerate. -/
  basePoint_mem_ball : 0 < ballBoundaryGap basePoint
  /-- Global Faltings/Colmez height normalization of the Hermitian metric. -/
  faltingsShift : ℝ

/-- Effective adelic Hermitian metric slope shift
`faltingsShift - peterssonBergmanLogRatio (weight : ℝ) basePoint` of a `HodgeSectionMetric`. -/
@[expose]
def hodgeSectionShift {K : Type*} [Field K] {d r : ℕ} (H : HodgeSectionMetric K d r) : ℝ :=
  H.faltingsShift - peterssonBergmanLogRatio (H.weight : ℝ) H.basePoint

/-- At the ball origin `H.basePoint = 0`, `hodgeSectionShift H` equals `H.faltingsShift`. -/
@[simp]
theorem hodgeSectionShift_basePoint_zero {K : Type*} [Field K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) (hz : H.basePoint = 0) :
    hodgeSectionShift H = H.faltingsShift := by
  simp [hodgeSectionShift, hz]

/-- At automorphic weight `H.weight = 0`, `hodgeSectionShift H` equals `H.faltingsShift`. -/
@[simp]
theorem hodgeSectionShift_weight_zero {K : Type*} [Field K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) (hw : H.weight = 0) :
    hodgeSectionShift H = H.faltingsShift := by
  simp [hodgeSectionShift, hw]

/-- Adelic Arakelov degree functional on subspaces `U ≤ K^d` induced by a
`HodgeSectionMetric K d r`, twisting `Submodule.adelicTwistDegree H.frame` by
`hodgeSectionShift H`. -/
@[expose]
def hodgeSectionDegree {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) (U : Submodule K (Fin d → K)) : ℝ :=
  rankTwistDegree (Submodule.adelicTwistDegree H.frame) (hodgeSectionShift H) U

/-- Projective Arakelov logarithmic height / norm of a section vector `s ∈ K^d`, defined as the
negated Arakelov degree of the spanned line `K ∙ s`. -/
@[expose]
def hodgeSectionLogNorm {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) (s : Fin d → K) : ℝ :=
  -hodgeSectionDegree H (K ∙ s)

/-- Vanishing of `hodgeSectionDegree` on the zero subspace `⊥`. -/
@[simp]
theorem hodgeSectionDegree_bot {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) :
    hodgeSectionDegree H ⊥ = 0 := by
  change Submodule.adelicTwistDegree H.frame ⊥ + hodgeSectionShift H * (Module.finrank K
      (⊥ : Submodule K (Fin d → K)) : ℝ) = 0
  simp

/-- Top Arakelov degree of the full rank-`d` space `K^d` equals `d * hodgeSectionShift H`. -/
@[simp]
theorem hodgeSectionDegree_top {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) :
    hodgeSectionDegree H ⊤ = (d : ℝ) * hodgeSectionShift H := by
  change Submodule.adelicTwistDegree H.frame ⊤ + hodgeSectionShift H * (Module.finrank K
      (⊤ : Submodule K (Fin d → K)) : ℝ) = _
  rw [Submodule.adelicTwistDegree_top, finrank_top, Module.finrank_fin_fun]
  ring

/-- Every `hodgeSectionDegree H` is a valid supermodular Northcott Arakelov degree functional on
`Fin d → K`. -/
theorem isArakelovDegree_hodgeSectionDegree {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) :
    Submodule.IsArakelovDegree (hodgeSectionDegree H) :=
  isArakelovDegree_rankTwistDegree (hodgeSectionShift H)

/-- Top Arakelov slope of a nonempty (`1 ≤ d`) `HodgeSectionMetric` equals `hodgeSectionShift H`,
and the full space `⊤` is slope-semistable with `μ(⊤) = μ_max(⊤) = hodgeSectionShift H`. -/
theorem isSlopeSemistable_hodgeSectionDegree_top {K : Type*} [Field K] [NumberField K]
    {d r : ℕ} (hd : 1 ≤ d) (H : HodgeSectionMetric K d r) :
    Submodule.arakelovSlope (hodgeSectionDegree H) ⊤ = hodgeSectionShift H ∧
      Submodule.IsSlopeSemistable (hodgeSectionDegree H) ⊤ ∧
      Submodule.maximalArakelovSlope (hodgeSectionDegree H) ⊤ = hodgeSectionShift H := by
  have : Submodule.IsArakelovDegree (hodgeSectionDegree H) :=
    isArakelovDegree_hodgeSectionDegree H
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have htop_ne : (⊤ : Submodule K (Fin d → K)) ≠ ⊥ := top_ne_bot
  have hslope_top : Submodule.arakelovSlope (hodgeSectionDegree H) ⊤ = hodgeSectionShift H := by
    change Submodule.arakelovSlope
      (rankTwistDegree (Submodule.adelicTwistDegree H.frame) (hodgeSectionShift H)) ⊤ = _
    rw [arakelovSlope_rankTwistDegree _ _ htop_ne, Submodule.arakelovSlope_adelicTwistDegree_top,
      zero_add]
  have hss : Submodule.IsSlopeSemistable (hodgeSectionDegree H) ⊤ := by
    rw [Submodule.isSlopeSemistable_iff]
    refine ⟨htop_ne, fun U hU _ ↦ ?_⟩
    rw [hslope_top]
    change Submodule.arakelovSlope
      (rankTwistDegree (Submodule.adelicTwistDegree H.frame) (hodgeSectionShift H)) U ≤ _
    rw [arakelovSlope_rankTwistDegree _ _ hU]
    have hnp : Submodule.arakelovSlope (Submodule.adelicTwistDegree H.frame) U ≤ 0 := by
      rw [Submodule.arakelovSlope_def]
      exact div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos H.frame U)
        (Nat.cast_nonneg _)
    linarith
  have hmax : Submodule.maximalArakelovSlope (hodgeSectionDegree H) ⊤ = hodgeSectionShift H := by
    have h := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
      (d := hodgeSectionDegree H) htop_ne).mp hss
    rwa [hslope_top] at h
  exact ⟨hslope_top, hss, hmax⟩

/-- **Subspace Degree and Slope Upper Bound**: every subspace `U ≤ (Fin d → K)` satisfies
`hodgeSectionDegree H U ≤ finrank K U * hodgeSectionShift H`, and every nonzero subspace `U ≠ ⊥`
satisfies `arakelovSlope (hodgeSectionDegree H) U ≤ hodgeSectionShift H`. -/
theorem hodgeSectionDegree_le_rank_mul_shift {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) (U : Submodule K (Fin d → K)) :
    hodgeSectionDegree H U ≤ (Module.finrank K U : ℝ) * hodgeSectionShift H ∧
      (U ≠ ⊥ → Submodule.arakelovSlope (hodgeSectionDegree H) U ≤ hodgeSectionShift H) := by
  have hnp : Submodule.adelicTwistDegree H.frame U ≤ 0 :=
    Submodule.adelicTwistDegree_nonpos H.frame U
  have hdeg : hodgeSectionDegree H U ≤ (Module.finrank K U : ℝ) * hodgeSectionShift H := by
    change Submodule.adelicTwistDegree H.frame U +
      hodgeSectionShift H * (Module.finrank K U : ℝ) ≤ _
    linarith
  refine ⟨hdeg, fun hU ↦ ?_⟩
  have hpos : (0 : ℝ) < (Module.finrank K U : ℝ) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
  rw [Submodule.arakelovSlope_def]
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- **Projective Scaling Invariance of `hodgeSectionLogNorm`**: because scaling `s` by a nonzero
scalar `c : K` preserves the spanned line `K ∙ (c • s) = K ∙ s`,
`hodgeSectionLogNorm H (c • s) = hodgeSectionLogNorm H s`. -/
theorem hodgeSectionLogNorm_scale_inv {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) {c : K} (hc : c ≠ 0) (s : Fin d → K) :
    hodgeSectionLogNorm H (c • s) = hodgeSectionLogNorm H s := by
  have hspan : (K ∙ (c • s) : Submodule K (Fin d → K)) = (K ∙ s) :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) s
  rw [hodgeSectionLogNorm, hodgeSectionLogNorm, hspan]

/-- **Bost–Northcott Lower Bound for Nonzero Sections**: for every nonzero vector `s ≠ 0` in `K^d`,
`hodgeSectionLogNorm H s` equals the Plücker subspace Arakelov height of `H.frame(K ∙ s)` minus
`hodgeSectionShift H`, and satisfies `-hodgeSectionShift H ≤ hodgeSectionLogNorm H s`. -/
theorem hodgeSectionLogNorm_ge_neg_shift {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (H : HodgeSectionMetric K d r) {s : Fin d → K} (hs : s ≠ 0) :
    hodgeSectionLogNorm H s =
        ((K ∙ s : Submodule K (Fin d → K)).map
            H.frame.toLinearMap).relativeSubspaceArakelovLogHeight -
          hodgeSectionShift H ∧
      -hodgeSectionShift H ≤ hodgeSectionLogNorm H s := by
  have hrk : Module.finrank K (K ∙ s : Submodule K (Fin d → K)) = 1 := finrank_span_singleton hs
  have heq : hodgeSectionLogNorm H s =
      ((K ∙ s : Submodule K (Fin d → K)).map
          H.frame.toLinearMap).relativeSubspaceArakelovLogHeight -
        hodgeSectionShift H := by
    change -(Submodule.adelicTwistDegree H.frame (K ∙ s) +
      hodgeSectionShift H * (Module.finrank K (K ∙ s : Submodule K (Fin d → K)) : ℝ)) = _
    rw [Submodule.adelicTwistDegree_def, hrk]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [Submodule.relativeSubspaceArakelovLogHeight_nonneg
    ((K ∙ s : Submodule K (Fin d → K)).map H.frame.toLinearMap)]

/-- **Tensor-Power Weight Additivity of Adelic Hodge Section Metrics**: raising the automorphic
weight from `w₁` to `w₁ + w₂` on the complex unit `r`-ball (`0 < ballBoundaryGap z`) shifts
`hodgeSectionShift` by `-peterssonBergmanLogRatio w₂ z ≤ 0`, lowering every subspace degree by
`finrank K U * peterssonBergmanLogRatio w₂ z` and every nonzero subbundle's slope by
`peterssonBergmanLogRatio w₂ z`. -/
theorem hodgeSectionDegree_weight_add {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w₁ w₂ : ℕ) {z : Fin r → ℂ}
    (hz : 0 < ballBoundaryGap z) (c : ℝ) :
    let H₁ : HodgeSectionMetric K d r := ⟨frame, w₁, z, hz, c⟩
    let H₁₂ : HodgeSectionMetric K d r := ⟨frame, w₁ + w₂, z, hz, c⟩
    hodgeSectionShift H₁₂ = hodgeSectionShift H₁ - peterssonBergmanLogRatio (w₂ : ℝ) z ∧
      0 ≤ peterssonBergmanLogRatio (w₂ : ℝ) z ∧
      (∀ U : Submodule K (Fin d → K),
        hodgeSectionDegree H₁₂ U =
          hodgeSectionDegree H₁ U -
            peterssonBergmanLogRatio (w₂ : ℝ) z * (Module.finrank K U : ℝ)) ∧
      (∀ U : Submodule K (Fin d → K), U ≠ ⊥ →
        Submodule.arakelovSlope (hodgeSectionDegree H₁₂) U =
          Submodule.arakelovSlope (hodgeSectionDegree H₁) U -
            peterssonBergmanLogRatio (w₂ : ℝ) z) := by
  intro H₁ H₁₂
  have hrat_nn : 0 ≤ peterssonBergmanLogRatio (w₂ : ℝ) z :=
    ((ball_petersson_bergman_pos_and_bounds (w₂ : ℝ) hz).2.2.2 (Nat.cast_nonneg w₂)).2
  have hrat_add : peterssonBergmanLogRatio ((w₁ + w₂ : ℕ) : ℝ) z =
      peterssonBergmanLogRatio (w₁ : ℝ) z + peterssonBergmanLogRatio (w₂ : ℝ) z := by
    rw [Nat.cast_add, peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      peterssonBergmanLogRatio_eq_half_mul_potential_sub_one]
    ring
  have hshift : hodgeSectionShift H₁₂ =
      hodgeSectionShift H₁ - peterssonBergmanLogRatio (w₂ : ℝ) z := by
    change c - peterssonBergmanLogRatio ((w₁ + w₂ : ℕ) : ℝ) z =
      (c - peterssonBergmanLogRatio (w₁ : ℝ) z) - peterssonBergmanLogRatio (w₂ : ℝ) z
    rw [hrat_add]
    ring
  refine ⟨hshift, hrat_nn, fun U ↦ ?_, fun U hU ↦ ?_⟩
  · change Submodule.adelicTwistDegree frame U + hodgeSectionShift H₁₂ * (Module.finrank K U : ℝ) =
      (Submodule.adelicTwistDegree frame U + hodgeSectionShift H₁ * (Module.finrank K U : ℝ)) - _
    rw [hshift]
    ring
  · change Submodule.arakelovSlope
      (rankTwistDegree (Submodule.adelicTwistDegree frame) (hodgeSectionShift H₁₂)) U =
      Submodule.arakelovSlope
        (rankTwistDegree (Submodule.adelicTwistDegree frame) (hodgeSectionShift H₁)) U - _
    rw [arakelovSlope_rankTwistDegree _ _ hU, arakelovSlope_rankTwistDegree _ _ hU, hshift]
    ring

/-- **Two-Point Bergman-Potential Transport of Hodge Section Slopes**: moving the archimedean
evaluation point on the open unit ball `𝔹^r` (`0 < ballBoundaryGap z₁`, `0 < ballBoundaryGap z₂`)
from `z₁` to `z₂` shifts `hodgeSectionShift` and every nonzero subbundle's Arakelov slope by
`(w / 2) * (bergmanBallPotential z₁ - bergmanBallPotential z₂) =
(w / 2) * log (ballBoundaryGap z₂ / ballBoundaryGap z₁)`. -/
theorem hodgeSectionDegree_two_point_comparison {K : Type*} [Field K] [NumberField K] {d r : ℕ}
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) {z₁ z₂ : Fin r → ℂ}
    (hz₁ : 0 < ballBoundaryGap z₁) (hz₂ : 0 < ballBoundaryGap z₂) (c : ℝ) :
    let H₁ : HodgeSectionMetric K d r := ⟨frame, w, z₁, hz₁, c⟩
    let H₂ : HodgeSectionMetric K d r := ⟨frame, w, z₂, hz₂, c⟩
    hodgeSectionShift H₂ - hodgeSectionShift H₁ =
        ((w : ℝ) / 2) * (bergmanBallPotential z₁ - bergmanBallPotential z₂) ∧
      hodgeSectionShift H₂ - hodgeSectionShift H₁ =
        ((w : ℝ) / 2) * Real.log (ballBoundaryGap z₂ / ballBoundaryGap z₁) ∧
      (∀ U : Submodule K (Fin d → K), U ≠ ⊥ →
        Submodule.arakelovSlope (hodgeSectionDegree H₂) U -
          Submodule.arakelovSlope (hodgeSectionDegree H₁) U =
            ((w : ℝ) / 2) * (bergmanBallPotential z₁ - bergmanBallPotential z₂)) := by
  intro H₁ H₂
  have hshift : hodgeSectionShift H₂ - hodgeSectionShift H₁ =
      ((w : ℝ) / 2) * (bergmanBallPotential z₁ - bergmanBallPotential z₂) := by
    change (c - peterssonBergmanLogRatio (w : ℝ) z₂) -
        (c - peterssonBergmanLogRatio (w : ℝ) z₁) = _
    rw [peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      peterssonBergmanLogRatio_eq_half_mul_potential_sub_one]
    ring
  have hlog_eq : bergmanBallPotential z₁ - bergmanBallPotential z₂ =
      Real.log (ballBoundaryGap z₂ / ballBoundaryGap z₁) := by
    rw [Real.log_div hz₂.ne' hz₁.ne']
    change (1 - Real.log (ballBoundaryGap z₁)) - (1 - Real.log (ballBoundaryGap z₂)) = _
    ring
  refine ⟨hshift, hshift.trans (by rw [hlog_eq]), fun U hU ↦ ?_⟩
  change Submodule.arakelovSlope
      (rankTwistDegree (Submodule.adelicTwistDegree frame) (hodgeSectionShift H₂)) U -
    Submodule.arakelovSlope
      (rankTwistDegree (Submodule.adelicTwistDegree frame) (hodgeSectionShift H₁)) U = _
  rw [arakelovSlope_rankTwistDegree _ _ hU, arakelovSlope_rankTwistDegree _ _ hU]
  linarith

end AdelicHodgeSectionMetric

/-! ### 2. Explicit Slope Bounds and Harder–Narasimhan Dichotomy for Rank-`2` Hodge Subbundles -/

section RankTwoHodgeSlopeBounds

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma finrank_top_fin_two :
    Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
  rw [finrank_top, Module.finrank_fin_fun]

omit [NumberField K] in
private lemma lt_top_of_finrank_eq_one_fin_two {L : Submodule K (Fin 2 → K)}
    (hL : Module.finrank K L = 1) : L < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  have hrk : Module.finrank K L = Module.finrank K (⊤ : Submodule K (Fin 2 → K)) := by rw [hEq]
  rw [hL, finrank_top_fin_two] at hrk
  omega

omit [NumberField K] in
private lemma inf_eq_bot_of_ne_finrank_one {L₁ L₂ : Submodule K (Fin 2 → K)}
    (hL₁ : Module.finrank K L₁ = 1) (hL₂ : Module.finrank K L₂ = 1) (hne : L₁ ≠ L₂) :
    L₁ ⊓ L₂ = ⊥ := by
  have hle : Module.finrank K (L₁ ⊓ L₂ : Submodule K (Fin 2 → K)) ≤ 1 := by
    calc Module.finrank K (L₁ ⊓ L₂ : Submodule K (Fin 2 → K))
        ≤ Module.finrank K L₁ := Submodule.finrank_mono inf_le_left
      _ = 1 := hL₁
  have hlt : Module.finrank K (L₁ ⊓ L₂ : Submodule K (Fin 2 → K)) < 1 := by
    by_contra hge
    have heq1 : Module.finrank K (L₁ ⊓ L₂ : Submodule K (Fin 2 → K)) = 1 := by omega
    have h1 : (L₁ ⊓ L₂ : Submodule K (Fin 2 → K)) = L₁ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans hL₁.symm)
    have h2 : (L₁ ⊓ L₂ : Submodule K (Fin 2 → K)) = L₂ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans hL₂.symm)
    exact hne (h1.symm.trans h2)
  exact Submodule.finrank_eq_zero.mp (by omega)

omit [NumberField K] in
private lemma finrank_map_mkQ_add_finrank_fin_two {E W : Submodule K (Fin 2 → K)} (hEW : E ≤ W) :
    Module.finrank K (W.map E.mkQ) + Module.finrank K E = Module.finrank K W := by
  let f : W →ₗ[K] (Fin 2 → K) ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨_, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

/-- Canonical identification of `hodgeSectionDegree` on a rank-`2` Hodge bundle (`d = 2`) with
`HodgeMetricComparison.hodgeMetricDegree H.frame (hodgeSectionShift H)`. -/
theorem rankTwo_hodgeSectionDegree_eq_hodgeMetricDegree {r : ℕ} (H : HodgeSectionMetric K 2 r) :
    hodgeSectionDegree H = hodgeMetricDegree H.frame (hodgeSectionShift H) :=
  rfl

/-- **Exact Rank-`2` Hodge Subbundle Arakelov See-Saw Identity and Gap Formula**:
for any rank-`2` `HodgeSectionMetric K 2 r` and any `1`-dimensional Hodge subbundle `L < K²`:
1. Exact see-saw: `μ(L) + μ(⊤ / L) = 2 * hodgeSectionShift H`;
2. Two-sided slope sandwich: `μ(L) ≤ hodgeSectionShift H ≤ μ(⊤ / L)`;
3. Exact Plücker-height gap:
   `μ(⊤ / L) - μ(L) = 2 * (L.map H.frame).relativeSubspaceArakelovLogHeight ≥ 0`. -/
theorem rankTwo_hodgeSubbundle_slope_seesaw {r : ℕ} (H : HodgeSectionMetric K 2 r)
    {L : Submodule K (Fin 2 → K)} (hL : Module.finrank K L = 1) :
    Submodule.arakelovSlope (hodgeSectionDegree H) L +
        Submodule.quotientArakelovSlope (hodgeSectionDegree H) L ⊤ =
      2 * hodgeSectionShift H ∧
      Submodule.arakelovSlope (hodgeSectionDegree H) L ≤ hodgeSectionShift H ∧
      hodgeSectionShift H ≤ Submodule.quotientArakelovSlope (hodgeSectionDegree H) L ⊤ ∧
      Submodule.quotientArakelovSlope (hodgeSectionDegree H) L ⊤ -
          Submodule.arakelovSlope (hodgeSectionDegree H) L =
        2 * (L.map H.frame.toLinearMap).relativeSubspaceArakelovLogHeight ∧
      0 ≤ Submodule.quotientArakelovSlope (hodgeSectionDegree H) L ⊤ -
          Submodule.arakelovSlope (hodgeSectionDegree H) L := by
  have hL_ne : L ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have hL_lt : L < ⊤ := lt_top_of_finrank_eq_one_fin_two hL
  have hss := Submodule.finrank_mul_arakelovSlope_eq_add (d := hodgeSectionDegree H) hL_ne hL_lt
  have htop_slope := (isSlopeSemistable_hodgeSectionDegree_top (by decide : 1 ≤ 2) H).1
  rw [finrank_top_fin_two, hL, htop_slope] at hss
  push_cast at hss
  have hseesaw : Submodule.arakelovSlope (hodgeSectionDegree H) L +
      Submodule.quotientArakelovSlope (hodgeSectionDegree H) L ⊤ =
      2 * hodgeSectionShift H := by
    linarith
  have hmuL : Submodule.arakelovSlope (hodgeSectionDegree H) L =
      -(L.map H.frame.toLinearMap).relativeSubspaceArakelovLogHeight + hodgeSectionShift H := by
    rw [Submodule.arakelovSlope_def]
    change (Submodule.adelicTwistDegree H.frame L +
      hodgeSectionShift H * (Module.finrank K L : ℝ)) / (Module.finrank K L : ℝ) = _
    rw [Submodule.adelicTwistDegree_def, hL]
    push_cast
    ring
  have hh_nn : 0 ≤ (L.map H.frame.toLinearMap).relativeSubspaceArakelovLogHeight :=
    Submodule.relativeSubspaceArakelovLogHeight_nonneg _
  exact ⟨hseesaw, by linarith, by linarith, by linarith, by linarith⟩

/-- **General Rank-`2` Anisotropic Hodge Harder–Narasimhan Dichotomy**:
for ANY number field `K`, rank-`2` adelic frame `g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)`, `1`-dimensional
Hodge subbundle `L₀ < K²`, base Hermitian metric shift `c_met : ℝ`, and anisotropic curvature boost
`t_curv : ℝ` satisfying the sharp destabilization threshold
`t_curv > -2 * μ_adelic(L₀)` (`= 2 * h_Ar(g(L₀)) ≥ 0`):
1. `L₀` is the **unique** maximal destabilizing subbundle:
   `Submodule.maximalDestabilizing d_aniso top_ne_bot = L₀`;
2. `Submodule.maximalArakelovSlope d_aniso ⊤ = μ_adelic(L₀) + c_met + t_curv`;
3. Every competing line `L ≠ L₀` satisfies `μ(L) ≤ c_met < μ(L₀)`;
4. The canonical Harder–Narasimhan filtration `F := Submodule.harderNarasimhanFiltration d_aniso`
   has exact length `2`, flag `⊥ < L₀ < ⊤`, and exact strictly decreasing quotient slopes
   `μ₀ = μ_adelic(L₀) + c_met + t_curv > μ₁ = c_met - μ_adelic(L₀)`. -/
theorem rankTwo_anisotropicHodge_hn_dichotomy
    (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) {L₀ : Submodule K (Fin 2 → K)}
    (hL₀ : Module.finrank K L₀ = 1) (c_met : ℝ) {t_curv : ℝ}
    (hthresh : -2 * Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ < t_curv) :
    let d := anisotropicHodgeDegree g L₀ c_met t_curv
    have : Submodule.IsArakelovDegree d :=
      (anisotropicHodgeDegree_slope_and_destabilization g hL₀ c_met (by
        have hnp : Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ ≤ 0 := by
          rw [Submodule.arakelovSlope_def]
          exact div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos g L₀)
            (Nat.cast_nonneg _)
        linarith)).1
    Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K (Fin 2 → K)) ≠ ⊥) = L₀ ∧
      Submodule.maximalArakelovSlope d ⊤ =
        Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv ∧
      (∀ L : Submodule K (Fin 2 → K), Module.finrank K L = 1 → L ≠ L₀ →
        Submodule.arakelovSlope d L ≤ c_met ∧
          Submodule.arakelovSlope d L < Submodule.arakelovSlope d L₀) ∧
      ∃ hlen : (Submodule.harderNarasimhanFiltration d).length = 2,
        (Submodule.harderNarasimhanFiltration d).step 0 = ⊥ ∧
        (Submodule.harderNarasimhanFiltration d).step ⟨1, by omega⟩ = L₀ ∧
        (Submodule.harderNarasimhanFiltration d).step ⟨2, by omega⟩ = ⊤ ∧
        (Submodule.harderNarasimhanFiltration d).slope ⟨0, by omega⟩ =
          Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv ∧
        (Submodule.harderNarasimhanFiltration d).slope ⟨1, by omega⟩ =
          c_met - Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ := by
  have hnp_L0 : Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ ≤ 0 := by
    rw [Submodule.arakelovSlope_def]
    exact div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos g L₀)
      (Nat.cast_nonneg _)
  have ht : 0 ≤ t_curv := by linarith
  set d := anisotropicHodgeDegree g L₀ c_met t_curv
  have hinst_all := anisotropicHodgeDegree_slope_and_destabilization g hL₀ c_met ht
  have : Submodule.IsArakelovDegree d := hinst_all.1
  have hslope_L0 : Submodule.arakelovSlope d L₀ =
      Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv :=
    hinst_all.2.2.1
  have hL0_ne : L₀ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have hL0_lt : L₀ < ⊤ := lt_top_of_finrank_eq_one_fin_two hL₀
  have hother : ∀ L : Submodule K (Fin 2 → K), Module.finrank K L = 1 → L ≠ L₀ →
      Submodule.arakelovSlope d L ≤ c_met ∧
        Submodule.arakelovSlope d L < Submodule.arakelovSlope d L₀ := by
    intro L hL hne
    have hinf : L ⊓ L₀ = ⊥ := inf_eq_bot_of_ne_finrank_one hL hL₀ hne
    have hdL : d L = hodgeMetricDegree g c_met L := by
      change Submodule.subspaceBoostDegree (hodgeMetricDegree g c_met) L₀ t_curv L = _
      rw [Submodule.subspaceBoostDegree_def, hinf, finrank_bot]
      simp
    have hL_ne : L ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
    have hle_c : Submodule.arakelovSlope d L ≤ c_met := by
      have hss := (Submodule.isSlopeSemistable_iff.mp
        (isSlopeSemistable_hodgeMetricDegree_top g c_met).1).2 L hL_ne le_top
      rw [arakelovSlope_hodgeMetricDegree_top] at hss
      rw [Submodule.arakelovSlope_def, hdL]
      rwa [Submodule.arakelovSlope_def] at hss
    exact ⟨hle_c, by linarith⟩
  have hq0 : Submodule.quotientArakelovSlope d ⊥ L₀ =
      Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv := by
    rw [Submodule.quotientArakelovSlope_bot_left, hslope_L0]
  have hd_L0 : d L₀ =
      Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv := by
    have h := hslope_L0
    rw [Submodule.arakelovSlope_def, hL₀, Nat.cast_one, div_one] at h
    exact h
  have hd_top : d ⊤ = 2 * c_met + t_curv := by
    change Submodule.subspaceBoostDegree (hodgeMetricDegree g c_met) L₀ t_curv ⊤ = _
    rw [Submodule.subspaceBoostDegree_def, top_inf_eq, hodgeMetricDegree_top, hL₀]
    push_cast
    ring
  have hq1 : Submodule.quotientArakelovSlope d L₀ ⊤ =
      c_met - Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ := by
    rw [Submodule.quotientArakelovSlope_def, hd_top, hd_L0, finrank_top_fin_two, hL₀]
    push_cast
    ring
  let F₀ : Submodule.HarderNarasimhanFiltration d :=
    { length := 2
      step := ![⊥, L₀, ⊤]
      step_zero := rfl
      step_last := rfl
      strictMono := fun a b hab ↦ by
        have h0L : (⊥ : Submodule K (Fin 2 → K)) < L₀ := bot_lt_iff_ne_bot.mpr hL0_ne
        have h0T : (⊥ : Submodule K (Fin 2 → K)) < ⊤ := bot_lt_top
        fin_cases a <;> fin_cases b <;> simp at hab
        · exact h0L
        · exact h0T
        · exact hL0_lt
      semistable_quotient := fun i ↦ by
        fin_cases i
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          have hr := finrank_map_mkQ_add_finrank_fin_two
            (bot_le : (⊥ : Submodule K (Fin 2 → K)) ≤ L₀)
          rwa [finrank_bot, add_zero, hL₀] at hr
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          have hr := finrank_map_mkQ_add_finrank_fin_two (le_top : L₀ ≤ ⊤)
          rw [hL₀, finrank_top_fin_two] at hr
          exact Nat.add_right_cancel hr
      strictAnti_slope := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp at hab
        change Submodule.quotientArakelovSlope d L₀ ⊤ < Submodule.quotientArakelovSlope d ⊥ L₀
        rw [hq0, hq1]
        linarith }
  have huniq : Submodule.harderNarasimhanFiltration d = F₀ :=
    Submodule.harderNarasimhanFiltration_unique (Submodule.harderNarasimhanFiltration d) F₀
  have hdes : Submodule.maximalDestabilizing d
      (top_ne_bot : (⊤ : Submodule K (Fin 2 → K)) ≠ ⊥) = L₀ := by
    have h1 := F₀.step_one_eq_maximalDestabilizing
    exact h1.symm
  have hmax : Submodule.maximalArakelovSlope d ⊤ =
      Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv := by
    have h1 := F₀.slope_zero_eq_maximalArakelovSlope
    rw [Submodule.HarderNarasimhanFiltration.slope_def] at h1
    exact h1.symm.trans hq0
  refine ⟨hdes, hmax, hother, ?_⟩
  have hsuff : ∀ F : Submodule.HarderNarasimhanFiltration d, F = F₀ →
      ∃ hlen : F.length = 2, F.step 0 = ⊥ ∧ F.step ⟨1, by omega⟩ = L₀ ∧
        F.step ⟨2, by omega⟩ = ⊤ ∧
        F.slope ⟨0, by omega⟩ =
          Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv ∧
        F.slope ⟨1, by omega⟩ =
          c_met - Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ := by
    rintro _ rfl
    exact ⟨rfl, rfl, rfl, rfl,
      by rw [Submodule.HarderNarasimhanFiltration.slope_def]; exact hq0,
      by rw [Submodule.HarderNarasimhanFiltration.slope_def]; exact hq1⟩
  exact hsuff (Submodule.harderNarasimhanFiltration d) huniq

/-- **Harder–Narasimhan Polygon Upper Bound on Rank-`2` Hodge Subbundles**: for any Arakelov degree
functional `d` on `Fin 2 → K` (in particular `hodgeSectionDegree` or `anisotropicHodgeDegree`),
every submodule `U ≤ K²` satisfies both the Harder–Narasimhan polygon inequality and the global
maximal-slope upper bound `d U ≤ finrank K U * maximalArakelovSlope d ⊤`. -/
theorem rankTwo_hodgeSection_hn_polygon_upper
    {d : Submodule K (Fin 2 → K) → ℝ} [Submodule.IsArakelovDegree d]
    (U : Submodule K (Fin 2 → K)) :
    let F := Submodule.harderNarasimhanFiltration d
    d U ≤ ∑ i : Fin F.length,
        ((Module.finrank K (U ⊓ F.step i.succ : Submodule K (Fin 2 → K)) : ℝ) -
          (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K (Fin 2 → K)) : ℝ)) * F.slope i ∧
      d U ≤ (Module.finrank K U : ℝ) * Submodule.maximalArakelovSlope d ⊤ := by
  intro F
  refine ⟨F.le_sum_finrank_inf_mul_slope U, ?_⟩
  by_cases hU : U = ⊥
  · subst hU
    rw [Submodule.IsArakelovDegree.map_bot (d := d), finrank_bot]
    simp
  · have hle := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d) hU (le_top : U ≤ ⊤)
    have hpos : (0 : ℝ) < (Module.finrank K U : ℝ) := by
      exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
    rw [Submodule.arakelovSlope_def] at hle
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith

end RankTwoHodgeSlopeBounds

/-! ### 3. Colmez Calibration, `Spec ℤ` Artin–Whaples Invariance, and Jet-Filtration Slope Bounds -/

section ColmezBhkryCalibration

/-- Directly Colmez-calibrated adelic `HodgeSectionMetric` on the open complex unit ball `𝔹^r`,
setting `faltingsShift := α * colmezFaltingsHeight A Φ L` with zero hypothesis laundering. -/
@[expose]
def colmezCalibratedHodgeMetric {K H_gal Ω ι : Type*} [Field K] [Group H_gal] [Fintype H_gal]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω} {d r : ℕ}
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) (z : Fin r → ℂ)
    (hz : 0 < ballBoundaryGap z) (α : ℝ) (A : GaloisCmAction H_gal S) (Φ : CmType S)
    (L : ArtinCharacterSpectrum H_gal ι) : HodgeSectionMetric K d r where
  frame := frame
  weight := w
  basePoint := z
  basePoint_mem_ball := hz
  faltingsShift := α * colmezFaltingsHeight A Φ L

/-- **Colmez Calibration, Conjugate-Type Invariance, and Exact `2^g`-Averaged Colmez Slope**:
for `1 ≤ d` at the ball origin `z = 0`, `colmezCalibratedHodgeMetric` has top and maximal Arakelov
slope `α * colmezFaltingsHeight A Φ L`, is invariant under CM-type conjugation `Φ ↦ Φ.conjType`,
and when every Artin character has zero group sum its `2^g`-orbit average equals
`α * avgColmezFaltingsHeight A L` and reduces to the quadratic-induced character
`cmQuadInducedChar A`. -/
theorem colmezCalibratedHodgeMetric_slope_and_avg
    {K H_gal Ω ι : Type*} [Field K] [NumberField K]
    [Group H_gal] [Fintype H_gal] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω} {d r : ℕ} (hd : 1 ≤ d)
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) (α : ℝ)
    (A : GaloisCmAction H_gal S) (Φ : CmType S) (L : ArtinCharacterSpectrum H_gal ι)
    (hsum : ∀ i : ι, ∑ σ : H_gal, L.char i σ = 0) :
    let H : CmType S → HodgeSectionMetric K d r := fun Ψ ↦
      colmezCalibratedHodgeMetric frame w (0 : Fin r → ℂ)
        (by change 0 < 1 - ∑ _ : Fin r, ‖(0 : ℂ)‖ ^ 2; simp) α A Ψ L
    Submodule.arakelovSlope (hodgeSectionDegree (H Φ)) ⊤ = α * colmezFaltingsHeight A Φ L ∧
      Submodule.maximalArakelovSlope (hodgeSectionDegree (H Φ)) ⊤ =
        α * colmezFaltingsHeight A Φ L ∧
      hodgeSectionDegree (H Φ.conjType) = hodgeSectionDegree (H Φ) ∧
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
          Submodule.arakelovSlope (hodgeSectionDegree (H Ψ)) ⊤ =
        α * avgColmezFaltingsHeight A L ∧
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
          Submodule.arakelovSlope (hodgeSectionDegree (H Ψ)) ⊤ =
        α * (-(1 / 2 : ℝ) * (∑ i : ι,
            (((Fintype.card H_gal : ℂ)⁻¹ *
              ∑ σ : H_gal, cmQuadInducedChar A σ * star (L.char i σ)).re) *
              (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
          ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi)) := by
  intro H
  have hslope_at : ∀ Ψ : CmType S,
      Submodule.arakelovSlope (hodgeSectionDegree (H Ψ)) ⊤ = α * colmezFaltingsHeight A Ψ L := by
    intro Ψ
    have hss := (isSlopeSemistable_hodgeSectionDegree_top hd (H Ψ)).1
    rw [hss, hodgeSectionShift_basePoint_zero (H Ψ) rfl]
    rfl
  have hssΦ := isSlopeSemistable_hodgeSectionDegree_top hd (H Φ)
  have hmaxΦ : Submodule.maximalArakelovSlope (hodgeSectionDegree (H Φ)) ⊤ =
      α * colmezFaltingsHeight A Φ L := by
    rw [hssΦ.2.2, hodgeSectionShift_basePoint_zero (H Φ) rfl]; rfl
  have hconj : hodgeSectionDegree (H Φ.conjType) = hodgeSectionDegree (H Φ) := by
    have hH : H Φ.conjType = H Φ := by
      ext <;> simp [H, colmezCalibratedHodgeMetric, colmezFaltingsHeight_conjType]
    rw [hH]
  have havg :
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
          Submodule.arakelovSlope (hodgeSectionDegree (H Ψ)) ⊤ =
        α * avgColmezFaltingsHeight A L := by
    simp_rw [hslope_at]
    rw [← Finset.mul_sum]
    change _ = α * ((2 ^ S.genus : ℝ)⁻¹ * ∑ Ψ : CmType S, colmezFaltingsHeight A Ψ L)
    ring
  exact ⟨hslope_at Φ, hmaxΦ, hconj, havg, havg.trans (by rw [avg_colmezFaltingsHeight_eq A L hsum])⟩

/-- **Genus-`1` Chowla–Selberg Specialization of `colmezCalibratedHodgeMetric`**: for `1 ≤ d` and
an imaginary quadratic fundamental discriminant `Δ` with `0 < L(0, χ_Δ)`, the top and maximal
Arakelov slope at `z = 0` equals `-α * log (2π Ω_Δ)`. -/
theorem colmezCalibratedHodgeMetric_imagQuad_chowlaSelberg
    {K : Type*} [Field K] [NumberField K] {d r : ℕ} (hd : 1 ≤ d)
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) (α : ℝ)
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv) :
    let H := colmezCalibratedHodgeMetric frame w (0 : Fin r → ℂ)
      (by change 0 < 1 - ∑ _ : Fin r, ‖(0 : ℂ)‖ ^ 2; simp)
      α quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero)
    Submodule.arakelovSlope (hodgeSectionDegree H) ⊤ =
        -(α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) ∧
      Submodule.maximalArakelovSlope (hodgeSectionDegree H) ⊤ =
        -(α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) := by
  intro H
  have hss := isSlopeSemistable_hodgeSectionDegree_top hd H
  have hsh : hodgeSectionShift H = -(α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) := by
    rw [hodgeSectionShift_basePoint_zero H rfl]
    change α * colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero) = _
    rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
    ring
  exact ⟨hss.1.trans hsh, hss.2.2.trans hsh⟩

/-- Canonical `Spec ℤ` Arakelov intersection pairing on `(ℤ × (ℕ →₀ ℤ))` (generic degree and
vertical prime fibers) coupled with admissible archimedean Green currents `CanonicalArchDiv X` via
an `ArakelovGreenKernel X`. -/
@[expose]
def unitarySpecIntPairing {X : Type*} [MetricSpace X] (K_green : ArakelovGreenKernel X) :
    ArakelovPairing (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) :=
  let logDeg : (ℕ →₀ ℤ) →+ ℝ :=
    { toFun := fun v ↦ v.sum fun p e ↦ (e : ℝ) * Real.log (p : ℝ)
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (by simp) fun _ _ _ ↦ by push_cast; ring }
  ArakelovPairing.ofGreenKernel
    { toFun := fun d₁ ↦
        { toFun := fun d₂ ↦ (d₁.1 : ℝ) * logDeg d₂.2 + (d₂.1 : ℝ) * logDeg d₁.2
          map_zero' := by simp
          map_add' := fun _ _ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add]; ring }
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by
        ext c; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          Prod.fst_add, Prod.snd_add, Int.cast_add, map_add]; ring }
    (fun _ _ ↦ by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]; ring)
    { toFun := fun d ↦ (d.1 : ℝ), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
    K_green

/-- Rational principal arithmetic divisor `div̂(q) = (∑_p v_p(q) [p], (0, -log |q|))` on `Spec ℤ`
with archimedean Green component in `CanonicalArchDiv X`. -/
@[expose]
def unitaryRatPrincipalDiv {X : Type*} (q : ℚ) :
    ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) where
  finDiv :=
    (0, q.num.natAbs.factorization.mapRange Int.ofNat rfl -
      q.den.factorization.mapRange Int.ofNat rfl)
  archGreen := (0, -Real.log |(q : ℝ)|)

/-- Arithmetic-cycle-calibrated `HodgeSectionMetric` whose `faltingsShift` is the `m = 0` Arakelov
intersection pairing `cmCycleArithPairing P Z Y 0`. -/
@[expose]
def arithCycleHodgeMetric {D G K : Type*} [AddCommGroup D] [AddCommGroup G] [Field K] {d r : ℕ}
    (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) (z : Fin r → ℂ)
    (hz : 0 < ballBoundaryGap z)
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) :
    HodgeSectionMetric K d r where
  frame := frame
  weight := w
  basePoint := z
  basePoint_mem_ball := hz
  faltingsShift := cmCycleArithPairing P Z Y 0

private lemma unitaryFiberLogDeg_ratPrincipal {X : Type*} {q : ℚ} (hq : q ≠ 0) :
    (unitaryRatPrincipalDiv (X := X) q).finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) =
      Real.log |(q : ℝ)| := by
  classical
  set S : Finset ℕ := q.num.natAbs.factorization.support ∪ q.den.factorization.support
  set v : ℕ →₀ ℤ := (unitaryRatPrincipalDiv (X := X) q).finDiv.2
  have hsupp : v.support ⊆ S := fun p hp ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_sub hp) with h1 | h2
    · exact Finset.mem_union_left _ (Finsupp.support_mapRange h1)
    · exact Finset.mem_union_right _ (Finsupp.support_mapRange h2)
  have hsum : v.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ S, (ratPadicVal q p : ℝ) * Real.log (p : ℝ) := by
    rw [Finsupp.sum_of_support_subset v hsupp _ (by simp)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      have hv : v p = ratPadicVal q p := by
        change (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ) = _; rfl
      rw [hv]
  have hpf := rat_productFormula_log_sum_eq_zero hq Finset.subset_union_left
    Finset.subset_union_right
  have hlog : ∑ p ∈ S, Real.log (ratPadicAbs q p) =
      ∑ p ∈ S, -((ratPadicVal q p : ℝ) * Real.log (p : ℝ)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      change Real.log ((p : ℝ) ^ (-ratPadicVal q p)) = _
      rw [Real.log_zpow, Int.cast_neg]; ring
  rw [hlog, Finset.sum_neg_distrib] at hpf
  linarith

/-- **Unconditional `Spec ℤ` Artin–Whaples Principal-Divisor Invariance of
`arithCycleHodgeMetric`**: on `unitarySpecIntPairing K_green`, for every nonzero `q : ℚ` and every
divisor `Y` with compatible generic and archimedean degree (`Y.finDiv.1 = divisorDegree
Y.archGreen.1`), shifting `Z` by `unitaryRatPrincipalDiv q` gives opposite finite/archimedean
pairings `±deg(Y) * log |q|` and leaves `hodgeSectionDegree` and every subbundle slope identically
invariant. -/
theorem arithCycleHodgeMetric_principal_invariance {X K : Type*} [MetricSpace X] [Field K]
    [NumberField K] {d r : ℕ} (frame : (Fin d → K) ≃ₗ[K] (Fin d → K)) (w : ℕ) (z : Fin r → ℂ)
    (hz : 0 < ballBoundaryGap z) (K_green : ArakelovGreenKernel X)
    (Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X))
    (Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X))
    (hdeg : Y.finDiv.1 = divisorDegree Y.archGreen.1) {q : ℚ} (hq : q ≠ 0) :
    let P := unitarySpecIntPairing K_green
    let prinD : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) := unitaryRatPrincipalDiv q
    let H := arithCycleHodgeMetric frame w z hz P Z Y
    let H' := arithCycleHodgeMetric frame w z hz P (fun n ↦ Z n + prinD) Y
    P.finPair prinD.finDiv Y.finDiv = (Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| ∧
      P.archPair prinD.archGreen Y.archGreen = -(Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| ∧
      hodgeSectionDegree H' = hodgeSectionDegree H ∧
      (∀ U : Submodule K (Fin d → K),
        Submodule.arakelovSlope (hodgeSectionDegree H') U =
          Submodule.arakelovSlope (hodgeSectionDegree H) U) := by
  intro P prinD H H'
  have hfin : P.finPair prinD.finDiv Y.finDiv = (Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| := by
    change ((0 : ℤ) : ℝ) * Y.finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) +
        (Y.finDiv.1 : ℝ) * prinD.finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) = _
    rw [unitaryFiberLogDeg_ratPrincipal hq]; simp
  have harch : P.archPair prinD.archGreen Y.archGreen = -(Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| := by
    change K_green.divPairing 0 Y.archGreen.1 +
        (divisorDegree (0 : X →₀ ℤ) : ℝ) * Y.archGreen.2 +
        (divisorDegree Y.archGreen.1 : ℝ) * (-Real.log |(q : ℝ)|) = _
    rw [K_green.divPairing_zero_left, divisorDegree_zero, ← hdeg]; simp
  have hprin0 : P.pair prinD Y = 0 := by
    change P.finPair prinD.finDiv Y.finDiv + P.archPair prinD.archGreen Y.archGreen = 0
    rw [hfin, harch]; ring
  have hpair0 : cmCycleArithPairing P (fun n ↦ Z n + prinD) Y 0 = cmCycleArithPairing P Z Y 0 := by
    change P.pair (Z 0 + prinD) Y = P.pair (Z 0) Y
    rw [P.pair_add_left, hprin0, add_zero]
  have hH : H' = H := by
    ext <;> first | rfl | exact hpair0
  have hdeg_eq : hodgeSectionDegree H' = hodgeSectionDegree H := congrArg hodgeSectionDegree hH
  exact ⟨hfin, harch, hdeg_eq, fun U ↦ by rw [hdeg_eq]⟩

end ColmezBhkryCalibration

/-! ### 4. Concrete `0`-Binder Non-Vacuity Witnesses -/

section NonVacuity

private lemma vec_3_4_rat_ne_zero : ![(3 : ℚ), 4] ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  norm_num at h0

private lemma finrank_span_3_4_rat :
    Module.finrank ℚ (ℚ ∙ ![(3 : ℚ), 4] : Submodule ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_span_singleton vec_3_4_rat_ne_zero

private lemma adelicSlope_refl_span_3_4_rat :
    Submodule.arakelovSlope (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)))
      (ℚ ∙ ![(3 : ℚ), 4]) = -Real.log 5 := by
  let y : Fin 2 → 𝓞 ℚ := ![(3 : 𝓞 ℚ), 4]
  have hcoe : (fun i : Fin 2 ↦ (y i : ℚ)) = ![(3 : ℚ), 4] := by
    ext i
    fin_cases i
    · exact map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3
    · exact map_ofNat (algebraMap (𝓞 ℚ) ℚ) 4
  have hspan : Ideal.span (Set.range y) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    have h3 : (3 : 𝓞 ℚ) ∈ Ideal.span (Set.range y) := Ideal.subset_span ⟨0, rfl⟩
    have h4 : (4 : 𝓞 ℚ) ∈ Ideal.span (Set.range y) := Ideal.subset_span ⟨1, rfl⟩
    have h1 : (4 : 𝓞 ℚ) - (3 : 𝓞 ℚ) = 1 := by norm_num
    rw [← h1]
    exact Ideal.sub_mem _ h4 h3
  have hmul := TauCeti.arakelovMulHeight_mul_absNorm_span_range y
  rw [hcoe, hspan, Ideal.absNorm_top, Nat.cast_one, mul_one,
    Subsingleton.elim (Fintype.ofFinite (Fin 2)) (Fin.fintype 2)] at hmul
  have harch :
      ∏ w : NumberField.InfinitePlace ℚ,
          (∑ i : Fin 2, ‖w.embedding (y i : ℚ)‖ ^ 2) ^ ((w.mult : ℝ) / 2) = 5 := by
    let w₀ : NumberField.InfinitePlace ℚ := NumberField.InfinitePlace.mk (algebraMap ℚ ℂ)
    have huniv : (Finset.univ : Finset (NumberField.InfinitePlace ℚ)) = {w₀} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim w w₀
    have hmult : w₀.mult = 1 := by
      have htot := NumberField.InfinitePlace.sum_mult_eq (K := ℚ)
      rw [huniv, Finset.sum_singleton, Module.finrank_self] at htot
      exact htot
    rw [huniv, Finset.prod_singleton, hmult, Nat.cast_one]
    have hsum : ∑ i : Fin 2, ‖w₀.embedding (y i : ℚ)‖ ^ 2 = (25 : ℝ) := by
      rw [Fin.sum_univ_two]
      have h0 : (y 0 : ℚ) = 3 := congrFun hcoe 0
      have h1 : (y 1 : ℚ) = 4 := congrFun hcoe 1
      rw [h0, h1, map_ofNat, map_ofNat]
      norm_num
    rw [hsum, ← Real.sqrt_eq_rpow, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : TauCeti.arakelovLogHeight ![(3 : ℚ), 4] = Real.log 5 := by
    rw [TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight, hmul, harch]
  have hmap_id : (ℚ ∙ ![(3 : ℚ), 4] : Submodule ℚ (Fin 2 → ℚ)).map
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap = (ℚ ∙ ![(3 : ℚ), 4]) := Submodule.map_id _
  rw [Submodule.arakelovSlope_def, Submodule.adelicTwistDegree_def, hmap_id,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton, hlog, finrank_span_3_4_rat,
    Nat.cast_one, div_one]

/-- Witness 1 (`0`-binder): over `ℚ²` with weight `w = 4`, interior ball point `z = ![1 / 2]`
(`ballBoundaryGap z = 3/4 > 0`), and Faltings shift `2`, on the nonzero-height line
`L₀ = ℚ ∙ ![3, 4]` (`h_Ar(L₀) = log 5 > 0`), verifies exact `hodgeSectionShift = 2 + 2 log(3/4)`,
projective scaling invariance of `hodgeSectionLogNorm`, strictly positive rank-`2` see-saw gap
`2 log 5`, and length-`2` Harder–Narasimhan dichotomy (`⊥ < L₀ < ⊤`) at `t_curv = 9 > 2 log 5`. -/
private example :
    let hz : 0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by
      change 0 < 1 - ∑ i : Fin 1, ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) i‖ ^ 2; simp; norm_num
    let H : HodgeSectionMetric ℚ 2 1 :=
      ⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 4, ![(1 / 2 : ℂ)], hz, 2⟩
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(3 : ℚ), 4]
    let d := anisotropicHodgeDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) L₀ (hodgeSectionShift H) 9
    have : Submodule.IsArakelovDegree d :=
      (anisotropicHodgeDegree_slope_and_destabilization (LinearEquiv.refl ℚ (Fin 2 → ℚ))
        finrank_span_3_4_rat (hodgeSectionShift H) (by norm_num)).1
    hodgeSectionShift H = 2 + 2 * Real.log (3 / 4 : ℝ) ∧
      hodgeSectionLogNorm H ((7 : ℚ) • ![(3 : ℚ), 4]) = hodgeSectionLogNorm H ![(3 : ℚ), 4] ∧
      Submodule.quotientArakelovSlope (hodgeSectionDegree H) L₀ ⊤ -
          Submodule.arakelovSlope (hodgeSectionDegree H) L₀ = 2 * Real.log 5 ∧
      0 < Submodule.quotientArakelovSlope (hodgeSectionDegree H) L₀ ⊤ -
          Submodule.arakelovSlope (hodgeSectionDegree H) L₀ ∧
      Submodule.maximalDestabilizing d (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥) = L₀ ∧
      ∃ hlen : (Submodule.harderNarasimhanFiltration d).length = 2,
        (Submodule.harderNarasimhanFiltration d).slope ⟨0, by omega⟩ =
          hodgeSectionShift H - Real.log 5 + 9 ∧
        (Submodule.harderNarasimhanFiltration d).slope ⟨1, by omega⟩ =
          hodgeSectionShift H + Real.log 5 := by
  dsimp only
  have hz : 0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by
    change 0 < 1 - ∑ i : Fin 1, ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) i‖ ^ 2; simp; norm_num
  set H : HodgeSectionMetric ℚ 2 1 :=
    ⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 4, ![(1 / 2 : ℂ)], hz, 2⟩
  set L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(3 : ℚ), 4]
  have hshift : hodgeSectionShift H = 2 + 2 * Real.log (3 / 4 : ℝ) := by
    change (2 : ℝ) - peterssonBergmanLogRatio ((4 : ℕ) : ℝ) ![(1 / 2 : ℂ)] = _
    rw [peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      (unitaryOneBall_metric_identities 0 ![(1 / 2 : ℂ)]).2.2.2, bergmanLogWeight_def]
    have hnorm : ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) 0‖ = (1 / 2 : ℝ) := by simp
    have hdisc : bergmanDiscWeight (1 / 2 : ℝ) = 3 / 4 := by
      change (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4; norm_num
    rw [hnorm]
    change (2 : ℝ) - ((4 : ℕ) : ℝ) / 2 * (1 - Real.log (bergmanDiscWeight (1 / 2 : ℝ)) - 1) = _
    rw [hdisc]; push_cast; ring
  have hscale := hodgeSectionLogNorm_scale_inv H (by norm_num : (7 : ℚ) ≠ 0) ![(3 : ℚ), 4]
  have hsee := rankTwo_hodgeSubbundle_slope_seesaw H finrank_span_3_4_rat
  have hht :
      (L₀.map (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap).relativeSubspaceArakelovLogHeight =
      Real.log 5 := by
    have hs := adelicSlope_refl_span_3_4_rat
    rw [Submodule.arakelovSlope_def, Submodule.adelicTwistDegree_def, finrank_span_3_4_rat,
      Nat.cast_one, div_one] at hs
    linarith
  have hgap : Submodule.quotientArakelovSlope (hodgeSectionDegree H) L₀ ⊤ -
      Submodule.arakelovSlope (hodgeSectionDegree H) L₀ = 2 * Real.log 5 := by
    rw [hsee.2.2.2.1]
    exact congrArg (2 * ·) hht
  have hgap_pos : 0 < Submodule.quotientArakelovSlope (hodgeSectionDegree H) L₀ ⊤ -
      Submodule.arakelovSlope (hodgeSectionDegree H) L₀ := by
    rw [hgap]; exact mul_pos two_pos (Real.log_pos (by norm_num))
  have hthresh : -2 * Submodule.arakelovSlope
      (Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ < (9 : ℝ) := by
    rw [adelicSlope_refl_span_3_4_rat]
    have hlog5 : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  obtain ⟨hdes, -, -, hlen, -, -, -, hs0, hs1⟩ :=
    rankTwo_anisotropicHodge_hn_dichotomy (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      finrank_span_3_4_rat (hodgeSectionShift H) hthresh
  exact ⟨hshift, hscale, hgap, hgap_pos, hdes, hlen,
    by rw [hs0, adelicSlope_refl_span_3_4_rat]; ring,
    by rw [hs1, adelicSlope_refl_span_3_4_rat]; ring⟩

/-- Witness 2 (`0`-binder): exercises §1 weight additivity (`w₁ = 2`, `w₂ = 4`) and two-point
Bergman transport (`z₁ = 0`, `z₂ = ![1 / 2]`), §3 unconditional `Spec ℤ` Artin–Whaples
principal-divisor invariance on `fourthRootGreenKernel` at `q = 2 / 3` (`finPair ≠ 0`,
`archPair ≠ 0`), and genus-`1` Chowla–Selberg calibration at `Δ = -4`. -/
private example :
    let hz₁ : 0 < ballBoundaryGap (0 : Fin 1 → ℂ) := ballBoundaryGap_zero_pos 1
    let hz₂ : 0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by
      change 0 < 1 - ∑ i : Fin 1, ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) i‖ ^ 2; simp; norm_num
    let z₁ : Fin 1 → ℂ := 0
    let z₂ : Fin 1 → ℂ := ![(1 / 2 : ℂ)]
    let P := unitarySpecIntPairing fourthRootGreenKernel
    let Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      fun n ↦ ⟨((n : ℤ) + 1, Finsupp.single 2 (n : ℤ)), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    let Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      ⟨(1, 0), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    let prinD : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      unitaryRatPrincipalDiv (2 / 3)
    let H := arithCycleHodgeMetric (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 2 z₂ hz₂ P Z Y
    let H' := arithCycleHodgeMetric (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 2 z₂ hz₂ P
      (fun n ↦ Z n + prinD) Y
    let H_cs := colmezCalibratedHodgeMetric (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 3 z₁ hz₁
      2 quadGaloisAction quadCmType (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
    hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2 + 4, z₂, hz₂, 0⟩ :
          HodgeSectionMetric ℚ 2 1) =
        hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2, z₂, hz₂, 0⟩ :
          HodgeSectionMetric ℚ 2 1) - peterssonBergmanLogRatio (4 : ℝ) z₂ ∧
      hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2, z₂, hz₂, 0⟩ :
          HodgeSectionMetric ℚ 2 1) -
        hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2, z₁, hz₁, 0⟩ :
          HodgeSectionMetric ℚ 2 1) = Real.log (3 / 4 : ℝ) ∧
      P.finPair prinD.finDiv Y.finDiv ≠ 0 ∧
      hodgeSectionDegree H' = hodgeSectionDegree H ∧
      Submodule.arakelovSlope (hodgeSectionDegree H_cs) ⊤ =
        -(2 * Real.log (2 * Real.pi * chowlaSelbergPeriod (-4))) := by
  dsimp only
  set z₁ : Fin 1 → ℂ := 0
  set z₂ : Fin 1 → ℂ := ![(1 / 2 : ℂ)]
  have hgap1 : ballBoundaryGap z₁ = 1 := by
    change 1 - ∑ i : Fin 1, ‖z₁ i‖ ^ 2 = 1; simp [z₁]
  have hgap2 : ballBoundaryGap z₂ = (3 / 4 : ℝ) := by
    change 1 - ∑ i : Fin 1, ‖z₂ i‖ ^ 2 = 3 / 4; simp [z₂]; norm_num
  have hz₁ : 0 < ballBoundaryGap z₁ := by rw [hgap1]; norm_num
  have hz₂ : 0 < ballBoundaryGap z₂ := by rw [hgap2]; norm_num
  have hwa := hodgeSectionDegree_weight_add (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 2 4 hz₂ 0
  have htp := (hodgeSectionDegree_two_point_comparison (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 2
    hz₁ hz₂ 0).2.1
  rw [hgap1, hgap2, div_one] at htp
  have htp' : hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2, z₂, hz₂, 0⟩ :
      HodgeSectionMetric ℚ 2 1) -
      hodgeSectionShift (⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), 2, z₁, hz₁, 0⟩ :
      HodgeSectionMetric ℚ 2 1) = Real.log (3 / 4 : ℝ) := by
    simpa using htp
  set P := unitarySpecIntPairing fourthRootGreenKernel
  set Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
    fun n ↦ ⟨((n : ℤ) + 1, Finsupp.single 2 (n : ℤ)), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
  set Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
    ⟨(1, 0), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
  have hdegY : Y.finDiv.1 = divisorDegree Y.archGreen.1 := by simp [Y]
  have hprin := arithCycleHodgeMetric_principal_invariance (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 2 z₂
    hz₂ fourthRootGreenKernel Z Y hdegY (by norm_num : (2 / 3 : ℚ) ≠ 0)
  have hfin_ne : P.finPair (unitaryRatPrincipalDiv (X := FourthRoot) (2 / 3)).finDiv Y.finDiv ≠
      0 := by
    rw [hprin.1]
    have hlog : Real.log |(((2 / 3 : ℚ) : ℝ))| < 0 := by
      rw [show |(((2 / 3 : ℚ) : ℝ))| = 2 / 3 by norm_num]
      exact Real.log_neg (by norm_num) (by norm_num)
    simp only [Y, Int.cast_one, one_mul]; linarith
  have hL4 : 0 < quadDirichletLZero (-4) := by rw [quadDirichletLZero_neg_four]; norm_num
  have hcs := (colmezCalibratedHodgeMetric_imagQuad_chowlaSelberg (K := ℚ) (r := 1)
    (by decide : 1 ≤ 2) (LinearEquiv.refl ℚ (Fin 2 → ℚ)) 3 2 isImagQuadDisc_neg_four.1 hL4
    quadCmType).1
  exact ⟨hwa.1, htp', hfin_ne, hprin.2.2.1, hcs⟩

end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection
