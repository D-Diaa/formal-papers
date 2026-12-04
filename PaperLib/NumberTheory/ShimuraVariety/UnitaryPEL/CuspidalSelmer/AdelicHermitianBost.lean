/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.JetFiltrationSlope.FilteredEvaluation
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.AdelicSlopeBound

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds

/-!
# Bost's Non-Endomorphic Adelic Hermitian Slope Inequalities for `GL_r(𝔸_K)` Vector Bundles

This module establishes Bost's (1996, 2001) non-endomorphic adelic evaluation and filtration slope
inequalities for genuine `GL_r(𝔸_K)` Hermitian Arakelov vector bundles `Φ : 𝓔 → 𝓕` of distinct
nonzero Arakelov slopes over `Spec 𝓞_K` (generalizing `AdelicBundle`, `SlopeStability`, and
`AdelicSlopeBound`), with explicit geometric Hodge-to-jet slope differences `μ(𝓕) - μ(𝓔)` and
strictly pinned global shifts (no unconstrained existential shift), together with compiled drop-one
sharpness counterexamples and non-degenerate rank `≥ 2` witnesses, strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AdelicGlHermitianBundle`: a `GL_r(𝔸_K)` Hermitian Arakelov vector bundle over `Spec 𝓞_K`
  carrying a global `GL_r(K)` frame, place-indexed `GL_r` local frames, finitely supported local
  logarithmic metric weights, and an explicit pinned shift `pinnedShift : ℝ`.
* `AdelicGlHermitianBundle.toLattice`, `AdelicGlHermitianBundle.degree`,
  `AdelicGlHermitianBundle.slope`, `AdelicGlHermitianBundle.maxSlope`: canonical
  `AdelicHermitianLattice` realization and Arakelov degree/slope invariants.
* `minimalArakelovSlope`: minimal Harder--Narasimhan slope `μ_min(𝓔)` of any finite-dimensional
  nontrivial Hermitian Arakelov bundle `(V, d)`.
* `IsOperatorHeightBound`: Bost's non-endomorphic adelic operator-height bound relating
  `d_E U - d_E (ker Φ)` to `d_F (U.map Φ) + h_Φ * finrank (U.map Φ)` for `Φ : V_E →ₗ[K] V_F`.
* `coordExtendLinearMap`, `framedCoordExtendMap`: explicit non-endomorphic coordinate embedding
  `(ι_E → K) ↪ₗ[K] (ι_F → K)` between `GL_{r_E}(𝔸_K)` and `GL_{r_F}(𝔸_K)` Hermitian bundles.

## Main results

* `minimalArakelovSlope_le_quotientArakelovSlope`, `minimalArakelovSlope_le_arakelovSlope_top`,
  `minimalArakelovSlope_eq_of_isSlopeSemistable`: fundamental quotient-slope lower bound for
  `μ_min(𝓔)`.
* `bost_quotientSlope_le_maxSlope_add_height`, `bost_minSlope_le_maxSlope_add_height`,
  `bost_eq_zero_of_maxSlope_add_height_lt_minSlope`, `bost_injective_slope_drop_bound`,
  `bost_ker_ne_bot_of_slope_drop_exceeds_height`, `bost_operatorHeight_twistByLine`: Bost's
  non-endomorphic single-morphism slope inequality, explicit geometric slope-drop form
  `0 ≤ (μ(𝓕) - μ(𝓔)) + h_Φ`, contrapositive vanishing/kernel theorems, and pinned shift law.
* `bost_nonendomorphic_filtered_deg_bound`,
  `bost_nonendomorphic_filtered_slope_diff_semistable`,
  `bost_nonendomorphic_exists_nonzero_kernel_of_slope_drop`: Bost's multi-step non-endomorphic
  filtered evaluation slope inequality and contrapositive vanishing-section criterion.
* `isOperatorHeightBound_framedCoordExtendMap`: concrete `GL_r(𝔸_K)` verification of
  `IsOperatorHeightBound` with exact pinned height
  `(∑ᶠ v, c v) / [K : ℚ] + (B_E.pinnedShift - B_F.pinnedShift)`.
* `bost_cap_sharpness_drop_one_refuted`, `bost_unstable_target_slope_refuted`: compiled drop-one
  counterexamples refuting lowering the Bost cap by any `ε > 0` and replacing `μ_max(𝓕)` by `μ(𝓕)`.

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), 21–70, doi:10.1215/S0012-7094-96-08202-2.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. Inst.
  Hautes Études Sci. **93** (2001), 161–221, doi:10.1007/s10240-001-8191-3.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs **4**,
  Cambridge University Press (2006), doi:10.1017/CBO9780511542879.
* C. Soulé, D. Abramovich, J.-F. Burnol, and J. Kramer, *Lectures on Arakelov Geometry*,
  Cambridge Studies in Advanced Mathematics **33**, Cambridge University Press (1992),
  doi:10.1017/CBO9780511623950.
-/

public section

noncomputable section

open scoped BigOperators NumberField
open Arakelov.JetFiltrationSlope Arakelov.SymmetricTensorSlope NumberField TauCeti

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CuspidalSelmer

/-! ### Section 1: Genuine `GL_r(𝔸_K)` Hermitian Arakelov Bundles and Minimal HN Slope -/

private lemma latticeDegree_apply {K ι Ω κ : Type*} [Field K] [NumberField K] [LinearOrder ι]
    [Finite ι] [Fintype κ] (B : AdelicHermitianLattice K ι Ω κ) (U : Submodule K (ι → K)) :
    B.degree U = ((Submodule.adelicTwistDegree B.twist U + TauCeti.weight B.forms B.weights U) /
      (Module.finrank ℚ K : ℝ)) + B.shift * (Module.finrank K U : ℝ) :=
  rfl

private lemma shiftDegree_apply {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (d : Submodule K V → ℝ) (θ : ℝ) (U : Submodule K V) :
    adelicShiftDegree d θ U = d U + θ * (Module.finrank K U : ℝ) :=
  rfl

section AdelicGlBundles

/-- A genuine `GL_r(𝔸_K)` Hermitian Arakelov vector bundle over `Spec 𝓞_K` on `ι → K`, carrying
a global `GL_r(K)` frame, place-indexed `GL_r` local frames, finitely supported local logarithmic
singular-value weights, and an explicit pinned shift `pinnedShift : ℝ`. -/
structure AdelicGlHermitianBundle (K ι Ω : Type*) [Field K] [NumberField K]
    [LinearOrder ι] [Fintype ι] where
  /-- Global `GL_r(K)` frame automorphism of `ι → K`. -/
  globalFrame : (ι → K) ≃ₗ[K] (ι → K)
  /-- Place-indexed `GL_r` local frame automorphisms at places `v : Ω`. -/
  localFrame : Ω → (ι → K) ≃ₗ[K] (ι → K)
  /-- Place-indexed real logarithmic metric weights attached to the local frames. -/
  localLogWeight : Ω → ι → ℝ
  /-- Finiteness of the set of places carrying nonzero local metric weights. -/
  finite_weights : Function.HasFiniteSupport localLogWeight
  /-- Explicitly pinned global Hermitian line-bundle shift `θ ∈ ℝ`. -/
  pinnedShift : ℝ

namespace AdelicGlHermitianBundle

variable {K ι Ω : Type*} [Field K] [NumberField K] [LinearOrder ι] [Fintype ι]

/-- Local dual basis forms `(coordProjForms K ι i) ∘ (B.localFrame v)` at place `v : Ω`. -/
@[expose]
def localDualForms (B : AdelicGlHermitianBundle K ι Ω) (v : Ω) : ι → Module.Dual K (ι → K) :=
  fun i ↦ (coordProjForms K ι i).comp (B.localFrame v).toLinearMap

/-- At every place `v : Ω`, `B.localDualForms v` is linearly independent in
`Module.Dual K (ι → K)`. -/
theorem linearIndependent_localDualForms (B : AdelicGlHermitianBundle K ι Ω) (v : Ω) :
    LinearIndependent K (B.localDualForms v) := by
  have heq : B.localDualForms v = (B.localFrame v).toLinearMap.dualMap ∘ coordProjForms K ι := rfl
  rw [heq]
  exact (linearIndependent_coordProjForms K ι).map' (B.localFrame v).toLinearMap.dualMap
    (LinearMap.ker_eq_bot.mpr
      (LinearMap.dualMap_injective_of_surjective (B.localFrame v).surjective))

/-- At every place `v : Ω`, `B.localDualForms v` spans `Module.Dual K (ι → K)`. -/
theorem span_localDualForms (B : AdelicGlHermitianBundle K ι Ω) (v : Ω) :
    Submodule.span K (Set.range (B.localDualForms v)) = ⊤ := by
  have hrange : Set.range (B.localDualForms v) =
      (B.localFrame v).toLinearMap.dualMap '' Set.range (coordProjForms K ι) :=
    Set.range_comp (B.localFrame v).toLinearMap.dualMap (coordProjForms K ι)
  rw [hrange, ← LinearMap.map_span, span_range_coordProjForms K ι, Submodule.map_top,
    LinearMap.range_eq_top]
  exact LinearMap.dualMap_surjective_of_injective (B.localFrame v).injective

/-- Canonical conversion of `AdelicGlHermitianBundle K ι Ω` to `AdelicHermitianLattice K ι Ω ι`. -/
@[expose]
def toLattice (B : AdelicGlHermitianBundle K ι Ω) : AdelicHermitianLattice K ι Ω ι where
  twist := B.globalFrame
  forms := B.localDualForms
  spanning_forms := B.span_localDualForms
  weights := B.localLogWeight
  finite_weights := B.finite_weights
  shift := B.pinnedShift

/-- Normalized Arakelov degree functional of `B : AdelicGlHermitianBundle K ι Ω`. -/
@[expose]
def degree (B : AdelicGlHermitianBundle K ι Ω) : Submodule K (ι → K) → ℝ :=
  B.toLattice.degree

/-- Arakelov slope of a subspace `U ≤ (ι → K)` under `B`. -/
@[expose]
def slope (B : AdelicGlHermitianBundle K ι Ω) (U : Submodule K (ι → K)) : ℝ :=
  Submodule.arakelovSlope B.degree U

/-- Maximal Arakelov slope of a subspace `W ≤ (ι → K)` under `B`. -/
@[expose]
def maxSlope (B : AdelicGlHermitianBundle K ι Ω) (W : Submodule K (ι → K)) : ℝ :=
  Submodule.maximalArakelovSlope B.degree W

/-- Twisting `B` by an explicit pinned Hermitian line bundle `𝒪_K(θ)`. -/
@[expose]
def twistByLine (B : AdelicGlHermitianBundle K ι Ω) (θ : ℝ) : AdelicGlHermitianBundle K ι Ω :=
  ⟨B.globalFrame, B.localFrame, B.localLogWeight, B.finite_weights, B.pinnedShift + θ⟩

/-- `B.degree` satisfies `Submodule.IsArakelovDegree` (zero-normalized, supermodular, Northcott). -/
instance instIsArakelovDegree (B : AdelicGlHermitianBundle K ι Ω) :
    Submodule.IsArakelovDegree B.degree :=
  B.toLattice.isArakelovDegree

/-- Exact top-space normalized Arakelov degree of `B : AdelicGlHermitianBundle K ι Ω`. -/
theorem degree_top (B : AdelicGlHermitianBundle K ι Ω) :
    B.degree ⊤ = (∑ᶠ v, ∑ i : ι, B.localLogWeight v i) / (Module.finrank ℚ K : ℝ) +
      B.pinnedShift * (Fintype.card ι : ℝ) := by
  rw [degree, latticeDegree_apply, toLattice]
  simp only [Submodule.adelicTwistDegree_top, zero_add,
    TauCeti.weight_top B.linearIndependent_localDualForms B.span_localDualForms,
    finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Exact top-space Arakelov slope of `B : AdelicGlHermitianBundle K ι Ω` for nonempty `ι`. -/
theorem slope_top [Nonempty ι] (B : AdelicGlHermitianBundle K ι Ω) :
    B.slope ⊤ = ((∑ᶠ v, ∑ i : ι, B.localLogWeight v i) / (Module.finrank ℚ K : ℝ)) /
      (Fintype.card ι : ℝ) + B.pinnedShift := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [slope, Submodule.arakelovSlope_def, B.degree_top, finrank_top,
    Module.finrank_fintype_fun_eq_card, add_div, mul_div_cancel_right₀ _ hcard]

/-- Twisting `B` by `θ` acts on `B.degree` via `adelicShiftDegree B.degree θ`. -/
theorem degree_twistByLine (B : AdelicGlHermitianBundle K ι Ω) (θ : ℝ) (U : Submodule K (ι → K)) :
    (B.twistByLine θ).degree U = adelicShiftDegree B.degree θ U := by
  change (B.toLattice.twistByLine θ).degree U = adelicShiftDegree B.toLattice.degree θ U
  exact B.toLattice.degree_twistByLine θ U

/-- When every place carries constant weight `c v : ℝ` across all coordinates `i : ι`, the bundle
`B` is slope-semistable with exact slope `(∑ᶠ v, c v) / [K : ℚ] + B.pinnedShift`. -/
theorem isSlopeSemistable_of_const_weights [Nonempty ι] (B : AdelicGlHermitianBundle K ι Ω)
    (c : Ω → ℝ) (hc : ∀ v i, B.localLogWeight v i = c v) :
    Submodule.IsSlopeSemistable B.degree ⊤ ∧
      B.slope ⊤ = (∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + B.pinnedShift ∧
      B.maxSlope ⊤ = (∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + B.pinnedShift := by
  have hdeg_eq : ∀ U : Submodule K (ι → K),
      B.degree U = adelicShiftDegree
        (fun W ↦ Submodule.adelicTwistDegree B.globalFrame W / (Module.finrank ℚ K : ℝ))
        ((∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + B.pinnedShift) U := by
    intro U
    have hwt : TauCeti.weight B.localDualForms B.localLogWeight U =
        (Module.finrank K U : ℝ) * (∑ᶠ v, c v) := by
      have hloc : ∀ v : Ω,
          TauCeti.localWeight (B.localDualForms v) (B.localLogWeight v) U =
            (Module.finrank K U : ℝ) * c v := fun v ↦ by
        rw [show B.localLogWeight v = fun _ ↦ c v from funext (hc v)]
        exact TauCeti.localWeight_const (TauCeti.localWeightBases_nonempty
          (B.span_localDualForms v) U) (c v)
      rw [TauCeti.weight_def]
      simp_rw [hloc, mul_comm (Module.finrank K U : ℝ)]
      rw [← finsum_mul, mul_comm]
    rw [degree, latticeDegree_apply, toLattice, hwt, shiftDegree_apply, add_div]
    ring
  have htop_ne : (⊤ : Submodule K (ι → K)) ≠ ⊥ := top_ne_bot
  have hslope_top : B.slope ⊤ = (∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + B.pinnedShift := by
    rw [slope, Submodule.arakelovSlope_def, hdeg_eq ⊤, shiftDegree_apply,
      Submodule.adelicTwistDegree_top, zero_div, zero_add]
    have hrk_ne : (Module.finrank K (⊤ : Submodule K (ι → K)) : ℝ) ≠ 0 := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel_right₀ _ hrk_ne]
  have hss : Submodule.IsSlopeSemistable B.degree ⊤ := by
    rw [Submodule.isSlopeSemistable_iff]
    refine ⟨htop_ne, fun U hU _ ↦ ?_⟩
    rw [show Submodule.arakelovSlope B.degree ⊤ = B.slope ⊤ from rfl, hslope_top,
      Submodule.arakelovSlope_def, hdeg_eq U, shiftDegree_apply, add_div]
    have hrk_pos : (0 : ℝ) < (Module.finrank K U : ℝ) := by
      exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
    rw [mul_div_cancel_right₀ _ hrk_pos.ne']
    have hnonpos : Submodule.adelicTwistDegree B.globalFrame U / (Module.finrank ℚ K : ℝ) /
        (Module.finrank K U : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos _ _)
          (Nat.cast_nonneg _))
        hrk_pos.le
    linarith
  have hmax : B.maxSlope ⊤ = (∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + B.pinnedShift := by
    rw [maxSlope, (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq htop_ne).mp hss]
    exact hslope_top
  exact ⟨hss, hslope_top, hmax⟩

end AdelicGlHermitianBundle

end AdelicGlBundles

section MinimalHarderNarasimhanSlope

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot_bost {U : Submodule K V} (hU : U ≠ ⊥) :
    (0 : ℝ) < (Module.finrank K U : ℝ) := by
  exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt_bost {U W : Submodule K V} (hUW : U < W) :
    (0 : ℝ) < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma sum_fin_succ_sub_castSucc_bost : ∀ n (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by have _ := g 0; simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc_bost n (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

/-- **Minimal Harder--Narasimhan Slope** `μ_min(V, d)` of a nontrivial finite-dimensional
Hermitian Arakelov vector bundle `(V, d)`: the last slope of
`Submodule.harderNarasimhanFiltration d`. -/
@[expose]
def minimalArakelovSlope (d : Submodule K V → ℝ) [Submodule.IsArakelovDegree d] [Nontrivial V] :
    ℝ :=
  let F := Submodule.harderNarasimhanFiltration d
  F.slope ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.one_pos⟩

/-- Every Harder--Narasimhan graded slope `F.slope i` is at least `minimalArakelovSlope d`. -/
theorem minimalArakelovSlope_le_hnSlope (d : Submodule K V → ℝ) [Submodule.IsArakelovDegree d]
    [Nontrivial V] (i : Fin (Submodule.harderNarasimhanFiltration d).length) :
    minimalArakelovSlope d ≤ (Submodule.harderNarasimhanFiltration d).slope i := by
  have hle : i ≤ ⟨(Submodule.harderNarasimhanFiltration d).length - 1,
      Nat.sub_lt (Submodule.harderNarasimhanFiltration d).length_pos Nat.one_pos⟩ := by
    change i.1 ≤ (Submodule.harderNarasimhanFiltration d).length - 1
    omega
  rw [minimalArakelovSlope, Submodule.HarderNarasimhanFiltration.slope_def,
    Submodule.HarderNarasimhanFiltration.slope_def]
  exact (Submodule.harderNarasimhanFiltration d).strictAnti_slope.antitone hle

/-- **Fundamental Minimal-Slope Quotient Lower Bound**: for every proper submodule `U < ⊤`,
`minimalArakelovSlope d ≤ Submodule.quotientArakelovSlope d U ⊤`. -/
theorem minimalArakelovSlope_le_quotientArakelovSlope (d : Submodule K V → ℝ)
    [Submodule.IsArakelovDegree d] [Nontrivial V] {U : Submodule K V} (hU : U < ⊤) :
    minimalArakelovSlope d ≤ Submodule.quotientArakelovSlope d U ⊤ := by
  set F := Submodule.harderNarasimhanFiltration d
  have hstep : ∀ i : Fin F.length,
      ((Module.finrank K (U ⊔ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊔ F.step i.castSucc : Submodule K V) : ℝ)) *
          minimalArakelovSlope d ≤
      d (U ⊔ F.step i.succ) - d (U ⊔ F.step i.castSucc) := by
    intro i
    set E₀ := F.step i.castSucc
    set E₁ := F.step i.succ
    have hE01 : E₀ < E₁ := F.strictMono i.castSucc_lt_succ
    have hsup_eq : (U ⊔ E₀) ⊔ E₁ = U ⊔ E₁ := by rw [sup_assoc, sup_eq_right.mpr hE01.le]
    set W := (U ⊔ E₀) ⊓ E₁
    have hsm : d (U ⊔ E₀) + d E₁ ≤ d W + d (U ⊔ E₁) := by
      simpa only [hsup_eq, W] using Submodule.IsArakelovDegree.supermodular (d := d) (U ⊔ E₀) E₁
    have hrk_nat := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ E₀) E₁
    rw [hsup_eq] at hrk_nat
    have hrk : (Module.finrank K (U ⊔ E₁ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊔ E₀ : Submodule K V) : ℝ) =
        (Module.finrank K E₁ : ℝ) - (Module.finrank K W : ℝ) := by
      have hcast : (Module.finrank K (U ⊔ E₁ : Submodule K V) : ℝ) +
          (Module.finrank K W : ℝ) =
          (Module.finrank K (U ⊔ E₀ : Submodule K V) : ℝ) + (Module.finrank K E₁ : ℝ) := by
        exact_mod_cast hrk_nat
      linarith
    have hE0W : E₀ ≤ W := le_inf le_sup_right hE01.le
    have hWE1 : W ≤ E₁ := inf_le_right
    rcases eq_or_lt_of_le hWE1 with hEq | hWE1_lt
    · rw [hEq] at hsm hrk
      rw [hrk, sub_self, zero_mul]
      linarith
    · have hslope_ge : F.slope i ≤ Submodule.quotientArakelovSlope d W E₁ := by
        rcases eq_or_lt_of_le hE0W with hEq0 | hE0W_lt
        · rw [← hEq0, Submodule.HarderNarasimhanFiltration.slope_def]
        · have hss := F.semistable_quotient i
          have hW_ne : W.map E₀.mkQ ≠ ⊥ := by
            rw [ne_eq, Submodule.eq_bot_iff]
            intro hbot
            obtain ⟨x, hxW, hx0⟩ := IsConcreteLE.exists_of_lt hE0W_lt
            have h0 : E₀.mkQ x = 0 := hbot _ (Submodule.mem_map_of_mem hxW)
            exact hx0 ((Submodule.Quotient.mk_eq_zero E₀).mp h0)
          have hW_lt : W.map E₀.mkQ < E₁.map E₀.mkQ := by
            refine lt_of_le_of_ne (Submodule.map_mono hWE1) fun hEqMap ↦ hWE1_lt.ne ?_
            have hcom := congrArg (Submodule.comap E₀.mkQ) hEqMap
            simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hE0W,
              sup_eq_right.mpr hE01.le] using hcom
          have hsee := (Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope.mp hss).2
            (W.map E₀.mkQ) hW_ne hW_lt
          have hlhs : Submodule.arakelovSlope (Submodule.quotientArakelovDegree d E₀)
              (E₁.map E₀.mkQ) = F.slope i := by
            rw [Submodule.arakelovSlope_quotientArakelovDegree_map d hE01,
              Submodule.HarderNarasimhanFiltration.slope_def]
          have hrhs : Submodule.quotientArakelovSlope (Submodule.quotientArakelovDegree d E₀)
              (W.map E₀.mkQ) (E₁.map E₀.mkQ) = Submodule.quotientArakelovSlope d W E₁ := by
            have hfin : ∀ {A : Submodule K V}, E₀ ≤ A →
                (Module.finrank K (A.map E₀.mkQ) : ℝ) =
                  (Module.finrank K A : ℝ) - (Module.finrank K E₀ : ℝ) := by
              intro A hEA
              let f : A →ₗ[K] V ⧸ E₀ := E₀.mkQ.comp A.subtype
              have hker : (LinearMap.ker f).map A.subtype = E₀ := by
                ext x
                simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
                  Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact ⟨by rintro ⟨_, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hEA hx⟩, hx, rfl⟩⟩
              have hrn := LinearMap.finrank_range_add_finrank_ker f
              rw [LinearMap.range_comp, Submodule.range_subtype,
                ← Submodule.finrank_map_subtype_eq A (LinearMap.ker f), hker] at hrn
              exact eq_sub_of_add_eq (by exact_mod_cast hrn)
            rw [Submodule.quotientArakelovSlope_def, Submodule.quotientArakelovSlope_def,
              Submodule.quotientArakelovDegree_map_mkQ d hE01.le,
              Submodule.quotientArakelovDegree_map_mkQ d hE0W, hfin hE01.le, hfin hE0W]
            congr 1 <;> ring
          rwa [hlhs, hrhs] at hsee
      have hmin_le : minimalArakelovSlope d ≤ Submodule.quotientArakelovSlope d W E₁ :=
        (minimalArakelovSlope_le_hnSlope d i).trans hslope_ge
      rw [Submodule.quotientArakelovSlope_def, le_div_iff₀ (finrank_sub_pos_of_lt_bost hWE1_lt)]
        at hmin_le
      rw [hrk]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hstep i
  rw [← Finset.sum_mul,
    sum_fin_succ_sub_castSucc_bost F.length
      (fun j ↦ (Module.finrank K (U ⊔ F.step j : Submodule K V) : ℝ)),
    sum_fin_succ_sub_castSucc_bost F.length (fun j ↦ d (U ⊔ F.step j)),
    F.step_last, sup_top_eq, F.step_zero, sup_bot_eq] at hsum
  rw [Submodule.quotientArakelovSlope_def, le_div_iff₀ (finrank_sub_pos_of_lt_bost hU), mul_comm]
  exact hsum

/-- `minimalArakelovSlope d ≤ Submodule.arakelovSlope d ⊤` on every nontrivial bundle. -/
theorem minimalArakelovSlope_le_arakelovSlope_top (d : Submodule K V → ℝ)
    [Submodule.IsArakelovDegree d] [Nontrivial V] :
    minimalArakelovSlope d ≤ Submodule.arakelovSlope d ⊤ := by
  have h := minimalArakelovSlope_le_quotientArakelovSlope d (bot_lt_top : (⊥ : Submodule K V) < ⊤)
  rwa [Submodule.quotientArakelovSlope_bot_left] at h

/-- On a slope-semistable bundle `⊤`, `minimalArakelovSlope d = Submodule.arakelovSlope d ⊤`. -/
theorem minimalArakelovSlope_eq_of_isSlopeSemistable (d : Submodule K V → ℝ)
    [Submodule.IsArakelovDegree d] [Nontrivial V] (hss : Submodule.IsSlopeSemistable d ⊤) :
    minimalArakelovSlope d = Submodule.arakelovSlope d ⊤ := by
  refine le_antisymm (minimalArakelovSlope_le_arakelovSlope_top d) ?_
  set F := Submodule.harderNarasimhanFiltration d
  set lastIdx : Fin F.length := ⟨F.length - 1, Nat.sub_lt F.length_pos Nat.one_pos⟩
  have hlast_succ : F.step lastIdx.succ = ⊤ := by
    have hidx : lastIdx.succ = Fin.last F.length := by
      ext
      change F.length - 1 + 1 = F.length
      have hpos := F.length_pos
      omega
    rw [hidx, F.step_last]
  have hlt : F.step lastIdx.castSucc < ⊤ := hlast_succ ▸ F.strictMono lastIdx.castSucc_lt_succ
  rw [minimalArakelovSlope, Submodule.HarderNarasimhanFiltration.slope_def, hlast_succ]
  by_cases hbot : F.step lastIdx.castSucc = ⊥
  · rw [hbot, Submodule.quotientArakelovSlope_bot_left]
  · exact (Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope.mp hss).2
      (F.step lastIdx.castSucc) hbot hlt

end MinimalHarderNarasimhanSlope

/-! ### Section 2: Bost's Non-Endomorphic Single-Morphism Slope Inequality -/

section BostSingleMorphism

variable {K V_E V_F : Type*} [DivisionRing K] [AddCommGroup V_E] [Module K V_E]
  [FiniteDimensional K V_E] [AddCommGroup V_F] [Module K V_F] [FiniteDimensional K V_F]

/-- **Bost's Non-Endomorphic Operator Height Condition** (Bost 1996 §4.1; Bost 2001 Prop. 4.1):
a `K`-linear morphism `Φ : V_E →ₗ[K] V_F` between two Hermitian Arakelov bundles `(V_E, d_E)` and
`(V_F, d_F)` has adelic operator height bounded by `h_Φ : ℝ` if for every submodule `U ≤ V_E`
strictly containing `ker Φ`,
`d_E U - d_E (ker Φ) ≤ d_F (U.map Φ) + h_Φ * finrank K (U.map Φ)`. -/
@[expose]
def IsOperatorHeightBound (d_E : Submodule K V_E → ℝ) (d_F : Submodule K V_F → ℝ)
    (Φ : V_E →ₗ[K] V_F) (h_Φ : ℝ) : Prop :=
  ∀ U : Submodule K V_E, LinearMap.ker Φ < U →
    d_E U - d_E (LinearMap.ker Φ) ≤ d_F (U.map Φ) + h_Φ * (Module.finrank K (U.map Φ) : ℝ)

omit [FiniteDimensional K V_F] in
private lemma finrank_map_eq_sub_ker (Φ : V_E →ₗ[K] V_F) {U : Submodule K V_E}
    (hker : LinearMap.ker Φ ≤ U) :
    (Module.finrank K (U.map Φ) : ℝ) =
      (Module.finrank K U : ℝ) - (Module.finrank K (LinearMap.ker Φ) : ℝ) := by
  let f : U →ₗ[K] V_F := Φ.comp U.subtype
  have hker_map : (LinearMap.ker f).map U.subtype = LinearMap.ker Φ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact ⟨by rintro ⟨_, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hker hx⟩, hx, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker f), hker_map] at hrn
  exact eq_sub_of_add_eq (by exact_mod_cast hrn)

omit [FiniteDimensional K V_E] [FiniteDimensional K V_F] in
private lemma map_ne_bot_of_ker_lt (Φ : V_E →ₗ[K] V_F) {U : Submodule K V_E}
    (hker : LinearMap.ker Φ < U) : U.map Φ ≠ ⊥ := by
  rw [ne_eq, Submodule.eq_bot_iff]
  intro hbot
  obtain ⟨x, hxU, hxker⟩ := IsConcreteLE.exists_of_lt hker
  exact hxker (hbot (Φ x) (Submodule.mem_map_of_mem hxU))

/-- Slope reformulation of `IsOperatorHeightBound`: `quotientArakelovSlope d_E (ker Φ) U ≤
arakelovSlope d_F (U.map Φ) + h_Φ` for every `U > ker Φ`. -/
theorem isOperatorHeightBound_iff_slope {d_E : Submodule K V_E → ℝ} {d_F : Submodule K V_F → ℝ}
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} :
    IsOperatorHeightBound d_E d_F Φ h_Φ ↔
      ∀ U : Submodule K V_E, LinearMap.ker Φ < U →
        Submodule.quotientArakelovSlope d_E (LinearMap.ker Φ) U ≤
          Submodule.arakelovSlope d_F (U.map Φ) + h_Φ := by
  refine forall₂_congr fun U hker ↦ ?_
  have hrk := finrank_map_eq_sub_ker Φ hker.le
  have hpos : (0 : ℝ) < (Module.finrank K (U.map Φ) : ℝ) :=
    finrank_pos_of_ne_bot_bost (map_ne_bot_of_ker_lt Φ hker)
  rw [Submodule.quotientArakelovSlope_def, Submodule.arakelovSlope_def, ← hrk,
    div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']

/-- **Bost's Quotient Slope Inequality**: for any nonzero morphism `Φ : V_E →ₗ[K] V_F` satisfying
`IsOperatorHeightBound d_E d_F Φ h_Φ`,
`quotientArakelovSlope d_E (ker Φ) ⊤ ≤ maximalArakelovSlope d_F (range Φ) + h_Φ ≤
maximalArakelovSlope d_F ⊤ + h_Φ`. -/
theorem bost_quotientSlope_le_maxSlope_add_height {d_E : Submodule K V_E → ℝ}
    {d_F : Submodule K V_F → ℝ} [Submodule.IsArakelovDegree d_F]
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ) (hne : Φ ≠ 0) :
    Submodule.quotientArakelovSlope d_E (LinearMap.ker Φ) ⊤ ≤
        Submodule.maximalArakelovSlope d_F (LinearMap.range Φ) + h_Φ ∧
      Submodule.quotientArakelovSlope d_E (LinearMap.ker Φ) ⊤ ≤
        Submodule.maximalArakelovSlope d_F ⊤ + h_Φ := by
  have hker_lt : LinearMap.ker Φ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hne <|
    LinearMap.ext fun x ↦ by
      have hx : x ∈ LinearMap.ker Φ := htop ▸ Submodule.mem_top
      exact hx
  have h1 := (isOperatorHeightBound_iff_slope.mp hΦ) ⊤ hker_lt
  rw [Submodule.map_top] at h1
  have hr_ne : LinearMap.range Φ ≠ ⊥ := by
    rw [← Submodule.map_top]
    exact map_ne_bot_of_ker_lt Φ hker_lt
  have h2 := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d_F) hr_ne le_rfl
  have h3 := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d_F) hr_ne le_top
  exact ⟨by linarith, by linarith⟩

/-- **Bost's Fundamental Non-Endomorphic Slope Inequality**: for any nonzero `K`-linear morphism
`Φ : V_E →ₗ[K] V_F` between Hermitian Arakelov bundles `(V_E, d_E)` and `(V_F, d_F)` with operator
height bound `h_Φ`, `minimalArakelovSlope d_E ≤ maximalArakelovSlope d_F ⊤ + h_Φ`. -/
theorem bost_minSlope_le_maxSlope_add_height [Nontrivial V_E]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    {d_F : Submodule K V_F → ℝ} [Submodule.IsArakelovDegree d_F]
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ) (hne : Φ ≠ 0) :
    minimalArakelovSlope d_E ≤ Submodule.maximalArakelovSlope d_F ⊤ + h_Φ := by
  have hker_lt : LinearMap.ker Φ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hne <|
    LinearMap.ext fun x ↦ by
      have hx : x ∈ LinearMap.ker Φ := htop ▸ Submodule.mem_top
      exact hx
  exact (minimalArakelovSlope_le_quotientArakelovSlope d_E hker_lt).trans
    (bost_quotientSlope_le_maxSlope_add_height hΦ hne).2

/-- **Bost's Vanishing Theorem for Morphisms**: if `maximalArakelovSlope d_F ⊤ + h_Φ <
minimalArakelovSlope d_E`, then every morphism `Φ : V_E →ₗ[K] V_F` with operator height `≤ h_Φ`
vanishes identically (`Φ = 0`). -/
theorem bost_eq_zero_of_maxSlope_add_height_lt_minSlope [Nontrivial V_E]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    {d_F : Submodule K V_F → ℝ} [Submodule.IsArakelovDegree d_F]
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ)
    (hlt : Submodule.maximalArakelovSlope d_F ⊤ + h_Φ < minimalArakelovSlope d_E) :
    Φ = 0 := by
  by_contra hne
  exact hlt.not_ge (bost_minSlope_le_maxSlope_add_height hΦ hne)

/-- **Bost's Injective Slope-Drop Inequality (Explicit Hodge-to-Jet Difference `μ(𝓕) - μ(𝓔)`)**:
for any injective `K`-linear morphism `Φ : V_E →ₗ[K] V_F` with operator height `≤ h_Φ` on a
nontrivial bundle `(V_E, d_E)`:
1. `arakelovSlope d_E ⊤ ≤ maximalArakelovSlope d_F ⊤ + h_Φ`,
2. `maximalArakelovSlope d_E ⊤ ≤ maximalArakelovSlope d_F ⊤ + h_Φ`,
3. if `𝓕` is slope-semistable, `0 ≤ (arakelovSlope d_F ⊤ - arakelovSlope d_E ⊤) + h_Φ`. -/
theorem bost_injective_slope_drop_bound [Nontrivial V_E]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    {d_F : Submodule K V_F → ℝ} [Submodule.IsArakelovDegree d_F]
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ)
    (hinj : Function.Injective Φ) :
    Submodule.arakelovSlope d_E ⊤ ≤ Submodule.maximalArakelovSlope d_F ⊤ + h_Φ ∧
      Submodule.maximalArakelovSlope d_E ⊤ ≤ Submodule.maximalArakelovSlope d_F ⊤ + h_Φ ∧
      (Submodule.IsSlopeSemistable d_F ⊤ →
        0 ≤ (Submodule.arakelovSlope d_F ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ) := by
  have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hslope_U : ∀ U : Submodule K V_E, U ≠ ⊥ →
      Submodule.arakelovSlope d_E U ≤ Submodule.maximalArakelovSlope d_F ⊤ + h_Φ := by
    intro U hU
    have hlt : LinearMap.ker Φ < U := hker ▸ bot_lt_iff_ne_bot.mpr hU
    have h1 := (isOperatorHeightBound_iff_slope.mp hΦ) U hlt
    rw [hker, Submodule.quotientArakelovSlope_bot_left] at h1
    have h2 := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d_F)
      (map_ne_bot_of_ker_lt Φ hlt) le_top
    linarith
  have htop := hslope_U ⊤ top_ne_bot
  obtain ⟨U₀, hU₀_ne, _, hU₀_eq⟩ :=
    Submodule.exists_arakelovSlope_eq_maximalArakelovSlope (d := d_E)
      (top_ne_bot : (⊤ : Submodule K V_E) ≠ ⊥)
  have hmax : Submodule.maximalArakelovSlope d_E ⊤ ≤ Submodule.maximalArakelovSlope d_F ⊤ + h_Φ :=
    hU₀_eq ▸ hslope_U U₀ hU₀_ne
  refine ⟨htop, hmax, fun hss ↦ ?_⟩
  have htop_F : (⊤ : Submodule K V_F) ≠ ⊥ := (Submodule.isSlopeSemistable_iff.mp hss).1
  have hF_eq := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq htop_F).mp hss
  linarith

/-- **Contrapositive Kernel Existence from Slope Drop**: if `𝓕` is slope-semistable and
`(μ(𝓕) - μ(𝓔)) + h_Φ < 0` (the slope drop `μ(𝓔) - μ(𝓕)` strictly exceeds the operator height
`h_Φ`), then `Φ` has a nontrivial kernel (`∃ s : V_E, s ≠ 0 ∧ Φ s = 0`). -/
theorem bost_ker_ne_bot_of_slope_drop_exceeds_height [Nontrivial V_E]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    {d_F : Submodule K V_F → ℝ} [Submodule.IsArakelovDegree d_F]
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ)
    (hss : Submodule.IsSlopeSemistable d_F ⊤)
    (hdrop : (Submodule.arakelovSlope d_F ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ < 0) :
    ∃ s : V_E, s ≠ 0 ∧ Φ s = 0 := by
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦
    hdrop.not_ge ((bost_injective_slope_drop_bound hΦ hinj).2.2 hss)
  rw [← LinearMap.ker_eq_bot] at hnot_inj
  obtain ⟨s, hs_ker, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_inj
  exact ⟨s, hs_ne, hs_ker⟩

omit [FiniteDimensional K V_F] in
/-- **Pinned Line-Bundle Twist Transformation Law**: twisting `𝓔` by a pinned line bundle
`𝒪_K(θ_E)` and `𝓕` by `𝒪_K(θ_F)` shifts `IsOperatorHeightBound` rigidly by `θ_E - θ_F`
(with ZERO unconstrained existential shift). -/
theorem bost_operatorHeight_twistByLine {d_E : Submodule K V_E → ℝ} {d_F : Submodule K V_F → ℝ}
    {Φ : V_E →ₗ[K] V_F} {h_Φ : ℝ} (hΦ : IsOperatorHeightBound d_E d_F Φ h_Φ) (θ_E θ_F : ℝ) :
    IsOperatorHeightBound (adelicShiftDegree d_E θ_E) (adelicShiftDegree d_F θ_F) Φ
      (h_Φ + (θ_E - θ_F)) := by
  intro U hker
  have hrk := finrank_map_eq_sub_ker Φ hker.le
  have h1 := hΦ U hker
  simp only [shiftDegree_apply]
  have hdiff : θ_E * (Module.finrank K U : ℝ) - θ_E * (Module.finrank K (LinearMap.ker Φ) : ℝ) =
      θ_E * (Module.finrank K (U.map Φ) : ℝ) := by
    rw [hrk]
    ring
  linarith

end BostSingleMorphism

/-! ### Section 3: Bost's Non-Endomorphic Multi-Step Filtered Evaluation Slope Inequality -/

section BostFilteredEvaluation

variable {K V_E : Type*} [DivisionRing K] [AddCommGroup V_E] [Module K V_E]
  [FiniteDimensional K V_E]

/-- **Bost's Non-Endomorphic Multi-Step Filtered Evaluation Degree Inequality**:
given a family of linear evaluation morphisms `Φ i : V_E →ₗ[K] V_F i` (`i < T`) into distinct
target Hermitian Arakelov bundles `(V_F i, d_F i)` cutting out `F := ofJetMaps T Φ`, if each
graded map `Φ i` restricted to `F.step i` has operator height `≤ h_Φ i`, then for every submodule
`W ≤ V_E`, `d_E W - d_E (W ⊓ F.step T)` is bounded by the graded sum
`∑ i < T, infGradedRank W i * (maximalArakelovSlope (d_F i) ⊤ + h_Φ i)`. -/
theorem bost_nonendomorphic_filtered_deg_bound {T : ℕ} {V_F : ℕ → Type*}
    [∀ i, AddCommGroup (V_F i)] [∀ i, Module K (V_F i)] [∀ i, FiniteDimensional K (V_F i)]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    (d_F : ∀ i, Submodule K (V_F i) → ℝ) [∀ i, Submodule.IsArakelovDegree (d_F i)]
    (Φ : ∀ i, V_E →ₗ[K] V_F i) (h_Φ : ℕ → ℝ)
    (hstep : ∀ i < T, ∀ U : Submodule K V_E,
      (DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1) < U →
      U ≤ (DecreasingJetFiltration.ofJetMaps Φ T).step i →
      d_E U - d_E ((DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1)) ≤
        d_F i (U.map (Φ i)) + h_Φ i * (Module.finrank K (U.map (Φ i)) : ℝ))
    (W : Submodule K V_E) :
    let F := DecreasingJetFiltration.ofJetMaps Φ T
    d_E W - d_E (W ⊓ F.step T) ≤
      ∑ i ∈ Finset.range T,
        (F.infGradedRank W i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) := by
  dsimp only
  set F := DecreasingJetFiltration.ofJetMaps Φ T
  refine deg_sub_deg_inf_le_sum_infGradedRank F W
    (fun i ↦ Submodule.maximalArakelovSlope (d_F i) ⊤) h_Φ fun i hi U hlt hle ↦ ?_
  have hker_eq : LinearMap.ker ((Φ i).comp U.subtype) =
      (F.step (i + 1)).comap U.subtype := by
    ext ⟨x, hxU⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_comap, F, DecreasingJetFiltration.mem_ofJetMaps_step_iff]
    constructor
    · intro h0 k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
      · exact (DecreasingJetFiltration.mem_ofJetMaps_step_iff Φ T i x).mp (hle hxU) k hlt_k
      · exact h0
    · intro hall
      exact hall i (Nat.lt_succ_self i)
  have hker_map : (LinearMap.ker ((Φ i).comp U.subtype)).map U.subtype = F.step (i + 1) := by
    rw [hker_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hlt.le]
  have hrk : (Module.finrank K (U.map (Φ i)) : ℝ) =
      (Module.finrank K U : ℝ) - (Module.finrank K (F.step (i + 1)) : ℝ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((Φ i).comp U.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype,
      ← Submodule.finrank_map_subtype_eq U (LinearMap.ker ((Φ i).comp U.subtype)),
      hker_map] at hrn
    exact eq_sub_of_add_eq (by exact_mod_cast hrn)
  have hpos : (0 : ℝ) < (Module.finrank K (U.map (Φ i)) : ℝ) := by
    rw [hrk]
    exact finrank_sub_pos_of_lt_bost hlt
  have hmap_ne : U.map (Φ i) ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    have hnat : 0 < Module.finrank K (U.map (Φ i)) := by exact_mod_cast hpos
    omega
  have hdeg := hstep i hi U hlt hle
  have hmax_le := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d_F i) hmap_ne le_top
  rw [Submodule.arakelovSlope_def, div_le_iff₀ hpos] at hmax_le
  rw [Submodule.quotientArakelovSlope_def, ← hrk, div_le_iff₀ hpos]
  linarith

/-- **Bost's Exhausting Non-Endomorphic Filtered Slope Inequality** (including the explicit
semistable Hodge-to-jet slope difference form `0 ≤ (1 / r) ∑ r_i * ((μ(𝓕_i) - μ(𝓔)) + h_Φ i)`). -/
theorem bost_nonendomorphic_filtered_slope_diff_semistable [Nontrivial V_E] {T : ℕ}
    {V_F : ℕ → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module K (V_F i)]
    [∀ i, FiniteDimensional K (V_F i)]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    (d_F : ∀ i, Submodule K (V_F i) → ℝ) [∀ i, Submodule.IsArakelovDegree (d_F i)]
    (Φ : ∀ i, V_E →ₗ[K] V_F i) (h_Φ : ℕ → ℝ)
    (hExh : (DecreasingJetFiltration.ofJetMaps Φ T).IsExhausting)
    (hstep : ∀ i < T, ∀ U : Submodule K V_E,
      (DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1) < U →
      U ≤ (DecreasingJetFiltration.ofJetMaps Φ T).step i →
      d_E U - d_E ((DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1)) ≤
        d_F i (U.map (Φ i)) + h_Φ i * (Module.finrank K (U.map (Φ i)) : ℝ)) :
    let F := DecreasingJetFiltration.ofJetMaps Φ T
    Submodule.arakelovSlope d_E ⊤ ≤
        (1 / (Module.finrank K V_E : ℝ)) *
          ∑ i ∈ Finset.range T,
            (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) ∧
      ((∀ i < T, Submodule.IsSlopeSemistable (d_F i) ⊤) →
        0 ≤ (1 / (Module.finrank K V_E : ℝ)) *
          ∑ i ∈ Finset.range T,
            (F.gradedRank i : ℝ) *
              ((Submodule.arakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i)) := by
  dsimp only
  set F := DecreasingJetFiltration.ofJetMaps Φ T
  have hdeg := bost_nonendomorphic_filtered_deg_bound d_F Φ h_Φ hstep ⊤
  dsimp only at hdeg
  rw [top_inf_eq, hExh, Submodule.IsArakelovDegree.map_bot (d := d_E), sub_zero] at hdeg
  simp_rw [(DecreasingJetFiltration.ofJetMaps Φ T).infGradedRank_top] at hdeg
  have hr_pos : (0 : ℝ) < (Module.finrank K V_E : ℝ) := by
    rw [← finrank_top (R := K) (M := V_E)]
    exact finrank_pos_of_ne_bot_bost top_ne_bot
  have hslope : Submodule.arakelovSlope d_E ⊤ ≤
      (1 / (Module.finrank K V_E : ℝ)) *
        ∑ i ∈ Finset.range T,
          (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) := by
    rw [Submodule.arakelovSlope_def, finrank_top, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hdeg hr_pos.le
  refine ⟨hslope, fun hss ↦ ?_⟩
  have hsum_rk : ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) = (Module.finrank K V_E : ℝ) := by
    exact_mod_cast hExh.sum_gradedRank_eq_finrank
  have hsum_eq :
      ∑ i ∈ Finset.range T,
          (F.gradedRank i : ℝ) *
            ((Submodule.arakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i) =
        (∑ i ∈ Finset.range T,
            (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i)) -
          (Module.finrank K V_E : ℝ) * Submodule.arakelovSlope d_E ⊤ := by
    have h1 : ∀ i ∈ Finset.range T,
        (F.gradedRank i : ℝ) *
            ((Submodule.arakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i) =
          (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) -
            (F.gradedRank i : ℝ) * Submodule.arakelovSlope d_E ⊤ := by
      intro i hi
      have hss_i := hss i (Finset.mem_range.mp hi)
      have htop_i : (⊤ : Submodule K (V_F i)) ≠ ⊥ := (Submodule.isSlopeSemistable_iff.mp hss_i).1
      rw [(Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq htop_i).mp hss_i]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_rk]
  rw [hsum_eq, mul_sub, one_div, inv_mul_cancel_left₀ hr_pos.ne']
  rw [one_div] at hslope
  linarith

/-- **Contrapositive Multi-Step Vanishing-Section Theorem**: if the weighted graded Hodge-to-jet
slope drop strictly exceeds `0` (i.e., `∑ i < T, r_i * ((μ_max(𝓕_i) - μ(𝓔)) + h_Φ i) < 0`), then
there exists a nonzero global section `s : V_E` annihilated by every evaluation morphism `Φ i`
(`i < T`). -/
theorem bost_nonendomorphic_exists_nonzero_kernel_of_slope_drop [Nontrivial V_E] {T : ℕ}
    {V_F : ℕ → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module K (V_F i)]
    [∀ i, FiniteDimensional K (V_F i)]
    {d_E : Submodule K V_E → ℝ} [Submodule.IsArakelovDegree d_E]
    (d_F : ∀ i, Submodule K (V_F i) → ℝ) [∀ i, Submodule.IsArakelovDegree (d_F i)]
    (Φ : ∀ i, V_E →ₗ[K] V_F i) (h_Φ : ℕ → ℝ)
    (hstep : ∀ i < T, ∀ U : Submodule K V_E,
      (DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1) < U →
      U ≤ (DecreasingJetFiltration.ofJetMaps Φ T).step i →
      d_E U - d_E ((DecreasingJetFiltration.ofJetMaps Φ T).step (i + 1)) ≤
        d_F i (U.map (Φ i)) + h_Φ i * (Module.finrank K (U.map (Φ i)) : ℝ))
    (hdrop :
      ∑ i ∈ Finset.range T,
        ((DecreasingJetFiltration.ofJetMaps Φ T).gradedRank i : ℝ) *
          ((Submodule.maximalArakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i) <
        0) :
    ∃ s : V_E, s ≠ 0 ∧ ∀ i < T, Φ i s = 0 := by
  set F := DecreasingJetFiltration.ofJetMaps Φ T
  have hnot_exh : ¬ F.IsExhausting := by
    intro hExh
    have hslope := (bost_nonendomorphic_filtered_slope_diff_semistable d_F Φ h_Φ hExh hstep).1
    have hr_pos : (0 : ℝ) < (Module.finrank K V_E : ℝ) := by
      rw [← finrank_top (R := K) (M := V_E)]
      exact finrank_pos_of_ne_bot_bost top_ne_bot
    have hsum_rk : ∑ i ∈ Finset.range T, (F.gradedRank i : ℝ) = (Module.finrank K V_E : ℝ) := by
      exact_mod_cast hExh.sum_gradedRank_eq_finrank
    have hmul : (Module.finrank K V_E : ℝ) * Submodule.arakelovSlope d_E ⊤ ≤
        ∑ i ∈ Finset.range T,
          (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hr_pos, mul_comm] at hslope
      exact hslope
    have hrew :
        ∑ i ∈ Finset.range T,
          (F.gradedRank i : ℝ) *
            ((Submodule.maximalArakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i) =
          (∑ i ∈ Finset.range T,
            (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i)) -
          (Module.finrank K V_E : ℝ) * Submodule.arakelovSlope d_E ⊤ := by
      have h1 : ∀ i ∈ Finset.range T,
          (F.gradedRank i : ℝ) *
            ((Submodule.maximalArakelovSlope (d_F i) ⊤ - Submodule.arakelovSlope d_E ⊤) + h_Φ i) =
          (F.gradedRank i : ℝ) * (Submodule.maximalArakelovSlope (d_F i) ⊤ + h_Φ i) -
            (F.gradedRank i : ℝ) * Submodule.arakelovSlope d_E ⊤ := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_rk]
    rw [hrew] at hdrop
    linarith
  obtain ⟨s, hs_mem, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_exh
  exact ⟨s, hs_ne, (DecreasingJetFiltration.mem_ofJetMaps_step_iff Φ T T s).mp hs_mem⟩

end BostFilteredEvaluation

/-! ### Section 4: Concrete `GL_r(𝔸_K)` Operator Height Verification and Drop-One Counterexamples -/

section CoordExtendMap

/-- Coordinate zero-extension linear map `(ι_E → K) →ₗ[K] (ι_F → K)` along an order embedding
`σ : ι_E ↪o ι_F`. -/
@[expose]
def coordExtendLinearMap (K : Type*) [Semiring K] {ι_E ι_F : Type*} [LE ι_E] [LE ι_F]
    (σ : ι_E ↪o ι_F) : (ι_E → K) →ₗ[K] (ι_F → K) where
  toFun x := Function.extend σ x 0
  map_add' x y := by
    ext j
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [σ.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hj]
  map_smul' c x := by
    ext j
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [σ.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hj]

/-- Evaluation of `coordExtendLinearMap K σ x` on `σ i` recovers `x i`. -/
@[simp]
theorem coordExtendLinearMap_apply_self {K : Type*} [Semiring K] {ι_E ι_F : Type*}
    [LE ι_E] [LE ι_F] (σ : ι_E ↪o ι_F) (x : ι_E → K) (i : ι_E) :
    coordExtendLinearMap K σ x (σ i) = x i :=
  σ.injective.extend_apply x 0 i

/-- Evaluation of `coordExtendLinearMap K σ x` outside `Set.range σ` is `0`. -/
theorem coordExtendLinearMap_apply_not_mem {K : Type*} [Semiring K] {ι_E ι_F : Type*}
    [LE ι_E] [LE ι_F] (σ : ι_E ↪o ι_F) (x : ι_E → K) {j : ι_F}
    (hj : j ∉ Set.range σ) :
    coordExtendLinearMap K σ x j = 0 :=
  Function.extend_apply' x (0 : ι_F → K) j hj

/-- `coordExtendLinearMap K σ` is injective. -/
theorem coordExtendLinearMap_injective {K : Type*} [Semiring K] {ι_E ι_F : Type*}
    [LE ι_E] [LE ι_F] (σ : ι_E ↪o ι_F) :
    Function.Injective (coordExtendLinearMap K σ) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy (σ i)
  simpa only [coordExtendLinearMap_apply_self] using hi

end CoordExtendMap

section PluckerCoordExtend

variable {K ι_E ι_F : Type*} [LinearOrder ι_E] [LinearOrder ι_F]

private lemma plucker_coordExtend_map_eq {R : Type*} [CommRing R] {p : ℕ} (σ : ι_E ↪o ι_F)
    (x : Fin p → ι_E → R) (s : Set.powersetCard ι_E p) :
    let sF : Set.powersetCard ι_F p :=
      ⟨s.1.image σ, (s.1.card_image_of_injective σ.injective).trans s.2⟩
    TauCeti.plucker (fun k ↦ coordExtendLinearMap R σ (x k)) sF = TauCeti.plucker x s := by
  dsimp only
  rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
  congr 1
  ext k l
  simp only [Matrix.of_apply]
  have heq : Set.powersetCard.ofFinEmbEquiv.symm
      (⟨s.1.image σ, (s.1.card_image_of_injective σ.injective).trans s.2⟩ :
        Set.powersetCard ι_F p) =
      (Set.powersetCard.ofFinEmbEquiv.symm s).trans σ := by
    apply Set.powersetCard.ofFinEmbEquiv.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    ext j
    rw [Finset.mem_image]
    change (∃ a ∈ s.1, σ a = j) ↔
      j ∈ Set.powersetCard.ofFinEmb p ι_F
        ((Set.powersetCard.ofFinEmbEquiv.symm s).trans σ).toEmbedding
    rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨m, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr ha
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨Set.powersetCard.ofFinEmbEquiv.symm s m,
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨m, rfl⟩, rfl⟩
  rw [heq, RelEmbedding.trans_apply, coordExtendLinearMap_apply_self]

private lemma plucker_coordExtend_eq_zero_of_not_subset {R : Type*} [CommRing R] {p : ℕ}
    (σ : ι_E ↪o ι_F) (x : Fin p → ι_E → R) (t : Set.powersetCard ι_F p)
    (ht : ∃ j ∈ t.1, j ∉ Set.range σ) :
    TauCeti.plucker (fun k ↦ coordExtendLinearMap R σ (x k)) t = 0 := by
  rw [TauCeti.plucker_apply]
  obtain ⟨j, hjt, hj_not⟩ := ht
  obtain ⟨l₀, hl₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t j).mpr hjt
  refine Matrix.det_eq_zero_of_column_eq_zero l₀ fun k ↦ ?_
  simp only [Matrix.of_apply, hl₀]
  exact coordExtendLinearMap_apply_not_mem σ (x k) hj_not

private lemma arakelovMulHeight_plucker_coordExtend [Field K] [NumberField K]
    [Finite ι_E] [Finite ι_F] {p : ℕ} (σ : ι_E ↪o ι_F)
    (x : Fin p → ι_E → K) (hx : LinearIndependent K x) :
    TauCeti.arakelovMulHeight (TauCeti.plucker (fun k ↦ coordExtendLinearMap K σ (x k))) =
      TauCeti.arakelovMulHeight (TauCeti.plucker x) := by
  let _ : Fintype ι_E := Fintype.ofFinite ι_E
  let _ : Fintype ι_F := Fintype.ofFinite ι_F
  have hxF : LinearIndependent K (fun k ↦ coordExtendLinearMap K σ (x k)) :=
    hx.map' (coordExtendLinearMap K σ) (LinearMap.ker_eq_bot.mpr (coordExtendLinearMap_injective σ))
  have hpE : TauCeti.plucker x ≠ 0 := (TauCeti.plucker_ne_zero_iff x).mpr hx
  have hpF : TauCeti.plucker (fun k ↦ coordExtendLinearMap K σ (x k)) ≠ 0 :=
    (TauCeti.plucker_ne_zero_iff _).mpr hxF
  let mapEmb : Set.powersetCard ι_E p ↪ Set.powersetCard ι_F p :=
    { toFun := fun s ↦ ⟨s.1.image σ, (s.1.card_image_of_injective σ.injective).trans s.2⟩
      inj' := fun s₁ s₂ hEq ↦ Subtype.ext (Finset.image_injective σ.injective
        (congrArg Subtype.val hEq)) }
  have hval_emb : ∀ s : Set.powersetCard ι_E p,
      TauCeti.plucker (fun k ↦ coordExtendLinearMap K σ (x k)) (mapEmb s) =
        TauCeti.plucker x s :=
    fun s ↦ plucker_coordExtend_map_eq σ x s
  have hval_zero : ∀ t : Set.powersetCard ι_F p, t ∉ Set.range mapEmb →
      TauCeti.plucker (fun k ↦ coordExtendLinearMap K σ (x k)) t = 0 := by
    intro t ht_not
    refine plucker_coordExtend_eq_zero_of_not_subset σ x t ?_
    by_contra hsub
    push Not at hsub
    choose g hg using hsub
    let sFin : Finset ι_E := t.1.attach.image fun a ↦ g a.1 a.2
    have himg : sFin.image σ = t.1 := by
      ext j
      simp only [sFin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        rwa [hg a ha]
      · intro hj
        exact ⟨g j hj, ⟨j, hj, rfl⟩, hg j hj⟩
    have hcard : sFin.card = p := by
      have h1 := sFin.card_image_of_injective σ.injective
      rw [himg, t.2] at h1
      exact h1.symm
    exact ht_not ⟨⟨sFin, hcard⟩, Subtype.ext himg⟩
  rw [TauCeti.arakelovMulHeight_eq hpF, TauCeti.arakelovMulHeight_eq hpE]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Subsingleton.elim (Fintype.ofFinite (Set.powersetCard ι_F p))
        (Set.powersetCard.instFintypeElemFinset ι_F p),
      Subsingleton.elim (Fintype.ofFinite (Set.powersetCard ι_E p))
        (Set.powersetCard.instFintypeElemFinset ι_E p)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map mapEmb)) fun t _ ht ↦ by
      have hnot : t ∉ Set.range mapEmb := by
        rintro ⟨s, rfl⟩
        exact ht (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      rw [hval_zero t hnot, map_zero, norm_zero, zero_pow (by norm_num)]]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hval_emb s]
  · refine finprod_congr fun v ↦ ?_
    have hneE : Nonempty (Set.powersetCard ι_E p) := by
      obtain ⟨s, _⟩ := Function.ne_iff.mp hpE
      exact ⟨s⟩
    have hneF : Nonempty (Set.powersetCard ι_F p) := ⟨mapEmb (Classical.arbitrary _)⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun t ↦ ?_
      by_cases ht : t ∈ Set.range mapEmb
      · obtain ⟨s, rfl⟩ := ht
        rw [hval_emb s]
        exact Finite.le_ciSup_of_le s le_rfl
      · rw [hval_zero t ht, map_zero]
        exact Real.iSup_nonneg_of_nonnegHomClass _ _
    · refine ciSup_le fun s ↦ ?_
      rw [← hval_emb s]
      exact Finite.le_ciSup_of_le (mapEmb s) le_rfl

private lemma map_refl_eq_self {K ι : Type*} [Field K] (W : Submodule K (ι → K)) :
    W.map (LinearEquiv.refl K (ι → K)).toLinearMap = W := by
  ext x; simp

/-- **Exact Plücker Height Invariance under Coordinate Zero-Extension**:
`Submodule.adelicTwistDegree (.refl) (U.map (coordExtendLinearMap K σ)) =
Submodule.adelicTwistDegree (.refl) U` for every subspace `U ≤ (ι_E → K)`. -/
theorem adelicTwistDegree_map_coordExtend [Field K] [NumberField K] [Finite ι_E] [Finite ι_F]
    (σ : ι_E ↪o ι_F) (U : Submodule K (ι_E → K)) :
    Submodule.adelicTwistDegree (LinearEquiv.refl K (ι_F → K))
        (U.map (coordExtendLinearMap K σ)) =
      Submodule.adelicTwistDegree (LinearEquiv.refl K (ι_E → K)) U := by
  let b := Module.finBasis K U
  have hspanE : Submodule.span K (Set.range fun k ↦ (b k : ι_E → K)) = U := by
    change Submodule.span K (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hliE : LinearIndependent K (fun k ↦ (b k : ι_E → K)) := b.linearIndependent_coe_basis
  have hspanF : Submodule.span K (Set.range fun k ↦ coordExtendLinearMap K σ (b k : ι_E → K)) =
      U.map (coordExtendLinearMap K σ) := by
    change Submodule.span K (Set.range (coordExtendLinearMap K σ ∘ fun k ↦ (b k : ι_E → K))) = _
    rw [Set.range_comp, ← Submodule.map_span, hspanE]
  have hliF : LinearIndependent K (fun k ↦ coordExtendLinearMap K σ (b k : ι_E → K)) :=
    hliE.map' (coordExtendLinearMap K σ)
      (LinearMap.ker_eq_bot.mpr (coordExtendLinearMap_injective σ))
  have hE_eq : U.relativeSubspaceArakelovLogHeight =
      TauCeti.arakelovLogHeight (TauCeti.plucker fun k ↦ (b k : ι_E → K)) := by
    conv_lhs => rw [← hspanE]
    exact Submodule.relativeSubspaceArakelovLogHeight_span_range hliE
  have hF_eq : (U.map (coordExtendLinearMap K σ)).relativeSubspaceArakelovLogHeight =
      TauCeti.arakelovLogHeight
        (TauCeti.plucker fun k ↦ coordExtendLinearMap K σ (b k : ι_E → K)) := by
    conv_lhs => rw [← hspanF]
    exact Submodule.relativeSubspaceArakelovLogHeight_span_range hliF
  rw [Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def,
    map_refl_eq_self, map_refl_eq_self, hF_eq, hE_eq,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_plucker_coordExtend σ (fun k ↦ (b k : ι_E → K)) hliE]

end PluckerCoordExtend

section ConcreteGlRealizations

variable {K ι_E ι_F Ω : Type*} [Field K] [NumberField K]
  [LinearOrder ι_E] [Fintype ι_E] [LinearOrder ι_F] [Fintype ι_F]

/-- Framed non-endomorphic morphism `(ι_E → K) →ₗ[K] (ι_F → K)` between two
`AdelicGlHermitianBundle`s conjugating `coordExtendLinearMap K σ` by their global `GL_r(K)`
frames. -/
@[expose]
def framedCoordExtendMap (B_E : AdelicGlHermitianBundle K ι_E Ω)
    (B_F : AdelicGlHermitianBundle K ι_F Ω) (σ : ι_E ↪o ι_F) :
    (ι_E → K) →ₗ[K] (ι_F → K) :=
  B_F.globalFrame.symm.toLinearMap.comp
    ((coordExtendLinearMap K σ).comp B_E.globalFrame.toLinearMap)

/-- `framedCoordExtendMap B_E B_F σ` is injective. -/
theorem framedCoordExtendMap_injective (B_E : AdelicGlHermitianBundle K ι_E Ω)
    (B_F : AdelicGlHermitianBundle K ι_F Ω) (σ : ι_E ↪o ι_F) :
    Function.Injective (framedCoordExtendMap B_E B_F σ) :=
  B_F.globalFrame.symm.injective.comp
    ((coordExtendLinearMap_injective σ).comp B_E.globalFrame.injective)

/-- **Concrete `GL_r(𝔸_K)` Operator Height Verification**: for ANY two `AdelicGlHermitianBundle`s
`B_E` (rank `r_E`) and `B_F` (rank `r_F`) over any number field `K` whose local frames intertwine
`framedCoordExtendMap B_E B_F σ` and whose local logarithmic weights satisfy the placewise bound
`B_E.localLogWeight v i ≤ B_F.localLogWeight v (σ i) + c v` (with `c : Ω → ℝ` finitely supported),
`framedCoordExtendMap B_E B_F σ` satisfies `IsOperatorHeightBound B_E.degree B_F.degree` with the
exact **pinned** operator height `(∑ᶠ v, c v) / [K : ℚ] + (B_E.pinnedShift - B_F.pinnedShift)`. -/
theorem isOperatorHeightBound_framedCoordExtendMap
    (B_E : AdelicGlHermitianBundle K ι_E Ω) (B_F : AdelicGlHermitianBundle K ι_F Ω)
    (σ : ι_E ↪o ι_F)
    (hFrame : ∀ (v : Ω) (x : ι_E → K),
      B_F.localFrame v (framedCoordExtendMap B_E B_F σ x) =
        coordExtendLinearMap K σ (B_E.localFrame v x))
    (c : Ω → ℝ) (hc_fin : Function.HasFiniteSupport c)
    (hc : ∀ (v : Ω) (i : ι_E), B_E.localLogWeight v i ≤ B_F.localLogWeight v (σ i) + c v) :
    IsOperatorHeightBound B_E.degree B_F.degree (framedCoordExtendMap B_E B_F σ)
      ((∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ) + (B_E.pinnedShift - B_F.pinnedShift)) := by
  set Φ := framedCoordExtendMap B_E B_F σ
  have hΦ_inj : Function.Injective Φ := framedCoordExtendMap_injective B_E B_F σ
  have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hΦ_inj
  intro U _
  rw [hker, Submodule.IsArakelovDegree.map_bot (d := B_E.degree), sub_zero]
  have htw : Submodule.adelicTwistDegree B_F.globalFrame (U.map Φ) =
      Submodule.adelicTwistDegree B_E.globalFrame U := by
    have hmap : (U.map Φ).map B_F.globalFrame.toLinearMap =
        (U.map B_E.globalFrame.toLinearMap).map (coordExtendLinearMap K σ) := by
      ext y
      simp only [Submodule.mem_map, Φ, framedCoordExtendMap, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨B_E.globalFrame x, ⟨x, hx, rfl⟩, (B_F.globalFrame.apply_symm_apply _).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨B_F.globalFrame.symm (coordExtendLinearMap K σ (B_E.globalFrame x)),
          ⟨x, hx, rfl⟩, B_F.globalFrame.apply_symm_apply _⟩
    have h1 := adelicTwistDegree_map_coordExtend σ (U.map B_E.globalFrame.toLinearMap)
    rw [Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def,
      map_refl_eq_self, map_refl_eq_self] at h1
    rw [Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def, hmap]
    exact h1
  let eU : U ≃ₗ[K] U.map Φ := LinearEquiv.ofInjective (Φ.comp U.subtype)
    (hΦ_inj.comp U.injective_subtype) |>.trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
  have hrk : Module.finrank K (U.map Φ) = Module.finrank K U := eU.symm.finrank_eq
  have hloc_le : ∀ v : Ω,
      TauCeti.localWeight (B_E.localDualForms v) (B_E.localLogWeight v) U ≤
        TauCeti.localWeight (B_F.localDualForms v) (B_F.localLogWeight v) (U.map Φ) +
          (Module.finrank K U : ℝ) * c v := by
    intro v
    obtain ⟨t, ht_mem, ht_eq⟩ := TauCeti.exists_localWeight_eq_sum
      (TauCeti.localWeightBases_nonempty (B_F.span_localDualForms v) (U.map Φ))
      (B_F.localLogWeight v)
    have ht_sub : ∀ j ∈ t, j ∈ Set.range σ := by
      intro j hj
      by_contra hj_not
      have hli := (TauCeti.mem_localWeightBases.mp ht_mem).1
      have hzero : (B_F.localDualForms v j).comp (U.map Φ).subtype = 0 := by
        ext ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hy
        change coordProjForms K ι_F j (B_F.localFrame v (Φ x)) = 0
        rw [hFrame v x]
        exact coordExtendLinearMap_apply_not_mem σ (B_E.localFrame v x) hj_not
      exact hli.ne_zero ⟨j, hj⟩ hzero
    choose g hg using ht_sub
    let s : Finset ι_E := t.attach.image fun a ↦ g a.1 a.2
    have hs_img : s.image σ = t := by
      ext j
      simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        rwa [hg a ha]
      · intro hj
        exact ⟨g j hj, ⟨j, hj, rfl⟩, hg j hj⟩
    have hs_card : s.card = Module.finrank K U := by
      have hc1 := s.card_image_of_injective σ.injective
      rw [hs_img, TauCeti.card_eq_finrank_of_mem_localWeightBases ht_mem, hrk] at hc1
      exact hc1.symm
    have hs_li : LinearIndependent K (fun i : s ↦ (B_E.localDualForms v i).comp U.subtype) := by
      have ht_li := (TauCeti.mem_localWeightBases.mp ht_mem).1
      let eST : s ≃ t :=
        { toFun := fun i ↦ ⟨σ i.1, hs_img ▸ Finset.mem_image_of_mem σ i.2⟩
          invFun := fun j ↦
            ⟨g j.1 j.2, Finset.mem_image.mpr ⟨⟨j.1, j.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          left_inv := fun i ↦ Subtype.ext (σ.injective (hg (σ i.1) _))
          right_inv := fun j ↦ Subtype.ext (hg j.1 j.2) }
      have hcomp_eq : (fun i : s ↦ (B_E.localDualForms v i).comp U.subtype) =
          eU.toLinearMap.dualMap ∘ (fun j : t ↦ (B_F.localDualForms v j).comp (U.map Φ).subtype) ∘
            eST := by
        funext i
        ext ⟨x, hx⟩
        change coordProjForms K ι_E i.1 (B_E.localFrame v x) =
          coordProjForms K ι_F (σ i.1) (B_F.localFrame v (Φ x))
        rw [hFrame v x]
        change (B_E.localFrame v x) i.1 = coordExtendLinearMap K σ (B_E.localFrame v x) (σ i.1)
        rw [coordExtendLinearMap_apply_self]
      rw [hcomp_eq]
      exact (ht_li.comp eST eST.injective).map' eU.toLinearMap.dualMap
        (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective eU.surjective))
    have hs_mem : s ∈ TauCeti.localWeightBases (B_E.localDualForms v) U :=
      TauCeti.mem_localWeightBases_iff_linearIndependent_card.mpr ⟨hs_li, hs_card⟩
    have hsum_le : ∑ i ∈ s, B_E.localLogWeight v i ≤
        ∑ j ∈ t, B_F.localLogWeight v j + (Module.finrank K U : ℝ) * c v := by
      calc ∑ i ∈ s, B_E.localLogWeight v i
          ≤ ∑ i ∈ s, (B_F.localLogWeight v (σ i) + c v) :=
            Finset.sum_le_sum fun i _ ↦ hc v i
        _ = (∑ i ∈ s, B_F.localLogWeight v (σ i)) + ∑ _i ∈ s, c v := Finset.sum_add_distrib
        _ = (∑ j ∈ t, B_F.localLogWeight v j) + (Module.finrank K U : ℝ) * c v := by
            rw [← hs_img, Finset.sum_image (fun a _ b _ h ↦ σ.injective h), Finset.sum_const,
              nsmul_eq_mul, hs_card]
    rw [ht_eq]
    exact (TauCeti.localWeight_le_sum (B_E.localLogWeight v) hs_mem).trans hsum_le
  have hwt_le : TauCeti.weight B_E.localDualForms B_E.localLogWeight U ≤
      TauCeti.weight B_F.localDualForms B_F.localLogWeight (U.map Φ) +
        (Module.finrank K U : ℝ) * (∑ᶠ v, c v) := by
    classical
    let supp : Finset Ω :=
      B_E.finite_weights.toFinset ∪ B_F.finite_weights.toFinset ∪ hc_fin.toFinset
    have hE_sub : Function.support B_E.localLogWeight ⊆ (supp : Set Ω) := fun v hv ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset B_E.finite_weights).mpr hv)))
    have hF_sub : Function.support B_F.localLogWeight ⊆ (supp : Set Ω) := fun v hv ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset B_F.finite_weights).mpr hv)))
    have hc_sub : Function.support c ⊆ (supp : Set Ω) := fun v hv ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hc_fin).mpr hv))
    rw [TauCeti.weight_eq_sum_of_support_subset _ _ _ hE_sub,
      TauCeti.weight_eq_sum_of_support_subset _ _ _ hF_sub,
      finsum_eq_sum_of_support_subset c hc_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ hloc_le v
  have hdK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdiv_le : (Submodule.adelicTwistDegree B_E.globalFrame U +
        TauCeti.weight B_E.localDualForms B_E.localLogWeight U) / (Module.finrank ℚ K : ℝ) ≤
      (Submodule.adelicTwistDegree B_F.globalFrame (U.map Φ) +
        TauCeti.weight B_F.localDualForms B_F.localLogWeight (U.map Φ)) / (Module.finrank ℚ K : ℝ) +
      ((∑ᶠ v, c v) / (Module.finrank ℚ K : ℝ)) * (Module.finrank K U : ℝ) := by
    rw [htw, ← mul_div_right_comm, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hdK_pos.le
  simp only [AdelicGlHermitianBundle.degree, latticeDegree_apply,
    AdelicGlHermitianBundle.toLattice, hrk]
  linarith

/-! #### Compiled Drop-One Sharpness Counterexamples and Non-Degenerate `r ≥ 2` Witnesses -/

/-- Explicit rank-2 Hermitian Arakelov bundle over `Spec ℤ` with constant weight `2` and pinned
shift `1`, having exact nonzero Arakelov slope `μ(𝓔) = 3`. -/
@[expose]
def ratRankTwoBundle : AdelicGlHermitianBundle ℚ (Fin 2) Unit where
  globalFrame := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  localFrame _ := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  localLogWeight _ := ![2, 2]
  finite_weights := Set.toFinite _
  pinnedShift := 1

/-- Explicit rank-3 Hermitian Arakelov bundle over `Spec ℤ` with constant weight `1` and pinned
shift `0`, having exact nonzero Arakelov slope `μ(𝓕) = 1 ≠ 3`. -/
@[expose]
def ratRankThreeBundle : AdelicGlHermitianBundle ℚ (Fin 3) Unit where
  globalFrame := LinearEquiv.refl ℚ (Fin 3 → ℚ)
  localFrame _ := LinearEquiv.refl ℚ (Fin 3 → ℚ)
  localLogWeight _ := ![1, 1, 1]
  finite_weights := Set.toFinite _
  pinnedShift := 0

/-- Explicit unstable rank-3 Hermitian Arakelov bundle over `Spec ℤ` with local weights `![4, 4, 1]`
and pinned shift `0`, having `μ(𝓕) = 3` while `μ_max(𝓕) ≥ 4`. -/
@[expose]
def ratRankThreeUnstableBundle : AdelicGlHermitianBundle ℚ (Fin 3) Unit where
  globalFrame := LinearEquiv.refl ℚ (Fin 3 → ℚ)
  localFrame _ := LinearEquiv.refl ℚ (Fin 3 → ℚ)
  localLogWeight _ := ![4, 4, 1]
  finite_weights := Set.toFinite _
  pinnedShift := 0

/-- **Compiled Drop-One Sharpness Counterexample #1 (Lowered Bost Cap Refuted for Every `ε > 0`)**:
on the genuine non-endomorphic rank-2 → rank-3 `GL_r(𝔸_ℚ)` embedding
`Φ : ratRankTwoBundle ↪ ratRankThreeBundle` (distinct nonzero slopes `μ(𝓔) = 3`, `μ(𝓕) = 1`,
nonzero slope drop `μ(𝓕) - μ(𝓔) = -2 ≠ 0`, pinned operator height `h_Φ = 2`), Bost's bound holds
with exact equality `3 = 1 + 2`, so for EVERY `ε > 0`, the lowered cap `μ_max(𝓕) + h_Φ - ε` is
refuted (`¬ (μ(𝓔) ≤ μ_max(𝓕) + h_Φ - ε)`). -/
theorem bost_cap_sharpness_drop_one_refuted :
    let σ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
    let Φ := framedCoordExtendMap ratRankTwoBundle ratRankThreeBundle σ
    let h_Φ : ℝ := 2
    ratRankTwoBundle.slope ⊤ = 3 ∧
      ratRankThreeBundle.slope ⊤ = 1 ∧
      ratRankThreeBundle.maxSlope ⊤ = 1 ∧
      ratRankThreeBundle.slope ⊤ - ratRankTwoBundle.slope ⊤ = -2 ∧
      Function.Injective Φ ∧
      IsOperatorHeightBound ratRankTwoBundle.degree ratRankThreeBundle.degree Φ h_Φ ∧
      (∀ ε : ℝ, 0 < ε →
        ¬ (ratRankTwoBundle.slope ⊤ ≤ ratRankThreeBundle.maxSlope ⊤ + h_Φ - ε)) := by
  dsimp only
  set σ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
  set Φ := framedCoordExtendMap ratRankTwoBundle ratRankThreeBundle σ
  have hE := ratRankTwoBundle.isSlopeSemistable_of_const_weights (fun _ ↦ (2 : ℝ)) fun _ i ↦ by
    fin_cases i <;> rfl
  have hF := ratRankThreeBundle.isSlopeSemistable_of_const_weights (fun _ ↦ (1 : ℝ)) fun _ i ↦ by
    fin_cases i <;> rfl
  have hE_slope : ratRankTwoBundle.slope ⊤ = 3 := by
    have h1 := hE.2.1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
      div_one] at h1
    change ratRankTwoBundle.slope ⊤ = 2 + 1 at h1
    linarith
  have hF_slope : ratRankThreeBundle.slope ⊤ = 1 := by
    have h1 := hF.2.1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
      div_one] at h1
    change ratRankThreeBundle.slope ⊤ = 1 + 0 at h1
    linarith
  have hF_max : ratRankThreeBundle.maxSlope ⊤ = 1 := by
    have h1 := hF.2.2
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
      div_one] at h1
    change ratRankThreeBundle.maxSlope ⊤ = 1 + 0 at h1
    linarith
  have hOp_raw := isOperatorHeightBound_framedCoordExtendMap ratRankTwoBundle ratRankThreeBundle σ
    (fun _ _ ↦ rfl) (fun _ ↦ (1 : ℝ)) (Set.toFinite _) fun _ i ↦ by
      fin_cases i <;> norm_num [ratRankTwoBundle, ratRankThreeBundle, σ]
  have hOp : IsOperatorHeightBound ratRankTwoBundle.degree ratRankThreeBundle.degree Φ 2 := by
    have hval : (∑ᶠ _ : Unit, (1 : ℝ)) / (Module.finrank ℚ ℚ : ℝ) +
        (ratRankTwoBundle.pinnedShift - ratRankThreeBundle.pinnedShift) = 2 := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
        div_one]
      norm_num [ratRankTwoBundle, ratRankThreeBundle]
    rwa [hval] at hOp_raw
  refine ⟨hE_slope, hF_slope, hF_max, by linarith,
    framedCoordExtendMap_injective ratRankTwoBundle ratRankThreeBundle σ, hOp, fun ε hε hle ↦ ?_⟩
  linarith

/-- **Compiled Drop-One Sharpness Counterexample #2 (Replacing `μ_max(𝓕)` by `μ(𝓕)` Refuted)**:
on an injective morphism `Φ : 𝓔 ↪ ratRankThreeUnstableBundle` with pinned height `h_Φ = 0` from a
rank-2 bundle of slope `4` into the unstable rank-3 bundle of average slope `3`, Bost's bound
`μ(𝓔) ≤ μ_max(𝓕) + 0` holds, while the naive bound `μ(𝓔) ≤ μ(𝓕) + 0` is REFUTED (`4 > 3`). -/
theorem bost_unstable_target_slope_refuted :
    let B_E : AdelicGlHermitianBundle ℚ (Fin 2) Unit :=
      ⟨LinearEquiv.refl _ _, fun _ ↦ LinearEquiv.refl _ _, fun _ ↦ ![4, 4], Set.toFinite _, 0⟩
    let σ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
    let Φ := framedCoordExtendMap B_E ratRankThreeUnstableBundle σ
    B_E.slope ⊤ = 4 ∧
      ratRankThreeUnstableBundle.slope ⊤ = 3 ∧
      Function.Injective Φ ∧
      IsOperatorHeightBound B_E.degree ratRankThreeUnstableBundle.degree Φ 0 ∧
      ¬ (B_E.slope ⊤ ≤ ratRankThreeUnstableBundle.slope ⊤ + 0) := by
  dsimp only
  set B_E : AdelicGlHermitianBundle ℚ (Fin 2) Unit :=
    ⟨LinearEquiv.refl _ _, fun _ ↦ LinearEquiv.refl _ _, fun _ ↦ ![4, 4], Set.toFinite _, 0⟩
  set σ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
  set Φ := framedCoordExtendMap B_E ratRankThreeUnstableBundle σ
  have hE := B_E.isSlopeSemistable_of_const_weights (fun _ ↦ (4 : ℝ)) fun _ i ↦ by
    fin_cases i <;> rfl
  have hE_slope : B_E.slope ⊤ = 4 := by
    have h1 := hE.2.1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
      div_one] at h1
    change B_E.slope ⊤ = 4 + 0 at h1
    linarith
  have hF_slope : ratRankThreeUnstableBundle.slope ⊤ = 3 := by
    rw [ratRankThreeUnstableBundle.slope_top, finsum_eq_sum_of_fintype, Fintype.sum_unique,
      Module.finrank_self, Nat.cast_one, div_one, Fintype.card_fin]
    norm_num [ratRankThreeUnstableBundle, Fin.sum_univ_three]
  have hOp_raw := isOperatorHeightBound_framedCoordExtendMap B_E ratRankThreeUnstableBundle σ
    (fun _ _ ↦ rfl) (fun _ ↦ (0 : ℝ)) (Set.toFinite _) fun _ i ↦ by
      fin_cases i <;> norm_num [B_E, ratRankThreeUnstableBundle, σ]
  have hOp : IsOperatorHeightBound B_E.degree ratRankThreeUnstableBundle.degree Φ 0 := by
    have hval : (∑ᶠ _ : Unit, (0 : ℝ)) / (Module.finrank ℚ ℚ : ℝ) +
        (B_E.pinnedShift - ratRankThreeUnstableBundle.pinnedShift) = 0 := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Module.finrank_self, Nat.cast_one,
        div_one]
      norm_num [B_E, ratRankThreeUnstableBundle]
    rwa [hval] at hOp_raw
  refine ⟨hE_slope, hF_slope, framedCoordExtendMap_injective B_E ratRankThreeUnstableBundle σ,
    hOp, by linarith⟩

/-- **Non-Degenerate Rank-2 → Rank-3 Witness with Distinct Nonzero Slopes and Contrapositive
Vanishing**: demonstrates on `ratRankTwoBundle` (`r = 2`, `μ = 3`) and `ratRankThreeBundle`
(`r = 3`, `μ = 1`, slope drop `-2 ≠ 0`) BOTH exact attainment at height `h_Φ = 2` AND forced
vanishing `Ψ = 0` of any morphism `Ψ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)` of operator height `≤ 1`. -/
private example :
    let σ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
    let Φ := framedCoordExtendMap ratRankTwoBundle ratRankThreeBundle σ
    Function.Injective Φ ∧
      IsOperatorHeightBound ratRankTwoBundle.degree ratRankThreeBundle.degree Φ 2 ∧
      0 ≤ (ratRankThreeBundle.slope ⊤ - ratRankTwoBundle.slope ⊤) + 2 ∧
      ratRankThreeBundle.slope ⊤ - ratRankTwoBundle.slope ⊤ ≠ 0 ∧
      ∀ Ψ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ),
        IsOperatorHeightBound ratRankTwoBundle.degree ratRankThreeBundle.degree Ψ 1 → Ψ = 0 := by
  dsimp only
  have hSharp := bost_cap_sharpness_drop_one_refuted
  have hE_ss := (ratRankTwoBundle.isSlopeSemistable_of_const_weights (fun _ ↦ (2 : ℝ)) fun _ i ↦ by
    fin_cases i <;> rfl).1
  have hE_min : minimalArakelovSlope ratRankTwoBundle.degree = 3 := by
    rw [minimalArakelovSlope_eq_of_isSlopeSemistable ratRankTwoBundle.degree hE_ss]
    exact hSharp.1
  refine ⟨hSharp.2.2.2.2.1, hSharp.2.2.2.2.2.1, by linarith [hSharp.2.2.2.1],
    by linarith [hSharp.2.2.2.1], fun Ψ hΨ ↦ ?_⟩
  exact bost_eq_zero_of_maxSlope_add_height_lt_minSlope hΨ (by
    change ratRankThreeBundle.maxSlope ⊤ + 1 < minimalArakelovSlope ratRankTwoBundle.degree
    linarith [hSharp.2.2.1, hE_min])

end ConcreteGlRealizations

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CuspidalSelmer
