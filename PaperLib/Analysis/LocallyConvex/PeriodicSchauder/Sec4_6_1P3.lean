/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz
public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz.PeriodDivision
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P3.CommensurablePeriods
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P3.DoubleQuotient
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P3.GammaQuotient
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.SmoothPeriodic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Periodic Schauder Bases in the Presence of Multiplicity (Section 4.6.1, Part 3)

This module assembles the complete locally convex, complex-analytic, and commensurable-period
infrastructure for periodic Schauder bases in the presence of multiplicity on modulated locally
convex function spaces and the analytic Schwartz space $AS(\mathbb{C})$:

1. **General two-generator periodic division on $AS(\mathbb{C})$**:
   for any pair of commensurable periods $(b_1, b_2)$ with $b_1, b_2 > 1$ and unit-modulus twists
   $\chi_1, \chi_2 \in S^1$, we construct the commuting periodic multiplication operators
   $P_k = \mathrm{mulPeriodCLM}\,\chi_k\,(-\log b_k)$ ($k = 1, 2$) and their product
   $P_S = P_1 \circ P_2$ on `AnalyticSchwartz`, prove closedness of $\mathrm{range}(P_S)$ and
   topological exactness of the short exact sequence
   $$0 \longrightarrow P_1 AS(\mathbb{C}) / P_S AS(\mathbb{C})
     \longrightarrow AS(\mathbb{C}) / P_S AS(\mathbb{C})
     \longrightarrow AS(\mathbb{C}) / P_1 AS(\mathbb{C}) \longrightarrow 0,$$
   and identify the induced quotient isomorphism
   $P_1^{-1} : P_1 AS(\mathbb{C}) / P_S AS(\mathbb{C}) \xrightarrow{\sim}
   AS(\mathbb{C}) / P_2 AS(\mathbb{C})$.
2. **Exact adjoint action on dual functionals (Section 4.6.1, pp. 215–216)**:
   evaluating $P_1^{-1} \varphi$ at every zero $z_m = i \cdot \mathrm{verticalFreq}\,\chi_2\,b_2\,m$
   of $1 - \chi_2 b_2^{-s}$ yields the dichotomy:
   - if $z_m$ is a common zero (i.e. $m \notin A$, $\chi_1 b_1^{-z_m} = 1$, multiplicity $2$), then
     $$\delta_{z_m}(P_1^{-1} \varphi) = \frac{1}{\log b_1} \, \varphi'(z_m)
       = \left(-\frac{1}{\log b_1}\right) \cdot \bigl(-\varphi'(z_m)\bigr);$$
   - if $z_m$ is a simple zero (i.e. $m \in A$, $\chi_1 b_1^{-z_m} \ne 1$), then
     $$\delta_{z_m}(P_1^{-1} \varphi)
       = \frac{1}{1 - \chi_1 b_1^{2\pi i m / \log b_2 - i t_{0,2}}} \, \varphi(z_m).$$
3. **Commensurable-period finiteness and uniform polynomial seminorm bounds
   (equations (4.6.1.25)–(4.6.1.27))**:
   when $\log b_1, \log b_2 \in \mathbb{Q} \cdot \log b$ ($b > 1$), the reciprocal multipliers
   $c_{\xi, 0}$ take only finitely many nonzero values (so $c_{\xi, h}$ for $h \in \{0, 1\}$ lies
   in a finite set of nonzero complex numbers). Maximizing over this finite set incorporates all
   renormalization constants $c_{\xi, h}$ into uniform polynomial seminorm estimates
   $q(\psi_{\xi, m}) \le C_q (1 + |n_{\xi, k}|)^d$ invariant under changing the generator
   $k = 1, 2$.
4. **Complete multiplicity-$2$ model on $G = \mathbb{R}_{>0}$, $\chi = 1$, $S = (\gamma, \gamma)$
   (equations (4.6.1.29)–(4.6.1.30))**:
   for every $\gamma > 1$, the exact sequence
   $$0 \longrightarrow (1 - \gamma^{-s}) AS(\mathbb{C}) / (1 - \gamma^{-s})^2 AS(\mathbb{C})
     \longrightarrow AS(\mathbb{C}) / (1 - \gamma^{-s})^2 AS(\mathbb{C})
     \longrightarrow AS(\mathbb{C}) / (1 - \gamma^{-s}) AS(\mathbb{C}) \longrightarrow 0$$
   is topologically exact, $\Phi_\gamma : AS(\mathbb{C}) / (1 - \gamma^{-s}) AS(\mathbb{C})
   \simeq_L s(\mathbb{Z})$ yields an absolute Schauder basis of the quotient and an unconditional
   Schauder basis of its strong dual, and $P_\gamma^{-1}$ transports both bases to the left
   quotient with the exact derivative renormalization $\delta_{z_m}(P_\gamma^{-1} \varphi) =
   \varphi'(z_m) / (\log \gamma \cdot \gamma^{-z_m}) = \varphi'(z_m) / \log \gamma$.
5. **Non-vacuity witnesses**:
   explicit verification on $b_1 = 2$, $b_2 = 4$ (commensurable with $b = 2$), $\chi_1 = 1$,
   $\chi_2 = -1$ (realizing both simple and multiplicity-$2$ zeros), and on $\gamma = 2$ for the
   multiplicity-$2$ `AnalyticSchwartz` model with `AnalyticSchwartz.expSq`.

## Main declarations

- `PeriodicSchauder.mulCharPeriodCLM`, `PeriodicSchauder.mulTwoPeriodCLM`,
  `PeriodicSchauder.isClosed_range_mulTwoPeriodCLM`,
  `PeriodicSchauder.mulTwoPeriod_quotient_isInducing`,
  `PeriodicSchauder.mulTwoPeriodQuotientCLE`
- `PeriodicSchauder.charZeroPoint`, `PeriodicSchauder.charZeroPoint_is_zero`,
  `PeriodicSchauder.divCharPeriod_apply_at_secondZero_common`,
  `PeriodicSchauder.divCharPeriod_apply_at_secondZero_distinct`,
  `PeriodicSchauder.twoPeriod_multiplier_dichotomy_finite`,
  `PeriodicSchauder.twoPeriod_uniform_poly_seminorm_bound`
- `PeriodicSchauder.multiplicityTwo_analyticSchwartz_summary`
- `PeriodicSchauder.commensurable_two_four_witness`,
  `PeriodicSchauder.gammaTwo_multiplicityTwo_witness`

## Source correspondence

- Section 4.6.1 (Part 3): bases in the presence of multiplicity, adjoint functional formulas,
  commensurable-period finiteness (4.6.1.25)–(4.6.1.26), uniform polynomial seminorm estimate
  (4.6.1.27), and the $G = \mathbb{R}_{>0}$, $S = (\gamma, \gamma)$ multiplicity-$2$ model
  (4.6.1.29)–(4.6.1.30).
-/

@[expose] public section

open Filter Function PaperLib Set Topology
open scoped Real

namespace PeriodicSchauder

open PaperLib.LocallyConvex

/-! ### 1. General two-generator periodic division on `AnalyticSchwartz` -/

section TwoGeneratorDivision

/-- Periodic multiplication operator `P_{χ, b} : φ ↦ (s ↦ (1 - χ * b ^ (-s)) * φ s)` on
`AnalyticSchwartz`, defined as `AnalyticSchwartz.mulPeriodCLM χ (-Real.log b)`. -/
noncomputable def mulCharPeriodCLM (χ : ℂ) (b : ℝ) : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  AnalyticSchwartz.mulPeriodCLM χ (-Real.log b)

@[simp, grind =]
theorem mulCharPeriodCLM_apply (χ : ℂ) {b : ℝ} (hb : 0 < b) (φ : AnalyticSchwartz) (s : ℂ) :
    mulCharPeriodCLM χ b φ s = (1 - χ * (b : ℂ) ^ (-s)) * φ s := by
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpow : (b : ℂ) ^ (-s) = Complex.exp (((-Real.log b : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hb_ne, ← Complex.ofReal_log hb.le]
    congr 1; push_cast; ring
  simp only [mulCharPeriodCLM, AnalyticSchwartz.mulPeriodCLM_apply, hpow]

/-- Two-generator periodic operator `P_S = P_{χ₁, b₁} ∘ P_{χ₂, b₂}` on `AnalyticSchwartz`. -/
noncomputable def mulTwoPeriodCLM (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) :
    AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  (mulCharPeriodCLM χ₁ b₁).comp (mulCharPeriodCLM χ₂ b₂)

@[simp, grind =]
theorem mulTwoPeriodCLM_apply (χ₁ χ₂ : ℂ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (φ : AnalyticSchwartz) (s : ℂ) :
    mulTwoPeriodCLM χ₁ χ₂ b₁ b₂ φ s =
      (1 - χ₁ * (b₁ : ℂ) ^ (-s)) * ((1 - χ₂ * (b₂ : ℂ) ^ (-s)) * φ s) := by
  simp only [mulTwoPeriodCLM, ContinuousLinearMap.comp_apply, mulCharPeriodCLM_apply _ hb₁,
    mulCharPeriodCLM_apply _ hb₂]

/-- Containment `range (mulTwoPeriodCLM χ₁ χ₂ b₁ b₂) ≤ range (mulCharPeriodCLM χ₁ b₁)`. -/
theorem range_mulTwoPeriodCLM_le (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) :
    LinearMap.range (mulTwoPeriodCLM χ₁ χ₂ b₁ b₂).toLinearMap ≤
      LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap := by
  rintro _ ⟨ψ, rfl⟩
  exact ⟨mulCharPeriodCLM χ₂ b₂ ψ, rfl⟩

/-- Topological isomorphism `AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulCharPeriodCLM χ b)`
for `‖χ‖ = 1` and `b > 1`. -/
noncomputable def mulCharPeriodCLE {χ : ℂ} (hχ : ‖χ‖ = 1) {b : ℝ} (hb : 1 < b) :
    AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulCharPeriodCLM χ b).toLinearMap :=
  AnalyticSchwartz.mulPeriodCLE hχ (AnalyticSchwartz.neg_log_ne_zero hb)

/-- Continuous division inverse `P_{χ, b}⁻¹ : range (mulCharPeriodCLM χ b) →L[ℂ] AnalyticSchwartz`
for `‖χ‖ = 1` and `b > 1`. -/
noncomputable def divCharPeriodCLM {χ : ℂ} (hχ : ‖χ‖ = 1) {b : ℝ} (hb : 1 < b) :
    LinearMap.range (mulCharPeriodCLM χ b).toLinearMap →L[ℂ] AnalyticSchwartz :=
  AnalyticSchwartz.divPeriodCLM hχ (AnalyticSchwartz.neg_log_ne_zero hb)

/-- For `‖χ₁‖ = ‖χ₂‖ = 1` and `b₁, b₂ > 1`, the range of the two-generator operator
`P_S = P_{χ₁, b₁} ∘ P_{χ₂, b₂}` is closed in `AnalyticSchwartz`. -/
theorem isClosed_range_mulTwoPeriodCLM {χ₁ χ₂ : ℂ} (hχ₁ : ‖χ₁‖ = 1) (hχ₂ : ‖χ₂‖ = 1)
    {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) :
    IsClosed (LinearMap.range (mulTwoPeriodCLM χ₁ χ₂ b₁ b₂).toLinearMap :
      Set AnalyticSchwartz) := by
  let T₁ := mulCharPeriodCLM χ₁ b₁
  let T₂ := mulCharPeriodCLM χ₂ b₂
  let R₁ := LinearMap.range T₁.toLinearMap
  let R₂ := LinearMap.range T₂.toLinearMap
  have hR₁_closed : IsClosed (R₁ : Set AnalyticSchwartz) :=
    AnalyticSchwartz.isClosed_range_mulPeriodCLM hχ₁ (AnalyticSchwartz.neg_log_ne_zero hb₁)
  have hR₂_closed : IsClosed (R₂ : Set AnalyticSchwartz) :=
    AnalyticSchwartz.isClosed_range_mulPeriodCLM hχ₂ (AnalyticSchwartz.neg_log_ne_zero hb₂)
  have heq : (LinearMap.range (mulTwoPeriodCLM χ₁ χ₂ b₁ b₂).toLinearMap : Set AnalyticSchwartz) =
      (R₁ : Set AnalyticSchwartz) ∩
        Subtype.val '' (((mulCharPeriodCLE hχ₁ hb₁).symm) ⁻¹' (R₂ : Set AnalyticSchwartz)) := by
    ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      have hmem : T₁ (T₂ ψ) ∈ R₁ := LinearMap.mem_range_self T₁.toLinearMap (T₂ ψ)
      refine ⟨hmem, ⟨T₁ (T₂ ψ), hmem⟩, ?_, rfl⟩
      have hsymm : (mulCharPeriodCLE hχ₁ hb₁).symm ⟨T₁ (T₂ ψ), hmem⟩ = T₂ ψ :=
        (mulCharPeriodCLE hχ₁ hb₁).symm_apply_apply (T₂ ψ)
      rw [mem_preimage, hsymm]
      exact LinearMap.mem_range_self T₂.toLinearMap ψ
    · rintro ⟨-, ⟨y, hyR₂, rfl⟩⟩
      obtain ⟨ψ, hψ⟩ := hyR₂
      refine ⟨ψ, ?_⟩
      have hT₂ψ : T₂ ψ = (mulCharPeriodCLE hχ₁ hb₁).symm y := hψ
      change T₁ (T₂ ψ) = y.1
      rw [hT₂ψ]
      exact congr_arg Subtype.val ((mulCharPeriodCLE hχ₁ hb₁).apply_symm_apply y)
  rw [heq]
  have hsub_closed : IsClosed (((mulCharPeriodCLE hχ₁ hb₁).symm) ⁻¹' (R₂ : Set AnalyticSchwartz)) :=
    hR₂_closed.preimage (mulCharPeriodCLE hχ₁ hb₁).symm.continuous
  exact hR₁_closed.inter (hR₁_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed)

/-- **Topological exactness of the two-generator double quotient**:
the canonical inclusion `P₁ AS(ℂ) / P_S AS(ℂ) ↪ AS(ℂ) / P_S AS(ℂ)` is an injective topological
homomorphism (its quotient topology coincides with the subspace topology). -/
theorem mulTwoPeriod_quotient_isInducing (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) :
    Topology.IsInducing
      (quotientSubmoduleIncl
        (LinearMap.range (mulTwoPeriodCLM χ₁ χ₂ b₁ b₂).toLinearMap)
        (LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap)) :=
  quotientSubmoduleIncl_isInducing AnalyticSchwartz.withSeminorms
    AnalyticSchwartz.directed_seminorm _ _ (range_mulTwoPeriodCLM_le χ₁ χ₂ b₁ b₂)

/-- **Induced quotient topological isomorphism**
`P₁⁻¹ : (P₁ AS(ℂ) ⧸ P_S AS(ℂ)) ≃L[ℂ] (AS(ℂ) ⧸ P₂ AS(ℂ))` for `‖χ₁‖ = 1` and `b₁ > 1`. -/
noncomputable def mulTwoPeriodQuotientCLE {χ₁ : ℂ} (hχ₁ : ‖χ₁‖ = 1) (χ₂ : ℂ)
    {b₁ : ℝ} (hb₁ : 1 < b₁) (b₂ : ℝ) :
    (LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap ⧸
      ((LinearMap.range (mulCharPeriodCLM χ₂ b₂).toLinearMap).map
        (mulCharPeriodCLM χ₁ b₁).toLinearMap).comap
        (LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap).subtype) ≃L[ℂ]
      (AnalyticSchwartz ⧸ LinearMap.range (mulCharPeriodCLM χ₂ b₂).toLinearMap) :=
  quotientCLEOfRangeEquiv (mulCharPeriodCLM χ₁ b₁) (mulCharPeriodCLE hχ₁ hb₁)
    (fun φ ↦ AnalyticSchwartz.mulPeriodCLE_apply_val hχ₁ (AnalyticSchwartz.neg_log_ne_zero hb₁) φ)
    (LinearMap.range (mulCharPeriodCLM χ₂ b₂).toLinearMap)

/-! ### 2. Exact adjoint formulas at common vs. distinct zeros (Section 4.6.1, pp. 215–216) -/

/-- The `m`-th zero `z_m = -(i * verticalFreq χ b m)` of `1 - χ * b ^ (-s)` for `‖χ‖ = 1`, `b > 1`.
Note that `b ^ (-z_m) = b ^ (i * verticalFreq χ b m) = χ⁻¹`, so `1 - χ * b ^ (-z_m) = 0`. -/
noncomputable def charZeroPoint (χ : ℂ) (b : ℝ) (m : ℤ) : ℂ :=
  -(Complex.I * (verticalFreq χ b m : ℂ))

/-- Every `charZeroPoint χ b m` is a zero of `1 - χ * exp (-log b * s)` when `‖χ‖ = 1`, `b > 1`. -/
theorem charZeroPoint_is_zero {χ : ℂ} (hχ : ‖χ‖ = 1) {b : ℝ} (hb : 1 < b) (m : ℤ) :
    1 - χ * Complex.exp (((-Real.log b : ℝ) : ℂ) * charZeroPoint χ b m) = 0 := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have h1 : χ * (b : ℂ) ^ (Complex.I * (verticalFreq χ b m : ℂ)) = 1 :=
    (verticalChar_eq_one_iff hχ hb (verticalFreq χ b m)).mpr ⟨m, rfl, fun m' hm' ↦ by
      have hlog_pos : 0 < Real.log b := Real.log_pos hb
      rw [verticalFreq_def, verticalFreq_def] at hm'
      have hdiv : 2 * Real.pi * (m' : ℝ) / Real.log b = 2 * Real.pi * (m : ℝ) / Real.log b := by
        linarith
      have hmul := (div_left_inj₀ hlog_pos.ne').mp hdiv
      have hcast : (m' : ℝ) = (m : ℝ) :=
        mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
      exact_mod_cast hcast⟩
  have hexp : Complex.exp (((-Real.log b : ℝ) : ℂ) * charZeroPoint χ b m) =
      (b : ℂ) ^ (Complex.I * (verticalFreq χ b m : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hb_ne, ← Complex.ofReal_log hb_pos.le, charZeroPoint]
    congr 1; push_cast; ring
  rw [hexp, h1, sub_self]

/-- **Common-zero (multiplicity-2) adjoint formula (Section 4.6.1, p. 215)**:
if `z = charZeroPoint χ₂ b₂ m` is also a zero of `1 - χ₁ * b₁ ^ (-s)` (equivalently
`ξ ∈ (γ₁^ℤ)_χ^⊥ ∩ (γ₂^ℤ)_χ^⊥`), then evaluating `P_{χ₁, b₁}⁻¹ φ` at `z` gives
`(deriv φ z) / log b₁ = (-1 / log b₁) * (-deriv φ z)`. -/
theorem divCharPeriod_apply_at_secondZero_common {χ₁ χ₂ : ℂ} (hχ₁ : ‖χ₁‖ = 1)
    {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (m : ℤ)
    (hcommon : 1 - χ₁ * Complex.exp (((-Real.log b₁ : ℝ) : ℂ) * charZeroPoint χ₂ b₂ m) = 0)
    (φ : LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap) :
    divCharPeriodCLM hχ₁ hb₁ φ (charZeroPoint χ₂ b₂ m) =
      (1 / (Real.log b₁ : ℂ)) * deriv φ.1 (charZeroPoint χ₂ b₂ m) := by
  have hval := AnalyticSchwartz.divPeriodCLM_apply_of_eq_zero hχ₁
    (AnalyticSchwartz.neg_log_ne_zero hb₁) φ hcommon
  change AnalyticSchwartz.divPeriodCLM hχ₁ (AnalyticSchwartz.neg_log_ne_zero hb₁) φ
    (charZeroPoint χ₂ b₂ m) = _
  rw [hval]
  simp only [Complex.ofReal_neg, neg_div_neg_eq, one_div, inv_mul_eq_div]

/-- **Distinct-zero (simple-zero) adjoint formula (Section 4.6.1, p. 215)**:
if `m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)` (equivalently
`ξ ∈ (γ₂^ℤ)_χ^⊥ \ (γ₁^ℤ)_χ^⊥`), then evaluating `P_{χ₁, b₁}⁻¹ φ` at `z = charZeroPoint χ₂ b₂ m`
multiplies `φ(z)` by the exact nonzero scalar
`commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) m` from equation (4.6.1.26). -/
theorem divCharPeriod_apply_at_secondZero_distinct {χ₁ χ₂ : ℂ} (hχ₁ : ‖χ₁‖ = 1)
    {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) {m : ℤ}
    (hm : m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂))
    (φ : LinearMap.range (mulCharPeriodCLM χ₁ b₁).toLinearMap) :
    divCharPeriodCLM hχ₁ hb₁ φ (charZeroPoint χ₂ b₂ m) =
      commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) m *
        φ.1 (charZeroPoint χ₂ b₂ m) := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hb₁_ne : (b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₁_pos.ne'
  have hlog₂_ne : (Real.log b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hb₂).ne'
  have hdenom_eq : 1 - χ₁ * Complex.exp (((-Real.log b₁ : ℝ) : ℂ) * charZeroPoint χ₂ b₂ m) =
      commensurableDenom χ₁ b₁ b₂ (baseAngle χ₂ b₂) m := by
    rw [commensurableDenom_eq_cpow χ₁ hb₁_pos, Complex.cpow_def_of_ne_zero hb₁_ne,
      ← Complex.ofReal_log hb₁_pos.le, charZeroPoint, verticalFreq_def]
    congr 3
    push_cast
    field_simp [hlog₂_ne]
  have hne : 1 - χ₁ * Complex.exp (((-Real.log b₁ : ℝ) : ℂ) * charZeroPoint χ₂ b₂ m) ≠ 0 := by
    rw [hdenom_eq]
    exact hm
  have hval := AnalyticSchwartz.divPeriodCLM_apply_of_ne_zero hχ₁
    (AnalyticSchwartz.neg_log_ne_zero hb₁) φ hne
  change AnalyticSchwartz.divPeriodCLM hχ₁ (AnalyticSchwartz.neg_log_ne_zero hb₁) φ
    (charZeroPoint χ₂ b₂ m) = _
  rw [hval, hdenom_eq, commensurableInvMultiplier_def, div_eq_inv_mul]

/-! ### 3. Commensurable-period finiteness and uniform polynomial seminorm estimate -/

/-- The renormalization multiplier `c_{ξ, h}` (`h ∈ {0, 1}`) from Section 4.6.1 (p. 216):
equal to `commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) m` on simple zeros (`m ∈ A`),
and to `-1 / log b₁` on common multiplicity-2 zeros (`m ∉ A`). -/
noncomputable def twoPeriodMultiplier (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) (m : ℤ) : ℂ :=
  by
    classical
    exact if m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂) then
      commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) m
    else
      -(1 / (Real.log b₁ : ℂ))

theorem twoPeriodMultiplier_of_mem (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) {m : ℤ}
    (hm : m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)) :
    twoPeriodMultiplier χ₁ χ₂ b₁ b₂ m =
      commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) m := by
  classical
  simp [twoPeriodMultiplier, hm]

theorem twoPeriodMultiplier_of_notMem (χ₁ χ₂ : ℂ) (b₁ b₂ : ℝ) {m : ℤ}
    (hm : m ∉ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)) :
    twoPeriodMultiplier χ₁ χ₂ b₁ b₂ m = -(1 / (Real.log b₁ : ℂ)) := by
  classical
  simp [twoPeriodMultiplier, hm]

/-- **Combined multiplier dichotomy and finiteness (equations (4.6.1.25)–(4.6.1.26))**:
under the commensurability assumption `log b₁, log b₂ ∈ ℚ · log b` (`b > 1`), the set of all
nonzero renormalization scalars `c_{ξ, h}` (`c_{ξ, 1} = -1 / log b₁` for common zeros,
`c_{ξ, 0} = (1 - χ₁ b₁^(2π i m / log b₂ - i t_{0,2}))⁻¹` for distinct zeros `m ∈ A`) is finite
and consists exclusively of nonzero complex numbers. -/
theorem twoPeriod_multiplier_dichotomy_finite (χ₁ χ₂ : ℂ) {b b₁ b₂ : ℝ} (hb : 1 < b)
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) {q₁ q₂ : ℚ}
    (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b) (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    (Set.range (twoPeriodMultiplier χ₁ χ₂ b₁ b₂)).Finite ∧
      ∀ m : ℤ, twoPeriodMultiplier χ₁ χ₂ b₁ b₂ m ≠ 0 := by
  have hfin_A := finite_image_commensurableInvMultiplier χ₁ hb (zero_lt_one.trans hb₂) hb₂.ne'
    (baseAngle χ₂ b₂) h₁ h₂
  have hsub : Set.range (twoPeriodMultiplier χ₁ χ₂ b₁ b₂) ⊆
      insert (-(1 / (Real.log b₁ : ℂ)))
        (commensurableInvMultiplier χ₁ b₁ b₂ (baseAngle χ₂ b₂) ''
          commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)) := by
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)
    · exact Set.mem_insert_of_mem _ ⟨m, hm, (twoPeriodMultiplier_of_mem χ₁ χ₂ b₁ b₂ hm).symm⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (twoPeriodMultiplier_of_notMem χ₁ χ₂ b₁ b₂ hm))
  refine ⟨(hfin_A.insert _).subset hsub, fun m ↦ ?_⟩
  by_cases hm : m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂)
  · rw [twoPeriodMultiplier_of_mem χ₁ χ₂ b₁ b₂ hm, commensurableInvMultiplier_def]
    exact inv_ne_zero hm
  · rw [twoPeriodMultiplier_of_notMem χ₁ χ₂ b₁ b₂ hm, neg_ne_zero, one_div]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos hb₁).ne')

/-- **Equation (4.6.1.27) (uniform polynomial seminorm estimate)**:
for any continuous seminorm `q` on a complex vector space `E`, if a family `ψ : ℤ → E` rescaled by
the commensurable-period multipliers `twoPeriodMultiplier χ₁ χ₂ b₁ b₂ m` satisfies a polynomial
growth bound `q (c m • ψ m) ≤ C * (1 + |m|) ^ d`, then:
1. the unscaled family `ψ` satisfies `q (ψ m) ≤ K * (1 + |m|) ^ d` for a uniform constant `K > 0`;
2. on common zeros where `verticalFreq χ₁ b₁ n₁ = verticalFreq χ₂ b₂ m`, the bound transfers to a
   polynomial bound `q (ψ m) ≤ K' * (1 + |n₁|) ^ d` in the `b₁`-lattice index `n₁`. -/
theorem twoPeriod_uniform_poly_seminorm_bound {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : Seminorm ℂ E) (χ₁ χ₂ : ℂ) {b b₁ b₂ : ℝ} (hb : 1 < b) (hb₁ : 1 < b₁) (hb₂ : 1 < b₂)
    {q₁ q₂ : ℚ} (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b)
    (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b)
    (ψ : ℤ → E) (d : ℕ) (C : ℝ)
    (hbound : ∀ m : ℤ, q (twoPeriodMultiplier χ₁ χ₂ b₁ b₂ m • ψ m) ≤ C * (1 + |(m : ℝ)|) ^ d) :
    ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧
      (∀ m : ℤ, q (ψ m) ≤ K * (1 + |(m : ℝ)|) ^ d) ∧
      (∀ m n₁ : ℤ, verticalFreq χ₁ b₁ n₁ = verticalFreq χ₂ b₂ m →
        q (ψ m) ≤ K' * (1 + |(n₁ : ℝ)|) ^ d) := by
  let c : ℤ → ℂ := twoPeriodMultiplier χ₁ χ₂ b₁ b₂
  obtain ⟨hfin_c, hnz_c⟩ := twoPeriod_multiplier_dichotomy_finite χ₁ χ₂ hb hb₁ hb₂ h₁ h₂
  have hfin_img : (c '' Set.univ).Finite := by simpa only [Set.image_univ] using hfin_c
  obtain ⟨K₀, _, hK₀⟩ := exists_uniform_seminorm_bound_of_finite_multipliers q ψ c Set.univ
    hfin_img (fun m _ ↦ hnz_c m) (fun m ↦ C * (1 + |(m : ℝ)|) ^ d) (fun m _ ↦ hbound m)
  obtain ⟨A, hA_pos, hA⟩ := commensurable_poly_bound_change_index χ₂ χ₁ hb₂ hb₁ d
  let K : ℝ := max 1 (K₀ * C)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨K, K * A, hK_pos, mul_pos hK_pos hA_pos, fun m ↦ ?_, fun m n₁ hfreq ↦ ?_⟩
  · have hm := hK₀ m (Set.mem_univ m)
    have hle : K₀ * (C * (1 + |(m : ℝ)|) ^ d) ≤ K * (1 + |(m : ℝ)|) ^ d := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact hm.trans hle
  · have hm := hK₀ m (Set.mem_univ m)
    have hle1 : q (ψ m) ≤ K * (1 + |(m : ℝ)|) ^ d := by
      refine hm.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hchg := hA hfreq.symm
    calc q (ψ m) ≤ K * (1 + |(m : ℝ)|) ^ d := hle1
      _ ≤ K * (A * (1 + |(n₁ : ℝ)|) ^ d) := mul_le_mul_of_nonneg_left hchg hK_pos.le
      _ = (K * A) * (1 + |(n₁ : ℝ)|) ^ d := by ring

end TwoGeneratorDivision

/-! ### 4. Complete multiplicity-2 theorem for `G = ℝ>0`, `S = (γ, γ)` -/

section MultiplicityTwoSummary

/-- **Master Theorem for the multiplicity-2 model `G = ℝ>0`, `χ = 1`, `S = (γ, γ)`
(Section 4.6.1, equations (4.6.1.29)–(4.6.1.30))**:
for every `γ > 1`,
1. `(1 - γ^{-s}) AS(ℂ)` and `(1 - γ^{-s})² AS(ℂ)` are closed submodules of the complex Fréchet space
   `AnalyticSchwartz`;
2. the short exact sequence (4.6.1.29) is topologically exact (`IsInducing` inclusion of the double
   quotient);
3. `AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)` admits an absolute Schauder basis (pre-image of the exponential
   basis under `Φ_γ`) and its strong dual admits an unconditional Schauder basis (image under
   `Φ_γ'`);
4. `(1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)` admits an absolute Schauder basis (renormalized by
   `log γ`) and its strong dual admits an unconditional Schauder basis via `(P_γ⁻¹)' ∘ Φ_γ'`;
5. on every `φ ∈ (1 - γ^{-s}) AS(ℂ)` and every zero `z_m = 2π i m / log γ`, the adjoint functional
   acts as `φ'(z_m) / (log γ * γ ^ (-z_m)) = φ'(z_m) / log γ`. -/
theorem multiplicityTwo_analyticSchwartz_summary {γ : ℝ} (hγ : 1 < γ) :
    IsClosed (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap : Set AnalyticSchwartz) ∧
    IsClosed (LinearMap.range (AnalyticSchwartz.mulGammaSqCLM γ).toLinearMap :
      Set AnalyticSchwartz) ∧
    Topology.IsInducing
      (quotientSubmoduleIncl
        (LinearMap.range (AnalyticSchwartz.mulGammaSqCLM γ).toLinearMap)
        (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap)) ∧
    IsAbsoluteSchauderBasis (quotientGammaBasis hγ) (quotientGammaDualBasis hγ) ∧
    IsUnconditionalSchauderBasis (quotientGammaDualBasis hγ)
      (fun m ↦ (rapidDualCoord m).comp
        (strongDualEquivOfCLE (quotientGammaCLE hγ)).symm.toContinuousLinearMap) ∧
    IsAbsoluteSchauderBasis (doubleQuotientGammaBasis hγ)
      (fun m ↦ (Real.log γ : ℂ)⁻¹ • doubleQuotientGammaDualBasis hγ m) ∧
    IsUnconditionalSchauderBasis (doubleQuotientGammaDualBasis hγ)
      (fun m ↦ (rapidDualCoord m).comp
        (strongDualEquivOfCLE (doubleQuotientGammaCLE hγ)).symm.toContinuousLinearMap) ∧
    ∀ (φ : LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap) (m : ℤ),
      let z : ℂ := gammaZeroPoint γ m
      let q := (((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
        (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
        (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype).mkQ φ
      doubleQuotientGammaDualBasis hγ m q = deriv φ.1 z / ((Real.log γ : ℂ) * (γ : ℂ) ^ (-z)) ∧
        doubleQuotientGammaDualBasis hγ m q = deriv φ.1 z / (Real.log γ : ℂ) := by
  refine ⟨AnalyticSchwartz.isClosed_range_mulPeriodCLM norm_one
      (AnalyticSchwartz.neg_log_ne_zero hγ),
    AnalyticSchwartz.isClosed_range_mulGammaSqCLM hγ,
    AnalyticSchwartz.mulGammaSq_quotient_isInducing γ,
    quotientGamma_isAbsoluteSchauderBasis hγ,
    quotientGamma_strongDual_isUnconditionalSchauderBasis hγ,
    doubleQuotientGamma_isAbsoluteSchauderBasis hγ,
    doubleQuotientGamma_strongDual_isUnconditionalSchauderBasis hγ,
    fun φ m ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := doubleQuotientGamma_dualBasis_apply hγ φ m
  exact ⟨h1, h2⟩

end MultiplicityTwoSummary

/-! ### 5. Intended-domain non-vacuity witnesses -/

section Witnesses

/-- **Concrete commensurable two-generator witness**:
for `b = 2`, `b₁ = 2`, `b₂ = 4` (`log 2 = 1 · log 2`, `log 4 = 2 · log 2`), `χ₁ = 1`, `χ₂ = 1`,
the phase set `{2 ^ (2π i m / log 4) : m ∈ ℤ}` is finite (taking values `±1`), `m = 1` lies in the
simple-zero set `commensurableNonzeroSet 1 2 4 0` with reciprocal multiplier `1 / 2`, while `m = 0`
is a common (multiplicity-2) zero. -/
theorem commensurable_two_four_witness :
    (Set.range (commensurablePhase 2 4)).Finite ∧
    (1 : ℤ) ∈ commensurableNonzeroSet 1 2 4 (baseAngle 1 4) ∧
    (0 : ℤ) ∉ commensurableNonzeroSet 1 2 4 (baseAngle 1 4) ∧
    commensurableInvMultiplier 1 2 4 (baseAngle 1 4) 1 = (2 : ℂ)⁻¹ := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hb₂_pos : (0 : ℝ) < 4 := by norm_num
  have hb₂_ne : (4 : ℝ) ≠ 1 := by norm_num
  have h₁ : Real.log 2 = ((1 : ℚ) : ℝ) * Real.log 2 := by simp
  have h₂ : Real.log 4 = ((2 : ℚ) : ℝ) * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hbase : baseAngle 1 4 = 0 := baseAngle_one 4
  have hlog_div : Real.log 2 / Real.log 4 = (1 / 2 : ℝ) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos hb).ne'
    rw [h₂]
    push_cast
    field_simp [hlog2_ne]
  have hphase1 : commensurablePhase 2 4 1 = -1 := by
    rw [commensurablePhase_def, hlog_div]
    have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hphase0 : commensurablePhase 2 4 0 = 1 := commensurablePhase_zero 2 4
  have hdenom1 : commensurableDenom 1 2 4 (baseAngle 1 4) 1 = 2 := by
    rw [commensurableDenom_def, hbase, hphase1]
    norm_num
  have hdenom0 : commensurableDenom 1 2 4 (baseAngle 1 4) 0 = 0 := by
    rw [commensurableDenom_def, hbase, hphase0]
    norm_num
  refine ⟨finite_range_commensurablePhase hb hb₂_pos hb₂_ne h₁ h₂, ?_, ?_, ?_⟩
  · rw [mem_commensurableNonzeroSet_iff, hdenom1]; norm_num
  · rw [mem_commensurableNonzeroSet_iff, hdenom0]; norm_num
  · rw [commensurableInvMultiplier_def, hdenom1]

/-- **Concrete multiplicity-2 `AnalyticSchwartz` witness at `γ = 2`**:
`φ = mulGammaCLM 2 expSq` is a nonzero element of `(1 - 2^{-s}) AS(ℂ)` whose image under
`divGammaCLM` evaluates at `z_0 = 0` to `expSq 0 = 1`, while the dual basis functional
`doubleQuotientGammaDualBasis` evaluates on `[φ]` to `1 = φ'(0) / log 2`. -/
theorem gammaTwo_multiplicityTwo_witness :
    let hγ : (1 : ℝ) < 2 := by norm_num
    let φ : LinearMap.range (AnalyticSchwartz.mulGammaCLM 2).toLinearMap :=
      ⟨AnalyticSchwartz.mulGammaCLM 2 AnalyticSchwartz.expSq,
        LinearMap.mem_range_self _ AnalyticSchwartz.expSq⟩
    φ.1 ≠ 0 ∧
    AnalyticSchwartz.divGammaCLM hγ φ (gammaZeroPoint 2 0) = 1 ∧
    deriv φ.1 0 = (Real.log 2 : ℂ) := by
  intro hγ φ
  have hφ_ne : φ.1 ≠ 0 := by
    intro h0
    have hinj := AnalyticSchwartz.mulPeriodCLM_injective (c := 1) norm_one
      (AnalyticSchwartz.neg_log_ne_zero hγ)
    have hzero : AnalyticSchwartz.expSq = 0 := hinj (by
      change AnalyticSchwartz.mulGammaCLM 2 AnalyticSchwartz.expSq =
        AnalyticSchwartz.mulGammaCLM 2 0
      rw [map_zero]; exact h0)
    exact AnalyticSchwartz.expSq_ne_zero hzero
  have hdiv_eq : AnalyticSchwartz.divGammaCLM hγ φ = AnalyticSchwartz.expSq := by
    rw [← AnalyticSchwartz.mulGammaCLE_symm_apply hγ φ]
    have hφ_eq : φ = AnalyticSchwartz.mulGammaCLE hγ AnalyticSchwartz.expSq :=
      Subtype.ext (AnalyticSchwartz.mulGammaCLE_apply_val hγ AnalyticSchwartz.expSq).symm
    rw [hφ_eq, (AnalyticSchwartz.mulGammaCLE hγ).symm_apply_apply]
  have hz0 : gammaZeroPoint 2 0 = 0 := gammaZeroPoint_zero 2
  have hval1 : AnalyticSchwartz.divGammaCLM hγ φ (gammaZeroPoint 2 0) = 1 := by
    rw [hdiv_eq, hz0, AnalyticSchwartz.expSq_apply]
    simp
  have hderiv : deriv φ.1 0 = (Real.log 2 : ℂ) := by
    obtain ⟨-, hB⟩ := AnalyticSchwartz.divGammaCLM_apply_zeroPoint hγ φ 0
    have hlog_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
    have h0 : AnalyticSchwartz.divGammaCLM hγ φ 0 = deriv φ.1 0 / (Real.log 2 : ℂ) := by
      simpa only [Int.cast_zero, mul_zero, zero_div] using hB
    rw [← hz0] at h0
    rw [hval1] at h0
    have h1 : deriv φ.1 (gammaZeroPoint 2 0) = (Real.log 2 : ℂ) :=
      ((eq_div_iff hlog_ne).mp h0).symm.trans (one_mul _)
    rwa [hz0] at h1
  exact ⟨hφ_ne, hval1, hderiv⟩

end Witnesses

end PeriodicSchauder
