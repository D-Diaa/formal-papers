/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.DiagonalIntegral
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.Indentation
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.RegularPoints

/-!
# Regular Points on the Diagonal, Subgroup Indentations, and Exhaustion Limits

This module assembles the two-variable theory of regular points, subgroup indentations, diagonal
Tonelli–Fubini identities, and monotone open-subgroup exhaustion limits on a locally compact,
second-countable, Hausdorff topological group `G` modulo a closed normal subgroup `H`, building on:

- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.Indentation`:
  $H$-indentations (`PaperLib.MeasureTheory.IsSubgroupIndentation`), the diagonalized weight
  $u_0^\Delta$ (`PaperLib.MeasureTheory.diagIndentationWeight`), the lifted kernel operator
  $\Psi_{u_0}^\Delta$ (`PaperLib.MeasureTheory.indentationLift`), constructive existence of
  $H$-indentations (`PaperLib.MeasureTheory.exists_isSubgroupIndentation`), iterated subgroup
  factorization, and open-subgroup restriction.
- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.RegularPoints`:
  shrinking neighborhood bases (`PaperLib.MeasureTheory.IsShrinkingMeasureBasis`), two-variable
  product averages (`PaperLib.MeasureTheory.prodNeighborhoodAvg`), Lebesgue regular points
  (`PaperLib.MeasureTheory.IsProdLebesguePoint`, `PaperLib.MeasureTheory.IsProdRegularPoint`,
  `PaperLib.MeasureTheory.prodRegularVal`), continuous multiplier invariance, quotient pushforward
  of averages, and local-to-global null-set pullback under $\pi \times \pi$.
- `PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P2.DiagonalIntegral`:
  diagonal fundamental-domain integration, weighted Tonelli–Fubini identities on $D \times H$,
  and dominated-convergence tail convergence along monotone exhaustions of `G`.

## Main results

All public results live in `PaperLib.MeasureTheory.IsSubgroupIndentation`:

- `integrable_indentationLift_diag_left`, `integrable_indentationLift_diag_right`:
  absolute $(\mu_G|_D \otimes \mu_H)$-integrability of
  $(x, h) \mapsto \Psi_{u_0}^\Delta(v)(h^{-1} x, x)$ and
  $(x, h) \mapsto \Psi_{u_0}^\Delta(v)(x, h^{-1} x)$ on $D \times H$.
- `integral_diag_eq_iterated_indentationLift_left`,
  `integral_norm_diag_eq_iterated_indentationLift_left`,
  `iterated_setIntegral_indentationLift_swap`,
  `integral_diag_eq_iterated_indentationLift_left_swap`,
  `integral_diag_eq_iterated_indentationLift_right`,
  `integral_diag_eq_iterated_indentationLift_right_swap`,
  `diagonal_indentationLift_identities`:
  the full four-way Tonelli–Fubini diagonal integral identities relating
  $\int_{G/H} v(q, q)\,d\mu_{G/H}(q)$ to the iterated integrals over $D \times H$ and $H \times D$
  of $\Psi_{u_0}^\Delta(v)(h^{-1} x, x)$ and $\Psi_{u_0}^\Delta(v)(x, h^{-1} x)$.
- `indentationLift_cc_mul`:
  compactly supported continuous multiplier commutation and local-integrability preservation for
  $\Psi_{u_0}^\Delta(\rho \cdot u) = (\rho \circ (\pi \times \pi)) \cdot \Psi_{u_0}^\Delta(u)$.
- `isProdLebesguePoint_indentationLift`,
  `tendsto_prodNeighborhoodAvg_indentationLift`,
  `prodRegularVal_indentationLift_eq`,
  `isProdRegularPoint_indentationLift_iff`,
  `prodRegularVal_indentationLift_ae_eq`:
  regularity transfer for $\Psi_{u_0}^\Delta(u)$, exact product-average convergence to
  $u_0^\Delta(x, y)\,\widetilde{u}(\pi(x), \pi(y))$, equivalence of regularity wherever
  $u_0^\Delta(x, y) \neq 0$, and $(\mu_G \otimes \mu_G)$-a.e. identification
  $\widetilde{\Psi_{u_0}^\Delta(u)} = \Psi_{u_0}^\Delta(\widetilde{u})$.
- `tendsto_indentationLift_exhaustionTail_zero_left`,
  `tendsto_indentationLift_exhaustionTail_zero_right`,
  `tendsto_indentationLift_exhaustionTail_zero`,
  `tendsto_indentationLift_exhaustionTrunc`,
  `tendsto_indentationLift_exhaustionTrunc_right`,
  `exists_indentation_exhaustion_approx`:
  dominated-convergence tail vanishing and truncated-integral convergence for
  $\Psi_{u_0}^\Delta(v)$ along monotone measurable and open-subgroup exhaustions
  $G = \bigcup_{k \ge 0} G_k$, including unconditional existence of an $H$-indentation $u_0$
  simultaneously satisfying all diagonal integral and exhaustion approximation identities.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, ISBN
  0-07-100276-6.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser Advanced Texts / Basler
  Lehrbücher, doi:10.1007/978-1-4614-6956-8, ISBN 978-1-4614-6955-1.

## Tags

subgroup indentation, diagonal integral, Fubini-Tonelli, Lebesgue point, exhaustion limit
-/

public section

open Filter Set Topology _root_.MeasureTheory
open scoped CompactlySupported ENNReal Pointwise

namespace PaperLib.MeasureTheory

/-! ### Private Helpers -/

section Helpers

private lemma continuous_diagIndentationWeight_inv_mul_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [BorelSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) :
    Continuous (fun p : G × H ↦ diagIndentationWeight H μH u₀ ((p.2 : G)⁻¹ * p.1) p.1) :=
  (continuous_diagIndentationWeight hclosed hu₀).comp
    (((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst).prodMk continuous_fst)

private lemma measurable_inv_mul_action
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] :
    Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) := by
  have hcont : Continuous (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) :=
    (continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst
  have : OpensMeasurableSpace (G × H) := BorelSpace.opensMeasurable
  exact hcont.measurable

end Helpers

/-! ### Diagonal Tonelli–Fubini Identities for `indentationLift` -/

namespace IsSubgroupIndentation

section DiagonalBasic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] {H : Subgroup G} [H.Normal] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (G ⧸ H)]

/-- First diagonal identity: integrating `v` over the diagonal of `G ⧸ H` equals integrating
`indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)` over `H` and then over `D`. -/
theorem integral_diag_eq_iterated_indentationLift_left
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ x in D, ∫ h : H, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG :=
  integral_diag_eq_iterated_setIntegral_left hmp
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed) hv

/-- Norm diagonal identity: integrating `‖v (q, q)‖` over `G ⧸ H` equals integrating
`‖indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)‖` over `H` and then over `D`. -/
theorem integral_norm_diag_eq_iterated_indentationLift_left
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, ‖v (q, q)‖ ∂μQ =
      ∫ x in D, ∫ h : H, ‖indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)‖ ∂μH ∂μG :=
  integral_norm_diag_eq_iterated_setIntegral_left hmp
    (diagIndentationWeight_nonneg hu₀.nonneg)
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed) hv

/-- Right-shifted diagonal identity over `D` then `H` for `indentationLift`. -/
theorem integral_diag_eq_iterated_indentationLift_right
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ x in D, ∫ h : H, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μH ∂μG :=
  integral_diag_eq_iterated_setIntegral_right hmp
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed)
    (diagIndentationWeight_mul_left u₀) hv

end DiagonalBasic

section DiagonalFubini

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [H.Normal] [MeasurableSpace H] [BorelSpace H]

/-- Multiplying a locally integrable kernel on `(G ⧸ H) × (G ⧸ H)` by a compactly supported
continuous function `ρ` preserves local integrability of its indentation lift and commutes
pointwise with `indentationLift`. -/
theorem indentationLift_cc_mul
    {μG : Measure G} {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)) {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hu : LocallyIntegrable
      (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) (μG.prod μG)) :
    LocallyIntegrable (indentationLift H μH u₀ (fun q ↦ ρ q * u q)) (μG.prod μG) ∧
      ∀ p : G × G, indentationLift H μH u₀ (fun q ↦ ρ q * u q) p =
        ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * indentationLift H μH u₀ u p := by
  have : OpensMeasurableSpace (G × G) := BorelSpace.opensMeasurable
  exact ⟨hu₀.locallyIntegrable_indentationLift_mul_cc hclosed ρ hu,
    fun p ↦ indentationLift_mul_comp_cc H μH u₀ ρ u p⟩

variable [MeasurableSpace (G ⧸ H)]

/-- Absolute `(μG.restrict D).prod μH`-integrability of
`(x, h) ↦ indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)` when `v` is integrable on the diagonal of
`G ⧸ H`. -/
theorem integrable_indentationLift_diag_left
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    Integrable
      (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1))
      ((μG.restrict D).prod μH) := by
  have : OpensMeasurableSpace (G × H) := BorelSpace.opensMeasurable
  exact integrable_weighted_diag_prod hmp
    (diagIndentationWeight_nonneg hu₀.nonneg)
    (continuous_diagIndentationWeight_inv_mul_left hclosed hu₀).aestronglyMeasurable
    (hu₀.integrable_diagIndentationWeight_inv_mul_left hclosed)
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed) hv

/-- Absolute `(μG.restrict D).prod μH`-integrability of
`(x, h) ↦ indentationLift H μH u₀ v (x, (h : G)⁻¹ * x)` when `μH` is left-, right-, and
inversion-invariant and `v` is integrable on the diagonal of `G ⧸ H`. -/
theorem integrable_indentationLift_diag_right
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    Integrable
      (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1))
      ((μG.restrict D).prod μH) := by
  have : OpensMeasurableSpace (G × H) := BorelSpace.opensMeasurable
  exact integrable_weighted_diag_prod_right hmp
    (diagIndentationWeight_nonneg hu₀.nonneg)
    (continuous_diagIndentationWeight_inv_mul_left hclosed hu₀).aestronglyMeasurable
    (hu₀.integrable_diagIndentationWeight_inv_mul_left hclosed)
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed)
    (diagIndentationWeight_mul_left u₀) hv

/-- Fubini swap on `D × H` for `(x, h) ↦ indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)`. -/
theorem iterated_setIntegral_indentationLift_swap
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ x in D, ∫ h : H, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG =
      ∫ h : H, ∫ x in D, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μG ∂μH := by
  have : OpensMeasurableSpace (G × H) := BorelSpace.opensMeasurable
  exact iterated_setIntegral_weighted_diag_swap hmp
    (diagIndentationWeight_nonneg hu₀.nonneg)
    (continuous_diagIndentationWeight_inv_mul_left hclosed hu₀).aestronglyMeasurable
    (hu₀.integrable_diagIndentationWeight_inv_mul_left hclosed)
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed) hv

/-- Left-shifted swapped diagonal identity over `H` then `D` for `indentationLift`. -/
theorem integral_diag_eq_iterated_indentationLift_left_swap
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ h : H, ∫ x in D, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μG ∂μH :=
  (integral_diag_eq_iterated_indentationLift_left hclosed hu₀ hmp hv).trans
    (iterated_setIntegral_indentationLift_swap hclosed hu₀ hmp hv)

/-- Right-shifted swapped diagonal identity over `H` then `D` for `indentationLift`. -/
theorem integral_diag_eq_iterated_indentationLift_right_swap
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ h : H, ∫ x in D, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH := by
  have : OpensMeasurableSpace (G × H) := BorelSpace.opensMeasurable
  exact integral_diag_eq_iterated_setIntegral_right_swap hmp
    (diagIndentationWeight_nonneg hu₀.nonneg)
    (continuous_diagIndentationWeight_inv_mul_left hclosed hu₀).aestronglyMeasurable
    (hu₀.integrable_diagIndentationWeight_inv_mul_left hclosed)
    (hu₀.integral_diagIndentationWeight_inv_mul_left hclosed)
    (diagIndentationWeight_mul_left u₀) hv

/-- Combined four-way diagonal integral identities for `indentationLift`:
$$\int_{G/H} v(q, q)\,d\mu_{G/H}(q)
  = \int_D \int_H \Psi_{u_0}^\Delta(v)(h^{-1}x, x)\,d\mu_H\,d\mu_G
  = \int_H \int_D \Psi_{u_0}^\Delta(v)(h^{-1}x, x)\,d\mu_G\,d\mu_H
  = \int_D \int_H \Psi_{u_0}^\Delta(v)(x, h^{-1}x)\,d\mu_H\,d\mu_G
  = \int_H \int_D \Psi_{u_0}^\Delta(v)(x, h^{-1}x)\,d\mu_G\,d\mu_H,$$
together with absolute integrability on `D × H` for both left- and right-shifted integrands. -/
theorem diagonal_indentationLift_identities
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    Integrable
        (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1))
        ((μG.restrict D).prod μH) ∧
      Integrable
        (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1))
        ((μG.restrict D).prod μH) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ x in D, ∫ h : H, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ h : H, ∫ x in D, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μG ∂μH) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ x in D, ∫ h : H, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μH ∂μG) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ h : H, ∫ x in D, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH) :=
  ⟨integrable_indentationLift_diag_left hclosed hu₀ hmp hv,
    integrable_indentationLift_diag_right hclosed hu₀ hmp hv,
    integral_diag_eq_iterated_indentationLift_left hclosed hu₀ hmp hv,
    integral_diag_eq_iterated_indentationLift_left_swap hclosed hu₀ hmp hv,
    integral_diag_eq_iterated_indentationLift_right hclosed hu₀ hmp hv,
    integral_diag_eq_iterated_indentationLift_right_swap hclosed hu₀ hmp hv⟩

end DiagonalFubini

/-! ### Regular-Point Transfer for `indentationLift` -/

section RegularTransfer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [H.Normal] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- Transfer of two-variable Lebesgue points along `indentationLift`: if `(π x, π y)` is a
Lebesgue point of `u` with limit `l` relative to `(μQ, fun k ↦ π '' U k)`, then `(x, y)` is a
Lebesgue point of `indentationLift H μH u₀ u` with limit `u₀^Δ(x, y) * l`. -/
theorem isProdLebesguePoint_indentationLift
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G} {l : ℂ}
    (hl : IsProdLebesguePoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y) l) :
    IsProdLebesguePoint μG U (indentationLift H μH u₀ u) x y
      ((diagIndentationWeight H μH u₀ x y : ℂ) * l) := by
  have hcomp : IsProdLebesguePoint μG U
      (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) x y l :=
    (isProdLebesguePoint_comp_quotientMk_iff_of_isOpen hmp hinj hUD hUopen).mpr hl
  have hφ : Continuous (fun p : G × G ↦ (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_diagIndentationWeight hclosed hu₀)
  exact hcomp.continuous_mul hU hφ

private lemma isProdLebesguePoint_indentationLift_of_isProdRegularPoint
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hreg : IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y)) :
    IsProdLebesguePoint μG U (indentationLift H μH u₀ u) x y
      (indentationLift H μH u₀
        (Function.uncurry
          (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u)) (x, y)) := by
  have hUQ : IsShrinkingMeasureBasis μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) :=
    isShrinkingMeasureBasis_quotientMk_image hmp hinj hUD
      (fun k ↦ measurableSet_quotientMk_image_of_isOpen (hUopen k)) hU
  rcases hreg with ⟨l, hl⟩
  have hval : prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y) = l := hl.prodRegularVal_eq hUQ
  simpa only [indentationLift_apply, Function.uncurry_apply_pair, hval] using
    isProdLebesguePoint_indentationLift hclosed hu₀ hmp hinj hUD hUopen hU hl

/-- Convergence of product neighborhood averages of `indentationLift H μH u₀ u` at any point
`(x, y)` whose projection `(π x, π y)` is a regular point of `u`:
$$\lim_{k \to \infty} \frac{1}{\mu_G(U_k)^2}
  \int_{x U_k \times y U_k} \Psi_{u_0}^\Delta(u)(y_1, y_2)\,d(\mu_G \otimes \mu_G)(y_1, y_2)
  = u_0^\Delta(x, y) \cdot \widetilde{u}(\pi(x), \pi(y)).$$ -/
theorem tendsto_prodNeighborhoodAvg_indentationLift
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hreg : IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y)) :
    Tendsto (prodNeighborhoodAvg μG U (indentationLift H μH u₀ u) x y) atTop
      (𝓝 (indentationLift H μH u₀
        (Function.uncurry
          (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u)) (x, y))) :=
  (isProdLebesguePoint_indentationLift_of_isProdRegularPoint
    hclosed hu₀ hmp hinj hUD hUopen hU hreg).tendsto_prodNeighborhoodAvg hU

/-- Pointwise evaluation of `prodRegularVal` on `indentationLift H μH u₀ u` at any point `(x, y)`
whose projection `(π x, π y)` is regular for `u`. -/
theorem prodRegularVal_indentationLift_eq
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hreg : IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
      (QuotientGroup.mk x) (QuotientGroup.mk y)) :
    prodRegularVal μG U (indentationLift H μH u₀ u) x y =
      indentationLift H μH u₀
        (Function.uncurry
          (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u)) (x, y) :=
  (isProdLebesguePoint_indentationLift_of_isProdRegularPoint
    hclosed hu₀ hmp hinj hUD hUopen hU hreg).prodRegularVal_eq hU

/-- Where the diagonalized indentation weight is nonvanishing (`u₀^Δ(x, y) ≠ 0`), `(x, y)` is a
regular point of `indentationLift H μH u₀ u` if and only if `(π x, π y)` is a regular point of
`u`. -/
theorem isProdRegularPoint_indentationLift_iff
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} {x y : G}
    (hw_ne : diagIndentationWeight H μH u₀ x y ≠ 0) :
    IsProdRegularPoint μG U (indentationLift H μH u₀ u) x y ↔
      IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u
        (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  have hφ : Continuous (fun p : G × G ↦ (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_diagIndentationWeight hclosed hu₀)
  have hne : (diagIndentationWeight H μH u₀ x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
  exact (isProdRegularPoint_continuous_mul_iff hU hφ hne).trans
    (isProdRegularPoint_comp_quotientMk_iff_of_isOpen hmp hinj hUD hUopen)

/-- Almost-everywhere commutation of regularization with `indentationLift`: if `(μQ ⊗ μQ)`-almost
every point of `(G ⧸ H) × (G ⧸ H)` is regular for `u`, then `(μG ⊗ μG)`-almost every point
`p = (x, y)` of `G × G` is regular for `indentationLift H μH u₀ u` with
`prodRegularVal μG U (indentationLift H μH u₀ u) p.1 p.2 = indentationLift H μH u₀ ũ p`. -/
theorem prodRegularVal_indentationLift_ae_eq
    {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [μG.IsMulLeftInvariant] [SigmaFinite μG]
    [IsFiniteMeasureOnCompacts μH]
    [μQ.IsMulLeftInvariant] [SigmaFinite μQ]
    {D : Set G} {U : ℕ → Set G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D)
    (hUD : ∀ k, U k ⊆ D) (hUopen : ∀ k, IsOpen (U k))
    (hU : IsShrinkingMeasureBasis μG U)
    (hD_int : (interior D).Nonempty)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hae_reg : ∀ᵐ q ∂(μQ.prod μQ),
      IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u q.1 q.2) :
    ∀ᵐ p ∂(μG.prod μG),
      IsProdRegularPoint μG U (indentationLift H μH u₀ u) p.1 p.2 ∧
      prodRegularVal μG U (indentationLift H μH u₀ u) p.1 p.2 =
        indentationLift H μH u₀
          (Function.uncurry
            (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) u)) p := by
  have haeG := ae_comp_prodMap_quotientMk hmp hD_int hae_reg
  filter_upwards [haeG] with p hp
  rcases hp with ⟨l, hl⟩
  refine ⟨⟨_, isProdLebesguePoint_indentationLift hclosed hu₀ hmp hinj hUD hUopen hU hl⟩,
    prodRegularVal_indentationLift_eq hclosed hu₀ hmp hinj hUD hUopen hU ⟨l, hl⟩⟩

end RegularTransfer

/-! ### Monotone Exhaustion Tail Vanishing and Approximation Limits -/

section ExhaustionApprox

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [H.Normal] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (G ⧸ H)]

/-- Dominated-convergence tail vanishing for `indentationLift H μH u₀ v` along a monotone
measurable exhaustion `G_seq` of `G`: both the left- and right-shifted tail integrals over
`D × H` converge to `0` as `k → ∞`. -/
theorem tendsto_indentationLift_exhaustionTail_zero
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ)
    {G_seq : ℕ → Set G} (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k)) :
    Tendsto
      (fun k ↦ ∫ x in D, ∫ h : H,
        exhaustionTailFun G_seq
          (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1)) k (x, h) ∂μH ∂μG)
      atTop (𝓝 0) ∧
    Tendsto
      (fun k ↦ ∫ x in D, ∫ h : H,
        exhaustionTailFun G_seq
          (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1)) k (x, h) ∂μH ∂μG)
      atTop (𝓝 0) := by
  have hact : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) := measurable_inv_mul_action
  have hleft := integrable_indentationLift_diag_left hclosed hu₀ hmp hv
  have hright := integrable_indentationLift_diag_right hclosed hu₀ hmp hv
  exact ⟨tendsto_iterated_setIntegral_exhaustionTailFun_zero hmono hcover hG_meas hact hleft,
    tendsto_iterated_setIntegral_exhaustionTailFun_zero hmono hcover hG_meas hact hright⟩

/-- Approximation of the diagonal integral `∫ q, v (q, q) ∂μQ` by truncated left-shifted
`indentationLift` integrals along a monotone measurable exhaustion `G_seq` of `G`. -/
theorem tendsto_indentationLift_exhaustionTrunc
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ)
    {G_seq : ℕ → Set G} (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k)) :
    Tendsto
      (fun k ↦ ∫ x in D, ∫ h : H,
        exhaustionTruncFun G_seq
          (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1)) k (x, h) ∂μH ∂μG)
      atTop (𝓝 (∫ q, v (q, q) ∂μQ)) := by
  have hact : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) := measurable_inv_mul_action
  have hleft := integrable_indentationLift_diag_left hclosed hu₀ hmp hv
  rw [integral_diag_eq_iterated_indentationLift_left hclosed hu₀ hmp hv]
  exact tendsto_iterated_setIntegral_exhaustionTruncFun hmono hcover hG_meas hact hleft

/-- Approximation of the diagonal integral `∫ q, v (q, q) ∂μQ` by truncated right-shifted
`indentationLift` integrals along a monotone measurable exhaustion `G_seq` of `G`. -/
theorem tendsto_indentationLift_exhaustionTrunc_right
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [SigmaFinite μH] [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ)
    {G_seq : ℕ → Set G} (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k)) :
    Tendsto
      (fun k ↦ ∫ x in D, ∫ h : H,
        exhaustionTruncFun G_seq
          (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1)) k (x, h) ∂μH ∂μG)
      atTop (𝓝 (∫ q, v (q, q) ∂μQ)) := by
  have hact : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) := measurable_inv_mul_action
  have hright := integrable_indentationLift_diag_right hclosed hu₀ hmp hv
  rw [integral_diag_eq_iterated_indentationLift_right hclosed hu₀ hmp hv]
  exact tendsto_iterated_setIntegral_exhaustionTruncFun hmono hcover hG_meas hact hright

/-- Unconditional existence of an $H$-indentation `u₀` on a locally compact, second-countable,
Hausdorff topological group `G` for a closed normal subgroup `H` with unimodular Haar measure `μH`
simultaneously satisfying the diagonal Tonelli–Fubini identities and exhaustion approximation along
any monotone open-subgroup exhaustion `Gk : ℕ → OpenSubgroup G`. -/
theorem exists_indentation_exhaustion_approx
    {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}
    [SigmaFinite μG] [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    (hclosed : IsClosed (H : Set G))
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {Gk : ℕ → OpenSubgroup G} (hmono : Monotone fun k ↦ (Gk k : Set G))
    (hcover : ⋃ k, (Gk k : Set G) = Set.univ) :
    ∃ u₀ : G → ℝ, IsSubgroupIndentation H μH u₀ ∧
      ∀ (v : (G ⧸ H) × (G ⧸ H) → ℂ), Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ →
        (∫ q, v (q, q) ∂μQ =
          ∫ x in D, ∫ h : H, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
        (∫ q, v (q, q) ∂μQ =
          ∫ h : H, ∫ x in D, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH) ∧
        Tendsto
          (fun k ↦ ∫ x in D, ∫ h : H,
            exhaustionTruncFun (fun n ↦ (Gk n : Set G))
              (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1))
              k (x, h) ∂μH ∂μG)
          atTop (𝓝 (∫ q, v (q, q) ∂μQ)) := by
  obtain ⟨u₀, hu₀⟩ := exists_isSubgroupIndentation H μH hclosed
  have : LocallyCompactSpace H := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μH := inferInstance
  refine ⟨u₀, hu₀, fun v hv ↦ ⟨?_, ?_, ?_⟩⟩
  · exact integral_diag_eq_iterated_indentationLift_left hclosed hu₀ hmp hv
  · exact integral_diag_eq_iterated_indentationLift_right_swap hclosed hu₀ hmp hv
  · exact tendsto_indentationLift_exhaustionTrunc_right hclosed hu₀ hmp hv hmono hcover
      fun k ↦ (Gk k).isOpen.measurableSet

end ExhaustionApprox

end IsSubgroupIndentation

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

-- Joint non-degenerate non-vacuity witness on `G = Multiplicative ℤ` with proper nontrivial
-- normal subgroup `H = Subgroup.zpowers (Multiplicative.ofAdd 2)` (`H ≠ ⊥`, `H ≠ ⊤`), proper
-- fundamental domain `D = {1, Multiplicative.ofAdd 1}` (`D ≠ Set.univ`), counting measures
-- `μG`, `μH`, `μQ`, indicator indentation `u₀ = D.indicator 1`, shrinking open basis `U _ = {1}`,
-- compact exhaustion `|toAdd x| ≤ k`, non-constant open-subgroup exhaustion `Gk` (`Gk 0 = H`),
-- and non-constant kernel `v`, explicitly invoking the module's theorems under standard Lean
-- axioms.
example :
    let G := Multiplicative ℤ
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let D : Set G := {1, Multiplicative.ofAdd (1 : ℤ)}
    let μG : Measure G := Measure.count
    let μH : Measure H := Measure.count
    let μQ : Measure (G ⧸ H) := Measure.count
    let u₀ : G → ℝ := Set.indicator D (fun _ ↦ 1)
    let U : ℕ → Set G := fun _ ↦ {1}
    let G_seq : ℕ → Set G := fun k ↦ {x : G | |Multiplicative.toAdd x| ≤ (k : ℤ)}
    let Gk : ℕ → OpenSubgroup G := fun k ↦ if k = 0 then ⟨H, isOpen_discrete _⟩ else ⊤
    let v : (G ⧸ H) × (G ⧸ H) → ℂ := fun q ↦
      by classical exact if q.1 = q.2 then (if q.1 = 1 then 3 else 5) else 7
    let ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ) :=
      ⟨⟨fun q ↦ by classical exact if q = (1, 1) then 2 else 0, by
          have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
          exact continuous_of_discreteTopology⟩,
        HasCompactSupport.intro' (K := {((1 : G ⧸ H), (1 : G ⧸ H))})
          isCompact_singleton isClosed_singleton fun q hq ↦ by
          classical
          rw [Set.mem_singleton_iff] at hq
          dsimp only
          split_ifs
          rfl⟩
    H ≠ ⊥ ∧ H ≠ ⊤ ∧ D ≠ Set.univ ∧ (Gk 0 : Subgroup G) ≠ ⊤ ∧
      IsSubgroupIndentation H μH u₀ ∧
      MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ ∧
      Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D ∧
      (interior D).Nonempty ∧
      IsShrinkingMeasureBasis μG U ∧
      (∀ k, U k ⊆ D ∧ IsOpen (U k)) ∧
      diagIndentationWeight H μH u₀ 1 1 = 1 ∧
      diagIndentationWeight H μH u₀ 1 (Multiplicative.ofAdd (2 : ℤ)) = 0 ∧
      Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ ∧
      ∫ q : G ⧸ H, v (q, q) ∂μQ = 8 ∧
      LocallyIntegrable (indentationLift H μH u₀ (fun q ↦ ρ q * v q)) (μG.prod μG) ∧
      (∀ p : G × G, indentationLift H μH u₀ (fun q ↦ ρ q * v q) p =
        ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * indentationLift H μH u₀ v p) ∧
      Integrable (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1))
        ((μG.restrict D).prod μH) ∧
      Integrable (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1))
        ((μG.restrict D).prod μH) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ x in D, ∫ h : H, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ h : H, ∫ x in D, indentationLift H μH u₀ v ((h : G)⁻¹ * x, x) ∂μG ∂μH) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ x in D, ∫ h : H, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μH ∂μG) ∧
      (∫ q, v (q, q) ∂μQ =
        ∫ h : H, ∫ x in D, indentationLift H μH u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH) ∧
      (∫ q, ‖v (q, q)‖ ∂μQ =
        ∫ x in D, ∫ h : H, ‖indentationLift H μH u₀ v ((h : G)⁻¹ * x, x)‖ ∂μH ∂μG) ∧
      IsProdLebesguePoint μG U (indentationLift H μH u₀ v) 1 1
        ((diagIndentationWeight H μH u₀ 1 1 : ℂ) *
          v (QuotientGroup.mk 1, QuotientGroup.mk 1)) ∧
      IsProdRegularPoint μG U (indentationLift H μH u₀ v) 1 1 ∧
      Tendsto (prodNeighborhoodAvg μG U (indentationLift H μH u₀ v) 1 1) atTop
        (𝓝 (indentationLift H μH u₀
          (Function.uncurry
            (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) v))
          (1, 1))) ∧
      prodRegularVal μG U (indentationLift H μH u₀ v) 1 1 =
        indentationLift H μH u₀
          (Function.uncurry
            (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) v))
          (1, 1) ∧
      (∀ᵐ p ∂(μG.prod μG),
        IsProdRegularPoint μG U (indentationLift H μH u₀ v) p.1 p.2 ∧
        prodRegularVal μG U (indentationLift H μH u₀ v) p.1 p.2 =
          indentationLift H μH u₀
            (Function.uncurry
              (prodRegularVal μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) v)) p) ∧
      Tendsto
        (fun k ↦ ∫ x in D, ∫ h : H,
          exhaustionTailFun G_seq
            (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1)) k (x, h)
            ∂μH ∂μG)
        atTop (𝓝 0) ∧
      Tendsto
        (fun k ↦ ∫ x in D, ∫ h : H,
          exhaustionTailFun G_seq
            (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1)) k (x, h)
            ∂μH ∂μG)
        atTop (𝓝 0) ∧
      Tendsto
        (fun k ↦ ∫ x in D, ∫ h : H,
          exhaustionTruncFun G_seq
            (fun p : G × H ↦ indentationLift H μH u₀ v ((p.2 : G)⁻¹ * p.1, p.1)) k (x, h)
            ∂μH ∂μG)
        atTop (𝓝 (∫ q, v (q, q) ∂μQ)) ∧
      Tendsto
        (fun k ↦ ∫ x in D, ∫ h : H,
          exhaustionTruncFun G_seq
            (fun p : G × H ↦ indentationLift H μH u₀ v (p.1, (p.2 : G)⁻¹ * p.1)) k (x, h)
            ∂μH ∂μG)
        atTop (𝓝 (∫ q, v (q, q) ∂μQ)) ∧
      (∃ u₁ : G → ℝ, IsSubgroupIndentation H μH u₁ ∧
        ∀ (w : (G ⧸ H) × (G ⧸ H) → ℂ), Integrable (fun q : G ⧸ H ↦ w (q, q)) μQ →
          (∫ q, w (q, q) ∂μQ =
            ∫ x in D, ∫ h : H, indentationLift H μH u₁ w ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
          (∫ q, w (q, q) ∂μQ =
            ∫ h : H, ∫ x in D, indentationLift H μH u₁ w (x, (h : G)⁻¹ * x) ∂μG ∂μH) ∧
          Tendsto
            (fun k ↦ ∫ x in D, ∫ h : H,
              exhaustionTruncFun (fun n ↦ (Gk n : Set G))
                (fun p : G × H ↦ indentationLift H μH u₁ w (p.1, (p.2 : G)⁻¹ * p.1))
                k (x, h) ∂μH ∂μG)
            atTop (𝓝 (∫ q, w (q, q) ∂μQ))) := by
  intro G H D μG μH μQ u₀ U G_seq Gk v ρ
  -- Step 1: Discrete group instances, Haar measure on `H`, and non-degeneracy checks
  have : Countable G := Countable.of_equiv ℤ Multiplicative.ofAdd
  have : SigmaFinite μG := inferInstance
  have : Countable (G ⧸ H) := Function.Surjective.countable QuotientGroup.mk_surjective
  have : SigmaFinite μQ := inferInstance
  have : μH.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior μH {1} isCompact_singleton
      ⟨1, by simp [interior_eq_iff_isOpen.mpr (isOpen_discrete _)]⟩
      (by simp [μH]) (by simp [μH])
  have hmem_even : ∀ k : ℤ, Multiplicative.ofAdd (2 * k) ∈ H := fun k ↦
    ⟨k, by
      dsimp only
      rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]⟩
  have hmem_H : ∀ x : G, x ∈ H ↔ Multiplicative.toAdd x % 2 = 0 := by
    intro x
    constructor
    · rintro ⟨k, hk⟩
      have hadd : Multiplicative.toAdd x = k * 2 := by
        dsimp only at hk
        rw [← hk, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
      omega
    · intro hx
      have heq : x = Multiplicative.ofAdd (2 * (Multiplicative.toAdd x / 2)) := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        omega
      rw [heq]
      exact hmem_even (Multiplicative.toAdd x / 2)
  have hnot_one : Multiplicative.ofAdd (1 : ℤ) ∉ H := by
    rw [hmem_H]
    simp
  have hnot_two_D : Multiplicative.ofAdd (2 : ℤ) ∉ D := by
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h <;> have := congrArg Multiplicative.toAdd h <;> simp at this
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have h2 : Multiplicative.ofAdd (2 : ℤ) ∈ H := hmem_even 1
    rw [hbot, Subgroup.mem_bot] at h2
    have := congrArg Multiplicative.toAdd h2
    simp at this
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    exact hnot_one (htop ▸ Subgroup.mem_top _)
  have hD_ne_univ : D ≠ Set.univ := fun huniv ↦ hnot_two_D (huniv ▸ Set.mem_univ _)
  have hGk0_ne_top : (Gk 0 : Subgroup G) ≠ ⊤ := by
    simpa [Gk] using hH_ne_top
  have hclosed : IsClosed (H : Set G) := isClosed_discrete _
  -- Step 2: Unique `H`-orbit representatives in `D` and `IsSubgroupIndentation` for `u₀`
  have hu₀_orbit : ∀ x : G, ∃! h : H, (h : G)⁻¹ * x ∈ D := by
    intro x
    let q : ℤ := Multiplicative.toAdd x / 2
    let hx : H := ⟨Multiplicative.ofAdd (2 * q), hmem_even q⟩
    refine ⟨hx, ?_, ?_⟩
    · have hmod : Multiplicative.toAdd ((hx : G)⁻¹ * x) = Multiplicative.toAdd x % 2 := by
        change Multiplicative.toAdd ((Multiplicative.ofAdd (2 * q))⁻¹ * x) =
          Multiplicative.toAdd x % 2
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]
        omega
      rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd x) with h0 | h1
      · left
        apply Multiplicative.toAdd.injective
        simpa [toAdd_one] using hmod.trans h0
      · right
        apply Multiplicative.toAdd.injective
        simpa [toAdd_ofAdd] using hmod.trans h1
    · rintro ⟨h, k, hk_eq⟩ hhD
      change (Multiplicative.ofAdd (2 : ℤ)) ^ k = h at hk_eq
      have hadd : Multiplicative.toAdd (h⁻¹ * x) = Multiplicative.toAdd x - 2 * k := by
        rw [← hk_eq, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
        ring
      have hk : k = q := by
        rcases hhD with h0 | h1
        · have h0' := congrArg Multiplicative.toAdd h0
          rw [hadd, toAdd_one] at h0'
          omega
        · have h1' := congrArg Multiplicative.toAdd h1
          rw [hadd, toAdd_ofAdd] at h1'
          omega
      subst hk
      exact Subtype.ext (hk_eq.symm.trans (by rw [← ofAdd_zsmul, zsmul_eq_mul, mul_comm]; rfl))
  have hD_fin : D.Finite := (Set.finite_singleton _).insert _
  have hD_comp : IsCompact D := hD_fin.isCompact
  have hu₀_ind : IsSubgroupIndentation H μH u₀ := by
    refine ⟨continuous_of_discreteTopology, Set.indicator_nonneg (fun _ _ ↦ zero_le_one),
      ?_, ?_⟩
    · intro K _
      have hsub : tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' K)) ⊆ D := by
        refine Set.inter_subset_left.trans ?_
        exact closure_minimal (Set.support_indicator_subset) hD_comp.isClosed
      exact hD_comp.of_isClosed_subset
        ((isClosed_tsupport _).inter (isClosed_discrete _)) hsub
    · intro x
      obtain ⟨hx, hxD, hx_uniq⟩ := hu₀_orbit x
      have heq : (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) = Set.indicator {hx} (fun _ ↦ (1 : ℝ)) := by
        ext h
        by_cases hh : h = hx
        · subst hh
          simp [u₀, hxD]
        · have hnot : (h : G)⁻¹ * x ∉ D := fun hmem ↦ hh (hx_uniq h hmem)
          simp [u₀, hh, hnot]
      rw [heq, integral_indicator (measurableSet_singleton hx), setIntegral_const,
        Measure.real, Measure.count_singleton]
      simp
  -- Step 3: Injectivity, measure preservation of `π` on `D`, and shrinking basis `U`
  have hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) D := by
    intro a ha b hb hab
    rw [QuotientGroup.eq] at hab
    rw [hmem_H] at hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp only [inv_one, one_mul, toAdd_ofAdd] at hab
      omega
    · rw [mul_one, toAdd_inv, toAdd_ofAdd] at hab
      omega
    · rfl
  have hsurj : (QuotientGroup.mk : G → G ⧸ H) '' D = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨hx, hxD, _⟩ := hu₀_orbit x
    refine ⟨(hx : G)⁻¹ * x, hxD, ?_⟩
    rw [QuotientGroup.eq]
    simp [mul_assoc]
  have hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ := by
    have hmk_meas : Measurable (QuotientGroup.mk : G → G ⧸ H) :=
      QuotientGroup.continuous_mk.measurable
    refine ⟨hmk_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmk_meas hs,
      Measure.restrict_apply (hmk_meas hs),
      Measure.count_apply ((hmk_meas hs).inter (isClosed_discrete _).measurableSet),
      Measure.count_apply hs]
    have himg : (QuotientGroup.mk : G → G ⧸ H) ''
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' s ∩ D) = s := by
      rw [Set.image_preimage_inter, hsurj, Set.inter_univ]
    have hinj_sub : Set.InjOn (QuotientGroup.mk : G → G ⧸ H)
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' s ∩ D) :=
      hinj.mono Set.inter_subset_right
    conv_rhs => rw [← himg]
    rw [hinj_sub.encard_image]
  have hD_int : (interior D).Nonempty :=
    ⟨1, by simp [D, interior_eq_iff_isOpen.mpr (isOpen_discrete _)]⟩
  have hU_sub : ∀ k, U k ⊆ D := fun _ x hx ↦ by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [D]
  have hU_open : ∀ k, IsOpen (U k) := fun _ ↦ isOpen_discrete _
  have hU_basis : IsShrinkingMeasureBasis μG U := by
    refine ⟨fun _ ↦ measurableSet_singleton 1, ?_, ?_, ?_⟩
    · intro _
      simp [μG, U]
    · intro _
      simp [μG, U]
    · intro V hV
      exact Filter.Eventually.of_forall fun _ ↦ Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)
  -- Step 4: Diagonal weight values, `∫ v = 8`, multiplier commutation, and diagonal identities
  have hw_11 : diagIndentationWeight H μH u₀ 1 1 = 1 := by
    rw [diagIndentationWeight_apply]
    obtain ⟨h1, -, h1_uniq⟩ := hu₀_orbit 1
    have h1_eq : h1 = 1 := (h1_uniq 1 (by simp [D])).symm
    subst h1_eq
    have heq : (fun h : H ↦ u₀ ((h : G)⁻¹ * 1) * u₀ ((h : G)⁻¹ * 1)) =
        Set.indicator {1} (fun _ ↦ (1 : ℝ)) := by
      ext h
      by_cases hh : h = 1
      · subst hh
        simp [u₀, D]
      · have hnot : (h : G)⁻¹ ∉ D := fun hmem ↦ hh (h1_uniq h (by simpa using hmem))
        simp [u₀, hh, hnot]
    rw [heq, integral_indicator (measurableSet_singleton 1), setIntegral_const,
      Measure.real, Measure.count_singleton]
    simp
  have hw_12 : diagIndentationWeight H μH u₀ 1 (Multiplicative.ofAdd (2 : ℤ)) = 0 := by
    have hzero : ∀ h : H, u₀ (h : G)⁻¹ * u₀ ((h : G)⁻¹ * Multiplicative.ofAdd (2 : ℤ)) = 0 := by
      intro h
      by_cases hh : h = 1
      · subst hh
        simp [u₀, hnot_two_D]
      · obtain ⟨h1, -, h1_uniq⟩ := hu₀_orbit 1
        have h1_eq : h1 = 1 := (h1_uniq 1 (by simp [D])).symm
        have hnot : (h : G)⁻¹ ∉ D := fun hmem ↦ hh ((h1_uniq h (by simpa using hmem)).trans h1_eq)
        simp [u₀, hnot]
    simp_rw [diagIndentationWeight_apply, mul_one, hzero, integral_zero]
  have hD_union : D = ({1} : Set G) ∪ {Multiplicative.ofAdd (1 : ℤ)} := Set.insert_eq _ _
  have hv_int : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ := by
    have h_on : IntegrableOn (fun x : G ↦ v (QuotientGroup.mk x, QuotientGroup.mk x)) D μG := by
      rw [hD_union]
      exact integrableOn_union.mpr
        ⟨integrableOn_singleton (hx := by simp [μG]),
         integrableOn_singleton (hx := by simp [μG])⟩
    have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
    exact (integrableOn_diag_comp_quotientMk_iff hmp
      continuous_of_discreteTopology.aestronglyMeasurable).mp h_on
  have hmk1_ne : (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) : G ⧸ H) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact hnot_one
  have hv_eval : ∫ q : G ⧸ H, v (q, q) ∂μQ = 8 := by
    rw [← setIntegral_diag_comp_quotientMk_eq hmp hv_int.aestronglyMeasurable]
    have hdisj : Disjoint ({1} : Set G) {Multiplicative.ofAdd (1 : ℤ)} := by
      rw [Set.disjoint_singleton]
      intro h
      have := congrArg Multiplicative.toAdd h
      simp at this
    rw [hD_union,
      setIntegral_union hdisj (measurableSet_singleton _)
        (integrableOn_singleton (hx := by simp [μG]))
        (integrableOn_singleton (hx := by simp [μG])),
      integral_singleton, integral_singleton]
    have hv1 : v (QuotientGroup.mk 1, QuotientGroup.mk 1) = 3 := by
      classical
      simp [v]
    have hv2 : v (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)),
        QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))) = 5 := by
      classical
      simp [v, hmk1_ne]
    rw [hv1, hv2]
    simp only [MeasurableSet.singleton, count_real_singleton', one_smul, μG]
    norm_num
  have hQ_loc : LocallyIntegrable
      (fun p : G × G ↦ v (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) (μG.prod μG) := by
    have : OpensMeasurableSpace (G × G) := BorelSpace.opensMeasurable
    have : IsLocallyFiniteMeasure (μG.prod μG) :=
      ⟨fun ⟨a, b⟩ ↦ ⟨{(a, b)}, (isOpen_discrete _).mem_nhds rfl, by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod]
        simp [μG]⟩⟩
    exact continuous_of_discreteTopology.locallyIntegrable
  have hcc := IsSubgroupIndentation.indentationLift_cc_mul hclosed hu₀_ind ρ hQ_loc
  have hdiag := IsSubgroupIndentation.diagonal_indentationLift_identities hclosed hu₀_ind hmp hv_int
  have hnorm_diag :=
    IsSubgroupIndentation.integral_norm_diag_eq_iterated_indentationLift_left
      hclosed hu₀_ind hmp hv_int
  -- Step 5: Quotient Lebesgue/regular points and regularity transfer to `G × G`
  have hv_leb : ∀ q₁ q₂ : G ⧸ H,
      IsProdLebesguePoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) v q₁ q₂
        (v (q₁, q₂)) := by
    intro q₁ q₂
    have himg : (QuotientGroup.mk : G → G ⧸ H) '' ({1} : Set G) = {(1 : G ⧸ H)} := by
      simp
    have hbox : ∀ a b : G ⧸ H, (a • {(1 : G ⧸ H)}) ×ˢ (b • {(1 : G ⧸ H)}) = {(a, b)} := by
      intro a b
      ext ⟨x, y⟩
      simp [smul_eq_mul]
    have hμQ_pair : (μQ.prod μQ) {(q₁, q₂)} < ∞ := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      simp [μQ]
    rw [isProdLebesguePoint_iff]
    refine ⟨Filter.Eventually.of_forall fun k ↦ ?_, ?_⟩
    · simp only [U, himg, hbox]
      exact integrableOn_singleton (hx := hμQ_pair)
    · have hzero : (fun k : ℕ ↦
          (μQ.real ((QuotientGroup.mk : G → G ⧸ H) '' U k) ^ 2)⁻¹ *
            ∫ q in (q₁ • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) ×ˢ
              (q₂ • ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
              ‖v q - v (q₁, q₂)‖ ∂(μQ.prod μQ)) = fun _ ↦ 0 := by
        funext k
        simp [U, himg]
      rw [hzero]
      exact tendsto_const_nhds
  have hv_reg : ∀ q : (G ⧸ H) × (G ⧸ H),
      IsProdRegularPoint μQ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) v q.1 q.2 :=
    fun ⟨q₁, q₂⟩ ↦ ⟨v (q₁, q₂), hv_leb q₁ q₂⟩
  have hleb_11 :=
    IsSubgroupIndentation.isProdLebesguePoint_indentationLift hclosed hu₀_ind hmp hinj
      hU_sub hU_open hU_basis (hv_leb (QuotientGroup.mk 1) (QuotientGroup.mk 1))
  have hreg_11 : IsProdRegularPoint μG U (indentationLift H μH u₀ v) 1 1 :=
    (IsSubgroupIndentation.isProdRegularPoint_indentationLift_iff hclosed hu₀_ind hmp hinj
      hU_sub hU_open hU_basis (by rw [hw_11]; exact one_ne_zero)).mpr (hv_reg (1, 1))
  have havg_11 :=
    IsSubgroupIndentation.tendsto_prodNeighborhoodAvg_indentationLift hclosed hu₀_ind hmp hinj
      hU_sub hU_open hU_basis (hv_reg (QuotientGroup.mk 1, QuotientGroup.mk 1))
  have hregval_11 :=
    IsSubgroupIndentation.prodRegularVal_indentationLift_eq hclosed hu₀_ind hmp hinj
      hU_sub hU_open hU_basis (hv_reg (QuotientGroup.mk 1, QuotientGroup.mk 1))
  have hae_reg :=
    IsSubgroupIndentation.prodRegularVal_indentationLift_ae_eq hclosed hu₀_ind hmp hinj
      hU_sub hU_open hU_basis hD_int (Filter.Eventually.of_forall hv_reg)
  -- Step 6: Monotone measurable and open-subgroup exhaustions and final witness assembly
  have hmono_seq : Monotone G_seq := fun m n hmn x hx ↦
    show |Multiplicative.toAdd x| ≤ (n : ℤ) from le_trans hx (Int.ofNat_le.mpr hmn)
  have hcover_seq : ⋃ k, G_seq k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, G_seq]
    exact ⟨(Multiplicative.toAdd x).natAbs, le_of_eq (Int.natCast_natAbs _).symm⟩
  have hmeas_seq : ∀ k, MeasurableSet (G_seq k) := fun _ ↦ (isClosed_discrete _).measurableSet
  have htail :=
    IsSubgroupIndentation.tendsto_indentationLift_exhaustionTail_zero
      (μG := μG) hclosed hu₀_ind hmp hv_int hmono_seq hcover_seq hmeas_seq
  have htrunc_l :=
    IsSubgroupIndentation.tendsto_indentationLift_exhaustionTrunc
      (μG := μG) hclosed hu₀_ind hmp hv_int hmono_seq hcover_seq hmeas_seq
  have htrunc_r :=
    IsSubgroupIndentation.tendsto_indentationLift_exhaustionTrunc_right
      (μG := μG) hclosed hu₀_ind hmp hv_int hmono_seq hcover_seq hmeas_seq
  have hmono_Gk : Monotone fun k ↦ (Gk k : Set G) := by
    intro m n hmn x hx
    rcases eq_or_ne m 0 with rfl | hm
    · rcases eq_or_ne n 0 with rfl | hn
      · exact hx
      · simp [Gk, hn]
    · have hn : n ≠ 0 := by omega
      simp [Gk, hn]
  have hcover_Gk : ⋃ k, (Gk k : Set G) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨1, by simp [Gk]⟩
  have hexists :=
    IsSubgroupIndentation.exists_indentation_exhaustion_approx
      (μG := μG) (μH := μH) hclosed hmp hmono_Gk hcover_Gk
  exact ⟨hH_ne_bot, hH_ne_top, hD_ne_univ, hGk0_ne_top, hu₀_ind, hmp, hinj, hD_int,
    hU_basis, fun k ↦ ⟨hU_sub k, hU_open k⟩, hw_11, hw_12, hv_int, hv_eval,
    hcc.1, hcc.2, hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2.1, hdiag.2.2.2.2.1,
    hdiag.2.2.2.2.2, hnorm_diag, hleb_11, hreg_11, havg_11, hregval_11, hae_reg,
    htail.1, htail.2, htrunc_l, htrunc_r, hexists⟩

end Witness

end PaperLib.MeasureTheory
