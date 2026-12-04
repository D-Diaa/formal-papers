/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count

/-!
# Diagonal Fundamental-Domain Integration, Weighted Tonelli–Fubini, and Exhaustion Tails

Provides measure-theoretic integration identities for diagonal values on a quotient group `G ⧸ H`
lifted to a fundamental domain `D ⊆ G` and weighted along the normal subgroup `H`, together with
dominated-convergence tail vanishing along measurable exhaustions of `G`:

1. **Diagonal fundamental-domain integration**:
   `setIntegral_diag_comp_quotientMk_eq`, `integrableOn_diag_comp_quotientMk_iff`, and
   `setLIntegral_diag_comp_quotientMk_eq` transport diagonal integrals on `G ⧸ H` to set integrals
   over `D` via a measure-preserving quotient projection.
2. **Weighted diagonal Tonelli–Fubini on `D × H`**:
   `norm_weighted_diag_integrand`, `integrable_weighted_diag_prod`,
   `integral_diag_eq_iterated_setIntegral_left`,
   `integral_norm_diag_eq_iterated_setIntegral_left`, and
   `iterated_setIntegral_weighted_diag_swap` establish joint integrability, iterated
   representation, and order-of-integration interchange for weighted diagonal kernels;
   `integrable_weighted_diag_prod_right`, `integral_diag_eq_iterated_setIntegral_right`, and
   `integral_diag_eq_iterated_setIntegral_right_swap` give the right-shifted counterparts under
   diagonal `H`-invariance of the weight and inversion-invariance of `μH`.
3. **Exhaustion tail convergence**:
   `exhaustionTailSet`, `exhaustionTailFun`, and `exhaustionTruncFun` decompose an integrable
   function on `D × H` along a monotone measurable exhaustion of `G`, and
   `tendsto_exhaustionTailFun_zero`, `norm_exhaustionTailFun_le`, `integrable_exhaustionTailFun`,
   `integrable_exhaustionTruncFun`, `tendsto_integral_exhaustionTailFun_zero`,
   `tendsto_integral_norm_exhaustionTailFun_zero`,
   `tendsto_iterated_setIntegral_exhaustionTailFun_zero`,
   `tendsto_iterated_setIntegral_exhaustionTailFun_swap_zero`, and
   `tendsto_iterated_setIntegral_exhaustionTruncFun` prove dominated convergence of the tail to `0`
   and of the truncated iterated integral to the full iterated integral.
4. **Concrete non-vacuity witness**:
   `diagonalIntegral_witness_exists` exhibits an explicit discrete group, normal subgroup,
   fundamental domain, weight, exhaustion, and integrable function jointly satisfying the
   weighted diagonal Tonelli–Fubini and exhaustion convergence hypotheses.

## Main declarations

- `MeasureTheory.setIntegral_diag_comp_quotientMk_eq`,
  `MeasureTheory.integrableOn_diag_comp_quotientMk_iff`,
  `MeasureTheory.setLIntegral_diag_comp_quotientMk_eq`
- `MeasureTheory.norm_weighted_diag_integrand`,
  `MeasureTheory.integrable_weighted_diag_prod`,
  `MeasureTheory.integral_diag_eq_iterated_setIntegral_left`,
  `MeasureTheory.integral_norm_diag_eq_iterated_setIntegral_left`,
  `MeasureTheory.iterated_setIntegral_weighted_diag_swap`,
  `MeasureTheory.integrable_weighted_diag_prod_right`,
  `MeasureTheory.integral_diag_eq_iterated_setIntegral_right`,
  `MeasureTheory.integral_diag_eq_iterated_setIntegral_right_swap`
- `MeasureTheory.exhaustionTailSet`, `MeasureTheory.exhaustionTailFun`,
  `MeasureTheory.exhaustionTruncFun`, `MeasureTheory.tendsto_exhaustionTailFun_zero`,
  `MeasureTheory.norm_exhaustionTailFun_le`, `MeasureTheory.integrable_exhaustionTailFun`,
  `MeasureTheory.integrable_exhaustionTruncFun`,
  `MeasureTheory.tendsto_integral_exhaustionTailFun_zero`,
  `MeasureTheory.tendsto_integral_norm_exhaustionTailFun_zero`,
  `MeasureTheory.tendsto_iterated_setIntegral_exhaustionTailFun_zero`,
  `MeasureTheory.tendsto_iterated_setIntegral_exhaustionTailFun_swap_zero`,
  `MeasureTheory.tendsto_iterated_setIntegral_exhaustionTruncFun`
- `MeasureTheory.diagonalIntegral_witness_exists`
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Diagonal Fundamental-Domain Integration -/

section FundamentalDomain

variable {G E : Type*} [Group G] [MeasurableSpace G]
variable {H : Subgroup G} [MeasurableSpace (G ⧸ H)]
variable {D : Set G} {μG : Measure G} {μQ : Measure (G ⧸ H)}

/-- If `QuotientGroup.mk` is measure-preserving from `μG.restrict D` to `μQ`, then the set
integral over `D` of a diagonal function pulled back from `G ⧸ H` equals the diagonal integral
with respect to `μQ`. -/
theorem setIntegral_diag_comp_quotientMk_eq
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → E}
    (hv : AEStronglyMeasurable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ x in D, v (QuotientGroup.mk x, QuotientGroup.mk x) ∂μG = ∫ q, v (q, q) ∂μQ := by
  have hv_map : AEStronglyMeasurable (fun q : G ⧸ H ↦ v (q, q))
      (Measure.map (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D)) := by
    rwa [hmp.map_eq]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hv_map]

/-- If `QuotientGroup.mk` is measure-preserving from `μG.restrict D` to `μQ`, then the pullback
of an a.e. strongly measurable diagonal function `q ↦ v (q, q)` is integrable on `D` if and only
if `q ↦ v (q, q)` is integrable with respect to `μQ`. -/
theorem integrableOn_diag_comp_quotientMk_iff
    [NormedAddCommGroup E]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {v : (G ⧸ H) × (G ⧸ H) → E}
    (hv : AEStronglyMeasurable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    IntegrableOn (fun x ↦ v (QuotientGroup.mk x, QuotientGroup.mk x)) D μG ↔
      Integrable (fun q ↦ v (q, q)) μQ :=
  hmp.integrable_comp hv

/-- If `QuotientGroup.mk` is measure-preserving from `μG.restrict D` to `μQ`, then the Lebesgue
set integral over `D` of an `ℝ≥0∞`-valued diagonal function pulled back from `G ⧸ H` equals the
Lebesgue diagonal integral with respect to `μQ`. -/
theorem setLIntegral_diag_comp_quotientMk_eq
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {f : (G ⧸ H) × (G ⧸ H) → ℝ≥0∞}
    (hf : AEMeasurable (fun q : G ⧸ H ↦ f (q, q)) μQ) :
    ∫⁻ x in D, f (QuotientGroup.mk x, QuotientGroup.mk x) ∂μG = ∫⁻ q, f (q, q) ∂μQ :=
  hmp.lintegral_comp' hf

end FundamentalDomain

/-! ### Weighted Diagonal Tonelli–Fubini on `D × H` -/

section WeightedDiagonal

section WeightedDiagonalAlgebra

variable {G : Type*} [Group G] {H : Subgroup G} [H.Normal]

private lemma quotientMk_inv_mul_eq (h : H) (x : G) :
    (QuotientGroup.mk ((h : G)⁻¹ * x) : G ⧸ H) = QuotientGroup.mk x := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    (QuotientGroup.eq_one_iff (h : G)).mpr h.2, inv_one, one_mul]

/-- The norm of a nonnegative weight times a diagonally evaluated function shifted on the left by
an element of a normal subgroup `H` factors as the weight times the diagonal norm at `x`. -/
theorem norm_weighted_diag_integrand {w : G → G → ℝ} (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (v : (G ⧸ H) × (G ⧸ H) → ℂ) (x : G) (h : H) :
    ‖(w ((h : G)⁻¹ * x) x : ℂ) *
        v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x)‖ =
      w ((h : G)⁻¹ * x) x * ‖v (QuotientGroup.mk x, QuotientGroup.mk x)‖ := by
  rw [quotientMk_inv_mul_eq h x, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hw_nonneg _ _)]

end WeightedDiagonalAlgebra

private lemma weight_right_eq_left_inv {G : Type*} [Group G] {H : Subgroup G} {w : G → G → ℝ}
    (hw_inv : ∀ (h : H) (x y : G), w ((h : G) * x) ((h : G) * y) = w x y)
    (x : G) (h : H) :
    w x ((h : G)⁻¹ * x) = w (((h⁻¹ : H) : G)⁻¹ * x) x := by
  have h1 := hw_inv h x ((h : G)⁻¹ * x)
  rw [mul_inv_cancel_left] at h1
  simpa using h1.symm

variable {G : Type*} [Group G] [MeasurableSpace G]
variable {H : Subgroup G} [H.Normal] [MeasurableSpace H] [MeasurableSpace (G ⧸ H)]
variable {D : Set G} {μG : Measure G} {μH : Measure H} {μQ : Measure (G ⧸ H)}

/-- Tonelli integrability of the weighted diagonal integrand on `D × H` with respect to the
product measure `(μG.restrict D).prod μH`. -/
theorem integrable_weighted_diag_prod [SigmaFinite μH]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (fun p : G × H ↦ w ((p.2 : G)⁻¹ * p.1) p.1)
      ((μG.restrict D).prod μH))
    (hw_int : ∀ x : G, Integrable (fun h : H ↦ w ((h : G)⁻¹ * x) x) μH)
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    Integrable
      (fun p : G × H ↦ (w ((p.2 : G)⁻¹ * p.1) p.1 : ℂ) *
        v (QuotientGroup.mk ((p.2 : G)⁻¹ * p.1), QuotientGroup.mk p.1))
      ((μG.restrict D).prod μH) := by
  have hv_on : IntegrableOn (fun x : G ↦ v (QuotientGroup.mk x, QuotientGroup.mk x)) D μG :=
    (integrableOn_diag_comp_quotientMk_iff hmp hv.aestronglyMeasurable).mpr hv
  have hv_fst : AEStronglyMeasurable
      (fun p : G × H ↦ v (QuotientGroup.mk p.1, QuotientGroup.mk p.1))
      ((μG.restrict D).prod μH) :=
    hv_on.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h_meas : AEStronglyMeasurable
      (fun p : G × H ↦ (w ((p.2 : G)⁻¹ * p.1) p.1 : ℂ) *
        v (QuotientGroup.mk ((p.2 : G)⁻¹ * p.1), QuotientGroup.mk p.1))
      ((μG.restrict D).prod μH) := by
    have h_eq :
        (fun p : G × H ↦ (w ((p.2 : G)⁻¹ * p.1) p.1 : ℂ) *
          v (QuotientGroup.mk ((p.2 : G)⁻¹ * p.1), QuotientGroup.mk p.1)) =
        (fun p : G × H ↦ (w ((p.2 : G)⁻¹ * p.1) p.1 : ℂ) *
          v (QuotientGroup.mk p.1, QuotientGroup.mk p.1)) := by
      ext ⟨x, h⟩
      rw [quotientMk_inv_mul_eq h x]
    rw [h_eq]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).mul hv_fst
  rw [integrable_prod_iff h_meas]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have h_eq :
        (fun h : H ↦ (w ((h : G)⁻¹ * x) x : ℂ) *
          v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x)) =
        (fun h : H ↦ (w ((h : G)⁻¹ * x) x : ℂ) *
          v (QuotientGroup.mk x, QuotientGroup.mk x)) := by
      ext h
      rw [quotientMk_inv_mul_eq h x]
    rw [h_eq]
    exact (hw_int x).ofReal.mul_const _
  · have h_inner :
        (fun x : G ↦ ∫ h : H, ‖(w ((h : G)⁻¹ * x) x : ℂ) *
          v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x)‖ ∂μH) =
        (fun x : G ↦ ‖v (QuotientGroup.mk x, QuotientGroup.mk x)‖) := by
      ext x
      simp_rw [norm_weighted_diag_integrand hw_nonneg v x, integral_mul_const, hw_one x, one_mul]
    rw [h_inner]
    exact hv_on.norm

/-- Iterated representation of the diagonal integral on `G ⧸ H` over `D` and `H` using a
normalized weight on the left-shifted argument. -/
theorem integral_diag_eq_iterated_setIntegral_left
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ x in D, ∫ h : H, (w ((h : G)⁻¹ * x) x : ℂ) *
        v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x) ∂μH ∂μG := by
  rw [← setIntegral_diag_comp_quotientMk_eq hmp hv.aestronglyMeasurable]
  congr 1
  ext x
  have h_inner :
      (∫ h : H, (w ((h : G)⁻¹ * x) x : ℂ) *
          v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x) ∂μH) =
        (∫ h : H, (w ((h : G)⁻¹ * x) x : ℂ) ∂μH) *
          v (QuotientGroup.mk x, QuotientGroup.mk x) := by
    simp_rw [quotientMk_inv_mul_eq _ x, integral_mul_const]
  rw [h_inner, integral_complex_ofReal, hw_one x, Complex.ofReal_one, one_mul]

/-- Iterated representation of the diagonal norm integral on `G ⧸ H` over `D` and `H` for a
nonnegative normalized weight. -/
theorem integral_norm_diag_eq_iterated_setIntegral_left
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, ‖v (q, q)‖ ∂μQ =
      ∫ x in D, ∫ h : H, ‖(w ((h : G)⁻¹ * x) x : ℂ) *
        v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x)‖ ∂μH ∂μG := by
  have hdiag := setIntegral_diag_comp_quotientMk_eq hmp
    (v := fun p ↦ ‖v p‖) hv.norm.aestronglyMeasurable
  rw [← hdiag]
  congr 1
  ext x
  simp_rw [norm_weighted_diag_integrand hw_nonneg v x, integral_mul_const, hw_one x, one_mul]

/-- Fubini interchange of the iterated integrals over `D` and `H` for the weighted diagonal
integrand. -/
theorem iterated_setIntegral_weighted_diag_swap [SigmaFinite μG] [SigmaFinite μH]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (fun p : G × H ↦ w ((p.2 : G)⁻¹ * p.1) p.1)
      ((μG.restrict D).prod μH))
    (hw_int : ∀ x : G, Integrable (fun h : H ↦ w ((h : G)⁻¹ * x) x) μH)
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ x in D, ∫ h : H, (w ((h : G)⁻¹ * x) x : ℂ) *
        v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x) ∂μH ∂μG =
      ∫ h : H, ∫ x in D, (w ((h : G)⁻¹ * x) x : ℂ) *
        v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x) ∂μG ∂μH :=
  integral_integral_swap
    (integrable_weighted_diag_prod hmp hw_nonneg hw_meas hw_int hw_one hv)

section RightShifted

/-- Tonelli integrability of the right-shifted weighted diagonal integrand on `D × H` when the
weight is diagonally `H`-invariant and `μH` is inversion-invariant. -/
theorem integrable_weighted_diag_prod_right [SigmaFinite μG] [SigmaFinite μH]
    [MeasurableInv H] [μH.IsInvInvariant]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (fun p : G × H ↦ w ((p.2 : G)⁻¹ * p.1) p.1)
      ((μG.restrict D).prod μH))
    (hw_int : ∀ x : G, Integrable (fun h : H ↦ w ((h : G)⁻¹ * x) x) μH)
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    (hw_inv : ∀ (h : H) (x y : G), w ((h : G) * x) ((h : G) * y) = w x y)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    Integrable
      (fun p : G × H ↦ (w p.1 ((p.2 : G)⁻¹ * p.1) : ℂ) *
        v (QuotientGroup.mk p.1, QuotientGroup.mk ((p.2 : G)⁻¹ * p.1)))
      ((μG.restrict D).prod μH) := by
  have hleft := integrable_weighted_diag_prod hmp hw_nonneg hw_meas hw_int hw_one hv
  have hmp_prod : MeasurePreserving (Prod.map (id : G → G) (Inv.inv : H → H))
      ((μG.restrict D).prod μH) ((μG.restrict D).prod μH) :=
    (MeasurePreserving.id (μG.restrict D)).prod (Measure.measurePreserving_inv μH)
  have hcomp := hmp_prod.integrable_comp_of_integrable hleft
  refine hcomp.congr (Filter.Eventually.of_forall fun ⟨x, h⟩ ↦ ?_)
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [weight_right_eq_left_inv hw_inv x h, quotientMk_inv_mul_eq h⁻¹ x,
    quotientMk_inv_mul_eq h x]

/-- Iterated representation of the diagonal integral on `G ⧸ H` over `D` and `H` with the weight
and kernel shifted on the right argument. -/
theorem integral_diag_eq_iterated_setIntegral_right [MeasurableInv H] [μH.IsInvInvariant]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    (hw_inv : ∀ (h : H) (x y : G), w ((h : G) * x) ((h : G) * y) = w x y)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ x in D, ∫ h : H, (w x ((h : G)⁻¹ * x) : ℂ) *
        v (QuotientGroup.mk x, QuotientGroup.mk ((h : G)⁻¹ * x)) ∂μH ∂μG := by
  rw [integral_diag_eq_iterated_setIntegral_left hmp hw_one hv]
  congr 1
  ext x
  rw [← integral_inv_eq_self
    (fun h : H ↦ (w ((h : G)⁻¹ * x) x : ℂ) *
      v (QuotientGroup.mk ((h : G)⁻¹ * x), QuotientGroup.mk x)) μH]
  congr 1
  ext h
  rw [weight_right_eq_left_inv hw_inv x h, quotientMk_inv_mul_eq h⁻¹ x,
    quotientMk_inv_mul_eq h x]

/-- Swapped iterated representation of the diagonal integral on `G ⧸ H` over `H` and `D` with the
weight and kernel shifted on the right argument. -/
theorem integral_diag_eq_iterated_setIntegral_right_swap [SigmaFinite μG] [SigmaFinite μH]
    [MeasurableInv H] [μH.IsInvInvariant]
    (hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μQ)
    {w : G → G → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (fun p : G × H ↦ w ((p.2 : G)⁻¹ * p.1) p.1)
      ((μG.restrict D).prod μH))
    (hw_int : ∀ x : G, Integrable (fun h : H ↦ w ((h : G)⁻¹ * x) x) μH)
    (hw_one : ∀ x : G, ∫ h : H, w ((h : G)⁻¹ * x) x ∂μH = 1)
    (hw_inv : ∀ (h : H) (x y : G), w ((h : G) * x) ((h : G) * y) = w x y)
    {v : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μQ) :
    ∫ q, v (q, q) ∂μQ =
      ∫ h : H, ∫ x in D, (w x ((h : G)⁻¹ * x) : ℂ) *
        v (QuotientGroup.mk x, QuotientGroup.mk ((h : G)⁻¹ * x)) ∂μG ∂μH := by
  rw [integral_diag_eq_iterated_setIntegral_right hmp hw_one hw_inv hv]
  exact integral_integral_swap
    (integrable_weighted_diag_prod_right hmp hw_nonneg hw_meas hw_int hw_one hw_inv hv)

end RightShifted

end WeightedDiagonal

/-! ### Exhaustion Tail Convergence via Dominated Convergence -/

section ExhaustionTail

variable {G : Type*} [Group G] {H : Subgroup G}

/-- The tail set in `H` consisting of elements `h` for which `(h : G)⁻¹ * x` lies outside the
`k`-th exhaustion set `G_seq k`. -/
def exhaustionTailSet (G_seq : ℕ → Set G) (k : ℕ) (x : G) : Set H :=
  {h : H | (h : G)⁻¹ * x ∉ G_seq k}

theorem exhaustionTailSet_def (G_seq : ℕ → Set G) (k : ℕ) (x : G) :
    exhaustionTailSet G_seq k x = {h : H | (h : G)⁻¹ * x ∉ G_seq k} :=
  rfl

@[simp, grind =]
theorem mem_exhaustionTailSet_iff (G_seq : ℕ → Set G) (k : ℕ) (x : G) (h : H) :
    h ∈ exhaustionTailSet G_seq k x ↔ (h : G)⁻¹ * x ∉ G_seq k :=
  Iff.rfl

/-- The tail of `f : G × H → ℂ` outside the `k`-th exhaustion set `G_seq k`, evaluated at
`(p.2 : G)⁻¹ * p.1`. -/
noncomputable def exhaustionTailFun (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ)
    (p : G × H) : ℂ :=
  by classical exact if (p.2 : G)⁻¹ * p.1 ∈ G_seq k then 0 else f p

theorem exhaustionTailFun_def (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) (p : G × H) :
    exhaustionTailFun G_seq f k p =
      by classical exact if (p.2 : G)⁻¹ * p.1 ∈ G_seq k then 0 else f p :=
  rfl

@[simp, grind =]
theorem exhaustionTailFun_apply_of_mem {G_seq : ℕ → Set G} {f : G × H → ℂ} {k : ℕ} {p : G × H}
    (hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k) :
    exhaustionTailFun G_seq f k p = 0 := by
  classical
  simp [exhaustionTailFun, hp]

@[simp, grind =]
theorem exhaustionTailFun_apply_of_notMem {G_seq : ℕ → Set G} {f : G × H → ℂ} {k : ℕ} {p : G × H}
    (hp : (p.2 : G)⁻¹ * p.1 ∉ G_seq k) :
    exhaustionTailFun G_seq f k p = f p := by
  classical
  simp [exhaustionTailFun, hp]

/-- The truncation of `f : G × H → ℂ` to the `k`-th exhaustion set `G_seq k`, evaluated at
`(p.2 : G)⁻¹ * p.1`. -/
noncomputable def exhaustionTruncFun (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ)
    (p : G × H) : ℂ :=
  by classical exact if (p.2 : G)⁻¹ * p.1 ∈ G_seq k then f p else 0

theorem exhaustionTruncFun_def (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) (p : G × H) :
    exhaustionTruncFun G_seq f k p =
      by classical exact if (p.2 : G)⁻¹ * p.1 ∈ G_seq k then f p else 0 :=
  rfl

@[simp, grind =]
theorem exhaustionTruncFun_apply_of_mem {G_seq : ℕ → Set G} {f : G × H → ℂ} {k : ℕ} {p : G × H}
    (hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k) :
    exhaustionTruncFun G_seq f k p = f p := by
  classical
  simp [exhaustionTruncFun, hp]

@[simp, grind =]
theorem exhaustionTruncFun_apply_of_notMem {G_seq : ℕ → Set G} {f : G × H → ℂ} {k : ℕ} {p : G × H}
    (hp : (p.2 : G)⁻¹ * p.1 ∉ G_seq k) :
    exhaustionTruncFun G_seq f k p = 0 := by
  classical
  simp [exhaustionTruncFun, hp]

/-- Expresses `exhaustionTailFun` as the indicator of the preimage of `(G_seq k)ᶜ`. -/
theorem exhaustionTailFun_eq_indicator (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) :
    exhaustionTailFun G_seq f k =
      ((fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) ⁻¹' (G_seq k)ᶜ).indicator f := by
  classical
  ext p
  by_cases hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k
  · simp [hp]
  · simp [hp]

/-- Expresses `exhaustionTruncFun` as the indicator of the preimage of `G_seq k`. -/
theorem exhaustionTruncFun_eq_indicator (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) :
    exhaustionTruncFun G_seq f k =
      ((fun p : G × H ↦ (p.2 : G)⁻¹ * p.1) ⁻¹' G_seq k).indicator f := by
  classical
  ext p
  by_cases hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k
  · simp [hp]
  · simp [hp]

/-- Pointwise decomposition of `f` into its exhaustion truncation and tail. -/
@[simp, grind =]
theorem exhaustionTruncFun_add_tailFun (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) (p : G × H) :
    exhaustionTruncFun G_seq f k p + exhaustionTailFun G_seq f k p = f p := by
  classical
  by_cases hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k
  · simp [hp]
  · simp [hp]

/-- Pointwise vanishing of `exhaustionTailFun` along a monotone exhaustion of `G`. -/
theorem tendsto_exhaustionTailFun_zero {G_seq : ℕ → Set G} (hmono : Monotone G_seq)
    (hcover : ⋃ k, G_seq k = Set.univ) (f : G × H → ℂ) (p : G × H) :
    Tendsto (fun k ↦ exhaustionTailFun G_seq f k p) atTop (𝓝 0) := by
  have hmem : (p.2 : G)⁻¹ * p.1 ∈ ⋃ k, G_seq k := by
    rw [hcover]
    exact Set.mem_univ _
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hmem
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  exact (exhaustionTailFun_apply_of_mem (hmono hk hN)).symm

/-- Pointwise norm domination of `exhaustionTailFun` by `‖f p‖`. -/
theorem norm_exhaustionTailFun_le (G_seq : ℕ → Set G) (f : G × H → ℂ) (k : ℕ) (p : G × H) :
    ‖exhaustionTailFun G_seq f k p‖ ≤ ‖f p‖ := by
  classical
  by_cases hp : (p.2 : G)⁻¹ * p.1 ∈ G_seq k
  · simp [hp]
  · simp [hp]

section ExhaustionIntegrals

variable [MeasurableSpace G] [MeasurableSpace H]
variable {D : Set G} {μG : Measure G} {μH : Measure H}

/-- Integrability of `exhaustionTailFun` on `D × H` with respect to `(μG.restrict D).prod μH`. -/
theorem integrable_exhaustionTailFun {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) (k : ℕ) :
    Integrable (exhaustionTailFun G_seq f k) ((μG.restrict D).prod μH) := by
  rw [exhaustionTailFun_eq_indicator]
  exact hf.indicator ((hG_meas k).compl.preimage hact_meas)

/-- Integrability of `exhaustionTruncFun` on `D × H` with respect to `(μG.restrict D).prod μH`. -/
theorem integrable_exhaustionTruncFun {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) (k : ℕ) :
    Integrable (exhaustionTruncFun G_seq f k) ((μG.restrict D).prod μH) := by
  rw [exhaustionTruncFun_eq_indicator]
  exact hf.indicator ((hG_meas k).preimage hact_meas)

/-- Product-measure integral of `exhaustionTailFun` converges to `0` by dominated convergence. -/
theorem tendsto_integral_exhaustionTailFun_zero {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) :
    Tendsto (fun k ↦ ∫ p, exhaustionTailFun G_seq f k p ∂((μG.restrict D).prod μH))
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := (μG.restrict D).prod μH) (fun p ↦ ‖f p‖)
    (fun k ↦ (integrable_exhaustionTailFun hG_meas hact_meas hf k).aestronglyMeasurable)
    hf.norm
    (fun k ↦ Filter.Eventually.of_forall (norm_exhaustionTailFun_le G_seq f k))
    (Filter.Eventually.of_forall (tendsto_exhaustionTailFun_zero hmono hcover f))
  simpa using h

/-- Product-measure integral of `‖exhaustionTailFun ...‖` converges to `0` by dominated
convergence. -/
theorem tendsto_integral_norm_exhaustionTailFun_zero {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) :
    Tendsto (fun k ↦ ∫ p, ‖exhaustionTailFun G_seq f k p‖ ∂((μG.restrict D).prod μH))
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := (μG.restrict D).prod μH) (fun p ↦ ‖f p‖)
    (fun k ↦ (integrable_exhaustionTailFun hG_meas hact_meas hf k).norm.aestronglyMeasurable)
    hf.norm
    (fun k ↦ Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_exhaustionTailFun_le G_seq f k p)
    (Filter.Eventually.of_forall fun p ↦ by
      simpa using (tendsto_exhaustionTailFun_zero hmono hcover f p).norm)
  simpa using h

/-- Iterated integral over `D` then `H` of `exhaustionTailFun` converges to `0`. -/
theorem tendsto_iterated_setIntegral_exhaustionTailFun_zero [SigmaFinite μG] [SigmaFinite μH]
    {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) :
    Tendsto (fun k ↦ ∫ x in D, ∫ h : H, exhaustionTailFun G_seq f k (x, h) ∂μH ∂μG)
      atTop (𝓝 0) := by
  refine (tendsto_integral_exhaustionTailFun_zero hmono hcover hG_meas hact_meas hf).congr
    fun k ↦ ?_
  exact integral_prod (exhaustionTailFun G_seq f k)
    (integrable_exhaustionTailFun hG_meas hact_meas hf k)

/-- Swapped iterated integral over `H` then `D` of `exhaustionTailFun` converges to `0`. -/
theorem tendsto_iterated_setIntegral_exhaustionTailFun_swap_zero [SigmaFinite μG] [SigmaFinite μH]
    {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) :
    Tendsto (fun k ↦ ∫ h : H, ∫ x in D, exhaustionTailFun G_seq f k (x, h) ∂μG ∂μH)
      atTop (𝓝 0) := by
  refine (tendsto_integral_exhaustionTailFun_zero hmono hcover hG_meas hact_meas hf).congr
    fun k ↦ ?_
  exact integral_prod_symm (exhaustionTailFun G_seq f k)
    (integrable_exhaustionTailFun hG_meas hact_meas hf k)

/-- Iterated integral over `D` then `H` of `exhaustionTruncFun` converges to the full iterated
integral of `f`. -/
theorem tendsto_iterated_setIntegral_exhaustionTruncFun [SigmaFinite μG] [SigmaFinite μH]
    {G_seq : ℕ → Set G} {f : G × H → ℂ}
    (hmono : Monotone G_seq) (hcover : ⋃ k, G_seq k = Set.univ)
    (hG_meas : ∀ k, MeasurableSet (G_seq k))
    (hact_meas : Measurable (fun p : G × H ↦ (p.2 : G)⁻¹ * p.1))
    (hf : Integrable f ((μG.restrict D).prod μH)) :
    Tendsto (fun k ↦ ∫ x in D, ∫ h : H, exhaustionTruncFun G_seq f k (x, h) ∂μH ∂μG)
      atTop (𝓝 (∫ x in D, ∫ h : H, f (x, h) ∂μH ∂μG)) := by
  have hsub : Tendsto
      (fun k ↦ (∫ p, f p ∂((μG.restrict D).prod μH)) -
        ∫ p, exhaustionTailFun G_seq f k p ∂((μG.restrict D).prod μH))
      atTop (𝓝 ((∫ p, f p ∂((μG.restrict D).prod μH)) - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_integral_exhaustionTailFun_zero hmono hcover hG_meas hact_meas hf)
  rw [sub_zero] at hsub
  have hsub' : Tendsto
      (fun k ↦ ∫ p, exhaustionTruncFun G_seq f k p ∂((μG.restrict D).prod μH))
      atTop (𝓝 (∫ p, f p ∂((μG.restrict D).prod μH))) := by
    refine hsub.congr fun k ↦ ?_
    have htrunc := integrable_exhaustionTruncFun hG_meas hact_meas hf k
    have htail := integrable_exhaustionTailFun hG_meas hact_meas hf k
    have hadd :
        (∫ p, exhaustionTruncFun G_seq f k p ∂((μG.restrict D).prod μH)) +
          (∫ p, exhaustionTailFun G_seq f k p ∂((μG.restrict D).prod μH)) =
        ∫ p, f p ∂((μG.restrict D).prod μH) := by
      rw [← integral_add htrunc htail]
      congr 1
      ext p
      exact exhaustionTruncFun_add_tailFun G_seq f k p
    exact sub_eq_of_eq_add hadd.symm
  rw [integral_prod f hf] at hsub'
  refine hsub'.congr fun k ↦ ?_
  exact integral_prod (exhaustionTruncFun G_seq f k)
    (integrable_exhaustionTruncFun hG_meas hact_meas hf k)

end ExhaustionIntegrals

end ExhaustionTail

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete witness on `G = Multiplicative ℤ` with normal subgroup `H = ⊥`, discrete measurable
spaces `⊤`, counting measures, fundamental domain `D = Set.univ`, constant weight `w = 1`,
exhaustion `G_seq k = {x | |Multiplicative.toAdd x| ≤ k}`, and a concrete integrable diagonal
function `v`, jointly inhabiting the hypotheses of both the weighted diagonal Tonelli–Fubini
theorems and the exhaustion dominated-convergence theorems. -/
theorem diagonalIntegral_witness_exists :
    let _ : MeasurableSpace (Multiplicative ℤ) := ⊤
    let _ : MeasurableSpace (⊥ : Subgroup (Multiplicative ℤ)) := ⊤
    let _ : MeasurableSpace (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) := ⊤
    ∃ (μG : Measure (Multiplicative ℤ))
      (μH : Measure (⊥ : Subgroup (Multiplicative ℤ)))
      (μQ : Measure (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))))
      (D : Set (Multiplicative ℤ))
      (w : Multiplicative ℤ → Multiplicative ℤ → ℝ)
      (v : (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) ×
        (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) → ℂ)
      (G_seq : ℕ → Set (Multiplicative ℤ)),
      SigmaFinite μG ∧ SigmaFinite μH ∧ μH.IsInvInvariant ∧
      MeasurePreserving
        (QuotientGroup.mk :
          Multiplicative ℤ → Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)))
        (μG.restrict D) μQ ∧
      (∀ x y, 0 ≤ w x y) ∧
      AEStronglyMeasurable
        (fun p : Multiplicative ℤ × (⊥ : Subgroup (Multiplicative ℤ)) ↦
          w ((p.2 : Multiplicative ℤ)⁻¹ * p.1) p.1)
        ((μG.restrict D).prod μH) ∧
      (∀ x, Integrable (fun h : (⊥ : Subgroup (Multiplicative ℤ)) ↦
        w ((h : Multiplicative ℤ)⁻¹ * x) x) μH) ∧
      (∀ x, ∫ h : (⊥ : Subgroup (Multiplicative ℤ)),
        w ((h : Multiplicative ℤ)⁻¹ * x) x ∂μH = 1) ∧
      (∀ (h : (⊥ : Subgroup (Multiplicative ℤ))) (x y : Multiplicative ℤ),
        w ((h : Multiplicative ℤ) * x) ((h : Multiplicative ℤ) * y) = w x y) ∧
      Integrable (fun q ↦ v (q, q)) μQ ∧
      Monotone G_seq ∧
      (⋃ k, G_seq k = Set.univ) ∧
      (∀ k, MeasurableSet (G_seq k)) ∧
      Measurable
        (fun p : Multiplicative ℤ × (⊥ : Subgroup (Multiplicative ℤ)) ↦
          (p.2 : Multiplicative ℤ)⁻¹ * p.1) ∧
      ∫ q, v (q, q) ∂μQ = 1 := by
  let _mG : MeasurableSpace (Multiplicative ℤ) := ⊤
  let _mH : MeasurableSpace (⊥ : Subgroup (Multiplicative ℤ)) := ⊤
  let _mQ : MeasurableSpace (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) := ⊤
  have _hG_cnt : Countable (Multiplicative ℤ) :=
    Countable.of_equiv ℤ Multiplicative.ofAdd
  have _hH_cnt : Countable (⊥ : Subgroup (Multiplicative ℤ)) := inferInstance
  let μG : Measure (Multiplicative ℤ) := Measure.count
  let μH : Measure (⊥ : Subgroup (Multiplicative ℤ)) := Measure.count
  let mk : Multiplicative ℤ → Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) :=
    QuotientGroup.mk
  let μQ : Measure (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) :=
    Measure.map mk (μG.restrict Set.univ)
  let w : Multiplicative ℤ → Multiplicative ℤ → ℝ := fun _ _ ↦ 1
  let v : (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) ×
      (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) → ℂ :=
    fun p ↦ by classical exact if p.1 = QuotientGroup.mk (1 : Multiplicative ℤ) then 1 else 0
  let G_seq : ℕ → Set (Multiplicative ℤ) :=
    fun k ↦ {x : Multiplicative ℤ | |Multiplicative.toAdd x| ≤ (k : ℤ)}
  have hInv : μH.IsInvInvariant := by
    refine ⟨?_⟩
    ext s hs
    rw [Measure.inv_def, Measure.map_apply measurable_from_top hs]
    have hpre : Inv.inv ⁻¹' s = s := by
      ext ⟨h, hh⟩
      have h1 : h = 1 := Subgroup.mem_bot.mp hh
      subst h1
      rfl
    rw [hpre]
  have hmp : MeasurePreserving mk (μG.restrict Set.univ) μQ :=
    ⟨measurable_from_top, rfl⟩
  have hv_comp : (fun x : Multiplicative ℤ ↦ v (mk x, mk x)) =
      Set.indicator ({1} : Set (Multiplicative ℤ)) (fun _ ↦ (1 : ℂ)) := by
    classical
    ext x
    by_cases hx : x = 1
    · subst hx
      simp [v, mk]
    · simp [v, mk, hx]
  have hv_on : IntegrableOn (fun x : Multiplicative ℤ ↦ v (mk x, mk x)) Set.univ μG := by
    rw [IntegrableOn, Measure.restrict_univ, hv_comp]
    refine (integrableOn_const (hs := ?_)).integrable_indicator (measurableSet_singleton 1)
    simp [μG]
  have hv_int : Integrable (fun q ↦ v (q, q)) μQ :=
    (integrableOn_diag_comp_quotientMk_iff hmp
      (measurable_from_top.aestronglyMeasurable)).mp hv_on
  have hv_eval : ∫ q, v (q, q) ∂μQ = 1 := by
    rw [← setIntegral_diag_comp_quotientMk_eq hmp hv_int.aestronglyMeasurable,
      Measure.restrict_univ, hv_comp, integral_indicator (measurableSet_singleton 1),
      setIntegral_const, Measure.real, Measure.count_singleton]
    simp
  have hw_meas : Measurable
      (fun p : Multiplicative ℤ × (⊥ : Subgroup (Multiplicative ℤ)) ↦
        w ((p.2 : Multiplicative ℤ)⁻¹ * p.1) p.1) :=
    measurable_const
  have hact_meas : Measurable
      (fun p : Multiplicative ℤ × (⊥ : Subgroup (Multiplicative ℤ)) ↦
        (p.2 : Multiplicative ℤ)⁻¹ * p.1) := by
    intro s _
    exact MeasurableSet.of_discrete
  refine ⟨μG, μH, μQ, Set.univ, w, v, G_seq, inferInstance, inferInstance, hInv, hmp,
    fun _ _ ↦ zero_le_one, hw_meas.aestronglyMeasurable,
    fun _ ↦ integrable_const 1, fun _ ↦ ?_, fun _ _ _ ↦ rfl, hv_int, ?_, ?_,
    fun _ ↦ trivial, hact_meas, hv_eval⟩
  · rw [show μH = Measure.dirac (1 : (⊥ : Subgroup (Multiplicative ℤ))) from
      Subsingleton.count_eq_dirac 1]
    simp [w]
  · intro m n hmn x hx
    exact le_trans hx (Int.ofNat_le.mpr hmn)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, G_seq]
    exact ⟨(Multiplicative.toAdd x).natAbs, le_of_eq (Int.natCast_natAbs _).symm⟩

end NonVacuityWitness

end MeasureTheory
