/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.PositiveDefinite.GaussianRBF
import PaperLib.Statistics.KernelMethod.CharacteristicHSICMercer.BochnerCharacteristicKernel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Gretton's HSIC Independence Criterion, Product Characteristicness, and Unbiased $U$-Statistics

Hilbert--Schmidt independence criterion (`hsic`, `hsicSq`) on measurable, finite-dimensional real
inner-product, and finite spaces, product Bochner spectral measure and characteristicness
(`bochnerMeasure_prodKernel`, `prodKernel_isCharacteristicKernel`,
`hsicProductKernel_zero_iff_indep_charKernels`, `hsic_zero_iff_indep_finite`), and unbiased
order-2 $\mathrm{MMD}^2$ and order-4 $\mathrm{HSIC}$ $U$-statistics (`mmdUStat`, `hsicUStat`) with
permutation invariance, $O(1/n)$ variance bounds, and fourth-moment concentration inequalities.
-/

public section
noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology
namespace PaperLib.Statistics.LauritzenHSICTukey
/-! ### Private Measure-Theoretic and RKHS Bridge Lemmas -/
private lemma isOpenPosMeasure_of_support_eq_univ {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} (h : μ.support = Set.univ) : μ.IsOpenPosMeasure :=
  ⟨fun U hU ⟨x, hx⟩ ↦ by
    have hm : x ∈ μ.support := h ▸ Set.mem_univ x
    rw [Measure.support_eq_forall_isOpen] at hm; exact (hm U hx hU).ne'⟩

private lemma toSignedMeasure_sub_eq_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure = ν.toSignedMeasure ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext E hE; have hE' : μ.toSignedMeasure E = ν.toSignedMeasure E := h ▸ rfl
  simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp hE'

private lemma isPositiveDefiniteSub_ofReal {V : Type*} [NormedAddCommGroup V]
    {ψ : V → ℝ} (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
  TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr ((Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mpr hpd)

private lemma abs_le_eval_zero_of_posSemidef {V : Type*} [NormedAddCommGroup V]
    {ψ : V → ℝ} (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (z : V) : |ψ z| ≤ ψ 0 := by
  simpa only [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs] using
    (isPositiveDefiniteSub_ofReal hpd).norm_apply_le_map_zero_re z

private lemma stronglyMeasurable_kerFun_one_of_continuous {Z H : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {k : Z → Z → ℝ} (hc : Continuous (Function.uncurry k))
    (hker : ∀ x y : Z, RKHS.kernel H x y 1 = k x y) :
    StronglyMeasurable fun x : Z ↦ RKHS.kerFun H x 1 := by
  have hkern : Continuous fun p : Z × Z ↦ RKHS.kernel H p.1 p.2 := by
    rw [show (fun p : Z × Z ↦ RKHS.kernel H p.1 p.2) =
        fun p : Z × Z ↦ k p.1 p.2 • ContinuousLinearMap.id ℝ ℝ from
      funext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [← mul_one v, ← smul_eq_mul, map_smul, hker p.1 p.2]
        simp [smul_eq_mul, mul_comm]]
    exact hc.smul continuous_const
  exact ((ContinuousLinearMap.apply ℝ H 1).continuous.comp
    ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp hkern)).stronglyMeasurable

/-! ### 1. Gretton's HSIC and Product Bochner Independence Characterization -/
section HSICIndependence
section HSICDefs
variable (HXY : Type*) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY] [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ]
  (PXY : Measure (X × Y))
/-- Gretton's **Hilbert–Schmidt Independence Criterion** (`HSIC`) for `PXY` on `X × Y`. -/
def hsic : ℝ := RKHS.mmd HXY PXY ((PXY.map Prod.fst).prod (PXY.map Prod.snd))

/-- Definitional formula for `hsic`. -/
theorem hsic_def :
    hsic HXY PXY = RKHS.mmd HXY PXY ((PXY.map Prod.fst).prod (PXY.map Prod.snd)) := by rw [hsic]

/-- Squared Hilbert–Schmidt Independence Criterion `HSIC² = hsic HXY PXY ^ 2`. -/
def hsicSq : ℝ := hsic HXY PXY ^ 2

/-- Definitional formula for `hsicSq`. -/
theorem hsicSq_def : hsicSq HXY PXY = hsic HXY PXY ^ 2 := by rw [hsicSq]

/-- Nonnegativity of `hsic`. -/
theorem hsic_nonneg : 0 ≤ hsic HXY PXY := RKHS.mmd_nonneg _ _

/-- Nonnegativity of `hsicSq`. -/
theorem hsicSq_nonneg : 0 ≤ hsicSq HXY PXY := sq_nonneg _

/-- `hsicSq HXY PXY = 0 ↔ hsic HXY PXY = 0`. -/
@[simp, grind =] theorem hsicSq_eq_zero_iff : hsicSq HXY PXY = 0 ↔ hsic HXY PXY = 0 :=
  sq_eq_zero_iff
end HSICDefs
/-- Signed-measure kernel quadratic form identity for `hsicSq`. -/
theorem hsicSq_eq_kernelQuadForm {X Y HXY : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY] [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ]
    {k : (X × Y) → (X × Y) → ℝ} (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = k p q)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun p : X × Y ↦ RKHS.kerFun HXY p 1)
    {C : ℝ} (hbdd : ∀ p q : X × Y, |k p q| ≤ C) (PXY : Measure (X × Y)) [IsFiniteMeasure PXY] :
    hsicSq HXY PXY = SignedMeasure.kernelQuadForm k
      (PXY.toSignedMeasure - ((PXY.map Prod.fst).prod (PXY.map Prod.snd)).toSignedMeasure) :=
  mmdSq_eq_signedMeasure_kernelQuadForm hker hmeas hsm hbdd PXY _

/-- Gretton's three-term double-integral expansion of `hsicSq` for `RKHS.prodKernel k₁ k₂`. -/
theorem hsicSq_eq_expectation_formula {X Y HXY : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY] [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ]
    {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hmeas₁ : Measurable (Function.uncurry k₁)) (hmeas₂ : Measurable (Function.uncurry k₂))
    {C₁ C₂ : ℝ} (hbdd₁ : ∀ x x' : X, |k₁ x x'| ≤ C₁) (hbdd₂ : ∀ y y' : Y, |k₂ y y'| ≤ C₂)
    (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = RKHS.prodKernel k₁ k₂ p q)
    (hsm : StronglyMeasurable fun p : X × Y ↦ RKHS.kerFun HXY p 1)
    (PXY : Measure (X × Y)) [IsFiniteMeasure PXY] :
    let PX := PXY.map Prod.fst; let PY := PXY.map Prod.snd
    hsicSq HXY PXY = (∫ p, ∫ q, k₁ p.1 q.1 * k₂ p.2 q.2 ∂PXY ∂PXY) -
      2 * (∫ p, (∫ x', k₁ p.1 x' ∂PX) * (∫ y', k₂ p.2 y' ∂PY) ∂PXY) +
      (∫ x, ∫ x', k₁ x x' ∂PX ∂PX) * (∫ y, ∫ y', k₂ y y' ∂PY ∂PY) := by
  intro PX PY; let ν : Measure (X × Y) := PX.prod PY
  have hm : Measurable (Function.uncurry (RKHS.prodKernel k₁ k₂)) := by
    rw [show Function.uncurry (RKHS.prodKernel k₁ k₂) = fun p ↦ k₁ p.1.1 p.2.1 * k₂ p.1.2 p.2.2
      from funext fun p ↦ RKHS.prodKernel_apply k₁ k₂ p.1 p.2]
    exact (hmeas₁.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hmeas₂.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hb (p q : X × Y) : |RKHS.prodKernel k₁ k₂ p q| ≤ C₁ * C₂ := by
    rw [RKHS.prodKernel_apply, abs_mul]
    exact mul_le_mul (hbdd₁ _ _) (hbdd₂ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hbdd₁ p.1 q.1))
  have hν_in (p : X × Y) : (∫ q : X × Y, RKHS.prodKernel k₁ k₂ p q ∂ν) =
      (∫ x', k₁ p.1 x' ∂PX) * (∫ y', k₂ p.2 y' ∂PY) := by
    simp only [RKHS.prodKernel_apply]; exact integral_prod_mul (k₁ p.1) (k₂ p.2)
  have hthird : (∫ q, ∫ p, RKHS.prodKernel k₁ k₂ q p ∂PXY ∂ν) =
      ∫ p, ∫ q, RKHS.prodKernel k₁ k₂ p q ∂ν ∂PXY :=
    (integral_congr_ae (ae_of_all _ fun q ↦ integral_congr_ae (ae_of_all _ fun p ↦ by
      simpa only [← hker, star_trivial] using
        (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1.isHermitian.apply p q))).trans
      (integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable (C₁ * C₂)
        (ae_of_all _ fun z ↦ hb z.1 z.2))).symm
  rw [hsicSq_eq_kernelQuadForm hker hm hsm hb PXY,
    SignedMeasure.kernelQuadForm_toSignedMeasure_sub hm hb PXY ν, hthird,
    show (∫ p, ∫ q, RKHS.prodKernel k₁ k₂ p q ∂ν ∂ν) =
      (∫ x, ∫ x', k₁ x x' ∂PX ∂PX) * (∫ y, ∫ y', k₂ y y' ∂PY ∂PY) by
        simp_rw [hν_in]
        exact integral_prod_mul (fun x ↦ ∫ x', k₁ x x' ∂PX) (fun y ↦ ∫ y', k₂ y y' ∂PY)]
  simp_rw [hν_in, RKHS.prodKernel_apply]; ring

/-- Transport of `IsCharacteristicKernel` along a measurable equivalence `e : X ≃ᵐ Y`. -/
theorem isCharacteristicKernel_equiv_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {k : Y → Y → ℝ} (hmeas : Measurable (Function.uncurry k))
    {C : ℝ} (hbdd : ∀ y₁ y₂ : Y, |k y₁ y₂| ≤ C) (hchar : SignedMeasure.IsCharacteristicKernel k) :
    SignedMeasure.IsCharacteristicKernel (fun x₁ x₂ : X ↦ k (e x₁) (e x₂)) := by
  rw [SignedMeasure.isCharacteristicKernel_def]; intro s hs_zero hs_ne
  let j := s.toJordanDecomposition
  have hsd : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  let t : SignedMeasure Y := (j.posPart.map e).toSignedMeasure - (j.negPart.map e).toSignedMeasure
  have ht_zero : SignedMeasure.isZeroMass t := by
    rw [SignedMeasure.isZeroMass_iff]
    have hs0 := (SignedMeasure.isZeroMass_iff s).mp hs_zero; rw [← hsd] at hs0
    simpa [t, measureReal_def, Measure.map_apply e.measurable MeasurableSet.univ] using hs0
  have ht_ne : t ≠ 0 := fun ht0 ↦ hs_ne <| by
    rw [← hsd, toSignedMeasure_sub_eq_iff.mpr
      (e.map_measurableEquiv_injective (toSignedMeasure_sub_eq_iff.mp (sub_eq_zero.mp ht0))),
      sub_self]
  have hmap_dbl (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ y₁, ∫ y₂, k y₁ y₂ ∂(ν.map e) ∂(μ.map e)) = ∫ x₁, ∫ x₂, k (e x₁) (e x₂) ∂ν ∂μ := by
    have hsm_out : AEStronglyMeasurable (fun y₁ : Y ↦ ∫ y₂, k y₁ y₂ ∂(ν.map e)) (μ.map e) :=
      (Integrable.of_bound hmeas.aestronglyMeasurable C
        (ae_of_all _ fun p ↦ hbdd p.1 p.2)).integral_prod_left.aestronglyMeasurable
    rw [integral_map e.measurable.aemeasurable hsm_out]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_map e.measurable.aemeasurable
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  rw [← hsd, SignedMeasure.kernelQuadForm_toSignedMeasure_sub (k := fun x₁ x₂ : X ↦ k (e x₁) (e x₂))
      (hmeas.comp ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd)))
      (fun x₁ x₂ ↦ hbdd (e x₁) (e x₂)) j.posPart j.negPart,
    ← hmap_dbl j.posPart j.posPart, ← hmap_dbl j.negPart j.posPart,
    ← hmap_dbl j.posPart j.negPart, ← hmap_dbl j.negPart j.negPart,
    ← SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd]
  exact (SignedMeasure.isCharacteristicKernel_def k).mp hchar t ht_zero ht_ne

private lemma prodKernel_withLp_posSemidef {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedAddCommGroup V₂]
    {ψ₁ : V₁ → ℝ} {ψ₂ : V₂ → ℝ}
    (hpd₁ : Matrix.PosSemidef fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hpd₂ : Matrix.PosSemidef fun y y' : V₂ ↦ ψ₂ (y - y')) :
    Matrix.PosSemidef fun p q : WithLp 2 (V₁ × V₂) ↦
      ψ₁ (WithLp.ofLp (p - q)).1 * ψ₂ (WithLp.ofLp (p - q)).2 := by
  refine TauCeti.posSemidef_of_support_posSemidef _ ?_ fun x ↦ ?_
  · ext p q
    change ψ₁ (WithLp.ofLp (q - p)).1 * ψ₂ (WithLp.ofLp (q - p)).2 =
      ψ₁ (WithLp.ofLp (p - q)).1 * ψ₂ (WithLp.ofLp (p - q)).2
    rw [WithLp.ofLp_sub, WithLp.ofLp_sub]
    exact congrArg₂ (· * ·) (hpd₁.isHermitian.apply (WithLp.ofLp p).1 (WithLp.ofLp q).1)
      (hpd₂.isHermitian.apply (WithLp.ofLp p).2 (WithLp.ofLp q).2)
  · convert (hpd₁.submatrix (fun i : x.support ↦ (WithLp.ofLp i.1).1)).hadamard
      (hpd₂.submatrix (fun i : x.support ↦ (WithLp.ofLp i.1).2)) using 1
    ext i j
    change ψ₁ (WithLp.ofLp (i.1 - j.1)).1 * ψ₂ (WithLp.ofLp (i.1 - j.1)).2 =
      ψ₁ ((WithLp.ofLp i.1).1 - (WithLp.ofLp j.1).1) * ψ₂ ((WithLp.ofLp i.1).2 -
        (WithLp.ofLp j.1).2)
    rw [WithLp.ofLp_sub]; rfl

section ProductBochner
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [MeasurableSpace V₁] [BorelSpace V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [MeasurableSpace V₂] [BorelSpace V₂]
/-- **Product Bochner Spectral Measure Formula** on `WithLp 2 (V₁ × V₂)`. -/
theorem bochnerMeasure_prodKernel {ψ₁ : V₁ → ℝ} {ψ₂ : V₂ → ℝ}
    (hcont₁ : Continuous ψ₁) (hpd₁ : Matrix.PosSemidef fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hcont₂ : Continuous ψ₂) (hpd₂ : Matrix.PosSemidef fun y y' : V₂ ↦ ψ₂ (y - y')) :
    let Λ₁ := TauCeti.bochnerMeasure fun x : V₁ ↦ (ψ₁ x : ℂ)
    let Λ₂ := TauCeti.bochnerMeasure fun y : V₂ ↦ (ψ₂ y : ℂ)
    TauCeti.bochnerMeasure (fun z : WithLp 2 (V₁ × V₂) ↦
        ((ψ₁ (WithLp.ofLp z).1 * ψ₂ (WithLp.ofLp z).2 : ℝ) : ℂ)) =
          (Λ₁.prod Λ₂).map (WithLp.toLp 2) := by
  intro Λ₁ Λ₂; symm; refine TauCeti.eq_bochnerMeasure ((Λ₁.prod Λ₂).map (WithLp.toLp 2)) fun z ↦ ?_
  rw [← MeasurableEquiv.coe_toLp 2 (V₁ × V₂), integral_map_equiv,
    show (∫ q : V₁ × V₂, TauCeti.fourierAtom z (MeasurableEquiv.toLp 2 (V₁ × V₂) q) ∂(Λ₁.prod Λ₂)) =
      ∫ q : V₁ × V₂, TauCeti.fourierAtom (WithLp.ofLp z).1 q.1 *
        TauCeti.fourierAtom (WithLp.ofLp z).2 q.2 ∂(Λ₁.prod Λ₂) from
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
        simp [TauCeti.fourierAtom_apply, WithLp.prod_inner_apply, mul_add, Complex.exp_add]),
    integral_prod_mul,
    TauCeti.integral_fourierAtom_bochnerMeasure (show Continuous fun x : V₁ ↦ (ψ₁ x : ℂ) from
      Complex.continuous_ofReal.comp hcont₁) (isPositiveDefiniteSub_ofReal hpd₁),
    TauCeti.integral_fourierAtom_bochnerMeasure (show Continuous fun y : V₂ ↦ (ψ₂ y : ℂ) from
      Complex.continuous_ofReal.comp hcont₂) (isPositiveDefiniteSub_ofReal hpd₂),
    Complex.ofReal_mul]

/-- **Product Bochner Characteristicness on `WithLp 2 (V₁ × V₂)`.** -/
theorem prodKernel_withLp_isCharacteristicKernel [Nontrivial V₁] [Nontrivial V₂]
    {ψ₁ : V₁ → ℝ} {ψ₂ : V₂ → ℝ}
    (hcont₁ : Continuous ψ₁) (hpd₁ : Matrix.PosSemidef fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hchar₁ : SignedMeasure.IsCharacteristicKernel fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hcont₂ : Continuous ψ₂) (hpd₂ : Matrix.PosSemidef fun y y' : V₂ ↦ ψ₂ (y - y'))
    (hchar₂ : SignedMeasure.IsCharacteristicKernel fun y y' : V₂ ↦ ψ₂ (y - y')) :
    SignedMeasure.IsCharacteristicKernel
      (fun p q : WithLp 2 (V₁ × V₂) ↦ ψ₁ (WithLp.ofLp (p - q)).1 * ψ₂ (WithLp.ofLp (p - q)).2) := by
  have _ := isOpenPosMeasure_of_support_eq_univ
    ((SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
      hcont₁ hpd₁).mp hchar₁)
  have _ := isOpenPosMeasure_of_support_eq_univ
    ((SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
      hcont₂ hpd₂).mp hchar₂)
  have _ := (WithLp.prod_continuous_toLp 2 V₁ V₂).isOpenPosMeasure_map
    (WithLp.equiv 2 (V₁ × V₂)).symm.surjective
    (μ := (TauCeti.bochnerMeasure fun x : V₁ ↦ (ψ₁ x : ℂ)).prod
      (TauCeti.bochnerMeasure fun y : V₂ ↦ (ψ₂ y : ℂ)))
  exact (SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
    (show Continuous fun z : WithLp 2 (V₁ × V₂) ↦ ψ₁ (WithLp.ofLp z).1 * ψ₂ (WithLp.ofLp z).2 from
      (hcont₁.comp (WithLp.prod_continuous_ofLp 2 V₁ V₂).fst).mul
        (hcont₂.comp (WithLp.prod_continuous_ofLp 2 V₁ V₂).snd))
    (prodKernel_withLp_posSemidef hpd₁ hpd₂)).mpr (by
      rw [bochnerMeasure_prodKernel hcont₁ hpd₁ hcont₂ hpd₂]; exact Measure.support_eq_univ)

/-- **Product Characteristicness on `V₁ × V₂`:** `RKHS.prodKernel` of continuous
translation-invariant PSD characteristic kernels on nontrivial spaces is characteristic. -/
theorem prodKernel_isCharacteristicKernel [Nontrivial V₁] [Nontrivial V₂]
    {ψ₁ : V₁ → ℝ} {ψ₂ : V₂ → ℝ}
    (hcont₁ : Continuous ψ₁) (hpd₁ : Matrix.PosSemidef fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hchar₁ : SignedMeasure.IsCharacteristicKernel fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hcont₂ : Continuous ψ₂) (hpd₂ : Matrix.PosSemidef fun y y' : V₂ ↦ ψ₂ (y - y'))
    (hchar₂ : SignedMeasure.IsCharacteristicKernel fun y y' : V₂ ↦ ψ₂ (y - y')) :
    SignedMeasure.IsCharacteristicKernel
      (RKHS.prodKernel (fun x x' : V₁ ↦ ψ₁ (x - x')) (fun y y' : V₂ ↦ ψ₂ (y - y'))) := by
  have hc : Continuous (Function.uncurry fun p q : WithLp 2 (V₁ × V₂) ↦
      ψ₁ (WithLp.ofLp (p - q)).1 * ψ₂ (WithLp.ofLp (p - q)).2) :=
    let hsub := (WithLp.prod_continuous_ofLp 2 V₁ V₂).comp (continuous_fst.sub continuous_snd)
    (hcont₁.comp hsub.fst).mul (hcont₂.comp hsub.snd)
  have hb (p q : WithLp 2 (V₁ × V₂)) :
      |ψ₁ (WithLp.ofLp (p - q)).1 * ψ₂ (WithLp.ofLp (p - q)).2| ≤ ψ₁ 0 * ψ₂ 0 := by
    rw [abs_mul]; exact mul_le_mul (abs_le_eval_zero_of_posSemidef hpd₁ _)
      (abs_le_eval_zero_of_posSemidef hpd₂ _) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_le_eval_zero_of_posSemidef hpd₁ 0))
  exact (by ext p q; simp [RKHS.prodKernel_apply, WithLp.ofLp_sub] :
      RKHS.prodKernel (fun x x' : V₁ ↦ ψ₁ (x - x')) (fun y y' : V₂ ↦ ψ₂ (y - y')) =
        fun p q : V₁ × V₂ ↦ ψ₁ (WithLp.ofLp (MeasurableEquiv.toLp 2 (V₁ × V₂) p -
          MeasurableEquiv.toLp 2 (V₁ × V₂) q)).1 * ψ₂ (WithLp.ofLp
            (MeasurableEquiv.toLp 2 (V₁ × V₂) p - MeasurableEquiv.toLp 2 (V₁ × V₂) q)).2) ▸
    isCharacteristicKernel_equiv_map (MeasurableEquiv.toLp 2 (V₁ × V₂)) hc.measurable hb
      (prodKernel_withLp_isCharacteristicKernel hcont₁ hpd₁ hchar₁ hcont₂ hpd₂ hchar₂)
end ProductBochner

/-- **General Measurable-Space HSIC Independence Theorem.** -/
theorem hsic_zero_iff_indep_of_isCharacteristicKernel {X Y HXY : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY]
    [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ] {k : (X × Y) → (X × Y) → ℝ}
    (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = k p q)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun p : X × Y ↦ RKHS.kerFun HXY p 1)
    {C : ℝ} (hbdd : ∀ p q : X × Y, |k p q| ≤ C)
    (hchar : SignedMeasure.IsCharacteristicKernel k) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    hsic HXY PXY = 0 ↔ IndepFun Prod.fst Prod.snd PXY ∧
      PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) := by
  let P : ProbabilityMeasure (X × Y) := ⟨PXY, inferInstance⟩
  let Q : ProbabilityMeasure (X × Y) := ⟨(PXY.map Prod.fst).prod (PXY.map Prod.snd), inferInstance⟩
  have hind : IndepFun Prod.fst Prod.snd PXY ↔
    PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; simp
  have hPQ : P = Q ↔ PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) :=
    ProbabilityMeasure.toMeasure_injective.eq_iff.symm
  rw [show hsic HXY PXY = 0 ↔ P = Q from
    mmd_eq_zero_iff_of_characteristicKernel hker hmeas hsm hbdd hchar P Q, hPQ, hind, and_self]

private lemma hsic_zero_iff_indep_of_marginal_eq {X Y HXY : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY]
    [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ] (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (hprod : PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd)) :
    hsic HXY PXY = 0 ↔ IndepFun Prod.fst Prod.snd PXY ∧
      PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) :=
  ⟨fun _ ↦ ⟨(indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simpa [Measure.map_id] using hprod), hprod⟩,
    fun _ ↦ by rw [hsic_def, ← hprod, RKHS.mmd_self]⟩

/-- **HSIC Product-Kernel Independence Characterization (Bochner / Gretton Theorem):**
for continuous translation-invariant PSD characteristic kernels on `V₁, V₂`, `hsic HXY PXY = 0`
iff `Prod.fst ⟂ᵢ[PXY] Prod.snd` and `PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd)`. -/
theorem hsicProductKernel_zero_iff_indep_charKernels {V₁ V₂ HXY : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [MeasurableSpace V₁] [BorelSpace V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [FiniteDimensional ℝ V₂] [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup HXY]
    [InnerProductSpace ℝ HXY] [CompleteSpace HXY] [RKHS ℝ HXY (V₁ × V₂) ℝ]
    {ψ₁ : V₁ → ℝ} {ψ₂ : V₂ → ℝ}
    (hcont₁ : Continuous ψ₁) (hpd₁ : Matrix.PosSemidef fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hchar₁ : SignedMeasure.IsCharacteristicKernel fun x x' : V₁ ↦ ψ₁ (x - x'))
    (hcont₂ : Continuous ψ₂) (hpd₂ : Matrix.PosSemidef fun y y' : V₂ ↦ ψ₂ (y - y'))
    (hchar₂ : SignedMeasure.IsCharacteristicKernel fun y y' : V₂ ↦ ψ₂ (y - y'))
    (hker : ∀ p q : V₁ × V₂, RKHS.kernel HXY p q 1 =
      RKHS.prodKernel (fun x x' ↦ ψ₁ (x - x')) (fun y y' ↦ ψ₂ (y - y')) p q)
    (PXY : Measure (V₁ × V₂)) [IsProbabilityMeasure PXY] :
    hsic HXY PXY = 0 ↔ IndepFun Prod.fst Prod.snd PXY ∧
      PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) := by
  by_cases hV₁ : Nontrivial V₁
  · by_cases hV₂ : Nontrivial V₂
    · have hc : Continuous (Function.uncurry
          (RKHS.prodKernel (fun x x' : V₁ ↦ ψ₁ (x - x')) (fun y y' : V₂ ↦ ψ₂ (y - y')))) := by
        rw [show Function.uncurry
            (RKHS.prodKernel (fun x x' : V₁ ↦ ψ₁ (x - x')) (fun y y' : V₂ ↦ ψ₂ (y - y'))) =
            fun p : (V₁ × V₂) × (V₁ × V₂) ↦ ψ₁ (p.1.1 - p.2.1) * ψ₂ (p.1.2 - p.2.2) from
          funext fun p ↦ RKHS.prodKernel_apply _ _ p.1 p.2]
        exact (hcont₁.comp (continuous_fst.fst.sub continuous_snd.fst)).mul
          (hcont₂.comp (continuous_fst.snd.sub continuous_snd.snd))
      have hb (p q : V₁ × V₂) : |RKHS.prodKernel (fun x x' : V₁ ↦ ψ₁ (x - x'))
          (fun y y' : V₂ ↦ ψ₂ (y - y')) p q| ≤ ψ₁ 0 * ψ₂ 0 := by
        rw [RKHS.prodKernel_apply, abs_mul]
        exact mul_le_mul (abs_le_eval_zero_of_posSemidef hpd₁ _)
          (abs_le_eval_zero_of_posSemidef hpd₂ _) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_le_eval_zero_of_posSemidef hpd₁ 0))
      exact hsic_zero_iff_indep_of_isCharacteristicKernel hker hc.measurable
        (stronglyMeasurable_kerFun_one_of_continuous hc hker) hb
        (prodKernel_isCharacteristicKernel hcont₁ hpd₁ hchar₁ hcont₂ hpd₂ hchar₂) PXY
    · rw [not_nontrivial_iff_subsingleton] at hV₂
      refine hsic_zero_iff_indep_of_marginal_eq PXY (Measure.ext_prod fun {s t} hs _ ↦ ?_)
      rcases Set.eq_empty_or_nonempty t with rfl | ⟨y₀, hy₀⟩; · simp
      rw [(Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y y₀ ▸ hy₀ : t = Set.univ),
        Measure.prod_prod, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
        measure_univ, mul_one, Measure.map_apply measurable_fst hs]; congr 1; ext ⟨a, b⟩; simp
  · rw [not_nontrivial_iff_subsingleton] at hV₁
    refine hsic_zero_iff_indep_of_marginal_eq PXY (Measure.ext_prod fun {s t} _ ht ↦ ?_)
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩; · simp
    rw [(Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x x₀ ▸ hx₀ : s = Set.univ),
      Measure.prod_prod, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ, one_mul, Measure.map_apply measurable_snd ht]; congr 1; ext ⟨a, b⟩; simp

private lemma finite_double_integral_eq_sum {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (f : Z → Z → ℝ) (μ₁ μ₂ : Measure Z)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (∫ x, ∫ y, f x y ∂μ₂ ∂μ₁) = ∑ x : Z, ∑ y : Z, f x y * μ₁.real {x} * μ₂.real {y} := by
  rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul]; ring

private lemma finite_measureReal_univ_eq_sum {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsFiniteMeasure μ] :
    μ.real Set.univ = ∑ z : Z, μ.real {z} := by
  rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun z _ ↦ measurableSet_singleton z),
    show (⋃ z ∈ (Finset.univ : Finset Z), ({z} : Set Z)) = Set.univ by ext; simp]

private lemma finite_abs_le_sum {Z : Type*} [Fintype Z] (k : Z → Z → ℝ) (z z' : Z) :
    |k z z'| ≤ ∑ a : Z, ∑ b : Z, |k a b| :=
  (Finset.single_le_sum (f := fun b : Z ↦ |k z b|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ z')).trans (Finset.single_le_sum (f := fun a : Z ↦ ∑ b : Z, |k a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))

private lemma pos_quadForm_of_isCharacteristicKernel_finite {Z : Type*} [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {k : Z → Z → ℝ}
    (hchar : SignedMeasure.IsCharacteristicKernel k) {v : Z → ℝ} (hsum : ∑ z : Z, v z = 0)
    (hne : v ≠ 0) : 0 < ∑ z : Z, ∑ z' : Z, k z z' * v z * v z' := by
  classical
  let mk (g : Z → ℝ) : Measure Z := Measure.sum fun z : Z ↦ ENNReal.ofReal (g z) • Measure.dirac z
  have hfin (g : Z → ℝ) : IsFiniteMeasure (mk g) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  let μp := mk fun z ↦ max (v z) 0; let μn := mk fun z ↦ max (-v z) 0
  have _ := hfin (fun z ↦ max (v z) 0); have _ := hfin (fun z ↦ max (-v z) 0)
  have hev (z₀ : Z) : (μp.toSignedMeasure - μn.toSignedMeasure) {z₀} = v z₀ := by
    have hs (g : Z → ℝ) : mk g {z₀} = ENNReal.ofReal (g z₀) := by
      rw [Measure.sum_apply _ (measurableSet_singleton z₀), tsum_fintype]; simp [Pi.single_apply]
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton z₀),
      measureReal_def, μp, μn, hs, ENNReal.toReal_ofReal (le_max_right _ _)]
    rw [max_def, max_def]; split_ifs <;> linarith
  have hzm : SignedMeasure.isZeroMass (μp.toSignedMeasure - μn.toSignedMeasure) := by
    rw [SignedMeasure.isZeroMass_iff]
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      finite_measureReal_univ_eq_sum μp, finite_measureReal_univ_eq_sum μn,
        ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun z _ ↦ by simpa using hev z).trans hsum
  have hs_ne : μp.toSignedMeasure - μn.toSignedMeasure ≠ 0 := fun h0 ↦ hne <| funext fun z ↦ by
    simpa [hev z] using congrArg (fun t : SignedMeasure Z ↦ t {z}) h0
  have hpos := (SignedMeasure.isCharacteristicKernel_def k).mp hchar _ hzm hs_ne
  rw [SignedMeasure.kernelQuadForm_toSignedMeasure_sub (measurable_of_finite _)
      (finite_abs_le_sum k) μp μn, finite_double_integral_eq_sum k μp μp,
    finite_double_integral_eq_sum k μn μp, finite_double_integral_eq_sum k μp μn,
    finite_double_integral_eq_sum k μn μn] at hpos
  refine hpos.trans_eq ?_; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
  linear_combination (k z z' * (μp.real {z'} - μn.real {z'})) * (by simpa using hev z :
    μp.real {z} - μn.real {z} = v z) + (k z z' * v z) * (by simpa using hev z' :
    μp.real {z'} - μn.real {z'} = v z')

/-- **Finite-Space HSIC Independence Theorem:** on finite spaces `X, Y`, `hsic HXY PXY = 0` iff
`Prod.fst ⟂ᵢ[PXY] Prod.snd` under any pair of PSD characteristic kernels `k₁, k₂`. -/
theorem hsic_zero_iff_indep_finite {X Y HXY : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY]
    [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ] {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hk₁ : RKHS.IsPsdKernel k₁) (hchar₁ : SignedMeasure.IsCharacteristicKernel k₁)
    (hk₂ : RKHS.IsPsdKernel k₂) (hchar₂ : SignedMeasure.IsCharacteristicKernel k₂)
    (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = RKHS.prodKernel k₁ k₂ p q)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    hsic HXY PXY = 0 ↔ IndepFun Prod.fst Prod.snd PXY ∧
      PXY = (PXY.map Prod.fst).prod (PXY.map Prod.snd) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let ν : Measure (X × Y) := (PXY.map Prod.fst).prod (PXY.map Prod.snd)
  have hind : IndepFun Prod.fst Prod.snd PXY ↔ PXY = ν := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; simp [ν]
  rw [hind, and_self]
  refine ⟨fun hhsic0 ↦ ?_, fun h ↦ by dsimp only [ν] at h; rw [hsic_def, ← h, RKHS.mmd_self]⟩
  let M : X → Y → ℝ := fun x y ↦ PXY.real {(x, y)} - ν.real {(x, y)}
  have hsing (x : X) (y : Y) : ν.real {(x, y)} =
      (PXY.map Prod.fst).real {x} * (PXY.map Prod.snd).real {y} := by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hrow (x : X) : ∑ y : Y, M x y = 0 := by
    have hP : ∑ y : Y, PXY.real {(x, y)} = (PXY.map Prod.fst).real {x} := by
      rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr (by simp [h]))
        (fun y _ ↦ measurableSet_singleton (x, y)), show (⋃ y ∈ (Finset.univ : Finset Y),
        ({(x, y)} : Set (X × Y))) = Prod.fst ⁻¹' {x} by ext ⟨a, b⟩; simp [eq_comm],
        measureReal_def, measureReal_def,
        Measure.map_apply measurable_fst (measurableSet_singleton x)]
    simp only [M, Finset.sum_sub_distrib, hP, hsing, ← Finset.mul_sum,
      ← finite_measureReal_univ_eq_sum, probReal_univ, mul_one, sub_self]
  have hcol (y : Y) : ∑ x : X, M x y = 0 := by
    have hP : ∑ x : X, PXY.real {(x, y)} = (PXY.map Prod.snd).real {y} := by
      rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr (by simp [h]))
        (fun x _ ↦ measurableSet_singleton (x, y)), show (⋃ x ∈ (Finset.univ : Finset X),
        ({(x, y)} : Set (X × Y))) = Prod.snd ⁻¹' {y} by ext ⟨a, b⟩; simp [eq_comm],
        measureReal_def, measureReal_def,
        Measure.map_apply measurable_snd (measurableSet_singleton y)]
    simp only [M, Finset.sum_sub_distrib, hP, hsing, ← Finset.sum_mul,
      ← finite_measureReal_univ_eq_sum, probReal_univ, one_mul, sub_self]
  have hsq0 : hsicSq HXY PXY = 0 := by rw [hsicSq_def, hhsic0, sq, mul_zero]
  rw [hsicSq_eq_kernelQuadForm hker (measurable_of_finite _) StronglyMeasurable.of_discrete
      (finite_abs_le_sum _) PXY, SignedMeasure.kernelQuadForm_toSignedMeasure_sub
      (measurable_of_finite _) (finite_abs_le_sum _) PXY ν,
    finite_double_integral_eq_sum _ PXY PXY, finite_double_integral_eq_sum _ ν PXY,
    finite_double_integral_eq_sum _ PXY ν, finite_double_integral_eq_sum _ ν ν] at hsq0
  have hquad_sum : ∑ p : X × Y, ∑ q : X × Y, RKHS.prodKernel k₁ k₂ p q * M p.1 p.2 * M q.1 q.2 =
      0 := by
    rw [← hsq0]; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by dsimp [M]; ring
  have hK₁ := hk₁.posSemidef_gramMatrix id; have hK₂ := hk₂.posSemidef_gramMatrix id
  let U : Matrix Y Y ℝ := (hK₂.isHermitian.eigenvectorUnitary : Matrix Y Y ℝ)
  let μ := hK₂.isHermitian.eigenvalues
  have hk₂_spec (y y' : Y) : k₂ y y' = ∑ j : Y, μ j * U y j * U y' j := by
    have hs := congrArg (fun A : Matrix Y Y ℝ ↦ A y y') hK₂.isHermitian.spectral_theorem
    simp only [RKHS.gramMatrix_apply, id_eq, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.star_apply, star_trivial, RCLike.ofReal_real_eq_id,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    exact hs.trans (Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [Function.comp_apply, id_eq, U, μ]; ring)
  let w : Y → X → ℝ := fun j x ↦ ∑ y : Y, M x y * U y j
  have hw_sum (j : Y) : ∑ x : X, w j x = 0 :=
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm)).trans
      (Finset.sum_eq_zero fun y _ ↦ by rw [hcol y, zero_mul])
  have hdecomp : ∑ j : Y, μ j * (∑ x : X, ∑ x' : X, k₁ x x' * w j x * w j x') = 0 := by
    rw [← hquad_sum]; simp_rw [Fintype.sum_prod_type, RKHS.prodKernel_apply, hk₂_spec, w,
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_kill (j : Y) (x : X) : μ j * (w j x) ^ 2 = 0 := by
    have hnn (i : Y) : 0 ≤ μ i * (∑ x : X, ∑ x' : X, k₁ x x' * w i x * w i x') :=
      mul_nonneg (hK₂.eigenvalues_nonneg i) (by simpa only [dotProduct, Matrix.mulVec,
        Pi.star_apply, star_trivial, RKHS.gramMatrix_apply, id_eq, Finset.mul_sum, mul_assoc,
        mul_left_comm] using hK₁.dotProduct_mulVec_nonneg (w i))
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hdecomp j
        (Finset.mem_univ j)) with hμ0 | _
    · simp [hμ0]
    · have hw0 : w j = 0 := by
        by_contra hne
        linarith [pos_quadForm_of_isCharacteristicKernel_finite hchar₁ (hw_sum j) hne]
      simp [hw0]
  have hM0 (x : X) : (fun y : Y ↦ M x y) = 0 := by
    by_contra hne; have hpos := pos_quadForm_of_isCharacteristicKernel_finite hchar₂ (hrow x) hne
    have h0 : (∑ y : Y, ∑ y' : Y, k₂ y y' * M x y * M x y') = 0 := by
      simp_rw [hk₂_spec, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun j _ ↦ ?_, Finset.sum_eq_zero fun j _ ↦ hw_kill j x]
      simp_rw [w, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  refine Measure.ext_iff_singleton.mpr fun ⟨x, y⟩ ↦ ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top PXY _) (measure_ne_top ν _)).mp
    (sub_eq_zero.mp (congrFun (hM0 x) y))
end HSICIndependence

/-! ### Private Order-Embedding $U$-Statistic Combinatorics and Moment Bounds -/

section PrivateOrderEmbUStat
private def orderEmbUStat {S : Type*} (d : ℕ) (h : (Fin d → S) → ℝ) {n : ℕ} (x : Fin n → S) : ℝ :=
  ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, h (x ∘ e)

private lemma card_image_inj {d n : ℕ} {f : Fin d → Fin n} (hf : Function.Injective f) :
    (Finset.univ.image f).card = d := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma image_orderEmbOfFin {d n : ℕ} {s : Finset (Fin n)} (hs : s.card = d) :
    Finset.univ.image (s.orderEmbOfFin hs) = s := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

private lemma mul_choose_eq_mul_choose_pred {d n : ℕ} (hd : 1 ≤ d) :
    d * n.choose d = n * (n - 1).choose (d - 1) := by
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
  | succ m =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private lemma choose_pred_eq_real {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n - 1).choose (d - 1) : ℝ) = (d : ℝ) * (n.choose d : ℝ) / (n : ℝ) := by
  have h : (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) = (d : ℝ) * (n.choose d : ℝ) := by
    exact_mod_cast (mul_choose_eq_mul_choose_pred hd).symm
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; linarith

private def orderEmbFinEquivPowersetCard (d n : ℕ) : (Fin d ↪o Fin n) ≃
    {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard d} where
  toFun e := ⟨Finset.univ.image e,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_image_inj e.injective⟩⟩
  invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  left_inv e := (Finset.orderEmbOfFin_unique' (card_image_inj e.injective) fun i ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm
  right_inv s := Subtype.ext (image_orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2)

private lemma card_orderEmbedding_fin (d n : ℕ) : Fintype.card (Fin d ↪o Fin n) = n.choose d := by
  rw [Fintype.card_congr (orderEmbFinEquivPowersetCard d n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_orderEmbedding_mem_range {d n : ℕ} (hd : 1 ≤ d) (x : Fin n) :
    (Finset.univ.filter fun e : Fin d ↪o Fin n ↦ x ∈ Finset.univ.image e).card =
      (n - 1).choose (d - 1) := by
  rw [← show (Finset.univ.erase x : Finset (Fin n)).card = n - 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin],
    ← Finset.card_powersetCard]
  refine Finset.card_nbij (fun e ↦ (Finset.univ.image e).erase x) (fun e he ↦
    Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase x (Finset.subset_univ _), by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, card_image_inj e.injective]⟩))
    (fun e₁ he₁ e₂ he₂ hEq ↦ (orderEmbFinEquivPowersetCard d n).injective <| Subtype.ext <| by
      dsimp only at hEq; change Finset.univ.image e₁ = Finset.univ.image e₂
      rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]) fun t ht ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
  have hx_not : x ∉ t := fun hm ↦ (Finset.mem_erase.mp (ht.1 hm)).1 rfl
  have hc : (insert x t).card = d := by rw [Finset.card_insert_of_notMem hx_not, ht.2]; omega
  exact ⟨(insert x t).orderEmbOfFin hc, Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [image_orderEmbOfFin hc]; exact Finset.mem_insert_self x t⟩),
    by dsimp only; rw [image_orderEmbOfFin hc, Finset.erase_insert hx_not]⟩

private lemma orderEmbUStat_comp_equiv {S : Type*} {d n : ℕ} {h : (Fin d → S) → ℝ}
    (hh : ∀ (e : Equiv.Perm (Fin d)) (y : Fin d → S), h (y ∘ e) = h y)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → S) :
    orderEmbUStat d h (x ∘ σ) = orderEmbUStat d h x := by
  classical
  let P := {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard d}
  let m (τ : Equiv.Perm (Fin n)) (s : P) : P := ⟨s.1.map τ.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp s.2).2⟩⟩
  let Φ : (Fin d ↪o Fin n) ≃ (Fin d ↪o Fin n) := ((orderEmbFinEquivPowersetCard d n).trans
    ⟨m σ, m σ.symm, fun _ ↦ Subtype.ext (by ext; simp [m]),
      fun _ ↦ Subtype.ext (by ext; simp [m])⟩).trans (orderEmbFinEquivPowersetCard d n).symm
  rw [orderEmbUStat, orderEmbUStat]; congr 1
  refine Fintype.sum_equiv Φ (fun e ↦ h ((x ∘ σ) ∘ e)) (fun e ↦ h (x ∘ e)) fun e ↦ ?_
  have himg : Finset.univ.image (σ ∘ e) = Finset.univ.image (Φ e) := by
    have h1 : Finset.univ.image (Φ e) = (Finset.univ.image e).map σ.toEmbedding := by
      change ((orderEmbFinEquivPowersetCard d n) (Φ e)).1 = _
      dsimp only [Φ]; rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
    rw [h1]; ext a; simp [Equiv.eq_symm_apply]
  have hs : (Finset.univ.image (Φ e)).card = d := card_image_inj (Φ e).injective
  let f : Fin d ≃ Finset.univ.image (Φ e) := Equiv.ofBijective
    (fun i ↦ ⟨σ (e i), himg ▸ Finset.mem_image_of_mem (σ ∘ e) (Finset.mem_univ i)⟩)
    ⟨fun _ _ hEq ↦ e.injective (σ.injective (congrArg Subtype.val hEq)), fun ⟨y, hy⟩ ↦ by
      rw [← himg] at hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let π : Equiv.Perm (Fin d) := f.trans ((Finset.univ.image (Φ e)).orderIsoOfFin hs).toEquiv.symm
  have hcomp : (x ∘ σ) ∘ e = (x ∘ Φ e) ∘ π := funext fun i ↦ congrArg x <| by
    have hco (k : Fin d) : (((Finset.univ.image (Φ e)).orderIsoOfFin hs) k).val = Φ e k :=
      congrArg (fun g : Fin d ↪o Fin n ↦ g k)
        (Finset.orderEmbOfFin_unique' hs fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)).symm
    exact ((hco (π i)).symm.trans <| congrArg Subtype.val <|
      ((Finset.univ.image (Φ e)).orderIsoOfFin hs).apply_symm_apply (f i)).symm
  rw [hcomp, hh π (x ∘ Φ e)]

private lemma integral_orderEmbUStat_eq {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hdn : d ≤ n) {h : (Fin d → S) → ℝ} {X : Fin n → Ω → S} {μ : ℝ}
    (hint : ∀ e : Fin d ↪o Fin n, Integrable (fun ω ↦ h (fun i ↦ X (e i) ω)) P)
    (hmean : ∀ e : Fin d ↪o Fin n, ∫ ω, h (fun i ↦ X (e i) ω) ∂P = μ) :
    ∫ ω, orderEmbUStat d h (fun i ↦ X i ω) ∂P = μ := by
  have hne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  simp only [orderEmbUStat, Function.comp_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hint e]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private def overlappingPairs (d n : ℕ) : Finset ((Fin d ↪o Fin n) × (Fin d ↪o Fin n)) :=
  Finset.univ.filter fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)

private lemma card_overlapping_le {d n : ℕ} (hd : 1 ≤ d) (e₁ : Fin d ↪o Fin n) :
    (Finset.univ.filter fun e₂ : Fin d ↪o Fin n ↦
        ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card ≤
      d * (n - 1).choose (d - 1) := by
  classical
  have hsub : (Finset.univ.filter fun e₂ : Fin d ↪o Fin n ↦
      ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) ⊆ Finset.univ.biUnion
        (fun r : Fin d ↦ Finset.univ.filter fun e₂ ↦ e₁ r ∈ Finset.univ.image e₂) := fun e₂ he ↦ by
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv1
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq <|
    (Finset.sum_congr rfl fun r _ ↦ card_orderEmbedding_mem_range hd (e₁ r)).trans
      (by simp [Finset.sum_const])

private lemma card_overlappingPairs_le_mul_choose {d n : ℕ} (hd : 1 ≤ d) :
    (overlappingPairs d n).card ≤ d * n.choose d * (n - 1).choose (d - 1) := by
  rw [show (overlappingPairs d n).card = ∑ e₁ : Fin d ↪o Fin n, (Finset.univ.filter
      fun e₂ : Fin d ↪o Fin n ↦ ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card by
    rw [← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by simp_all [overlappingPairs])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨e₁, e₂⟩ hm ↦ ⟨(e₁, e₂), by simp_all [overlappingPairs], rfl⟩)]
  exact (Finset.sum_le_sum fun e₁ _ ↦ card_overlapping_le hd e₁).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, smul_eq_mul]; ring

private lemma variance_orderEmbUStat_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {X : Fin n → Ω → S} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {h : (Fin d → S) → ℝ} (hh_meas : Measurable h) {V : ℝ}
    (hmem : ∀ e : Fin d ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ X (e i) ω)) 2 P)
    (hV : ∀ e : Fin d ↪o Fin n, Var[fun ω ↦ h (fun i ↦ X (e i) ω); P] ≤ V) :
    Var[fun ω ↦ orderEmbUStat d h (fun i ↦ X i ω); P] ≤ ((d : ℝ) ^ 2 / (n : ℝ)) * V := by
  let Y (e : Fin d ↪o Fin n) (ω : Ω) : ℝ := h fun i ↦ X (e i) ω
  let φ (g : Fin d ↪o Fin n) : (Finset.univ.image g → S) → ℝ :=
    fun u ↦ h fun i ↦ u ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hcov (e f : Fin d ↪o Fin n) (hd' : Disjoint (Finset.univ.image e) (Finset.univ.image f)) :
      cov[Y e, Y f; P] = 0 :=
    ((hX_indep.indepFun_finset _ _ hd' hX_meas).comp
      (hh_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      (hh_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)) :
      (fun ω ↦ φ e (fun s ↦ X s.1 ω)) ⟂ᵢ[P]
        (fun ω ↦ φ f (fun s ↦ X s.1 ω))).covariance_eq_zero (hmem e) (hmem f)
  have hV0 : 0 ≤ V := (variance_nonneg (Y (Fin.castLEOrderEmb hdn)) P).trans (hV _)
  have hsum_var : Var[fun ω ↦ ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤
      (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) ^ 2 * V := by
    let q : (Fin d ↪o Fin n) × (Fin d ↪o Fin n) → Prop :=
      fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
    rw [variance_fun_sum hmem, ← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ q]
    have hzero : (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ q p), cov[Y p.1, Y p.2; P]) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hcov p.1 p.2 (not_not.mp (Finset.mem_filter.mp hp).2)
    rw [hzero, add_zero]
    have hcard : ((overlappingPairs d n).card : ℝ) ≤
        (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) ^ 2 := by
      exact_mod_cast (card_overlappingPairs_le_mul_choose (d := d) (n := n) hd).trans_eq <| by
        rw [mul_choose_eq_mul_choose_pred hd]; ring
    change ∑ p ∈ overlappingPairs d n, cov[Y p.1, Y p.2; P] ≤ _
    refine (Finset.sum_le_sum (g := fun _ ↦ V) fun p _ ↦ ?_).trans
      (by simpa [Finset.sum_const] using mul_le_mul_of_nonneg_right hcard hV0)
    have h0 := variance_nonneg (Y p.1 - Y p.2) P
    rw [variance_sub (hmem p.1) (hmem p.2)] at h0; linarith [hV p.1, hV p.2]
  simp only [orderEmbUStat, Function.comp_def]; rw [variance_const_mul]
  refine (mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)).trans_eq ?_
  rw [choose_pred_eq_real hd (le_trans hd hdn)]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne']

private lemma fin4_bool_matching_or_star : ∀ a01 a02 a03 a12 a13 a23 : Bool,
    (a01 || a02 || a03) → (a01 || a12 || a13) → (a02 || a12 || a23) → (a03 || a13 || a23) →
    (a01 && a23) || (a02 && a13) || (a03 && a12) || (a01 && a02 && a03) ||
      (a01 && a12 && a13) || (a02 && a12 && a23) || (a03 && a13 && a23) := by decide

private lemma fin4_no_isolated_imp_matching_or_star (R : Fin 4 → Fin 4 → Prop)
    (hsym : ∀ a b, R a b → R b a) (hdeg : ∀ i : Fin 4, ∃ j, j ≠ i ∧ R i j) :
    (R 0 1 ∧ R 2 3) ∨ (R 0 2 ∧ R 1 3) ∨ (R 0 3 ∧ R 1 2) ∨ ∃ c : Fin 4, ∀ j, j ≠ c → R c j := by
  classical
  have h := fin4_bool_matching_or_star (decide (R 0 1)) (decide (R 0 2)) (decide (R 0 3))
    (decide (R 1 2)) (decide (R 1 3)) (decide (R 2 3))
    (by obtain ⟨j, _, _⟩ := hdeg 0; fin_cases j <;> simp_all)
    (by obtain ⟨j, _, _⟩ := hdeg 1; fin_cases j <;> simp_all [hsym 1 0])
    (by obtain ⟨j, _, _⟩ := hdeg 2; fin_cases j <;> simp_all [hsym 2 0, hsym 2 1])
    (by obtain ⟨j, _, _⟩ := hdeg 3; fin_cases j <;> simp_all [hsym 3 0, hsym 3 1, hsym 3 2])
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h | h) | h) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨0, fun j _ ↦ by fin_cases j <;> simp_all⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, fun j _ ↦ by fin_cases j <;> simp_all [hsym 0 1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, fun j _ ↦ by fin_cases j <;> simp_all [hsym 0 2, hsym 1 2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, fun j _ ↦ by
      fin_cases j <;> simp_all [hsym 0 3, hsym 1 3, hsym 2 3]⟩))

private def nonIsoFourTuples (d n : ℕ) : Finset (Fin 4 → (Fin d ↪o Fin n)) :=
  Finset.univ.filter fun t ↦
    ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j))

private lemma card_matching_fourTuples_le {d n : ℕ} (hd : 1 ≤ d) (a b c k : Fin 4)
    (hperm : Function.Injective ![a, b, c, k]) :
    (Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
        ¬ Disjoint (Finset.univ.image (t a)) (Finset.univ.image (t b)) ∧
        ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t k))).card ≤
      (d * n.choose d * (n - 1).choose (d - 1)) ^ 2 := by
  have hbij := (Fintype.bijective_iff_injective_and_card ![a, b, c, k]).mpr ⟨hperm, by simp⟩
  refine (Finset.card_le_card_of_injOn (t := overlappingPairs d n ×ˢ overlappingPairs d n)
    (fun t ↦ ((t a, t b), (t c, t k)))
    (fun t ht ↦ by have := (Finset.mem_filter.mp ht).2; simp [overlappingPairs, this])
    (fun _ _ _ _ hEq ↦ funext fun i ↦ by
      obtain ⟨m, rfl⟩ := hbij.2 i; fin_cases m <;> [exact congrArg (·.1.1) hEq;
        exact congrArg (·.1.2) hEq; exact congrArg (·.2.1) hEq; exact congrArg (·.2.2) hEq])).trans
    (by
      rw [Finset.card_product, ← sq]
      exact Nat.pow_le_pow_left (card_overlappingPairs_le_mul_choose hd) 2)

private lemma card_star_fourTuples_le {d n : ℕ} (hd : 1 ≤ d) (c : Fin 4) :
    (Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦ ∀ j, j ≠ c →
        ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))).card ≤
      n.choose d * (d * (n - 1).choose (d - 1)) ^ 3 := by
  classical
  let E := Fin d ↪o Fin n; let J : Finset (Fin 4) := Finset.univ.erase c
  let nbr (e : E) := Finset.univ.filter fun e' : E ↦
    ¬ Disjoint (Finset.univ.image e) (Finset.univ.image e')
  have hJ : J.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c)]; decide
  let S : Finset (Fin 4 → E) := Finset.univ.filter fun t ↦
    ∀ j, j ≠ c → ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin 4 → E ↦ t c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine (Finset.sum_le_sum fun e _ ↦ ((Finset.card_le_card_of_injOn (s := S.filter fun t ↦ t c = e)
    (t := Fintype.piFinset fun _ : J ↦ nbr e) (fun t (j : J) ↦ t j.1)
    (fun t ht ↦ by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, nbr, Finset.mem_filter, Finset.mem_univ,
        true_and]; intro ⟨j, hj⟩; rw [← (Finset.mem_filter.mp ht).2]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2 j (Finset.mem_erase.mp hj).1)
    (fun t₁ ht₁ t₂ ht₂ hEq ↦ funext fun j ↦ by
      by_cases hjc : j = c
      · rw [hjc, (Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2]
      · exact congrFun hEq ⟨j, Finset.mem_erase.mpr ⟨hjc, Finset.mem_univ j⟩⟩)).trans_eq <| by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJ]).trans
    (Nat.pow_le_pow_left (card_overlapping_le hd e) 3)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, smul_eq_mul]

private lemma card_nonIsoFourTuples_div_le_seven {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((nonIsoFourTuples d n).card : ℝ) / (n.choose d : ℝ) ^ 4 ≤ 7 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2 := by
  classical
  have hnat : (nonIsoFourTuples d n).card ≤ 3 * (d * n.choose d * (n - 1).choose (d - 1)) ^ 2 +
      4 * n.choose d * (d * (n - 1).choose (d - 1)) ^ 3 := by
    let M (a b c k : Fin 4) := Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
      ¬ Disjoint (Finset.univ.image (t a)) (Finset.univ.image (t b)) ∧
      ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t k))
    let St (c : Fin 4) := Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
      ∀ j, j ≠ c → ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))
    have hsub : nonIsoFourTuples d n ⊆
        ((M 0 1 2 3 ∪ M 0 2 1 3) ∪ M 0 3 1 2) ∪ Finset.univ.biUnion St := fun t ht ↦ by
      simpa [M, St, or_assoc] using fin4_no_isolated_imp_matching_or_star _
        (fun _ _ h h' ↦ h h'.symm) (Finset.mem_filter.mp ht).2
    have hSt : (Finset.univ.biUnion St).card ≤
        4 * (n.choose d * (d * (n - 1).choose (d - 1)) ^ 3) :=
      (Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun c _ ↦ card_star_fourTuples_le hd c).trans (by simp [Finset.sum_const])
    linarith [Finset.card_le_card hsub, card_matching_fourTuples_le (n := n) hd 0 1 2 3 (by decide),
      card_matching_fourTuples_le (n := n) hd 0 2 1 3 (by decide),
      card_matching_fourTuples_le (n := n) hd 0 3 1 2 (by decide),
      Finset.card_union_le ((M 0 1 2 3 ∪ M 0 2 1 3) ∪ M 0 3 1 2) (Finset.univ.biUnion St),
      Finset.card_union_le (M 0 1 2 3 ∪ M 0 2 1 3) (M 0 3 1 2),
      Finset.card_union_le (M 0 1 2 3) (M 0 2 1 3)]
  have hn : 1 ≤ n := le_trans hd hdn
  have hreal : ((nonIsoFourTuples d n).card : ℝ) ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) * (n.choose d : ℝ) ^ 4 := by
    refine (Nat.cast_le (α := ℝ).mpr hnat).trans_eq ?_
    push_cast; rw [choose_pred_eq_real hd hn]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hd46 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hd) (by decide)
  exact ((div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hdn)) 4)).mpr hreal).trans
    ((add_le_add (by gcongr : 3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2)
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
        (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by decide)))).trans_eq (by ring))

private lemma abs_mul_four_le_avg_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have : |a * b * c * d| = |a * b| * |c * d| := by rw [mul_assoc (a * b), abs_mul]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (|a * b| - |c * d|), sq_abs (a * b), sq_abs (c * d)]

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 4 P) : Integrable (fun ω ↦ (f ω) ^ 4) P := by
  simpa [Real.norm_eq_abs, abs_pow_four] using hf.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)

private lemma integrable_prod_fin4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin 4 → Ω → ℝ} (hf : ∀ k, MemLp (f k) 4 P) :
    Integrable (fun ω ↦ ∏ k : Fin 4, f k ω) P :=
  ((integrable_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hf k)).div_const 4).mono'
    (Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ (hf k).aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, Fin.prod_univ_four, Fin.sum_univ_four]
      simpa only [mul_assoc] using abs_mul_four_le_avg_pow_four (f 0 ω) (f 1 ω) (f 2 ω) (f 3 ω))

private lemma measureReal_abs_orderEmbUStat_sub_ge_le_seven {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ n) {X : Fin n → Ω → S} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {h : (Fin d → S) → ℝ} (hh_meas : Measurable h) {μ M₄ ε : ℝ}
    (hmem : ∀ e : Fin d ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ X (e i) ω)) 4 P)
    (hmean : ∀ e : Fin d ↪o Fin n, ∫ ω, h (fun i ↦ X (e i) ω) ∂P = μ) (hε : 0 < ε)
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ^ 4 ∂P ≤ M₄) :
    P.real {ω | ε ≤ |orderEmbUStat d h (fun i ↦ X i ω) - μ|} ≤
      (7 * (d : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) := by
  let Y (e : Fin d ↪o Fin n) (ω : Ω) : ℝ := h (fun i ↦ X (e i) ω) - μ
  have hY (e) : MemLp (Y e) 4 P := (hmem e).sub (memLp_const μ)
  have hY_mean (e) : ∫ ω, Y e ω ∂P = 0 := by
    rw [integral_sub ((hmem e).integrable (by norm_num)) (integrable_const μ),
      hmean e, integral_const, probReal_univ, one_smul, sub_self]
  have hU_sub (ω : Ω) : orderEmbUStat d h (fun i ↦ X i ω) - μ =
      ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, Y e ω := by
    simp only [orderEmbUStat, Y, Function.comp_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'), one_mul]
  have hmarkov : P.real {ω | ε ≤ |orderEmbUStat d h (fun i ↦ X i ω) - μ|} ≤
      (∫ ω, (orderEmbUStat d h (fun i ↦ X i ω) - μ) ^ 4 ∂P) / ε ^ 4 := by
    have hmemU : MemLp (fun ω ↦ orderEmbUStat d h (fun i ↦ X i ω) - μ) 4 P := by
      simp_rw [hU_sub]; exact (memLp_finsetSum Finset.univ fun e _ ↦ hY e).const_mul _
    have hsub : {ω | ε ≤ |orderEmbUStat d h (fun i ↦ X i ω) - μ|} ⊆
        {ω | ε ^ 4 ≤ (orderEmbUStat d h (fun i ↦ X i ω) - μ) ^ 4} := fun _ hω ↦
      (pow_le_pow_left₀ hε.le hω 4).trans_eq (abs_pow_four _)
    rw [le_div_iff₀ (pow_pos hε 4), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans <|
      mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ by positivity)
        (integrable_pow_four hmemU) (ε ^ 4)
  have hiso (t : Fin 4 → (Fin d ↪o Fin n))
      (ht : ¬ ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
        ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j))) :
      ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P = 0 := by
    push Not at ht; obtain ⟨k₀, hk₀⟩ := ht
    let S₁ := Finset.univ.image (t k₀)
    let S₂ := (Finset.univ.erase k₀).biUnion fun j ↦ Finset.univ.image (t j)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
      exact Finset.disjoint_left.mp (hk₀ j (Finset.mem_erase.mp hj).1) hx1 hxj
    have hg : Measurable fun y : Fin d → S ↦ h y - μ := hh_meas.sub measurable_const
    let F₁ (u : S₁ → S) : ℝ :=
      h (fun i ↦ u ⟨t k₀ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) - μ
    let F₂ (u : S₂ → S) : ℝ := ∏ j ∈ (Finset.univ.erase k₀).attach,
      (h (fun i ↦ u ⟨t j.1 i, Finset.mem_biUnion.mpr
        ⟨j.1, j.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩) - μ)
    have hF₁ : Measurable F₁ := hg.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hF₂ : Measurable F₂ := Finset.measurable_fun_prod _ fun _ _ ↦
      hg.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hind : (fun ω ↦ F₁ (fun s : S₁ ↦ X s.1 ω)) ⟂ᵢ[P] (fun ω ↦ F₂ (fun s : S₂ ↦ X s.1 ω)) :=
      (hX_indep.indepFun_finset S₁ S₂ hdisj hX_meas).comp hF₁ hF₂
    simp_rw [show ∀ ω, ∏ k : Fin 4, Y (t k) ω =
        F₁ (fun s : S₁ ↦ X s.1 ω) * F₂ (fun s : S₂ ↦ X s.1 ω) from fun ω ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      exact congrArg _ (Finset.prod_attach _ fun j ↦ Y (t j) ω).symm]
    rw [hind.integral_fun_mul_eq_mul_integral
        (hF₁.comp (measurable_pi_iff.mpr fun s ↦ hX_meas s.1)).aestronglyMeasurable
        (hF₂.comp (measurable_pi_iff.mpr fun s ↦ hX_meas s.1)).aestronglyMeasurable,
      show ∫ ω, F₁ (fun s : S₁ ↦ X s.1 ω) ∂P = 0 from hY_mean (t k₀), zero_mul]
  have hsum4 : ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 ∂P ≤
      ((nonIsoFourTuples d n).card : ℝ) * M₄ := by
    let Q : (Fin 4 → (Fin d ↪o Fin n)) → Prop := fun t ↦ ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
      ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j))
    simp_rw [show ∀ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 =
        ∑ t : Fin 4 → (Fin d ↪o Fin n), ∏ k : Fin 4, Y (t k) ω from fun ω ↦ by
      rw [Finset.sum_pow' (s := Finset.univ) (f := fun e ↦ Y e ω) 4]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl]
    rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_prod_fin4 (fun k ↦ hY (t k)),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
    have hzero : (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ Q t),
        ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ hiso t (Finset.mem_filter.mp ht).2
    rw [hzero, add_zero]
    change ∑ t ∈ nonIsoFourTuples d n, ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P ≤ _
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    refine (integral_mono (integrable_prod_fin4 fun k ↦ hY (t k))
      ((integrable_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hY (t k))).div_const 4)
      fun ω ↦ (le_abs_self _).trans <| by
        rw [Fin.prod_univ_four, Fin.sum_univ_four]
        simpa only [mul_assoc] using abs_mul_four_le_avg_pow_four
          (Y (t 0) ω) (Y (t 1) ω) (Y (t 2) ω) (Y (t 3) ω)).trans ?_
    rw [integral_div, integral_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hY (t k))]
    exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hM₄ (t k)) (by norm_num))
      |>.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  exact (hmarkov.trans (div_le_div_of_nonneg_right (by
    simp_rw [hU_sub, mul_pow, integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by rw [inv_pow]; ring)).trans
      (mul_le_mul_of_nonneg_right (card_nonIsoFourTuples_div_le_seven hd hdn)
        ((integral_nonneg fun _ ↦ by positivity).trans (hM₄ (Fin.castLEOrderEmb hdn)))))
    (by positivity))).trans_eq (by ring)
end PrivateOrderEmbUStat

/-! ### 2. Unbiased MMD and HSIC $U$-Statistics and Finite-Sample Concentration -/

section UStatConcentration
section MMDUStatDefs
variable {X : Type*} (k : X → X → ℝ)
/-- Symmetric order-2 paired kernel for the unbiased MMD² $U$-statistic. -/
def mmdUStatKernel (z : Fin 2 → X × X) : ℝ :=
  k (z 0).1 (z 1).1 + k (z 0).2 (z 1).2 - k (z 0).1 (z 1).2 - k (z 0).2 (z 1).1

/-- Definitional formula for `mmdUStatKernel`. -/
theorem mmdUStatKernel_def (z : Fin 2 → X × X) : mmdUStatKernel k z =
    k (z 0).1 (z 1).1 + k (z 0).2 (z 1).2 - k (z 0).1 (z 1).2 - k (z 0).2 (z 1).1 := by
  rw [mmdUStatKernel]

/-- Unbiased order-2 MMD² $U$-statistic averaging `mmdUStatKernel k` over `Fin 2 ↪o Fin n`. -/
def mmdUStat {n : ℕ} (z : Fin n → X × X) : ℝ :=
  ((n.choose 2 : ℝ)⁻¹) * ∑ e : Fin 2 ↪o Fin n, mmdUStatKernel k (z ∘ e)

/-- Definitional formula for `mmdUStat`. -/
theorem mmdUStat_def {n : ℕ} (z : Fin n → X × X) :
    mmdUStat k z = ((n.choose 2 : ℝ)⁻¹) * ∑ e : Fin 2 ↪o Fin n, mmdUStatKernel k (z ∘ e) := by
  rw [mmdUStat]
end MMDUStatDefs
/-- Permutation symmetry of `mmdUStatKernel k` whenever `k` is symmetric. -/
theorem mmdUStatKernel_perm {X : Type*} {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    (e : Equiv.Perm (Fin 2)) (z : Fin 2 →
      X × X) : mmdUStatKernel k (z ∘ e) = mmdUStatKernel k z := by
  generalize he0 : e 0 = a; generalize he1 : e 1 = b; fin_cases a <;> fin_cases b
  · exact absurd (e.injective (he0.trans he1.symm)) (by decide)
  · simp [mmdUStatKernel_def, Function.comp_apply, he0, he1]
  · simp only [mmdUStatKernel_def, Function.comp_apply, he0, he1, Fin.mk_one, Fin.mk_zero]
    rw [hk (z 1).1 (z 0).1, hk (z 1).2 (z 0).2, hk (z 1).1 (z 0).2, hk (z 1).2 (z 0).1]; ring
  · exact absurd (e.injective (he0.trans he1.symm)) (by decide)

/-- Permutation invariance of `mmdUStat` whenever `k` is symmetric. -/
theorem mmdUStat_comp_equiv {X : Type*} {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → X × X) : mmdUStat k (z ∘ σ) = mmdUStat k z :=
  orderEmbUStat_comp_equiv (mmdUStatKernel_perm hk) σ z

private lemma measurable_mmdUStatKernel {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hm : Measurable (Function.uncurry k)) : Measurable (mmdUStatKernel k) :=
  let m0 : Measurable fun z : Fin 2 → X × X ↦ z 0 := measurable_pi_apply 0
  let m1 : Measurable fun z : Fin 2 → X × X ↦ z 1 := measurable_pi_apply 1
  (((hm.comp (m0.fst.prodMk m1.fst)).add (hm.comp (m0.snd.prodMk m1.snd))).sub
    (hm.comp (m0.fst.prodMk m1.snd))).sub (hm.comp (m0.snd.prodMk m1.fst))

private lemma abs_mmdUStatKernel_le {X : Type*} {k : X → X → ℝ} {C : ℝ}
    (hb : ∀ x y : X, |k x y| ≤ C) (z : Fin 2 → X × X) : |mmdUStatKernel k z| ≤ 4 * C := by
  rw [mmdUStatKernel_def]
  linarith [abs_sub (k (z 0).1 (z 1).1 + k (z 0).2 (z 1).2 - k (z 0).1 (z 1).2)
      (k (z 0).2 (z 1).1), abs_sub (k (z 0).1 (z 1).1 + k (z 0).2 (z 1).2) (k (z 0).1 (z 1).2),
    abs_add_le (k (z 0).1 (z 1).1) (k (z 0).2 (z 1).2), hb (z 0).1 (z 1).1, hb (z 0).2 (z 1).2,
    hb (z 0).1 (z 1).2, hb (z 0).2 (z 1).1]

private lemma integral_prod_map_kernel {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hb : ∀ x y, |f x y| ≤ C)
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g₁ : A → X) (g₂ : B → Y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (∫ p : A × B, f (g₁ p.1) (g₂ p.2) ∂(μ.prod ν)) = ∫ x, ∫ y, f x y ∂(ν.map g₂) ∂(μ.map g₁) := by
  have hint : Integrable (fun p : A × B ↦ f (g₁ p.1) (g₂ p.2)) (μ.prod ν) :=
    Integrable.of_bound (hf.comp ((hg₁.comp measurable_fst).prodMk
      (hg₂.comp measurable_snd))).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hb _ _)
  have hm_in (x : X) : AEStronglyMeasurable (fun y : Y ↦ f x y) (ν.map g₂) :=
    (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hm_out : AEStronglyMeasurable (fun x : X ↦ ∫ y : Y, f x y ∂(ν.map g₂)) (μ.map g₁) :=
    (Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hb p.1 p.2)).integral_prod_left.aestronglyMeasurable
  rw [integral_prod _ hint]; simp_rw [← integral_map hg₂.aemeasurable (hm_in _)]
  exact (integral_map hg₁.aemeasurable hm_out).symm

private lemma integral_mmdUStatKernel_pi {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (∫ z : Fin 2 → X × X, mmdUStatKernel k z ∂(Measure.pi fun _ : Fin 2 ↦ P.prod Q)) =
      RKHS.mmd H P Q ^ 2 := by
  let PQ := P.prod Q
  rw [((measurePreserving_finTwoArrow PQ).symm MeasurableEquiv.finTwoArrow).map_eq.symm,
    integral_map MeasurableEquiv.finTwoArrow.symm.measurable.aemeasurable
      (measurable_mmdUStatKernel hmeas).aestronglyMeasurable]
  have hi (g₁ g₂ : X × X → X) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
      Integrable (fun p : (X × X) × (X × X) ↦ k (g₁ p.1) (g₂ p.2)) (PQ.prod PQ) :=
    Integrable.of_bound (hmeas.comp ((hg₁.comp measurable_fst).prodMk
      (hg₂.comp measurable_snd))).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hbdd _ _)
  have h1 := hi Prod.fst Prod.fst measurable_fst measurable_fst
  have h2 := hi Prod.snd Prod.snd measurable_snd measurable_snd
  have h3 := hi Prod.fst Prod.snd measurable_fst measurable_snd
  have h4 := hi Prod.snd Prod.fst measurable_snd measurable_fst
  have h12 : Integrable (fun p : (X × X) × (X × X) ↦ k p.1.1 p.2.1 + k p.1.2 p.2.2)
      (PQ.prod PQ) := h1.add h2
  have h123 : Integrable (fun p : (X × X) × (X × X) ↦
      k p.1.1 p.2.1 + k p.1.2 p.2.2 - k p.1.1 p.2.2) (PQ.prod PQ) := h12.sub h3
  rw [show (fun p : (X × X) × (X × X) ↦ mmdUStatKernel k (MeasurableEquiv.finTwoArrow.symm p)) =
      fun p ↦ k p.1.1 p.2.1 + k p.1.2 p.2.2 - k p.1.1 p.2.2 - k p.1.2 p.2.1 from
        funext fun p ↦ by simp [mmdUStatKernel_def],
    integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2,
    integral_prod_map_kernel hmeas hbdd PQ PQ Prod.fst Prod.fst measurable_fst measurable_fst,
    integral_prod_map_kernel hmeas hbdd PQ PQ Prod.snd Prod.snd measurable_snd measurable_snd,
    integral_prod_map_kernel hmeas hbdd PQ PQ Prod.fst Prod.snd measurable_fst measurable_snd,
    integral_prod_map_kernel hmeas hbdd PQ PQ Prod.snd Prod.fst measurable_snd measurable_fst]
  simp only [PQ, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  have hmmd := RKHS.mmd_sq_eq_double_integral (integrable_featureMap_of_bounded hker hsm hbdd P)
    (integrable_featureMap_of_bounded hker hsm hbdd Q)
  simp_rw [hker] at hmmd
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa only [← hker, star_trivial] using
      (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1.isHermitian.apply b a
  have hswap : (∫ x, ∫ y, k x y ∂Q ∂P) = ∫ x, ∫ y, k x y ∂P ∂Q :=
    (integral_integral_swap (Integrable.of_bound hmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ hbdd p.1 p.2))).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hsymm x y)))
  simp_rw [hsymm] at hmmd; linarith

section MMDUStatBounds
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {PΩ : Measure Ω} [IsProbabilityMeasure PΩ]
/-- **Unbiasedness of `mmdUStat`:** for `2 ≤ n` and i.i.d. pairs `Z i ~ P.prod Q`,
`𝔼[mmdUStat k Z] = RKHS.mmd H P Q ^ 2`. -/
theorem integral_mmdUStat_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y) (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1) {C : ℝ}
    (hbdd : ∀ x y : X, |k x y| ≤ C) {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 2 ≤ n) {Z : Fin n → Ω → X × X}
    (hZ_meas : ∀ i : Fin n, Measurable (Z i)) (hZ_indep : iIndepFun Z PΩ)
    (hZ_law : ∀ i : Fin n, PΩ.map (Z i) = P.prod Q) :
    ∫ ω, mmdUStat k (fun i ↦ Z i ω) ∂PΩ = RKHS.mmd H P Q ^ 2 := by
  refine integral_orderEmbUStat_eq hn (fun e ↦ Integrable.of_bound
    ((measurable_mmdUStatKernel hmeas).comp (measurable_pi_iff.mpr fun i ↦
      hZ_meas (e i))).aestronglyMeasurable (4 * C)
    (Filter.Eventually.of_forall fun ω ↦ abs_mmdUStatKernel_le hbdd _)) fun e ↦ ?_
  have hlaw : PΩ.map (fun ω i ↦ Z (e i) ω) = Measure.pi fun _ : Fin 2 ↦ P.prod Q := by
    rw [(hZ_indep.precomp e.injective).map_fun_eq_pi_map fun i ↦ (hZ_meas (e i)).aemeasurable]
    congr 1; funext i; exact hZ_law (e i)
  rw [← integral_map (measurable_pi_iff.mpr fun i ↦ hZ_meas (e i)).aemeasurable
      (measurable_mmdUStatKernel hmeas).aestronglyMeasurable, hlaw]
  exact integral_mmdUStatKernel_pi hker hmeas hsm hbdd P Q

/-- Exact $O(1 / n)$ variance bound for `mmdUStat`. -/
theorem variance_mmdUStat_le {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k))
    {n : ℕ} (hn : 2 ≤ n) {Z : Fin n → Ω → X × X} (hZ_meas : ∀ i : Fin n, Measurable (Z i))
    (hZ_indep : iIndepFun Z PΩ) {V : ℝ}
    (hmem : ∀ e : Fin 2 ↪o Fin n, MemLp (fun ω ↦ mmdUStatKernel k (fun i ↦ Z (e i) ω)) 2 PΩ)
    (hV : ∀ e : Fin 2 ↪o Fin n, Var[fun ω ↦ mmdUStatKernel k (fun i ↦ Z (e i) ω); PΩ] ≤ V) :
    Var[fun ω ↦ mmdUStat k (fun i ↦ Z i ω); PΩ] ≤ ((2 : ℝ) ^ 2 / (n : ℝ)) * V :=
  variance_orderEmbUStat_le (by norm_num) hn hZ_meas hZ_indep
    (measurable_mmdUStatKernel hmeas) hmem hV

/-- Fourth-moment concentration inequality for `mmdUStat`. -/
theorem measureReal_abs_mmdUStat_sub_ge_le {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {n : ℕ} (hn : 2 ≤ n) {Z : Fin n → Ω → X × X}
    (hZ_meas : ∀ i : Fin n, Measurable (Z i)) (hZ_indep : iIndepFun Z PΩ) {μ M₄ ε : ℝ}
    (hε : 0 < ε)
    (hmem : ∀ e : Fin 2 ↪o Fin n, MemLp (fun ω ↦ mmdUStatKernel k (fun i ↦ Z (e i) ω)) 4 PΩ)
    (hmean : ∀ e : Fin 2 ↪o Fin n, ∫ ω, mmdUStatKernel k (fun i ↦ Z (e i) ω) ∂PΩ = μ)
    (hM₄ : ∀ e : Fin 2 ↪o Fin n, ∫ ω, (mmdUStatKernel k (fun i ↦ Z (e i) ω) - μ) ^ 4 ∂PΩ ≤ M₄) :
    PΩ.real {ω | ε ≤ |mmdUStat k (fun i ↦ Z i ω) - μ|} ≤
      (7 * (2 : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) :=
  measureReal_abs_orderEmbUStat_sub_ge_le_seven (by norm_num) hn
    hZ_meas hZ_indep (measurable_mmdUStatKernel hmeas) hmem hmean hε hM₄
end MMDUStatBounds

section HSICUStatDefs
variable {X Y : Type*} (k₁ : X → X → ℝ) (k₂ : Y → Y → ℝ)
/-- Unsymmetrized order-4 HSIC kernel on `Fin 4 → X × Y`. -/
def hsicOrderedKernel (z : Fin 4 → X × Y) : ℝ :=
  k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 1).2 -
    2 * (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 2).2) + k₁ (z 0).1 (z 1).1 * k₂ (z 2).2 (z 3).2

/-- Definitional formula for `hsicOrderedKernel`. -/
theorem hsicOrderedKernel_def (z : Fin 4 → X × Y) : hsicOrderedKernel k₁ k₂ z =
    k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 1).2 - 2 * (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 2).2) +
      k₁ (z 0).1 (z 1).1 * k₂ (z 2).2 (z 3).2 := by rw [hsicOrderedKernel]

/-- Gretton's permutation-symmetrized order-4 HSIC $U$-statistic kernel. -/
def hsicUStatKernel (z : Fin 4 → X × Y) : ℝ :=
  ((24 : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin 4), hsicOrderedKernel k₁ k₂ (z ∘ σ)

/-- Definitional formula for `hsicUStatKernel`. -/
theorem hsicUStatKernel_def (z : Fin 4 → X × Y) : hsicUStatKernel k₁ k₂ z =
    ((24 : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin 4), hsicOrderedKernel k₁ k₂ (z ∘ σ) := by
  rw [hsicUStatKernel]

/-- `hsicUStatKernel k₁ k₂` is unconditionally permutation-symmetric. -/
theorem hsicUStatKernel_perm (e : Equiv.Perm (Fin 4)) (z : Fin 4 → X × Y) :
    hsicUStatKernel k₁ k₂ (z ∘ e) = hsicUStatKernel k₁ k₂ z := by
  simp only [hsicUStatKernel_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun _ ↦ rfl

/-- Gretton's unbiased symmetric order-4 HSIC $U$-statistic over `Fin 4 ↪o Fin n`. -/
def hsicUStat {n : ℕ} (z : Fin n → X × Y) : ℝ :=
  ((n.choose 4 : ℝ)⁻¹) * ∑ e : Fin 4 ↪o Fin n, hsicUStatKernel k₁ k₂ (z ∘ e)

/-- Definitional formula for `hsicUStat`. -/
theorem hsicUStat_def {n : ℕ} (z : Fin n → X × Y) : hsicUStat k₁ k₂ z =
    ((n.choose 4 : ℝ)⁻¹) * ∑ e : Fin 4 ↪o Fin n, hsicUStatKernel k₁ k₂ (z ∘ e) := by rw [hsicUStat]

/-- Permutation invariance of `hsicUStat`. -/
theorem hsicUStat_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → X × Y) :
    hsicUStat k₁ k₂ (z ∘ σ) = hsicUStat k₁ k₂ z :=
  orderEmbUStat_comp_equiv (hsicUStatKernel_perm k₁ k₂) σ z
end HSICUStatDefs

private lemma measurable_hsicOrderedKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂)) :
    Measurable (hsicOrderedKernel k₁ k₂) :=
  let m (i : Fin 4) : Measurable fun z : Fin 4 → X × Y ↦ z i := measurable_pi_apply i
  have h01 := hm₁.comp ((m 0).fst.prodMk (m 1).fst)
  ((h01.mul (hm₂.comp ((m 0).snd.prodMk (m 1).snd))).sub (measurable_const.mul
    (h01.mul (hm₂.comp ((m 0).snd.prodMk (m 2).snd))))).add
    (h01.mul (hm₂.comp ((m 2).snd.prodMk (m 3).snd)))

private lemma measurable_hsicUStatKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂)) :
    Measurable (hsicUStatKernel k₁ k₂) :=
  measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun σ _ ↦
    (measurable_hsicOrderedKernel hm₁ hm₂).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)))

private lemma abs_hsicOrderedKernel_le {X Y : Type*} {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    {C₁ C₂ : ℝ} (hb₁ : ∀ x x' : X, |k₁ x x'| ≤ C₁) (hb₂ : ∀ y y' : Y, |k₂ y y'| ≤ C₂)
    (z : Fin 4 → X × Y) : |hsicOrderedKernel k₁ k₂ z| ≤ 4 * (C₁ * C₂) := by
  have hb (a b : X) (c d : Y) : |k₁ a b * k₂ c d| ≤ C₁ * C₂ := by
    rw [abs_mul]; exact mul_le_mul (hb₁ a b) (hb₂ c d) (abs_nonneg _)
      ((abs_nonneg _).trans (hb₁ a b))
  have h12 : |2 * (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 2).2)| ≤ 2 * (C₁ * C₂) := by
    rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left (hb _ _ _ _)
      (by norm_num)
  rw [hsicOrderedKernel_def]
  linarith [abs_add_le (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 1).2 -
      2 * (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 2).2)) (k₁ (z 0).1 (z 1).1 * k₂ (z 2).2 (z 3).2),
    abs_sub (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 1).2)
      (2 * (k₁ (z 0).1 (z 1).1 * k₂ (z 0).2 (z 2).2)),
    hb (z 0).1 (z 1).1 (z 0).2 (z 1).2, hb (z 0).1 (z 1).1 (z 2).2 (z 3).2]

private lemma abs_hsicUStatKernel_le {X Y : Type*} {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    {C₁ C₂ : ℝ} (hb₁ : ∀ x x' : X, |k₁ x x'| ≤ C₁) (hb₂ : ∀ y y' : Y, |k₂ y y'| ≤ C₂)
    (z : Fin 4 → X × Y) : |hsicUStatKernel k₁ k₂ z| ≤ 4 * (C₁ * C₂) := by
  rw [hsicUStatKernel_def, abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (Finset.abs_sum_le_sum_abs
      (fun σ : Equiv.Perm (Fin 4) ↦ hsicOrderedKernel k₁ k₂ (z ∘ σ)) Finset.univ).trans
    (Finset.sum_le_sum fun σ _ ↦ abs_hsicOrderedKernel_le hb₁ hb₂ (z ∘ σ))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  norm_num at hsum; linarith

/-- Expectation of `hsicOrderedKernel` under `PXY^{\otimes 4}` equals `hsicSq HXY PXY`. -/
theorem integral_hsicOrderedKernel_pi {X Y HXY : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY] [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ]
    {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x x' : X, |k₁ x x'| ≤ C₁) (hb₂ : ∀ y y' : Y, |k₂ y y'| ≤ C₂)
    (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = RKHS.prodKernel k₁ k₂ p q)
    (hsm : StronglyMeasurable fun p : X × Y ↦ RKHS.kerFun HXY p 1)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    (∫ z : Fin 4 → X × Y, hsicOrderedKernel k₁ k₂ z ∂(Measure.pi fun _ : Fin 4 ↦ PXY)) =
      hsicSq HXY PXY := by
  let Q4 := (X × Y) × (X × Y) × (X × Y) × (X × Y); let P4 := PXY.prod (PXY.prod (PXY.prod PXY))
  rw [((TauCeti.measurePreserving_finFourArrow PXY).symm TauCeti.finFourArrow).map_eq.symm,
    integral_map TauCeti.finFourArrow.symm.measurable.aemeasurable
      (measurable_hsicOrderedKernel hm₁ hm₂).aestronglyMeasurable]
  have hb (a b : X) (c d : Y) : |k₁ a b * k₂ c d| ≤ C₁ * C₂ := by
    rw [abs_mul]; exact mul_le_mul (hb₁ a b) (hb₂ c d) (abs_nonneg _)
      ((abs_nonneg _).trans (hb₁ a b))
  have mki (f : Q4 → ℝ) (hf : Measurable f) (hfb : ∀ p, |f p| ≤ C₁ * C₂) : Integrable f P4 :=
    Integrable.of_bound hf.aestronglyMeasurable (C₁ * C₂) (Filter.Eventually.of_forall hfb)
  have m01 : Measurable fun p : Q4 ↦ k₁ p.1.1 p.2.1.1 :=
    hm₁.comp (measurable_fst.fst.prodMk measurable_snd.fst.fst)
  have hi1 := mki (fun p ↦ k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.1.2)
    (m01.mul (hm₂.comp (measurable_fst.snd.prodMk measurable_snd.fst.snd))) fun _ ↦ hb _ _ _ _
  have hi2 := mki (fun p ↦ k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.2.1.2)
    (m01.mul (hm₂.comp (measurable_fst.snd.prodMk measurable_snd.snd.fst.snd))) fun _ ↦ hb _ _ _ _
  have hi3 := mki (fun p ↦ k₁ p.1.1 p.2.1.1 * k₂ p.2.2.1.2 p.2.2.2.2)
    (m01.mul (hm₂.comp (measurable_snd.snd.fst.snd.prodMk measurable_snd.snd.snd.snd)))
    fun _ ↦ hb _ _ _ _
  have hm1a (x : X) : AEStronglyMeasurable (fun x' : X ↦ k₁ x x') (PXY.map Prod.fst) :=
    (hm₁.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hm2a (y : Y) : AEStronglyMeasurable (fun y' : Y ↦ k₂ y y') (PXY.map Prod.snd) :=
    (hm₂.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have ht1 : (∫ p : Q4, k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.1.2 ∂P4) =
      ∫ p : X × Y, ∫ q : X × Y, k₁ p.1 q.1 * k₂ p.2 q.2 ∂PXY ∂PXY := by
    simpa only [id_eq, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] using
      integral_prod_map_kernel (f := fun p q : X × Y ↦ k₁ p.1 q.1 * k₂ p.2 q.2)
        ((hm₁.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
          (hm₂.comp (measurable_fst.snd.prodMk measurable_snd.snd))) (fun _ _ ↦ hb _ _ _ _)
        PXY (PXY.prod (PXY.prod PXY)) id Prod.fst measurable_id measurable_fst
  have ht2 : (∫ p : Q4, k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.2.1.2 ∂P4) =
      ∫ p : X × Y, (∫ x', k₁ p.1 x' ∂(PXY.map Prod.fst)) *
        (∫ y', k₂ p.2 y' ∂(PXY.map Prod.snd)) ∂PXY := by
    rw [integral_prod _ hi2]; refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
    dsimp only; rw [integral_prod_mul (μ := PXY) (ν := PXY.prod PXY) (fun q : X × Y ↦ k₁ p₁.1 q.1)
        (fun r : (X × Y) × (X × Y) ↦ k₂ p₁.2 r.1.2), integral_map measurable_fst.aemeasurable
      (hm1a p₁.1), integral_fun_fst (fun r : X × Y ↦ k₂ p₁.2 r.2), probReal_univ, one_smul,
      integral_map measurable_snd.aemeasurable (hm2a p₁.2)]
  have ht3 : (∫ p : Q4, k₁ p.1.1 p.2.1.1 * k₂ p.2.2.1.2 p.2.2.2.2 ∂P4) =
      (∫ x, ∫ x', k₁ x x' ∂(PXY.map Prod.fst) ∂(PXY.map Prod.fst)) *
        (∫ y, ∫ y', k₂ y y' ∂(PXY.map Prod.snd) ∂(PXY.map Prod.snd)) := by
    rw [integral_prod _ hi3]
    have hk2 := integral_prod_map_kernel hm₂ hb₂ PXY PXY Prod.snd Prod.snd
      measurable_snd measurable_snd
    rw [show (∫ p₁ : X × Y, ∫ y : (X × Y) × (X × Y) × (X × Y),
          k₁ p₁.1 y.1.1 * k₂ y.2.1.2 y.2.2.2 ∂(PXY.prod (PXY.prod PXY)) ∂PXY) =
        ∫ p₁ : X × Y, (∫ x', k₁ p₁.1 x' ∂(PXY.map Prod.fst)) *
          (∫ y, ∫ y', k₂ y y' ∂(PXY.map Prod.snd) ∂(PXY.map Prod.snd)) ∂PXY from
      integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ by
        dsimp only; rw [integral_prod_mul (μ := PXY) (ν := PXY.prod PXY)
          (fun q₁ : X × Y ↦ k₁ p₁.1 q₁.1) (fun r : (X × Y) × (X × Y) ↦ k₂ r.1.2 r.2.2), hk2,
          integral_map measurable_fst.aemeasurable (hm1a p₁.1)]), integral_mul_const]
    have hsm_out : AEStronglyMeasurable (fun x : X ↦ ∫ x', k₁ x x' ∂(PXY.map Prod.fst))
        (PXY.map Prod.fst) := (Integrable.of_bound hm₁.aestronglyMeasurable C₁
      (Filter.Eventually.of_forall fun p ↦ hb₁ p.1 p.2)).integral_prod_left.aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable hsm_out]
  have hi2' : Integrable (fun p : Q4 ↦ 2 * (k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.2.1.2)) P4 :=
    hi2.const_mul 2
  have hi12 : Integrable (fun p : Q4 ↦ k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.1.2 -
      2 * (k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.2.1.2)) P4 := hi1.sub hi2'
  rw [show (fun p : Q4 ↦ hsicOrderedKernel k₁ k₂ (TauCeti.finFourArrow.symm p)) = fun p ↦
        k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.1.2 - 2 * (k₁ p.1.1 p.2.1.1 * k₂ p.1.2 p.2.2.1.2) +
        k₁ p.1.1 p.2.1.1 * k₂ p.2.2.1.2 p.2.2.2.2 from
      funext fun p ↦ by simp [hsicOrderedKernel_def],
    integral_add hi12 hi3, integral_sub hi1 hi2', integral_const_mul, ht1, ht2, ht3,
    hsicSq_eq_expectation_formula hm₁ hm₂ hb₁ hb₂ hker hsm PXY]

section HSICUStatBounds
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {PΩ : Measure Ω} [IsProbabilityMeasure PΩ]
/-- **Unbiasedness of `hsicUStat`:** for `4 ≤ n` and i.i.d. pairs `Z i ~ PXY`,
`𝔼[hsicUStat k₁ k₂ Z] = hsicSq HXY PXY`. -/
theorem integral_hsicUStat_eq {HXY : Type*} [NormedAddCommGroup HXY] [InnerProductSpace ℝ HXY]
    [CompleteSpace HXY] [RKHS ℝ HXY (X × Y) ℝ] {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x x' : X, |k₁ x x'| ≤ C₁) (hb₂ : ∀ y y' : Y, |k₂ y y'| ≤ C₂)
    (hker : ∀ p q : X × Y, RKHS.kernel HXY p q 1 = RKHS.prodKernel k₁ k₂ p q)
    (hsm : StronglyMeasurable fun p : X × Y ↦ RKHS.kerFun HXY p 1)
    {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY] {n : ℕ} (hn : 4 ≤ n)
    {Z : Fin n → Ω → X × Y} (hZ_meas : ∀ i : Fin n, Measurable (Z i))
    (hZ_indep : iIndepFun Z PΩ) (hZ_law : ∀ i : Fin n, PΩ.map (Z i) = PXY) :
    ∫ ω, hsicUStat k₁ k₂ (fun i ↦ Z i ω) ∂PΩ = hsicSq HXY PXY := by
  refine integral_orderEmbUStat_eq hn (fun e ↦ Integrable.of_bound
    ((measurable_hsicUStatKernel hm₁ hm₂).comp (measurable_pi_iff.mpr fun i ↦
      hZ_meas (e i))).aestronglyMeasurable (4 * (C₁ * C₂))
    (ae_of_all _ fun _ ↦ abs_hsicUStatKernel_le hb₁ hb₂ _)) fun e ↦ ?_
  have hlaw : PΩ.map (fun ω i ↦ Z (e i) ω) = Measure.pi fun _ : Fin 4 ↦ PXY := by
    rw [(hZ_indep.precomp e.injective).map_fun_eq_pi_map fun i ↦ (hZ_meas (e i)).aemeasurable]
    congr 1; funext i; exact hZ_law (e i)
  rw [← integral_map (measurable_pi_iff.mpr fun i ↦ hZ_meas (e i)).aemeasurable
      (measurable_hsicUStatKernel hm₁ hm₂).aestronglyMeasurable, hlaw]
  simp_rw [hsicUStatKernel_def]
  have hperm (σ : Equiv.Perm (Fin 4)) : (∫ z : Fin 4 → X × Y, hsicOrderedKernel k₁ k₂ (z ∘ σ)
      ∂(Measure.pi fun _ : Fin 4 ↦ PXY)) = hsicSq HXY PXY := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin 4 ↦ PXY) σ.toEmbedding
    change (∫ z : Fin 4 → X × Y, hsicOrderedKernel k₁ k₂ (fun i ↦ z (σ.toEmbedding i))
      ∂(Measure.pi fun _ : Fin 4 ↦ PXY)) = hsicSq HXY PXY
    rw [← integral_map hmp.measurable.aemeasurable
        (measurable_hsicOrderedKernel hm₁ hm₂).aestronglyMeasurable, hmp.map_eq]
    exact integral_hsicOrderedKernel_pi hm₁ hm₂ hb₁ hb₂ hker hsm PXY
  rw [integral_const_mul,
    integral_finsetSum (f := fun (σ : Equiv.Perm (Fin 4)) z ↦ hsicOrderedKernel k₁ k₂ (z ∘ σ))
      Finset.univ fun σ _ ↦ Integrable.of_bound ((measurable_hsicOrderedKernel hm₁ hm₂).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))).aestronglyMeasurable
        (4 * (C₁ * C₂)) (ae_of_all _ fun _ ↦ abs_hsicOrderedKernel_le hb₁ hb₂ _)]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num; ring

/-- Exact $O(1 / n)$ variance bound for `hsicUStat`. -/
theorem variance_hsicUStat_le {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂))
    {n : ℕ} (hn : 4 ≤ n) {Z : Fin n → Ω → X × Y} (hZ_meas : ∀ i : Fin n, Measurable (Z i))
    (hZ_indep : iIndepFun Z PΩ) {V : ℝ}
    (hmem : ∀ e : Fin 4 ↪o Fin n, MemLp (fun ω ↦ hsicUStatKernel k₁ k₂ (fun i ↦ Z (e i) ω)) 2 PΩ)
    (hV : ∀ e : Fin 4 ↪o Fin n, Var[fun ω ↦ hsicUStatKernel k₁ k₂ (fun i ↦ Z (e i) ω); PΩ] ≤ V) :
    Var[fun ω ↦ hsicUStat k₁ k₂ (fun i ↦ Z i ω); PΩ] ≤ ((4 : ℝ) ^ 2 / (n : ℝ)) * V :=
  variance_orderEmbUStat_le (by norm_num) hn hZ_meas hZ_indep
    (measurable_hsicUStatKernel hm₁ hm₂) hmem hV

/-- Fourth-moment concentration inequality for `hsicUStat`. -/
theorem measureReal_abs_hsicUStat_sub_ge_le {k₁ : X → X → ℝ} {k₂ : Y → Y → ℝ}
    (hm₁ : Measurable (Function.uncurry k₁)) (hm₂ : Measurable (Function.uncurry k₂))
    {n : ℕ} (hn : 4 ≤ n) {Z : Fin n → Ω → X × Y} (hZ_meas : ∀ i : Fin n, Measurable (Z i))
    (hZ_indep : iIndepFun Z PΩ) {μ M₄ ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ e : Fin 4 ↪o Fin n, MemLp (fun ω ↦ hsicUStatKernel k₁ k₂ (fun i ↦ Z (e i) ω)) 4 PΩ)
    (hmean : ∀ e : Fin 4 ↪o Fin n, ∫ ω, hsicUStatKernel k₁ k₂ (fun i ↦ Z (e i) ω) ∂PΩ = μ)
    (hM₄ : ∀ e : Fin 4 ↪o Fin n,
      ∫ ω, (hsicUStatKernel k₁ k₂ (fun i ↦ Z (e i) ω) - μ) ^ 4 ∂PΩ ≤ M₄) :
    PΩ.real {ω | ε ≤ |hsicUStat k₁ k₂ (fun i ↦ Z i ω) - μ|} ≤
      (7 * (4 : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) :=
  measureReal_abs_orderEmbUStat_sub_ge_le_seven (by norm_num) hn
    hZ_meas hZ_indep (measurable_hsicUStatKernel hm₁ hm₂) hmem hmean hε hM₄
end HSICUStatBounds
/-- Non-vacuity and sharpness witness for `hsicProductKernel_zero_iff_indep_charKernels`:
`hsic = 0` for `(δ 0).prod (δ 0)` and `0 < hsic` for `(1/2) δ_{(0,0)} + (1/2) δ_{(1,1)}`. -/
private theorem hsic_indep_dependent_witness :
    let k : ℝ → ℝ → ℝ := RKHS.gaussianKernel (E := ℝ) 1
    let K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := RKHS.prodKernel k k
    let _ : Fact (RKHS.toOpKernel K).PosSemidef :=
      ⟨((RKHS.isPsdKernel_gaussianKernel (E := ℝ) 1).prod
        (RKHS.isPsdKernel_gaussianKernel (E := ℝ) 1)).posSemidef_toOpKernel⟩
    let HXY := RKHS.OfKernel (RKHS.toOpKernel K)
    let P_indep : Measure (ℝ × ℝ) := (Measure.dirac 0).prod (Measure.dirac 0)
    let P_dep : Measure (ℝ × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0, 0)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1))
    (hsic HXY P_indep = 0 ∧ IndepFun Prod.fst Prod.snd P_indep) ∧
      (0 < hsic HXY P_dep ∧ ¬ IndepFun Prod.fst Prod.snd P_dep) := by
  intro k K _ HXY P_indep P_dep
  let ψ : ℝ → ℝ := fun z ↦ Real.exp (-(1 / 1 ^ 2) * ‖z‖ ^ 2)
  have hker : ∀ p q : ℝ × ℝ, RKHS.kernel HXY p q 1 =
      RKHS.prodKernel (fun x x' : ℝ ↦ ψ (x - x')) (fun y y' : ℝ ↦ ψ (y - y')) p q := fun p q ↦ by
    rw [← RKHS.featureMap_inner_featureMap, RKHS.featureMap_def, RKHS.featureMap_def,
      real_inner_comm, RKHS.inner_kerFun_one_kerFun_one]
    simp [K, k, ψ, RKHS.prodKernel_apply, RKHS.gaussianKernel_def]
  have hc : Continuous ψ := Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hpd : Matrix.PosSemidef fun x y : ℝ ↦ ψ (x - y) :=
    (by ext x y; rw [RKHS.gaussianRBFKernel_apply]; dsimp [ψ]; congr 1; ring :
      (fun x y : ℝ ↦ ψ (x - y)) = RKHS.gaussianRBFKernel (E := ℝ) 1) ▸
      RKHS.posSemidef_gaussianRBFKernel 1
  have hch : SignedMeasure.IsCharacteristicKernel fun x y : ℝ ↦ ψ (x - y) :=
    (by ext x y; exact (RKHS.gaussianKernel_def 1 x y).symm : (fun x y : ℝ ↦ ψ (x - y)) = k) ▸
      gaussianRBF_isCharacteristicKernel one_pos
  have _ : IsProbabilityMeasure P_dep := ⟨by simp [P_dep, ENNReal.inv_two_add_inv_two]⟩
  have hnot_prod : P_dep ≠ (P_dep.map Prod.fst).prod (P_dep.map Prod.snd) := fun heq ↦ by
    have h01 := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {((0 : ℝ), (1 : ℝ))}) heq
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply measurable_fst (measurableSet_singleton 0),
      Measure.map_apply measurable_snd (measurableSet_singleton 1)] at h01
    simp only [P_dep, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply] at h01
    norm_num at h01
  have h0i : hsic HXY P_indep = 0 := by
    rw [hsic_def, show (P_indep.map Prod.fst).prod (P_indep.map Prod.snd) = P_indep by
      simp [P_indep, Measure.map_fst_prod, Measure.map_snd_prod], RKHS.mmd_self]
  have hi := fun (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] ↦
    hsicProductKernel_zero_iff_indep_charKernels hc hpd hch hc hpd hch hker μ
  refine ⟨⟨h0i, ((hi P_indep).mp h0i).1⟩,
    ⟨lt_of_le_of_ne (hsic_nonneg HXY P_dep) fun h0 ↦ hnot_prod ((hi P_dep).mp h0.symm).2,
    fun h ↦ hnot_prod <| (Measure.map_id (μ := P_dep)).symm.trans <|
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mp h⟩⟩
end UStatConcentration
end PaperLib.Statistics.LauritzenHSICTukey
