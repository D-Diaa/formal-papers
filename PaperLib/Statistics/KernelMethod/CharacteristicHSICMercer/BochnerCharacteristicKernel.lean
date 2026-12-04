/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.PositiveDefinite.GaussianRBF
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bochner Characteristic Kernels, Spectral MMD Metricity, and Concrete Witnesses

Harmonic-analytic theory of characteristic reproducing kernels on finite-dimensional real
inner-product spaces and measurable spaces: the signed-measure bridge for `RKHS.mmd`, the
Bochner--Fourier spectral representation of squared MMD, the Sriperumbudur--Gretton--Fukumizu--
Schölkopf--Lanckriet $L^1$ Fourier and spectral-density criteria for characteristic kernels,
concrete characteristic witnesses (Gaussian RBF, Matérn via its inverse-gamma Gaussian scale
mixture, and Laplace via $K_{1/2}$), and non-characteristic sharpness counterexamples. All results
are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Statistics.LauritzenHSICTukey.integrable_featureMap_of_bounded`
* `PaperLib.Statistics.LauritzenHSICTukey.mmdSq_eq_signedMeasure_kernelQuadForm`
* `PaperLib.Statistics.LauritzenHSICTukey.mmd_eq_zero_iff_of_characteristicKernel`
* `PaperLib.Statistics.LauritzenHSICTukey.mmdMetricSpace`
* `PaperLib.Statistics.LauritzenHSICTukey.bochnerCharSpectralMeasure`
* `PaperLib.Statistics.LauritzenHSICTukey.kernelMeanEmbedding_bochnerFourier_mmdFormula`
* `PaperLib.Statistics.LauritzenHSICTukey.strictlyPosFourier_kernelIsCharacteristic`
* `PaperLib.Statistics.LauritzenHSICTukey.strictlyPosSpectralDensity_kernelIsCharacteristic`
* `PaperLib.Statistics.LauritzenHSICTukey.gaussianRBF_isCharacteristicKernel`
* `PaperLib.Statistics.LauritzenHSICTukey.maternProfile_posSemidef`
* `PaperLib.Statistics.LauritzenHSICTukey.maternKernel_isCharacteristicKernel`
* `PaperLib.Statistics.LauritzenHSICTukey.laplaceKernel_isCharacteristicKernel`
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal FourierTransform
  InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics.LauritzenHSICTukey

/-! ### 1. Signed-Measure Bridge for RKHS Maximum Mean Discrepancy -/

private lemma isOpenPosMeasure_of_support_eq_univ {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} (h : μ.support = Set.univ) : μ.IsOpenPosMeasure :=
  ⟨fun U hU ⟨x, hx⟩ ↦ by
    have hmem : x ∈ μ.support := h ▸ Set.mem_univ x
    rw [Measure.support_eq_forall_isOpen] at hmem
    exact (hmem U hx hU).ne'⟩

private lemma toSignedMeasure_sub_eq_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure = ν.toSignedMeasure ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext E hE
  have hE' : μ.toSignedMeasure E = ν.toSignedMeasure E := h ▸ rfl
  simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp hE'

private lemma isPositiveDefiniteSub_ofReal {V : Type*} [NormedAddCommGroup V]
    {ψ : V → ℝ} (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
  TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr
    ((Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mpr hpd)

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
    have heq : (fun p : Z × Z ↦ RKHS.kernel H p.1 p.2) =
        fun p : Z × Z ↦ k p.1 p.2 • ContinuousLinearMap.id ℝ ℝ := by
      refine funext fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_
      calc RKHS.kernel H p.1 p.2 v = RKHS.kernel H p.1 p.2 (v • (1 : ℝ)) := by simp
        _ = v • RKHS.kernel H p.1 p.2 1 := (RKHS.kernel H p.1 p.2).map_smul v 1
        _ = (k p.1 p.2 • ContinuousLinearMap.id ℝ ℝ) v := by
            simp [hker p.1 p.2, smul_eq_mul, mul_comm]
    rw [heq]
    exact hc.smul continuous_const
  have hkerFun : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hkern
  exact ((ContinuousLinearMap.apply ℝ H 1).continuous.comp hkerFun).stronglyMeasurable

section MMDSignedMeasureBridge

variable {X : Type*} [MeasurableSpace X]

/-- Bochner integrability of the canonical feature map `RKHS.featureMap H` against any finite
measure when the kernel is bounded and `x ↦ RKHS.kerFun H x 1` is strongly measurable. -/
theorem integrable_featureMap_of_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (RKHS.featureMap H) μ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hμ : μ = 0 := Subsingleton.elim _ _
    rw [hμ]
    exact integrable_zero_measure
  · have hsm' : StronglyMeasurable (RKHS.featureMap H) := by
      have heq : RKHS.featureMap H = fun x : X ↦ RKHS.kerFun H x 1 := by
        ext x : 1
        exact RKHS.featureMap_def (H := H) x
      rwa [heq]
    refine Integrable.of_bound hsm'.aestronglyMeasurable (Real.sqrt C) ?_
    filter_upwards with x
    have hsq : ‖RKHS.featureMap H x‖ ^ 2 ≤ C := by
      rw [RKHS.norm_featureMap_sq, hker x x]
      exact (le_abs_self _).trans (hbdd x x)
    exact Real.le_sqrt_of_sq_le hsq

/-- **Energy–MMD quadratic-form identity**: for any bounded measurable scalar RKHS `H` with
reproducing kernel `k` and finite measures `P, Q`, `RKHS.mmd H P Q ^ 2` equals the signed-measure
kernel quadratic form on `P.toSignedMeasure - Q.toSignedMeasure`. -/
theorem mmdSq_eq_signedMeasure_kernelQuadForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q ^ 2 =
      SignedMeasure.kernelQuadForm k (P.toSignedMeasure - Q.toSignedMeasure) := by
  have hintP := integrable_featureMap_of_bounded hker hsm hbdd P
  have hintQ := integrable_featureMap_of_bounded hker hsm hbdd Q
  have hmmd := RKHS.mmd_sq_eq_double_integral hintP hintQ
  simp_rw [hker] at hmmd
  have hquad := SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd P Q
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1.isHermitian.apply b a
  have hPP : (∫ y, ∫ x, k x y ∂P ∂P) = ∫ x, ∫ x', k x x' ∂P ∂P := by simp_rw [hsymm]
  have hQQ : (∫ y, ∫ x, k x y ∂Q ∂Q) = ∫ x, ∫ x', k x x' ∂Q ∂Q := by simp_rw [hsymm]
  have hPQ1 : (∫ y, ∫ x, k x y ∂P ∂Q) = ∫ x, ∫ x', k x x' ∂P ∂Q := by simp_rw [hsymm]
  have hPQ2 : (∫ y, ∫ x, k x y ∂P ∂Q) = ∫ x, ∫ y, k x y ∂Q ∂P := by
    have h1 := RKHS.inner_meanEmbedding_eq_double_integral hintP hintQ
    have h2 := RKHS.inner_meanEmbedding_eq_double_integral hintQ hintP
    simp_rw [hker] at h1 h2
    calc (∫ y, ∫ x, k x y ∂P ∂Q)
        = ⟪RKHS.meanEmbedding H P, RKHS.meanEmbedding H Q⟫_ℝ := h1.symm
      _ = ⟪RKHS.meanEmbedding H Q, RKHS.meanEmbedding H P⟫_ℝ := real_inner_comm _ _
      _ = ∫ x, ∫ y, k y x ∂Q ∂P := h2
      _ = ∫ x, ∫ y, k x y ∂Q ∂P := by simp_rw [hsymm]
  linarith [hmmd, hquad, hPP, hQQ, hPQ1, hPQ2]

/-- If `k` is a bounded measurable characteristic kernel represented by `H`, then `RKHS.mmd H`
separates all probability measures on `X`. -/
theorem mmd_eq_zero_iff_of_characteristicKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (hchar : SignedMeasure.IsCharacteristicKernel k) (P Q : ProbabilityMeasure X) :
    RKHS.mmd H (P : Measure X) (Q : Measure X) = 0 ↔ P = Q := by
  refine ⟨fun hmmd0 ↦ ?_, fun hPQ ↦ hPQ ▸ RKHS.mmd_self (H := H) (P : Measure X)⟩
  by_contra hPQ
  have hs_ne : (P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure ≠ 0 := by
    intro hsub0
    have heq_m : (P : Measure X) = (Q : Measure X) :=
      toSignedMeasure_sub_eq_iff.mp (sub_eq_zero.mp hsub0)
    exact hPQ (Subtype.ext heq_m)
  have hs_zero := SignedMeasure.isZeroMass_sub_of_probMeasure P Q
  have hpos := (SignedMeasure.isCharacteristicKernel_def k).mp hchar
    ((P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure) hs_zero hs_ne
  rw [← mmdSq_eq_signedMeasure_kernelQuadForm hker hmeas hsm hbdd (P : Measure X)
    (Q : Measure X), hmmd0] at hpos
  norm_num at hpos

/-- Explicit `MetricSpace (ProbabilityMeasure X)` induced by `RKHS.mmd H` for any bounded
measurable characteristic kernel `k`. -/
@[instance_reducible]
def mmdMetricSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1) {C : ℝ}
    (hbdd : ∀ x y : X, |k x y| ≤ C) (hchar : SignedMeasure.IsCharacteristicKernel k) :
    MetricSpace (ProbabilityMeasure X) where
  dist P Q := RKHS.mmd H (P : Measure X) (Q : Measure X)
  dist_self P := RKHS.mmd_self (H := H) (P : Measure X)
  dist_comm P Q := RKHS.mmd_comm (H := H) (P : Measure X) (Q : Measure X)
  dist_triangle P Q R := RKHS.mmd_triangle (H := H) (P : Measure X) (Q : Measure X) (R : Measure X)
  eq_of_dist_eq_zero {P Q} h0 :=
    (mmd_eq_zero_iff_of_characteristicKernel hker hmeas hsm hbdd hchar P Q).mp h0

/-- Distance formula for `mmdMetricSpace`. -/
theorem mmdMetricSpace_dist_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1) {C : ℝ}
    (hbdd : ∀ x y : X, |k x y| ≤ C) (hchar : SignedMeasure.IsCharacteristicKernel k)
    (P Q : ProbabilityMeasure X) :
    @Dist.dist (ProbabilityMeasure X)
      (mmdMetricSpace hker hmeas hsm hbdd hchar).toDist P Q =
      RKHS.mmd H (P : Measure X) (Q : Measure X) := by
  rw [mmdMetricSpace]
  rfl

end MMDSignedMeasureBridge

/-! ### 2. Bochner Spectral Measure, RKHS Mean Embeddings, and the Fourier MMD Formula -/

section BochnerSpectralMMD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Bochner characteristic spectral measure `Λ_char` associated with `ψ(x - y)`. -/
def bochnerCharSpectralMeasure (ψ : V → ℝ) : Measure V :=
  (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).map fun q : V ↦ (-2 * Real.pi) • q

/-- Definitional formula for `bochnerCharSpectralMeasure`. -/
theorem bochnerCharSpectralMeasure_def (ψ : V → ℝ) : bochnerCharSpectralMeasure ψ =
    (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).map fun q : V ↦ (-2 * Real.pi) • q := by
  rw [bochnerCharSpectralMeasure]

/-- `bochnerCharSpectralMeasure ψ` is a finite Borel measure on `V`. -/
instance isFiniteMeasure_bochnerCharSpectralMeasure (ψ : V → ℝ) :
    IsFiniteMeasure (bochnerCharSpectralMeasure ψ) := by
  rw [bochnerCharSpectralMeasure_def]; infer_instance

/-- The characteristic function of `bochnerCharSpectralMeasure ψ` recovers `(ψ · : ℂ)`. -/
@[simp, grind =]
theorem charFun_bochnerCharSpectralMeasure {ψ : V → ℝ} (hcont : Continuous ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) (z : V) :
    MeasureTheory.charFun (bochnerCharSpectralMeasure ψ) z = (ψ z : ℂ) := by
  rw [bochnerCharSpectralMeasure_def]
  exact congrFun (TauCeti.charFun_map_neg_two_pi_smul_bochnerMeasure
    (Complex.continuous_ofReal.comp hcont) (isPositiveDefiniteSub_ofReal hpd)) z

/-- Full topological support equivalence for `bochnerCharSpectralMeasure`. -/
theorem support_bochnerCharSpectralMeasure_eq_univ_iff (ψ : V → ℝ) :
    (bochnerCharSpectralMeasure ψ).support = Set.univ ↔
      (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ := by
  let e : V ≃ₜ V := Homeomorph.smulOfNeZero (-2 * Real.pi) TauCeti.neg_two_pi_ne_zero
  have hback : ((bochnerCharSpectralMeasure ψ).map fun ω : V ↦ (-2 * Real.pi)⁻¹ • ω) =
      TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ) := by
    rw [bochnerCharSpectralMeasure_def, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable, show ((fun ω : V ↦ (-2 * Real.pi)⁻¹ • ω) ∘
        fun q : V ↦ (-2 * Real.pi) • q) = id from funext fun q ↦ by
          simp only [Function.comp_apply, smul_smul,
            inv_mul_cancel₀ TauCeti.neg_two_pi_ne_zero, one_smul, id_eq], Measure.map_id]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have : (bochnerCharSpectralMeasure ψ).IsOpenPosMeasure := isOpenPosMeasure_of_support_eq_univ hs
    have : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).IsOpenPosMeasure :=
      hback ▸ (continuous_const_smul (-2 * Real.pi)⁻¹).isOpenPosMeasure_map e.symm.surjective
    exact Measure.support_eq_univ
  · have : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).IsOpenPosMeasure :=
      isOpenPosMeasure_of_support_eq_univ hs
    have : (bochnerCharSpectralMeasure ψ).IsOpenPosMeasure :=
      (bochnerCharSpectralMeasure_def ψ).symm ▸
        (continuous_const_smul (-2 * Real.pi)).isOpenPosMeasure_map e.surjective
    exact Measure.support_eq_univ

/-- RKHS mean-embedding norm-squared identity for squared MMD. -/
theorem mmdSq_eq_norm_sub_meanEmbedding_sq {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (P Q : Measure X) :
    RKHS.mmd H P Q ^ 2 = ‖RKHS.meanEmbedding H P - RKHS.meanEmbedding H Q‖ ^ 2 := by
  rw [RKHS.mmd_def]

/-- Signed-measure kernel quadratic form identity for translation-invariant PSD kernels. -/
theorem mmdSq_eq_signedMeasure_kernelQuadForm_of_translationInvariant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y))
    (P Q : Measure V) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q ^ 2 = SignedMeasure.kernelQuadForm (fun x y : V ↦ ψ (x - y))
      (P.toSignedMeasure - Q.toSignedMeasure) :=
  mmdSq_eq_signedMeasure_kernelQuadForm hker
    (hcont.comp (continuous_fst.sub continuous_snd)).measurable
    (stronglyMeasurable_kerFun_one_of_continuous (k := fun x y : V ↦ ψ (x - y))
      (hcont.comp (continuous_fst.sub continuous_snd))
      hker) (fun x y ↦ abs_le_eval_zero_of_posSemidef hpd (x - y)) P Q

omit [FiniteDimensional ℝ V] in
private lemma signedFourierTransform_toSignedMeasure_sub {P Q : Measure V}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (q : V) :
    SignedMeasure.signedFourierTransform (P.toSignedMeasure - Q.toSignedMeasure) q =
      MeasureTheory.charFun P ((-2 * Real.pi) • q) -
        MeasureTheory.charFun Q ((-2 * Real.pi) • q) := by
  let s := P.toSignedMeasure - Q.toSignedMeasure
  let j := s.toJordanDecomposition
  have hmeas_eq : j.posPart + Q = j.negPart + P :=
    toSignedMeasure_sub_eq_iff.mp (by
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
        add_comm j.negPart.toSignedMeasure]
      exact sub_eq_sub_iff_add_eq_add.mp s.toSignedMeasure_toJordanDecomposition)
  have hsum : (∫ x, TauCeti.fourierAtom q x ∂(j.posPart + Q)) =
      ∫ x, TauCeti.fourierAtom q x ∂(j.negPart + P) := by
    rw [hmeas_eq]
  have hi (μ : Measure V) [IsFiniteMeasure μ] := TauCeti.integrable_fourierAtom μ q
  rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)] at hsum
  rw [SignedMeasure.signedFourierTransform_def,
    ← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul (μ := P),
    ← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul (μ := Q)]
  dsimp only [s, j]; linear_combination hsum

/-- **Bochner–Fourier MMD spectral formula (unrescaled `TauCeti.bochnerMeasure` form).** -/
theorem mmdSq_eq_integral_charFun_sub_bochnerMeasure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y))
    (P Q : Measure V) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q ^ 2 = ∫ q : V, ‖MeasureTheory.charFun P ((-2 * Real.pi) • q) -
      MeasureTheory.charFun Q ((-2 * Real.pi) • q)‖ ^ 2
        ∂(TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) := by
  rw [mmdSq_eq_signedMeasure_kernelQuadForm_of_translationInvariant hcont hpd hker P Q,
    SignedMeasure.kernelQuadForm_translationInvariant_eq hcont hpd]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    dsimp only; rw [signedFourierTransform_toSignedMeasure_sub])

/-- **Bochner–Fourier MMD spectral formula (`bochnerCharSpectralMeasure` form).** -/
theorem mmdSq_eq_integral_charFun_sub_bochnerCharSpectralMeasure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y))
    (P Q : Measure V) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q ^ 2 = ∫ ω : V, ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2
      ∂(bochnerCharSpectralMeasure ψ) := by
  have hsm : AEStronglyMeasurable
      (fun ω : V ↦ ‖MeasureTheory.charFun P ω - MeasureTheory.charFun Q ω‖ ^ 2)
      (bochnerCharSpectralMeasure ψ) :=
    (((TauCeti.continuous_charFun_of_opensMeasurableSpace (μ := P)).sub
      (TauCeti.continuous_charFun_of_opensMeasurableSpace (μ :=
        Q))).norm.pow 2).aestronglyMeasurable
  rw [mmdSq_eq_integral_charFun_sub_bochnerMeasure hcont hpd hker P Q,
    bochnerCharSpectralMeasure_def,
    integral_map (continuous_const_smul _).aemeasurable hsm]

/-- **Kernel Mean Embedding Bochner–Fourier MMD Formula** relating `RKHS.mmd H P Q ^ 2` to the
spectral $L^2$ norm of `charFun P - charFun Q` under both spectral measures. -/
theorem kernelMeanEmbedding_bochnerFourier_mmdFormula {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) (P Q : ProbabilityMeasure V) :
    RKHS.mmd H (P : Measure V) (Q : Measure V) ^ 2 =
        ∫ ω : V, ‖MeasureTheory.charFun (P : Measure V) ω -
          MeasureTheory.charFun (Q : Measure V) ω‖ ^ 2 ∂(bochnerCharSpectralMeasure ψ) ∧
      RKHS.mmd H (P : Measure V) (Q : Measure V) ^ 2 =
        ∫ q : V, ‖MeasureTheory.charFun (P : Measure V) ((-2 * Real.pi) • q) -
          MeasureTheory.charFun (Q : Measure V) ((-2 * Real.pi) • q)‖ ^ 2
            ∂(TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) :=
  ⟨mmdSq_eq_integral_charFun_sub_bochnerCharSpectralMeasure hcont hpd hker P Q,
    mmdSq_eq_integral_charFun_sub_bochnerMeasure hcont hpd hker P Q⟩

end BochnerSpectralMMD

/-! ### 3. Strictly Positive Fourier Transforms, Spectral Densities, and Characteristic Kernels -/

section StrictlyPosFourier

private lemma mmd_eq_zero_iff_of_sub {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ψ : V → ℝ} (hc : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hchar : SignedMeasure.IsCharacteristicKernel fun x y : V ↦ ψ (x - y))
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) (P Q : ProbabilityMeasure V) :
    RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q :=
  mmd_eq_zero_iff_of_characteristicKernel hker
    (hc.comp (continuous_fst.sub continuous_snd)).measurable
    (stronglyMeasurable_kerFun_one_of_continuous (k := fun x y : V ↦ ψ (x - y))
      (hc.comp (continuous_fst.sub continuous_snd))
      hker) (fun x y ↦ abs_le_eval_zero_of_posSemidef hpd (x - y)) hchar P Q

/-- Full topological support of `TauCeti.bochnerMeasure` when `0 < (𝓕⁻ ψ ξ).re`. -/
theorem strictlyPosFourierInv_bochnerMeasure_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ := by
  let F : V → ℂ := fun z ↦ (ψ z : ℂ)
  have hpdC := (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mpr hpd
  let μ : Measure V := volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕⁻ F ξ).re
  have _ := isFiniteMeasure_withDensity_ofReal (TauCeti.integrable_fourierInv_of_posSemidef F hpdC
    hint.ofReal (Complex.continuous_ofReal.comp hcont)).re.2
  rw [(TauCeti.eq_bochnerMeasure μ fun v ↦
      (TauCeti.integral_fourierAtom_withDensity_re_fourierInv F hpdC hint.ofReal
        (Complex.continuous_ofReal.comp hcont) v).symm).symm]
  dsimp only [μ, F]
  exact (Measure.support_withDensity_eq (μ := volume)
    (TauCeti.measurable_ofReal_re_fourierInv hint.ofReal).aemeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by simp [hpos ξ])).trans Measure.support_eq_univ

/-- Full topological support of `TauCeti.bochnerMeasure` when `0 < (𝓕 ψ ξ).re`. -/
theorem strictlyPosFourier_bochnerMeasure_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕 (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ := by
  refine strictlyPosFourierInv_bochnerMeasure_support hcont hint hpd fun ξ ↦ ?_
  have heven (z : V) : ψ (-z) = ψ z := by
    simpa only [star_trivial, zero_sub, sub_zero] using hpd.isHermitian.apply z 0
  rw [show 𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ = 𝓕 (fun z : V ↦ (ψ z : ℂ)) ξ by
    rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_neg_eq_self
      (fun v : V ↦ Real.fourierChar (-⟪v, ξ⟫_ℝ) • (ψ v : ℂ)) volume]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [inner_neg_left, neg_neg, heven v])]
  exact hpos ξ

private theorem isCharacteristicKernel_of_support_eq_univ {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ) :
    SignedMeasure.IsCharacteristicKernel fun x y : V ↦ ψ (x - y) := by
  by_cases hV : Nontrivial V
  · exact (SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ
      hcont hpd).mpr hsupp
  · rw [not_nontrivial_iff_subsingleton] at hV
    rw [SignedMeasure.isCharacteristicKernel_def]; intro s hs_zero hs_ne; exfalso; apply hs_ne
    ext E _; rcases Set.eq_empty_or_nonempty E with rfl | ⟨x, hx⟩
    · simp
    · exact (Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx) ▸
        (SignedMeasure.isZeroMass_iff s).mp hs_zero

/-- Characteristicness from strictly positive `L¹` Fourier transform on `V`. -/
theorem strictlyPosFourier_isCharacteristicKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕 (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    SignedMeasure.IsCharacteristicKernel fun x y : V ↦ ψ (x - y) :=
  isCharacteristicKernel_of_support_eq_univ hcont hpd
    (strictlyPosFourier_bochnerMeasure_support hcont hint hpd hpos)

/-- **Sriperumbudur–Gretton–Fukumizu–Schölkopf–Lanckriet $L^1$ Fourier Criterion** yielding full
Bochner support, characteristicness, and MMD metricity on `ProbabilityMeasure V`. -/
theorem strictlyPosFourier_kernelIsCharacteristic.{u}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ψ : V → ℝ} (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕 (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ ∧
      SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ ψ (x - y)) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H V ℝ], (∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) →
        ∀ P Q : ProbabilityMeasure V, RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q :=
  ⟨strictlyPosFourier_bochnerMeasure_support hcont hint hpd hpos,
    strictlyPosFourier_isCharacteristicKernel hcont hint hpd hpos,
    fun _ _ _ _ _ hker P Q ↦ mmd_eq_zero_iff_of_sub hcont hpd
      (strictlyPosFourier_isCharacteristicKernel hcont hint hpd hpos) hker P Q⟩

private lemma integrable_cexp_inner_mul_ofReal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {g : V → ℝ} (hg : Integrable g) (z : V) :
    Integrable (fun ω : V ↦ Complex.exp (Complex.I * (⟪z, ω⟫_ℝ : ℂ)) * (g ω : ℂ)) := by
  have hc : Continuous fun ω : V ↦ Complex.exp (Complex.I * (⟪z, ω⟫_ℝ : ℂ)) := by fun_prop
  exact (Complex.ofRealCLM.integrable_comp hg).bdd_mul (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [show Complex.I * (⟪z, ω⟫_ℝ : ℂ) = ((⟪z, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I])

/-- **Spectral-Density Criterion for Characteristic Kernels.** -/
theorem strictlyPosSpectralDensity_kernelIsCharacteristic.{u}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ψ w : V → ℝ} (hw_pos : ∀ ω : V, 0 < w ω)
    (hw_int : Integrable w)
    (hrep : ∀ z : V, ψ z = ∫ ω : V, (Complex.exp (Complex.I * (⟪z, ω⟫_ℝ : ℂ)) * (w ω : ℂ)).re) :
    Continuous ψ ∧ Matrix.PosSemidef (fun x y : V ↦ ψ (x - y)) ∧
      Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ ∧
      SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ ψ (x - y)) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H V ℝ], (∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) →
        ∀ P Q : ProbabilityMeasure V, RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q := by
  let wS : V → ℝ := fun ω ↦ (w ω + w (-ω)) / 2
  have hwS_pos (ω : V) : 0 < wS ω := by dsimp [wS]; linarith [hw_pos ω, hw_pos (-ω)]
  have hwS_int : Integrable wS := (hw_int.add (hw_int.comp_neg)).div_const 2
  let ν₀ : Measure V := volume.withDensity fun ω ↦ ENNReal.ofReal (wS ω)
  let ν : Measure V := ν₀.map fun ω : V ↦ (-2 * Real.pi)⁻¹ • ω
  have _ : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity_ofReal hwS_int.2
  have _ : IsFiniteMeasure ν := inferInstance
  have hfourier_rep (z : V) : (ψ z : ℂ) = ∫ q : V, TauCeti.fourierAtom z q ∂ν := by
    let e : V → ℂ := fun ω ↦ Complex.exp (Complex.I * (⟪z, ω⟫_ℝ : ℂ))
    have hwc := integrable_cexp_inner_mul_ofReal hw_int z
    have hneg : (∫ ω, e ω * (w (-ω) : ℂ)) = starRingEnd ℂ (∫ ω, e ω * (w ω : ℂ)) := by
      rw [← integral_neg_eq_self (fun ω ↦ e ω * (w (-ω) : ℂ)) volume, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [e, neg_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [show Complex.I * (⟪z, -ω⟫_ℝ : ℂ) = starRingEnd ℂ (Complex.I * (⟪z, ω⟫_ℝ : ℂ)) by
        simp [inner_neg_right, map_mul, Complex.conj_I, Complex.conj_ofReal]]
      simp only [map_mul, Complex.conj_ofReal]
    have hsplit : (fun ω ↦ (ENNReal.ofReal (wS ω)).toReal •
        TauCeti.fourierAtom z ((-2 * Real.pi)⁻¹ • ω)) = fun ω ↦ e ω * (wS ω : ℂ) :=
      funext fun ω ↦ by
        have hpi : (-2 * (Real.pi : ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
        rw [ENNReal.toReal_ofReal (hwS_pos ω).le, Complex.real_smul, TauCeti.fourierAtom_apply,
          real_inner_smul_left, real_inner_comm, show -2 * (Real.pi : ℂ) * Complex.I *
            (((-2 * Real.pi)⁻¹ * ⟪z, ω⟫_ℝ : ℝ) : ℂ) = Complex.I * (⟪z, ω⟫_ℝ : ℂ) by
            push_cast; field_simp [hpi], mul_comm]
    rw [integral_map (continuous_const_smul _).aemeasurable
        (TauCeti.continuous_fourierAtom z).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hwS_int.1.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _, hsplit,
      show (∫ ω, e ω * (wS ω : ℂ)) = ((∫ ω, e ω * (w ω : ℂ)) + ∫ ω, e ω * (w (-ω) : ℂ)) / 2 by
        rw [← integral_add hwc (integrable_cexp_inner_mul_ofReal hw_int.comp_neg z), ← integral_div]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [wS]; push_cast; ring),
      hneg, Complex.add_conj, show ψ z = (∫ ω, e ω * (w ω : ℂ)).re from
        (hrep z).trans (Complex.reCLM.integral_comp_comm hwc)]; push_cast; ring
  have hcpd :=
    TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq ν hfourier_rep
  have hcψ : Continuous ψ :=
    (rfl : ψ = fun z : V ↦ ((ψ z : ℂ)).re) ▸ Complex.continuous_re.comp hcpd.1
  have hpdψ : Matrix.PosSemidef fun x y : V ↦ ψ (x - y) := (Matrix.posSemidef_ofReal_iff
    (𝕜 := ℂ)).mp (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp hcpd.2)
  have _ := isOpenPosMeasure_of_support_eq_univ (by
    rw [show ν₀ = volume.withDensity _ from rfl, Measure.support_withDensity_eq
      hwS_int.1.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun ω ↦ by
        simp [hwS_pos ω]), Measure.support_eq_univ] : ν₀.support = Set.univ)
  have _ : ν.IsOpenPosMeasure := (continuous_const_smul _).isOpenPosMeasure_map
    (Homeomorph.smulOfNeZero (-2 * Real.pi)⁻¹ (inv_ne_zero TauCeti.neg_two_pi_ne_zero)).surjective
  have hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ := by
    rw [← TauCeti.eq_bochnerMeasure ν hfourier_rep]; exact Measure.support_eq_univ
  have hchar := isCharacteristicKernel_of_support_eq_univ hcψ hpdψ hsupp
  exact ⟨hcψ, hpdψ, hsupp, hchar,
    fun _ _ _ _ _ hker P Q ↦ mmd_eq_zero_iff_of_sub hcψ hpdψ hchar hker P Q⟩

/-- Real-cosine spectral-density criterion for characteristic kernels. -/
theorem strictlyPosCosSpectralDensity_kernelIsCharacteristic.{u}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ψ w : V → ℝ} (hw_pos : ∀ ω : V, 0 < w ω)
    (hw_int : Integrable w) (hrep : ∀ z : V, ψ z = ∫ ω : V, Real.cos ⟪z, ω⟫_ℝ * w ω) :
    Continuous ψ ∧ Matrix.PosSemidef (fun x y : V ↦ ψ (x - y)) ∧
      Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ ∧
      SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ ψ (x - y)) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H V ℝ], (∀ x y : V, RKHS.kernel H x y 1 = ψ (x - y)) →
        ∀ P Q : ProbabilityMeasure V, RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q := by
  refine strictlyPosSpectralDensity_kernelIsCharacteristic hw_pos hw_int fun z ↦ ?_
  rw [hrep z]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [show Complex.I * (⟪z, ω⟫_ℝ : ℂ) = ((⟪z, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero])

end StrictlyPosFourier

/-! ### 4. Characteristic Kernel Witnesses (Gaussian RBF, Matérn, Laplace) and Sharpness -/

section ConcreteKernelWitnesses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma gaussianRBF_cos_density_rep {σ : ℝ} (hσ : 0 < σ) :
    let w : V → ℝ := fun ω ↦ ((σ * Real.sqrt Real.pi) / (2 * Real.pi)) ^
      (Module.finrank ℝ V) * Real.exp (-(σ ^ 2 / 4) * ‖ω‖ ^ 2)
    (∀ ω : V, 0 < w ω) ∧ Integrable w ∧
      ∀ z : V, Real.exp (-(1 / σ ^ 2) * ‖z‖ ^ 2) = ∫ ω : V, Real.cos ⟪z, ω⟫_ℝ * w ω := by
  intro w
  have hcexp : Integrable (fun ω : V ↦ Real.exp (-(σ ^ 2 / 4) * ‖ω‖ ^ 2)) :=
    (TauCeti.integrable_cexp_neg_mul_sq_norm (V := V) (c := σ ^ 2 / 4) (by positivity)).norm.congr
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re]
        congr 1; ring)
  refine ⟨fun ω ↦ by dsimp [w]; positivity, hcexp.const_mul _, fun z ↦ ?_⟩
  have hrep := RKHS.gaussianRBFKernel_eq_fourier_cos_integral_finrank hσ z 0
  rw [RKHS.gaussianRBFKernel_apply, sub_zero,
    show -‖z‖ ^ 2 / σ ^ 2 = -(1 / σ ^ 2) * ‖z‖ ^ 2 by ring] at hrep
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hrep, show (fun ξ : V ↦ Real.exp (-Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) *
      Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) = fun ξ : V ↦
      Real.cos ⟪z, (2 * Real.pi) • ξ⟫_ℝ * Real.exp (-(σ ^ 2 / 4) * ‖(2 * Real.pi) • ξ‖ ^ 2) by
    ext ξ; rw [inner_smul_right, norm_smul, Real.norm_of_nonneg h2pi.le, mul_pow,
      show -Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 = -(σ ^ 2 / 4) * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) by ring,
      mul_comm (Real.cos _)], Measure.integral_comp_smul volume
      (fun ω : V ↦ Real.cos ⟪z, ω⟫_ℝ * Real.exp (-(σ ^ 2 / 4) * ‖ω‖ ^ 2)) (2 * Real.pi),
    smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos h2pi _)), ← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp [w]; rw [div_pow]; ring)

/-- **Gaussian RBF Characteristic Kernel Witness:** `RKHS.gaussianKernel σ` (`0 < σ`) is
characteristic. -/
theorem gaussianRBF_isCharacteristicKernel {σ : ℝ} (hσ : 0 < σ) :
    SignedMeasure.IsCharacteristicKernel (RKHS.gaussianKernel (E := V) σ) :=
  (funext fun x ↦ funext fun y ↦ (RKHS.gaussianKernel_def σ x y).symm :
    _ = RKHS.gaussianKernel (E := V) σ) ▸
    let ⟨hp, hi, hr⟩ := gaussianRBF_cos_density_rep (V := V) hσ
    (strictlyPosCosSpectralDensity_kernelIsCharacteristic hp hi hr).2.2.2.1

/-- Full topological support `Set.univ` of the Bochner measure for `exp (-(1 / σ²) * ‖z‖²)`. -/
theorem gaussianRBF_bochnerMeasure_support_eq_univ {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.bochnerMeasure fun z : V ↦ (Real.exp (-(1 / σ ^ 2) * ‖z‖ ^ 2) : ℂ)).support =
      Set.univ :=
  let ⟨hp, hi, hr⟩ := gaussianRBF_cos_density_rep (V := V) hσ
  (strictlyPosCosSpectralDensity_kernelIsCharacteristic hp hi hr).2.2.1

/-- MMD metricity on `ProbabilityMeasure V` for any RKHS realizing `RKHS.gaussianKernel σ`. -/
theorem gaussianRBF_mmd_eq_zero_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {σ : ℝ} (hσ : 0 < σ)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = RKHS.gaussianKernel (E := V) σ x y)
    (P Q : ProbabilityMeasure V) : RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q :=
  mmd_eq_zero_iff_of_sub (ψ := fun z : V ↦ Real.exp (-(1 / σ ^ 2) * ‖z‖ ^ 2))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    ((by ext x y; rw [RKHS.gaussianRBFKernel_apply]; congr 1; ring :
      (fun x y : V ↦ Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2)) =
        RKHS.gaussianRBFKernel (E := V) σ) ▸ RKHS.posSemidef_gaussianRBFKernel σ)
    ((funext fun x ↦ funext fun y ↦ (RKHS.gaussianKernel_def σ x y).symm :
      _ = RKHS.gaussianKernel (E := V) σ) ▸ gaussianRBF_isCharacteristicKernel hσ)
    (fun x y ↦ (hker x y).trans (RKHS.gaussianKernel_def σ x y)) P Q

/-- Positive semidefiniteness of the Matérn kernel `(x, y) ↦ Real.maternProfile ν (a * ‖x - y‖)`
for `0 < ν` and `a : ℝ`, proved via its inverse-gamma Gaussian scale mixture. -/
theorem maternProfile_posSemidef {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    Matrix.PosSemidef fun x y : W ↦ Real.maternProfile ν (a * ‖x - y‖) := by
  refine (TauCeti.posSemidef_iff_finite_sum.{0, _, 0} (R := ℝ)).mpr ⟨fun x y ↦ ?_, fun v c ↦ ?_⟩
  · simp only [star_trivial, norm_sub_rev]
  · simp_rw [star_trivial]
    have hint (i j : _) : IntegrableOn
        (fun t : ℝ ↦ (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) *
          Real.maternMixingDensity ν t) (Ioi 0) :=
      ((Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν (a * ‖v i - v j‖)).const_mul
        (c i * c j)).congr (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
    have hterm (i j : _) : c i * Real.maternProfile ν (a * ‖v i - v j‖) * c j =
        ∫ t in Ioi (0 : ℝ), (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) *
          Real.maternMixingDensity ν t := by
      calc c i * Real.maternProfile ν (a * ‖v i - v j‖) * c j
          = (c i * c j) * ∫ t in Ioi (0 : ℝ),
              Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * Real.maternMixingDensity ν t := by
            rw [Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν]; ring
        _ = ∫ t in Ioi (0 : ℝ), (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) *
              Real.maternMixingDensity ν t := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    simp_rw [hterm]
    have hswap : (∑ i, ∫ t in Ioi (0 : ℝ), ∑ j,
        (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) * Real.maternMixingDensity ν t) =
        ∫ t in Ioi (0 : ℝ), ∑ i, ∑ j,
          (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) * Real.maternMixingDensity ν t :=
      (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
    have hswap1 : (∑ i, ∑ j, ∫ t in Ioi (0 : ℝ),
        (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) * Real.maternMixingDensity ν t) =
        ∫ t in Ioi (0 : ℝ), ∑ i, ∑ j,
          (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) * Real.maternMixingDensity ν t := by
      rw [← hswap]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    rw [hswap1]
    refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hfactor : (∑ i, ∑ j, (c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) *
          Real.maternMixingDensity ν t) =
        (∑ i, ∑ j, c i * Real.exp (-t * (a * ‖v i - v j‖) ^ 2) * c j) *
          Real.maternMixingDensity ν t := by
      simp_rw [← Finset.sum_mul]
    rw [hfactor]
    refine mul_nonneg ?_ (Real.maternMixingDensity_nonneg ν t)
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one]
      have h1 := ((TauCeti.posSemidef_const_one (R := ℝ)).submatrix v).dotProduct_mulVec_nonneg c
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix,
        Matrix.of_apply, one_mul, Finset.mul_sum] at h1
      exact h1
    · have hpsd := (RKHS.isPsdKernel_gaussianKernel (E :=
        W) (Real.sqrt t * a)⁻¹).posSemidef_gramMatrix v
      have hq := hpsd.dotProduct_mulVec_nonneg c
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
        RKHS.gaussianKernel_def, inv_pow, one_div, inv_inv, mul_pow, Real.sq_sqrt ht.le,
        show ∀ i j, -(t * a ^ 2) * ‖v i - v j‖ ^ 2 = -t * (a ^ 2 * ‖v i - v j‖ ^ 2) from
          fun _ _ ↦ by ring, Finset.mul_sum, mul_assoc] using hq

/-- **Matérn Characteristic Kernel Witness:** `fun x y : V ↦ Real.maternProfile ν (a * ‖x - y‖)`
is characteristic for `0 < ν` and `0 < a` via its Gaussian scale mixture. -/
theorem maternKernel_isCharacteristicKernel {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ Real.maternProfile ν (a * ‖x - y‖)) := by
  rw [SignedMeasure.isCharacteristicKernel_def]
  intro s hs_zero hs_ne
  let k : V → V → ℝ := fun x y ↦ Real.maternProfile ν (a * ‖x - y‖)
  let g : ℝ → V → V → ℝ := fun t x y ↦ Real.exp (-max t 0 * (a * ‖x - y‖) ^ 2)
  let ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let j := s.toJordanDecomposition
  have hk_cont : Continuous (Function.uncurry k) :=
    (Real.continuous_maternProfile hν).comp
      (continuous_const.mul (continuous_fst.sub continuous_snd).norm)
  have hmix_int (μ₁ μ₂ : Measure V) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
      Integrable (fun p : (V × V) × ℝ ↦ g p.2 p.1.1 p.1.2 * Real.maternMixingDensity ν p.2)
        ((μ₁.prod μ₂).prod ρ) := by
    have hm : Measurable (fun p : (V × V) × ℝ ↦
        g p.2 p.1.1 p.1.2 * Real.maternMixingDensity ν p.2) := by
      have h1 : Continuous fun p : (V × V) × ℝ ↦ g p.2 p.1.1 p.1.2 :=
        Real.continuous_exp.comp ((continuous_snd.max continuous_const).neg.mul
          ((continuous_const.mul (continuous_fst.fst.sub continuous_fst.snd).norm).pow 2))
      exact h1.measurable.mul ((Real.measurable_maternMixingDensity ν).comp measurable_snd)
    have hdom : Integrable (fun p : (V × V) × ℝ ↦ Real.maternMixingDensity ν p.2)
        ((μ₁.prod μ₂).prod ρ) :=
      ((integrable_const (1 : ℝ)).mul_prod (Real.integrableOn_maternMixingDensity_Ioi ν)).congr
        (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.maternMixingDensity_nonneg ν p.2)]
    exact mul_le_of_le_one_left (Real.maternMixingDensity_nonneg ν p.2)
      (Real.exp_le_one_iff.mpr
        (by nlinarith [le_max_right p.2 (0 : ℝ), sq_nonneg (a * ‖p.1.1 - p.1.2‖)]))
  have hdbl (μ₁ μ₂ : Measure V) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
      Integrable (fun t : ℝ ↦ Real.maternMixingDensity ν t * ∫ x, ∫ y, g t x y ∂μ₂ ∂μ₁) ρ ∧
        (∫ x, ∫ y, k x y ∂μ₂ ∂μ₁) =
          ∫ t, Real.maternMixingDensity ν t * ∫ x, ∫ y, g t x y ∂μ₂ ∂μ₁ ∂ρ := by
    have hg_int (t : ℝ) : Integrable (fun p : V × V ↦ g t p.1 p.2) (μ₁.prod μ₂) := by
      have hc : Continuous (fun p : V × V ↦ g t p.1 p.2) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul (continuous_fst.sub continuous_snd).norm).pow 2))
      exact Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [le_max_right t (0 : ℝ), sq_nonneg (a * ‖p.1 - p.2‖)]))
    have hk_int : Integrable (fun p : V × V ↦ k p.1 p.2) (μ₁.prod μ₂) :=
      Integrable.of_bound hk_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.maternProfile_nonneg hν _)]
        exact Real.maternProfile_le_one hν _)
    have hprod_eq (t : ℝ) :
        (∫ p : V × V, g t p.1 p.2 * Real.maternMixingDensity ν t ∂(μ₁.prod μ₂)) =
          Real.maternMixingDensity ν t * ∫ x, ∫ y, g t x y ∂μ₂ ∂μ₁ := by
      rw [integral_mul_const, integral_prod _ (hg_int t), mul_comm]
    refine ⟨(hmix_int μ₁ μ₂).integral_prod_right.congr (Filter.Eventually.of_forall hprod_eq), ?_⟩
    rw [← integral_prod _ hk_int]
    have hk_rep : (∫ p : V × V, k p.1 p.2 ∂(μ₁.prod μ₂)) =
        ∫ p : V × V, ∫ t : ℝ, g t p.1 p.2 * Real.maternMixingDensity ν t
          ∂ρ ∂(μ₁.prod μ₂) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [k]
      rw [Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [g]
      rw [max_eq_left ht.le]
    rw [hk_rep, integral_integral_swap (hmix_int μ₁ μ₂)]
    exact integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
  obtain ⟨hi11, he11⟩ := hdbl j.posPart j.posPart
  obtain ⟨hi12, he12⟩ := hdbl j.posPart j.negPart
  obtain ⟨hi21, he21⟩ := hdbl j.negPart j.posPart
  obtain ⟨hi22, he22⟩ := hdbl j.negPart j.negPart
  have hquad_int : Integrable (fun t : ℝ ↦
      Real.maternMixingDensity ν t * SignedMeasure.kernelQuadForm (g t) s) ρ := by
    have hsub := ((hi11.sub hi12).sub hi21).add hi22
    refine hsub.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [SignedMeasure.kernelQuadForm_def]
    dsimp only [j]
    ring
  have hquad_eq : SignedMeasure.kernelQuadForm k s =
      ∫ t, Real.maternMixingDensity ν t * SignedMeasure.kernelQuadForm (g t) s ∂ρ := by
    rw [SignedMeasure.kernelQuadForm_def]
    dsimp only [j]
    have h1 := integral_sub hi11 hi12
    have h2 := integral_sub (hi11.sub hi12) hi21
    have h3 := integral_add ((hi11.sub hi12).sub hi21) hi22
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3
    rw [he11, he12, he21, he22, ← h1, ← h2, ← h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [SignedMeasure.kernelQuadForm_def]
    dsimp only [j]
    ring
  have hf_pos : ∀ t ∈ Ioi (0 : ℝ),
      0 < Real.maternMixingDensity ν t * SignedMeasure.kernelQuadForm (g t) s := by
    intro t (ht : 0 < t)
    have hσ : 0 < (Real.sqrt t * a)⁻¹ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr ht) ha)
    have hg_eq : g t = RKHS.gaussianKernel (E := V) (Real.sqrt t * a)⁻¹ := by
      ext x y
      simp only [g, max_eq_left ht.le, RKHS.gaussianKernel_def, inv_pow, one_div, inv_inv,
        mul_pow, Real.sq_sqrt ht.le]
      congr 1; ring
    have hq_pos : 0 < SignedMeasure.kernelQuadForm (g t) s := by
      rw [hg_eq]
      exact (SignedMeasure.isCharacteristicKernel_def _).mp
        (gaussianRBF_isCharacteristicKernel hσ) s hs_zero hs_ne
    exact mul_pos (Real.maternMixingDensity_pos hν ht) hq_pos
  rw [hquad_eq, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hf_pos t ht).le) hquad_int]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ ↦ Real.maternMixingDensity ν t * SignedMeasure.kernelQuadForm (g t) s) ∩
        Ioi 0 :=
    fun t ht ↦ ⟨(hf_pos t ht).ne', ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- MMD metricity on `ProbabilityMeasure V` for any scalar RKHS representing
`fun x y ↦ Real.maternProfile ν (a * ‖x - y‖)` (`0 < ν`, `0 < a`). -/
theorem maternKernel_mmd_eq_zero_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = Real.maternProfile ν (a * ‖x - y‖))
    (P Q : ProbabilityMeasure V) : RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q := by
  have hc : Continuous (Function.uncurry fun x y : V ↦ Real.maternProfile ν (a * ‖x - y‖)) :=
    (Real.continuous_maternProfile hν).comp
      (continuous_const.mul (continuous_fst.sub continuous_snd).norm)
  have hbdd : ∀ x y : V, |Real.maternProfile ν (a * ‖x - y‖)| ≤ 1 := fun x y ↦ by
    rw [abs_of_nonneg (Real.maternProfile_nonneg hν _)]
    exact Real.maternProfile_le_one hν _
  exact mmd_eq_zero_iff_of_characteristicKernel hker hc.measurable
    (stronglyMeasurable_kerFun_one_of_continuous hc hker) hbdd
    (maternKernel_isCharacteristicKernel hν ha) P Q

private lemma maternProfile_one_half_eq_exp_neg {r : ℝ} (hr : 0 ≤ r) :
    Real.maternProfile (1 / 2) r = Real.exp (-r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [Real.maternProfile_of_ne_zero (1 / 2) hr_pos.ne',
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.sqrt_one, one_mul,
      abs_of_pos hr_pos, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.besselK_one_half hr_pos,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp [h2, hpi, hr']

/-- **Laplace (Exponential) Characteristic Kernel Witness:**
`fun x y : V ↦ Real.exp (-a * ‖x - y‖)` is characteristic for `0 < a`. -/
theorem laplaceKernel_isCharacteristicKernel {a : ℝ} (ha : 0 < a) :
    SignedMeasure.IsCharacteristicKernel (fun x y : V ↦ Real.exp (-a * ‖x - y‖)) := by
  have heq : (fun x y : V ↦ Real.exp (-a * ‖x - y‖)) =
      fun x y : V ↦ Real.maternProfile (1 / 2) (a * ‖x - y‖) := by
    ext x y
    rw [maternProfile_one_half_eq_exp_neg (mul_nonneg ha.le (norm_nonneg _)), neg_mul]
  exact heq ▸ maternKernel_isCharacteristicKernel (by norm_num) ha

/-- MMD metricity on `ProbabilityMeasure V` for the Laplace kernel (`0 < a`). -/
theorem laplaceKernel_mmd_eq_zero_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ]
    {a : ℝ} (ha : 0 < a) (hker : ∀ x y : V, RKHS.kernel H x y 1 = Real.exp (-a * ‖x - y‖))
    (P Q : ProbabilityMeasure V) : RKHS.mmd H (P : Measure V) (Q : Measure V) = 0 ↔ P = Q :=
  maternKernel_mmd_eq_zero_iff (ν := 1 / 2) (by norm_num) ha (fun x y ↦ by
    rw [hker x y, maternProfile_one_half_eq_exp_neg (mul_nonneg ha.le (norm_nonneg _)), neg_mul])
    P Q

/-- Concrete separation witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem gaussianRBF_euclideanFinTwo_metric_witness :
    SignedMeasure.IsCharacteristicKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1) ∧
      (TauCeti.bochnerMeasure fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Real.exp (-(1 / 1 ^ 2) * ‖z‖ ^ 2) : ℂ)).support = Set.univ ∧
      let _ : Fact (RKHS.toOpKernel (RKHS.gaussianKernel
          (E := EuclideanSpace ℝ (Fin 2)) 1)).PosSemidef :=
        ⟨(RKHS.isPsdKernel_gaussianKernel 1).posSemidef_toOpKernel⟩
      0 < RKHS.mmd (RKHS.OfKernel (RKHS.toOpKernel
          (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)))
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
        (Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) := by
  refine ⟨gaussianRBF_isCharacteristicKernel one_pos,
    gaussianRBF_bochnerMeasure_support_eq_univ one_pos, ?_⟩
  intro hfact
  let H := RKHS.OfKernel (RKHS.toOpKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1))
  have hker : ∀ x y, RKHS.kernel H x y 1 = RKHS.gaussianKernel 1 x y := fun x y ↦ by
    rw [← RKHS.featureMap_inner_featureMap, RKHS.featureMap_def, RKHS.featureMap_def,
      real_inner_comm, RKHS.inner_kerFun_one_kerFun_one]
  by_contra! hle
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 (1 : ℝ) := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  have hval := congrArg (fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) ↦
    (P : Measure (EuclideanSpace ℝ (Fin 2))) {0}) ((gaussianRBF_mmd_eq_zero_iff one_pos hker
      ⟨Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)), inferInstance⟩
      ⟨Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)), inferInstance⟩).mp
      (le_antisymm hle (RKHS.mmd_nonneg _ _)))
  simp [hne.symm] at hval

private lemma dirac_signed_sub_ne_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    (Measure.dirac x₀).toSignedMeasure - (Measure.dirac x₁).toSignedMeasure ≠ 0 := fun hs0 ↦ by
  have hval := congrArg (fun μ : Measure X ↦ μ {x₀})
    (toSignedMeasure_sub_eq_iff.mp (sub_eq_zero.mp hs0))
  simp [hne.symm] at hval

/-- **Negative sharpness witness (constant kernel):** no constant kernel on a nontrivial space is
characteristic. -/
theorem constKernel_not_characteristicKernel {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Nontrivial X] (c : ℝ) :
    ¬ SignedMeasure.IsCharacteristicKernel (fun _ _ : X ↦ c) := by
  intro hchar; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hpos := (SignedMeasure.isCharacteristicKernel_def _).mp hchar
    ((Measure.dirac x₀).toSignedMeasure - (Measure.dirac x₁).toSignedMeasure)
    (SignedMeasure.isZeroMass_sub_of_probMeasure ⟨Measure.dirac x₀, inferInstance⟩
      ⟨Measure.dirac x₁, inferInstance⟩) (dirac_signed_sub_ne_zero hne)
  rw [SignedMeasure.kernelQuadForm_toSignedMeasure_sub measurable_const (C := |c|)
    (fun _ _ ↦ le_rfl) (Measure.dirac x₀) (Measure.dirac x₁)] at hpos; simp at hpos

/-- **Negative sharpness witness (rank-1 kernel):** if `φ x₀ = φ x₁` for `x₀ ≠ x₁`, then
`fun x y ↦ φ x * φ y` is NOT characteristic. -/
theorem rankOneKernel_not_characteristicKernel {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {φ : X → ℝ} (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_bdd : ∀ x : X, |φ x| ≤ C) {x₀ x₁ : X} (hne : x₀ ≠ x₁) (heq : φ x₀ = φ x₁) :
    ¬ SignedMeasure.IsCharacteristicKernel (fun x y : X ↦ φ x * φ y) := by
  intro hchar
  have hpos := (SignedMeasure.isCharacteristicKernel_def _).mp hchar
    ((Measure.dirac x₀).toSignedMeasure - (Measure.dirac x₁).toSignedMeasure)
    (SignedMeasure.isZeroMass_sub_of_probMeasure ⟨Measure.dirac x₀, inferInstance⟩
      ⟨Measure.dirac x₁, inferInstance⟩) (dirac_signed_sub_ne_zero hne)
  have hq := SignedMeasure.kernelQuadForm_toSignedMeasure_sub (k := fun x y : X ↦ φ x * φ y)
    ((hφ_meas.comp measurable_fst).mul (hφ_meas.comp measurable_snd)) (C := C * C)
    (fun x y ↦ by
      rw [abs_mul]
      exact mul_le_mul (hφ_bdd x) (hφ_bdd y) (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd x)))
    (Measure.dirac x₀) (Measure.dirac x₁)
  rw [hq] at hpos
  simp [heq] at hpos

end ConcreteKernelWitnesses

end PaperLib.Statistics.LauritzenHSICTukey

end
