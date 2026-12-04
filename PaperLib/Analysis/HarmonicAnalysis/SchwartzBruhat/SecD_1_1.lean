module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Convolution
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.DualMap
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Plancherel
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PlancherelMeasure
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Fourier Analysis on Hausdorff Locally Compact Abelian Groups

Assembly module collecting the core harmonic-analysis foundations on an arbitrary Hausdorff locally
compact abelian group $G$ (without second-countability or $\sigma$-finiteness hypotheses):

1. **Pontryagin duality and functoriality**
   (`PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.DualMap` and
   `PontryaginDuality`): contravariant functoriality `PontryaginDual.map` /
   `PontryaginDual.mapEquiv`, separating duality pairing `PontryaginDual.dualityPairing`, the
   canonical double-dual isomorphism
   `PontryaginDual.bidualEquiv : G ≃ₜ* PontryaginDual (PontryaginDual G)` with naturality, and
   compact–discrete duality (`PontryaginDual.compactSpace_iff_discreteTopology`,
   `PontryaginDual.discreteTopology_iff_compactSpace`).
2. **$L^1$ Fourier transform and convolution Banach algebra**
   (`FourierTransform` and `Convolution`): pointwise $L^1$ Fourier transform
   `MeasureTheory.fourierTransform`, Riemann–Lebesgue lemma and contractive operator
   `MeasureTheory.Lp.fourierTransformCLM : Lp ℂ 1 μ →L[ℂ] C₀(PontryaginDual G, ℂ)`, pointwise
   group convolution `MeasureTheory.groupConvolution` with Young's $L^1$ inequality, the complete
   commutative non-unital normed convolution algebra `MeasureTheory.L1ConvAlgebra`, the injective
   Fourier algebra homomorphism `MeasureTheory.L1ConvAlgebra.fourierTransformAlgHom`, and the
   $L^2 * L^2 \to C_0(G, \mathbb{C})$ bound `MeasureTheory.MemLp.groupConvolutionC0`.
3. **Plancherel measure, Plancherel theorem, and Fourier inversion**
   (`PlancherelMeasure` and `Plancherel`): existence and uniqueness of the regular Plancherel Haar
   measure `MeasureTheory.plancherelMeasure μ`, the unitary Plancherel equivalence
   `MeasureTheory.Lp.plancherelEquiv μ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)`, $L^1$
   Fourier injectivity (`MeasureTheory.Lp.fourierTransformCLM_injective`), and full Fourier
   inversion (`MeasureTheory.Integrable.fourierInversion_ae`,
   `MeasureTheory.Integrable.fourierInversion_of_continuous`,
   `MeasureTheory.Integrable.fourierInversionC0`).

## Main declarations

* `MeasureTheory.L1ConvAlgebra.fourierTransformAlgHom`,
  `MeasureTheory.L1ConvAlgebra.fourierTransformAlgHom_apply`,
  `MeasureTheory.L1ConvAlgebra.fourierTransformAlgHom_injective`,
  `MeasureTheory.L1ConvAlgebra.norm_fourierTransformAlgHom_le`: contractive injective complex
  non-unital algebra homomorphism from `L1ConvAlgebra G μ` to `C₀(PontryaginDual G, ℂ)`.
* `MeasureTheory.exists_joint_plancherel_inversion_witness_multiplicativeReal`: joint non-vacuity
  witness on `Multiplicative ℝ` combining regular Haar measures, `plancherelMeasure`, $L^1 \cap L^2$
  Plancherel isometry, and pointwise Fourier inversion at a nonzero continuous function.

## Source correspondence

General harmonic-analysis foundation (Pontryagin duality, $L^1$ Fourier transform and convolution
algebra, $L^2 * L^2 \subseteq C_0$, Plancherel measure and unitary equivalence, $L^1$ injectivity,
and Fourier inversion) on arbitrary Hausdorff locally compact abelian groups.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ZeroAtInfty

namespace MeasureTheory.L1ConvAlgebra

section FourierAlgHom

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The $L^1$ Fourier transform as an injective contractive non-unital `ℂ`-algebra homomorphism
from the convolution algebra `L1ConvAlgebra G μ` into `C₀(PontryaginDual G, ℂ)`. -/
def fourierTransformAlgHom (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    L1ConvAlgebra G μ →ₙₐ[ℂ] C₀(PontryaginDual G, ℂ) where
  toFun x := Lp.fourierTransformCLM μ x.ofL1Conv
  map_mul' x y := Lp.fourierTransformCLM_convolutionL μ x.ofL1Conv y.ofL1Conv
  map_zero' := (Lp.fourierTransformCLM μ).map_zero
  map_add' x y := (Lp.fourierTransformCLM μ).map_add x.ofL1Conv y.ofL1Conv
  map_smul' c x := (Lp.fourierTransformCLM μ).map_smul c x.ofL1Conv

/-- Evaluation formula for `L1ConvAlgebra.fourierTransformAlgHom`. -/
@[simp, grind =]
theorem fourierTransformAlgHom_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (x : L1ConvAlgebra G μ) (χ : PontryaginDual G) :
    fourierTransformAlgHom μ x χ = fourierTransform μ x.ofL1Conv χ :=
  rfl

/-- `L1ConvAlgebra.fourierTransformAlgHom μ` is injective. -/
theorem fourierTransformAlgHom_injective (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Function.Injective (fourierTransformAlgHom μ) :=
  fun _ _ h ↦ L1ConvAlgebra.ext (Lp.fourierTransformCLM_injective μ h)

/-- Contraction bound `‖fourierTransformAlgHom μ x‖ ≤ ‖x‖` in the uniform norm on
`C₀(PontryaginDual G, ℂ)`. -/
theorem norm_fourierTransformAlgHom_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (x : L1ConvAlgebra G μ) :
    ‖fourierTransformAlgHom μ x‖ ≤ ‖x‖ :=
  Lp.norm_fourierTransformCLM_apply_le μ x.ofL1Conv

end FourierAlgHom

end MeasureTheory.L1ConvAlgebra

namespace MeasureTheory

section JointWitness

/-- Joint non-vacuity witness on the noncompact, nondiscrete, nontrivial locally compact abelian
group `Multiplicative ℝ`: there exist regular Haar measures `μ` on `G` and `plancherelMeasure μ` on
`PontryaginDual G` together with a continuous integrable `L²` function `f` satisfying `f 1 ≠ 0`,
`fourierTransform μ f ∈ L¹(plancherelMeasure μ)`, the Plancherel norm-squared identity, and
everywhere-valid Fourier inversion. -/
theorem exists_joint_plancherel_inversion_witness_multiplicativeReal :
    ∃ (_ : MeasurableSpace (Multiplicative ℝ)) (_ : BorelSpace (Multiplicative ℝ))
      (_ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)))
      (_ : BorelSpace (PontryaginDual (Multiplicative ℝ)))
      (μ : Measure (Multiplicative ℝ)) (hH : μ.IsHaarMeasure) (hR : μ.Regular),
      let _ := hH
      let _ := hR
      (plancherelMeasure μ).IsHaarMeasure ∧ (plancherelMeasure μ).Regular ∧
        ∃ f : Multiplicative ℝ → ℂ,
          Continuous f ∧ Integrable f μ ∧ MemLp f 2 μ ∧
          Integrable (fourierTransform μ f) (plancherelMeasure μ) ∧
          f 1 ≠ 0 ∧
          (∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂(plancherelMeasure μ) = ∫ g, ‖f g‖ ^ 2 ∂μ) ∧
          (∀ x, f x = fourierTransform (plancherelMeasure μ) (fourierTransform μ f)
            (PontryaginDual.eval (Multiplicative ℝ) x⁻¹)) := by
  let _ : MeasurableSpace (Multiplicative ℝ) := borel _
  have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  obtain ⟨φ, -, -, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : Multiplicative ℝ))
  let k : Multiplicative ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hkc : Continuous k := Complex.continuous_ofReal.comp φ.continuous
  have hks : HasCompactSupport k := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ g, φ g ∂μ = 0 := by simp [hall]
    linarith
  have hsq_s : HasCompactSupport (fun g ↦ ‖k g‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hks fun g hg ↦
      subset_tsupport k fun h0 ↦ hg (by simp [h0])
  have hpos : 0 < ∫ g, ‖k g‖ ^ 2 ∂μ :=
    (hkc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := g₀) hsq_s
      (fun _ ↦ sq_nonneg _) (by simp [k, hg₀])
  let f : Multiplicative ℝ → ℂ := groupConvolution μ k (groupInvolution k)
  have hfc : Continuous f :=
    continuous_groupConvolution_of_hasCompactSupport hkc hks hkc.groupInvolution
  have hfs : HasCompactSupport f := hasCompactSupport_groupConvolution hks hks.groupInvolution
  have hf1 : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hf2 : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
  have hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ) :=
    integrable_fourierTransform_groupConvolution μ hkc hks hkc.groupInvolution hks.groupInvolution
  have hf_one : f 1 ≠ 0 := by
    dsimp only [f]
    rw [groupConvolution_groupInvolution_one_eq_integral]
    have hreal : (∫ g, ((‖k g‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ g, ‖k g‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm ((hkc.norm.pow 2).integrable_of_hasCompactSupport hsq_s)
    rw [hreal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, μ, inferInstance,
    inferInstance, inferInstance, inferInstance, f, hfc, hf1, hf2, hf_hat, hf_one,
    hf1.integral_norm_sq_fourierTransform hf2,
    fun x ↦ hf1.fourierInversion_of_continuous hf_hat hfc x⟩

end JointWitness

end MeasureTheory
