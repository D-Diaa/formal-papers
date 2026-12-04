/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.DualGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.SobolevSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Group.Conjugation
import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Fourier Transform, Plancherel Isometry, and Spectral Sobolev Seminorms on Modulated LCA Groups

This module develops the $L^1$ Fourier transform and its Fubini disintegration along
$G \simeq G^1 \times \mathbb{R}$, the unitary Plancherel equivalence
$L^2(G, \mu_G) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \mu_{\widehat{G}})$ agreeing with the
Fourier integral on $L^1 \cap L^2$, the normalized differential operator
$D = -(2\pi i)^{-1}\partial_x \otimes 1$ on $\widehat{G} \simeq \widehat{G^1} \times \mathbb{R}$,
and the spectral characterization of the even-order Sobolev spaces $W^{2m, 2}(G)$.

## Main declarations

* `HarmonicAnalysis.ModulatedGroup.fourierIntegral`,
  `HarmonicAnalysis.ModulatedGroup.fourierFiberSlice`,
  `HarmonicAnalysis.ModulatedGroup.fourierIntegral_eq_realFourier_fiberSlice`: $L^1$ Fourier
  transform, compact-kernel fiber slice, and Fubini disintegration.
* `HarmonicAnalysis.ModulatedGroup.kerOneCharBasis`,
  `HarmonicAnalysis.ModulatedGroup.coeFn_kerOneCharBasis`,
  `HarmonicAnalysis.ModulatedGroup.inner_kerOneCharBasis`,
  `HarmonicAnalysis.ModulatedGroup.kerOneDualCountBasis`,
  `HarmonicAnalysis.ModulatedGroup.inner_kerOneDualCountBasis`: inverted-character basis of
  $L^2(G^1, \mu_1)$ and counting-measure delta basis of $L^2(\widehat{G^1}, \mathrm{count})$.
* `HarmonicAnalysis.ModulatedGroup.plancherelEquiv`,
  `HarmonicAnalysis.ModulatedGroup.norm_plancherelEquiv`,
  `HarmonicAnalysis.ModulatedGroup.coeFn_plancherelEquiv_toLp`,
  `HarmonicAnalysis.ModulatedGroup.integral_norm_sq_fourierIntegral`: unitary Plancherel
  equivalence and $L^1 \cap L^2$ agreement with the Fourier integral.
* `HarmonicAnalysis.ModulatedGroup.dualDiffOp`, `HarmonicAnalysis.ModulatedGroup.dualDiffOpPow`,
  `HarmonicAnalysis.ModulatedGroup.dualDiffOpPow_zero`,
  `HarmonicAnalysis.ModulatedGroup.dualDiffOpPow_one`,
  `HarmonicAnalysis.ModulatedGroup.dualDiffOpPow_fourierIntegral`: dual differential operator
  $D = -(2\pi i)^{-1}\partial_x \otimes 1$ and $D^k \widehat{f} = \widehat{(\log |\cdot|_G)^k f}$.
* `HarmonicAnalysis.ModulatedGroup.sobolevDualSeminorm`,
  `HarmonicAnalysis.ModulatedGroup.sobolevDualSeminorm_eq_sobolevLogSeminorm`,
  `HarmonicAnalysis.ModulatedGroup.sobolevDualSeminorm_eq_dualDiffOpPow_of_integrable`,
  `HarmonicAnalysis.ModulatedGroup.sobolevDualSeminorm_eq_dualDiffOpPow_of_compactSupport`,
  `HarmonicAnalysis.ModulatedGroup.norm_sq_eq_sum_choose_sobolevDualSeminorm_sq`,
  `HarmonicAnalysis.ModulatedGroup.norm_le_sobolevConst_mul_sum_sobolevDualSeminorm`,
  `HarmonicAnalysis.ModulatedGroup.withSeminorms_sobolevDualSeminorm`: spectral Sobolev seminorms,
  $L^2$-norms of $D^k \widehat{f}$, binomial Pythagorean identity, and topology equivalence.
* `HarmonicAnalysis.ModulatedGroup.instSubsingletonKerOneOfPosReal`,
  `HarmonicAnalysis.ModulatedGroup.instSubsingletonPontryaginDualKerOneOfPosReal`,
  `HarmonicAnalysis.ModulatedGroup.ofPosReal_dualDiffOpPow_eq`: specialization on $\mathbb{R}_{>0}$.

## Source correspondence

Corresponds to Equations (9.1.2.10), (9.1.2.11), and (9.1.2.12), the spectral side and topology
equivalence of Lemma 9.1.2.2, and the specialization in Remark 9.1.2.3 of Chapter 9 (Section 9.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators FourierTransform InnerProductSpace

namespace HarmonicAnalysis.ModulatedGroup

/-! ### $L^1$ Fourier transform and Fubini disintegration -/

section FourierIntegral

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G)

/-- The $L^1$ Fourier transform $\widehat{f}(\chi) = \int_G \chi(g) f(g)\,d\mu_G(g)$. -/
def fourierIntegral (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g : G, (χ g : ℂ) * f g ∂M.canonicalHaar

theorem fourierIntegral_def (f : G → ℂ) (χ : PontryaginDual G) :
    M.fourierIntegral f χ = ∫ g : G, (χ g : ℂ) * f g ∂M.canonicalHaar := rfl

@[simp, grind =]
theorem fourierIntegral_zero (χ : PontryaginDual G) : M.fourierIntegral 0 χ = 0 := by
  simp [fourierIntegral_def]

/-- The compact-kernel fiber slice $\int_{G^1} \omega(g_0) f(g_0 \tau(e^u))\,d\mu_1(g_0)$. -/
def fourierFiberSlice (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) : ℂ :=
  ∫ g₀ : M.kerOne, (ω g₀ : ℂ) * f ((g₀ : G) * M.expSection u) ∂M.haarKerOne

theorem fourierFiberSlice_def (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) :
    M.fourierFiberSlice f ω u =
      ∫ g₀ : M.kerOne, (ω g₀ : ℂ) * f ((g₀ : G) * M.expSection u) ∂M.haarKerOne := rfl

/-- The fiber slice of an integrable function on `G` is Lebesgue integrable on `ℝ`. -/
theorem integrable_fourierFiberSlice {f : G → ℂ} (hf : Integrable f M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    Integrable (M.fourierFiberSlice f ω) (volume : Measure ℝ) := by
  have hcomp : Integrable (fun p : M.kerOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2))
      (M.haarKerOne.prod (volume : Measure ℝ)) :=
    M.measurePreserving_splitRealHomeo_symm.integrable_comp_of_integrable hf
  have hcont : Continuous (fun p : M.kerOne × ℝ ↦ (ω p.1 : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous ω).comp continuous_fst)
  exact (hcomp.norm.mono' (hcont.aestronglyMeasurable.mul hcomp.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply]; rw [norm_mul, Circle.norm_coe, one_mul])).integral_prod_right

private lemma sq_integral_le_integral_sq_haarKerOne {a : M.kerOne → ℝ}
    (ha : Integrable a M.haarKerOne) (ha2 : Integrable (fun g₀ ↦ (a g₀) ^ 2) M.haarKerOne) :
    (∫ g₀ : M.kerOne, a g₀ ∂M.haarKerOne) ^ 2 ≤ ∫ g₀ : M.kerOne, (a g₀) ^ 2 ∂M.haarKerOne := by
  set c : ℝ := ∫ g₀ : M.kerOne, a g₀ ∂M.haarKerOne
  have hnonneg : 0 ≤ ∫ g₀ : M.kerOne, (a g₀ - c) ^ 2 ∂M.haarKerOne :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : ∫ g₀ : M.kerOne, (a g₀ - c) ^ 2 ∂M.haarKerOne =
      (∫ g₀ : M.kerOne, (a g₀) ^ 2 ∂M.haarKerOne) - 2 * c * c + c ^ 2 := by
    calc ∫ g₀ : M.kerOne, (a g₀ - c) ^ 2 ∂M.haarKerOne
        = ∫ g₀ : M.kerOne, ((a g₀) ^ 2 - (2 * c) * a g₀) + c ^ 2 ∂M.haarKerOne :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ g₀ : M.kerOne, (a g₀) ^ 2 - (2 * c) * a g₀ ∂M.haarKerOne) +
            ∫ _ : M.kerOne, c ^ 2 ∂M.haarKerOne :=
          integral_add (ha2.sub (ha.const_mul (2 * c))) (integrable_const (c ^ 2))
      _ = ((∫ g₀ : M.kerOne, (a g₀) ^ 2 ∂M.haarKerOne) -
            ∫ g₀ : M.kerOne, (2 * c) * a g₀ ∂M.haarKerOne) + c ^ 2 := by
          rw [integral_sub ha2 (ha.const_mul (2 * c)), integral_const, probReal_univ, one_smul]
      _ = (∫ g₀ : M.kerOne, (a g₀) ^ 2 ∂M.haarKerOne) - 2 * c * c + c ^ 2 := by
          rw [integral_const_mul]
  linarith

/-- The compact-kernel fiber slice of an `L²` function on `G` belongs to `L²(ℝ)`. -/
theorem memLp_two_fourierFiberSlice {f : G → ℂ} (hf₂ : MemLp f 2 M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    MemLp (M.fourierFiberSlice f ω) 2 (volume : Measure ℝ) := by
  have hfprod : MemLp (fun p : M.kerOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2)) 2
      (M.haarKerOne.prod (volume : Measure ℝ)) :=
    hf₂.comp_measurePreserving M.measurePreserving_splitRealHomeo_symm
  have hcontω : Continuous (fun p : M.kerOne × ℝ ↦ (ω p.1 : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous ω).comp continuous_fst)
  have hmeas_slice : AEStronglyMeasurable (M.fourierFiberSlice f ω) (volume : Measure ℝ) :=
    ((hcontω.aestronglyMeasurable.mul hfprod.aestronglyMeasurable).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
  have hsq_prod : Integrable (fun p : M.kerOne × ℝ ↦ ‖f ((p.1 : G) * M.expSection p.2)‖ ^ 2)
      (M.haarKerOne.prod (volume : Measure ℝ)) :=
    (memLp_two_iff_integrable_sq_norm hfprod.aestronglyMeasurable).mp hfprod
  refine (memLp_two_iff_integrable_sq_norm hmeas_slice).mpr
    (hsq_prod.integral_prod_right.mono' (hmeas_slice.norm.pow 2) ?_)
  filter_upwards [hsq_prod.swap.prod_right_ae] with u hu_sq
  have hu_sq' : Integrable (fun g₀ : M.kerOne ↦ ‖f ((g₀ : G) * M.expSection u)‖ ^ 2) M.haarKerOne :=
    hu_sq
  have hu_norm : Integrable (fun g₀ : M.kerOne ↦ ‖f ((g₀ : G) * M.expSection u)‖) M.haarKerOne := by
    have hm : AEStronglyMeasurable (fun g₀ : M.kerOne ↦ ‖f ((g₀ : G) * M.expSection u)‖)
        M.haarKerOne :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu_sq'.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))
    refine (hu_sq'.add (integrable_const (1 : ℝ))).mono' hm (Eventually.of_forall fun g₀ ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖f ((g₀ : G) * M.expSection u)‖ - 1)]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖M.fourierFiberSlice f ω u‖ ≤
      ∫ g₀ : M.kerOne, ‖f ((g₀ : G) * M.expSection u)‖ ∂M.haarKerOne := by
    rw [fourierFiberSlice_def]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun _ ↦ by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul]))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (M.sq_integral_le_integral_sq_haarKerOne hu_norm hu_sq')

/-- Fubini disintegration of the Fourier integral on `G` as the real Fourier transform of the
compact-kernel fiber slice. -/
theorem fourierIntegral_eq_realFourier_fiberSlice {f : G → ℂ}
    (hf : Integrable f M.canonicalHaar) (χ : PontryaginDual G) :
    M.fourierIntegral f χ =
      𝓕 (M.fourierFiberSlice f (M.dualSplitHomeo χ).1) (M.dualSplitHomeo χ).2 := by
  have hintG : Integrable (fun g : G ↦ (χ g : ℂ) * f g) M.canonicalHaar :=
    hf.norm.mono' ((continuous_subtype_val.comp (map_continuous χ)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
  have hintProd : Integrable (fun p : M.kerOne × ℝ ↦
      (χ ((p.1 : G) * M.expSection p.2) : ℂ) * f ((p.1 : G) * M.expSection p.2))
      (M.haarKerOne.prod (volume : Measure ℝ)) :=
    M.measurePreserving_splitRealHomeo_symm.integrable_comp_of_integrable hintG
  rw [fourierIntegral_def, M.integral_canonicalHaar_eq_prod, integral_prod_symm _ hintProd,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [fourierFiberSlice_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g₀ ↦ ?_)
  dsimp only
  have hχ : (χ ((g₀ : G) * M.expSection u) : ℂ) = ((M.dualSplitHomeo χ).1 g₀ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (M.dualSplitHomeo χ).2 * u) := by
    rw [map_mul, Circle.coe_mul, ← M.dualSplitHomeo_fst_apply χ g₀, M.coe_apply_expSection]
  have hexp : Complex.exp (↑(-2 * Real.pi * u * (M.dualSplitHomeo χ).2) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * (M.dualSplitHomeo χ).2 * u) := by
    congr 1; push_cast; ring
  rw [hχ, hexp]; ring

/-- Evaluation of `fourierIntegral` on `M.dualSplitHomeo.symm (ω, x)`. -/
theorem fourierIntegral_dualSplitHomeo_symm {f : G → ℂ} (hf : Integrable f M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) (x : ℝ) :
    M.fourierIntegral f (M.dualSplitHomeo.symm (ω, x)) = 𝓕 (M.fourierFiberSlice f ω) x := by
  rw [M.fourierIntegral_eq_realFourier_fiberSlice hf, M.dualSplitHomeo.apply_symm_apply]

end FourierIntegral

/-! ### Compact-kernel character Hilbert basis and discrete dual delta basis -/

section KernelBases

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section CharBasis

variable (M : ModulatedGroup G)

private lemma exists_pontryaginDual_eq_character (m : TauCeti.IrrepModel ℂ M.kerOne) :
    ∃ ω : PontryaginDual M.kerOne,
      ∀ g₀ : M.kerOne,
        ContRepresentation.character m.rep m.continuous_rep g₀ = (ω g₀ : ℂ) := by
  have hd : m.dim = 1 := by
    have := m.isIrreducible
    have hfin := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
      (k := ℂ) m.rep.toRepresentation
    rwa [finrank_euclideanSpace_fin] at hfin
  have hdim_pos : 0 < m.dim := by omega
  let u₀ : EuclideanSpace ℂ (Fin m.dim) := m.basis ⟨0, hdim_pos⟩
  have hu₀ : ‖u₀‖ = 1 := m.basis.orthonormal.1 _
  have huu : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu₀]; norm_num
  have hspan : ∀ w : EuclideanSpace ℂ (Fin m.dim), w = ⟪u₀, w⟫_ℂ • u₀ := fun w ↦ by
    conv_lhs => rw [← m.basis.sum_repr' w]
    let e : Fin 1 ≃ Fin m.dim := finCongr hd.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one,
      show e 0 = ⟨0, hdim_pos⟩ from (finCongr hd).injective (Subsingleton.elim _ _)]
  have hmem : ∀ g₀ : M.kerOne, ⟪u₀, m.rep g₀ u₀⟫_ℂ ∈ Submonoid.unitSphere ℂ := fun g₀ ↦ by
    change ⟪u₀, m.rep g₀ u₀⟫_ℂ ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm]
    have hnorm : ‖m.rep g₀ u₀‖ = 1 := (m.isUnitary.norm_map g₀ u₀).trans hu₀
    rwa [hspan (m.rep g₀ u₀), norm_smul, hu₀, mul_one] at hnorm
  let ω : PontryaginDual M.kerOne :=
    { toFun g₀ := ⟨⟪u₀, m.rep g₀ u₀⟫_ℂ, hmem g₀⟩
      map_one' := Circle.ext <| by change ⟪u₀, m.rep 1 u₀⟫_ℂ = 1; rw [map_one]; exact huu
      map_mul' g₁ g₂ := Circle.ext <| by
        change ⟪u₀, m.rep (g₁ * g₂) u₀⟫_ℂ = ⟪u₀, m.rep g₁ u₀⟫_ℂ * ⟪u₀, m.rep g₂ u₀⟫_ℂ
        calc ⟪u₀, m.rep (g₁ * g₂) u₀⟫_ℂ
            = ⟪u₀, m.rep g₁ (m.rep g₂ u₀)⟫_ℂ := by
                rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          _ = ⟪u₀, ⟪u₀, m.rep g₂ u₀⟫_ℂ • m.rep g₁ u₀⟫_ℂ := by
                rw [congrArg (m.rep g₁) (hspan (m.rep g₂ u₀)), map_smul]
          _ = ⟪u₀, (⟪u₀, m.rep g₂ u₀⟫_ℂ * ⟪u₀, m.rep g₁ u₀⟫_ℂ) • u₀⟫_ℂ := by
                rw [congrArg (⟪u₀, m.rep g₂ u₀⟫_ℂ • ·) (hspan (m.rep g₁ u₀)), smul_smul]
          _ = ⟪u₀, m.rep g₁ u₀⟫_ℂ * ⟪u₀, m.rep g₂ u₀⟫_ℂ := by
                rw [inner_smul_right, huu, mul_one, mul_comm]
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.inner (m.continuous_rep.clm_apply continuous_const)) hmem }
  refine ⟨ω, fun g₀ ↦ ?_⟩
  let e : Fin 1 ≃ Fin m.dim := finCongr hd.symm
  rw [ContRepresentation.character_apply, LinearMap.trace_eq_sum_inner _ m.basis,
    ← Equiv.sum_comp e, Fin.sum_univ_one,
    show e 0 = ⟨0, hdim_pos⟩ from (finCongr hd).injective (Subsingleton.elim _ _)]; rfl

variable [MeasurableSpace G] [BorelSpace G]

/-- The inverted-character vector `g₀ ↦ (ω⁻¹ g₀ : ℂ)` in `L²(G¹, μ₁)`. -/
def kerOneCharVec (ω : PontryaginDual M.kerOne) : Lp ℂ 2 M.haarKerOne :=
  ContinuousMap.toLp 2 M.haarKerOne ℂ
    ⟨fun g₀ ↦ (ω⁻¹ g₀ : ℂ), continuous_subtype_val.comp (map_continuous ω⁻¹)⟩

/-- The inverted characters form an orthonormal family in `L²(G¹, μ₁)`. -/
theorem orthonormal_kerOneCharVec : Orthonormal ℂ M.kerOneCharVec := by
  classical
  rw [orthonormal_iff_ite]; intro ω₁ ω₂; rw [L2.inner_def]
  have hcongr :
      ∫ g₀ : M.kerOne, ⟪(M.kerOneCharVec ω₁ : M.kerOne → ℂ) g₀,
          (M.kerOneCharVec ω₂ : M.kerOne → ℂ) g₀⟫_ℂ ∂M.haarKerOne =
        ∫ g₀ : M.kerOne, ((ω₁ * ω₂⁻¹) g₀ : ℂ) ∂M.haarKerOne := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) M.haarKerOne
        ⟨fun g₀ ↦ (ω₁⁻¹ g₀ : ℂ), continuous_subtype_val.comp (map_continuous ω₁⁻¹)⟩,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) M.haarKerOne
        ⟨fun g₀ ↦ (ω₂⁻¹ g₀ : ℂ), continuous_subtype_val.comp (map_continuous ω₂⁻¹)⟩]
      with g₀ h1 h2
    unfold kerOneCharVec; rw [h1, h2]
    change ⟪(ω₁⁻¹ g₀ : ℂ), (ω₂⁻¹ g₀ : ℂ)⟫_ℂ = ((ω₁ * ω₂⁻¹) g₀ : ℂ)
    rw [RCLike.inner_apply', PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
      starRingEnd_self_apply, PontryaginDual.mul_apply, Circle.coe_mul]
  rw [hcongr]
  by_cases h : ω₁ = ω₂
  · subst h; simp [mul_inv_cancel, probReal_univ]
  · rw [ite_eq_right h]
    have hne : ω₁ * ω₂⁻¹ ≠ 1 := fun heq ↦ h (mul_inv_eq_one.mp heq)
    obtain ⟨h₀, hh₀⟩ : ∃ h₀ : M.kerOne, ((ω₁ * ω₂⁻¹) h₀ : ℂ) ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne (PontryaginDual.ext fun g₀ ↦ Circle.ext (hall g₀))
    set I : ℂ := ∫ g₀ : M.kerOne, ((ω₁ * ω₂⁻¹) g₀ : ℂ) ∂M.haarKerOne
    have hshift : ((ω₁ * ω₂⁻¹) h₀ : ℂ) * I = I := by
      calc ((ω₁ * ω₂⁻¹) h₀ : ℂ) * I
          = ∫ g₀ : M.kerOne, ((ω₁ * ω₂⁻¹) h₀ : ℂ) * ((ω₁ * ω₂⁻¹) g₀ : ℂ) ∂M.haarKerOne :=
            (integral_const_mul _ _).symm
        _ = ∫ g₀ : M.kerOne, ((ω₁ * ω₂⁻¹) (h₀ * g₀) : ℂ) ∂M.haarKerOne :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by
              dsimp only; rw [map_mul, Circle.coe_mul])
        _ = I := integral_mul_left_eq_self (μ := M.haarKerOne)
            (fun g₀ : M.kerOne ↦ ((ω₁ * ω₂⁻¹) g₀ : ℂ)) h₀
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (((ω₁ * ω₂⁻¹) h₀ : ℂ) - 1) * I = 0)).resolve_left (sub_ne_zero.mpr hh₀)

/-- The linear span of the inverted characters is dense in `L²(G¹, μ₁)`. -/
theorem orthogonal_span_kerOneCharVec_eq_bot :
    (Submodule.span ℂ (Set.range M.kerOneCharVec))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  have hmem : (f : Lp ℂ 2 (TauCeti.haarProb M.kerOne)) ∈
      TauCeti.classFunctionLp ℂ ℂ 2 (TauCeti.haarProb M.kerOne) := by
    rw [TauCeti.classFunctionLp_eq_top_of_commGroup ℂ]; trivial
  refine TauCeti.eq_zero_of_forall_inner_characterLp_eq_zero
    (TauCeti.isIrrepSkeleton_model ℂ M.kerOne) hmem fun i ↦ ?_
  obtain ⟨ω, hω⟩ := M.exists_pontryaginDual_eq_character (TauCeti.IrrepClass.model i)
  have hch_eq : ContRepresentation.characterLp (TauCeti.IrrepClass.model i).rep
        (TauCeti.IrrepClass.model i).continuous_rep =
      (M.kerOneCharVec ω⁻¹ : Lp ℂ 2 (TauCeti.haarProb M.kerOne)) := by
    set c : C(M.kerOne, ℂ) :=
      ⟨fun g₀ ↦ ((ω⁻¹)⁻¹ g₀ : ℂ), continuous_subtype_val.comp (map_continuous (ω⁻¹)⁻¹)⟩
    set v : Lp ℂ 2 (TauCeti.haarProb M.kerOne) := M.kerOneCharVec ω⁻¹
    have hv_ae : (v : M.kerOne → ℂ) =ᵐ[TauCeti.haarProb M.kerOne] c :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb M.kerOne) c
    refine Lp.ext ?_
    filter_upwards [ContRepresentation.coeFn_characterLp (TauCeti.IrrepClass.model i).rep
        (TauCeti.IrrepClass.model i).continuous_rep, hv_ae] with g₀ hg1 hg2
    rw [hg1, hg2, ← ContRepresentation.character_apply _
      (TauCeti.IrrepClass.model i).continuous_rep, hω g₀]
    change (ω g₀ : ℂ) = ((ω⁻¹)⁻¹ g₀ : ℂ); rw [inv_inv]
  rw [hch_eq]
  exact (Submodule.mem_orthogonal _ _).1 hf (M.kerOneCharVec ω⁻¹) (Submodule.subset_span ⟨ω⁻¹, rfl⟩)

/-- The inverted-character Hilbert basis of `L²(G¹, μ₁)` indexed by `PontryaginDual M.kerOne`,
chosen so that `⟪M.kerOneCharBasis ω, h⟫_ℂ = ∫ g₀, (ω g₀ : ℂ) * h g₀ ∂M.haarKerOne`. -/
def kerOneCharBasis : HilbertBasis (PontryaginDual M.kerOne) ℂ (Lp ℂ 2 M.haarKerOne) :=
  HilbertBasis.mkOfOrthogonalEqBot M.orthonormal_kerOneCharVec
    M.orthogonal_span_kerOneCharVec_eq_bot

@[simp]
theorem kerOneCharBasis_apply (ω : PontryaginDual M.kerOne) :
    M.kerOneCharBasis ω = M.kerOneCharVec ω :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot M.orthonormal_kerOneCharVec
    M.orthogonal_span_kerOneCharVec_eq_bot) ω

/-- Almost-everywhere representative of the inverted-character basis vector at `ω`. -/
theorem coeFn_kerOneCharBasis (ω : PontryaginDual M.kerOne) :
    (M.kerOneCharBasis ω : M.kerOne → ℂ) =ᵐ[M.haarKerOne] fun g₀ ↦ (ω⁻¹ g₀ : ℂ) := by
  rw [M.kerOneCharBasis_apply, kerOneCharVec]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) M.haarKerOne
    ⟨fun g₀ ↦ (ω⁻¹ g₀ : ℂ), continuous_subtype_val.comp (map_continuous ω⁻¹)⟩

/-- Inner product against `M.kerOneCharBasis ω` computes the `ω`-Fourier coefficient on `G¹`. -/
theorem inner_kerOneCharBasis (ω : PontryaginDual M.kerOne) (h : Lp ℂ 2 M.haarKerOne) :
    ⟪M.kerOneCharBasis ω, h⟫_ℂ = ∫ g₀ : M.kerOne, (ω g₀ : ℂ) * h g₀ ∂M.haarKerOne := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_kerOneCharBasis ω] with g₀ hg₀
  rw [hg₀, RCLike.inner_apply', PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply]

end CharBasis

section CountBasis

variable (M : ModulatedGroup G)

/-- Singleton measurability for `M.kerOneDualMeasurableSpace`. -/
theorem measurableSet_singleton_kerOneDual (ω : PontryaginDual M.kerOne) :
    @MeasurableSet _ M.kerOneDualMeasurableSpace ({ω} : Set (PontryaginDual M.kerOne)) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  exact isClosed_singleton.measurableSet

private lemma measurableSingletonClass_kerOneDual' :
    @MeasurableSingletonClass (PontryaginDual M.kerOne) M.kerOneDualMeasurableSpace :=
  @MeasurableSingletonClass.mk _ M.kerOneDualMeasurableSpace M.measurableSet_singleton_kerOneDual

/-- Finite counting measure of singletons in `PontryaginDual M.kerOne`. -/
theorem count_singleton_kerOneDual_ne_top (ω : PontryaginDual M.kerOne) :
    (@Measure.count _ M.kerOneDualMeasurableSpace) ({ω} : Set (PontryaginDual M.kerOne)) ≠ ⊤ := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  rw [Measure.count_singleton' (M.measurableSet_singleton_kerOneDual ω)]; exact ENNReal.one_ne_top

/-- The point-mass delta vector at `ω` in `L²(PontryaginDual M.kerOne, count)`. -/
def kerOneDualDelta (ω : PontryaginDual M.kerOne) :
    Lp ℂ 2 (@Measure.count _ M.kerOneDualMeasurableSpace) :=
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  indicatorConstLp 2 (M.measurableSet_singleton_kerOneDual ω)
    (M.count_singleton_kerOneDual_ne_top ω) (1 : ℂ)

/-- Orthonormality of the delta family on `(PontryaginDual M.kerOne, count)`. -/
theorem orthonormal_kerOneDualDelta : Orthonormal ℂ M.kerOneDualDelta := by
  classical
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  rw [orthonormal_iff_ite]; intro ω₁ ω₂
  rw [kerOneDualDelta, kerOneDualDelta, L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (M.measurableSet_singleton_kerOneDual ω₁) (M.measurableSet_singleton_kerOneDual ω₂)
    (M.count_singleton_kerOneDual_ne_top ω₁) (M.count_singleton_kerOneDual_ne_top ω₂)]
  by_cases h : ω₁ = ω₂
  · subst h; simp
  · have hi : ({ω₁} ∩ {ω₂} : Set (PontryaginDual M.kerOne)) = ∅ :=
      Set.singleton_inter_eq_empty.mpr (by simpa [Set.mem_singleton_iff] using h)
    simp [h, hi]

/-- Inner product against `M.kerOneDualDelta ω` evaluates `F` at `ω`. -/
theorem inner_kerOneDualDelta (ω : PontryaginDual M.kerOne)
    (F : Lp ℂ 2 (@Measure.count _ M.kerOneDualMeasurableSpace)) :
    ⟪M.kerOneDualDelta ω, F⟫_ℂ = (F : PontryaginDual M.kerOne → ℂ) ω := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  rw [kerOneDualDelta, L2.inner_indicatorConstLp_one, integral_singleton,
    count_real_singleton, one_smul]

/-- Completeness of the delta family on `(PontryaginDual M.kerOne, count)`. -/
theorem orthogonal_span_kerOneDualDelta_eq_bot :
    (Submodule.span ℂ (Set.range M.kerOneDualDelta))ᗮ = ⊥ := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  refine (Submodule.eq_bot_iff _).2 fun F hF ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.count : Measure (PontryaginDual M.kerOne))] with ω h0
  rw [h0, Pi.zero_apply, ← M.inner_kerOneDualDelta ω F]
  exact (Submodule.mem_orthogonal _ _).1 hF (M.kerOneDualDelta ω) (Submodule.subset_span ⟨ω, rfl⟩)

/-- Counting-measure delta Hilbert basis of `L²(PontryaginDual M.kerOne, count)`. -/
def kerOneDualCountBasis :
    HilbertBasis (PontryaginDual M.kerOne) ℂ
      (Lp ℂ 2 (@Measure.count _ M.kerOneDualMeasurableSpace)) :=
  HilbertBasis.mkOfOrthogonalEqBot M.orthonormal_kerOneDualDelta
    M.orthogonal_span_kerOneDualDelta_eq_bot

@[simp]
theorem kerOneDualCountBasis_apply (ω : PontryaginDual M.kerOne) :
    M.kerOneDualCountBasis ω = M.kerOneDualDelta ω :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot M.orthonormal_kerOneDualDelta
    M.orthogonal_span_kerOneDualDelta_eq_bot) ω

/-- Inner product against `M.kerOneDualCountBasis ω` evaluates `F` at `ω`. -/
theorem inner_kerOneDualCountBasis (ω : PontryaginDual M.kerOne)
    (F : Lp ℂ 2 (@Measure.count _ M.kerOneDualMeasurableSpace)) :
    ⟪M.kerOneDualCountBasis ω, F⟫_ℂ = (F : PontryaginDual M.kerOne → ℂ) ω := by
  rw [M.kerOneDualCountBasis_apply, M.inner_kerOneDualDelta]

end CountBasis

end KernelBases

/-! ### Unitary Plancherel equivalence on `G` and $L^1 \cap L^2$ agreement -/

section Plancherel

/-- Linear isometry equivalence `L²(α, μ) ≃ₗᵢ[ℂ] L²(β, ν)` induced by a measure-preserving
equivalence `e : α ≃ β`. -/
def l2EquivOfMeasurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ β)
    (he : MeasurePreserving e μ ν) (he' : MeasurePreserving e.symm ν μ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ e.symm he'
  invFun := Lp.compMeasurePreserving e he
  left_inv f := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm he' f) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f he')] with x hx1 hx2
    simp only [Function.comp_apply, e.symm_apply_apply] at hx1 hx2; exact hx1.trans hx2
  right_inv g := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e he g) he',
      he'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g he)] with y hy1 hy2
    simp only [Function.comp_apply, e.apply_symm_apply] at hy1 hy2; exact hy1.trans hy2
  norm_map' f := Lp.norm_compMeasurePreserving f he'

private lemma coeFn_l2EquivOfMeasurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ β)
    (he : MeasurePreserving e μ ν) (he' : MeasurePreserving e.symm ν μ) (f : Lp ℂ 2 μ) :
    (l2EquivOfMeasurePreserving e he he' f : β → ℂ) =ᵐ[ν] fun y ↦ (f : α → ℂ) (e.symm y) :=
  Lp.coeFn_compMeasurePreserving f he'

/-- The Fourier-transformed Hermite Hilbert basis of `L²(ℝ, volume)`. -/
def fourierHermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans (TauCeti.hermiteHilbertBasis ℂ).repr)

/-- The `n`-th vector of `fourierHermiteBasis` is the `L²` Fourier transform of the `n`-th
Hermite basis vector. -/
theorem fourierHermiteBasis_apply (n : ℕ) :
    fourierHermiteBasis n = Lp.fourierTransformₗᵢ ℝ ℂ (TauCeti.hermiteHilbertBasis ℂ n) := by
  classical
  apply fourierHermiteBasis.repr.injective; rw [HilbertBasis.repr_self]
  change lp.single 2 n (1 : ℂ) = (TauCeti.hermiteHilbertBasis ℂ).repr
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (Lp.fourierTransformₗᵢ ℝ ℂ (TauCeti.hermiteHilbertBasis ℂ n)))
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_self]

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section DualProdHelpers

variable [SecondCountableTopology G] (M : ModulatedGroup G)

/-- σ-finiteness of counting measure on `PontryaginDual M.kerOne` for second-countable `G`. -/
theorem sigmaFinite_count_kerOneDual :
    @SigmaFinite _ M.kerOneDualMeasurableSpace (@Measure.count _ M.kerOneDualMeasurableSpace) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  infer_instance

private lemma dualProdMeasure_apply_eq_tsum {s : Set (PontryaginDual M.kerOne × ℝ)}
    (hs : let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
      MeasurableSet s) :
    M.dualProdMeasure s =
      ∑' ω : PontryaginDual M.kerOne, (volume : Measure ℝ) (Prod.mk ω ⁻¹' s) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) :=
    M.sigmaFinite_count_kerOneDual
  rw [M.dualProdMeasure_def, Measure.prod_apply hs, lintegral_count]

private lemma ae_slice_of_ae_dualProd {P : PontryaginDual M.kerOne × ℝ → Prop}
    (hP : ∀ᵐ p ∂M.dualProdMeasure, P p) (ω : PontryaginDual M.kerOne) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ), P (ω, x) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null hP
  rw [M.dualProdMeasure_apply_eq_tsum hs_meas] at hs_zero
  exact measure_mono_null (fun _ hx ↦ hs_sub hx) ((tsum_eq_zero_iff.mp hs_zero) ω)

private lemma ae_dualProd_of_forall_ae_slice {F₁ F₂ : PontryaginDual M.kerOne × ℝ → ℂ}
    (h₁ : let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
      AEStronglyMeasurable F₁ M.dualProdMeasure)
    (h₂ : let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
      AEStronglyMeasurable F₂ M.dualProdMeasure)
    (hslice : ∀ ω : PontryaginDual M.kerOne,
      (fun x : ℝ ↦ F₁ (ω, x)) =ᵐ[volume] (fun x : ℝ ↦ F₂ (ω, x))) :
    F₁ =ᵐ[M.dualProdMeasure] F₂ := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  set G₁ := h₁.mk F₁; set G₂ := h₂.mk F₂
  have hGeq : G₁ =ᵐ[M.dualProdMeasure] G₂ := by
    have hmeas_ne : MeasurableSet {p : PontryaginDual M.kerOne × ℝ | G₁ p ≠ G₂ p} :=
      (measurableSet_eq_fun h₁.stronglyMeasurable_mk.measurable
        h₂.stronglyMeasurable_mk.measurable).compl
    change M.dualProdMeasure {p | G₁ p ≠ G₂ p} = 0
    rw [M.dualProdMeasure_apply_eq_tsum hmeas_ne]
    refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
    have hae1 : (fun x : ℝ ↦ F₁ (ω, x)) =ᵐ[volume] (fun x : ℝ ↦ G₁ (ω, x)) :=
      M.ae_slice_of_ae_dualProd h₁.ae_eq_mk ω
    have hae2 : (fun x : ℝ ↦ F₂ (ω, x)) =ᵐ[volume] (fun x : ℝ ↦ G₂ (ω, x)) :=
      M.ae_slice_of_ae_dualProd h₂.ae_eq_mk ω
    exact hae1.symm.trans ((hslice ω).trans hae2)
  exact h₁.ae_eq_mk.trans (hGeq.trans h₂.ae_eq_mk.symm)

private lemma memLp_two_slice_dualProd (H : Lp ℂ 2 M.dualProdMeasure)
    (ω : PontryaginDual M.kerOne) :
    MemLp (fun x : ℝ ↦ (H : PontryaginDual M.kerOne × ℝ → ℂ) (ω, x)) 2
      (volume : Measure ℝ) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) :=
    M.sigmaFinite_count_kerOneDual
  have hH_meas := Lp.aestronglyMeasurable H
  set g := hH_meas.mk (H : PontryaginDual M.kerOne × ℝ → ℂ)
  have hae_slice : (fun x : ℝ ↦ (H : PontryaginDual M.kerOne × ℝ → ℂ) (ω, x)) =ᵐ[volume]
      fun x : ℝ ↦ g (ω, x) := M.ae_slice_of_ae_dualProd hH_meas.ae_eq_mk ω
  have hslice_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (H : PontryaginDual M.kerOne × ℝ → ℂ) (ω, x)) (volume : Measure ℝ) :=
    (hH_meas.stronglyMeasurable_mk.comp_measurable
      measurable_prodMk_left).aestronglyMeasurable.congr hae_slice.symm
  have hg_sq : Integrable (fun p : PontryaginDual M.kerOne × ℝ ↦ ‖g p‖ ^ 2)
      ((Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ)) :=
    ((memLp_two_iff_integrable_sq_norm hH_meas).mp (Lp.memLp H)).congr
      (hH_meas.ae_eq_mk.mono fun _ hp ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp)
  have hg_slice_sq : Integrable (fun x : ℝ ↦ ‖g (ω, x)‖ ^ 2) (volume : Measure ℝ) :=
    (Measure.ae_count_iff.mp hg_sq.prod_right_ae) ω
  exact (memLp_two_iff_integrable_sq_norm hslice_meas).mpr
    (hg_slice_sq.congr (hae_slice.mono fun _ hx ↦ (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx).symm))

private lemma inner_prodMul_kerOneDualCountBasis (ω : PontryaginDual M.kerOne)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (H : Lp ℂ 2 M.dualProdMeasure) :
    let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
    have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) :=
      M.sigmaFinite_count_kerOneDual
    ⟪(Lp.prodMul (M.kerOneDualCountBasis ω) φ :
        Lp ℂ 2 ((Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ))),
      (H : Lp ℂ 2 ((Measure.count : Measure (PontryaginDual M.kerOne)).prod
        (volume : Measure ℝ)))⟫_ℂ =
      ⟪φ, (M.memLp_two_slice_dualProd H ω).toLp _⟫_ℂ := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual'
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) :=
    M.sigmaFinite_count_kerOneDual
  set μp : Measure (PontryaginDual M.kerOne × ℝ) :=
    (Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ)
  set H' : Lp ℂ 2 μp := H
  have hprod_eq : (Lp.prodMul (M.kerOneDualCountBasis ω) φ : PontryaginDual M.kerOne × ℝ → ℂ) =ᵐ[μp]
      fun p ↦ ({ω} : Set (PontryaginDual M.kerOne)).indicator (fun _ ↦ (1 : ℂ)) p.1 * φ p.2 := by
    have hdelta : (M.kerOneDualCountBasis ω : PontryaginDual M.kerOne → ℂ) =ᵐ[Measure.count]
        ({ω} : Set (PontryaginDual M.kerOne)).indicator (fun _ ↦ (1 : ℂ)) := by
      rw [M.kerOneDualCountBasis_apply, kerOneDualDelta]; exact indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_prodMul (M.kerOneDualCountBasis ω) φ,
      Measure.quasiMeasurePreserving_fst.ae hdelta] with p hp1 hp2
    rw [hp1, hp2]
  have hcongr_ae :
      (fun p : PontryaginDual M.kerOne × ℝ ↦
        ⟪(Lp.prodMul (M.kerOneDualCountBasis ω) φ : PontryaginDual M.kerOne × ℝ → ℂ) p,
          (H' : PontryaginDual M.kerOne × ℝ → ℂ) p⟫_ℂ) =ᵐ[μp]
      fun p ↦ ⟪({ω} : Set (PontryaginDual M.kerOne)).indicator (fun _ ↦ (1 : ℂ)) p.1 * φ p.2,
        (H' : PontryaginDual M.kerOne × ℝ → ℂ) p⟫_ℂ :=
    hprod_eq.mono fun p hp ↦
      congrArg (fun z : ℂ ↦ ⟪z, (H' : PontryaginDual M.kerOne × ℝ → ℂ) p⟫_ℂ) hp
  have hint' := (L2.integrable_inner (Lp.prodMul (M.kerOneDualCountBasis ω) φ) H').congr hcongr_ae
  change ⟪Lp.prodMul (M.kerOneDualCountBasis ω) φ, H'⟫_ℂ = _
  rw [L2.inner_def, integral_congr_ae hcongr_ae, integral_prod _ hint',
    integral_countable hint'.integral_prod_left, tsum_eq_single ω]
  · rw [count_real_singleton, one_smul, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(M.memLp_two_slice_dualProd H ω).coeFn_toLp] with x hx
    rw [Set.indicator_of_mem (Set.mem_singleton ω), one_mul, hx]; rfl
  · intro ω' hne
    have h0 : ({ω} : Set (PontryaginDual M.kerOne)).indicator (fun _ ↦ (1 : ℂ)) ω' = 0 :=
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne) _
    simp [h0]

/-- Unitary dual splitting `L²(PontryaginDual M.kerOne × ℝ, count × volume) ≃ₗᵢ[ℂ] L²(Ĝ, μ_Ĝ)`. -/
def dualSplitL2Equiv [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    Lp ℂ 2 M.dualProdMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 M.dualHaar :=
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  l2EquivOfMeasurePreserving M.dualSplitHomeo.symm.toEquiv
    M.measurePreserving_dualSplitHomeo_symm M.measurePreserving_dualSplitHomeo

end DualProdHelpers

variable [MeasurableSpace G] [BorelSpace G]

/-- Unitary splitting equivalence `L²(G, μ_G) ≃ₗᵢ[ℂ] L²(G¹ × ℝ, μ₁ × volume)`. -/
def splitRealL2Equiv (M : ModulatedGroup G) :
    Lp ℂ 2 M.canonicalHaar ≃ₗᵢ[ℂ] Lp ℂ 2 (M.haarKerOne.prod (volume : Measure ℝ)) :=
  l2EquivOfMeasurePreserving M.splitRealHomeo.toEquiv
    M.measurePreserving_splitRealHomeo M.measurePreserving_splitRealHomeo_symm

private lemma inner_prodMul_kerOneCharBasis (M : ModulatedGroup G)
    {f : G → ℂ} (hf₂ : MemLp f 2 M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪Lp.prodMul (M.kerOneCharBasis ω) ψ, M.splitRealL2Equiv (hf₂.toLp f)⟫_ℂ =
      ⟪ψ, (M.memLp_two_fourierFiberSlice hf₂ ω).toLp (M.fourierFiberSlice f ω)⟫_ℂ := by
  have hcongr_ae :
      (fun p : M.kerOne × ℝ ↦
        ⟪(Lp.prodMul (M.kerOneCharBasis ω) ψ : M.kerOne × ℝ → ℂ) p,
          (M.splitRealL2Equiv (hf₂.toLp f) : M.kerOne × ℝ → ℂ) p⟫_ℂ) =ᵐ[M.haarKerOne.prod volume]
      fun p ↦ ⟪(ω⁻¹ p.1 : ℂ) * (ψ : ℝ → ℂ) p.2, f ((p.1 : G) * M.expSection p.2)⟫_ℂ := by
    filter_upwards [Lp.coeFn_prodMul (M.kerOneCharBasis ω) ψ,
      Measure.quasiMeasurePreserving_fst.ae (M.coeFn_kerOneCharBasis ω),
      coeFn_l2EquivOfMeasurePreserving M.splitRealHomeo.toEquiv M.measurePreserving_splitRealHomeo
        M.measurePreserving_splitRealHomeo_symm (hf₂.toLp f),
      M.measurePreserving_splitRealHomeo_symm.quasiMeasurePreserving.ae hf₂.coeFn_toLp]
      with p hp1 hp2 hp3 hp4
    rw [splitRealL2Equiv, hp1, hp2, hp3]
    exact congrArg (⟪(ω⁻¹ p.1 : ℂ) * (ψ : ℝ → ℂ) p.2, ·⟫_ℂ) hp4
  have hint := (L2.integrable_inner (Lp.prodMul (M.kerOneCharBasis ω) ψ)
    (M.splitRealL2Equiv (hf₂.toLp f))).congr hcongr_ae
  rw [L2.inner_def, integral_congr_ae hcongr_ae, integral_prod_symm _ hint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(M.memLp_two_fourierFiberSlice hf₂ ω).coeFn_toLp] with u hu
  rw [hu, fourierFiberSlice_def, RCLike.inner_apply', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply', map_mul, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply]; ring

variable [SecondCountableTopology G]

/-- Unitary product Plancherel equivalence
`L²(G¹ × ℝ, μ₁ × volume) ≃ₗᵢ[ℂ] L²(PontryaginDual M.kerOne × ℝ, count × volume)`. -/
def plancherelProdEquiv (M : ModulatedGroup G) :
    Lp ℂ 2 (M.haarKerOne.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 M.dualProdMeasure :=
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : SigmaFinite (@Measure.count _ M.kerOneDualMeasurableSpace) :=
    M.sigmaFinite_count_kerOneDual
  (M.kerOneCharBasis.prod (TauCeti.hermiteHilbertBasis ℂ)).repr.trans
    (M.kerOneDualCountBasis.prod fourierHermiteBasis).repr.symm

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- The unitary Plancherel equivalence
$L^2(G, \mu_G) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \mu_{\widehat{G}})$ on a second-countable
$\mathbb{R}_{>0}$-modulated locally compact abelian group `G`. -/
def plancherelEquiv (M : ModulatedGroup G) :
    Lp ℂ 2 M.canonicalHaar ≃ₗᵢ[ℂ] Lp ℂ 2 M.dualHaar :=
  M.splitRealL2Equiv.trans (M.plancherelProdEquiv.trans M.dualSplitL2Equiv)

/-- Plancherel isometry: `‖M.plancherelEquiv f‖ = ‖f‖`. -/
theorem norm_plancherelEquiv (M : ModulatedGroup G) (f : Lp ℂ 2 M.canonicalHaar) :
    ‖M.plancherelEquiv f‖ = ‖f‖ :=
  M.plancherelEquiv.norm_map f

/-- **Plancherel $L^1 \cap L^2$ agreement:** for `f ∈ L¹(G, μ_G) ∩ L²(G, μ_G)`,
`M.plancherelEquiv (hf₂.toLp f)` agrees `M.dualHaar`-a.e. with `M.fourierIntegral f`. -/
theorem coeFn_plancherelEquiv_toLp (M : ModulatedGroup G) {f : G → ℂ}
    (hf₁ : Integrable f M.canonicalHaar) (hf₂ : MemLp f 2 M.canonicalHaar) :
    (M.plancherelEquiv (hf₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[M.dualHaar]
      M.fourierIntegral f := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SecondCountableTopology (PontryaginDual M.kerOne) := inferInstance
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) :=
    M.sigmaFinite_count_kerOneDual
  have _ : BorelSpace (PontryaginDual M.kerOne × ℝ) := Prod.borelSpace
  set F : Lp ℂ 2 (M.haarKerOne.prod (volume : Measure ℝ)) := M.splitRealL2Equiv (hf₂.toLp f)
  set H : Lp ℂ 2 M.dualProdMeasure := M.plancherelProdEquiv F
  set Φ : PontryaginDual M.kerOne × ℝ → ℂ := fun p ↦ M.fourierIntegral f (M.dualSplitHomeo.symm p)
  have hΦ_cont : Continuous Φ := continuous_prod_of_discrete_left.mpr fun ω ↦ by
    have hslice_eq : (fun x : ℝ ↦ Φ (ω, x)) = 𝓕 (M.fourierFiberSlice f ω) :=
      funext fun x ↦ M.fourierIntegral_dualSplitHomeo_symm hf₁ ω x
    rw [hslice_eq]; exact (M.integrable_fourierFiberSlice hf₁ ω).continuous_fourier
  have hH_slice : ∀ ω : PontryaginDual M.kerOne,
      (fun x : ℝ ↦ (H : PontryaginDual M.kerOne × ℝ → ℂ) (ω, x)) =ᵐ[volume]
        fun x : ℝ ↦ Φ (ω, x) := by
    intro ω
    let hSlice := M.memLp_two_slice_dualProd H ω
    let hFib := M.memLp_two_fourierFiberSlice hf₂ ω
    have hLp_eq : hSlice.toLp (fun x : ℝ ↦ (H : PontryaginDual M.kerOne × ℝ → ℂ) (ω, x)) =
        Lp.fourierTransformₗᵢ ℝ ℂ (hFib.toLp (M.fourierFiberSlice f ω)) := by
      apply fourierHermiteBasis.repr.injective; ext n
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ← M.inner_prodMul_kerOneDualCountBasis ω (fourierHermiteBasis n) H]
      set eL : Lp ℂ 2 (M.haarKerOne.prod (volume : Measure ℝ)) :=
        Lp.prodMul (M.kerOneCharBasis ω) (TauCeti.hermiteHilbertBasis ℂ n)
      have hbasis_map : (M.plancherelProdEquiv eL :
            Lp ℂ 2 ((Measure.count : Measure (PontryaginDual M.kerOne)).prod
              (volume : Measure ℝ))) =
          Lp.prodMul (M.kerOneDualCountBasis ω) (fourierHermiteBasis n) := by
        classical
        have h1 : eL = (M.kerOneCharBasis.prod (TauCeti.hermiteHilbertBasis ℂ)) (ω, n) := by
          rw [HilbertBasis.prod_apply]
        have h2 : Lp.prodMul (M.kerOneDualCountBasis ω) (fourierHermiteBasis n) =
            (M.kerOneDualCountBasis.prod fourierHermiteBasis) (ω, n) := by
          rw [HilbertBasis.prod_apply]
        rw [h1, h2]
        change (M.kerOneDualCountBasis.prod fourierHermiteBasis).repr.symm
          ((M.kerOneCharBasis.prod (TauCeti.hermiteHilbertBasis ℂ)).repr
            ((M.kerOneCharBasis.prod (TauCeti.hermiteHilbertBasis ℂ)) (ω, n))) = _
        rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
      have hinner_eq : ⟪Lp.prodMul (M.kerOneDualCountBasis ω) (fourierHermiteBasis n),
          (H : Lp ℂ 2 ((Measure.count : Measure (PontryaginDual M.kerOne)).prod
            (volume : Measure ℝ)))⟫_ℂ = ⟪eL, F⟫_ℂ := by
        rw [← hbasis_map]; exact M.plancherelProdEquiv.inner_map_map eL F
      rw [hinner_eq, M.inner_prodMul_kerOneCharBasis hf₂ ω (TauCeti.hermiteHilbertBasis ℂ n),
        fourierHermiteBasis_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map]
    filter_upwards [hSlice.coeFn_toLp,
      (M.integrable_fourierFiberSlice hf₁ ω).coeFn_fourier_toLp hFib] with x hx1 hx2
    rw [← hx1, hLp_eq]
    exact hx2.trans (M.fourierIntegral_dualSplitHomeo_symm hf₁ ω x).symm
  have hH_ae := M.ae_dualProd_of_forall_ae_slice (Lp.aestronglyMeasurable H)
    hΦ_cont.aestronglyMeasurable hH_slice
  filter_upwards [coeFn_l2EquivOfMeasurePreserving M.dualSplitHomeo.symm.toEquiv
      M.measurePreserving_dualSplitHomeo_symm M.measurePreserving_dualSplitHomeo H,
    M.measurePreserving_dualSplitHomeo.quasiMeasurePreserving.ae hH_ae] with χ hχ1 hχ2
  change (M.dualSplitL2Equiv H : PontryaginDual G → ℂ) χ = M.fourierIntegral f χ
  rw [dualSplitL2Equiv, hχ1]
  exact hχ2.trans (by dsimp only [Φ]; rw [M.dualSplitHomeo.symm_apply_apply])

/-- **Plancherel $L^2$ identity on $L^1 \cap L^2$:**
$\int_{\widehat{G}} |\widehat{f}|^2\,d\mu_{\widehat{G}} = \int_G |f|^2\,d\mu_G$. -/
theorem integral_norm_sq_fourierIntegral (M : ModulatedGroup G) {f : G → ℂ}
    (hf₁ : Integrable f M.canonicalHaar) (hf₂ : MemLp f 2 M.canonicalHaar) :
    ∫ χ : PontryaginDual G, ‖M.fourierIntegral f χ‖ ^ 2 ∂M.dualHaar =
      ∫ g : G, ‖f g‖ ^ 2 ∂M.canonicalHaar := by
  have h1 : ∫ χ : PontryaginDual G, ‖M.fourierIntegral f χ‖ ^ 2 ∂M.dualHaar =
      ∫ χ : PontryaginDual G,
        ‖(M.plancherelEquiv (hf₂.toLp f) : PontryaginDual G → ℂ) χ‖ ^ 2 ∂M.dualHaar :=
    integral_congr_ae ((M.coeFn_plancherelEquiv_toLp hf₁ hf₂).mono fun _ hχ ↦ by
      dsimp only; rw [hχ])
  rw [h1, Lp.integral_norm_sq_eq_norm_sq, M.norm_plancherelEquiv, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hg ↦ by dsimp only; rw [hg])

end Plancherel

/-! ### Normalized dual differential operator $D = -(2\pi i)^{-1}\partial_x \otimes 1$ -/

section DualDiffOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G)

/-- The normalized operator $D = -(2\pi i)^{-1}\partial_x \otimes 1$ on `PontryaginDual G`. -/
def dualDiffOp (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) : ℂ :=
  (-(2 * Real.pi * Complex.I))⁻¹ *
    deriv (fun x : ℝ ↦ F (M.dualSplitHomeo.symm ((M.dualSplitHomeo χ).1, x))) (M.dualSplitHomeo χ).2

theorem dualDiffOp_def (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) :
    M.dualDiffOp F χ = (-(2 * Real.pi * Complex.I))⁻¹ *
      deriv (fun x : ℝ ↦ F (M.dualSplitHomeo.symm ((M.dualSplitHomeo χ).1, x)))
        (M.dualSplitHomeo χ).2 := rfl

/-- The `k`-th iterate $D^k = (-(2\pi i)^{-1})^k \partial_x^k \otimes 1$ on `PontryaginDual G`. -/
def dualDiffOpPow (k : ℕ) (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) : ℂ :=
  (-(2 * Real.pi * Complex.I))⁻¹ ^ k *
    iteratedDeriv k (fun x : ℝ ↦ F (M.dualSplitHomeo.symm ((M.dualSplitHomeo χ).1, x)))
      (M.dualSplitHomeo χ).2

theorem dualDiffOpPow_def (k : ℕ) (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) :
    M.dualDiffOpPow k F χ = (-(2 * Real.pi * Complex.I))⁻¹ ^ k *
      iteratedDeriv k (fun x : ℝ ↦ F (M.dualSplitHomeo.symm ((M.dualSplitHomeo χ).1, x)))
        (M.dualSplitHomeo χ).2 := rfl

@[simp, grind =]
theorem dualDiffOpPow_zero (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) :
    M.dualDiffOpPow 0 F χ = F χ := by
  rw [dualDiffOpPow_def, pow_zero, one_mul, iteratedDeriv_zero, Prod.mk.eta,
    M.dualSplitHomeo.symm_apply_apply]

@[simp, grind =]
theorem dualDiffOpPow_one (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) :
    M.dualDiffOpPow 1 F χ = M.dualDiffOp F χ := by
  rw [dualDiffOpPow_def, pow_one, iteratedDeriv_one, dualDiffOp_def]

/-- Intertwining $D^k \widehat{f} = \widehat{(\log |\cdot|_G)^k f}$ under the Fourier integral. -/
theorem dualDiffOpPow_fourierIntegral [MeasurableSpace G] [BorelSpace G] {k : ℕ} {f : G → ℂ}
    (hf : ∀ j ≤ k, Integrable (fun g : G ↦ ((M.logMod g) ^ j : ℝ) • f g) M.canonicalHaar)
    (χ : PontryaginDual G) :
    M.dualDiffOpPow k (M.fourierIntegral f) χ =
      M.fourierIntegral (fun g : G ↦ ((M.logMod g) ^ k : ℝ) • f g) χ := by
  have hf0 : Integrable f M.canonicalHaar := by
    simpa only [pow_zero, one_smul] using hf 0 (Nat.zero_le k)
  set ω : PontryaginDual M.kerOne := (M.dualSplitHomeo χ).1
  set x₀ : ℝ := (M.dualSplitHomeo χ).2
  have hfun : (fun x : ℝ ↦ M.fourierIntegral f (M.dualSplitHomeo.symm (ω, x))) =
      𝓕 (M.fourierFiberSlice f ω) := funext fun x ↦ M.fourierIntegral_dualSplitHomeo_symm hf0 ω x
  have hslice_pow : ∀ j : ℕ, (fun u : ℝ ↦ u ^ j • M.fourierFiberSlice f ω u) =
      M.fourierFiberSlice (fun g : G ↦ ((M.logMod g) ^ j : ℝ) • f g) ω := fun j ↦ funext fun u ↦ by
    rw [fourierFiberSlice_def, fourierFiberSlice_def, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [M.logMod_kerOne_mul, M.logMod_expSection, mul_smul_comm])
  have hint_slice : ∀ (j : ℕ), (j : ℕ∞) ≤ (k : ℕ∞) →
      Integrable (fun u : ℝ ↦ u ^ j • M.fourierFiberSlice f ω u) (volume : Measure ℝ) := fun j hj ↦
    (hslice_pow j).symm ▸ M.integrable_fourierFiberSlice (hf j (Nat.cast_le.mp hj)) ω
  rw [dualDiffOpPow_def, hfun, Real.iteratedDeriv_fourier (N := (k : ℕ∞)) hint_slice le_rfl,
    M.fourierIntegral_eq_realFourier_fiberSlice (hf k le_rfl) χ]
  have hconst : (fun u : ℝ ↦ (-2 * Real.pi * Complex.I * u) ^ k • M.fourierFiberSlice f ω u) =
      fun u : ℝ ↦ (-(2 * Real.pi * Complex.I)) ^ k *
        M.fourierFiberSlice (fun g : G ↦ ((M.logMod g) ^ k : ℝ) • f g) ω u := funext fun u ↦ by
    rw [← congrFun (hslice_pow k) u, Complex.real_smul, smul_eq_mul,
      show (-2 * Real.pi * Complex.I * (u : ℂ)) ^ k =
        (-(2 * Real.pi * Complex.I)) ^ k * (u : ℂ) ^ k by rw [← mul_pow]; congr 1; ring,
      Complex.ofReal_pow, mul_assoc]
  rw [hconst, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hpull : ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * x₀) * Complex.I) •
        ((-(2 * Real.pi * Complex.I)) ^ k *
          M.fourierFiberSlice (fun g : G ↦ ((M.logMod g) ^ k : ℝ) • f g) ω u) =
      (-(2 * Real.pi * Complex.I)) ^ k * ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * x₀) * Complex.I)
        • M.fourierFiberSlice (fun g : G ↦ ((M.logMod g) ^ k : ℝ) • f g) ω u := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  rw [hpull, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0), one_pow, one_mul]

end DualDiffOp

/-! ### Spectral Sobolev seminorms and topology equivalence on $W^{2m, 2}(G)$ -/

section SpectralSobolev

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] (M : ModulatedGroup G)

/-- Spectral Sobolev seminorm `f ↦ ‖plancherelEquiv (logPowCLM m k f)‖` on `W^{2m, 2}(G)`. -/
def sobolevDualSeminorm (m : ℕ) (k : Fin (m + 1)) : Seminorm ℂ (M.SobolevSpace (2 * (m : ℝ))) :=
  (normSeminorm ℂ (Lp ℂ 2 M.dualHaar)).comp
    (M.plancherelEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (M.logPowCLM m k)).toLinearMap

@[simp, grind =]
theorem sobolevDualSeminorm_apply (m : ℕ) (k : Fin (m + 1)) (f : M.SobolevSpace (2 * (m : ℝ))) :
    M.sobolevDualSeminorm m k f = ‖M.plancherelEquiv (M.logPowCLM m k f)‖ := rfl

/-- Plancherel identity between spectral and physical Sobolev seminorms on `W^{2m, 2}(G)`. -/
theorem sobolevDualSeminorm_eq_sobolevLogSeminorm (m : ℕ) (k : Fin (m + 1))
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    M.sobolevDualSeminorm m k f = M.sobolevLogSeminorm m k f := by
  rw [sobolevDualSeminorm_apply, M.norm_plancherelEquiv, M.sobolevLogSeminorm_apply]

/-- Spectral differential integral formula for `sobolevDualSeminorm` under weighted $L^1$ decay. -/
theorem sobolevDualSeminorm_eq_dualDiffOpPow_of_integrable (m : ℕ) (k : Fin (m + 1))
    {f : G → ℂ} (hf_mem : MemLp f 2 (M.sobolevMeasure (2 * (m : ℝ))))
    (hf_int : ∀ j ≤ (k : ℕ),
      Integrable (fun g : G ↦ ((M.logMod g) ^ j : ℝ) • f g) M.canonicalHaar) :
    (M.sobolevDualSeminorm m k (hf_mem.toLp f)) ^ 2 =
      ∫ χ : PontryaginDual G, ‖M.dualDiffOpPow k (M.fourierIntegral f) χ‖ ^ 2 ∂M.dualHaar := by
  have hk_ae : (M.logPowCLM m k (hf_mem.toLp f) : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g : G ↦ ((M.logMod g) ^ (k : ℕ) : ℝ) • f g := by
    filter_upwards [M.coeFn_logPowCLM m k (hf_mem.toLp f),
      hf_mem.coeFn_toLp.filter_mono (M.canonicalHaar_ac_sobolevMeasure _).ae_le] with g hg1 hg2
    rw [hg1, hg2]
  have hcongr_rhs :
      ∫ χ : PontryaginDual G, ‖M.dualDiffOpPow k (M.fourierIntegral f) χ‖ ^ 2 ∂M.dualHaar =
        ∫ χ : PontryaginDual G,
          ‖M.fourierIntegral (fun g : G ↦ ((M.logMod g) ^ (k : ℕ) : ℝ) • f g) χ‖ ^ 2
          ∂M.dualHaar :=
    integral_congr_ae (Eventually.of_forall fun χ ↦ by
      dsimp only; rw [M.dualDiffOpPow_fourierIntegral hf_int χ])
  rw [hcongr_rhs, M.integral_norm_sq_fourierIntegral (hf_int k le_rfl)
      ((Lp.memLp (M.logPowCLM m k (hf_mem.toLp f))).ae_eq hk_ae),
    M.sobolevDualSeminorm_eq_sobolevLogSeminorm, M.sobolevLogSeminorm_apply,
    ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (hk_ae.mono fun _ hg ↦ by dsimp only; rw [hg])

/-- Spectral differential integral formula on compactly supported continuous functions. -/
theorem sobolevDualSeminorm_eq_dualDiffOpPow_of_compactSupport (m : ℕ) (k : Fin (m + 1))
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    (M.sobolevDualSeminorm m k
      ((M.memLp_sobolev_of_continuous_hasCompactSupport (2 * (m : ℝ)) hf_cont hf_supp).toLp f)) ^ 2
      = ∫ χ : PontryaginDual G, ‖M.dualDiffOpPow k (M.fourierIntegral f) χ‖ ^ 2 ∂M.dualHaar :=
  M.sobolevDualSeminorm_eq_dualDiffOpPow_of_integrable m k
    (M.memLp_sobolev_of_continuous_hasCompactSupport (2 * (m : ℝ)) hf_cont hf_supp) fun j _ ↦
      ((M.continuous_logMod.pow j).smul hf_cont).integrable_of_hasCompactSupport
        (hf_supp.smul_left (f := fun g : G ↦ (M.logMod g) ^ j))

/-- Exact binomial Pythagorean identity on `W^{2m, 2}(G)` in terms of `sobolevDualSeminorm`. -/
theorem norm_sq_eq_sum_choose_sobolevDualSeminorm_sq (m : ℕ) (f : M.SobolevSpace (2 * (m : ℝ))) :
    ‖f‖ ^ 2 = ∑ k : Fin (m + 1), (Nat.choose m k : ℝ) * (M.sobolevDualSeminorm m k f) ^ 2 := by
  simp_rw [M.sobolevDualSeminorm_eq_sobolevLogSeminorm]
  exact M.norm_sq_eq_sum_choose_sobolevLogSeminorm_sq m f

/-- Explicit upper norm equivalence bound in terms of `sobolevDualSeminorm`. -/
theorem norm_le_sobolevConst_mul_sum_sobolevDualSeminorm (m : ℕ)
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    ‖f‖ ≤ sobolevEquivConst m * ∑ k : Fin (m + 1), M.sobolevDualSeminorm m k f := by
  simp_rw [M.sobolevDualSeminorm_eq_sobolevLogSeminorm]
  exact M.norm_le_sobolevConst_mul_sum_sobolevLogSeminorm m f

/-- The spectral seminorms `M.sobolevDualSeminorm m` generate the norm topology on `W^{2m,2}(G)`. -/
theorem withSeminorms_sobolevDualSeminorm (m : ℕ) : WithSeminorms (M.sobolevDualSeminorm m) := by
  have heq : M.sobolevDualSeminorm m = M.sobolevLogSeminorm m :=
    funext fun k ↦ Seminorm.ext fun f ↦ M.sobolevDualSeminorm_eq_sobolevLogSeminorm m k f
  rw [heq]; exact M.withSeminorms_sobolevLogSeminorm m

end SpectralSobolev

/-! ### Specialization on `ℝ≥0ˣ` (`ofPosReal`) -/

section PosRealWitness

/-- The kernel `ofPosReal.kerOne` of the identity module on `ℝ≥0ˣ` is trivial. -/
instance instSubsingletonKerOneOfPosReal : Subsingleton ofPosReal.kerOne :=
  ⟨fun a b ↦ Subtype.ext <|
    (ofPosReal.mem_kerOne_iff.mp a.2).trans (ofPosReal.mem_kerOne_iff.mp b.2).symm⟩

/-- The Pontryagin dual of `ofPosReal.kerOne` is trivial. -/
instance instSubsingletonPontryaginDualKerOneOfPosReal :
    Subsingleton (PontryaginDual ofPosReal.kerOne) :=
  ⟨fun _ _ ↦ PontryaginDual.ext fun k ↦ by rw [Subsingleton.elim k 1, map_one, map_one]⟩

/-- On `ofPosReal`, `dualDiffOpPow k` at `posRealChar x` reduces to the normalized classical
`k`-th derivative along `y ↦ F (posRealChar y)`. -/
theorem ofPosReal_dualDiffOpPow_eq (k : ℕ) (F : PontryaginDual ℝ≥0ˣ → ℂ) (x : ℝ) :
    ofPosReal.dualDiffOpPow k F (posRealChar x) =
      (-(2 * Real.pi * Complex.I))⁻¹ ^ k * iteratedDeriv k (fun y : ℝ ↦ F (posRealChar y)) x := by
  have hsnd : (ofPosReal.dualSplitHomeo (posRealChar x)).2 = x :=
    (ofPosReal.dualSplitHomeo_snd_eq_iff (posRealChar x) x).mpr fun _ ↦ rfl
  have hsymm : ∀ (ω : PontryaginDual ofPosReal.kerOne) (y : ℝ),
      ofPosReal.dualSplitHomeo.symm (ω, y) = posRealChar y := fun _ y ↦
    PontryaginDual.ext fun t ↦ by
      rw [ofPosReal.dualSplitHomeo_symm_apply_apply,
        Subsingleton.elim (ofPosReal.splitRealHomeo t).1 1, map_one, one_mul,
        ofPosReal_logMod, posRealChar_apply]
  rw [ofPosReal.dualDiffOpPow_def, hsnd]; simp_rw [hsymm]

end PosRealWitness

end HarmonicAnalysis.ModulatedGroup
