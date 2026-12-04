module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Whole-Space Bessel-Resolvent Hodge Splitting for $\mathbf{H}_0(\mathrm{curl}, \Omega)$

This module implements the whole-space Bessel-resolvent Hodge splitting for fields
$(v, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ extended by zero to $\mathbb{R}^3$. Given
$\tilde{v} = \mathbf{1}_\Omega v$ and $\tilde{w} = \mathbf{1}_\Omega w$, the homogeneous
tangential trace condition yields $\nabla \times \tilde{v} = \tilde{w}$ in
$\mathcal{S}'(\mathbb{R}^3; \mathbb{C}^3)$. Applying the Bessel potential
$J^{-2} = (1 - (2\pi)^{-2}\Delta)^{-1}$ gives an exact identity
$\tilde{v} = a + \nabla\varphi$ in $\mathcal{S}'(\mathbb{R}^3; \mathbb{C}^3)$ with
$a \in H^1(\mathbb{R}^3; \mathbb{C}^3)$, $\varphi \in H^1(\mathbb{R}^3; \mathbb{C})$, explicit
Plancherel $L^2$-norm bounds controlled by $\|v\|_{L^2(\Omega)} + \|w\|_{L^2(\Omega)}$, and
second-order Sobolev regularity $\mathrm{Re}\,\varphi, \mathrm{Im}\,\varphi \in
W^{2,2}((\overline{\Omega})^c)$ on the exterior open set where $\nabla\varphi = -a$.

It also supplies bridge lemmas connecting `TauCeti.HasWeakLineDerivOn` and `TauCeti.Wkp` with
`MeasureTheory.HasMultiIndexWeakDeriv` and `MeasureTheory.HasComplexMultiIndexWeakDeriv`.

## Main declarations

* `MeasureTheory.hasMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn`,
  `MeasureTheory.hasComplexMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn`:
  bridges from `TauCeti.HasWeakLineDerivOn` along coordinate vectors to multi-index weak
  derivatives.
* `MeasureTheory.exists_hodgeResolvent_splitting`: whole-space $H^1$ Hodge splitting
  $\tilde{v} = a + \nabla\varphi$ for $(v, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ together
  with exterior $W^{2,2}$ potentials for $\mathrm{Re}\,\varphi$ and $\mathrm{Im}\,\varphi$.
* `MeasureTheory.exists_first_second_partials_of_wkp_two`: extracts first and second weak partial
  derivatives in $L^2(\mathbb{R}^3; \mathbb{R})$ from an element of `TauCeti.Wkp volume ⊤ 2 2`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace TemperedDistribution FourierTransform
open scoped _root_.BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Laplacian
  LineDeriv Real SchwartzMap

section WeakDerivativeBridges

/-- Standard basis vector $e_k \in \mathbb{R}^3$. -/
private abbrev eVec (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

/-- A real weak directional derivative along the `k`-th standard basis vector `e_k` yields a real
`unitMultiIndex k` multi-index weak derivative on the same open set. -/
theorem hasMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (k : Fin 3) {u w : Euclid3 → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u w (EuclideanSpace.single k 1)) :
    HasMultiIndexWeakDeriv Ω (unitMultiIndex k) u w := by
  refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, fun φ hφ ↦ ?_⟩
  have hwd := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp
    h φ hφ.2.1 hφ.1 hφ.2.2
  have hderiv : ∀ x, multiIndexPartialDeriv (unitMultiIndex k) φ x =
      lineDeriv ℝ φ x (EuclideanSpace.single k 1) := fun x ↦ by
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply,
      (hφ.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hset1 : (∫ x in Ω, u x * multiIndexPartialDeriv (unitMultiIndex k) φ x) =
      ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) * u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hz : multiIndexPartialDeriv (unitMultiIndex k) φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hφ.multiIndexPartialDeriv _).2.2 hm)
      simp [hz]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hderiv x, mul_comm]
  have hset2 : (∫ x in Ω, w x * φ x) = ∫ x, φ x * w x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ.2.2 hm)
      simp [hz]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hset1, hset2, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  simpa only [smul_eq_mul] using hwd

/-- A complex weak directional derivative along the `k`-th standard basis vector `e_k` yields a
complex `unitMultiIndex k` multi-index weak derivative on the same open set. -/
theorem hasComplexMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (k : Fin 3) {u w : Euclid3 → ℂ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u w (EuclideanSpace.single k 1)) :
    HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) u w := by
  refine ⟨hasMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn hΩ k
      (h.clm_comp Complex.reCLM),
    hasMultiIndexWeakDeriv_unitMultiIndex_of_hasWeakLineDerivOn hΩ k
      (h.clm_comp Complex.imCLM)⟩

/-- Extracts first and second weak partial derivatives in $L^2(\mathbb{R}^3; \mathbb{R})$ from an
element of `TauCeti.Wkp volume ⊤ 2 2`, each norm-bounded by `‖u‖`. -/
theorem exists_first_second_partials_of_wkp_two (u : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2) :
    ∃ (g : Fin 3 → Lp ℝ 2 (volume : Measure Euclid3))
      (H : Fin 3 → Fin 3 → Lp ℝ 2 (volume : Measure Euclid3)),
      (∀ j, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3)
        (TauCeti.Wkp.value 2 u) (g j) (EuclideanSpace.single j 1)) ∧
      (∀ k j, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3)
        (g j) (H k j) (EuclideanSpace.single k 1)) ∧
      (∀ j, ‖g j‖ ≤ ‖u‖) ∧
      (∀ k j, ‖H k j‖ ≤ ‖u‖) := by
  have hvol : (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) = volume := by
    simp [Opens.coe_top]
  have he_norm (j : Fin 3) : ‖eVec j‖ = 1 := by simp [eVec]
  have hgrad_mem :
      MemLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) 2 volume :=
    (Lp.memLp _).mono_measure (le_of_eq hvol.symm)
  have hhess_mem : MemLp (TauCeti.Wkp.iteratedGradient 1 u) 2 volume :=
    (Lp.memLp _).mono_measure (le_of_eq hvol.symm)
  let L₁ (j : Fin 3) : Euclid3 →L[ℝ] ℝ := innerSL ℝ (eVec j)
  let L₂ (k j : Fin 3) : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
    (innerSL ℝ (eVec j)).comp (ContinuousLinearMap.apply ℝ Euclid3 (eVec k))
  let g (j : Fin 3) : Lp ℝ 2 (volume : Measure Euclid3) :=
    (L₁ j).compLp (hgrad_mem.toLp _)
  let H (k j : Fin 3) : Lp ℝ 2 (volume : Measure Euclid3) :=
    (L₂ k j).compLp (hhess_mem.toLp _)
  have hg_ae (j : Fin 3) : (g j : Euclid3 → ℝ) =ᵐ[volume]
      fun x ↦ inner ℝ (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x) (eVec j) := by
    filter_upwards [(L₁ j).coeFn_compLp (hgrad_mem.toLp _), hgrad_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, innerSL_apply_apply, real_inner_comm]
  have hH_ae (k j : Fin 3) : (H k j : Euclid3 → ℝ) =ᵐ[volume]
      fun x ↦ inner ℝ (TauCeti.Wkp.iteratedGradient 1 u x (eVec k)) (eVec j) := by
    filter_upwards [(L₂ k j).coeFn_compLp (hhess_mem.toLp _), hhess_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, real_inner_comm]
  refine ⟨g, H, ?_, ?_, ?_, ?_⟩
  · intro j
    have hw := (TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u)).hasWeakLineDerivOn
      (eVec j)
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · simp only [TauCeti.Wkp.value_succ]; exact EventuallyEq.rfl
    · refine ae_restrict_of_ae ((hg_ae j).symm.mono fun x hx ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply]
      exact hx
  · intro k j
    have hw := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
      (innerSL ℝ (eVec j))).hasWeakLineDerivOn (eVec k)
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · refine ae_restrict_of_ae ((hg_ae j).symm.mono fun x hx ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply, real_inner_comm]
      exact hx
    · refine ae_restrict_of_ae ((hH_ae k j).symm.mono fun x hx ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      exact hx
  · intro j
    have hL₁ : ‖L₁ j‖ ≤ 1 := by
      simp [L₁, innerSL_apply_norm, he_norm]
    have hstep1 : ‖g j‖ ≤ ‖L₁ j‖ * ‖hgrad_mem.toLp _‖ :=
      ContinuousLinearMap.norm_compLp_le (L₁ j) (hgrad_mem.toLp _)
    have hstep2 : ‖hgrad_mem.toLp _‖ =
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      let f : Euclid3 → _ := TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
      have heq : eLpNorm f 2 volume =
          eLpNorm f 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by rw [hvol]
      exact congrArg ENNReal.toReal heq
    have hstep3 : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ ≤ ‖u‖ :=
      (TauCeti.Wkp.norm_iteratedGradient_le 0 _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 u)
    calc ‖g j‖ ≤ 1 * ‖hgrad_mem.toLp _‖ :=
            hstep1.trans (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _))
      _ = ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ := by rw [one_mul, hstep2]
      _ ≤ ‖u‖ := hstep3
  · intro k j
    have hL₂ : ‖L₂ k j‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
      rw [one_mul]
      change ‖inner ℝ (eVec j) (A (eVec k))‖ ≤ ‖A‖
      calc ‖inner ℝ (eVec j) (A (eVec k))‖ ≤ ‖eVec j‖ * ‖A (eVec k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖eVec j‖ * (‖A‖ * ‖eVec k‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ := by rw [he_norm, he_norm]; ring
    have hstep1 : ‖H k j‖ ≤ ‖L₂ k j‖ * ‖hhess_mem.toLp _‖ :=
      ContinuousLinearMap.norm_compLp_le (L₂ k j) (hhess_mem.toLp _)
    have hstep2 : ‖hhess_mem.toLp _‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      let f : Euclid3 → _ := TauCeti.Wkp.iteratedGradient 1 u
      have heq : eLpNorm f 2 volume =
          eLpNorm f 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by rw [hvol]
      exact congrArg ENNReal.toReal heq
    calc ‖H k j‖ ≤ 1 * ‖hhess_mem.toLp _‖ :=
            hstep1.trans (mul_le_mul_of_nonneg_right hL₂ (norm_nonneg _))
      _ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by rw [one_mul, hstep2]
      _ ≤ ‖u‖ := TauCeti.Wkp.norm_iteratedGradient_le 1 u

end WeakDerivativeBridges

section BoundedFourierMultipliers

/-- A bounded Fourier multiplier of temperate growth acting on $L^2(\mathbb{R}^3; \mathbb{C})$ via
Plancherel. -/
private def boundedFourierMultiplierLp {g : Euclid3 → ℂ} (hg₁ : g.HasTemperateGrowth)
    {C : ℝ} (hg₂ : ∀ ξ, ‖g ξ‖ ≤ C) (f : Lp ℂ 2 (volume : Measure Euclid3)) :
    Lp ℂ 2 (volume : Measure Euclid3) :=
  let g' : Euclid3 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg₁.1.continuous C hg₂
  𝓕⁻ ((g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f)

private theorem toTemperedDistribution_boundedFourierMultiplierLp
    {g : Euclid3 → ℂ} (hg₁ : g.HasTemperateGrowth) {C : ℝ} (hg₂ : ∀ ξ, ‖g ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure Euclid3)) :
    (boundedFourierMultiplierLp hg₁ hg₂ f : 𝓢'(Euclid3, ℂ)) =
      fourierMultiplierCLM ℂ g (f : 𝓢'(Euclid3, ℂ)) := by
  let g' : Euclid3 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg₁.1.continuous C hg₂
  change ((𝓕⁻ ((g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f) : Lp ℂ 2 volume) : 𝓢'(Euclid3, ℂ)) = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq,
    MeasureTheory.Lp.toTemperedDistribution_smul_eq (g := g') (by exact hg₁),
    ← Lp.fourier_toTemperedDistribution_eq, fourierMultiplierCLM_apply]
  rfl

private theorem norm_boundedFourierMultiplierLp_le
    {g : Euclid3 → ℂ} (hg₁ : g.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hg₂ : ∀ ξ, ‖g ξ‖ ≤ C) (f : Lp ℂ 2 (volume : Measure Euclid3)) :
    ‖boundedFourierMultiplierLp hg₁ hg₂ f‖ ≤ C * ‖f‖ := by
  let g' : Euclid3 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg₁.1.continuous C hg₂
  have hinv : ‖boundedFourierMultiplierLp hg₁ hg₂ f‖ =
      ‖(g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f‖ := by
    change ‖(Lp.fourierTransformₗᵢ Euclid3 ℂ).symm ((g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f)‖ = _
    exact (Lp.fourierTransformₗᵢ Euclid3 ℂ).symm.norm_map _
  rw [hinv]
  have hbound : ‖(g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f‖ ≤ C * ‖𝓕 f‖ := by
    let p_lp : Lp ℂ 2 (volume : Measure Euclid3) := (g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f
    have hsmul : ∀ᵐ ξ ∂(volume : Measure Euclid3),
        ‖(p_lp : Euclid3 → ℂ) ξ‖ ≤ C * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (g'.memLp_top.toLp _ (μ := volume)) (𝓕 f),
        g'.memLp_top.coeFn_toLp] with ξ h1 h2
      change ‖((g'.memLp_top.toLp _ (μ := volume)) • 𝓕 f : Lp ℂ 2 volume) ξ‖ ≤ _
      rw [h1]
      change ‖(g'.memLp_top.toLp _ (μ := volume) : Euclid3 → ℂ) ξ • (𝓕 f : Lp ℂ 2 volume) ξ‖ ≤ _
      rw [h2, norm_smul]
      exact mul_le_mul_of_nonneg_right (hg₂ ξ) (norm_nonneg _)
    have h1 := eLpNorm_mono_ae_real (p := 2) (μ := volume) (Lp.aestronglyMeasurable p_lp) hsmul
    change eLpNorm (p_lp : Euclid3 → ℂ) 2 volume ≤
      eLpNorm (C • fun ξ ↦ ‖(𝓕 f : Lp ℂ 2 volume) ξ‖) 2 volume at h1
    rw [eLpNorm_const_smul] at h1
    have hfin : eLpNorm (fun ξ ↦ ‖(𝓕 f : Lp ℂ 2 volume) ξ‖) 2 (volume : Measure Euclid3) ≠ ⊤ :=
      (Lp.memLp (𝓕 f)).norm.eLpNorm_ne_top
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h1
    have hCeq : ((‖C‖₊ : NNReal) : ℝ) = C := by
      change ‖C‖ = C
      exact Real.norm_of_nonneg hC
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hCeq] at h2
    have hnorm : eLpNorm (fun ξ ↦ ‖(𝓕 f : Lp ℂ 2 volume) ξ‖) 2 (volume : Measure Euclid3) =
        eLpNorm (𝓕 f : Lp ℂ 2 volume) 2 (volume : Measure Euclid3) :=
      eLpNorm_norm _ (Lp.aestronglyMeasurable (𝓕 f))
    rw [hnorm] at h2
    simpa only [p_lp, Lp.norm_def] using h2
  exact hbound.trans_eq (by rw [Lp.norm_fourier_eq])

private def besselNegTwoSymbol (ξ : Euclid3) : ℂ :=
  ((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ)

private def derivBesselNegTwoSymbol (k : Fin 3) (ξ : Euclid3) : ℂ :=
  (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ) *
    besselNegTwoSymbol ξ

private def deriv2BesselNegTwoSymbol (k l : Fin 3) (ξ : Euclid3) : ℂ :=
  (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ) *
    derivBesselNegTwoSymbol l ξ

private lemma hasTemperateGrowth_besselNegTwoSymbol :
    besselNegTwoSymbol.HasTemperateGrowth := by
  unfold besselNegTwoSymbol
  fun_prop

private lemma hasTemperateGrowth_derivBesselNegTwoSymbol (k : Fin 3) :
    (derivBesselNegTwoSymbol k).HasTemperateGrowth := by
  unfold derivBesselNegTwoSymbol besselNegTwoSymbol
  fun_prop

private lemma hasTemperateGrowth_deriv2BesselNegTwoSymbol (k l : Fin 3) :
    (deriv2BesselNegTwoSymbol k l).HasTemperateGrowth := by
  unfold deriv2BesselNegTwoSymbol derivBesselNegTwoSymbol besselNegTwoSymbol
  fun_prop

private lemma besselNegTwoSymbol_eq_inv (ξ : Euclid3) :
    besselNegTwoSymbol ξ = (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  unfold besselNegTwoSymbol
  norm_num [Real.rpow_neg_one]

private lemma norm_besselNegTwoSymbol_le (ξ : Euclid3) : ‖besselNegTwoSymbol ξ‖ ≤ 1 := by
  rw [besselNegTwoSymbol_eq_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖ξ‖])

private lemma norm_derivBesselNegTwoSymbol_le (k : Fin 3) (ξ : Euclid3) :
    ‖derivBesselNegTwoSymbol k ξ‖ ≤ π := by
  rw [derivBesselNegTwoSymbol, besselNegTwoSymbol_eq_inv]
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖ξ‖ ^ 2)⁻¹)]
  have hinner : ‖inner ℝ ξ (eVec k)‖ ≤ ‖ξ‖ := by
    calc ‖inner ℝ ξ (eVec k)‖
        ≤ ‖ξ‖ * ‖eVec k‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ := by simp [eVec]
  have h2x : 2 * ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖ξ‖)]
  have hden : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hfrac : 2 * ‖inner ℝ ξ (eVec k)‖ / (1 + ‖ξ‖ ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  calc 2 * π * ‖inner ℝ ξ (eVec k)‖ * (1 + ‖ξ‖ ^ 2)⁻¹
      = π * (2 * ‖inner ℝ ξ (eVec k)‖ / (1 + ‖ξ‖ ^ 2)) := by rw [div_eq_mul_inv]; ring
    _ ≤ π * 1 := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le
    _ = π := mul_one π

private lemma norm_deriv2BesselNegTwoSymbol_le (k l : Fin 3) (ξ : Euclid3) :
    ‖deriv2BesselNegTwoSymbol k l ξ‖ ≤ (2 * π) ^ 2 := by
  rw [deriv2BesselNegTwoSymbol, derivBesselNegTwoSymbol, besselNegTwoSymbol_eq_inv]
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖ξ‖ ^ 2)⁻¹)]
  have hk : ‖inner ℝ ξ (eVec k)‖ ≤ ‖ξ‖ := by
    calc ‖inner ℝ ξ (eVec k)‖
        ≤ ‖ξ‖ * ‖eVec k‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ := by simp [eVec]
  have hl : ‖inner ℝ ξ (eVec l)‖ ≤ ‖ξ‖ := by
    calc ‖inner ℝ ξ (eVec l)‖
        ≤ ‖ξ‖ * ‖eVec l‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ := by simp [eVec]
  have hden : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hprod : ‖inner ℝ ξ (eVec k)‖ * ‖inner ℝ ξ (eVec l)‖ * (1 + ‖ξ‖ ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hden]
    nlinarith [norm_nonneg (inner ℝ ξ (eVec k)), norm_nonneg (inner ℝ ξ (eVec l)), norm_nonneg ξ]
  have hcoeff : 0 ≤ (2 * π) ^ 2 := by positivity
  calc 2 * π * ‖inner ℝ ξ (eVec k)‖ *
      (2 * π * ‖inner ℝ ξ (eVec l)‖ * (1 + ‖ξ‖ ^ 2)⁻¹)
      = (2 * π) ^ 2 * (‖inner ℝ ξ (eVec k)‖ * ‖inner ℝ ξ (eVec l)‖ * (1 + ‖ξ‖ ^ 2)⁻¹) := by ring
    _ ≤ (2 * π) ^ 2 * 1 := mul_le_mul_of_nonneg_left hprod hcoeff
    _ = (2 * π) ^ 2 := mul_one _

private lemma lineDerivOp_eq_fourierMultiplierCLM_symbol (k : Fin 3) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{eVec k} T =
      fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦
        (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ)) T := by
  rw [lineDeriv_eq_fourierMultiplierCLM]
  have hmul : (2 * π * Complex.I) •
      fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦ ((inner ℝ ξ (eVec k) : ℝ) : ℂ)) =
      fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦
        (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ)) := by
    rw [← fourierMultiplierCLM_smul (by fun_prop)]
    rfl
  exact congrFun (congrArg DFunLike.coe hmul) T

private lemma lineDerivOp_besselPotential_neg_two (k : Fin 3) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{eVec k} (besselPotential Euclid3 ℂ (-2) T) =
      fourierMultiplierCLM ℂ (derivBesselNegTwoSymbol k) T := by
  rw [lineDerivOp_eq_fourierMultiplierCLM_symbol, besselPotential,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  have hsym : ((fun ξ : Euclid3 ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)) *
      (fun ξ : Euclid3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ))) =
      derivBesselNegTwoSymbol k := by
    ext ξ
    simp only [Pi.mul_apply, derivBesselNegTwoSymbol, besselNegTwoSymbol]
    ring
  rw [hsym]

private lemma lineDerivOp_lineDerivOp_besselPotential_neg_two (k l : Fin 3) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{eVec k} (∂_{eVec l} (besselPotential Euclid3 ℂ (-2) T)) =
      fourierMultiplierCLM ℂ (deriv2BesselNegTwoSymbol k l) T := by
  rw [lineDerivOp_besselPotential_neg_two, lineDerivOp_eq_fourierMultiplierCLM_symbol,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_derivBesselNegTwoSymbol l)
      (by fun_prop)]
  have hsym : (derivBesselNegTwoSymbol l *
      (fun ξ : Euclid3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ))) =
      deriv2BesselNegTwoSymbol k l := by
    ext ξ
    simp only [Pi.mul_apply, deriv2BesselNegTwoSymbol]
    ring
  rw [hsym]

private lemma lineDerivOp_comm (m₁ m₂ : Euclid3) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{m₁} (∂_{m₂} T) = ∂_{m₂} (∂_{m₁} T) := by
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM,
    ContinuousLinearMap.map_smul_of_tower, lineDeriv_eq_fourierMultiplierCLM,
    lineDeriv_eq_fourierMultiplierCLM, ContinuousLinearMap.map_smul_of_tower,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  congr 2
  ext ξ
  simp [mul_comm]

private lemma lineDerivOp_besselPotential_comm (m : Euclid3) (s : ℝ) (T : 𝓢'(Euclid3, ℂ)) :
    ∂_{m} (besselPotential Euclid3 ℂ s T) = besselPotential Euclid3 ℂ s (∂_{m} T) := by
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, besselPotential,
    map_smul, fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  congr 2
  ext ξ
  simp [mul_comm]

private lemma laplacian_eq_sum_lineDerivOp_basis (T : 𝓢'(Euclid3, ℂ)) :
    Δ T = ∑ k : Fin 3, ∂_{eVec k} (∂_{eVec k} T) := by
  have hterm (k : Fin 3) :
      ∂_{eVec k} (∂_{eVec k} T) =
        fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦
          -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec k) : ℝ) : ℂ) ^ 2)) T := by
    rw [lineDerivOp_eq_fourierMultiplierCLM_symbol, lineDerivOp_eq_fourierMultiplierCLM_symbol,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
    have hsym : ((fun ξ : Euclid3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ)) *
        (fun ξ : Euclid3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (eVec k) : ℝ) : ℂ))) =
        fun ξ : Euclid3 ↦ -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec k) : ℝ) : ℂ) ^ 2) := by
      ext ξ
      simp only [Pi.mul_apply]
      calc (2 * π * Complex.I) * (inner ℝ ξ (eVec k) : ℂ) *
            ((2 * π * Complex.I) * (inner ℝ ξ (eVec k) : ℂ))
          = (2 * π : ℂ) ^ 2 * Complex.I ^ 2 * ((inner ℝ ξ (eVec k) : ℝ) : ℂ) ^ 2 := by ring
        _ = -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec k) : ℝ) : ℂ) ^ 2) := by
            rw [Complex.I_sq]; ring
    rw [hsym]
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2,
    ← add_apply, ← fourierMultiplierCLM_add (by fun_prop) (by fun_prop),
    ← add_apply, ← fourierMultiplierCLM_add (by fun_prop) (by fun_prop),
    laplacian_eq_fourierMultiplierCLM]
  have hsmul : (-(2 * π) ^ 2 : ℝ) •
      fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      fourierMultiplierCLM ℂ (fun ξ : Euclid3 ↦
        (-((2 * π : ℂ) ^ 2)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
    have h1 := fourierMultiplierCLM_smul (E := Euclid3) (F := ℂ)
      (g := fun ξ : Euclid3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (by fun_prop) (-(2 * π) ^ 2 : ℝ)
    rw [← algebraMap_smul ℂ (-(2 * π) ^ 2 : ℝ), Complex.coe_algebraMap, ← h1]
    have hsym : (((-(2 * π) ^ 2 : ℝ) : ℂ) • (fun ξ : Euclid3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ))) =
        fun ξ : Euclid3 ↦ (-((2 * π : ℂ) ^ 2)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact congrArg (fourierMultiplierCLM ℂ) hsym
  have hsym_eq : (fun ξ : Euclid3 ↦ (-((2 * π : ℂ) ^ 2)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((fun ξ : Euclid3 ↦ -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec 0) : ℝ) : ℂ) ^ 2)) +
       (fun ξ : Euclid3 ↦ -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec 1) : ℝ) : ℂ) ^ 2))) +
      (fun ξ : Euclid3 ↦ -((2 * π : ℂ) ^ 2) * (((inner ℝ ξ (eVec 2) : ℝ) : ℂ) ^ 2)) := by
    ext ξ
    have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hi (k : Fin 3) : inner ℝ ξ (eVec k) = ξ k := by
      simp [eVec, EuclideanSpace.inner_single_right]
    simp only [Pi.add_apply, hnorm, hi, Complex.ofReal_add, Complex.ofReal_pow]
    ring
  rw [← smul_apply, hsmul, hsym_eq]

private lemma lineDerivOp_sub_td (m : Euclid3) (T₁ T₂ : 𝓢'(Euclid3, ℂ)) :
    ∂_{m} (T₁ - T₂) = ∂_{m} T₁ - ∂_{m} T₂ := by
  rw [sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg, ← sub_eq_add_neg]

end BoundedFourierMultipliers

section WholeSpaceHodgeSplitting

private lemma indicator_component_memLp {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω)) (j : Fin 3) :
    MemLp (Ω.indicator (fun x ↦ u x j)) 2 (volume : Measure Euclid3) := by
  have hcomp : MemLp (fun x ↦ u x j) 2 (volume.restrict Ω) :=
    (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hu
  exact (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hcomp

private lemma norm_indicator_component_le {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω)) (j : Fin 3) :
    ‖(indicator_component_memLp hΩ hu j).toLp _‖ ≤ lpNorm u 2 (volume.restrict Ω) := by
  rw [Lp.norm_toLp, lpNorm]
  refine ENNReal.toReal_mono hu.eLpNorm_ne_top ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  have hcomp : MemLp (fun x ↦ u x j) 2 (volume.restrict Ω) :=
    (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hu
  exact eLpNorm_mono hcomp.aestronglyMeasurable (fun x ↦ PiLp.norm_apply_le (u x) j)

/-- From `MemH0CurlOn Ω v w`, extending `v` and `w` by zero to `ℝ³` yields `∇ × ṽ = w̃` in
`𝓢'(Euclid3, ℂ)` componentwise. -/
private lemma distributional_curl_indicator_of_memH0CurlOn {Ω : Set Euclid3}
    (hΩ : MeasurableSet Ω) {v w : Euclid3 → Vec3C} (h : MemH0CurlOn Ω v w) :
    let V (j : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) :=
      (indicator_component_memLp hΩ h.1 j).toLp _
    let W (j : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) :=
      (indicator_component_memLp hΩ h.2.1 j).toLp _
    ∂_{eVec 1} (V 2 : 𝓢'(Euclid3, ℂ)) - ∂_{eVec 2} (V 1 : 𝓢'(Euclid3, ℂ)) =
        (W 0 : 𝓢'(Euclid3, ℂ)) ∧
      ∂_{eVec 2} (V 0 : 𝓢'(Euclid3, ℂ)) - ∂_{eVec 0} (V 2 : 𝓢'(Euclid3, ℂ)) =
        (W 1 : 𝓢'(Euclid3, ℂ)) ∧
      ∂_{eVec 0} (V 1 : 𝓢'(Euclid3, ℂ)) - ∂_{eVec 1} (V 0 : 𝓢'(Euclid3, ℂ)) =
        (W 2 : 𝓢'(Euclid3, ℂ)) := by
  intro V W
  have htest (k : Fin 3) (φ : 𝓢(Euclid3, ℝ)) :
      let Φ : Euclid3 → Vec3C := fun x ↦ ((φ x : ℝ) : ℂ) • EuclideanSpace.single k 1
      (∫ x in Ω, ∑ j : Fin 3, classicalCurlVec3C Φ x j * v x j) =
        ∫ x in Ω, ((φ x : ℝ) : ℂ) * w x k := by
    intro Φ
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (Complex.ofRealCLM.contDiff.comp (φ.smooth ⊤)).smul contDiff_const
    have hEq := congrArg (starRingEnd ℂ) (h.2.2 Φ hΦ_cd)
    rw [← integral_conj, ← integral_conj] at hEq
    have hreal (x : Euclid3) (j : Fin 3) :
        star (classicalCurlVec3C Φ x j) = classicalCurlVec3C Φ x j := by
      have hpd (i m : Fin 3) :
          star (partialDerivComplex i (fun y ↦ Φ y m) x) =
            partialDerivComplex i (fun y ↦ Φ y m) x := by
        by_cases hmk : m = k
        · subst hmk
          have hfn : (fun y ↦ Φ y m) = fun y ↦ ((φ y : ℝ) : ℂ) := by
            ext y; simp [Φ]
          have hcd_real : ContDiff ℝ ∞ (fun y ↦ ((φ y : ℝ) : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp (φ.smooth ⊤)
          rw [hfn, partialDerivComplex_eq_re_add_I_im hcd_real]
          simp [partialDerivReal_apply]
        · have hfn : (fun y ↦ Φ y m) = 0 := by
            ext y; simp [Φ, hmk]
          simp [hfn, partialDerivComplex_apply]
      fin_cases j
      · change star (classicalCurlVec3C Φ x 0) = classicalCurlVec3C Φ x 0
        rw [classicalCurlVec3C_apply_zero, star_sub, hpd, hpd]
      · change star (classicalCurlVec3C Φ x 1) = classicalCurlVec3C Φ x 1
        rw [classicalCurlVec3C_apply_one, star_sub, hpd, hpd]
      · change star (classicalCurlVec3C Φ x 2) = classicalCurlVec3C Φ x 2
        rw [classicalCurlVec3C_apply_two, star_sub, hpd, hpd]
    have hlhs : (∫ x in Ω, (starRingEnd ℂ) ⟪v x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in Ω, ∑ j : Fin 3, classicalCurlVec3C Φ x j * v x j := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_conj_symm, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, hreal x j, mul_comm]
    have hrhs : (∫ x in Ω, (starRingEnd ℂ) ⟪w x, Φ x⟫_ℂ) =
        ∫ x in Ω, ((φ x : ℝ) : ℂ) * w x k := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_conj_symm, PiLp.inner_apply]
      rw [Finset.sum_eq_single k]
      · simp [Φ, RCLike.inner_apply, mul_comm]
      · intro j _ hjk
        simp [Φ, hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hlhs, ← hrhs]
    exact hEq
  have hpair (j : Fin 3) (ψ : 𝓢(Euclid3, ℝ)) :
      ((V j : 𝓢'(Euclid3, ℂ)) (ψ.postcompCLM Complex.ofRealCLM)) =
        ∫ x in Ω, ((ψ x : ℝ) : ℂ) * v x j := by
    rw [Lp.toTemperedDistribution_apply, ← integral_indicator hΩ]
    refine integral_congr_ae ((indicator_component_memLp hΩ h.1 j).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [V]
    rw [hx]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
  have hpairW (j : Fin 3) (ψ : 𝓢(Euclid3, ℝ)) :
      ((W j : 𝓢'(Euclid3, ℂ)) (ψ.postcompCLM Complex.ofRealCLM)) =
        ∫ x in Ω, ((ψ x : ℝ) : ℂ) * w x j := by
    rw [Lp.toTemperedDistribution_apply, ← integral_indicator hΩ]
    refine integral_congr_ae ((indicator_component_memLp hΩ h.2.1 j).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [W]
    rw [hx]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
  have hpairDeriv (i j : Fin 3) (φ : 𝓢(Euclid3, ℝ)) :
      (∂_{eVec i} (V j : 𝓢'(Euclid3, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
        -∫ x in Ω, ((partialDerivReal i φ x : ℝ) : ℂ) * v x j := by
    have hpost : ∂_{eVec i} (φ.postcompCLM Complex.ofRealCLM) =
        (∂_{eVec i} φ).postcompCLM Complex.ofRealCLM := by
      ext x
      have hd := (φ.smooth ⊤).differentiable (by simp) x
      have hd' : DifferentiableAt ℝ (φ.postcompCLM Complex.ofRealCLM) x :=
        Complex.ofRealCLM.differentiableAt.comp x hd
      rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.postcompCLM_apply,
        SchwartzMap.lineDerivOp_apply, hd.lineDeriv_eq_fderiv, hd'.lineDeriv_eq_fderiv]
      have hfd := (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      exact congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (eVec i)) hfd
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, hpost, hpair j (∂_{eVec i} φ)]
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    simp only [SchwartzMap.lineDerivOp_apply, partialDerivReal_apply, eVec,
      (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hpd_ofReal (i : Fin 3) (φ : 𝓢(Euclid3, ℝ)) (x : Euclid3) :
      partialDerivComplex i (fun y ↦ ((φ y : ℝ) : ℂ)) x = ((partialDerivReal i φ x : ℝ) : ℂ) := by
    have hcd_real : ContDiff ℝ ∞ (fun y ↦ ((φ y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (φ.smooth ⊤)
    rw [partialDerivComplex_eq_re_add_I_im hcd_real]
    simp [partialDerivReal_apply]
  have hint_schwartz (ψ : 𝓢(Euclid3, ℝ)) (j : Fin 3) :
      IntegrableOn (fun x ↦ ((ψ x : ℝ) : ℂ) * v x j) Ω volume := by
    have hψ : MemLp (fun x ↦ ((ψ x : ℝ) : ℂ)) 2 (volume.restrict Ω) :=
      ((ψ.postcompCLM Complex.ofRealCLM).memLp 2 (μ := volume)).restrict Ω
    have hv : MemLp (fun x ↦ v x j) 2 (volume.restrict Ω) :=
      (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' h.1
    exact hψ.integrable_mul hv
  have hcurleq : ∀ k a b : Fin 3,
      (∀ (φ : 𝓢(Euclid3, ℝ)) (x : Euclid3),
        ∑ j : Fin 3, classicalCurlVec3C (fun y ↦ ((φ y : ℝ) : ℂ) • EuclideanSpace.single k 1) x j *
          v x j =
        ((partialDerivReal b φ x : ℝ) : ℂ) * v x a -
          ((partialDerivReal a φ x : ℝ) : ℂ) * v x b) →
      ∂_{eVec a} (V b : 𝓢'(Euclid3, ℂ)) - ∂_{eVec b} (V a : 𝓢'(Euclid3, ℂ)) =
        (W k : 𝓢'(Euclid3, ℂ)) := by
    intro k a b hsum
    apply TemperedDistribution.ext_real
    intro φ _
    rw [sub_apply, hpairDeriv a b φ, hpairDeriv b a φ, hpairW k φ, ← htest k φ]
    have heq : (∫ x in Ω, ∑ j : Fin 3,
        classicalCurlVec3C (fun y ↦ ((φ y : ℝ) : ℂ) • EuclideanSpace.single k 1) x j * v x j) =
        ∫ x in Ω, (((partialDerivReal b φ x : ℝ) : ℂ) * v x a -
          ((partialDerivReal a φ x : ℝ) : ℂ) * v x b) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ hsum φ x)
    have hdb : IntegrableOn (fun x ↦ ((partialDerivReal b φ x : ℝ) : ℂ) * v x a) Ω volume := by
      have h1 := hint_schwartz (∂_{eVec b} φ) a
      refine h1.congr_fun (fun x _ ↦ ?_) hΩ
      simp [SchwartzMap.lineDerivOp_apply, partialDerivReal_apply, eVec,
        (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hda : IntegrableOn (fun x ↦ ((partialDerivReal a φ x : ℝ) : ℂ) * v x b) Ω volume := by
      have h1 := hint_schwartz (∂_{eVec a} φ) b
      refine h1.congr_fun (fun x _ ↦ ?_) hΩ
      simp [SchwartzMap.lineDerivOp_apply, partialDerivReal_apply, eVec,
        (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [heq, integral_sub hdb hda]
    ring
  have hsingle_eval (k m : Fin 3) (φ : 𝓢(Euclid3, ℝ)) :
      (fun y ↦ (((φ y : ℝ) : ℂ) • (EuclideanSpace.single k (1 : ℂ) : Vec3C)) m) =
        if m = k then (fun y ↦ ((φ y : ℝ) : ℂ)) else 0 := by
    ext y
    by_cases hmk : m = k <;> simp [hmk]
  refine ⟨hcurleq 0 1 2 fun φ x ↦ ?_, hcurleq 1 2 0 fun φ x ↦ ?_, hcurleq 2 0 1 fun φ x ↦ ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hsingle_eval, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, hpd_ofReal]
    simp [partialDerivComplex_apply]
    ring
  · rw [Fin.sum_univ_three]
    simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hsingle_eval, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, hpd_ofReal]
    simp [partialDerivComplex_apply]
    ring
  · rw [Fin.sum_univ_three]
    simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hsingle_eval, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, hpd_ofReal]
    simp [partialDerivComplex_apply]
    ring

/-- Assembles a real `W^{1,2}(U)` function from its `L²(U)` value and coordinate weak partial
derivatives along the standard basis of `ℝ³`, with an explicit norm bound. -/
private lemma exists_w1p_from_partials {U : Opens Euclid3}
    (u₀ : Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (d : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (hd : ∀ k : Fin 3, TauCeti.HasWeakLineDerivOn volume U u₀ (d k) (eVec k)) :
    ∃ w : TauCeti.W1p volume U 2,
      TauCeti.W1p.value w = u₀ ∧
      (∀ k : Fin 3,
        (fun x ↦ inner ℝ (TauCeti.W1p.gradient w x) (eVec k)) =ᵐ[
          volume.restrict (U : Set Euclid3)] d k) ∧
      ‖w‖ ≤ ‖u₀‖ + ∑ k : Fin 3, ‖d k‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (k : Fin 3) : b k = eVec k := EuclideanSpace.basisFun_apply (Fin 3) ℝ k
  let g : Lp Euclid3 2 (volume.restrict (U : Set Euclid3)) :=
    ∑ k : Fin 3, (ContinuousLinearMap.toSpanSingleton ℝ (eVec k)).compLp (d k)
  have hg_inner (k : Fin 3) :
      (fun x ↦ innerSL ℝ (g x) (eVec k)) =ᵐ[volume.restrict (U : Set Euclid3)] d k := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (eVec i)).compLp (d i)),
      ae_all_iff.mpr fun i : Fin 3 ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (eVec i)).coeFn_compLp (d i)]
      with x hsum hcomp
    dsimp only [g]
    rw [hsum, innerSL_apply_apply, sum_inner]
    rw [Finset.sum_eq_single k]
    · rw [hcomp k, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left]
      simp [eVec]
    · intro i _ hik
      rw [hcomp i, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left]
      simp [eVec, EuclideanSpace.inner_single_right, hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hwf : TauCeti.HasWeakFDerivOn volume U u₀ (fun x ↦ innerSL ℝ (g x)) := by
    refine b.toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp u₀).locallyIntegrable one_le_two))
      fun k ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, hb k]
    exact (hd k).congr_ae_deriv (hg_inner k).symm
  refine ⟨TauCeti.W1p.mk u₀ g hwf, TauCeti.W1p.value_mk u₀ g hwf, fun k ↦ ?_, ?_⟩
  · rw [TauCeti.W1p.gradient_mk]
    exact hg_inner k
  · have hgnorm : ‖g‖ ≤ ∑ k : Fin 3, ‖d k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hL : ‖ContinuousLinearMap.toSpanSingleton ℝ (eVec k)‖ ≤ 1 := by
        simp [eVec, ContinuousLinearMap.norm_toSpanSingleton]
      calc ‖(ContinuousLinearMap.toSpanSingleton ℝ (eVec k)).compLp (d k)‖
          ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ (eVec k)‖ * ‖d k‖ :=
            ContinuousLinearMap.norm_compLp_le _ _
        _ ≤ 1 * ‖d k‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖d k‖ := one_mul _
    calc ‖TauCeti.W1p.mk u₀ g hwf‖
        ≤ ‖TauCeti.W1p.value (TauCeti.W1p.mk u₀ g hwf)‖ +
            ‖TauCeti.W1p.gradient (TauCeti.W1p.mk u₀ g hwf)‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
      _ = ‖u₀‖ + ‖g‖ := by rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      _ ≤ ‖u₀‖ + ∑ k : Fin 3, ‖d k‖ := by gcongr

/-- Assembles a real `W^{2,2}(U)` function from its `L²(U)` value, first coordinate weak partials,
and second coordinate weak partials, with an explicit norm bound. -/
private lemma exists_wkp_two_from_partials {U : Opens Euclid3}
    (u₀ : Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (d : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (h : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (hd : ∀ j : Fin 3, TauCeti.HasWeakLineDerivOn volume U u₀ (d j) (eVec j))
    (hh : ∀ k j : Fin 3, TauCeti.HasWeakLineDerivOn volume U (d j) (h k j) (eVec k)) :
    ∃ w : TauCeti.Wkp volume U 2 2,
      TauCeti.Wkp.value 2 w = u₀ ∧
      ‖w‖ ≤ ‖u₀‖ + (∑ j : Fin 3, ‖d j‖) + ∑ k : Fin 3, ∑ j : Fin 3, ‖h k j‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (k : Fin 3) : b k = eVec k := EuclideanSpace.basisFun_apply (Fin 3) ℝ k
  obtain ⟨w₁, hw₁_val, hw₁_grad, hw₁_norm⟩ := exists_w1p_from_partials u₀ d hd
  let L (k j : Fin 3) : ℝ →L[ℝ] (Euclid3 →L[ℝ] Euclid3) :=
    ContinuousLinearMap.toSpanSingleton ℝ ((innerSL ℝ (eVec k)).smulRight (eVec j))
  let D : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict (U : Set Euclid3)) :=
    ∑ k : Fin 3, ∑ j : Fin 3, (L k j).compLp (h k j)
  have hD_apply (k : Fin 3) :
      (fun x ↦ D x (eVec k)) =ᵐ[volume.restrict (U : Set Euclid3)]
        fun x ↦ ∑ j : Fin 3, (h k j x) • eVec j := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun a : Fin 3 ↦ ∑ j : Fin 3, (L a j).compLp (h a j)),
      ae_all_iff.mpr fun a : Fin 3 ↦ Lp.coeFn_fun_finsetSum Finset.univ
        (fun j : Fin 3 ↦ (L a j).compLp (h a j)),
      ae_all_iff.mpr fun a : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 3 ↦
        (L a j).coeFn_compLp (h a j)] with x hsum1 hsum2 hcomp
    dsimp only [D]
    rw [hsum1, sum_apply]
    rw [Finset.sum_eq_single k]
    · rw [hsum2 k, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcomp k j]
      simp [L, eVec, innerSL_apply_apply]
    · intro a _ hak
      rw [hsum2 a, sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcomp a j]
      simp [L, eVec, innerSL_apply_apply, EuclideanSpace.inner_single_right, hak]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hgrad_sum :
      (fun x ↦ TauCeti.W1p.gradient w₁ x) =ᵐ[volume.restrict (U : Set Euclid3)]
        fun x ↦ ∑ j : Fin 3, (d j x) • eVec j := by
    filter_upwards [ae_all_iff.mpr hw₁_grad] with x hx
    ext j
    have hsum_j : (∑ i : Fin 3, (d i x) • eVec i) j = d j x := by
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp [eVec]
    rw [hsum_j]
    simpa [eVec, EuclideanSpace.inner_single_right] using hx j
  let w₁' : TauCeti.Wkp volume U 2 1 := w₁
  have hD_weak : TauCeti.HasWeakFDerivOn volume U (TauCeti.Wkp.iteratedGradient 0 w₁') D := by
    rw [TauCeti.Wkp.iteratedGradient_zero]
    refine b.toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two))
      fun k ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, hb k]
    have hsum_wd : TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ ∑ j : Fin 3, (d j x) • eVec j)
        (fun x ↦ ∑ j : Fin 3, (h k j x) • eVec j) (eVec k) := by
      have hterm (j : Fin 3) :
          TauCeti.HasWeakLineDerivOn volume U
            (fun x ↦ (d j x) • eVec j) (fun x ↦ (h k j x) • eVec j) (eVec k) := by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
          (hh k j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (eVec j))
      simpa only [Finset.sum_apply] using
        TauCeti.HasWeakLineDerivOn.sum Finset.univ fun j _ ↦ hterm j
    exact (hsum_wd.congr_ae hgrad_sum.symm).congr_ae_deriv (hD_apply k).symm
  let w : TauCeti.Wkp volume U 2 2 := TauCeti.Wkp.mk 0 w₁' D hD_weak
  refine ⟨w, ?_, ?_⟩
  · dsimp only [w]
    rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one]
    exact hw₁_val
  · have hDnorm : ‖D‖ ≤ ∑ k : Fin 3, ∑ j : Fin 3, ‖h k j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hL : ‖L k j‖ ≤ 1 := by
        rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_smulRight_apply,
          innerSL_apply_norm]
        simp [eVec]
      calc ‖(L k j).compLp (h k j)‖ ≤ ‖L k j‖ * ‖h k j‖ := ContinuousLinearMap.norm_compLp_le _ _
        _ ≤ 1 * ‖h k j‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖h k j‖ := one_mul _
    calc ‖w‖ ≤ ‖TauCeti.Wkp.lowerOrder 1 w‖ + ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
            TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
      _ = ‖w₁'‖ + ‖D‖ := by
            dsimp only [w]
            rw [TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk]
      _ ≤ (‖u₀‖ + ∑ j : Fin 3, ‖d j‖) + ∑ k : Fin 3, ∑ j : Fin 3, ‖h k j‖ :=
            add_le_add hw₁_norm hDnorm

/-- Universal constant controlling the whole-space Bessel-resolvent Hodge splitting norms. -/
def hodgeResolventConst : ℝ := 45

lemma hodgeResolventConst_nonneg : 0 ≤ hodgeResolventConst := by
  unfold hodgeResolventConst; norm_num

/-- **Whole-space Bessel-resolvent Hodge splitting** for $(v, w) \in \mathbf{H}_0(\mathrm{curl},
\Omega)$. Extending $(v, w)$ by zero to $\mathbb{R}^3$ produces $a \in H^1(\mathbb{R}^3;
\mathbb{C}^3)$ and $\varphi \in H^1(\mathbb{R}^3; \mathbb{C})$ with
$\mathbf{1}_\Omega v = a + \nabla\varphi$ a.e. on $\mathbb{R}^3$, explicit $L^2$-norm bounds on
$a, \nabla a, \varphi, \nabla\varphi$, and $W^{2,2}$ regularity of $\mathrm{Re}\,\varphi$ and
$\mathrm{Im}\,\varphi$ on the open exterior $(\overline{\Omega})^c$. -/
theorem exists_hodgeResolvent_splitting {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {v w : Euclid3 → Vec3C} (h : MemH0CurlOn Ω v w) :
    ∃ (a : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3))
      (da : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure Euclid3))
      (φ : Lp ℂ 2 (volume : Measure Euclid3))
      (dφ : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3))
      (φ_re_top φ_im_top : TauCeti.W1p volume (⊤ : Opens Euclid3) 2)
      (φ_re_ext φ_im_ext :
        TauCeti.Wkp volume ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩ 2 2),
      (∀ j, (fun x ↦ a j x + dφ j x) =ᵐ[volume] Ω.indicator (fun x ↦ v x j)) ∧
      (∀ k j, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3)
        (a j) (da k j) (EuclideanSpace.single k 1)) ∧
      (∀ k, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3)
        φ (dφ k) (EuclideanSpace.single k 1)) ∧
      ((TauCeti.W1p.value φ_re_top : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ (φ x).re) ∧
      ((TauCeti.W1p.value φ_im_top : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ (φ x).im) ∧
      ((TauCeti.Wkp.value 2 φ_re_ext : Euclid3 → ℝ) =ᵐ[volume.restrict (closure Ω)ᶜ]
        fun x ↦ (φ x).re) ∧
      ((TauCeti.Wkp.value 2 φ_im_ext : Euclid3 → ℝ) =ᵐ[volume.restrict (closure Ω)ᶜ]
        fun x ↦ (φ x).im) ∧
      (∀ j, ‖a j‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) ∧
      (∀ k j, ‖da k j‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) ∧
      (‖φ‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) ∧
      (∀ k, ‖dφ k‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) ∧
      (‖φ_re_ext‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) ∧
      (‖φ_im_ext‖ ≤ hodgeResolventConst *
        (lpNorm v 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω))) := by
  let V (j : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) :=
    (indicator_component_memLp hΩ.measurableSet h.1 j).toLp _
  let W (j : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) :=
    (indicator_component_memLp hΩ.measurableSet h.2.1 j).toLp _
  have hV_norm (j : Fin 3) : ‖V j‖ ≤ lpNorm v 2 (volume.restrict Ω) :=
    norm_indicator_component_le hΩ.measurableSet h.1 j
  have hW_norm (j : Fin 3) : ‖W j‖ ≤ lpNorm w 2 (volume.restrict Ω) :=
    norm_indicator_component_le hΩ.measurableSet h.2.1 j
  have hcurl := distributional_curl_indicator_of_memH0CurlOn hΩ.measurableSet h
  -- Bounded Fourier multiplier pieces in L²(ℝ³; ℂ).
  let M₀ : Lp ℂ 2 (volume : Measure Euclid3) → Lp ℂ 2 (volume : Measure Euclid3) :=
    boundedFourierMultiplierLp hasTemperateGrowth_besselNegTwoSymbol norm_besselNegTwoSymbol_le
  let M₁ (k : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) → Lp ℂ 2 (volume : Measure Euclid3) :=
    boundedFourierMultiplierLp (hasTemperateGrowth_derivBesselNegTwoSymbol k)
      (norm_derivBesselNegTwoSymbol_le k)
  let M₂ (k l : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) → Lp ℂ 2 (volume : Measure Euclid3) :=
    boundedFourierMultiplierLp (hasTemperateGrowth_deriv2BesselNegTwoSymbol k l)
      (norm_deriv2BesselNegTwoSymbol_le k l)
  let c₂ : ℂ := (((2 * π) ^ 2)⁻¹ : ℝ)
  have hc₂_norm : ‖c₂‖ = ((2 * π) ^ 2)⁻¹ := by
    simp [c₂, Complex.norm_real]
  let a : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3)
    | 0 => M₀ (V 0) + c₂ • (M₁ 1 (W 2) - M₁ 2 (W 1))
    | 1 => M₀ (V 1) + c₂ • (M₁ 2 (W 0) - M₁ 0 (W 2))
    | 2 => M₀ (V 2) + c₂ • (M₁ 0 (W 1) - M₁ 1 (W 0))
  let da (k : Fin 3) : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3)
    | 0 => M₁ k (V 0) + c₂ • (M₂ k 1 (W 2) - M₂ k 2 (W 1))
    | 1 => M₁ k (V 1) + c₂ • (M₂ k 2 (W 0) - M₂ k 0 (W 2))
    | 2 => M₁ k (V 2) + c₂ • (M₂ k 0 (W 1) - M₂ k 1 (W 0))
  let φ : Lp ℂ 2 (volume : Measure Euclid3) :=
    (-c₂) • (M₁ 0 (V 0) + M₁ 1 (V 1) + M₁ 2 (V 2))
  let dφ (k : Fin 3) : Lp ℂ 2 (volume : Measure Euclid3) :=
    (-c₂) • (M₂ k 0 (V 0) + M₂ k 1 (V 1) + M₂ k 2 (V 2))
  -- Identify M₀, M₁, M₂ as tempered distributions.
  have hM₀_td (f : Lp ℂ 2 (volume : Measure Euclid3)) :
      (M₀ f : 𝓢'(Euclid3, ℂ)) = besselPotential Euclid3 ℂ (-2) (f : 𝓢'(Euclid3, ℂ)) :=
    toTemperedDistribution_boundedFourierMultiplierLp _ _ f
  have hM₁_td (k : Fin 3) (f : Lp ℂ 2 (volume : Measure Euclid3)) :
      (M₁ k f : 𝓢'(Euclid3, ℂ)) =
        ∂_{eVec k} (besselPotential Euclid3 ℂ (-2) (f : 𝓢'(Euclid3, ℂ))) := by
    rw [toTemperedDistribution_boundedFourierMultiplierLp, lineDerivOp_besselPotential_neg_two]
  have hM₂_td (k l : Fin 3) (f : Lp ℂ 2 (volume : Measure Euclid3)) :
      (M₂ k l f : 𝓢'(Euclid3, ℂ)) =
        ∂_{eVec k} (∂_{eVec l} (besselPotential Euclid3 ℂ (-2) (f : 𝓢'(Euclid3, ℂ)))) := by
    rw [toTemperedDistribution_boundedFourierMultiplierLp,
      lineDerivOp_lineDerivOp_besselPotential_neg_two]
  -- Weak derivatives of `a` and `φ` on `ℝ³` via
  -- `hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq`.
  have hda_td (k j : Fin 3) :
      ∂_{eVec k} (a j : 𝓢'(Euclid3, ℂ)) = (da k j : 𝓢'(Euclid3, ℂ)) := by
    fin_cases j <;>
    simp only [a, da, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub,
      Lp.toTemperedDistribution_smul, LineDeriv.lineDerivOp_add, lineDerivOp_sub_td,
      LineDeriv.lineDerivOp_smul, hM₀_td, hM₁_td, hM₂_td]
  have hdφ_td (k : Fin 3) :
      ∂_{eVec k} (φ : 𝓢'(Euclid3, ℂ)) = (dφ k : 𝓢'(Euclid3, ℂ)) := by
    simp only [φ, dφ, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
      LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul, hM₁_td, hM₂_td]
  have hda_weak (k j : Fin 3) :
      TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3) (a j) (da k j) (eVec k) :=
    TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (hda_td k j)
  have hdφ_weak (k : Fin 3) :
      TauCeti.HasWeakLineDerivOn volume (⊤ : Opens Euclid3) φ (dφ k) (eVec k) :=
    TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (hdφ_td k)
  -- Algebraic Hodge identity in `𝓢'(Euclid3, ℂ)`: `a j + dφ j = V j`.
  let U (j : Fin 3) : 𝓢'(Euclid3, ℂ) := besselPotential Euclid3 ℂ (-2) (V j : 𝓢'(Euclid3, ℂ))
  let Y (j : Fin 3) : 𝓢'(Euclid3, ℂ) := besselPotential Euclid3 ℂ (-2) (W j : 𝓢'(Euclid3, ℂ))
  have hY₀ : Y 0 = ∂_{eVec 1} (U 2) - ∂_{eVec 2} (U 1) := by
    dsimp only [Y, U]
    rw [← hcurl.1, map_sub, ← lineDerivOp_besselPotential_comm, ← lineDerivOp_besselPotential_comm]
  have hY₁ : Y 1 = ∂_{eVec 2} (U 0) - ∂_{eVec 0} (U 2) := by
    dsimp only [Y, U]
    rw [← hcurl.2.1, map_sub, ← lineDerivOp_besselPotential_comm,
      ← lineDerivOp_besselPotential_comm]
  have hY₂ : Y 2 = ∂_{eVec 0} (U 1) - ∂_{eVec 1} (U 0) := by
    dsimp only [Y, U]
    rw [← hcurl.2.2, map_sub, ← lineDerivOp_besselPotential_comm,
      ← lineDerivOp_besselPotential_comm]
  have hreconstruct (j : Fin 3) :
      U j - c₂ • (∂_{eVec 0} (∂_{eVec 0} (U j)) + ∂_{eVec 1} (∂_{eVec 1} (U j)) +
        ∂_{eVec 2} (∂_{eVec 2} (U j))) = (V j : 𝓢'(Euclid3, ℂ)) := by
    have hlap : Δ (U j) =
        ∂_{eVec 0} (∂_{eVec 0} (U j)) + ∂_{eVec 1} (∂_{eVec 1} (U j)) +
        ∂_{eVec 2} (∂_{eVec 2} (U j)) := by
      rw [laplacian_eq_sum_lineDerivOp_basis, Fin.sum_univ_three]
    have hsm : c₂ • Δ (U j) = (((2 * π) ^ 2)⁻¹ : ℝ) • Δ (U j) :=
      algebraMap_smul ℂ (((2 * π) ^ 2)⁻¹ : ℝ) (Δ (U j))
    rw [← hlap, hsm, ← besselPotential_two_eq_sub_laplacian (U j)]
    simp [U]
  have hsplit_aux (i j k : Fin 3)
      (hdiv : ∂_{eVec i} (∂_{eVec 0} (U 0)) + ∂_{eVec i} (∂_{eVec 1} (U 1)) +
          ∂_{eVec i} (∂_{eVec 2} (U 2)) =
        ∂_{eVec i} (∂_{eVec i} (U i)) + ∂_{eVec i} (∂_{eVec j} (U j)) +
          ∂_{eVec i} (∂_{eVec k} (U k)))
      (hlap : ∂_{eVec 0} (∂_{eVec 0} (U i)) + ∂_{eVec 1} (∂_{eVec 1} (U i)) +
          ∂_{eVec 2} (∂_{eVec 2} (U i)) =
        ∂_{eVec i} (∂_{eVec i} (U i)) + ∂_{eVec j} (∂_{eVec j} (U i)) +
          ∂_{eVec k} (∂_{eVec k} (U i)))
      (hYk : Y k = ∂_{eVec i} (U j) - ∂_{eVec j} (U i))
      (hYj : Y j = ∂_{eVec k} (U i) - ∂_{eVec i} (U k)) :
      U i + c₂ • (∂_{eVec j} (Y k) - ∂_{eVec k} (Y j)) +
        (-c₂) • (∂_{eVec i} (∂_{eVec 0} (U 0)) + ∂_{eVec i} (∂_{eVec 1} (U 1)) +
          ∂_{eVec i} (∂_{eVec 2} (U 2))) = (V i : 𝓢'(Euclid3, ℂ)) := by
    rw [hYk, hYj, hdiv, lineDerivOp_sub_td, lineDerivOp_sub_td,
      lineDerivOp_comm (eVec j) (eVec i), lineDerivOp_comm (eVec k) (eVec i), ← hreconstruct i,
      hlap, neg_smul, ← sub_eq_add_neg, add_sub_assoc, ← smul_sub]
    have hsub : (∂_{eVec i} (∂_{eVec j} (U j)) - ∂_{eVec j} (∂_{eVec j} (U i)) -
          (∂_{eVec k} (∂_{eVec k} (U i)) - ∂_{eVec i} (∂_{eVec k} (U k)))) -
        (∂_{eVec i} (∂_{eVec i} (U i)) + ∂_{eVec i} (∂_{eVec j} (U j)) +
          ∂_{eVec i} (∂_{eVec k} (U k))) =
        -(∂_{eVec i} (∂_{eVec i} (U i)) + ∂_{eVec j} (∂_{eVec j} (U i)) +
          ∂_{eVec k} (∂_{eVec k} (U i))) := by abel
    rw [hsub, smul_neg, sub_eq_add_neg]
  have hsplit_td (j : Fin 3) :
      ((a j + dφ j : Lp ℂ 2 volume) : 𝓢'(Euclid3, ℂ)) = (V j : 𝓢'(Euclid3, ℂ)) := by
    rw [Lp.toTemperedDistribution_add]
    fin_cases j
    · simp only [a, dφ, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub,
        Lp.toTemperedDistribution_smul, hM₀_td, hM₁_td, hM₂_td]
      exact hsplit_aux 0 1 2 rfl rfl hY₂ hY₁
    · simp only [a, dφ, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub,
        Lp.toTemperedDistribution_smul, hM₀_td, hM₁_td, hM₂_td]
      exact hsplit_aux 1 2 0 (by abel) (by abel) hY₀ hY₂
    · simp only [a, dφ, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub,
        Lp.toTemperedDistribution_smul, hM₀_td, hM₁_td, hM₂_td]
      exact hsplit_aux 2 0 1 (by abel) (by abel) hY₁ hY₀
  have hsplit_ae (j : Fin 3) :
      (fun x ↦ a j x + dφ j x) =ᵐ[volume] Ω.indicator (fun x ↦ v x j) := by
    have hlp_ae : ((a j + dφ j : Lp ℂ 2 volume) : Euclid3 → ℂ) =ᵐ[volume] (V j : Euclid3 → ℂ) := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (a j + dφ j)
        ((Lp.memLp (V j)).locallyIntegrable one_le_two) fun ψ ↦ ?_
      rw [hsplit_td j, Lp.toTemperedDistribution_apply]
    filter_upwards [Lp.coeFn_add (a j) (dφ j), hlp_ae,
      (indicator_component_memLp hΩ.measurableSet h.1 j).coeFn_toLp] with x h1 h2 h3
    rw [← Pi.add_apply, ← h1, h2, h3]
  -- Explicit norm bounds for `a`, `da`, `φ`, `dφ`.
  let Nv : ℝ := lpNorm v 2 (volume.restrict Ω)
  let Nw : ℝ := lpNorm w 2 (volume.restrict Ω)
  have hNv : 0 ≤ Nv := lpNorm_nonneg
  have hNw : 0 ≤ Nw := lpNorm_nonneg
  have hM₀V (j : Fin 3) : ‖M₀ (V j)‖ ≤ Nv := by
    calc ‖M₀ (V j)‖ ≤ 1 * ‖V j‖ :=
            norm_boundedFourierMultiplierLp_le _ zero_le_one _ (V j)
      _ = ‖V j‖ := one_mul _
      _ ≤ Nv := hV_norm j
  have hM₁V (k j : Fin 3) : ‖M₁ k (V j)‖ ≤ π * Nv :=
    (norm_boundedFourierMultiplierLp_le _ Real.pi_pos.le _ (V j)).trans
      (mul_le_mul_of_nonneg_left (hV_norm j) Real.pi_pos.le)
  have hM₁W (k j : Fin 3) : ‖M₁ k (W j)‖ ≤ π * Nw :=
    (norm_boundedFourierMultiplierLp_le _ Real.pi_pos.le _ (W j)).trans
      (mul_le_mul_of_nonneg_left (hW_norm j) Real.pi_pos.le)
  have hM₂V (k l j : Fin 3) : ‖M₂ k l (V j)‖ ≤ (2 * π) ^ 2 * Nv :=
    (norm_boundedFourierMultiplierLp_le _ (by positivity) _ (V j)).trans
      (mul_le_mul_of_nonneg_left (hV_norm j) (by positivity))
  have hM₂W (k l j : Fin 3) : ‖M₂ k l (W j)‖ ≤ (2 * π) ^ 2 * Nw :=
    (norm_boundedFourierMultiplierLp_le _ (by positivity) _ (W j)).trans
      (mul_le_mul_of_nonneg_left (hW_norm j) (by positivity))
  have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
  have hpi_lt : π < (4 : ℝ) := Real.pi_lt_four
  have hc₂_le : ((2 * π) ^ 2)⁻¹ ≤ (1 : ℝ) := by
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hc₂_pi_le : ((2 * π) ^ 2)⁻¹ * π ≤ (1 : ℝ) := by
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    nlinarith
  have ha_norm (j : Fin 3) : ‖a j‖ ≤ Nv + 2 * Nw := by
    have haux (j₀ a₁ b₁ a₂ b₂ : Fin 3) :
        ‖M₀ (V j₀) + c₂ • (M₁ a₁ (W b₁) - M₁ a₂ (W b₂))‖ ≤ Nv + 2 * Nw := by
      calc ‖M₀ (V j₀) + c₂ • (M₁ a₁ (W b₁) - M₁ a₂ (W b₂))‖
          ≤ ‖M₀ (V j₀)‖ + ‖c₂ • (M₁ a₁ (W b₁) - M₁ a₂ (W b₂))‖ := norm_add_le _ _
        _ ≤ ‖M₀ (V j₀)‖ + ‖c₂‖ * (‖M₁ a₁ (W b₁)‖ + ‖M₁ a₂ (W b₂)‖) := by
            rw [norm_smul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
        _ ≤ Nv + ((2 * π) ^ 2)⁻¹ * (π * Nw + π * Nw) := by
            rw [hc₂_norm]
            gcongr
            · exact hM₀V j₀
            · exact hM₁W a₁ b₁
            · exact hM₁W a₂ b₂
        _ = Nv + 2 * (((2 * π) ^ 2)⁻¹ * π) * Nw := by ring
        _ ≤ Nv + 2 * 1 * Nw := by gcongr
        _ = Nv + 2 * Nw := by ring
    fin_cases j
    · exact haux 0 1 2 2 1
    · exact haux 1 2 0 0 2
    · exact haux 2 0 1 1 0
  have hda_norm (k j : Fin 3) : ‖da k j‖ ≤ 4 * Nv + 2 * Nw := by
    have haux (j₀ a₁ b₁ a₂ b₂ : Fin 3) :
        ‖M₁ k (V j₀) + c₂ • (M₂ k a₁ (W b₁) - M₂ k a₂ (W b₂))‖ ≤ 4 * Nv + 2 * Nw := by
      calc ‖M₁ k (V j₀) + c₂ • (M₂ k a₁ (W b₁) - M₂ k a₂ (W b₂))‖
          ≤ ‖M₁ k (V j₀)‖ + ‖c₂ • (M₂ k a₁ (W b₁) - M₂ k a₂ (W b₂))‖ := norm_add_le _ _
        _ ≤ ‖M₁ k (V j₀)‖ + ‖c₂‖ * (‖M₂ k a₁ (W b₁)‖ + ‖M₂ k a₂ (W b₂)‖) := by
            rw [norm_smul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
        _ ≤ π * Nv + ((2 * π) ^ 2)⁻¹ * ((2 * π) ^ 2 * Nw + (2 * π) ^ 2 * Nw) := by
            rw [hc₂_norm]
            gcongr
            · exact hM₁V k j₀
            · exact hM₂W k a₁ b₁
            · exact hM₂W k a₂ b₂
        _ = π * Nv + 2 * Nw := by
            have hne : (2 * π) ^ 2 ≠ 0 := by positivity
            field_simp [hne]; ring
        _ ≤ 4 * Nv + 2 * Nw := by nlinarith
    fin_cases j
    · exact haux 0 1 2 2 1
    · exact haux 1 2 0 0 2
    · exact haux 2 0 1 1 0
  have hφ_norm : ‖φ‖ ≤ 3 * Nv := by
    calc ‖φ‖ = ‖-c₂‖ * ‖M₁ 0 (V 0) + M₁ 1 (V 1) + M₁ 2 (V 2)‖ := norm_smul _ _
      _ ≤ ((2 * π) ^ 2)⁻¹ * (‖M₁ 0 (V 0)‖ + ‖M₁ 1 (V 1)‖ + ‖M₁ 2 (V 2)‖) := by
          rw [norm_neg, hc₂_norm]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (by positivity)
      _ ≤ ((2 * π) ^ 2)⁻¹ * (π * Nv + π * Nv + π * Nv) := by
          gcongr
          · exact hM₁V 0 0
          · exact hM₁V 1 1
          · exact hM₁V 2 2
      _ = 3 * (((2 * π) ^ 2)⁻¹ * π) * Nv := by ring
      _ ≤ 3 * 1 * Nv := by gcongr
      _ = 3 * Nv := by ring
  have hdφ_norm (k : Fin 3) : ‖dφ k‖ ≤ 3 * Nv := by
    calc ‖dφ k‖ = ‖-c₂‖ * ‖M₂ k 0 (V 0) + M₂ k 1 (V 1) + M₂ k 2 (V 2)‖ := norm_smul _ _
      _ ≤ ((2 * π) ^ 2)⁻¹ * (‖M₂ k 0 (V 0)‖ + ‖M₂ k 1 (V 1)‖ + ‖M₂ k 2 (V 2)‖) := by
          rw [norm_neg, hc₂_norm]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (by positivity)
      _ ≤ ((2 * π) ^ 2)⁻¹ * ((2 * π) ^ 2 * Nv + (2 * π) ^ 2 * Nv + (2 * π) ^ 2 * Nv) := by
          gcongr
          · exact hM₂V k 0 0
          · exact hM₂V k 1 1
          · exact hM₂V k 2 2
      _ = 3 * Nv := by
          have hne : (2 * π) ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
  -- Construct whole-space `W^{1,2}(ℝ³)` and exterior `W^{2,2}((closure Ω)ᶜ)` potentials
  -- for `Re(φ)` and `Im(φ)`.
  let Ωext : Opens Euclid3 := ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩
  have hbuild (proj : ℂ →L[ℝ] ℝ) (hproj : ‖proj‖ ≤ 1) :
      ∃ (w_top : TauCeti.W1p volume (⊤ : Opens Euclid3) 2)
        (w_ext : TauCeti.Wkp volume Ωext 2 2),
        ((TauCeti.W1p.value w_top : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ proj (φ x)) ∧
        ((TauCeti.Wkp.value 2 w_ext : Euclid3 → ℝ) =ᵐ[volume.restrict (closure Ω)ᶜ]
          fun x ↦ proj (φ x)) ∧
        ‖w_ext‖ ≤ 45 * (Nv + Nw) := by
    have hvol_top : (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) = volume := by
      simp [Opens.coe_top]
    have u_top_mem : MemLp (fun x ↦ proj (φ x)) 2
        (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
      rw [hvol_top]; exact proj.comp_memLp' (Lp.memLp φ)
    have d_top_mem (k : Fin 3) : MemLp (fun x ↦ proj (dφ k x)) 2
        (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
      rw [hvol_top]; exact proj.comp_memLp' (Lp.memLp (dφ k))
    obtain ⟨w_top, hw_top_val, -, -⟩ := exists_w1p_from_partials (U := (⊤ : Opens Euclid3))
      (u_top_mem.toLp _) (fun k ↦ (d_top_mem k).toLp _) fun k ↦
        (((hdφ_weak k).clm_comp proj).congr_ae u_top_mem.coeFn_toLp.symm).congr_ae_deriv
          (d_top_mem k).coeFn_toLp.symm
    have u_ext_mem : MemLp (fun x ↦ proj (φ x)) 2 (volume.restrict (Ωext : Set Euclid3)) :=
      (proj.comp_memLp' (Lp.memLp φ)).restrict _
    have d_ext_mem (j : Fin 3) :
        MemLp (fun x ↦ -proj (a j x)) 2 (volume.restrict (Ωext : Set Euclid3)) :=
      ((proj.comp_memLp' (Lp.memLp (a j))).neg).restrict _
    have h_ext_mem (k j : Fin 3) :
        MemLp (fun x ↦ -proj (da k j x)) 2 (volume.restrict (Ωext : Set Euclid3)) :=
      ((proj.comp_memLp' (Lp.memLp (da k j))).neg).restrict _
    have hdφ_ext (j : Fin 3) :
        (fun x ↦ proj (dφ j x)) =ᵐ[volume.restrict (Ωext : Set Euclid3)]
          fun x ↦ -proj (a j x) := by
      filter_upwards [ae_restrict_of_ae (hsplit_ae j),
        ae_restrict_mem Ωext.isOpen.measurableSet] with x hx hxext
      have hxΩ : x ∉ Ω := fun hm ↦ hxext (subset_closure hm)
      rw [indicator_of_notMem hxΩ] at hx
      have h1 : dφ j x = -(a j x) := eq_neg_of_add_eq_zero_right hx
      rw [h1, map_neg]
    have hwd_ext1 (j : Fin 3) :
        TauCeti.HasWeakLineDerivOn volume Ωext (u_ext_mem.toLp _) ((d_ext_mem j).toLp _)
          (eVec j) := by
      have h1 := ((hdφ_weak j).mono (le_top : Ωext ≤ ⊤)).clm_comp proj
      exact (h1.congr_ae u_ext_mem.coeFn_toLp.symm).congr_ae_deriv
        ((hdφ_ext j).trans (d_ext_mem j).coeFn_toLp.symm)
    have hwd_ext2 (k j : Fin 3) :
        TauCeti.HasWeakLineDerivOn volume Ωext ((d_ext_mem j).toLp _) ((h_ext_mem k j).toLp _)
          (eVec k) := by
      have h1 := (((hda_weak k j).mono (le_top : Ωext ≤ ⊤)).clm_comp (-proj))
      have h1' : TauCeti.HasWeakLineDerivOn volume Ωext
          (fun x ↦ -proj (a j x)) (fun x ↦ -proj (da k j x)) (eVec k) := h1
      exact (h1'.congr_ae (d_ext_mem j).coeFn_toLp.symm).congr_ae_deriv
        (h_ext_mem k j).coeFn_toLp.symm
    obtain ⟨w_ext, hw_ext_val, hw_ext_norm⟩ :=
      exists_wkp_two_from_partials (u_ext_mem.toLp _) (fun j ↦ (d_ext_mem j).toLp _)
        (fun k j ↦ (h_ext_mem k j).toLp _) hwd_ext1 hwd_ext2
    have hproj_lp_le (f : Lp ℂ 2 (volume : Measure Euclid3))
        (hf : MemLp (fun x ↦ proj (f x)) 2 (volume.restrict (Ωext : Set Euclid3))) :
        ‖hf.toLp _‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine eLpNorm_mono (proj.comp_memLp' (Lp.memLp f)).aestronglyMeasurable fun x ↦ ?_
      calc ‖proj (f x)‖ ≤ ‖proj‖ * ‖f x‖ := proj.le_opNorm _
        _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hproj (norm_nonneg _)
        _ = ‖f x‖ := one_mul _
    have hproj_neg_lp_le (f : Lp ℂ 2 (volume : Measure Euclid3))
        (hf : MemLp (fun x ↦ -proj (f x)) 2 (volume.restrict (Ωext : Set Euclid3))) :
        ‖hf.toLp _‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine eLpNorm_mono ((proj.comp_memLp' (Lp.memLp f)).neg).aestronglyMeasurable fun x ↦ ?_
      rw [norm_neg]
      calc ‖proj (f x)‖ ≤ ‖proj‖ * ‖f x‖ := proj.le_opNorm _
        _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hproj (norm_nonneg _)
        _ = ‖f x‖ := one_mul _
    have hu_ext_le : ‖u_ext_mem.toLp _‖ ≤ 3 * Nv :=
      (hproj_lp_le φ u_ext_mem).trans hφ_norm
    have hd_ext_le (j : Fin 3) : ‖(d_ext_mem j).toLp _‖ ≤ Nv + 2 * Nw :=
      (hproj_neg_lp_le (a j) (d_ext_mem j)).trans (ha_norm j)
    have hh_ext_le (k j : Fin 3) : ‖(h_ext_mem k j).toLp _‖ ≤ 4 * Nv + 2 * Nw :=
      (hproj_neg_lp_le (da k j) (h_ext_mem k j)).trans (hda_norm k j)
    refine ⟨w_top, w_ext, ?_, ?_, ?_⟩
    · rw [hw_top_val]
      simpa only [hvol_top] using u_top_mem.coeFn_toLp
    · rw [hw_ext_val]
      exact u_ext_mem.coeFn_toLp
    · have hsum1 : ∑ j : Fin 3, ‖(d_ext_mem j).toLp _‖ ≤ 3 * (Nv + 2 * Nw) := by
        rw [Fin.sum_univ_three]
        linarith [hd_ext_le 0, hd_ext_le 1, hd_ext_le 2]
      have hsum2 : ∑ k : Fin 3, ∑ j : Fin 3, ‖(h_ext_mem k j).toLp _‖ ≤
          9 * (4 * Nv + 2 * Nw) := by
        rw [Fin.sum_univ_three]
        have hrow (k : Fin 3) : ∑ j : Fin 3, ‖(h_ext_mem k j).toLp _‖ ≤ 3 * (4 * Nv + 2 * Nw) := by
          rw [Fin.sum_univ_three]
          linarith [hh_ext_le k 0, hh_ext_le k 1, hh_ext_le k 2]
        linarith [hrow 0, hrow 1, hrow 2]
      linarith [hw_ext_norm, hu_ext_le, hsum1, hsum2]
  have hre_op : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_op : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  obtain ⟨φ_re_top, φ_re_ext, hre_top, hre_ext, hre_norm⟩ := hbuild Complex.reCLM hre_op
  obtain ⟨φ_im_top, φ_im_ext, him_top, him_ext, him_norm⟩ := hbuild Complex.imCLM him_op
  refine ⟨a, da, φ, dφ, φ_re_top, φ_im_top, φ_re_ext, φ_im_ext,
    hsplit_ae, hda_weak, hdφ_weak, hre_top, him_top, hre_ext, him_ext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; unfold hodgeResolventConst; linarith [ha_norm j]
  · intro k j; unfold hodgeResolventConst; linarith [hda_norm k j]
  · unfold hodgeResolventConst; linarith [hφ_norm]
  · intro k; unfold hodgeResolventConst; linarith [hdφ_norm k]
  · unfold hodgeResolventConst; linarith [hre_norm]
  · unfold hodgeResolventConst; linarith [him_norm]

end WholeSpaceHodgeSplitting

end MeasureTheory
