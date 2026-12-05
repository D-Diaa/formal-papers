module

public import PaperLib.MeasureTheory.Group.QuotientCompactHaar
public import PaperLib.RepresentationTheory.PositiveDefinite.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.Convolution.Kernel

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# `L²` Autocorrelation and Integrally Positive Definite `L∞` Functions

This module develops two core tools of abstract harmonic analysis on locally compact Hausdorff
topological groups `G` with left Haar measure `μ`:

1. **`L²` Autocorrelation (`Folland`, Corollary 3.16)**: for any `f : Lp ℂ 2 μ`, the
   autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` is continuous and of
   positive type (`Group.IsPositiveType`). For any square-integrable representative
   `f₀ : G → ℂ` (`MemLp f₀ 2 μ`), it equals `∫ y, f₀ y * star (f₀ (x⁻¹ * y)) ∂μ`.
2. **Integrally Positive Definite `L∞` Functions (`Folland`, Proposition 3.35)**: a bounded
   almost everywhere strongly measurable function `f : G → ℂ` satisfying
   `0 ≤ ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ` for all `φ ∈ C_c(G, ℂ)` (equivalently
   `0 ≤ ∫ x, (φ* ⋆ φ) x * f x ∂μ` with `φ*(y) = Δ_G^{\mathrm{Mathlib}}(y) \overline{φ(y⁻¹)}`)
   agrees almost everywhere on every `σ`-finite set (and globally on `μ` when `G` is `σ`-compact)
   with a bounded continuous function of positive type, obtained via the Kolmogorov Hilbert space
   of the convolution kernel and weak compactness of closed balls in Hilbert space.

## Main declarations

* `MeasureTheory.Lp.isPositiveType_inner_leftTranslation`,
  `MeasureTheory.Lp.continuous_inner_leftTranslation`,
  `MeasureTheory.Lp.inner_leftTranslation_eq_integral`: positive definiteness, continuity, and
  integral formula for `L²` autocorrelations.
* `MeasureTheory.IsIntegrallyPositiveType`, `MeasureTheory.isIntegrallyPositiveType_iff`,
  `MeasureTheory.isIntegrallyPositiveType_iff_involution_conv`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_restrict_eq`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_eq`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_real_isPositiveType_ae_eq`:
  integrally positive definite `L∞` functions agree almost everywhere with continuous functions
  of positive type.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Set TauCeti TopologicalSpace
  Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. `L²` Autocorrelation -/

namespace MeasureTheory.Lp

section Autocorrelation

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant]

private lemma isPositiveType_inner_right_leftTranslation (f : Lp ℂ 2 μ) :
    Group.IsPositiveType (fun x : G ↦ ⟪f, leftTranslation μ 2 ℂ x f⟫_ℂ) := by
  rw [Group.isPositiveType_iff]
  intro n g c
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ =
        ⟪∑ j : Fin n, c j • leftTranslation μ 2 ℂ (g j) f,
          ∑ i : Fin n, c i • leftTranslation μ 2 ℂ (g i) f⟫_ℂ := by
    rw [inner_sum]
    simp_rw [sum_inner, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g j) f) = f := by
      rw [← leftTranslation_symm]
      exact (leftTranslation μ 2 ℂ (g j)).symm_apply_apply f
    have h2 : leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g i) f) =
        leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f := by
      rw [map_mul]
      rfl
    have hinv : ⟪leftTranslation μ 2 ℂ (g j) f, leftTranslation μ 2 ℂ (g i) f⟫_ℂ =
        ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ := by
      calc ⟪leftTranslation μ 2 ℂ (g j) f, leftTranslation μ 2 ℂ (g i) f⟫_ℂ
          = ⟪leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g j) f),
              leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g i) f)⟫_ℂ :=
            ((leftTranslation μ 2 ℂ (g j)⁻¹).inner_map_map
              (leftTranslation μ 2 ℂ (g j) f) (leftTranslation μ 2 ℂ (g i) f)).symm
        _ = ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ := by rw [h1, h2]
    rw [hinv, RCLike.star_def]
    ring
  rw [hsum_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  exact ⟨by simp [← Complex.ofReal_pow], by
    rw [← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
    exact sq_nonneg _⟩

/-- The autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` of any `f : Lp ℂ 2 μ`
is of positive type on `G`. -/
theorem isPositiveType_inner_leftTranslation (f : Lp ℂ 2 μ) :
    Group.IsPositiveType (fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ) := by
  have hconj : (fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ) =
      fun x : G ↦ star ⟪f, leftTranslation μ 2 ℂ x f⟫_ℂ := funext fun x ↦ by
    rw [Complex.star_def, inner_conj_symm]
  rw [hconj]
  exact (isPositiveType_inner_right_leftTranslation f).conj

/-- The autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` of any `f : Lp ℂ 2 μ`
is continuous when `μ` is locally finite and inner regular on finite-measure compact sets. -/
theorem continuous_inner_leftTranslation [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] (f : Lp ℂ 2 μ) :
    Continuous fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ :=
  (continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 2) (by norm_num) f).inner
    continuous_const

/-- Integral representation of the `L²` autocorrelation `⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ`
against any square-integrable representative `f₀ : G → ℂ` (`MemLp f₀ 2 μ`). -/
theorem inner_leftTranslation_eq_integral {f₀ : G → ℂ} (hf₀ : MemLp f₀ 2 μ) (x : G) :
    ⟪leftTranslation μ 2 ℂ x (hf₀.toLp f₀), hf₀.toLp f₀⟫_ℂ =
      ∫ y, f₀ y * star (f₀ (x⁻¹ * y)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := ℂ) x (hf₀.toLp f₀), hf₀.coeFn_toLp,
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae hf₀.coeFn_toLp]
    with y hL hy hx
  rw [hL, hx, hy, RCLike.inner_apply, Complex.star_def, mul_comm]

end Autocorrelation

end MeasureTheory.Lp

/-! ### 2. Integrally Positive Definite `L∞` Functions -/

namespace MeasureTheory

section IntegrallyPositiveDefinite

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A function `f : G → ℂ` is *integrally positive definite* with respect to `μ : Measure G` if
it belongs to `L∞(μ)` (is `AEStronglyMeasurable` and essentially bounded) and satisfies
`0 ≤ ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ` (in the complex order: zero imaginary part
and nonnegative real part) for every compactly supported continuous function `φ ∈ C_c(G, ℂ)`. -/
def IsIntegrallyPositiveType (μ : Measure G) (f : G → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
    ∀ φ : C_c(G, ℂ),
      (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).im = 0 ∧
        0 ≤ (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).re

/-- Definitional characterization of `MeasureTheory.IsIntegrallyPositiveType`. -/
@[simp, grind =]
theorem isIntegrallyPositiveType_iff (μ : Measure G) (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).im = 0 ∧
            0 ≤ (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).re :=
  Iff.rfl

section CCLeftTrans

variable [IsTopologicalGroup G]

omit [MeasurableSpace G] in
private def ccLeftTrans (g : G) (φ : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := φ (g⁻¹ * x)
  continuous_toFun := φ.continuous.comp (continuous_const_mul g⁻¹)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹)

omit [MeasurableSpace G] in
@[simp]
private lemma ccLeftTrans_apply (g : G) (φ : C_c(G, ℂ)) (x : G) :
    ccLeftTrans g φ x = φ (g⁻¹ * x) :=
  rfl

omit [MeasurableSpace G] in
private lemma ccLeftTrans_one (φ : C_c(G, ℂ)) :
    ccLeftTrans (1 : G) φ = φ := by
  ext x
  simp

omit [MeasurableSpace G] in
private lemma ccLeftTrans_mul (g₁ g₂ : G) (φ : C_c(G, ℂ)) :
    ccLeftTrans (g₁ * g₂) φ = ccLeftTrans g₁ (ccLeftTrans g₂ φ) := by
  ext x
  simp [mul_assoc]

omit [MeasurableSpace G] in
private lemma ccLeftTrans_add (g : G) (φ ψ : C_c(G, ℂ)) :
    ccLeftTrans g (φ + ψ) = ccLeftTrans g φ + ccLeftTrans g ψ := by
  ext x
  simp

omit [MeasurableSpace G] in
private lemma ccLeftTrans_smul (g : G) (c : ℂ) (φ : C_c(G, ℂ)) :
    ccLeftTrans g (c • φ) = c • ccLeftTrans g φ := by
  ext x
  simp

end CCLeftTrans

private def ccToL1 (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [OpensMeasurableSpace G]
    (φ : C_c(G, ℂ)) : Lp ℂ 1 μ :=
  (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).toL1 φ

omit [Group G] in
private lemma coeFn_ccToL1 (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [OpensMeasurableSpace G]
    (φ : C_c(G, ℂ)) : ccToL1 μ φ =ᵐ[μ] φ :=
  (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).coeFn_toL1

omit [Group G] in
private lemma norm_ccToL1 (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [OpensMeasurableSpace G]
    (φ : C_c(G, ℂ)) : ‖ccToL1 μ φ‖ = ∫ x, ‖φ x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((coeFn_ccToL1 μ φ).mono fun x hx ↦ by dsimp; rw [hx])

omit [Group G] in
private lemma ccToL1_sub (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [OpensMeasurableSpace G]
    (φ ψ : C_c(G, ℂ)) : ccToL1 μ (φ - ψ) = ccToL1 μ φ - ccToL1 μ ψ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ccToL1 μ (φ - ψ), Lp.coeFn_sub (ccToL1 μ φ) (ccToL1 μ ψ),
    coeFn_ccToL1 μ φ, coeFn_ccToL1 μ ψ] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]; rfl

private lemma ccToL1_ccLeftTrans [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (g : G) (φ : C_c(G, ℂ)) :
    ccToL1 μ (ccLeftTrans g φ) = Lp.leftTranslation μ 1 ℂ g (ccToL1 μ φ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ccToL1 μ (ccLeftTrans g φ),
    Lp.coeFn_leftTranslation (𝕜 := ℂ) g (ccToL1 μ φ),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (coeFn_ccToL1 μ φ)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

section InvolutionConv

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma integrable_mul_left_inv {f : G → ℂ}
    (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (ψ : C_c(G, ℂ)) (y : G) :
    Integrable (fun x ↦ ψ x * f (y⁻¹ * x)) μ := by
  have hψ : Integrable ψ μ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hfy : AEStronglyMeasurable (fun x ↦ f (y⁻¹ * x)) μ :=
    hf_meas.comp_quasiMeasurePreserving (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving
  have hbdd : ∀ᵐ x ∂μ, ‖f (y⁻¹ * x)‖ ≤ C :=
    (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hf_bdd
  exact hψ.mul_bdd hfy hbdd

omit [T2Space G] in
private lemma continuous_integral_mul_inv [μ.InnerRegularCompactLTTop]
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (_hC : 0 ≤ C)
    (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (ψ : C_c(G, ℂ)) :
    Continuous fun y : G ↦ ∫ x, ψ x * f (y⁻¹ * x) ∂μ := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h_eq : ∀ y : G,
      ∫ x, ψ x * f (y⁻¹ * x) ∂μ - ∫ x, ψ x * f (y₀⁻¹ * x) ∂μ =
        ∫ x, (ψ (y * x) - ψ (y₀ * x)) * f x ∂μ := fun y ↦ by
    have hshift : ∀ z : G, ∫ x, ψ x * f (z⁻¹ * x) ∂μ = ∫ x, ψ (z * x) * f x ∂μ := fun z ↦ by
      rw [← integral_mul_left_eq_self (fun x ↦ ψ x * f (z⁻¹ * x)) z]
      simp [inv_mul_cancel_left]
    rw [hshift y, hshift y₀]
    have hi : ∀ z : G, Integrable (fun x ↦ ψ (z * x) * f x) μ := fun z ↦
      ((ψ.continuous.comp (continuous_const_mul z)).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z))).mul_bdd hf_meas hf_bdd
    rw [← integral_sub (hi y) (hi y₀)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hbound : ∀ y : G,
      ‖∫ x, ψ x * f (y⁻¹ * x) ∂μ - ∫ x, ψ x * f (y₀⁻¹ * x) ∂μ‖ ≤
        C * ‖Lp.leftTranslation μ 1 ℂ y⁻¹ (ccToL1 μ ψ) -
          Lp.leftTranslation μ 1 ℂ y₀⁻¹ (ccToL1 μ ψ)‖ := fun y ↦ by
    rw [h_eq y]
    have hdiff :
        ∫ x, ‖ccLeftTrans y⁻¹ ψ x - ccLeftTrans y₀⁻¹ ψ x‖ ∂μ =
          ‖Lp.leftTranslation μ 1 ℂ y⁻¹ (ccToL1 μ ψ) -
            Lp.leftTranslation μ 1 ℂ y₀⁻¹ (ccToL1 μ ψ)‖ := by
      rw [← ccToL1_ccLeftTrans μ y⁻¹ ψ, ← ccToL1_ccLeftTrans μ y₀⁻¹ ψ, ← ccToL1_sub,
        norm_ccToL1 μ]
      rfl
    rw [← hdiff, ← integral_const_mul]
    have hnorm_le : ∀ᵐ x ∂μ, ‖(ψ (y * x) - ψ (y₀ * x)) * f x‖ ≤
        C * ‖ccLeftTrans y⁻¹ ψ x - ccLeftTrans y₀⁻¹ ψ x‖ := by
      filter_upwards [hf_bdd] with x hx
      rw [norm_mul, mul_comm C]
      refine mul_le_mul ?_ hx (norm_nonneg _) (norm_nonneg _)
      simp [ccLeftTrans]
    have hint_rhs : Integrable (fun x ↦ C * ‖ccLeftTrans y⁻¹ ψ x - ccLeftTrans y₀⁻¹ ψ x‖) μ :=
      ((ccLeftTrans y⁻¹ ψ - ccLeftTrans y₀⁻¹ ψ).continuous.integrable_of_hasCompactSupport
        (ccLeftTrans y⁻¹ ψ - ccLeftTrans y₀⁻¹ ψ).hasCompactSupport).norm.const_mul C
    exact norm_integral_le_of_norm_le hint_rhs hnorm_le
  have hlim : Tendsto (fun y : G ↦
      C * ‖Lp.leftTranslation μ 1 ℂ y⁻¹ (ccToL1 μ ψ) -
        Lp.leftTranslation μ 1 ℂ y₀⁻¹ (ccToL1 μ ψ)‖) (𝓝 y₀) (𝓝 0) := by
    have hcont : Continuous fun y : G ↦ Lp.leftTranslation μ 1 ℂ y⁻¹ (ccToL1 μ ψ) :=
      (Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 1)
        ENNReal.one_ne_top (ccToL1 μ ψ)).comp continuous_inv
    have hnorm0 : Tendsto (fun y : G ↦
        ‖Lp.leftTranslation μ 1 ℂ y⁻¹ (ccToL1 μ ψ) -
          Lp.leftTranslation μ 1 ℂ y₀⁻¹ (ccToL1 μ ψ)‖) (𝓝 y₀) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hcont.tendsto y₀))
    simpa [mul_zero] using hnorm0.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

/-- Equivalence between the double-integral form of `MeasureTheory.IsIntegrallyPositiveType`
and the `L¹`-involution convolution form `0 ≤ ∫ x, (φ* ⋆ φ) x * f x ∂μ` where
`φ*(y) = (Measure.modularCharacter y : ℝ) • star (φ y⁻¹)` (recall Mathlib's `modularCharacter y`
equals the reciprocal modular function `Δ_G(y⁻¹)`). -/
theorem isIntegrallyPositiveType_iff_involution_conv (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          let I := ∫ x,
            (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) *
              f x ∂μ
          I.im = 0 ∧ 0 ≤ I.re := by
  rw [isIntegrallyPositiveType_iff]
  refine and_congr_right fun hf_meas ↦ and_congr_right fun ⟨C₀, hf_bdd0⟩ ↦ ?_
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := hf_bdd0.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hEq : ∀ φ : C_c(G, ℂ),
      (∫ x, (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) *
        f x ∂μ) =
        ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ := fun φ ↦ by
    have hinner : ∀ x : G,
        (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) =
          ∫ y, star (φ y) * φ (y * x) ∂μ := fun x ↦ by
      have hψ_cont : Continuous fun y : G ↦ star (φ y) * φ (y * x) :=
        φ.continuous.star.mul (φ.continuous.comp (continuous_mul_const x))
      have hψ_supp : HasCompactSupport fun y : G ↦ star (φ y) * φ (y * x) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦ by
          by_contra hy_not
          apply hy
          have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy_not
          simp [h0]
      have hmod := TauCeti.integral_modularCharacter_smul_inv_eq_self (μ := μ) hψ_cont hψ_supp
      refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hmod
      rw [Complex.real_smul]
      ring
    simp_rw [hinner]
    let K₁ : Set G := tsupport φ
    let K₂ : Set G := (tsupport φ)⁻¹ * (tsupport φ)
    have hK₁ : IsCompact K₁ := φ.hasCompactSupport
    have hK₂ : IsCompact K₂ := hK₁.inv.mul hK₁
    let μ₁ : Measure G := μ.restrict K₁
    let μ₂ : Measure G := μ.restrict K₂
    have : IsFiniteMeasure μ₁ := ⟨by simpa [μ₁, K₁] using hK₁.measure_lt_top⟩
    have : IsFiniteMeasure μ₂ := ⟨by simpa [μ₂, K₂] using hK₂.measure_lt_top⟩
    have h_res_x :
        (∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ) * f x ∂μ) =
          ∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ₁) * f x ∂μ₂ := by
      have hx_out : ∀ x ∉ K₂, (∫ y, star (φ y) * φ (y * x) ∂μ) * f x = 0 := fun x hx ↦ by
        have h0 : ∫ y, star (φ y) * φ (y * x) ∂μ = 0 := by
          refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ K₁
          · have hyx : y * x ∉ K₁ := fun hmem ↦
              hx (Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hmem, by simp⟩)
            simp [image_eq_zero_of_notMem_tsupport hyx]
          · simp [image_eq_zero_of_notMem_tsupport hy]
        rw [h0, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx_out]
      refine setIntegral_congr_fun hK₂.measurableSet fun x _ ↦ ?_
      congr 1
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hy, star_zero, zero_mul]
    have h_res_y :
        (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ) =
          ∫ y, (∫ x, star (φ y) * φ (y * x) * f x ∂μ₂) ∂μ₁ := by
      have hy_out : ∀ y ∉ K₁, (∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ) = 0 := fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport hy, star_zero]
        simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy_out]
      refine setIntegral_congr_fun hK₁.measurableSet fun y hy ↦ ?_
      have hshift :
          ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ = ∫ x, star (φ y) * φ (y * x) * f x ∂μ := by
        rw [← integral_mul_left_eq_self (fun x ↦ star (φ y) * φ x * f (y⁻¹ * x)) y]
        simp [inv_mul_cancel_left]
      rw [hshift]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hyx : y * x ∉ K₁ := fun hmem ↦
        hx (Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hmem, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero, zero_mul]
    rw [h_res_x, h_res_y]
    let F : G → G → ℂ := fun y x ↦ star (φ y) * φ (y * x) * f x
    have hG_cont : Continuous fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      (φ.continuous.comp continuous_fst).star.mul
        (φ.continuous.comp (continuous_fst.mul continuous_snd))
    have hG_supp : HasCompactSupport fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      HasCompactSupport.of_support_subset_isCompact (hK₁.prod hK₂) fun ⟨y, x⟩ hne ↦ by
        have hy : y ∈ K₁ := subset_tsupport _ (star_ne_zero.mp (left_ne_zero_of_mul hne))
        have hyx : y * x ∈ K₁ := subset_tsupport _ (right_ne_zero_of_mul hne)
        exact ⟨hy, Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hyx, by simp⟩⟩
    have hG_sm : StronglyMeasurable fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      hG_supp.stronglyMeasurable_of_prod hG_cont
    have hf_prod : AEStronglyMeasurable (fun p : G × G ↦ f p.2) (μ₁.prod μ₂) :=
      (hf_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ₁.prod μ₂) :=
      hG_sm.aestronglyMeasurable.mul hf_prod
    have hM : ∃ M : ℝ, ∀ y x, ‖star (φ y) * φ (y * x)‖ ≤ M := by
      refine ⟨‖φ.toBoundedContinuousFunction‖ ^ 2, fun y x ↦ ?_⟩
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (φ.toBoundedContinuousFunction.norm_coe_le_norm y)
        (φ.toBoundedContinuousFunction.norm_coe_le_norm (y * x)) (norm_nonneg _) (norm_nonneg _)
    obtain ⟨M, hM_bdd⟩ := hM
    have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
      refine Integrable.of_bound hF_meas (M * C) ?_
      have hf_prod_bdd : ∀ᵐ p : G × G ∂(μ₁.prod μ₂), ‖f p.2‖ ≤ C :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hf_bdd)
      filter_upwards [hf_prod_bdd] with ⟨y, x⟩ hfx
      dsimp only [Function.uncurry, F]
      rw [norm_mul]
      exact mul_le_mul (hM_bdd y x) hfx (norm_nonneg _) (le_trans (norm_nonneg _) (hM_bdd y x))
    have h_res_x' :
        (∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ₁) * f x ∂μ₂) = ∫ x, ∫ y, F y x ∂μ₁ ∂μ₂ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    rw [h_res_x', integral_integral_swap hF_int]
  simp_rw [hEq]

end InvolutionConv

section ContinuousRepresentation

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma integrable_kernel_inner {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (φ ψ : C_c(G, ℂ)) (y : G) :
    Integrable (fun x ↦ star (φ y) * ψ x * f (y⁻¹ * x)) μ := by
  have h1 := (integrable_mul_left_inv μ hf_meas hf_bdd ψ y).const_mul (star (φ y))
  refine h1.congr (.of_forall fun x ↦ ?_)
  ring

private noncomputable def intKernel {f : G → ℂ} (φ ψ : C_c(G, ℂ)) : ℂ :=
  ∫ y, ∫ x, star (φ y) * ψ x * f (y⁻¹ * x) ∂μ ∂μ

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private lemma intKernel_eq_mul {f : G → ℂ} (φ ψ : C_c(G, ℂ)) :
    intKernel (μ := μ) (f := f) φ ψ =
      ∫ y, star (φ y) * ∫ x, ψ x * f (y⁻¹ * x) ∂μ ∂μ := by
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

omit [T2Space G] in
private lemma intKernel_integrable_outer {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (φ ψ : C_c(G, ℂ)) :
    Integrable (fun y ↦ ∫ x, star (φ y) * ψ x * f (y⁻¹ * x) ∂μ) μ := by
  have heq : (fun y ↦ ∫ x, star (φ y) * ψ x * f (y⁻¹ * x) ∂μ) =
      fun y ↦ star (φ y) * ∫ x, ψ x * f (y⁻¹ * x) ∂μ := funext fun y ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [heq]
  have hcont : Continuous fun y ↦ star (φ y) * ∫ x, ψ x * f (y⁻¹ * x) ∂μ :=
    φ.continuous.star.mul (continuous_integral_mul_inv μ hf_meas hC hf_bdd ψ)
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦ by
      by_contra hy_not
      apply hy
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hy_not, star_zero, zero_mul])

omit [T2Space G] in
private lemma intKernel_add_right {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (φ ψ₁ ψ₂ : C_c(G, ℂ)) :
    intKernel (μ := μ) (f := f) φ (ψ₁ + ψ₂) =
      intKernel (μ := μ) (f := f) φ ψ₁ + intKernel (μ := μ) (f := f) φ ψ₂ := by
  have hi1 := intKernel_integrable_outer (μ := μ) hf_meas hC hf_bdd φ ψ₁
  have hi2 := intKernel_integrable_outer (μ := μ) hf_meas hC hf_bdd φ ψ₂
  rw [intKernel, intKernel, intKernel, ← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have h1 := integrable_kernel_inner (μ := μ) hf_meas hf_bdd φ ψ₁ y
  have h2 := integrable_kernel_inner (μ := μ) hf_meas hf_bdd φ ψ₂ y
  rw [← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_add, add_mul]

omit [T2Space G] in
private lemma intKernel_add_left {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (φ₁ φ₂ ψ : C_c(G, ℂ)) :
    intKernel (μ := μ) (f := f) (φ₁ + φ₂) ψ =
      intKernel (μ := μ) (f := f) φ₁ ψ + intKernel (μ := μ) (f := f) φ₂ ψ := by
  have hi1 := intKernel_integrable_outer (μ := μ) hf_meas hC hf_bdd φ₁ ψ
  have hi2 := intKernel_integrable_outer (μ := μ) hf_meas hC hf_bdd φ₂ ψ
  rw [intKernel, intKernel, intKernel, ← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have h1 := integrable_kernel_inner (μ := μ) hf_meas hf_bdd φ₁ ψ y
  have h2 := integrable_kernel_inner (μ := μ) hf_meas hf_bdd φ₂ ψ y
  rw [← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [add_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private lemma intKernel_smul_right {f : G → ℂ} (φ ψ : C_c(G, ℂ)) (c : ℂ) :
    intKernel (μ := μ) (f := f) φ (c • ψ) = c * intKernel (μ := μ) (f := f) φ ψ := by
  rw [intKernel, intKernel, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
  ring

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.Regular] in
private lemma intKernel_smul_left {f : G → ℂ} (φ ψ : C_c(G, ℂ)) (c : ℂ) :
    intKernel (μ := μ) (f := f) (c • φ) ψ = star c * intKernel (μ := μ) (f := f) φ ψ := by
  rw [intKernel, intKernel, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, star_mul']
  ring

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma intKernel_ccLeftTrans {f : G → ℂ} (g : G) (φ ψ : C_c(G, ℂ)) :
    intKernel (μ := μ) (f := f) (ccLeftTrans g φ) (ccLeftTrans g ψ) =
      intKernel (μ := μ) (f := f) φ ψ := by
  dsimp only [intKernel]
  rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [mul_inv_rev, mul_assoc]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma norm_intKernel_le {f : G → ℂ}
    {C : ℝ} (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (φ ψ : C_c(G, ℂ)) :
    ‖intKernel (μ := μ) (f := f) φ ψ‖ ≤ C * (∫ y, ‖φ y‖ ∂μ) * (∫ x, ‖ψ x‖ ∂μ) := by
  rw [intKernel_eq_mul]
  have hinner_le : ∀ y : G, ‖∫ x, ψ x * f (y⁻¹ * x) ∂μ‖ ≤ C * ∫ x, ‖ψ x‖ ∂μ := fun y ↦ by
    rw [← integral_const_mul]
    have hnorm : ∀ᵐ x ∂μ, ‖ψ x * f (y⁻¹ * x)‖ ≤ C * ‖ψ x‖ := by
      filter_upwards [(measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hf_bdd]
        with x hx
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have hint_rhs : Integrable (fun x ↦ C * ‖ψ x‖) μ :=
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul C
    exact norm_integral_le_of_norm_le hint_rhs hnorm
  have hint_y : Integrable (fun y ↦ ‖φ y‖ * (C * ∫ x, ‖ψ x‖ ∂μ)) μ :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const _
  calc ‖∫ y, star (φ y) * ∫ x, ψ x * f (y⁻¹ * x) ∂μ ∂μ‖
      ≤ ∫ y, ‖φ y‖ * (C * ∫ x, ‖ψ x‖ ∂μ) ∂μ := by
        refine norm_integral_le_of_norm_le hint_y (.of_forall fun y ↦ ?_)
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hinner_le y) (norm_nonneg _)
    _ = C * (∫ y, ‖φ y‖ ∂μ) * (∫ x, ‖ψ x‖ ∂μ) := by
        rw [integral_mul_const]
        ring

omit [T2Space G] in
private lemma intKernel_posSemidef {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    (Matrix.of (intKernel (μ := μ) (f := f))).PosSemidef := by
  classical
  obtain ⟨hf_meas, ⟨C₀, hf_bdd0⟩, hpos⟩ := hf
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := hf_bdd0.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hQ : ∀ η : C_c(G, ℂ),
      (intKernel (μ := μ) (f := f) η η).im = 0 ∧ 0 ≤ (intKernel (μ := μ) (f := f) η η).re :=
    fun η ↦ hpos η
  have hHerm : (Matrix.of (intKernel (μ := μ) (f := f))).IsHermitian := by
    ext ψ φ
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 := (hQ (φ + ψ)).1
    have h2 := (hQ (φ + Complex.I • ψ)).1
    have hsum1 : intKernel (μ := μ) (f := f) (φ + ψ) (φ + ψ) =
        intKernel (μ := μ) (f := f) φ φ + intKernel (μ := μ) (f := f) φ ψ +
          intKernel (μ := μ) (f := f) ψ φ + intKernel (μ := μ) (f := f) ψ ψ := by
      rw [intKernel_add_left hf_meas hC hf_bdd, intKernel_add_right hf_meas hC hf_bdd,
        intKernel_add_right hf_meas hC hf_bdd]
      ring
    have hsum2 : intKernel (μ := μ) (f := f) (φ + Complex.I • ψ) (φ + Complex.I • ψ) =
        intKernel (μ := μ) (f := f) φ φ + Complex.I * intKernel (μ := μ) (f := f) φ ψ -
          Complex.I * intKernel (μ := μ) (f := f) ψ φ + intKernel (μ := μ) (f := f) ψ ψ := by
      rw [intKernel_add_left hf_meas hC hf_bdd, intKernel_add_right hf_meas hC hf_bdd,
        intKernel_add_right hf_meas hC hf_bdd, intKernel_smul_left, intKernel_smul_right,
        intKernel_smul_left, intKernel_smul_right]
      simp only [Complex.star_def, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hsum1] at h1
    rw [hsum2] at h2
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, (hQ φ).1, (hQ ψ).1] at h1 h2
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
      linarith
    · simp only [Complex.star_def, Complex.conj_im]
      linarith
  refine ⟨hHerm, fun c ↦ ?_⟩
  let η : C_c(G, ℂ) := c.sum fun φ z ↦ z • φ
  have hsum_eq :
      (c.sum fun φ ca ↦ c.sum fun ψ cb ↦ star ca * intKernel (μ := μ) (f := f) φ ψ * cb) =
        intKernel (μ := μ) (f := f) η η := by
    have h_inner (φ : C_c(G, ℂ)) :
        (c.sum fun ψ cb ↦ cb * intKernel (μ := μ) (f := f) φ ψ) =
          intKernel (μ := μ) (f := f) φ η := by
      change (∑ ψ ∈ c.support, c ψ * intKernel (μ := μ) (f := f) φ ψ) =
        intKernel (μ := μ) (f := f) φ (∑ ψ ∈ c.support, c ψ • ψ)
      induction c.support using Finset.induction with
      | empty =>
        simp [intKernel]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          intKernel_add_right hf_meas hC hf_bdd, intKernel_smul_right, ih]
    have h_outer :
        (c.sum fun φ ca ↦ star ca * intKernel (μ := μ) (f := f) φ η) =
          intKernel (μ := μ) (f := f) η η := by
      change (∑ φ ∈ c.support, star (c φ) * intKernel (μ := μ) (f := f) φ η) =
        intKernel (μ := μ) (f := f) (∑ φ ∈ c.support, c φ • φ) η
      induction c.support using Finset.induction with
      | empty =>
        simp [intKernel]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          intKernel_add_left hf_meas hC hf_bdd, intKernel_smul_left, ih]
    rw [← h_outer]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    dsimp only
    rw [← h_inner φ, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    ring
  simp only [Matrix.of_apply]
  rw [hsum_eq]
  exact Complex.nonneg_iff.mpr ⟨(hQ η).2, (hQ η).1.symm⟩

private lemma intKernel_cc_real_mul {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (ψ φ : C_c(G, ℂ)) (k : C_c(G, ℝ)) :
    let kℂ : C_c(G, ℂ) := ⟨⟨fun x ↦ (k x : ℂ), Complex.continuous_ofReal.comp k.continuous⟩,
      k.hasCompactSupport.comp_left Complex.ofReal_zero⟩
    let φk : C_c(G, ℂ) :=
      ⟨⟨fun z ↦ ∫ x, φ x * kℂ (x⁻¹ * z) ∂μ, by
        have hFc : Continuous fun p : G × G ↦ φ p.2 * kℂ (p.2⁻¹ * p.1) :=
          (φ.continuous.comp continuous_snd).mul
            (kℂ.continuous.comp (continuous_snd.inv.mul continuous_fst))
        exact TauCeti.continuous_integral_of_compact_support μ φ.hasCompactSupport hFc
          fun z x hx ↦ subset_tsupport _ (left_ne_zero_of_mul hx)⟩,
        HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.mul k.hasCompactSupport)
          fun z hz ↦ by
            by_contra hz_not
            apply hz
            refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
            dsimp only
            by_cases hx : x ∈ tsupport φ
            · have hxz : x⁻¹ * z ∉ tsupport k := fun hmem ↦
                hz_not (Set.mem_mul.mpr ⟨x, hx, x⁻¹ * z, hmem, by simp⟩)
              have hxz' : k (x⁻¹ * z) = 0 := image_eq_zero_of_notMem_tsupport hxz
              simp [kℂ, hxz']
            · simp [image_eq_zero_of_notMem_tsupport hx]⟩
    intKernel (μ := μ) (f := f) ψ φk =
      ∫ x, φ x * intKernel (μ := μ) (f := f) ψ (ccLeftTrans x kℂ) ∂μ := by
  intro kℂ φk
  let Kφ : Set G := tsupport φ
  let Kk : Set G := tsupport k
  let Kψ : Set G := tsupport ψ
  let Kz : Set G := Kφ * Kk
  have hKφ : IsCompact Kφ := φ.hasCompactSupport
  have hKk : IsCompact Kk := k.hasCompactSupport
  have hKψ : IsCompact Kψ := ψ.hasCompactSupport
  have hKz : IsCompact Kz := hKφ.mul hKk
  have hinner_swap (y : G) :
      (∫ z, star (ψ y) * φk z * f (y⁻¹ * z) ∂μ) =
        ∫ x, φ x * ∫ z, star (ψ y) * kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ ∂μ := by
    let μφ := μ.restrict Kφ
    let μz := μ.restrict Kz
    have : IsFiniteMeasure μφ := ⟨by simpa [μφ, Kφ] using hKφ.measure_lt_top⟩
    have : IsFiniteMeasure μz := ⟨by simpa [μz, Kz] using hKz.measure_lt_top⟩
    have hL :
        (∫ z, star (ψ y) * φk z * f (y⁻¹ * z) ∂μ) =
          ∫ z, (∫ x, star (ψ y) * (φ x * kℂ (x⁻¹ * z)) ∂μφ) * f (y⁻¹ * z) ∂μz := by
      have hz_out : ∀ z ∉ Kz, star (ψ y) * φk z * f (y⁻¹ * z) = 0 := fun z hz ↦ by
        have h0 : φk z = 0 := by
          refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
          dsimp only
          by_cases hx : x ∈ Kφ
          · have hxz : x⁻¹ * z ∉ Kk := fun hmem ↦
              hz (Set.mem_mul.mpr ⟨x, hx, x⁻¹ * z, hmem, by simp⟩)
            simp [kℂ, image_eq_zero_of_notMem_tsupport hxz]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [h0, mul_zero, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz_out]
      refine setIntegral_congr_fun hKz.measurableSet fun z _ ↦ ?_
      have hx_out : ∀ x ∉ Kφ, star (ψ y) * (φ x * kℂ (x⁻¹ * z)) = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
      have hmul_inner :
          star (ψ y) * φk z = ∫ x, star (ψ y) * (φ x * kℂ (x⁻¹ * z)) ∂μφ := by
        change star (ψ y) * ∫ x, φ x * kℂ (x⁻¹ * z) ∂μ = _
        rw [← integral_const_mul]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero hx_out).symm
      rw [hmul_inner]
    have hR :
        (∫ x, φ x * ∫ z, star (ψ y) * kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ ∂μ) =
          ∫ x, (∫ z, star (ψ y) * (φ x * kℂ (x⁻¹ * z)) * f (y⁻¹ * z) ∂μz) ∂μφ := by
      have hx_out : ∀ x ∉ Kφ, φ x * ∫ z, star (ψ y) * kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ = 0 :=
        fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx_out]
      refine setIntegral_congr_fun hKφ.measurableSet fun x hx ↦ ?_
      rw [← integral_const_mul]
      have hz_out : ∀ z ∉ Kz, φ x * (star (ψ y) * kℂ (x⁻¹ * z) * f (y⁻¹ * z)) = 0 :=
        fun z hz ↦ by
          have hxz : x⁻¹ * z ∉ Kk := fun hmem ↦
            hz (Set.mem_mul.mpr ⟨x, hx, x⁻¹ * z, hmem, by simp⟩)
          simp [kℂ, image_eq_zero_of_notMem_tsupport hxz]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz_out]
      refine setIntegral_congr_fun hKz.measurableSet fun z _ ↦ ?_
      ring
    rw [hL, hR]
    let F : G → G → ℂ := fun z x ↦ star (ψ y) * (φ x * kℂ (x⁻¹ * z)) * f (y⁻¹ * z)
    have hG_cont : Continuous fun p : G × G ↦ star (ψ y) * (φ p.2 * kℂ (p.2⁻¹ * p.1)) :=
      continuous_const.mul ((φ.continuous.comp continuous_snd).mul
        (kℂ.continuous.comp (continuous_snd.inv.mul continuous_fst)))
    have hG_supp : HasCompactSupport fun p : G × G ↦ star (ψ y) * (φ p.2 * kℂ (p.2⁻¹ * p.1)) :=
      HasCompactSupport.of_support_subset_isCompact (hKz.prod hKφ) fun ⟨z, x⟩ hne ↦ by
        have hne' : φ x * kℂ (x⁻¹ * z) ≠ 0 := right_ne_zero_of_mul hne
        have hx : x ∈ Kφ := subset_tsupport _ (left_ne_zero_of_mul hne')
        have hxz : x⁻¹ * z ∈ Kk := by
          by_contra hnot
          apply right_ne_zero_of_mul hne'
          simp [kℂ, image_eq_zero_of_notMem_tsupport hnot]
        exact ⟨Set.mem_mul.mpr ⟨x, hx, x⁻¹ * z, hxz, by simp⟩, hx⟩
    have hG_sm : StronglyMeasurable fun p : G × G ↦ star (ψ y) * (φ p.2 * kℂ (p.2⁻¹ * p.1)) :=
      hG_supp.stronglyMeasurable_of_prod hG_cont
    have hfy_meas : AEStronglyMeasurable (fun z ↦ f (y⁻¹ * z)) μ :=
      hf_meas.comp_quasiMeasurePreserving (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving
    have hfy_bdd : ∀ᵐ z ∂μ, ‖f (y⁻¹ * z)‖ ≤ C :=
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hf_bdd
    have hf_prod : AEStronglyMeasurable (fun p : G × G ↦ f (y⁻¹ * p.1)) (μz.prod μφ) :=
      (hfy_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μz.prod μφ) :=
      hG_sm.aestronglyMeasurable.mul hf_prod
    let M : ℝ := ‖ψ.toBoundedContinuousFunction‖ * ‖φ.toBoundedContinuousFunction‖ *
      ‖kℂ.toBoundedContinuousFunction‖
    have hM_bdd : ∀ z x, ‖star (ψ y) * (φ x * kℂ (x⁻¹ * z))‖ ≤ M := fun z x ↦ by
      rw [norm_mul, norm_mul, norm_star, ← mul_assoc]
      exact mul_le_mul
        (mul_le_mul (ψ.toBoundedContinuousFunction.norm_coe_le_norm y)
          (φ.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
        (kℂ.toBoundedContinuousFunction.norm_coe_le_norm (x⁻¹ * z)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hF_int : Integrable (Function.uncurry F) (μz.prod μφ) := by
      refine Integrable.of_bound hF_meas (M * C) ?_
      have hf_prod_bdd : ∀ᵐ p : G × G ∂(μz.prod μφ), ‖f (y⁻¹ * p.1)‖ ≤ C :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hfy_bdd)
      filter_upwards [hf_prod_bdd] with ⟨z, x⟩ hfz
      dsimp only [Function.uncurry, F]
      rw [norm_mul]
      exact mul_le_mul (hM_bdd z x) hfz (norm_nonneg _) (le_trans (norm_nonneg _) (hM_bdd z x))
    have hL' :
        (∫ z, (∫ x, star (ψ y) * (φ x * kℂ (x⁻¹ * z)) ∂μφ) * f (y⁻¹ * z) ∂μz) =
          ∫ z, ∫ x, F z x ∂μφ ∂μz := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    rw [hL', integral_integral_swap hF_int]
  dsimp only [intKernel]
  simp_rw [hinner_swap]
  let g : G → ℂ := fun v ↦ ∫ w, kℂ w * f (v⁻¹ * w) ∂μ
  have hg_cont : Continuous g := by
    refine continuous_integral_mul_inv μ hf_meas hC hf_bdd kℂ
  have hg_eq (y x : G) : ∫ z, kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ = g (x⁻¹ * y) := by
    rw [← integral_mul_left_eq_self (fun z ↦ kℂ (x⁻¹ * z) * f (y⁻¹ * z)) x]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [g]
    simp [mul_inv_rev, mul_assoc]
  let J : G → G → ℂ := fun y x ↦ star (ψ y) * φ x * ∫ z, kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ
  have hJ_eq (y x : G) : J y x = star (ψ y) * φ x * g (x⁻¹ * y) := by
    dsimp only [J]
    rw [hg_eq]
  have hJ_cont : Continuous (Function.uncurry J) := by
    have hfun : Function.uncurry J =
        fun p : G × G ↦ star (ψ p.1) * φ p.2 * g (p.2⁻¹ * p.1) := by
      ext ⟨y, x⟩
      exact hJ_eq y x
    rw [hfun]
    exact ((ψ.continuous.comp continuous_fst).star.mul (φ.continuous.comp continuous_snd)).mul
      (hg_cont.comp (continuous_snd.inv.mul continuous_fst))
  have hJ_supp : HasCompactSupport (Function.uncurry J) :=
    HasCompactSupport.of_support_subset_isCompact (hKψ.prod hKφ) fun ⟨y, x⟩ hne ↦ by
      have hne1 : star (ψ y) * φ x ≠ 0 := left_ne_zero_of_mul hne
      exact ⟨subset_tsupport _ (star_ne_zero.mp (left_ne_zero_of_mul hne1)),
        subset_tsupport _ (right_ne_zero_of_mul hne1)⟩
  have hLHS :
      (∫ y, ∫ x, φ x * ∫ z, star (ψ y) * kℂ (x⁻¹ * z) * f (y⁻¹ * z) ∂μ ∂μ ∂μ) =
        ∫ y, ∫ x, J y x ∂μ ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [J]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    ring
  have hRHS :
      (∫ x, φ x * ∫ y, ∫ z, star (ψ y) * ccLeftTrans x kℂ z * f (y⁻¹ * z) ∂μ ∂μ ∂μ) =
        ∫ x, ∫ y, J y x ∂μ ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [J]
    rw [← integral_const_mul (φ x), ← integral_const_mul (star (ψ y) * φ x)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [ccLeftTrans_apply]
    ring
  rw [hLHS, hRHS]
  exact integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hJ_cont hJ_supp

private noncomputable def ccRePart (φ : C_c(G, ℂ)) : C_c(G, ℝ) where
  toFun x := (φ x).re
  continuous_toFun := Complex.continuous_re.comp φ.continuous
  hasCompactSupport' := φ.hasCompactSupport.comp_left Complex.zero_re

private noncomputable def ccImPart (φ : C_c(G, ℂ)) : C_c(G, ℝ) where
  toFun x := (φ x).im
  continuous_toFun := Complex.continuous_im.comp φ.continuous
  hasCompactSupport' := φ.hasCompactSupport.comp_left Complex.zero_im

private noncomputable def ccOfReal (φ : C_c(G, ℝ)) : C_c(G, ℂ) where
  toFun x := (φ x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp φ.continuous
  hasCompactSupport' := φ.hasCompactSupport.comp_left Complex.ofReal_zero

private noncomputable def ccConvReal (φ : C_c(G, ℂ))
    (k : C_c(G, ℝ)) : C_c(G, ℂ) where
  toFun z := ∫ x, φ x * (k (x⁻¹ * z) : ℂ) ∂μ
  continuous_toFun := by
    have hFc : Continuous fun p : G × G ↦ φ p.2 * (k (p.2⁻¹ * p.1) : ℂ) :=
      (φ.continuous.comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp k.continuous).comp (continuous_snd.inv.mul continuous_fst))
    exact TauCeti.continuous_integral_of_compact_support μ φ.hasCompactSupport hFc
      fun z x hx ↦ subset_tsupport _ (left_ne_zero_of_mul hx)
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.mul k.hasCompactSupport)
      fun z hz ↦ by
        by_contra hz_not
        apply hz
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ tsupport φ
        · have hxz : x⁻¹ * z ∉ tsupport k := fun hmem ↦
            hz_not (Set.mem_mul.mpr ⟨x, hx, x⁻¹ * z, hmem, by simp⟩)
          have h0 : k (x⁻¹ * z) = 0 := image_eq_zero_of_notMem_tsupport hxz
          simp [h0]
        · simp [image_eq_zero_of_notMem_tsupport hx]

omit [T2Space G] in
private lemma tendsto_ccToL1_ccConvReal (φ : C_c(G, ℂ)) :
    Tendsto (fun U : OpenNhdsOf (1 : G) ↦
      ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity U))) atBot (𝓝 (ccToL1 μ φ)) := by
  let kU := fun U : OpenNhdsOf (1 : G) ↦ μ.approximateIdentity U
  let rRe : Lp ℝ 1 μ := ((ccRePart φ).continuous.integrable_of_hasCompactSupport
    (ccRePart φ).hasCompactSupport).toL1 (ccRePart φ)
  let rIm : Lp ℝ 1 μ := ((ccImPart φ).continuous.integrable_of_hasCompactSupport
    (ccImPart φ).hasCompactSupport).toL1 (ccImPart φ)
  have hRe_lim : Tendsto (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top rRe
      (μ.approximateIdentityLp U)) atBot (𝓝 rRe) :=
    μ.tendsto_convolutionL_approximateIdentityLp rRe
  have hIm_lim : Tendsto (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top rIm
      (μ.approximateIdentityLp U)) atBot (𝓝 rIm) :=
    μ.tendsto_convolutionL_approximateIdentityLp rIm
  let toC : Lp ℝ 1 μ →L[ℝ] Lp ℂ 1 μ :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).compLpL 1 μ
  have h_decomp : ccToL1 μ φ = toC rRe + Complex.I • toC rIm := by
    refine Lp.ext ?_
    filter_upwards
      [coeFn_ccToL1 μ φ,
       Lp.coeFn_add (toC rRe) (Complex.I • toC rIm),
       Lp.coeFn_smul Complex.I (toC rIm),
       (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLpL (p := 1) (μ := μ) rRe,
       (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLpL (p := 1) (μ := μ) rIm,
       ((ccRePart φ).continuous.integrable_of_hasCompactSupport
         (ccRePart φ).hasCompactSupport).coeFn_toL1,
       ((ccImPart φ).continuous.integrable_of_hasCompactSupport
         (ccImPart φ).hasCompactSupport).coeFn_toL1]
      with x h1 h2 h3 h4 h5 h6 h7
    have h6' : (rRe : G → ℝ) x = ccRePart φ x := h6
    have h7' : (rIm : G → ℝ) x = ccImPart φ x := h7
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6', h7']
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, ccRePart, ccImPart,
      ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]
    exact (Complex.re_add_im (φ x)).symm.trans (by ring)
  have hU_eq : ∀ U : OpenNhdsOf (1 : G),
      ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity U)) =
        toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rRe (μ.approximateIdentityLp U)) +
          Complex.I • toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm
            (μ.approximateIdentityLp U)) := fun U ↦ by
    have happrox_eq :
        μ.approximateIdentityLp U =
          ((kU U).continuous.integrable_of_hasCompactSupport
            (kU U).hasCompactSupport).toL1 (kU U).toContinuousMap :=
      Lp.ext ((μ.coeFn_approximateIdentityLp U).trans
        ((kU U).continuous.integrable_of_hasCompactSupport
          (kU U).hasCompactSupport).coeFn_toL1.symm)
    have hae_re := Lp.convolutionL_toL1_ae_eq (μ := μ) (ccRePart φ).continuous
      (ccRePart φ).hasCompactSupport (kU U).continuous (kU U).hasCompactSupport
    have hae_im := Lp.convolutionL_toL1_ae_eq (μ := μ) (ccImPart φ).continuous
      (ccImPart φ).hasCompactSupport (kU U).continuous (kU U).hasCompactSupport
    rw [← happrox_eq] at hae_re hae_im
    refine Lp.ext ?_
    filter_upwards
      [coeFn_ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity U)),
       Lp.coeFn_add
         (toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rRe (μ.approximateIdentityLp U)))
         (Complex.I • toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm
           (μ.approximateIdentityLp U))),
       Lp.coeFn_smul Complex.I
         (toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm (μ.approximateIdentityLp U))),
       (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLpL (p := 1) (μ := μ)
         (Lp.convolutionL μ 1 ENNReal.one_ne_top rRe (μ.approximateIdentityLp U)),
       (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLpL (p := 1) (μ := μ)
         (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm (μ.approximateIdentityLp U)),
       hae_re, hae_im]
      with z h1 h2 h3 h4 h5 h6 h7
    have h6' : (Lp.convolutionL μ 1 ENNReal.one_ne_top rRe (μ.approximateIdentityLp U) : G → ℝ) z =
        ∫ y, ccRePart φ y * μ.approximateIdentity U (y⁻¹ * z) ∂μ := h6
    have h7' : (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm (μ.approximateIdentityLp U) : G → ℝ) z =
        ∫ y, ccImPart φ y * μ.approximateIdentity U (y⁻¹ * z) ∂μ := h7
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6', h7']
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, ccConvReal, ContinuousMap.coe_mk,
      CompactlySupportedContinuousMap.coe_mk]
    have hi_re_r : Integrable (fun x ↦ ccRePart φ x * μ.approximateIdentity U (x⁻¹ * z)) μ :=
      ((ccRePart φ).continuous.mul ((μ.approximateIdentity U).continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        ((ccRePart φ).hasCompactSupport.mul_right)
    have hi_im_r : Integrable (fun x ↦ ccImPart φ x * μ.approximateIdentity U (x⁻¹ * z)) μ :=
      ((ccImPart φ).continuous.mul ((μ.approximateIdentity U).continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        ((ccImPart φ).hasCompactSupport.mul_right)
    have h1' : ((∫ x, ccRePart φ x * μ.approximateIdentity U (x⁻¹ * z) ∂μ : ℝ) : ℂ) =
        ∫ x, (ccRePart φ x : ℂ) * (μ.approximateIdentity U (x⁻¹ * z) : ℂ) ∂μ := by
      have hc := (Complex.ofRealCLM.integral_comp_comm hi_re_r).symm
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hc
    have h2' :
        Complex.I * ((∫ x, ccImPart φ x * μ.approximateIdentity U (x⁻¹ * z) ∂μ : ℝ) : ℂ) =
          ∫ x, (Complex.I * (ccImPart φ x : ℂ)) *
            (μ.approximateIdentity U (x⁻¹ * z) : ℂ) ∂μ := by
      have hc := (Complex.ofRealCLM.integral_comp_comm hi_im_r).symm
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hc
      rw [hc, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    have hi_re :
        Integrable (fun x ↦ (ccRePart φ x : ℂ) * (μ.approximateIdentity U (x⁻¹ * z) : ℂ)) μ := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp hi_re_r
    have hi_im :
        Integrable
          (fun x ↦ Complex.I * (ccImPart φ x : ℂ) * (μ.approximateIdentity U (x⁻¹ * z) : ℂ)) μ := by
      have h0 : Integrable (fun x ↦ Complex.I * ((ccImPart φ x : ℂ) *
          (μ.approximateIdentity U (x⁻¹ * z) : ℂ))) μ := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
          (Complex.ofRealCLM.integrable_comp hi_im_r).const_mul Complex.I
      simpa only [mul_assoc] using h0
    rw [h1', h2', ← integral_add hi_re hi_im]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hφx : φ x = (ccRePart φ x : ℂ) + Complex.I * (ccImPart φ x : ℂ) :=
      (Complex.re_add_im (φ x)).symm.trans (by simp [ccRePart, ccImPart, mul_comm])
    rw [hφx]
    ring
  have hfn :
      (fun U : OpenNhdsOf (1 : G) ↦
        ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity U))) =
        fun U ↦ toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rRe (μ.approximateIdentityLp U)) +
          Complex.I •
            toC (Lp.convolutionL μ 1 ENNReal.one_ne_top rIm (μ.approximateIdentityLp U)) :=
    funext hU_eq
  rw [hfn, h_decomp]
  exact ((toC.continuous.tendsto _).comp hRe_lim).add
    ((continuous_const_smul Complex.I).tendsto _ |>.comp ((toC.continuous.tendsto _).comp hIm_lim))

private lemma exists_continuous_isPositiveType_integral_eq
    {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    ∃ φ₀ : G → ℂ, Continuous φ₀ ∧ Group.IsPositiveType φ₀ ∧
      (∃ M : ℝ, ∀ x : G, ‖φ₀ x‖ ≤ M) ∧
      ∀ φ : C_c(G, ℂ), ∫ x, φ x * f x ∂μ = ∫ x, φ x * φ₀ x ∂μ := by
  obtain ⟨hf_meas, ⟨C₀, hf_bdd0⟩, hpos⟩ := hf
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := hf_bdd0.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hK : (Matrix.of (intKernel (μ := μ) (f := f))).PosSemidef :=
    intKernel_posSemidef ⟨hf_meas, ⟨C₀, hf_bdd0⟩, hpos⟩
  let H := hK.KolmogorovSpace
  let v : C_c(G, ℂ) → H := hK.kolmogorovFeature
  have hv_inner : ∀ φ ψ, ⟪v φ, v ψ⟫_ℂ = intKernel (μ := μ) (f := f) φ ψ :=
    fun φ ψ ↦ hK.inner_kolmogorovFeature φ ψ
  have hv_add : ∀ φ₁ φ₂, v (φ₁ + φ₂) = v φ₁ + v φ₂ := fun φ₁ φ₂ ↦ by
    have h0 : ‖v (φ₁ + φ₂) - (v φ₁ + v φ₂)‖ ^ 2 = 0 := by
      have hsq : ‖v (φ₁ + φ₂) - (v φ₁ + v φ₂)‖ ^ 2 =
          (⟪v (φ₁ + φ₂) - (v φ₁ + v φ₂), v (φ₁ + φ₂) - (v φ₁ + v φ₂)⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right, inner_add_left, inner_add_left,
        inner_add_right, inner_add_right, inner_add_right]
      simp_rw [hv_inner, intKernel_add_left hf_meas hC hf_bdd,
        intKernel_add_right hf_meas hC hf_bdd]
      simp only [Complex.add_re, Complex.sub_re]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hv_smul : ∀ (c : ℂ) (φ : C_c(G, ℂ)), v (c • φ) = c • v φ := fun c φ ↦ by
    have h0 : ‖v (c • φ) - c • v φ‖ ^ 2 = 0 := by
      have hsq : ‖v (c • φ) - c • v φ‖ ^ 2 =
          (⟪v (c • φ) - c • v φ, v (c • φ) - c • v φ⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right]
      simp_rw [hv_inner, intKernel_smul_left, intKernel_smul_right]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hv_sub : ∀ φ₁ φ₂, v (φ₁ - φ₂) = v φ₁ - v φ₂ := fun φ₁ φ₂ ↦ by
    have h1 := hv_add (φ₁ - φ₂) φ₂
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have hv_bound : ∀ η : C_c(G, ℂ), ‖v η‖ ≤ Real.sqrt C * ‖ccToL1 μ η‖ := fun η ↦ by
    have hsq : ‖v η‖ ^ 2 ≤ (Real.sqrt C * ‖ccToL1 μ η‖) ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v η), RCLike.re_to_complex, hv_inner, mul_pow,
        Real.sq_sqrt hC, norm_ccToL1 μ η]
      exact (Complex.re_le_norm _).trans (by
        simpa [sq, mul_assoc] using norm_intKernel_le (μ := μ) hf_bdd η η)
    have hrhs : 0 ≤ Real.sqrt C * ‖ccToL1 μ η‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (v η)]
  have hv_dense_range : DenseRange v := by
    have hspan_eq : (Submodule.span ℂ (Set.range v) : Set H) = Set.range v := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_range]
      constructor
      · intro hx
        induction hx using Submodule.span_induction with
        | mem y hy => exact hy
        | zero =>
          refine ⟨0, ?_⟩
          have h0 := hv_smul 0 (0 : C_c(G, ℂ))
          simpa using h0
        | add _ _ _ _ ih1 ih2 =>
          obtain ⟨φ₁, rfl⟩ := ih1
          obtain ⟨φ₂, rfl⟩ := ih2
          exact ⟨φ₁ + φ₂, hv_add φ₁ φ₂⟩
        | smul c _ _ ih =>
          obtain ⟨φ, rfl⟩ := ih
          exact ⟨c • φ, hv_smul c φ⟩
      · rintro ⟨φ, rfl⟩
        exact Submodule.subset_span ⟨φ, rfl⟩
    have hdense := Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense
    rwa [hspan_eq] at hdense
  have hv_dense_left (g : G) :
      (Submodule.span ℂ (Set.range fun φ ↦ v (ccLeftTrans g φ))).topologicalClosure = ⊤ := by
    have hrange : Set.range (fun φ ↦ v (ccLeftTrans g φ)) = Set.range v := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨φ, rfl⟩
        exact ⟨ccLeftTrans g φ, rfl⟩
      · rintro ⟨φ, rfl⟩
        refine ⟨ccLeftTrans g⁻¹ φ, ?_⟩
        rw [← ccLeftTrans_mul, mul_inv_cancel, ccLeftTrans_one]
    rw [hrange]
    exact hK.kolmogorovFeature_dense
  let U : G → H ≃ₗᵢ[ℂ] H := fun g ↦
    hK.kolmogorovEquiv (fun φ ↦ v (ccLeftTrans g φ))
      (fun φ₁ φ₂ ↦ by simp only [hv_inner, intKernel_ccLeftTrans]; rfl) (hv_dense_left g)
  have hU_apply (g : G) (φ : C_c(G, ℂ)) : U g (v φ) = v (ccLeftTrans g φ) :=
    hK.kolmogorovEquiv_apply _ _ _ φ
  let π : ContRepresentation ℂ G H :=
    ContRepresentation.ofMonoidHom
      { toFun := fun g ↦ ((U g).toContinuousLinearEquiv : H →L[ℂ] H)
        map_one' := ContinuousLinearMap.ext (congr_fun
          (hv_dense_range.equalizer (U 1).toContinuousLinearEquiv.continuous
            (1 : H →L[ℂ] H).continuous (funext fun φ ↦ by
              change (U 1) (v φ) = v φ
              rw [hU_apply, ccLeftTrans_one])))
        map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext (congr_fun
          (hv_dense_range.equalizer (U (g₁ * g₂)).toContinuousLinearEquiv.continuous
            (((U g₁).toContinuousLinearEquiv : H →L[ℂ] H) *
              ((U g₂).toContinuousLinearEquiv : H →L[ℂ] H)).continuous
            (funext fun φ ↦ by
              change (U (g₁ * g₂)) (v φ) = (U g₁) ((U g₂) (v φ))
              rw [hU_apply, hU_apply, hU_apply, ccLeftTrans_mul]))) }
  have hπ_unitary : π.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g x ↦ (U g).norm_map x
  have hπ_cont : ∀ x : H, Continuous fun g : G ↦ π g x := fun x ↦ by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ :=
      Metric.mem_closure_iff.mp (hv_dense_range.closure_eq ▸ mem_univ x) (ε / 3) (by positivity)
    have hcont_L1 : Continuous fun g : G ↦ Lp.leftTranslation μ 1 ℂ g (ccToL1 μ φ) :=
      Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 1) ENNReal.one_ne_top
        (ccToL1 μ φ)
    have hcont_v : Continuous fun g : G ↦ v (ccLeftTrans g φ) := by
      rw [continuous_iff_continuousAt]
      intro g₁
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hbound_v (g : G) :
          ‖v (ccLeftTrans g φ) - v (ccLeftTrans g₁ φ)‖ ≤
            Real.sqrt C * ‖Lp.leftTranslation μ 1 ℂ g (ccToL1 μ φ) -
              Lp.leftTranslation μ 1 ℂ g₁ (ccToL1 μ φ)‖ := by
        rw [← hv_sub, ← ccToL1_ccLeftTrans μ g φ, ← ccToL1_ccLeftTrans μ g₁ φ, ← ccToL1_sub]
        exact hv_bound (ccLeftTrans g φ - ccLeftTrans g₁ φ)
      have hlim0 : Tendsto (fun g ↦ Real.sqrt C * ‖Lp.leftTranslation μ 1 ℂ g (ccToL1 μ φ) -
          Lp.leftTranslation μ 1 ℂ g₁ (ccToL1 μ φ)‖) (𝓝 g₁) (𝓝 0) := by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hcont_L1.tendsto g₁)).const_mul
          (Real.sqrt C))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
        (fun _ ↦ norm_nonneg _) hbound_v
    have hnhds := Metric.tendsto_nhds.mp (hcont_v.tendsto g₀) (ε / 3) (by positivity)
    filter_upwards [hnhds] with g hg
    have h1 : ‖π g x - π g (v φ)‖ = ‖x - v φ‖ := by
      rw [← map_sub]
      exact hπ_unitary.norm_map g _
    have h2 : ‖π g₀ (v φ) - π g₀ x‖ = ‖x - v φ‖ := by
      rw [← map_sub, norm_sub_rev]
      exact hπ_unitary.norm_map g₀ _
    have h3 : ‖π g (v φ) - π g₀ (v φ)‖ < ε / 3 := by
      change ‖U g (v φ) - U g₀ (v φ)‖ < ε / 3
      rw [hU_apply, hU_apply]
      simpa [dist_eq_norm] using hg
    have htri : ‖π g x - π g₀ x‖ ≤
        ‖π g x - π g (v φ)‖ + ‖π g (v φ) - π g₀ (v φ)‖ + ‖π g₀ (v φ) - π g₀ x‖ := by
      calc ‖π g x - π g₀ x‖
          = ‖(π g x - π g (v φ)) + (π g (v φ) - π g₀ (v φ)) + (π g₀ (v φ) - π g₀ x)‖ := by
            congr 1; abel
        _ ≤ ‖(π g x - π g (v φ)) + (π g (v φ) - π g₀ (v φ))‖ + ‖π g₀ (v φ) - π g₀ x‖ :=
            norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    have hxd : ‖x - v φ‖ < ε / 3 := by simpa [dist_eq_norm] using hφ_dist
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    linarith
  let kℂ : OpenNhdsOf (1 : G) → C_c(G, ℂ) := fun W ↦ ccOfReal (μ.approximateIdentity W)
  have hk_norm (W : OpenNhdsOf (1 : G)) : ‖v (kℂ W)‖ ≤ Real.sqrt C := by
    have hl1 : ‖ccToL1 μ (kℂ W)‖ = 1 := by
      rw [norm_ccToL1]
      have h_eq : (fun x ↦ ‖kℂ W x‖) = fun x ↦ μ.approximateIdentity W x := funext fun x ↦ by
        simp only [kℂ, ccOfReal, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk,
          Complex.norm_real]
        exact Real.norm_of_nonneg (μ.approximateIdentity_nonneg W x)
      rw [h_eq, μ.integral_approximateIdentity W]
    simpa [hl1] using hv_bound (kℂ W)
  have hcomp : IsCompact (toWeakSpace ℂ H '' Metric.closedBall (0 : H) (Real.sqrt C)) :=
    InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H) (Real.sqrt C)
  have hle_ball : Filter.map (fun W : OpenNhdsOf (1 : G) ↦ toWeakSpace ℂ H (v (kℂ W))) atBot ≤
      𝓟 (toWeakSpace ℂ H '' Metric.closedBall (0 : H) (Real.sqrt C)) :=
    Filter.tendsto_principal.mpr (.of_forall fun W ↦
      mem_image_of_mem _ (by simpa [mem_closedBall_zero_iff] using hk_norm W))
  obtain ⟨ξw, ⟨ξ, hξ_ball, rfl⟩, hcluster⟩ := hcomp.exists_clusterPt hle_ball
  have hcluster_eval (ℓ : StrongDual ℂ H) :
      ClusterPt (ℓ ξ) (Filter.map (fun W : OpenNhdsOf (1 : G) ↦ ℓ (v (kℂ W))) atBot) := by
    have hcont_w : Continuous fun w : WeakSpace ℂ H ↦ ℓ ((toWeakSpace ℂ H).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℂ H).flip ℓ
    simpa [Function.comp_def, LinearEquiv.symm_apply_apply] using
      hcluster.map hcont_w.continuousAt tendsto_map
  have hinner_ξ_v (φ : C_c(G, ℂ)) : ⟪ξ, v φ⟫_ℂ = ∫ x, φ x * f x ∂μ := by
    let g_φ : G → ℂ := fun y ↦ ∫ x, φ x * f (y⁻¹ * x) ∂μ
    have hg_cont : Continuous g_φ := continuous_integral_mul_inv μ hf_meas hC hf_bdd φ
    have hlim : Tendsto (fun W : OpenNhdsOf (1 : G) ↦ ⟪v (kℂ W), v φ⟫_ℂ) atBot
        (𝓝 (∫ x, φ x * f x ∂μ)) := by
      have h_eq (W : OpenNhdsOf (1 : G)) :
          ⟪v (kℂ W), v φ⟫_ℂ = ∫ y, (μ.approximateIdentityLp W y : ℝ) • g_φ y ∂μ := by
        rw [hv_inner, intKernel_eq_mul]
        refine integral_congr_ae ?_
        filter_upwards [μ.coeFn_approximateIdentityLp W] with y hy
        have h_star : star (kℂ W y) = (μ.approximateIdentity W y : ℂ) := by
          simp [kℂ, ccOfReal]
        rw [h_star, hy, Complex.real_smul]
      simp_rw [h_eq]
      have h_aem (W : OpenNhdsOf (1 : G)) :
          AEStronglyMeasurable (fun y ↦ (μ.approximateIdentityLp W y : ℝ) • g_φ y) μ := by
        have h_cont_smul :
            Continuous fun y ↦ (μ.approximateIdentity W y : ℝ) • g_φ y :=
          (μ.approximateIdentity W).continuous.smul hg_cont
        have h_supp_smul :
            HasCompactSupport fun y ↦ (μ.approximateIdentity W y : ℝ) • g_φ y :=
          (μ.approximateIdentity W).hasCompactSupport.smul_right
        refine (h_cont_smul.stronglyMeasurable_of_hasCompactSupport
          h_supp_smul).aestronglyMeasurable.congr ?_
        filter_upwards [μ.coeFn_approximateIdentityLp W] with y hy
        rw [hy]
      have hg_one : g_φ 1 = ∫ x, φ x * f x ∂μ := by simp [g_φ]
      rw [← hg_one]
      exact TauCeti.tendsto_integral_smul_of_tendsto (C := 1)
        (.of_forall fun W ↦ μ.integral_approximateIdentityLp W)
        (.of_forall fun W ↦ (μ.norm_approximateIdentityLp W).le)
        (fun S hS ↦ μ.eventually_approximateIdentityLp_ae_eq_zero hS)
        (.of_forall h_aem) (hg_cont.tendsto 1)
    have hcl_conj : ClusterPt ⟪ξ, v φ⟫_ℂ
        (Filter.map (fun W : OpenNhdsOf (1 : G) ↦ ⟪v (kℂ W), v φ⟫_ℂ) atBot) := by
      have hcl0 := hcluster_eval (innerSL ℂ (v φ))
      have hstar := hcl0.map continuous_star.continuousAt tendsto_map
      simpa [Function.comp_def, innerSL_apply_apply, inner_conj_symm] using hstar
    exact eq_of_nhds_neBot (hcl_conj.mono hlim)
  have hconv_v (φ : C_c(G, ℂ)) (W : OpenNhdsOf (1 : G)) :
      v (ccConvReal (μ := μ) φ (μ.approximateIdentity W)) =
        ∫ x, φ x • π x (v (kℂ W)) ∂μ := by
    have hint_H : Integrable (fun x ↦ φ x • π x (v (kℂ W))) μ :=
      (φ.continuous.smul (hπ_cont (v (kℂ W)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
    let Δ : H := v (ccConvReal (μ := μ) φ (μ.approximateIdentity W)) -
      ∫ x, φ x • π x (v (kℂ W)) ∂μ
    have hΔ_zero_range : ∀ u ∈ Set.range v, ⟪u, Δ⟫_ℂ = 0 := by
      rintro _ ⟨ψ, rfl⟩
      rw [inner_sub_right, sub_eq_zero, hv_inner]
      have h_kern := intKernel_cc_real_mul (μ := μ) hf_meas hC hf_bdd ψ φ (μ.approximateIdentity W)
      dsimp only at h_kern
      have h_kern' :
          intKernel (μ := μ) (f := f) ψ (ccConvReal (μ := μ) φ (μ.approximateIdentity W)) =
            ∫ x, φ x * intKernel (μ := μ) (f := f) ψ (ccLeftTrans x (kℂ W)) ∂μ := by
        refine Eq.trans ?_ (h_kern.trans ?_)
        · congr 1
        · refine integral_congr_ae (.of_forall fun x ↦ ?_)
          congr 2
      rw [h_kern']
      have h_clm := ((innerSL ℂ (v ψ)).integral_comp_comm hint_H).symm
      rw [innerSL_apply_apply] at h_clm
      rw [h_clm]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply, inner_smul_right]
      congr 1
      have hπ_apply : π x (v (kℂ W)) = v (ccLeftTrans x (kℂ W)) := hU_apply x (kℂ W)
      rw [hπ_apply, hv_inner]
    have hΔ_cont : Continuous fun u : H ↦ ⟪u, Δ⟫_ℂ := continuous_id.inner continuous_const
    have hΔ_all : ∀ u : H, ⟪u, Δ⟫_ℂ = 0 :=
      congr_fun (hv_dense_range.equalizer hΔ_cont continuous_const
        (funext fun φ' ↦ hΔ_zero_range (v φ') ⟨φ', rfl⟩))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hΔ_all Δ))
  let φ₀ : G → ℂ := fun x ↦ ⟪ξ, π x ξ⟫_ℂ
  have hφ₀_cont : Continuous φ₀ := continuous_const.inner (hπ_cont ξ)
  have hφ₀_pos : Group.IsPositiveType φ₀ := hπ_unitary.isPositiveType_inner ξ
  have hφ₀_bdd : ∃ M : ℝ, ∀ x : G, ‖φ₀ x‖ ≤ M := ⟨‖ξ‖ ^ 2, fun x ↦ by
    calc ‖⟪ξ, π x ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π x ξ‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ * ‖ξ‖ := by rw [hπ_unitary.norm_map]
      _ = ‖ξ‖ ^ 2 := (sq _).symm⟩
  have h_int_eq (φ : C_c(G, ℂ)) : ∫ x, φ x * f x ∂μ = ∫ x, φ x * φ₀ x ∂μ := by
    let z_φ : H := ∫ x, star (φ x) • π x⁻¹ ξ ∂μ
    have hz_int : Integrable (fun x ↦ star (φ x) • π x⁻¹ ξ) μ :=
      (φ.continuous.star.smul ((hπ_cont ξ).comp continuous_inv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
    have hW_eq (W : OpenNhdsOf (1 : G)) :
        ⟪z_φ, v (kℂ W)⟫_ℂ = ⟪ξ, v (ccConvReal (μ := μ) φ (μ.approximateIdentity W))⟫_ℂ := by
      have h1 : ⟪v (kℂ W), z_φ⟫_ℂ = ∫ x, star (φ x) * ⟪v (kℂ W), π x⁻¹ ξ⟫_ℂ ∂μ := by
        dsimp only [z_φ]
        rw [← innerSL_apply_apply ℂ (v (kℂ W)), ← (innerSL ℂ (v (kℂ W))).integral_comp_comm hz_int]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp
      have h2 : ⟪z_φ, v (kℂ W)⟫_ℂ = ∫ x, φ x * ⟪ξ, π x (v (kℂ W))⟫_ℂ ∂μ := by
        rw [← inner_conj_symm, h1, Complex.star_def, ← integral_conj]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [map_mul, Complex.conj_conj, inner_conj_symm,
          hπ_unitary.inner_map_left x⁻¹ ξ (v (kℂ W)), inv_inv]
      rw [h2, hconv_v φ W]
      have hint_H : Integrable (fun x ↦ φ x • π x (v (kℂ W))) μ :=
        (φ.continuous.smul (hπ_cont (v (kℂ W)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
            subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
      rw [← innerSL_apply_apply ℂ ξ, ← (innerSL ℂ ξ).integral_comp_comm hint_H]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp
    have hcl_lhs : ClusterPt ⟪z_φ, ξ⟫_ℂ
        (Filter.map (fun W : OpenNhdsOf (1 : G) ↦
          ⟪ξ, v (ccConvReal (μ := μ) φ (μ.approximateIdentity W))⟫_ℂ) atBot) := by
      have hcl0 := hcluster_eval (innerSL ℂ z_φ)
      simpa only [innerSL_apply_apply, hW_eq] using hcl0
    have hlim_rhs : Tendsto (fun W : OpenNhdsOf (1 : G) ↦
        ⟪ξ, v (ccConvReal (μ := μ) φ (μ.approximateIdentity W))⟫_ℂ) atBot (𝓝 ⟪ξ, v φ⟫_ℂ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound (W : OpenNhdsOf (1 : G)) :
          ‖⟪ξ, v (ccConvReal (μ := μ) φ (μ.approximateIdentity W))⟫_ℂ - ⟪ξ, v φ⟫_ℂ‖ ≤
            ‖ξ‖ * Real.sqrt C *
              ‖ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity W)) - ccToL1 μ φ‖ := by
        rw [← inner_sub_right, ← hv_sub, mul_assoc]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hv_bound _) (norm_nonneg _))
      have hlim_norm : Tendsto (fun W : OpenNhdsOf (1 : G) ↦
          ‖ξ‖ * Real.sqrt C *
            ‖ccToL1 μ (ccConvReal (μ := μ) φ (μ.approximateIdentity W)) - ccToL1 μ φ‖)
          atBot (𝓝 0) := by
        simpa [mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_ccToL1_ccConvReal (μ := μ) φ)).const_mul
            (‖ξ‖ * Real.sqrt C))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_norm
        (fun _ ↦ norm_nonneg _) hbound
    have h_eq_ξ : ⟪z_φ, ξ⟫_ℂ = ⟪ξ, v φ⟫_ℂ := eq_of_nhds_neBot (hcl_lhs.mono hlim_rhs)
    have h_z_φ_ξ : ⟪z_φ, ξ⟫_ℂ = ∫ x, φ x * φ₀ x ∂μ := by
      have h1 : ⟪ξ, z_φ⟫_ℂ = ∫ x, star (φ x) * ⟪ξ, π x⁻¹ ξ⟫_ℂ ∂μ := by
        dsimp only [z_φ]
        rw [← innerSL_apply_apply ℂ ξ, ← (innerSL ℂ ξ).integral_comp_comm hz_int]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp
      rw [← inner_conj_symm, h1, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_conj, inner_conj_symm,
        hπ_unitary.inner_map_left x⁻¹ ξ ξ, inv_inv]
    rw [← hinner_ξ_v φ, ← h_eq_ξ, h_z_φ_ξ]
  exact ⟨φ₀, hφ₀_cont, hφ₀_pos, hφ₀_bdd, h_int_eq⟩

/-- **Integrally positive definite `L∞` functions agree locally almost everywhere with a
continuous function of positive type** (Folland, Proposition 3.35, local version without
`σ`-compactness). -/
theorem IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_restrict_eq
    {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    ∃ φ : G → ℂ, Continuous φ ∧ Group.IsPositiveType φ ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ x : G, ‖φ x‖ ≤ max C 0) ∧
      (∀ s : Set G, SigmaFinite (μ.restrict s) → f =ᵐ[μ.restrict s] φ) := by
  have ⟨hf_meas, ⟨C₀, hf_bdd0⟩, _⟩ := hf
  set C := max C₀ 0
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := hf_bdd0.mono fun x hx ↦ hx.trans (le_max_left _ _)
  obtain ⟨φ₀, hφ₀_cont, hφ₀_pos, ⟨M, hφ₀_bddM⟩, h_int_eq⟩ :=
    exists_continuous_isPositiveType_integral_eq hf
  have h_ae_compact (K : Set G) (hK_comp : IsCompact K) : f =ᵐ[μ.restrict K] φ₀ := by
    obtain ⟨K', -, hKK'⟩ := exists_compact_superset hK_comp
    obtain ⟨η, hηK, _, hη_supp, _⟩ := exists_continuous_one_zero_of_isCompact hK_comp
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKK')
    let g_η : G → ℂ := fun x ↦ η x • (f x - φ₀ x)
    have hg_int : Integrable g_η μ := by
      have h_ηc : Continuous fun x ↦ (η x : ℂ) := Complex.continuous_ofReal.comp η.continuous
      have h_η_int : Integrable (fun x ↦ (η x : ℂ)) μ :=
        h_ηc.integrable_of_hasCompactSupport (hη_supp.comp_left Complex.ofReal_zero)
      have h_diff_meas : AEStronglyMeasurable (fun x ↦ f x - φ₀ x) μ :=
        hf_meas.sub hφ₀_cont.aestronglyMeasurable
      have h_diff_bdd : ∀ᵐ x ∂μ, ‖f x - φ₀ x‖ ≤ C + M := by
        filter_upwards [hf_bdd] with x hx
        exact (norm_sub_le _ _).trans (add_le_add hx (hφ₀_bddM x))
      refine (h_η_int.mul_bdd h_diff_meas h_diff_bdd).congr (.of_forall fun x ↦ ?_)
      simp [g_η, Complex.real_smul]
    have hg_ae0 : g_η =ᵐ[μ] 0 := by
      refine hg_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
        fun ψ₀ hψ₀_cont hψ₀_supp ↦ ?_
      let ψ : C_c(G, ℂ) :=
        ⟨⟨fun x ↦ ((ψ₀ x * η x : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (hψ₀_cont.mul η.continuous)⟩,
          (hψ₀_supp.mul_right).comp_left Complex.ofReal_zero⟩
      have h_eq_sub :
          ∫ x, ψ₀ x • g_η x ∂μ = ∫ x, ψ x * f x ∂μ - ∫ x, ψ x * φ₀ x ∂μ := by
        have h_if : Integrable (fun x ↦ ψ x * f x) μ :=
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).mul_bdd hf_meas hf_bdd
        have h_iφ : Integrable (fun x ↦ ψ x * φ₀ x) μ :=
          (ψ.continuous.mul hφ₀_cont).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
        rw [← integral_sub h_if h_iφ]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [g_η, ψ, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk,
          Complex.real_smul, Complex.ofReal_mul]
        ring
      rw [h_eq_sub, h_int_eq ψ, sub_self]
    have h_res := ae_restrict_of_ae (μ := μ) (s := K) hg_ae0
    filter_upwards [h_res, ae_restrict_mem hK_comp.measurableSet] with x hx hxK
    have hηx : η x = 1 := hηK hxK
    dsimp only [g_η, Pi.zero_apply] at hx
    rw [hηx, one_smul, sub_eq_zero] at hx
    exact hx
  refine ⟨φ₀, hφ₀_cont, hφ₀_pos, fun C' hf_bdd' x₀ ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra! hgt
    let U₀ : Set G := {x : G | max C' 0 < ‖φ₀ x‖}
    have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const hφ₀_cont.norm
    obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds x₀
    let W₀ : Set G := interior K₀ ∩ U₀
    have hW₀_open : IsOpen W₀ := isOpen_interior.inter hU₀_open
    have hW₀_ne : W₀.Nonempty := ⟨x₀, mem_interior_iff_mem_nhds.mpr hK₀_nhds, hgt⟩
    have hW₀_pos : 0 < μ W₀ := hW₀_open.measure_pos μ hW₀_ne
    have h_contra : ∀ᵐ x ∂μ.restrict W₀, False := by
      have hWK : W₀ ⊆ K₀ := Set.inter_subset_left.trans interior_subset
      have h_ae_K := ae_restrict_of_ae_restrict_of_subset hWK (h_ae_compact K₀ hK₀_comp)
      have h_bdd_W := ae_restrict_of_ae (μ := μ) (s := W₀) hf_bdd'
      filter_upwards [h_ae_K, h_bdd_W, ae_restrict_mem hW₀_open.measurableSet] with
        x hx_eq hx_le hx_W
      have hx_lt : max C' 0 < ‖φ₀ x‖ := hx_W.2
      rw [← hx_eq] at hx_lt
      exact not_le_of_gt hx_lt (hx_le.trans (le_max_left _ _))
    have hW₀_zero : μ W₀ = 0 := by
      have h := ae_iff.mp h_contra
      simpa [Measure.restrict_apply_univ] using h
    exact hW₀_pos.ne' hW₀_zero
  · obtain ⟨H₀, hsH₀, hH₀_sigma⟩ := (isSigmaCompact_openSubgroup_subset_iff μ s).mp hs
    obtain ⟨K_seq, hK_comp, hK_union⟩ := hH₀_sigma
    have h_union_eq : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict (K_seq n), f x = φ₀ x := fun n ↦
      h_ae_compact (K_seq n) (hK_comp n)
    have h_ae_H : ∀ᵐ x ∂μ.restrict (H₀ : Set G), f x = φ₀ x := by
      rw [ae_iff, Measure.restrict_apply' H₀.isOpen.measurableSet]
      have hsub : {x | ¬ f x = φ₀ x} ∩ H₀ ⊆ ⋃ n : ℕ, ({x | ¬ f x = φ₀ x} ∩ K_seq n) := by
        intro x ⟨hx, hxH⟩
        rw [← hK_union] at hxH
        obtain ⟨n, hxn⟩ := mem_iUnion.mp hxH
        exact mem_iUnion.mpr ⟨n, hx, hxn⟩
      refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
      rw [← Measure.restrict_apply' (hK_comp n).measurableSet]
      exact ae_iff.mp (h_union_eq n)
    exact ae_restrict_of_ae_restrict_of_subset hsH₀ h_ae_H

/-- **Integrally positive definite `L∞` functions on `σ`-compact LCH groups** agree `μ`-almost
everywhere with a bounded continuous function of positive type (Folland, Proposition 3.35). -/
theorem IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_eq
    [SigmaCompactSpace G] {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    ∃ φ : G → ℂ, Continuous φ ∧ Group.IsPositiveType φ ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ x : G, ‖φ x‖ ≤ max C 0) ∧
      f =ᵐ[μ] φ := by
  obtain ⟨φ, hφ_cont, hφ_pos, hφ_bdd, hφ_ae⟩ :=
    hf.exists_continuous_isPositiveType_ae_restrict_eq
  refine ⟨φ, hφ_cont, hφ_pos, hφ_bdd, ?_⟩
  have hae := hφ_ae Set.univ (by simpa using (inferInstance : SigmaFinite μ))
  simpa using hae

/-- **Real-valued integrally positive definite `L∞` functions on `σ`-compact LCH groups** agree
`μ`-almost everywhere with a bounded continuous real-valued function of positive type. -/
theorem IsIntegrallyPositiveType.exists_continuous_real_isPositiveType_ae_eq
    [SigmaCompactSpace G] {f : G → ℝ}
    (hf : IsIntegrallyPositiveType μ (fun x ↦ (f x : ℂ))) :
    ∃ φ : G → ℝ, Continuous φ ∧ Group.IsPositiveType (fun x ↦ (φ x : ℂ)) ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, |f x| ≤ C) → ∀ x : G, |φ x| ≤ max C 0) ∧
      f =ᵐ[μ] φ := by
  obtain ⟨φ₀, hφ₀_cont, hφ₀_pos, hφ₀_bdd, hφ₀_ae⟩ :=
    hf.exists_continuous_isPositiveType_ae_eq
  have him_zero : ∀ x : G, (φ₀ x).im = 0 := fun x₀ ↦ by
    by_contra hne
    let U : Set G := {x : G | (φ₀ x).im ≠ 0}
    have hU_open : IsOpen U := isOpen_ne_fun (Complex.continuous_im.comp hφ₀_cont) continuous_const
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨x₀, hne⟩
    have h_ae0 : ∀ᵐ x ∂μ, (φ₀ x).im = 0 := hφ₀_ae.mono fun x hx ↦ by
      rw [← hx]
      exact Complex.ofReal_im (f x)
    exact hU_pos.ne' (ae_iff.mp h_ae0)
  let φ : G → ℝ := fun x ↦ (φ₀ x).re
  have hφ_coe : (fun x ↦ (φ x : ℂ)) = φ₀ := funext fun x ↦ Complex.ext rfl (him_zero x).symm
  refine ⟨φ, Complex.continuous_re.comp hφ₀_cont, hφ_coe.symm ▸ hφ₀_pos, fun C hC x ↦ ?_, ?_⟩
  · have hC' : ∀ᵐ y ∂μ, ‖(f y : ℂ)‖ ≤ C := by
      filter_upwards [hC] with y hy
      simpa [Complex.norm_real] using hy
    have hle := hφ₀_bdd C hC' x
    have hle' : ‖(φ x : ℂ)‖ ≤ max C 0 := (congr_fun hφ_coe x).symm ▸ hle
    rwa [Complex.norm_real] at hle'
  · filter_upwards [hφ₀_ae] with x hx
    simpa [φ] using congrArg Complex.re hx

end ContinuousRepresentation

end IntegrallyPositiveDefinite

end MeasureTheory
