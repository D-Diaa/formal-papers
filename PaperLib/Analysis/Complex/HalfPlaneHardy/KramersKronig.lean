module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.BochnerHardy
public import PaperLib.Analysis.Complex.PoissonKernelUHP

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Dispersion Hilbert Transforms, Poisson Limits, and $L^p$ Kramers–Kronig Relations

This module develops principal-value dispersion Hilbert transforms (standard and once-subtracted),
vector-valued Kramers–Kronig dispersion relations under continuous conjugate-linear involutions,
pointwise and almost-everywhere Lebesgue-point Poisson and conjugate-Poisson boundary limits, and
the Cauchy-orthogonal $L^p$ Plemelj/Kramers–Kronig theorem.

## Main declarations

* `Complex.uhpDispersionTrunc`, `Complex.HasUHPDispersionPV`, `Complex.uhpDispersionPV`:
  truncated dispersion Hilbert transform and principal-value limit on $\mathbb{R}$.
* `Complex.uhpSubtractedDispersionTrunc`, `Complex.HasUHPSubtractedDispersionPV`,
  `Complex.uhpSubtractedDispersionPV`, `Complex.HasUHPDispersionPV.sub_point`,
  `Complex.hasUHPSubtractedDispersionPV_iff_single_excision`: two-point once-subtracted dispersion
  transform, algebraic subtraction law, and single-excision equivalence.
* `Complex.involutionRe`, `Complex.involutionIm`,
  `Complex.HasUHPDispersionPV.kramersKronig_involution`,
  `Complex.HasUHPDispersionPV.subtracted_kramersKronig_involution`,
  `Complex.HasUHPDispersionPV.kramersKronig_scalar`,
  `Complex.HasUHPDispersionPV.subtracted_kramersKronig_scalar`: real/imaginary splitting under a
  continuous conjugate-linear involution and reciprocal Kramers–Kronig relations.
* `Complex.uhpDispersionDiffKernel`, `Complex.abs_uhpDispersionDiffKernel_le`,
  `Complex.tendsto_poissonIntegral_and_dispersionDiff_of_tendsto_average`,
  `Complex.ae_tendsto_poissonIntegral_uhp`, `Complex.ae_tendsto_uhpDispersionTrunc_sub_conjPoisson`,
  `Complex.cauchy_orthogonal_kramersKronig_of_continuousAt`,
  `Complex.cauchy_orthogonal_kramersKronig_ae`: Lebesgue-point Poisson and conjugate-Poisson kernel
  approximations and Cauchy-orthogonal $L^p$ Plemelj/Kramers–Kronig theorems.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

open PaperLib.Analysis.Complex

/-! ### 1. Dispersion Principal-Value Hilbert Transform (Standard & Once-Subtracted) -/

private lemma measurable_abs_sub (ω : ℝ) : Measurable (fun ω' : ℝ ↦ |ω' - ω|) :=
  (_root_.continuous_abs.comp (continuous_id.sub continuous_const)).measurable

private lemma real_smul_eq_coe_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  calc r • x = r • ((1 : ℂ) • x) := by rw [one_smul]
    _ = (r • (1 : ℂ)) • x := (smul_assoc r (1 : ℂ) x).symm
    _ = (r : ℂ) • x := by rw [Complex.real_smul, mul_one]

private lemma tendsto_setIntegral_abs_sub_lt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {ω ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hdom : IntegrableOn f {ω' : ℝ | |ω' - ω| < ε₀} volume) :
    Tendsto (fun ε : ℝ ↦ ∫ ω' in {ω' : ℝ | |ω' - ω| < ε}, f ω') (𝓝[>] 0) (𝓝 0) := by
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ ω' in {ω' : ℝ | |ω' - ω| < ε}, f ω') =
        ∫ ω' in {ω' : ℝ | |ω' - ω| < ε₀}, Set.indicator {ω' : ℝ | |ω' - ω| < ε} f ω' := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨_, hε_lt⟩
    rw [setIntegral_indicator (measurableSet_lt (measurable_abs_sub ω) measurable_const),
      Set.inter_eq_right.mpr fun _ h ↦ lt_trans h hε_lt]
  have h0 : (∫ _ in {ω' : ℝ | |ω' - ω| < ε₀}, (0 : E)) = 0 := integral_zero _ _
  rw [← h0]
  refine (tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : E))
    (fun ω' ↦ ‖f ω'‖)
    (Eventually.of_forall fun _ ↦ hdom.aestronglyMeasurable.indicator
      (measurableSet_lt (measurable_abs_sub ω) measurable_const))
    (Eventually.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hdom.norm ?_).congr' (hrew.mono fun _ hr ↦ hr.symm)
  filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ ω' ∂volume, ω' ≠ ω)] with ω' hω'
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hω'))] with ε ⟨_, hε_lt⟩
  simp [show ω' ∉ {t : ℝ | |t - ω| < ε} from not_lt.mpr hε_lt.le]

section DispersionPVReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric $\varepsilon$-truncated dispersion Hilbert transform. -/
noncomputable def uhpDispersionTrunc (g : ℝ → E) (ω ε : ℝ) : E :=
  Real.pi⁻¹ • ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, (ω' - ω)⁻¹ • g ω'

theorem uhpDispersionTrunc_def (g : ℝ → E) (ω ε : ℝ) :
    uhpDispersionTrunc g ω ε =
      Real.pi⁻¹ • ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, (ω' - ω)⁻¹ • g ω' := by rfl

/-- Principal-value convergence predicate `uhpDispersionTrunc g ω ε → L` as $\varepsilon \to 0^+$.
-/
def HasUHPDispersionPV (g : ℝ → E) (ω : ℝ) (L : E) : Prop :=
  Tendsto (uhpDispersionTrunc g ω) (𝓝[>] 0) (𝓝 L)

theorem hasUHPDispersionPV_def (g : ℝ → E) (ω : ℝ) (L : E) :
    HasUHPDispersionPV g ω L = Tendsto (uhpDispersionTrunc g ω) (𝓝[>] 0) (𝓝 L) := by rfl

@[simp, grind =]
theorem hasUHPDispersionPV_iff {g : ℝ → E} {ω : ℝ} {L : E} :
    HasUHPDispersionPV g ω L ↔ Tendsto (uhpDispersionTrunc g ω) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Principal-value dispersion Hilbert transform `lim_{\varepsilon \to 0^+} uhpDispersionTrunc g ω
ε`. -/
noncomputable def uhpDispersionPV (g : ℝ → E) (ω : ℝ) : E :=
  limUnder (𝓝[>] 0) (uhpDispersionTrunc g ω)

theorem uhpDispersionPV_def (g : ℝ → E) (ω : ℝ) :
    uhpDispersionPV g ω = limUnder (𝓝[>] 0) (uhpDispersionTrunc g ω) := by rfl

theorem HasUHPDispersionPV.uhpDispersionPV_eq {g : ℝ → E} {ω : ℝ} {L : E}
    (h : HasUHPDispersionPV g ω L) : uhpDispersionPV g ω = L := Tendsto.limUnder_eq h

theorem HasUHPDispersionPV.unique {g : ℝ → E} {ω : ℝ} {L₁ L₂ : E}
    (h₁ : HasUHPDispersionPV g ω L₁) (h₂ : HasUHPDispersionPV g ω L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

@[simp] theorem uhpDispersionTrunc_zero (ω ε : ℝ) : uhpDispersionTrunc (0 : ℝ → E) ω ε = 0 := by
  simp [uhpDispersionTrunc_def]

theorem hasUHPDispersionPV_zero (ω : ℝ) : HasUHPDispersionPV (0 : ℝ → E) ω 0 :=
  hasUHPDispersionPV_iff.mpr (tendsto_const_nhds.congr fun ε ↦ (uhpDispersionTrunc_zero ω ε).symm)

@[simp] theorem uhpDispersionPV_zero (ω : ℝ) : uhpDispersionPV (0 : ℝ → E) ω = 0 :=
  (hasUHPDispersionPV_zero ω).uhpDispersionPV_eq

theorem uhpDispersionTrunc_neg (g : ℝ → E) (ω ε : ℝ) :
    uhpDispersionTrunc (-g) ω ε = -uhpDispersionTrunc g ω ε := by
  simp only [uhpDispersionTrunc_def, Pi.neg_apply, smul_neg, integral_neg]

theorem HasUHPDispersionPV.neg {g : ℝ → E} {ω : ℝ} {L : E} (h : HasUHPDispersionPV g ω L) :
    HasUHPDispersionPV (-g) ω (-L) :=
  hasUHPDispersionPV_iff.mpr ((hasUHPDispersionPV_iff.mp h).neg.congr fun ε ↦
    (uhpDispersionTrunc_neg g ω ε).symm)

theorem uhpDispersionTrunc_const_smul_real (r : ℝ) (g : ℝ → E) (ω ε : ℝ) :
    uhpDispersionTrunc (r • g) ω ε = r • uhpDispersionTrunc g ω ε := by
  rw [uhpDispersionTrunc_def, uhpDispersionTrunc_def]
  simp_rw [Pi.smul_apply, smul_comm (_ : ℝ) r, integral_smul, smul_comm Real.pi⁻¹ r]

theorem HasUHPDispersionPV.const_smul_real {g : ℝ → E} {ω : ℝ} {L : E}
    (h : HasUHPDispersionPV g ω L) (r : ℝ) : HasUHPDispersionPV (r • g) ω (r • L) :=
  hasUHPDispersionPV_iff.mpr (((hasUHPDispersionPV_iff.mp h).const_smul r).congr fun ε ↦
    (uhpDispersionTrunc_const_smul_real r g ω ε).symm)

theorem uhpDispersionTrunc_add {g₁ g₂ : ℝ → E} {ω ε : ℝ}
    (h₁ : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₁ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (h₂ : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₂ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    uhpDispersionTrunc (g₁ + g₂) ω ε =
      uhpDispersionTrunc g₁ ω ε + uhpDispersionTrunc g₂ ω ε := by
  simp only [uhpDispersionTrunc_def, Pi.add_apply, smul_add, integral_add h₁ h₂]

theorem HasUHPDispersionPV.add {g₁ g₂ : ℝ → E} {ω : ℝ} {L₁ L₂ : E}
    (h₁ : HasUHPDispersionPV g₁ ω L₁) (h₂ : HasUHPDispersionPV g₂ ω L₂)
    (hint₁ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₁ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (hint₂ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₂ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (g₁ + g₂) ω (L₁ + L₂) := by
  rw [hasUHPDispersionPV_iff] at h₁ h₂ ⊢
  exact (h₁.add h₂).congr' <| by
    filter_upwards [hint₁, hint₂] with _ hi₁ hi₂
    exact (uhpDispersionTrunc_add hi₁ hi₂).symm

theorem uhpDispersionTrunc_sub {g₁ g₂ : ℝ → E} {ω ε : ℝ}
    (h₁ : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₁ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (h₂ : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₂ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    uhpDispersionTrunc (g₁ - g₂) ω ε =
      uhpDispersionTrunc g₁ ω ε - uhpDispersionTrunc g₂ ω ε := by
  have h₂n : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • (-g₂) ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume := by
    convert h₂.neg using 1; ext; simp
  rw [sub_eq_add_neg, uhpDispersionTrunc_add h₁ h₂n, uhpDispersionTrunc_neg, sub_eq_add_neg]

theorem HasUHPDispersionPV.sub {g₁ g₂ : ℝ → E} {ω : ℝ} {L₁ L₂ : E}
    (h₁ : HasUHPDispersionPV g₁ ω L₁) (h₂ : HasUHPDispersionPV g₂ ω L₂)
    (hint₁ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₁ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (hint₂ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g₂ ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (g₁ - g₂) ω (L₁ - L₂) := by
  rw [hasUHPDispersionPV_iff] at h₁ h₂ ⊢
  exact (Filter.Tendsto.sub h₁ h₂).congr' <| by
    filter_upwards [hint₁, hint₂] with _ hi₁ hi₂
    exact (uhpDispersionTrunc_sub hi₁ hi₂).symm

theorem uhpDispersionTrunc_congr_ae {g₁ g₂ : ℝ → E} (h : g₁ =ᵐ[volume] g₂) (ω ε : ℝ) :
    uhpDispersionTrunc g₁ ω ε = uhpDispersionTrunc g₂ ω ε := by
  rw [uhpDispersionTrunc_def, uhpDispersionTrunc_def]
  exact congrArg (Real.pi⁻¹ • ·) (integral_congr_ae (ae_restrict_of_ae (h.mono fun _ h' ↦ by
    dsimp only; rw [h'])))

theorem HasUHPDispersionPV.congr_ae {g₁ g₂ : ℝ → E} {ω : ℝ} {L : E}
    (h₁ : HasUHPDispersionPV g₁ ω L) (h : g₁ =ᵐ[volume] g₂) : HasUHPDispersionPV g₂ ω L :=
  h₁.congr fun ε ↦ uhpDispersionTrunc_congr_ae h ω ε

theorem uhpDispersionPV_congr_ae {g₁ g₂ : ℝ → E} (h : g₁ =ᵐ[volume] g₂) (ω : ℝ) :
    uhpDispersionPV g₁ ω = uhpDispersionPV g₂ ω := by
  rw [uhpDispersionPV_def, uhpDispersionPV_def]
  congr 1; funext ε; exact uhpDispersionTrunc_congr_ae h ω ε

theorem uhpDispersionTrunc_comp_continuousLinearMap_real [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : E →L[ℝ] G) {g : ℝ → E} {ω ε : ℝ}
    (hint : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    uhpDispersionTrunc (fun ω' ↦ L (g ω')) ω ε = L (uhpDispersionTrunc g ω ε) := by
  rw [uhpDispersionTrunc_def, uhpDispersionTrunc_def, L.map_smul, ← L.integral_comp_comm hint]
  exact congrArg (Real.pi⁻¹ • ·) (integral_congr_ae (.of_forall fun _ ↦ (L.map_smul _ _).symm))

theorem HasUHPDispersionPV.map_continuousLinearMap_real [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : E →L[ℝ] G) {g : ℝ → E} {ω : ℝ} {v : E} (hg : HasUHPDispersionPV g ω v)
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ L (g ω')) ω (L v) := by
  rw [hasUHPDispersionPV_iff] at hg ⊢
  exact ((L.continuous.tendsto v).comp hg).congr'
    (hint.mono fun _ hε ↦ (uhpDispersionTrunc_comp_continuousLinearMap_real L hε).symm)

/-! #### Two-Point Once-Subtracted Dispersion Principal-Value Transform -/

/-- Two-point $\varepsilon$-truncated once-subtracted dispersion Hilbert transform. -/
noncomputable def uhpSubtractedDispersionTrunc (g : ℝ → E) (ω₀ ω ε : ℝ) : E :=
  ((ω - ω₀) * Real.pi⁻¹) •
    ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|}, ((ω' - ω₀) * (ω' - ω))⁻¹ • g ω'

theorem uhpSubtractedDispersionTrunc_def (g : ℝ → E) (ω₀ ω ε : ℝ) :
    uhpSubtractedDispersionTrunc g ω₀ ω ε =
      ((ω - ω₀) * Real.pi⁻¹) •
        ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|}, ((ω' - ω₀) * (ω' - ω))⁻¹ • g ω' := by rfl

/-- Principal-value convergence predicate for the once-subtracted dispersion transform. -/
def HasUHPSubtractedDispersionPV (g : ℝ → E) (ω₀ ω : ℝ) (L : E) : Prop :=
  Tendsto (uhpSubtractedDispersionTrunc g ω₀ ω) (𝓝[>] 0) (𝓝 L)

theorem hasUHPSubtractedDispersionPV_def (g : ℝ → E) (ω₀ ω : ℝ) (L : E) :
    HasUHPSubtractedDispersionPV g ω₀ ω L =
      Tendsto (uhpSubtractedDispersionTrunc g ω₀ ω) (𝓝[>] 0) (𝓝 L) := by rfl

@[simp, grind =]
theorem hasUHPSubtractedDispersionPV_iff {g : ℝ → E} {ω₀ ω : ℝ} {L : E} :
    HasUHPSubtractedDispersionPV g ω₀ ω L ↔
      Tendsto (uhpSubtractedDispersionTrunc g ω₀ ω) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Principal-value once-subtracted dispersion Hilbert transform. -/
noncomputable def uhpSubtractedDispersionPV (g : ℝ → E) (ω₀ ω : ℝ) : E :=
  limUnder (𝓝[>] 0) (uhpSubtractedDispersionTrunc g ω₀ ω)

theorem uhpSubtractedDispersionPV_def (g : ℝ → E) (ω₀ ω : ℝ) :
    uhpSubtractedDispersionPV g ω₀ ω =
      limUnder (𝓝[>] 0) (uhpSubtractedDispersionTrunc g ω₀ ω) := by rfl

theorem HasUHPSubtractedDispersionPV.uhpSubtractedDispersionPV_eq {g : ℝ → E} {ω₀ ω : ℝ} {L : E}
    (h : HasUHPSubtractedDispersionPV g ω₀ ω L) : uhpSubtractedDispersionPV g ω₀ ω = L :=
  Tendsto.limUnder_eq h

theorem HasUHPSubtractedDispersionPV.unique {g : ℝ → E} {ω₀ ω : ℝ} {L₁ L₂ : E}
    (h₁ : HasUHPSubtractedDispersionPV g ω₀ ω L₁) (h₂ : HasUHPSubtractedDispersionPV g ω₀ ω L₂) :
    L₁ = L₂ := tendsto_nhds_unique h₁ h₂

@[simp] theorem uhpSubtractedDispersionTrunc_self (g : ℝ → E) (ω₀ ε : ℝ) :
    uhpSubtractedDispersionTrunc g ω₀ ω₀ ε = 0 := by simp [uhpSubtractedDispersionTrunc_def]

theorem hasUHPSubtractedDispersionPV_self (g : ℝ → E) (ω₀ : ℝ) :
    HasUHPSubtractedDispersionPV g ω₀ ω₀ 0 :=
  hasUHPSubtractedDispersionPV_iff.mpr (tendsto_const_nhds.congr fun ε ↦
    (uhpSubtractedDispersionTrunc_self g ω₀ ε).symm)

@[simp] theorem uhpSubtractedDispersionPV_self (g : ℝ → E) (ω₀ : ℝ) :
    uhpSubtractedDispersionPV g ω₀ ω₀ = 0 :=
  (hasUHPSubtractedDispersionPV_self g ω₀).uhpSubtractedDispersionPV_eq

@[simp] theorem uhpSubtractedDispersionTrunc_zero (ω₀ ω ε : ℝ) :
    uhpSubtractedDispersionTrunc (0 : ℝ → E) ω₀ ω ε = 0 := by
  simp [uhpSubtractedDispersionTrunc_def]

theorem uhpSubtractedDispersionTrunc_congr_ae {g₁ g₂ : ℝ → E} (h : g₁ =ᵐ[volume] g₂)
    (ω₀ ω ε : ℝ) :
    uhpSubtractedDispersionTrunc g₁ ω₀ ω ε = uhpSubtractedDispersionTrunc g₂ ω₀ ω ε := by
  rw [uhpSubtractedDispersionTrunc_def, uhpSubtractedDispersionTrunc_def]
  exact congrArg (((ω - ω₀) * Real.pi⁻¹) • ·) (integral_congr_ae (ae_restrict_of_ae (h.mono
    fun _ h' ↦ by dsimp only; rw [h'])))

theorem HasUHPSubtractedDispersionPV.congr_ae {g₁ g₂ : ℝ → E} {ω₀ ω : ℝ} {L : E}
    (h₁ : HasUHPSubtractedDispersionPV g₁ ω₀ ω L) (h : g₁ =ᵐ[volume] g₂) :
    HasUHPSubtractedDispersionPV g₂ ω₀ ω L :=
  h₁.congr fun ε ↦ uhpSubtractedDispersionTrunc_congr_ae h ω₀ ω ε

/-! #### Weighted Integrability, Subtraction Law & Single-Excision Bridge -/

private lemma holderConjugate_of_one_lt_ne_top {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ q : ℝ≥0∞, 1 < q ∧ q ≠ ⊤ ∧ ENNReal.HolderConjugate p q := by
  have hpinv_lt : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : ENNReal.HolderConjugate p q := by
    rw [ENNReal.holderConjugate_iff]; dsimp [q]; rw [inv_inv, add_tsub_cancel_of_le hpinv_lt.le]
  exact ⟨q, (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne, hpq⟩

private lemma locallyIntegrable_of_weighted_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have heq : g = fun t ↦ (1 + t ^ 2) • ((1 + t ^ 2)⁻¹ • g t) := by
    funext t; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  refine (hg.norm.const_mul (1 + (max R 0) ^ 2)).integrableOn.mono'
    (by rw [heq]; exact ((continuous_const.add (continuous_pow 2)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable).restrict) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
  have ht_ball : |t| ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ht : |t| ≤ R).trans (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ‖g t‖ = (1 + t ^ 2) * ((1 + t ^ 2)⁻¹ * ‖g t‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (1 + (max R 0) ^ 2) * ((1 + t ^ 2)⁻¹ * ‖g t‖) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_abs t, abs_nonneg t]) (by positivity)

private lemma integrable_inv_one_add_sq_of_inv_one_add_abs {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : Integrable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume := by
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have heq : g = fun t ↦ (1 + |t|) • ((1 + |t|)⁻¹ • g t) := by
    funext t; rw [smul_smul, mul_inv_cancel₀ (hpos t).ne', one_smul]
  have hgm : AEStronglyMeasurable g volume := by
    rw [heq]; exact (continuous_const.add _root_.continuous_abs).aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  have hinv_cont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'
  refine (hg.norm.const_mul 2).mono' (hinv_cont.aestronglyMeasurable.smul hgm)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) = (1 + |t|) * (1 + |t|)⁻¹ := (mul_inv_cancel₀ (hpos t).ne').symm
    _ ≤ (2 * (1 + t ^ 2)) * (1 + |t|)⁻¹ := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_abs t, abs_nonneg t]) (inv_nonneg.mpr (hpos t).le)
    _ = 2 * (1 + |t|)⁻¹ * (1 + t ^ 2) := by ring

/-- Weighted $(1 + |t|)^{-1}$ integrability for $g \in L^p(\mathbb{R}; E)$ ($1 \le p < \infty$). -/
theorem integrable_inv_one_add_abs_smul_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {g : ℝ → E} (hg : MemLp g p volume) :
    Integrable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume := by
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) :=
    (continuous_const.add _root_.continuous_abs).inv₀ fun t ↦ (hpos t).ne'
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume :=
    hcont.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rcases eq_or_lt_of_le hp with rfl | hp1
  · refine (memLp_one_iff_integrable.mp hg).norm.mono' hmeas (.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg t)))
  · obtain ⟨q, hq1, _, hpq⟩ := holderConjugate_of_one_lt_ne_top hp1 hp_top
    have hslice := ((memUHPHardy_inv_add_I hq1).memLp_slice (y := 1) zero_lt_one).norm
    have hinv : MemLp (fun t : ℝ ↦ (1 + |t|)⁻¹) q volume := by
      refine hslice.const_mul 2 |>.mono hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), norm_inv]
      have hle : ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ ≤ 2 * (1 + |t|) := by
        calc ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖
            ≤ ‖(t : ℂ)‖ + ‖(1 : ℂ) * Complex.I + Complex.I‖ := by
              rw [add_assoc]; exact norm_add_le _ _
          _ ≤ |t| + 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              have : ‖(1 : ℂ) * Complex.I + Complex.I‖ ≤ 2 := by
                rw [one_mul, ← two_mul, norm_mul]; norm_num
              linarith
          _ ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
      have hn0 : 0 < ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ :=
        norm_pos_iff.mpr fun h ↦ by
          have := congrArg Complex.im h; simp at this
      calc (1 + |t|)⁻¹ = 2 * (2 * (1 + |t|))⁻¹ := by field_simp [(hpos t).ne']
        _ ≤ 2 * ‖(t : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hn0 hle) (by positivity)
    exact (hinv.integrable_mul hg.norm).mono' hmeas (.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le)])

/-- Annulus integrability of the dispersion integrand from $(1 + |t|)^{-1}$ integrability. -/
theorem integrableOn_uhpDispersionTrunc_of_integrable_inv_one_add_abs {g : ℝ → E}
    (hg : Integrable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume) (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume := by
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have hloc := locallyIntegrable_of_weighted_sq (integrable_inv_one_add_sq_of_inv_one_add_abs hg)
  have hS : MeasurableSet {ω' : ℝ | ε ≤ |ω' - ω|} :=
    measurableSet_le measurable_const (measurable_abs_sub ω)
  have hcont_inv : ContinuousOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹) {ω' : ℝ | ε ≤ |ω' - ω|} :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ fun _ hω' ↦ abs_pos.mp (hε.trans_le hω')
  let C : ℝ := (1 + |ω|) / ε + 1
  refine (hg.norm.const_mul C).integrableOn.mono'
    ((hcont_inv.aestronglyMeasurable hS).smul hloc.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hS] with ω' (hω' : ε ≤ |ω' - ω|)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hpos ω').le), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have htri : 1 + |ω'| ≤ C * |ω' - ω| := by
    have h1 : |ω'| ≤ |ω| + |ω' - ω| :=
      (congrArg abs (add_sub_cancel ω ω').symm).trans_le (abs_add_le ω (ω' - ω))
    have h2 : 1 + |ω| ≤ ((1 + |ω|) / ε) * |ω' - ω| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; exact mul_le_mul_of_nonneg_left hω' (hpos ω).le
    dsimp [C]; linarith
  rw [inv_le_iff_one_le_mul₀ (hε.trans_le hω')]
  calc (1 : ℝ) = (1 + |ω'|) * (1 + |ω'|)⁻¹ := (mul_inv_cancel₀ (hpos ω').ne').symm
    _ ≤ (C * |ω' - ω|) * (1 + |ω'|)⁻¹ :=
        mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (hpos ω').le)
    _ = C * (1 + |ω'|)⁻¹ * |ω' - ω| := by ring

theorem integrableOn_uhpDispersionTrunc_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {g : ℝ → E} (hg : MemLp g p volume) (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume :=
  integrableOn_uhpDispersionTrunc_of_integrable_inv_one_add_abs
    (integrable_inv_one_add_abs_smul_of_memLp hp hp_top hg) ω hε

/-- **Algebraic subtraction law for dispersion principal values**. -/
theorem HasUHPDispersionPV.sub_point {g : ℝ → E} {ω₀ ω : ℝ} {L₀ L : E}
    (hω : HasUHPDispersionPV g ω L) (hω₀ : HasUHPDispersionPV g ω₀ L₀)
    (hint_ω : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (hint_ω₀ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω₀)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω₀|} volume) :
    HasUHPSubtractedDispersionPV g ω₀ ω (L - L₀) := by
  by_cases h_eq : ω = ω₀
  · subst h_eq; rw [hω.unique hω₀, sub_self]; exact hasUHPSubtractedDispersionPV_self g ω
  · have hd : 0 < |ω - ω₀| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp (hint_ω.and hint_ω₀)
    set ε₀ : ℝ := min (δ₁ / 2) (|ω - ω₀| / 4)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ₁_pos) (by positivity)
    obtain ⟨hi_ω_ε₀, hi_ω₀_ε₀⟩ := hδ₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos), hε₀_pos⟩
    have hsep : ∀ {u v r : ℝ}, |u - v| = |ω - ω₀| → r ≤ ε₀ →
        {ω' : ℝ | |ω' - v| < r} ⊆ {ω' : ℝ | ε₀ ≤ |ω' - u|} := fun {u v r} huv hr ω' hω' ↦ by
      have h1 : |u - v| ≤ |ω' - u| + |ω' - v| :=
        (abs_sub_le u ω' v).trans_eq (by rw [abs_sub_comm])
      have h2 : ε₀ ≤ |ω - ω₀| / 4 := min_le_right _ _
      have h3 : |ω' - v| < r := hω'
      change ε₀ ≤ |ω' - u|; linarith
    have hrem₁ := tendsto_setIntegral_abs_sub_lt_zero hε₀_pos
      (hi_ω_ε₀.mono_set (hsep rfl le_rfl))
    have hrem₂ := tendsto_setIntegral_abs_sub_lt_zero hε₀_pos
      (hi_ω₀_ε₀.mono_set (hsep (abs_sub_comm _ _) le_rfl))
    rw [hasUHPSubtractedDispersionPV_iff]; rw [hasUHPDispersionPV_iff] at hω hω₀
    have hcomb := ((Filter.Tendsto.sub hω hω₀).sub (hrem₁.const_smul Real.pi⁻¹)).add
      (hrem₂.const_smul Real.pi⁻¹)
    simp only [smul_zero, sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hint_ω, hint_ω₀] with ε ⟨hε0, hε_lt⟩ hi_ω hi_ω₀
    set A : Set ℝ := {ω' : ℝ | ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|}
    have hA_m : MeasurableSet A :=
      (measurableSet_le measurable_const (measurable_abs_sub ω)).inter
        (measurableSet_le measurable_const (measurable_abs_sub ω₀))
    have hA_sub1 : A ⊆ {ω' : ℝ | ε ≤ |ω' - ω|} := fun _ h ↦ by dsimp [A] at h; exact h.1
    have hA_sub2 : A ⊆ {ω' : ℝ | ε ≤ |ω' - ω₀|} := fun _ h ↦ by dsimp [A] at h; exact h.2
    have hun₁ : {ω' : ℝ | ε ≤ |ω' - ω|} = A ∪ {ω' : ℝ | |ω' - ω₀| < ε} := by
      ext ω'; change ε ≤ |ω' - ω| ↔ (ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|) ∨ |ω' - ω₀| < ε
      exact ⟨fun h1 ↦ (le_or_gt ε |ω' - ω₀|).imp_left (⟨h1, ·⟩),
        fun h ↦ h.elim And.left fun h2 ↦ hε_lt.le.trans (hsep rfl hε_lt.le h2)⟩
    have hun₂ : {ω' : ℝ | ε ≤ |ω' - ω₀|} = A ∪ {ω' : ℝ | |ω' - ω| < ε} := by
      ext ω'; change ε ≤ |ω' - ω₀| ↔ (ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|) ∨ |ω' - ω| < ε
      exact ⟨fun h1 ↦ (le_or_gt ε |ω' - ω|).imp_left (⟨·, h1⟩),
        fun h ↦ h.elim And.right fun h2 ↦ hε_lt.le.trans (hsep (abs_sub_comm _ _) hε_lt.le h2)⟩
    have hsp₁ : (∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, (ω' - ω)⁻¹ • g ω') =
        (∫ ω' in A, (ω' - ω)⁻¹ • g ω') + ∫ ω' in {ω' : ℝ | |ω' - ω₀| < ε}, (ω' - ω)⁻¹ • g ω' := by
      rw [hun₁]; exact setIntegral_union (Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge hA.2 hB)
        (measurableSet_lt (measurable_abs_sub ω₀) measurable_const)
        (hi_ω.mono_set hA_sub1) (hi_ω.mono_set (by rw [hun₁]; exact Set.subset_union_right))
    have hsp₂ : (∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω₀|}, (ω' - ω₀)⁻¹ • g ω') =
        (∫ ω' in A, (ω' - ω₀)⁻¹ • g ω') + ∫ ω' in {ω' : ℝ | |ω' - ω| < ε}, (ω' - ω₀)⁻¹ • g ω' := by
      rw [hun₂]; exact setIntegral_union (Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge hA.1 hB)
        (measurableSet_lt (measurable_abs_sub ω) measurable_const)
        (hi_ω₀.mono_set hA_sub2) (hi_ω₀.mono_set (by rw [hun₂]; exact Set.subset_union_right))
    have hpf : (∫ ω' in A, ((ω - ω₀) * ((ω' - ω₀) * (ω' - ω))⁻¹) • g ω') =
        (∫ ω' in A, (ω' - ω)⁻¹ • g ω') - ∫ ω' in A, (ω' - ω₀)⁻¹ • g ω' := by
      rw [← integral_sub (hi_ω.mono_set hA_sub1) (hi_ω₀.mono_set hA_sub2)]
      refine setIntegral_congr_fun hA_m fun ω' hω' ↦ ?_
      rw [← sub_smul]; congr 1
      have h1 : ω' - ω ≠ 0 := abs_pos.mp (hε0.trans_le hω'.1)
      have h2 : ω' - ω₀ ≠ 0 := abs_pos.mp (hε0.trans_le hω'.2)
      field_simp [h1, h2]; ring
    have hsub_eq : uhpSubtractedDispersionTrunc g ω₀ ω ε =
        Real.pi⁻¹ • ((∫ ω' in A, (ω' - ω)⁻¹ • g ω') - ∫ ω' in A, (ω' - ω₀)⁻¹ • g ω') := by
      rw [uhpSubtractedDispersionTrunc_def, mul_comm (ω - ω₀) Real.pi⁻¹, ← smul_smul, ← hpf,
        ← integral_smul]
      congr 1
      exact setIntegral_congr_fun hA_m fun _ _ ↦ by rw [smul_smul]
    rw [uhpDispersionTrunc_def, uhpDispersionTrunc_def, hsp₁, hsp₂, hsub_eq, smul_add, smul_add,
      smul_sub]
    abel

theorem HasUHPDispersionPV.sub_point_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {g : ℝ → E} (hg : MemLp g p volume) {ω₀ ω : ℝ} {L₀ L : E}
    (hω : HasUHPDispersionPV g ω L) (hω₀ : HasUHPDispersionPV g ω₀ L₀) :
    HasUHPSubtractedDispersionPV g ω₀ ω (L - L₀) :=
  hω.sub_point hω₀
    (eventually_mem_nhdsWithin.mono fun _ hε ↦
      integrableOn_uhpDispersionTrunc_of_memLp hp hp_top hg ω hε)
    (eventually_mem_nhdsWithin.mono fun _ hε ↦
      integrableOn_uhpDispersionTrunc_of_memLp hp hp_top hg ω₀ hε)

/-- **Single-excision bridge**: when $\omega \ne \omega_0$ and
$(\omega' - \omega_0)^{-1} g(\omega')$ is locally integrable near $\omega_0$, two-point and
single-point excisions coincide. -/
theorem hasUHPSubtractedDispersionPV_iff_single_excision {g : ℝ → E} {ω₀ ω : ℝ} (hω : ω ≠ ω₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω₀)⁻¹ • g ω') {ω' : ℝ | |ω' - ω₀| < δ} volume)
    {L : E} :
    HasUHPSubtractedDispersionPV g ω₀ ω L ↔
      Tendsto (fun ε : ℝ ↦ ((ω - ω₀) * Real.pi⁻¹) •
        ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, ((ω' - ω₀) * (ω' - ω))⁻¹ • g ω') (𝓝[>] 0) (𝓝 L) := by
  set ε₀ : ℝ := min δ (|ω - ω₀| / 2)
  have hd_pos : 0 < |ω - ω₀| := abs_pos.mpr (sub_ne_zero.mpr hω)
  have hε₀_pos : 0 < ε₀ := lt_min hδ (half_pos hd_pos)
  let h : ℝ → E := fun ω' ↦ ((ω' - ω₀) * (ω' - ω))⁻¹ • g ω'
  have hball_sep : ∀ {ω' : ℝ}, |ω' - ω₀| < ε₀ → |ω - ω₀| / 2 < |ω' - ω| := fun {ω'} hω' ↦ by
    have h1 : |ω - ω₀| ≤ |ω' - ω| + |ω' - ω₀| :=
      (abs_sub_le ω ω' ω₀).trans_eq (by rw [abs_sub_comm])
    linarith [min_le_right δ (|ω - ω₀| / 2)]
  have hh_ball : IntegrableOn h {ω' : ℝ | |ω' - ω₀| < ε₀} volume := by
    have hB_m : MeasurableSet {ω' : ℝ | |ω' - ω₀| < ε₀} :=
      measurableSet_lt (measurable_abs_sub ω₀) measurable_const
    have hint₀ : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω₀)⁻¹ • g ω') {ω' : ℝ | |ω' - ω₀| < ε₀}
        volume :=
      hint.mono_set fun _ hω' ↦ lt_of_lt_of_le (Set.mem_ofPred.mp hω') (min_le_left _ _)
    have hcont : ContinuousOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹) {ω' : ℝ | |ω' - ω₀| < ε₀} :=
      (continuous_id.sub continuous_const).continuousOn.inv₀
        fun _ hω' ↦ abs_pos.mp ((half_pos hd_pos).trans (hball_sep hω'))
    refine IntegrableOn.congr_fun ((hint₀.norm.const_mul (2 / |ω - ω₀|)).mono'
      ((hcont.aestronglyMeasurable hB_m).smul hint₀.aestronglyMeasurable) ?_)
      (fun _ _ ↦ by dsimp [h]; rw [smul_smul, mul_inv_rev, mul_comm]) hB_m
    filter_upwards [ae_restrict_mem hB_m] with ω' hω'
    change ‖(ω' - ω)⁻¹ • ((ω' - ω₀)⁻¹ • g ω')‖ ≤ 2 / |ω - ω₀| * ‖(ω' - ω₀)⁻¹ • g ω'‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_le_comm₀ ((half_pos hd_pos).trans (hball_sep hω')) (by positivity), inv_div]
    exact (hball_sep hω').le
  have hdiff : Tendsto (fun ε : ℝ ↦
      (((ω - ω₀) * Real.pi⁻¹) • ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, h ω') -
        uhpSubtractedDispersionTrunc g ω₀ ω ε) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_setIntegral_abs_sub_lt_zero hε₀_pos hh_ball).norm.const_mul
        |(ω - ω₀) * Real.pi⁻¹|)
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε ⟨_, hε_lt⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), uhpSubtractedDispersionTrunc_def, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set A : Set ℝ := {ω' : ℝ | ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|}
    set B : Set ℝ := {ω' : ℝ | |ω' - ω₀| < ε}
    have hun : {ω' : ℝ | ε ≤ |ω' - ω|} = A ∪ B := by
      ext ω'; change ε ≤ |ω' - ω| ↔ (ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|) ∨ |ω' - ω₀| < ε
      exact ⟨fun h1 ↦ (le_or_gt ε |ω' - ω₀|).imp_left (⟨h1, ·⟩), fun h2 ↦ h2.elim And.left fun h3 ↦
        (hε_lt.le.trans (min_le_right _ _)).trans (hball_sep (lt_trans h3 hε_lt)).le⟩
    by_cases hh_A : IntegrableOn h A volume
    · rw [hun, setIntegral_union (Set.disjoint_left.mpr fun _ hA hB ↦
          not_lt_of_ge (Set.mem_ofPred.mp hA).2 hB)
        (measurableSet_lt (measurable_abs_sub ω₀) measurable_const) hh_A
        (hh_ball.mono_set fun _ hx ↦ lt_trans hx hε_lt), add_sub_cancel_left]
    · rw [integral_undef fun hs ↦ hh_A (IntegrableOn.mono_set hs fun _ hx ↦ hx.1),
        integral_undef hh_A, sub_zero, norm_zero]
      exact norm_nonneg _
  rw [hasUHPSubtractedDispersionPV_iff]
  refine ⟨fun hPV ↦ ?_, fun hS ↦ ?_⟩
  · have hPV' : Tendsto (uhpSubtractedDispersionTrunc g ω₀ ω) (𝓝[>] 0) (𝓝 L) :=
      hasUHPSubtractedDispersionPV_iff.mp hPV
    simpa only [add_zero] using (hPV'.add hdiff).congr fun ε ↦
      add_sub_cancel (uhpSubtractedDispersionTrunc g ω₀ ω ε) _
  · simpa only [sub_zero] using (Filter.Tendsto.sub hS hdiff).congr fun _ ↦ sub_sub_cancel _ _

end DispersionPVReal

section DispersionPVComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem uhpDispersionTrunc_eq_complex (g : ℝ → E) (ω ε : ℝ) :
    uhpDispersionTrunc g ω ε =
      (Real.pi⁻¹ : ℝ) • ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, ((ω' - ω : ℝ) : ℂ)⁻¹ • g ω' := by
  rw [uhpDispersionTrunc_def]; congr 1
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp; rw [real_smul_eq_coe_smul, ofReal_inv])

theorem uhpSubtractedDispersionTrunc_eq_complex (g : ℝ → E) (ω₀ ω ε : ℝ) :
    uhpSubtractedDispersionTrunc g ω₀ ω ε =
      ((ω - ω₀) * Real.pi⁻¹ : ℝ) • ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω| ∧ ε ≤ |ω' - ω₀|},
        (((ω' - ω₀ : ℝ) * (ω' - ω : ℝ) : ℝ) : ℂ)⁻¹ • g ω' := by
  rw [uhpSubtractedDispersionTrunc_def]; congr 1
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp; rw [real_smul_eq_coe_smul, ofReal_inv])

theorem uhpDispersionTrunc_const_smul (c : ℂ) (g : ℝ → E) (ω ε : ℝ) :
    uhpDispersionTrunc (c • g) ω ε = c • uhpDispersionTrunc g ω ε := by
  rw [uhpDispersionTrunc_def, uhpDispersionTrunc_def]
  have hc : ∀ ω' : ℝ, (ω' - ω)⁻¹ • (c • g ω') = c • ((ω' - ω)⁻¹ • g ω') := fun _ ↦ by
    rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul, smul_comm]
  have heq : (∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, (ω' - ω)⁻¹ • (c • g) ω') =
      ∫ ω' in {ω' : ℝ | ε ≤ |ω' - ω|}, c • ((ω' - ω)⁻¹ • g ω') :=
    setIntegral_congr_fun (measurableSet_le measurable_const (measurable_abs_sub ω))
      fun ω' _ ↦ hc ω'
  rw [heq, integral_smul, real_smul_eq_coe_smul, real_smul_eq_coe_smul, smul_comm]

theorem HasUHPDispersionPV.const_smul {g : ℝ → E} {ω : ℝ} {L : E}
    (h : HasUHPDispersionPV g ω L) (c : ℂ) : HasUHPDispersionPV (c • g) ω (c • L) :=
  hasUHPDispersionPV_iff.mpr (((hasUHPDispersionPV_iff.mp h).const_smul c).congr fun ε ↦
    (uhpDispersionTrunc_const_smul c g ω ε).symm)

theorem uhpDispersionTrunc_comp_semilinearMap [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {σ : ℂ →+* ℂ} (hσ : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ))
    (L : E →SL[σ] G) {g : ℝ → E} {ω ε : ℝ}
    (hint : IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    uhpDispersionTrunc (fun ω' ↦ L (g ω')) ω ε = L (uhpDispersionTrunc g ω ε) :=
  uhpDispersionTrunc_comp_continuousLinearMap_real
    { toLinearMap := { toFun := L, map_add' := L.map_add, map_smul' := fun r x ↦ (by
        rw [RingHom.id_apply, real_smul_eq_coe_smul, L.map_smulₛₗ, hσ r,
          ← real_smul_eq_coe_smul]) }
      cont := L.continuous } hint

theorem HasUHPDispersionPV.map_semilinearMap [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {σ : ℂ →+* ℂ} (hσ : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ))
    (L : E →SL[σ] G) {g : ℝ → E} {ω : ℝ} {v : E} (hg : HasUHPDispersionPV g ω v)
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ L (g ω')) ω (L v) := by
  rw [hasUHPDispersionPV_iff] at hg ⊢
  exact ((L.continuous.tendsto v).comp hg).congr'
    (hint.mono fun _ hε ↦ (uhpDispersionTrunc_comp_semilinearMap hσ L hε).symm)

theorem HasUHPDispersionPV.map_continuousLinearMap [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] G) {g : ℝ → E} {ω : ℝ} {v : E} (hg : HasUHPDispersionPV g ω v)
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ L (g ω')) ω (L v) :=
  hg.map_semilinearMap (fun _ ↦ rfl) L hint

theorem HasUHPDispersionPV.map_conjLinearMap [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (J : E →SL[starRingEnd ℂ] G) {g : ℝ → E} {ω : ℝ} {v : E} (hg : HasUHPDispersionPV g ω v)
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • g ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ J (g ω')) ω (J v) :=
  hg.map_semilinearMap Complex.conj_ofReal J hint

/-! #### Conjugate-Linear Involution Splitting & Pure Dispersion KK Relations -/

/-- Real-part projection `(2⁻¹ : ℝ) • (x + J x)` under a conjugate-linear map $J$. -/
noncomputable def involutionRe (J : E →SL[starRingEnd ℂ] E) (x : E) : E := (2⁻¹ : ℝ) • (x + J x)

theorem involutionRe_def (J : E →SL[starRingEnd ℂ] E) (x : E) :
    involutionRe J x = (2⁻¹ : ℝ) • (x + J x) := by rfl

/-- Imaginary-part projection `(2⁻¹ : ℝ) • ((-Complex.I) • (x - J x))` under $J$. -/
noncomputable def involutionIm (J : E →SL[starRingEnd ℂ] E) (x : E) : E :=
  (2⁻¹ : ℝ) • ((-Complex.I) • (x - J x))

theorem involutionIm_def (J : E →SL[starRingEnd ℂ] E) (x : E) :
    involutionIm J x = (2⁻¹ : ℝ) • ((-Complex.I) • (x - J x)) := by rfl

@[simp] theorem involutionRe_add_I_smul_involutionIm (J : E →SL[starRingEnd ℂ] E) (x : E) :
    involutionRe J x + Complex.I • involutionIm J x = x := by
  rw [involutionRe_def, involutionIm_def, real_smul_eq_coe_smul (2⁻¹ : ℝ),
    real_smul_eq_coe_smul (2⁻¹ : ℝ), smul_smul Complex.I, smul_smul, mul_assoc]
  calc (((2⁻¹ : ℝ) : ℂ) • (x + J x)) + (Complex.I * (((2⁻¹ : ℝ) : ℂ) * (-Complex.I))) • (x - J x)
      = (((2⁻¹ : ℝ) : ℂ) • (x + J x)) + (((2⁻¹ : ℝ) : ℂ) • (x - J x)) := by
        congr 2; linear_combination -((2⁻¹ : ℝ) : ℂ) * Complex.I_sq
    _ = (((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ)) • x := by rw [smul_add, smul_sub, add_smul]; abel
    _ = x := by norm_num

theorem map_involutionRe (J : E →SL[starRingEnd ℂ] E) (hJ : ∀ x, J (J x) = x) (x : E) :
    J (involutionRe J x) = involutionRe J x := by
  rw [involutionRe_def, real_smul_eq_coe_smul, J.map_smulₛₗ, Complex.conj_ofReal, map_add, hJ,
    add_comm, ← real_smul_eq_coe_smul]

theorem map_involutionIm (J : E →SL[starRingEnd ℂ] E) (hJ : ∀ x, J (J x) = x) (x : E) :
    J (involutionIm J x) = involutionIm J x := by
  rw [involutionIm_def, real_smul_eq_coe_smul, J.map_smulₛₗ, Complex.conj_ofReal, J.map_smulₛₗ,
    map_neg, Complex.conj_I, neg_neg, map_sub, hJ, ← real_smul_eq_coe_smul]
  congr 1; rw [← neg_sub (J x) x, smul_neg, neg_smul, neg_neg]

theorem continuous_involutionRe (J : E →SL[starRingEnd ℂ] E) : Continuous (involutionRe J) :=
  (continuous_id.add J.continuous).const_smul (2⁻¹ : ℝ)

theorem continuous_involutionIm (J : E →SL[starRingEnd ℂ] E) : Continuous (involutionIm J) :=
  ((continuous_id.sub J.continuous).const_smul (-Complex.I)).const_smul (2⁻¹ : ℝ)

private noncomputable def involutionReCLM (J : E →SL[starRingEnd ℂ] E) : E →L[ℝ] E where
  toLinearMap :=
    { toFun := involutionRe J
      map_add' := fun x y ↦ by
        simp only [involutionRe_def, map_add]
        have h : x + y + (J x + J y) = (x + J x) + (y + J y) := by abel
        rw [h, smul_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, involutionRe_def]
        rw [real_smul_eq_coe_smul r x, J.map_smulₛₗ, Complex.conj_ofReal,
          ← smul_add (r : ℂ), ← real_smul_eq_coe_smul r _, smul_comm (2⁻¹ : ℝ) r] }
  cont := continuous_involutionRe J

private noncomputable def involutionImCLM (J : E →SL[starRingEnd ℂ] E) : E →L[ℝ] E where
  toLinearMap :=
    { toFun := involutionIm J
      map_add' := fun x y ↦ by
        simp only [involutionIm_def, map_add]
        have h : x + y - (J x + J y) = (x - J x) + (y - J y) := by abel
        rw [h, smul_add, smul_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, involutionIm_def]
        rw [real_smul_eq_coe_smul r x, J.map_smulₛₗ, Complex.conj_ofReal,
          ← smul_sub (r : ℂ), smul_comm (-Complex.I) (r : ℂ),
          ← real_smul_eq_coe_smul r _, smul_comm (2⁻¹ : ℝ) r] }
  cont := continuous_involutionIm J

/-- **Standard Kramers–Kronig involution splitting**. -/
theorem HasUHPDispersionPV.kramersKronig_involution [CompleteSpace E]
    (J : E →SL[starRingEnd ℂ] E) {f : ℝ → E} {ω : ℝ}
    (hf : HasUHPDispersionPV f ω (Complex.I • f ω))
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ involutionIm J (f ω')) ω (involutionRe J (f ω)) ∧
      HasUHPDispersionPV (fun ω' ↦ involutionRe J (f ω')) ω (-involutionIm J (f ω)) := by
  have him : HasUHPDispersionPV (fun ω' ↦ involutionIm J (f ω')) ω
      (involutionIm J (Complex.I • f ω)) := hf.map_continuousLinearMap_real (involutionImCLM J) hint
  have hre : HasUHPDispersionPV (fun ω' ↦ involutionRe J (f ω')) ω
      (involutionRe J (Complex.I • f ω)) := hf.map_continuousLinearMap_real (involutionReCLM J) hint
  have him_val : involutionIm J (Complex.I • f ω) = involutionRe J (f ω) := by
    rw [involutionIm_def, involutionRe_def, J.map_smulₛₗ, Complex.conj_I, smul_sub,
      smul_smul, smul_smul]; simp
  have hre_val : involutionRe J (Complex.I • f ω) = -involutionIm J (f ω) := by
    rw [involutionRe_def, involutionIm_def, J.map_smulₛₗ, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg, ← smul_sub, ← smul_neg, ← neg_smul, neg_neg]
  exact ⟨him_val ▸ him, hre_val ▸ hre⟩

/-- **Once-subtracted Kramers–Kronig involution relation**. -/
theorem HasUHPDispersionPV.subtracted_kramersKronig_involution [CompleteSpace E]
    (J : E →SL[starRingEnd ℂ] E) {f : ℝ → E} {ω₀ ω : ℝ}
    (hf_ω : HasUHPDispersionPV f ω (Complex.I • f ω))
    (hf_ω₀ : HasUHPDispersionPV f ω₀ (Complex.I • f ω₀))
    (hint_ω : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (hint_ω₀ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω₀)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω₀|} volume) :
    HasUHPSubtractedDispersionPV (fun ω' ↦ involutionIm J (f ω')) ω₀ ω
      (involutionRe J (f ω) - involutionRe J (f ω₀)) :=
  (hf_ω.kramersKronig_involution J hint_ω).1.sub_point
    (hf_ω₀.kramersKronig_involution J hint_ω₀).1
    (hint_ω.mono fun _ hε ↦ ((involutionImCLM J).integrable_comp hε).congr
      (.of_forall fun _ ↦ (involutionImCLM J).map_smul _ _))
    (hint_ω₀.mono fun _ hε ↦ ((involutionImCLM J).integrable_comp hε).congr
      (.of_forall fun _ ↦ (involutionImCLM J).map_smul _ _))

/-- **Scalar standard Kramers–Kronig splitting** ($E = \mathbb{C}$). -/
theorem HasUHPDispersionPV.kramersKronig_scalar {f : ℝ → ℂ} {ω : ℝ}
    (hf : HasUHPDispersionPV f ω (Complex.I * f ω))
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume) :
    HasUHPDispersionPV (fun ω' ↦ (f ω').im) ω (f ω).re ∧
      HasUHPDispersionPV (fun ω' ↦ (f ω').re) ω (-(f ω).im) :=
  ⟨by simpa [Complex.mul_im] using hf.map_continuousLinearMap_real Complex.imCLM hint,
    by simpa [Complex.mul_re] using hf.map_continuousLinearMap_real Complex.reCLM hint⟩

/-- **Scalar once-subtracted Kramers–Kronig relation** ($E = \mathbb{C}$). -/
theorem HasUHPDispersionPV.subtracted_kramersKronig_scalar {f : ℝ → ℂ} {ω₀ ω : ℝ}
    (hf_ω : HasUHPDispersionPV f ω (Complex.I * f ω))
    (hf_ω₀ : HasUHPDispersionPV f ω₀ (Complex.I * f ω₀))
    (hint_ω : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω|} volume)
    (hint_ω₀ : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun ω' : ℝ ↦ (ω' - ω₀)⁻¹ • f ω') {ω' : ℝ | ε ≤ |ω' - ω₀|} volume) :
    HasUHPSubtractedDispersionPV (fun ω' ↦ (f ω').im) ω₀ ω ((f ω).re - (f ω₀).re) :=
  (hf_ω.kramersKronig_scalar hint_ω).1.sub_point (hf_ω₀.kramersKronig_scalar hint_ω₀).1
    (hint_ω.mono fun _ hε ↦ (Complex.imCLM.integrable_comp hε).congr
      (.of_forall fun _ ↦ Complex.imCLM.map_smul _ _))
    (hint_ω₀.mono fun _ hε ↦ (Complex.imCLM.integrable_comp hε).congr
      (.of_forall fun _ ↦ Complex.imCLM.map_smul _ _))

end DispersionPVComplex

/-! ### 2. Poisson–Conjugate-Poisson Lebesgue-Point Kernel Lemma & $L^p$ Plemelj Formula -/

section PoissonLebesgue

theorem integrable_inv_one_add_sq_smul_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℝ → E} (hg : MemLp g p volume) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hinv_cont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀
        fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'
    have htop : eLpNormEssSup g volume ≠ ⊤ := by
      have h := hg.eLpNorm_lt_top.ne
      rwa [eLpNorm_exponent_top] at h
      exact hg.aestronglyMeasurable
    refine (integrable_inv_one_add_sq.mul_const (eLpNormEssSup g volume).toReal).mono'
      (hinv_cont.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      ((ae_le_eLpNormEssSup (f := g) (μ := volume)).mono fun t ht ↦ ?_)
    rw [← ofReal_norm] at ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_iff_le_toReal htop).mp ht) (by positivity)
  · exact integrable_inv_one_add_sq_of_inv_one_add_abs
      (integrable_inv_one_add_abs_smul_of_memLp hp hp_top hg)

theorem integrable_div_one_add_sq_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℝ → ℂ}
    (hg : MemLp g p volume) : Integrable (fun t : ℝ ↦ g t / (1 + (t : ℝ) ^ 2)) volume :=
  (integrable_inv_one_add_sq_smul_of_memLp hp hg).congr (.of_forall fun _ ↦ by
    dsimp; rw [ofReal_inv, ofReal_add, ofReal_one, ofReal_pow, inv_mul_eq_div])

/-- Difference kernel $D_y(u) = \mathbf{1}_{|u| \ge y} (\pi u)^{-1} - u / (\pi (u^2 + y^2))$. -/
noncomputable def uhpDispersionDiffKernel (y u : ℝ) : ℝ :=
  (if y ≤ |u| then (Real.pi * u)⁻¹ else 0) - u / (Real.pi * (u ^ 2 + y ^ 2))

theorem uhpDispersionDiffKernel_def (y u : ℝ) :
    uhpDispersionDiffKernel y u =
      (if y ≤ |u| then (Real.pi * u)⁻¹ else 0) - u / (Real.pi * (u ^ 2 + y ^ 2)) := by rfl

theorem abs_uhpDispersionDiffKernel_le {y : ℝ} (hy : 0 < y) (u : ℝ) :
    |uhpDispersionDiffKernel y u| ≤ poissonKernelUHP ((y : ℂ) * Complex.I) u := by
  have hP : poissonKernelUHP ((y : ℂ) * Complex.I) u = y / (Real.pi * (u ^ 2 + y ^ 2)) := by
    rw [poissonKernelUHP_def]; simp; field_simp [Real.pi_ne_zero, hy.ne']
  rw [hP, uhpDispersionDiffKernel_def]
  split_ifs with h
  · have hu0 : u ≠ 0 := abs_pos.mp (hy.trans_le h)
    have hden : u ^ 2 + y ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy)).ne'
    have hc : (Real.pi * u)⁻¹ - u / (Real.pi * (u ^ 2 + y ^ 2)) =
        (y / u) * (y / (Real.pi * (u ^ 2 + y ^ 2))) := by
      field_simp [hu0, Real.pi_ne_zero, hden]; ring
    rw [hc, abs_mul, abs_div, abs_of_pos hy,
      abs_of_pos (div_pos hy (mul_pos Real.pi_pos (by positivity)))]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (hy.trans_le h)).mpr h)
  · push Not at h; rw [zero_sub, abs_neg, abs_div, abs_of_pos (mul_pos Real.pi_pos (by positivity))]
    exact div_le_div_of_nonneg_right h.le (by positivity)

private lemma measurable_uhpDispersionDiffKernel (y : ℝ) :
    Measurable (uhpDispersionDiffKernel y) :=
  (Measurable.ite (measurableSet_le measurable_const _root_.continuous_abs.measurable)
    ((measurable_const.mul measurable_id).inv) measurable_const).sub
    (measurable_id.div (measurable_const.mul ((measurable_id.pow_const 2).add measurable_const)))

private lemma integral_uhpDispersionDiffKernel (y : ℝ) :
    ∫ u : ℝ, uhpDispersionDiffKernel y u = 0 := by
  have hodd : ∀ u : ℝ, uhpDispersionDiffKernel y (-u) = -uhpDispersionDiffKernel y u := fun u ↦ by
    simp only [uhpDispersionDiffKernel_def, abs_neg, mul_neg, inv_neg, neg_sq, neg_div]
    split_ifs <;> ring
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (uhpDispersionDiffKernel y)
  change ∫ u : ℝ, uhpDispersionDiffKernel y (-u) = _ at hneg
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma poissonKernelUHP_le_const_mul_inv_one_add_sq (ω : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t ≤
      ((2 * (1 + ω ^ 2 + y ^ 2)) / (Real.pi * y)) * (1 + t ^ 2)⁻¹ := by
  rw [poissonKernelUHP_def]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have hden : 0 < (ω - t) ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have hd : 1 + t ^ 2 ≤ (2 * (1 + ω ^ 2 + y ^ 2) / y ^ 2) * ((ω - t) ^ 2 + y ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hy)]
    nlinarith [sq_nonneg (t - 2 * ω), sq_nonneg (ω - t), sq_nonneg ω, sq_nonneg y]
  calc (1 / Real.pi) * (y / ((ω - t) ^ 2 + y ^ 2))
      = (y / (Real.pi * ((ω - t) ^ 2 + y ^ 2))) * ((1 + t ^ 2) * (1 + t ^ 2)⁻¹) := by
        rw [mul_inv_cancel₀ (by positivity), mul_one]; field_simp [Real.pi_ne_zero, hden.ne']
    _ ≤ (y / (Real.pi * ((ω - t) ^ 2 + y ^ 2))) *
          (((2 * (1 + ω ^ 2 + y ^ 2) / y ^ 2) * ((ω - t) ^ 2 + y ^ 2)) * (1 + t ^ 2)⁻¹) := by
        gcongr
    _ = ((2 * (1 + ω ^ 2 + y ^ 2)) / (Real.pi * y)) * (1 + t ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, hy.ne', hden.ne']

private lemma tendsto_poissonKernel_mul_of_tendsto_average {h : ℝ → ℝ} {ω : ℝ}
    (hh_nn : ∀ t : ℝ, 0 ≤ h t) (hh_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * h t) volume)
    (hh_avg : Tendsto (fun r : ℝ ↦ ⨍ t in Metric.closedBall ω r, h t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ ↦
      ∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t * h t)
      (𝓝[>] 0) (𝓝 0) := by
  have hh_loc := locallyIntegrable_of_weighted_sq hh_int
  rw [Metric.tendsto_nhds]; intro ε hε
  set η : ℝ := ε / 6; have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hh_avg) η hη)
  set δ : ℝ := δ₀ / 3; have hδ_pos : 0 < δ := by positivity
  have havg_le : ∀ {r : ℝ}, 0 < r → r ≤ 2 * δ →
      ∫ t in Metric.closedBall ω r, h t ≤ 2 * r * η := fun {r} hr hr_le ↦ by
    have hlt := hδ₀ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; dsimp [δ] at hr_le; linarith, hr⟩
    change dist (⨍ t in Metric.closedBall ω r, h t) 0 < η at hlt
    rw [Real.dist_eq, sub_zero, setAverage_eq, Real.volume_real_closedBall hr.le, smul_eq_mul,
      abs_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg isClosed_closedBall.measurableSet fun t _ ↦ hh_nn t)),
      inv_mul_lt_iff₀ (by positivity)] at hlt
    exact hlt.le
  let C_out : ℝ := (2 + (1 + 2 * ω ^ 2) / δ ^ 2) / Real.pi
  let M_out : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹ * h t
  have hM_nn : 0 ≤ M_out := integral_nonneg fun t ↦ mul_nonneg (by positivity) (hh_nn t)
  set y₀ : ℝ := min (δ / 2) (η / (C_out * M_out + 1))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ_pos) (by positivity) : 0 < y₀)]
    with y ⟨hy_pos, hy_lt⟩
  have hy_lt_δ : y < δ := lt_of_lt_of_le hy_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)).le
  set z : ℂ := (ω : ℂ) + (y : ℂ) * Complex.I
  have hz_im : 0 < z.im := by simpa [z] using hy_pos
  have hint_Ph : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * h t) volume := by
    have hP_c : Continuous (poissonKernelUHP z) := by
      change Continuous fun t ↦ poissonKernelUHP z t
      simp_rw [poissonKernelUHP_def]
      exact continuous_const.mul (continuous_const.div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz_im)).ne')
    refine (hh_int.const_mul ((2 * (1 + ω ^ 2 + y ^ 2)) / (Real.pi * y))).mono'
      (hP_c.aestronglyMeasurable.mul hh_loc.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (poissonKernelUHP_nonneg hz_im t) (hh_nn t)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (poissonKernelUHP_le_const_mul_inv_one_add_sq ω hy_pos t)
      (hh_nn t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t ↦
    mul_nonneg (poissonKernelUHP_nonneg hz_im t) (hh_nn t)),
    ← integral_add_compl isClosed_closedBall.measurableSet hint_Ph (s := Metric.closedBall ω δ)]
  have hout : ∫ t in (Metric.closedBall ω δ)ᶜ, poissonKernelUHP z t * h t ≤ η := by
    have hbd : ∀ t ∈ (Metric.closedBall ω δ)ᶜ,
        poissonKernelUHP z t * h t ≤ (y * C_out) * ((1 + t ^ 2)⁻¹ * h t) := fun t ht ↦ by
      have hdist : δ < |t - ω| :=
        not_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht)
      have h1 : 1 + t ^ 2 ≤ (2 + (1 + 2 * ω ^ 2) / δ ^ 2) * (t - ω) ^ 2 := by
        have hδ2 : 1 + 2 * ω ^ 2 ≤ ((1 + 2 * ω ^ 2) / δ ^ 2) * (t - ω) ^ 2 := by
          have hsq : δ ^ 2 ≤ (t - ω) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hδ_pos.le hdist.le 2
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        nlinarith [sq_nonneg (t - 2 * ω), sq_nonneg (t - ω)]
      have hP : poissonKernelUHP z t ≤ y * C_out * (1 + t ^ 2)⁻¹ := by
        rw [poissonKernelUHP_def]
        simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        have htω_pos : 0 < (t - ω) ^ 2 := by
          rw [← sq_abs]; exact sq_pos_of_pos (hδ_pos.trans hdist)
        have hle1 : y / ((ω - t) ^ 2 + y ^ 2) ≤ y / (t - ω) ^ 2 :=
          div_le_div_of_nonneg_left hy_pos.le htω_pos (by nlinarith [sq_nonneg y])
        calc (1 / Real.pi) * (y / ((ω - t) ^ 2 + y ^ 2))
            ≤ (y / Real.pi) * ((t - ω) ^ 2)⁻¹ := by
              have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 1 / Real.pi)
              linarith [show (1 / Real.pi) * (y / (t - ω) ^ 2) =
                (y / Real.pi) * ((t - ω) ^ 2)⁻¹ by ring]
          _ ≤ (y / Real.pi) * ((2 + (1 + 2 * ω ^ 2) / δ ^ 2) * (1 + t ^ 2)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [inv_le_iff_one_le_mul₀ htω_pos]
              calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
                _ ≤ ((2 + (1 + 2 * ω ^ 2) / δ ^ 2) * (t - ω) ^ 2) * (1 + t ^ 2)⁻¹ :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = _ := by ring
          _ = y * C_out * (1 + t ^ 2)⁻¹ := by dsimp [C_out]; ring
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hP (hh_nn t)
    calc _ ≤ ∫ t : ℝ, (y * C_out) * ((1 + t ^ 2)⁻¹ * h t) :=
          (setIntegral_mono_on hint_Ph.integrableOn (hh_int.const_mul _).integrableOn
            isClosed_closedBall.measurableSet.compl hbd).trans
            (setIntegral_le_integral (hh_int.const_mul _) (.of_forall fun t ↦
              mul_nonneg (mul_nonneg hy_pos.le (by dsimp [C_out]; positivity))
                (mul_nonneg (by positivity) (hh_nn t))))
      _ ≤ y * (C_out * M_out + 1) := by
          rw [integral_const_mul]; dsimp [M_out]; nlinarith [hy_pos.le]
      _ ≤ η := (le_div_iff₀ (by dsimp [C_out]; positivity)).mp (hy_lt.le.trans (min_le_right _ _))
  classical
  have hex : ∃ k : ℕ, δ ≤ (2 : ℝ) ^ k * y := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ / y) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, (div_le_iff₀ hy_pos).mp hk.le⟩
  let N : ℕ := Nat.find hex
  have hN_spec : δ ≤ (2 : ℝ) ^ N * y := Nat.find_spec hex
  have hN_pos : 1 ≤ N := by
    by_contra! hN0; interval_cases N; simp only [pow_zero, one_mul] at hN_spec; linarith
  have hN_upper : (2 : ℝ) ^ N * y < 2 * δ := by
    have hlt := Nat.find_min hex (Nat.sub_lt hN_pos zero_lt_one); push Not at hlt
    have hp2 : (2 : ℝ) ^ N * y = 2 * ((2 : ℝ) ^ (N - 1) * y) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ']
      ring
    linarith
  let B : ℕ → Set ℝ := fun k ↦ Metric.closedBall ω ((2 : ℝ) ^ k * y)
  let S : ℕ → Set ℝ := fun k ↦ B (k + 1) \ B k
  have hS_m : ∀ k, MeasurableSet (S k) := fun _ ↦
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hin_cov : ∫ t in Metric.closedBall ω δ, poissonKernelUHP z t * h t ≤
      (∫ t in B 0, poissonKernelUHP z t * h t) +
        ∑ k ∈ Finset.range N, ∫ t in S k, poissonKernelUHP z t * h t := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_indicator isClosed_closedBall.measurableSet]
    simp_rw [← integral_indicator (hS_m _)]
    rw [← integral_finsetSum _ (fun k _ ↦ hint_Ph.indicator (hS_m k)),
      ← integral_add (hint_Ph.indicator isClosed_closedBall.measurableSet)
        (integrable_finsetSum _ fun k _ ↦ hint_Ph.indicator (hS_m k))]
    refine integral_mono (hint_Ph.indicator isClosed_closedBall.measurableSet)
      ((hint_Ph.indicator isClosed_closedBall.measurableSet).add
        (integrable_finsetSum _ fun k _ ↦ hint_Ph.indicator (hS_m k))) fun t ↦ ?_
    have hnn : ∀ s : Set ℝ, 0 ≤ Set.indicator s (fun t ↦ poissonKernelUHP z t * h t) t :=
      fun s ↦ Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (poissonKernelUHP_nonneg hz_im _) (hh_nn _)) t
    by_cases ht : t ∈ Metric.closedBall ω δ
    · have htN : t ∈ B N := Metric.closedBall_subset_closedBall hN_spec ht
      rw [Set.indicator_of_mem ht]
      by_cases ht0 : t ∈ B 0
      · rw [Set.indicator_of_mem ht0]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hnn _)
      · have hex_k : ∃ k : ℕ, t ∈ B k := ⟨N, htN⟩
        let m : ℕ := Nat.find hex_k
        have hm_pos : 1 ≤ m :=
          Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ ht0 (hm0 ▸ Nat.find_spec hex_k)
        have htS : t ∈ S (m - 1) := by
          dsimp [S]; rw [Nat.sub_add_cancel hm_pos]
          exact ⟨Nat.find_spec hex_k, Nat.find_min hex_k (Nat.sub_lt hm_pos zero_lt_one)⟩
        have hm_le : m ≤ N := Nat.find_min' hex_k htN
        have hle_sum :
            Set.indicator (S (m - 1)) (fun t ↦ poissonKernelUHP z t * h t) t ≤
              ∑ k ∈ Finset.range N,
                Set.indicator (S k) (fun t ↦ poissonKernelUHP z t * h t) t :=
          Finset.single_le_sum (fun k _ ↦ hnn _) (Finset.mem_range.mpr (by omega))
        exact (Set.indicator_of_mem htS
          (fun t ↦ poissonKernelUHP z t * h t)).symm.le.trans
          (hle_sum.trans (le_add_of_nonneg_left (hnn (B 0))))
    · rw [Set.indicator_of_notMem ht]; exact add_nonneg (hnn _) (Finset.sum_nonneg fun k _ ↦ hnn _)
  have hB0 : ∫ t in B 0, poissonKernelUHP z t * h t ≤ (2 / Real.pi) * η := by
    have hB0_eq : B 0 = Metric.closedBall ω y := by simp [B]
    rw [hB0_eq]
    calc _ ≤ (1 / (Real.pi * y)) * ∫ t in Metric.closedBall ω y, h t := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hint_Ph.integrableOn
            ((hh_loc.integrableOn_isCompact (Real.closedBall_eq_Icc ▸ isCompact_Icc)).const_mul _)
            isClosed_closedBall.measurableSet fun t _ ↦ ?_
          have hP : poissonKernelUHP z t ≤ 1 / (Real.pi * y) := by
            simpa [z] using poissonKernelUHP_le hz_im t
          exact mul_le_mul_of_nonneg_right hP (hh_nn t)
      _ ≤ (1 / (Real.pi * y)) * (2 * y * η) :=
          mul_le_mul_of_nonneg_left (havg_le hy_pos (by linarith)) (by positivity)
      _ = (2 / Real.pi) * η := by field_simp [Real.pi_ne_zero, hy_pos.ne']
  have hSk : ∀ k ∈ Finset.range N, ∫ t in S k, poissonKernelUHP z t * h t ≤
      (4 / Real.pi) * η * (1 / (2 : ℝ)) ^ k := fun k hk ↦ by
    set rk : ℝ := (2 : ℝ) ^ k * y; set rk1 : ℝ := (2 : ℝ) ^ (k + 1) * y
    have hrk : 0 < rk := by dsimp [rk]; positivity
    have hrk1 : 0 < rk1 := by dsimp [rk1]; positivity
    have hrk1_le : rk1 ≤ 2 * δ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk)) hy_pos.le).trans hN_upper.le
    have hBk1 : IsCompact (B (k + 1)) := by
      dsimp [B]; rw [Real.closedBall_eq_Icc]; exact isCompact_Icc
    calc _ ≤ (y / (Real.pi * rk ^ 2)) * ∫ t in S k, h t := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hint_Ph.integrableOn
            (((hh_loc.integrableOn_isCompact hBk1).mono_set
              Set.sdiff_subset).const_mul _) (hS_m k) fun t ⟨_, ht_not⟩ ↦ ?_
          have hd_rk : rk < |t - ω| :=
            not_le.mp (by simpa [B, rk, Metric.mem_closedBall, Real.dist_eq] using ht_not)
          have hsq : rk ^ 2 ≤ (ω - t) ^ 2 + y ^ 2 := by
            have := pow_le_pow_left₀ hrk.le hd_rk.le 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
          refine mul_le_mul_of_nonneg_right ?_ (hh_nn t)
          rw [poissonKernelUHP_def]; simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
          exact (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hy_pos.le (sq_pos_of_pos hrk) hsq) (by positivity)).trans_eq
            (by ring)
      _ ≤ (y / (Real.pi * rk ^ 2)) * (2 * rk1 * η) := mul_le_mul_of_nonneg_left
          ((setIntegral_mono_set
            (hh_loc.integrableOn_isCompact hBk1)
            (.of_forall hh_nn) (.of_forall Set.sdiff_subset)).trans (havg_le hrk1 hrk1_le))
          (by positivity)
      _ = (4 / Real.pi) * η * (1 / (2 : ℝ)) ^ k := by
          dsimp [rk, rk1]; rw [pow_succ', mul_pow, one_div, inv_pow]
          have hp0 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [Real.pi_ne_zero, hy_pos.ne', hp0]; ring
  have hin : ∫ t in Metric.closedBall ω δ, poissonKernelUHP z t * h t ≤
      (10 / Real.pi) * η := by
    calc _ ≤ (2 / Real.pi) * η + (4 / Real.pi) * η * ∑ k ∈ Finset.range N, (1 / (2 : ℝ)) ^ k := by
          rw [Finset.mul_sum]; exact hin_cov.trans (add_le_add hB0 (Finset.sum_le_sum hSk))
      _ ≤ (2 / Real.pi) * η + (4 / Real.pi) * η * 2 := by gcongr; exact sum_geometric_two_le N
      _ = (10 / Real.pi) * η := by ring
  have hdiv : 10 / Real.pi < 4 := by rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  dsimp [η] at hin hout ⊢; nlinarith

/-- Pointwise Poisson and difference-kernel convergence at any Lebesgue point $\omega$ of $g$. -/
theorem tendsto_poissonIntegral_and_dispersionDiff_of_tendsto_average
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {ω : ℝ} (hg : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume)
    (havg : Tendsto (fun r : ℝ ↦ ⨍ t in Metric.closedBall ω r, ‖g t - g ω‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ ↦
        ∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • g t)
      (𝓝[>] 0) (𝓝 (g ω)) ∧
      Tendsto (fun y : ℝ ↦ ∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • g t) (𝓝[>] 0) (𝓝 0) := by
  have hloc := locallyIntegrable_of_weighted_sq hg
  have hh_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * ‖g t - g ω‖) volume := by
    have hinv_cont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀
        fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'
    refine (hg.norm.add (integrable_inv_one_add_sq.mul_const ‖g ω‖)).mono'
      (hinv_cont.aestronglyMeasurable.mul
        (hloc.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
      (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  have hkern := tendsto_poissonKernel_mul_of_tendsto_average (fun _ ↦ norm_nonneg _) hh_int havg
  have hg_P : ∀ {y : ℝ} (hy : 0 < y),
      Integrable (fun t : ℝ ↦ poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • g t)
        volume := fun {y} hy ↦ by
    have him : 0 < ((ω : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    have hP_c : Continuous (poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I)) := by
      change Continuous fun t ↦ poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t
      simp_rw [poissonKernelUHP_def]
      exact continuous_const.mul (continuous_const.div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos him)).ne')
    refine (hg.norm.const_mul ((2 * (1 + ω ^ 2 + y ^ 2)) / (Real.pi * y))).mono'
      (hP_c.aestronglyMeasurable.smul hloc.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (poissonKernelUHP_nonneg him t), norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (poissonKernelUHP_le_const_mul_inv_one_add_sq ω hy t)
      (norm_nonneg _)
  constructor
  · rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hkern
    filter_upwards [eventually_mem_nhdsWithin] with y (hy : 0 < y)
    have him : 0 < ((ω : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    rw [Real.norm_of_nonneg (norm_nonneg _), show
      (∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • g t) - g ω =
        ∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • (g t - g ω) by
          conv_lhs => rw [show g ω = ∫ t : ℝ,
            poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • g ω by
              rw [integral_smul_const, integral_poissonKernelUHP him, one_smul]]
          rw [← integral_sub (hg_P hy) ((integrable_poissonKernelUHP him).smul_const _)]
          exact integral_congr_ae (.of_forall fun _ ↦ (smul_sub _ _ _).symm)]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ by
      dsimp; rw [norm_smul, Real.norm_of_nonneg (poissonKernelUHP_nonneg him t)]))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hkern
    filter_upwards [eventually_mem_nhdsWithin] with y (hy : 0 < y)
    have him : 0 < ((ω : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    have hD_le : ∀ t : ℝ, |uhpDispersionDiffKernel y (t - ω)| ≤
        poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t := fun t ↦ by
      refine (abs_uhpDispersionDiffKernel_le hy (t - ω)).trans_eq ?_
      simp [poissonKernelUHP_def]
    have hDm := (measurable_uhpDispersionDiffKernel y).comp (measurable_id.sub_const ω)
    have hDg_int : Integrable (fun t : ℝ ↦ uhpDispersionDiffKernel y (t - ω) • g t) volume :=
      (hg_P hy).norm.mono' (hDm.aestronglyMeasurable.smul hloc.aestronglyMeasurable)
        (.of_forall fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, norm_smul,
            Real.norm_of_nonneg (poissonKernelUHP_nonneg him t)]
          exact mul_le_mul_of_nonneg_right (hD_le t) (norm_nonneg _))
    have hD_int : Integrable (fun t : ℝ ↦ uhpDispersionDiffKernel y (t - ω)) volume :=
      (integrable_poissonKernelUHP him).mono' hDm.aestronglyMeasurable
        (.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (hD_le t))
    have hP_sub : Integrable (fun t : ℝ ↦
        poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t * ‖g t - g ω‖) volume := by
      refine ((hg_P hy).sub ((integrable_poissonKernelUHP him).smul_const (g ω))).norm.congr
        (.of_forall fun t ↦ ?_)
      dsimp; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (poissonKernelUHP_nonneg him t)]
    rw [Real.norm_of_nonneg (norm_nonneg _), show
      (∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • g t) =
        ∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • (g t - g ω) by
          simp_rw [smul_sub]; rw [integral_sub hDg_int (hD_int.smul_const _),
            integral_smul_const, integral_sub_right_eq_self (uhpDispersionDiffKernel y),
            integral_uhpDispersionDiffKernel y, zero_smul, sub_zero]]
    have hsub_int : Integrable (fun t : ℝ ↦ uhpDispersionDiffKernel y (t - ω) • (g t - g ω))
        volume :=
      (hDg_int.sub (hD_int.smul_const (g ω))).congr (.of_forall fun _ ↦ (smul_sub _ _ _).symm)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hsub_int.norm hP_sub fun t ↦ by
        dsimp; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hD_le t) (norm_nonneg _))

/-- Pointwise Poisson and difference-kernel convergence at any continuity point $\omega$ of $g$. -/
theorem tendsto_poissonIntegral_and_dispersionDiff_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {ω : ℝ} (hg : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume)
    (hcont : ContinuousAt g ω) :
    Tendsto (fun y : ℝ ↦
        ∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • g t)
      (𝓝[>] 0) (𝓝 (g ω)) ∧
      Tendsto (fun y : ℝ ↦ ∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • g t) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_poissonIntegral_and_dispersionDiff_of_tendsto_average hg ?_
  have hloc := locallyIntegrable_of_weighted_sq hg
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_lt⟩
  have hc_int : IntegrableOn (fun _ : ℝ ↦ ε / 2) (Metric.closedBall ω r) volume :=
    integrableOn_const (hs := by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
  have hsub_int : IntegrableOn (fun t : ℝ ↦ ‖g t - g ω‖) (Metric.closedBall ω r) volume :=
    ((hloc.integrableOn_isCompact (Real.closedBall_eq_Icc ▸ isCompact_Icc)).sub
      (integrableOn_const
        (hs := by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))).norm
  rw [Real.dist_eq, sub_zero, setAverage_eq, Real.volume_real_closedBall hr_pos.le, smul_eq_mul,
    abs_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ ↦ norm_nonneg _))]
  calc (2 * r)⁻¹ * ∫ t in Metric.closedBall ω r, ‖g t - g ω‖
      ≤ (2 * r)⁻¹ * ∫ _ in Metric.closedBall ω r, (ε / 2) := mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hsub_int hc_int isClosed_closedBall.measurableSet fun t ht ↦
            (dist_eq_norm (g t) (g ω) ▸ hδ (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hr_lt)).le)
          (by positivity)
    _ = ε / 2 := by
        rw [setIntegral_const, Real.volume_real_closedBall hr_pos.le, smul_eq_mul]
        field_simp [hr_pos.ne']
    _ < ε := half_lt_self hε

private lemma eq_uhpDispersionTrunc_sub_conjPoisson_of_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Integrable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume) (ω : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • g t) =
      uhpDispersionTrunc g ω y - Real.pi⁻¹ • ∫ t : ℝ, ((t - ω) / ((t - ω) ^ 2 + y ^ 2)) • g t := by
  have hann := integrableOn_uhpDispersionTrunc_of_integrable_inv_one_add_abs hg ω hy
  have hS : MeasurableSet {t : ℝ | y ≤ |t - ω|} :=
    measurableSet_le measurable_const (measurable_abs_sub ω)
  have hloc := locallyIntegrable_of_weighted_sq (integrable_inv_one_add_sq_of_inv_one_add_abs hg)
  have hQ_int : Integrable (fun t : ℝ ↦ ((t - ω) / (Real.pi * ((t - ω) ^ 2 + y ^ 2))) • g t)
      volume := by
    have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
    have hcont : Continuous (fun t : ℝ ↦ (t - ω) / (Real.pi * ((t - ω) ^ 2 + y ^ 2))) :=
      (continuous_id.sub continuous_const).div
        (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))
        fun _ ↦ mul_ne_zero Real.pi_ne_zero (by positivity)
    let C : ℝ := (1 + |ω| + y) / (Real.pi * y)
    refine (hg.norm.const_mul C).mono'
      (hcont.aestronglyMeasurable.smul hloc.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos Real.pi_pos (by positivity)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (mul_pos Real.pi_pos (by positivity))]
    have h1 : |t - ω| * (1 + |t|) ≤ (1 + |ω| + y) * ((t - ω) ^ 2 + y ^ 2) / y := by
      rw [le_div_iff₀ hy]
      have habs : |t| ≤ |ω| + |t - ω| := by
        calc |t| = |ω + (t - ω)| := by ring_nf
          _ ≤ |ω| + |t - ω| := abs_add_le _ _
      have h2xy : |t - ω| * y ≤ (t - ω) ^ 2 + y ^ 2 := by
        nlinarith [sq_abs (t - ω), sq_nonneg (|t - ω| - y)]
      calc |t - ω| * (1 + |t|) * y
          ≤ |t - ω| * (1 + |ω| + |t - ω|) * y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hy.le
        _ = (1 + |ω|) * (|t - ω| * y) + y * |t - ω| ^ 2 := by ring
        _ ≤ (1 + |ω|) * ((t - ω) ^ 2 + y ^ 2) + y * ((t - ω) ^ 2 + y ^ 2) := by
            rw [sq_abs]; nlinarith [abs_nonneg ω, sq_nonneg (t - ω), sq_nonneg y]
        _ = (1 + |ω| + y) * ((t - ω) ^ 2 + y ^ 2) := by ring
    calc |t - ω| = (|t - ω| * (1 + |t|)) * (1 + |t|)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (hpos t).ne', mul_one]
      _ ≤ ((1 + |ω| + y) * ((t - ω) ^ 2 + y ^ 2) / y) * (1 + |t|)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (hpos t).le)
      _ = C * (1 + |t|)⁻¹ * (Real.pi * ((t - ω) ^ 2 + y ^ 2)) := by
          dsimp [C]; field_simp [Real.pi_ne_zero, hy.ne']
  have h1_ind : Integrable
      (Set.indicator {t : ℝ | y ≤ |t - ω|} (fun t : ℝ ↦ (Real.pi * (t - ω))⁻¹ • g t)) volume := by
    rw [integrable_indicator_iff hS]
    exact IntegrableOn.congr_fun (hann.smul Real.pi⁻¹)
      (fun t _ ↦ by dsimp; rw [smul_smul, mul_inv_rev, mul_comm]) hS
  have hpt : (fun t : ℝ ↦ uhpDispersionDiffKernel y (t - ω) • g t) =
      fun t ↦ Set.indicator {t : ℝ | y ≤ |t - ω|} (fun t ↦ (Real.pi * (t - ω))⁻¹ • g t) t -
        ((t - ω) / (Real.pi * ((t - ω) ^ 2 + y ^ 2))) • g t := by
    funext t; rw [uhpDispersionDiffKernel_def, sub_smul]; congr 1
    by_cases ht : y ≤ |t - ω| <;> simp [ht]
  have hQ_eq : (∫ t : ℝ, ((t - ω) / (Real.pi * ((t - ω) ^ 2 + y ^ 2))) • g t) =
      Real.pi⁻¹ • ∫ t : ℝ, ((t - ω) / ((t - ω) ^ 2 + y ^ 2)) • g t := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_smul]; congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hpt, integral_sub h1_ind hQ_int, integral_indicator hS, uhpDispersionTrunc_def, hQ_eq]
  congr 2
  rw [← integral_smul]
  exact setIntegral_congr_fun hS fun _ _ ↦ by rw [smul_smul, mul_inv_rev, mul_comm Real.pi⁻¹]

/-- **Almost-everywhere Poisson and difference-kernel boundary convergence** on $L^1((1+t^2)^{-1})$.
-/
theorem ae_tendsto_poissonIntegral_uhp {g : ℝ → ℂ}
    (hg : Integrable (fun t : ℝ ↦ g t / (1 + (t : ℝ) ^ 2)) volume) :
    ∀ᵐ (ω : ℝ) ∂volume,
      Tendsto (fun y : ℝ ↦
        ∫ t : ℝ, (poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g t)
        (𝓝[>] 0) (𝓝 (g ω)) ∧
      Tendsto (fun y : ℝ ↦
        ∫ t : ℝ, (uhpDispersionDiffKernel y (t - ω) : ℂ) * g t) (𝓝[>] 0) (𝓝 0) := by
  have hg_smul : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ • g t) volume := hg.congr
    (.of_forall fun _ ↦ by
      dsimp; rw [ofReal_inv, ofReal_add, ofReal_one, ofReal_pow, inv_mul_eq_div])
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (locallyIntegrable_of_weighted_sq hg_smul)] with ω havg
  obtain ⟨h1, h2⟩ := tendsto_poissonIntegral_and_dispersionDiff_of_tendsto_average hg_smul havg
  exact ⟨h1.congr fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ Complex.real_smul),
    h2.congr fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ Complex.real_smul)⟩

/-- **Almost-everywhere conjugate-Poisson vs. truncated dispersion Hilbert limit**. -/
theorem ae_tendsto_uhpDispersionTrunc_sub_conjPoisson {g : ℝ → ℂ}
    (hg : Integrable (fun t : ℝ ↦ (1 + |t|)⁻¹ • g t) volume) :
    ∀ᵐ (ω : ℝ) ∂volume, Tendsto (fun y : ℝ ↦
      uhpDispersionTrunc g ω y -
        (Real.pi⁻¹ : ℂ) * ∫ t : ℝ, (((t - ω) / ((t - ω) ^ 2 + y ^ 2) : ℝ) : ℂ) * g t)
      (𝓝[>] 0) (𝓝 0) := by
  have hg2 : Integrable (fun t : ℝ ↦ g t / (1 + (t : ℝ) ^ 2)) volume :=
    (integrable_inv_one_add_sq_of_inv_one_add_abs hg).congr (.of_forall fun _ ↦ by
      dsimp; rw [ofReal_inv, ofReal_add, ofReal_one, ofReal_pow, inv_mul_eq_div])
  filter_upwards [ae_tendsto_poissonIntegral_uhp hg2] with ω ⟨_, hdiff⟩
  refine hdiff.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
  rw [show (∫ t : ℝ, (uhpDispersionDiffKernel y (t - ω) : ℂ) * g t) =
      ∫ t : ℝ, uhpDispersionDiffKernel y (t - ω) • g t from
      integral_congr_ae (.of_forall fun _ ↦ (Complex.real_smul).symm),
    eq_uhpDispersionTrunc_sub_conjPoisson_of_integrable hg ω hy, Complex.real_smul, ofReal_inv]
  dsimp only; congr 2

/-! #### Cauchy-Orthogonal $L^p$ Kramers–Kronig Lemma -/

private lemma integrable_sub_inv_smul_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ → E}
    (hf : MemLp f p volume) {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹ • f t) volume := by
  have hf_abs := integrable_inv_one_add_abs_smul_of_memLp hp hp_top hf
  have hloc :=
    locallyIntegrable_of_weighted_sq (integrable_inv_one_add_sq_of_inv_one_add_abs hf_abs)
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have hw_pos : 0 < |w.im| := abs_pos.mpr hw
  have hne : ∀ t : ℝ, (t : ℂ) - w ≠ 0 :=
    fun t h ↦ hw (by have := congrArg im h; simp at this; linarith)
  let C : ℝ := (1 + ‖w‖) / |w.im| + 1
  refine (hf_abs.norm.const_mul C).mono'
    (((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable.smul
      hloc.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have him_le : |w.im| ≤ ‖(t : ℂ) - w‖ := by simpa [sub_im] using abs_im_le_norm ((t : ℂ) - w)
  have htri : 1 + |t| ≤ C * ‖(t : ℂ) - w‖ := by
    have h1 : |t| ≤ ‖w‖ + ‖(t : ℂ) - w‖ := by
      calc |t| = ‖(t : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖w + ((t : ℂ) - w)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖(t : ℂ) - w‖ := norm_add_le _ _
    have h2 : 1 + ‖w‖ ≤ ((1 + ‖w‖) / |w.im|) * ‖(t : ℂ) - w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
      exact mul_le_mul_of_nonneg_left him_le (by positivity)
    dsimp [C]; linarith
  rw [inv_le_iff_one_le_mul₀ (hw_pos.trans_le him_le)]
  calc (1 : ℝ) = (1 + |t|) * (1 + |t|)⁻¹ := (mul_inv_cancel₀ (hpos t).ne').symm
    _ ≤ (C * ‖(t : ℂ) - w‖) * (1 + |t|)⁻¹ :=
        mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (hpos t).le)
    _ = C * (1 + |t|)⁻¹ * ‖(t : ℂ) - w‖ := by ring

private lemma cauchy_orthogonal_poisson_and_conj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ → E}
    (hf : MemLp f p volume) {F : ℂ → E}
    (hC : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t)
    (hO : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • f t = 0)
    (ω : ℝ) {y : ℝ} (hy : 0 < y) :
    F ((ω : ℂ) + (y : ℂ) * Complex.I) =
      (∫ t : ℝ, poissonKernelUHP ((ω : ℂ) + (y : ℂ) * Complex.I) t • f t) ∧
    Complex.I • F ((ω : ℂ) + (y : ℂ) * Complex.I) =
      Real.pi⁻¹ • ∫ t : ℝ, ((t - ω) / ((t - ω) ^ 2 + y ^ 2)) • f t := by
  set z : ℂ := (ω : ℂ) + (y : ℂ) * Complex.I
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
    by simpa [z, UpperHalfPlane.upperHalfPlaneSet] using hy
  have hint_z := integrable_sub_inv_smul_of_memLp hp hp_top hf (w := z) (by simpa [z] using hy.ne')
  have hint_cz := integrable_sub_inv_smul_of_memLp hp hp_top hf (w := starRingEnd ℂ z)
    (by simp [z, hy.ne'])
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : ∀ t : ℝ, (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 :=
    fun _ ↦ ofReal_ne_zero.mpr (by positivity)
  have hne_z : ∀ t : ℝ, (t : ℂ) - z ≠ 0 :=
    fun _ h ↦ by have := congrArg im h; simp [z] at this; linarith
  have hne_cz : ∀ t : ℝ, (t : ℂ) - starRingEnd ℂ z ≠ 0 :=
    fun _ h ↦ by have := congrArg im h; simp [z] at this; linarith
  have hconj_z : starRingEnd ℂ z = (ω : ℂ) - (y : ℂ) * Complex.I := by
    simp [z, sub_eq_add_neg]
  have hz_re : z.re = ω := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hprod : ∀ t : ℝ, ((t : ℂ) - z) * ((t : ℂ) - starRingEnd ℂ z) =
      (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ) := fun t ↦ by
    rw [hconj_z]; dsimp only [z]; push_cast
    linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
  constructor
  · have hsub : F z = (2 * Real.pi * Complex.I)⁻¹ •
        ∫ t : ℝ, (((t : ℂ) - z)⁻¹ - ((t : ℂ) - starRingEnd ℂ z)⁻¹) • f t := by
      simp_rw [sub_smul]; rw [integral_sub hint_z hint_cz, hO z hz, sub_zero, hC z hz]
    rw [hsub, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_smul, real_smul_eq_coe_smul]; congr 1
    rw [poissonKernelUHP_def, hz_re, hz_im]
    have hdiff_c : (((t : ℂ) - z)⁻¹ - ((t : ℂ) - starRingEnd ℂ z)⁻¹) =
        (2 * (y : ℂ) * Complex.I) / (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq₀ (hden t)]
      calc (((t : ℂ) - z)⁻¹ - ((t : ℂ) - starRingEnd ℂ z)⁻¹) *
            (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ)
          = (((t : ℂ) - z)⁻¹ - ((t : ℂ) - starRingEnd ℂ z)⁻¹) *
              (((t : ℂ) - z) * ((t : ℂ) - starRingEnd ℂ z)) := by rw [hprod t]
        _ = ((t : ℂ) - starRingEnd ℂ z) - ((t : ℂ) - z) := by
            rw [sub_mul, inv_mul_cancel_left₀ (hne_z t), mul_comm ((t : ℂ) - z),
              inv_mul_cancel_left₀ (hne_cz t)]
        _ = 2 * (y : ℂ) * Complex.I := by rw [hconj_z]; dsimp only [z]; ring
    rw [hdiff_c]; push_cast
    have hden_wt : ((↑ω - ↑t : ℂ) ^ 2 + (↑y : ℂ) ^ 2) = (↑t - ↑ω : ℂ) ^ 2 + (↑y : ℂ) ^ 2 := by
      ring
    have hden_c : (↑t - ↑ω : ℂ) ^ 2 + (↑y : ℂ) ^ 2 ≠ 0 := by
      simpa only [ofReal_add, ofReal_pow, ofReal_sub] using hden t
    rw [hden_wt]; field_simp [hpi, Complex.I_ne_zero, hden_c]
  · have hadd : F z = (2 * Real.pi * Complex.I)⁻¹ •
        ∫ t : ℝ, (((t : ℂ) - z)⁻¹ + ((t : ℂ) - starRingEnd ℂ z)⁻¹) • f t := by
      simp_rw [add_smul]; rw [integral_add hint_z hint_cz, hO z hz, add_zero, hC z hz]
    rw [hadd, smul_smul, ← integral_smul, real_smul_eq_coe_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_smul, real_smul_eq_coe_smul, smul_smul]; congr 1
    have hsum_c : (((t : ℂ) - z)⁻¹ + ((t : ℂ) - starRingEnd ℂ z)⁻¹) =
        (2 * ((t : ℂ) - (ω : ℂ))) / (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq₀ (hden t)]
      calc (((t : ℂ) - z)⁻¹ + ((t : ℂ) - starRingEnd ℂ z)⁻¹) *
            (((t - ω) ^ 2 + y ^ 2 : ℝ) : ℂ)
          = (((t : ℂ) - z)⁻¹ + ((t : ℂ) - starRingEnd ℂ z)⁻¹) *
              (((t : ℂ) - z) * ((t : ℂ) - starRingEnd ℂ z)) := by rw [hprod t]
        _ = ((t : ℂ) - starRingEnd ℂ z) + ((t : ℂ) - z) := by
            rw [add_mul, inv_mul_cancel_left₀ (hne_z t), mul_comm ((t : ℂ) - z),
              inv_mul_cancel_left₀ (hne_cz t)]
        _ = 2 * ((t : ℂ) - (ω : ℂ)) := by rw [hconj_z]; dsimp only [z]; ring
    rw [hsum_c]; push_cast; field_simp [hpi, Complex.I_ne_zero, hden t]

/-- **Pointwise Cauchy-orthogonal Kramers–Kronig theorem at a continuity point**. -/
theorem cauchy_orthogonal_kramersKronig_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ → E} (hf : MemLp f p volume) {F : ℂ → E}
    (hC : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t)
    (hO : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • f t = 0)
    {ω : ℝ} (hcont : ContinuousAt f ω) :
    Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (f ω)) ∧
      HasUHPDispersionPV f ω (Complex.I • f ω) := by
  obtain ⟨hP, hD⟩ := tendsto_poissonIntegral_and_dispersionDiff_of_continuousAt
    (integrable_inv_one_add_sq_smul_of_memLp hp hf) hcont
  have hf_abs := integrable_inv_one_add_abs_smul_of_memLp hp hp_top hf
  have hF_lim := hP.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦
    (cauchy_orthogonal_poisson_and_conj hp hp_top hf hC hO ω hy).1.symm)
  refine ⟨hF_lim, hasUHPDispersionPV_iff.mpr ((by simpa using hD.add (hF_lim.const_smul Complex.I) :
    Tendsto _ _ _).congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_))⟩
  rw [eq_uhpDispersionTrunc_sub_conjPoisson_of_integrable hf_abs ω hy,
    (cauchy_orthogonal_poisson_and_conj hp hp_top hf hC hO ω hy).2, sub_add_cancel]

/-- **Almost-everywhere Cauchy-orthogonal $L^p$ Kramers–Kronig theorem**. -/
theorem cauchy_orthogonal_kramersKronig_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : ℝ → E} (hf : MemLp f p volume) {F : ℂ → E}
    (hC : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (2 * Real.pi * Complex.I)⁻¹ • ∫ t : ℝ, ((t : ℂ) - z)⁻¹ • f t)
    (hO : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, ((t : ℂ) - starRingEnd ℂ z)⁻¹ • f t = 0) :
    ∀ᵐ (ω : ℝ) ∂volume,
      Tendsto (fun y : ℝ ↦ F ((ω : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (f ω)) ∧
      HasUHPDispersionPV f ω (Complex.I • f ω) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hf_sq := integrable_inv_one_add_sq_smul_of_memLp hp hf
  have hf_abs := integrable_inv_one_add_abs_smul_of_memLp hp hp_top hf
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (hf.locallyIntegrable hp)] with ω havg
  obtain ⟨hP, hD⟩ := tendsto_poissonIntegral_and_dispersionDiff_of_tendsto_average hf_sq havg
  have hF_lim := hP.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦
    (cauchy_orthogonal_poisson_and_conj hp hp_top hf hC hO ω hy).1.symm)
  refine ⟨hF_lim, hasUHPDispersionPV_iff.mpr ((by simpa using hD.add (hF_lim.const_smul Complex.I) :
    Tendsto _ _ _).congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_))⟩
  rw [eq_uhpDispersionTrunc_sub_conjPoisson_of_integrable hf_abs ω hy,
    (cauchy_orthogonal_poisson_and_conj hp hp_top hf hC hO ω hy).2, sub_add_cancel]

end PoissonLebesgue

end Complex
