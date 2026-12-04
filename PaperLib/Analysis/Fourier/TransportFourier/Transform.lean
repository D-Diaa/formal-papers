module

public import PaperLib.Analysis.Fourier.TransportFourier.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted Transport $L^2$ Spaces, Transport Fourier Transform, and Paley--Wiener Subspaces

Building on `PaperLib.MeasureTheory.transportHaarMeasure` from
`PaperLib.Analysis.Fourier.TransportFourier.Basic`, this file constructs the weighted transport
spaces $L^2_{\rho, s} \coloneqq L^2((0, \infty), e^{2\pi s \rho^{-1}(x)}\,d\mu_\rho(x))$, the
exponentially twisted transport Fourier transform $\mathcal{F}_{\rho, s}$, its unitary Plancherel
extension $\mathcal{F}_{\rho, s} : L^2_{\rho, s} \xrightarrow{\sim} L^2(\mathbb{R})$, the
transport Fourier transform $\mathcal{F}_{\rho, s}(P)$ of Borel measures $P$, Paley--Wiener
subspaces $PW_{\rho, s}(U)$, and bounded inversion of transport Fourier multipliers on
$PW_{\rho, s}(U)$ when the symbol is bounded away from $0$ on $U$.

## Main declarations

- `PaperLib.MeasureTheory.transportWeightedMeasure`: the weighted transport measure
  $e^{2\pi s \rho^{-1}(x)}\,d\mu_\rho(x)$ on `(0, ∞)`, coinciding with
  `MeasureTheory.mellinMeasure (Real.pi * s)` at `ρ = TransportOrderIso.exp`.
- `PaperLib.MeasureTheory.transportWeight`, `PaperLib.MeasureTheory.transportWeightedPullback`,
  `PaperLib.MeasureTheory.transportWeightL2ₗᵢ`, `PaperLib.MeasureTheory.transportPullbackL2ₗᵢ`,
  `PaperLib.MeasureTheory.transportWeightedPullbackL2ₗᵢ`: isometric identifications between
  `Lp F 2 (transportWeightedMeasure ρ s)`, `Lp F 2 (transportHaarMeasure ρ)`, and
  `Lp F 2 (volume : Measure ℝ)`.
- `PaperLib.MeasureTheory.transportBaseFourier`, `PaperLib.MeasureTheory.transportFourier`,
  `PaperLib.MeasureTheory.transportFourierInv`, `PaperLib.MeasureTheory.transportFourierₗᵢ`,
  `PaperLib.MeasureTheory.transportFourierInv_transportFourier_ae_eq`: integral and unitary $L^2$
  transport Fourier transforms with $L^1$ and $L^2$ inversion.
- `PaperLib.MeasureTheory.transportKernelWeight`, `PaperLib.MeasureTheory.transportMeasureFourier`:
  the transport Fourier transform $\mathcal{F}_{\rho, s}(P)$ of a Borel measure `P` on `(0, ∞)`,
  with `L^∞` bound, continuity, and Dirac specialization.
- `PaperLib.MeasureTheory.fourierSupportSubmodule`, `PaperLib.MeasureTheory.transportPaleyWiener`,
  `PaperLib.MeasureTheory.transportFourierMultiplierCLM`,
  `PaperLib.MeasureTheory.transportFourierMultiplierPW`,
  `PaperLib.MeasureTheory.transportFourierMultiplierPWEquiv`: Paley--Wiener closed subspaces and
  explicit bounded inverses of non-vanishing Fourier multipliers.
- `PaperLib.MeasureTheory.exists_memLp_two_transportWeightedMeasure_ne_zero`,
  `PaperLib.MeasureTheory.not_memLp_two_transportWeightedMeasure_const_one`: non-vacuity and
  non-tautology witnesses.
-/

public section

open Filter MeasureTheory Set Real Complex
open scoped Topology FourierTransform ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### Weighted transport measure $e^{2\pi s \rho^{-1}(x)}\,d\mu_\rho(x)$ -/

section WeightedMeasure

private lemma aemeasurable_exp_mul_invFun (ρ : TransportOrderIso) (c : ℝ) :
    AEMeasurable (fun x : ℝ ↦ Real.exp (c * ρ.invFun x)) (volume.restrict (Set.Ioi 0)) :=
  (Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ρ.continuousOn_invFun)
    (mapsTo_univ _ _)).aemeasurable measurableSet_Ioi

private lemma aemeasurable_exp_mul_invFun_haar (ρ : TransportOrderIso) (c : ℝ) :
    AEMeasurable (fun x : ℝ ↦ Real.exp (c * ρ.invFun x)) (transportHaarMeasure ρ) := by
  rw [transportHaarMeasure_def]
  exact (aemeasurable_exp_mul_invFun ρ c).mono_ac (withDensity_absolutelyContinuous _ _)

private lemma aemeasurable_ofReal_exp_mul_invFun (ρ : TransportOrderIso) (c : ℝ) :
    AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (c * ρ.invFun x)))
      (transportHaarMeasure ρ) :=
  (aemeasurable_exp_mul_invFun_haar ρ c).ennreal_ofReal

/-- Weighted transport measure $d\nu_{\rho, s}(x) = e^{2\pi s \rho^{-1}(x)}\,d\mu_\rho(x)$ on
`(0, ∞)` viewed as a Borel measure on `ℝ`. -/
noncomputable def transportWeightedMeasure (ρ : TransportOrderIso) (s : ℝ) : Measure ℝ :=
  (transportHaarMeasure ρ).withDensity
    (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x)))

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportWeightedMeasure`. -/
theorem transportWeightedMeasure_def (ρ : TransportOrderIso) (s : ℝ) :
    transportWeightedMeasure ρ s =
      (transportHaarMeasure ρ).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x))) :=
  by rfl

/-- At parameter `s = 0`, `transportWeightedMeasure ρ 0` equals `transportHaarMeasure ρ`. -/
@[simp]
theorem transportWeightedMeasure_zero (ρ : TransportOrderIso) :
    transportWeightedMeasure ρ 0 = transportHaarMeasure ρ := by
  simp [transportWeightedMeasure_def]

/-- Combined Lebesgue density presentation of `transportWeightedMeasure ρ s` on `(0, ∞)`. -/
theorem transportWeightedMeasure_eq_Ioi_withDensity (ρ : TransportOrderIso) (s : ℝ) :
    transportWeightedMeasure ρ s =
      (volume.restrict (Set.Ioi 0)).withDensity
        (fun x : ℝ ↦
          ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x) * deriv ρ.invFun x)) := by
  rw [transportWeightedMeasure_def, transportHaarMeasure_def]
  have hm₁ : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (deriv ρ.invFun x))
      (volume.restrict (Set.Ioi 0)) :=
    (ρ.continuousOn_deriv_invFun.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hm₂ : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x)))
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_exp_mul_invFun ρ (2 * Real.pi * s)).ennreal_ofReal
  rw [← withDensity_mul₀ hm₁ hm₂]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Evaluation of `transportWeightedMeasure ρ s` on a measurable set `A ⊆ ℝ`. -/
theorem transportWeightedMeasure_apply (ρ : TransportOrderIso) (s : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    transportWeightedMeasure ρ s A =
      ∫⁻ x in A ∩ Set.Ioi 0,
        ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) := by
  rw [transportWeightedMeasure_eq_Ioi_withDensity, withDensity_apply _ hA,
    Measure.restrict_restrict hA]

/-- The nonpositive half-line `(-∞, 0]` has zero `transportWeightedMeasure ρ s` mass. -/
@[simp]
theorem transportWeightedMeasure_Iic_zero (ρ : TransportOrderIso) (s : ℝ) :
    transportWeightedMeasure ρ s (Set.Iic 0) = 0 := by
  rw [transportWeightedMeasure_apply ρ s measurableSet_Iic,
    show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt_of_ge hx.1 hx.2,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The negative open half-line `(-∞, 0)` has zero `transportWeightedMeasure ρ s` mass. -/
@[simp]
theorem transportWeightedMeasure_Iio_zero (ρ : TransportOrderIso) (s : ℝ) :
    transportWeightedMeasure ρ s (Set.Iio 0) = 0 := by
  rw [transportWeightedMeasure_apply ρ s measurableSet_Iio,
    show Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt_of_gt hx.2 hx.1,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Sigma-finiteness of `transportWeightedMeasure ρ s`. -/
instance instSigmaFiniteTransportWeightedMeasure (ρ : TransportOrderIso) (s : ℝ) :
    SigmaFinite (transportWeightedMeasure ρ s) := by
  rw [transportWeightedMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `transportWeightedMeasure ρ s` and `transportHaarMeasure ρ` have identical null sets. -/
theorem ae_transportWeightedMeasure_iff_haar (ρ : TransportOrderIso) (s : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂transportWeightedMeasure ρ s, p x) ↔ ∀ᵐ x ∂transportHaarMeasure ρ, p x := by
  rw [transportWeightedMeasure_def, ae_withDensity_iff' (aemeasurable_ofReal_exp_mul_invFun ρ _)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h] with x hx
  exact hx (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- `transportWeightedMeasure ρ s` and `volume.restrict (Set.Ioi 0)` have identical null sets. -/
theorem ae_transportWeightedMeasure_iff (ρ : TransportOrderIso) (s : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂transportWeightedMeasure ρ s, p x) ↔ ∀ᵐ x ∂volume.restrict (Set.Ioi 0), p x :=
  (ae_transportWeightedMeasure_iff_haar ρ s).trans (ae_transportHaarMeasure_iff ρ)

/-- Almost-everywhere statements for `transportWeightedMeasure ρ s` restrict to `(0, ∞)`. -/
theorem ae_restrict_Ioi_of_ae_transportWeightedMeasure {ρ : TransportOrderIso} {s : ℝ}
    {p : ℝ → Prop} (h : ∀ᵐ x ∂transportWeightedMeasure ρ s, p x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi 0), p x :=
  (ae_transportWeightedMeasure_iff ρ s).1 h

/-- When $\rho(t) = e^t$, `transportWeightedMeasure TransportOrderIso.exp s` coincides with
`MeasureTheory.mellinMeasure (Real.pi * s)`. -/
theorem transportWeightedMeasure_exp_eq_mellinMeasure (s : ℝ) :
    transportWeightedMeasure TransportOrderIso.exp s = mellinMeasure (Real.pi * s) := by
  rw [transportWeightedMeasure_eq_Ioi_withDensity, mellinMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [TransportOrderIso.exp_invFun_eq, Real.deriv_log,
    show 2 * Real.pi * s * Real.log x = Real.log x * (2 * (Real.pi * s)) by ring,
    ← Real.rpow_def_of_pos hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
  ring_nf

/-- Integration against `transportWeightedMeasure ρ s` reduces along `ρ.toFun` to Lebesgue
integration with exponential weight $e^{2\pi s t}$. -/
theorem integral_transportWeighted_eq_integral_toFun {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    (∫ x, f x ∂transportWeightedMeasure ρ s) =
      ∫ t, Real.exp (2 * Real.pi * s * t) • f (ρ.toFun t) := by
  rw [transportWeightedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_ofReal_exp_mul_invFun ρ _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_transportHaar_eq_integral_toFun]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ρ.left_inv]

/-- Bochner integral over `(0, ∞)` against $e^{2\pi s \rho^{-1}(x)}(\rho^{-1})'(x)\,dx$. -/
theorem integral_Ioi_transportWeighted_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    (∫ x in Set.Ioi 0, (Real.exp (2 * Real.pi * s * ρ.invFun x) * deriv ρ.invFun x) • f x) =
      ∫ t, Real.exp (2 * Real.pi * s * t) • f (ρ.toFun t) := by
  rw [← integral_transportWeighted_eq_integral_toFun ρ s f,
    transportWeightedMeasure_eq_Ioi_withDensity]
  have hm : AEMeasurable
      (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * Real.pi * s * ρ.invFun x) * deriv ρ.invFun x))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ρ.continuousOn_invFun)
      (mapsTo_univ _ _)).mul ρ.continuousOn_deriv_invFun |>.aemeasurable measurableSet_Ioi)
      |>.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (ρ.deriv_invFun_pos hx).le)]

end WeightedMeasure

/-! ### Isometric pullbacks between $L^2_{\rho, s}$, $L^2(\mathbb{R}^+, d\mu_\rho)$, and $L^2$ -/

section PullbackDefs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real exponential weight $x \mapsto e^{\pi s \rho^{-1}(x)}$ implementing the canonical
isometry $T_{\rho, s} : L^2_{\rho, s} \xrightarrow{\sim} L^2_{\rho, 0}$. -/
noncomputable def transportWeight (ρ : TransportOrderIso) (s x : ℝ) : ℝ :=
  Real.exp (Real.pi * s * ρ.invFun x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportWeight`. -/
theorem transportWeight_def (ρ : TransportOrderIso) (s x : ℝ) :
    transportWeight ρ s x = Real.exp (Real.pi * s * ρ.invFun x) :=
  by rfl

@[simp]
theorem transportWeight_zero (ρ : TransportOrderIso) (x : ℝ) :
    transportWeight ρ 0 x = 1 := by
  simp [transportWeight_def]

@[simp]
theorem transportWeight_pos (ρ : TransportOrderIso) (s x : ℝ) :
    0 < transportWeight ρ s x :=
  Real.exp_pos _

/-- Weight-and-diffeomorphism pullback $t \mapsto e^{\pi s t} f(\rho(t))$ from `(0, ∞)` to `ℝ`. -/
noncomputable def transportWeightedPullback (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (t : ℝ) :
    F :=
  Real.exp (Real.pi * s * t) • f (ρ.toFun t)

/-- Function-level unfolding of `PaperLib.MeasureTheory.transportWeightedPullback`. -/
theorem transportWeightedPullback_def (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    transportWeightedPullback ρ s f = fun t ↦ Real.exp (Real.pi * s * t) • f (ρ.toFun t) :=
  by rfl

@[simp, grind =]
theorem transportWeightedPullback_apply (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (t : ℝ) :
    transportWeightedPullback ρ s f t = Real.exp (Real.pi * s * t) • f (ρ.toFun t) :=
  by rfl

@[simp]
theorem transportWeightedPullback_zero (ρ : TransportOrderIso) (s : ℝ) :
    transportWeightedPullback ρ s (0 : ℝ → F) = 0 := by
  ext t; simp

@[simp]
theorem transportWeightedPullback_add (ρ : TransportOrderIso) (s : ℝ) (f g : ℝ → F) :
    transportWeightedPullback ρ s (f + g) =
      transportWeightedPullback ρ s f + transportWeightedPullback ρ s g := by
  ext t; simp [smul_add]

@[simp]
theorem transportWeightedPullback_sub (ρ : TransportOrderIso) (s : ℝ) (f g : ℝ → F) :
    transportWeightedPullback ρ s (f - g) =
      transportWeightedPullback ρ s f - transportWeightedPullback ρ s g := by
  ext t; simp [smul_sub]

@[simp]
theorem transportWeightedPullback_neg (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    transportWeightedPullback ρ s (-f) = -transportWeightedPullback ρ s f := by
  ext t; simp

@[simp]
theorem transportWeightedPullback_smul {𝕜 : Type*} [SMul 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (ρ : TransportOrderIso) (s : ℝ) (c : 𝕜) (f : ℝ → F) :
    transportWeightedPullback ρ s (c • f) = c • transportWeightedPullback ρ s f := by
  ext t; simp [smul_comm]

/-- Pointwise norm of `transportWeightedPullback ρ s f`. -/
theorem norm_transportWeightedPullback (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (t : ℝ) :
    ‖transportWeightedPullback ρ s f t‖ = Real.exp (Real.pi * s * t) * ‖f (ρ.toFun t)‖ := by
  rw [transportWeightedPullback_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

end PullbackDefs

section PullbackL2Measurable

variable {F : Type*} [NormedAddCommGroup F]

private lemma aestronglyMeasurable_transportWeighted_iff (ρ : TransportOrderIso) (s : ℝ)
    {f : ℝ → F} :
    AEStronglyMeasurable f (transportWeightedMeasure ρ s) ↔
      AEStronglyMeasurable f (transportHaarMeasure ρ) := by
  refine ⟨fun h ↦ h.mono_ac ?_, fun h ↦ h.mono_ac ?_⟩
  · rw [transportWeightedMeasure_def]
    exact absolutelyContinuous_withDensity_ofReal (aemeasurable_exp_mul_invFun_haar ρ _)
      (ae_of_all _ fun _ ↦ Real.exp_pos _)
  · rw [transportWeightedMeasure_def]
    exact withDensity_absolutelyContinuous _ _

end PullbackL2Measurable

section PullbackL2NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma aestronglyMeasurable_transportWeight_smul_iff (ρ : TransportOrderIso) (s : ℝ)
    {f : ℝ → F} :
    AEStronglyMeasurable (fun x : ℝ ↦ transportWeight ρ s x • f x) (transportHaarMeasure ρ) ↔
      AEStronglyMeasurable f (transportHaarMeasure ρ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-Real.pi * s * ρ.invFun x))
        (transportHaarMeasure ρ) :=
      (aemeasurable_exp_mul_invFun_haar ρ (-Real.pi * s)).aestronglyMeasurable
    refine (hinv.smul h).congr (ae_of_all _ fun x ↦ ?_)
    rw [Pi.smul_apply', transportWeight_def, smul_smul, ← Real.exp_add,
      show -Real.pi * s * ρ.invFun x + Real.pi * s * ρ.invFun x = 0 by ring, Real.exp_zero,
      one_smul]
  · exact (aemeasurable_exp_mul_invFun_haar ρ (Real.pi * s)).aestronglyMeasurable.smul h

/-- Reduction of the `L²(transportWeightedMeasure ρ s)` seminorm to `L²(transportHaarMeasure ρ)`
via `transportWeight ρ s`. -/
theorem eLpNorm_two_transportWeightedMeasure_eq_haar (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    eLpNorm f 2 (transportWeightedMeasure ρ s) =
      eLpNorm (fun x : ℝ ↦ transportWeight ρ s x • f x) 2 (transportHaarMeasure ρ) := by
  have hm : AEMeasurable (fun x : ℝ ↦ Real.exp (2 * Real.pi * s * ρ.invFun x))
      (transportHaarMeasure ρ) :=
    aemeasurable_exp_mul_invFun_haar ρ _
  by_cases hf : AEStronglyMeasurable f (transportHaarMeasure ρ)
  · have hsqrt := (TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (transportHaarMeasure ρ)
      (fun x : ℝ ↦ Real.exp (2 * Real.pi * s * ρ.invFun x)) hm hf).symm
    rw [← transportWeightedMeasure_def] at hsqrt
    refine hsqrt.trans (eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, transportWeight_def]
    congr 2
    ring
  · have hf₁ : ¬ AEStronglyMeasurable f (transportWeightedMeasure ρ s) :=
      mt (aestronglyMeasurable_transportWeighted_iff ρ s).1 hf
    have hf₂ : ¬ AEStronglyMeasurable (fun x : ℝ ↦ transportWeight ρ s x • f x)
        (transportHaarMeasure ρ) :=
      mt (aestronglyMeasurable_transportWeight_smul_iff ρ s).1 hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf₁, eLpNorm_of_not_aestronglyMeasurable hf₂]

/-- Reduction of the `L²(transportWeightedMeasure ρ s)` seminorm to unweighted `L²(ℝ)` via
`transportWeightedPullback ρ s f`. -/
theorem eLpNorm_two_transportWeightedMeasure_eq_pullback (ρ : TransportOrderIso) (s : ℝ)
    (f : ℝ → F) :
    eLpNorm f 2 (transportWeightedMeasure ρ s) =
      eLpNorm (transportWeightedPullback ρ s f) 2 (volume : Measure ℝ) := by
  have hemb : MeasurableEmbedding ρ.toFun :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp ρ.homeomorph.measurableEmbedding
  have hcomp : (fun x : ℝ ↦ transportWeight ρ s x • f x) ∘ ρ.toFun =
      transportWeightedPullback ρ s f := by
    ext t
    rw [Function.comp_apply, transportWeight_def, ρ.left_inv, transportWeightedPullback_apply]
  rw [eLpNorm_two_transportWeightedMeasure_eq_haar, ← (measurePreserving_toFun ρ).map_eq,
    hemb.eLpNorm_map_measure, hcomp]

/-- Membership `MemLp f 2 (transportWeightedMeasure ρ s)` is equivalent to
`MemLp (fun x ↦ transportWeight ρ s x • f x) 2 (transportHaarMeasure ρ)`. -/
theorem memLp_two_transportWeightedMeasure_iff_haar (ρ : TransportOrderIso) (s : ℝ) {f : ℝ → F} :
    MemLp f 2 (transportWeightedMeasure ρ s) ↔
      MemLp (fun x : ℝ ↦ transportWeight ρ s x • f x) 2 (transportHaarMeasure ρ) := by
  rw [memLp_iff, memLp_iff, eLpNorm_two_transportWeightedMeasure_eq_haar]

/-- Membership `MemLp f 2 (transportWeightedMeasure ρ s)` is equivalent to
`MemLp (transportWeightedPullback ρ s f) 2 (volume : Measure ℝ)`. -/
theorem memLp_two_transportWeightedMeasure_iff_pullback (ρ : TransportOrderIso) (s : ℝ)
    {f : ℝ → F} :
    MemLp f 2 (transportWeightedMeasure ρ s) ↔
      MemLp (transportWeightedPullback ρ s f) 2 (volume : Measure ℝ) := by
  rw [memLp_iff, memLp_iff, eLpNorm_two_transportWeightedMeasure_eq_pullback]

/-- Identification of the squared `L²(transportWeightedMeasure ρ s)` integral with the pullback on
`ℝ` and the Lebesgue integral on `(0, ∞)`. -/
theorem integral_norm_sq_transportWeightedMeasure (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    (∫ x : ℝ, ‖f x‖ ^ 2 ∂transportWeightedMeasure ρ s) =
      ∫ t : ℝ, ‖transportWeightedPullback ρ s f t‖ ^ 2 := by
  rw [integral_transportWeighted_eq_integral_toFun]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, norm_transportWeightedPullback, mul_pow, ← Real.exp_nat_mul]
  congr 1
  push_cast
  congr 1
  ring

end PullbackL2NormedSpace

section PullbackIsometries

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma ae_toFun_comp_indicator_invFun (ρ : TransportOrderIso) :
    ρ.toFun ∘ (Set.Ioi (0 : ℝ)).indicator ρ.invFun =ᵐ[transportHaarMeasure ρ] id := by
  refine (ae_transportHaarMeasure_iff ρ).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Function.comp_apply, Set.indicator_of_mem hx, ρ.right_inv hx, id_eq]

/-- Canonical $\mathbb{C}$-linear isometric equivalence
`Lp F 2 (transportWeightedMeasure ρ s) ≃ₗᵢ[ℂ] Lp F 2 (transportHaarMeasure ρ)` given by
multiplication by `transportWeight ρ s`. -/
noncomputable def transportWeightL2ₗᵢ (ρ : TransportOrderIso) (s : ℝ) :
    Lp F 2 (transportWeightedMeasure ρ s) ≃ₗᵢ[ℂ] Lp F 2 (transportHaarMeasure ρ) :=
  TauCeti.weightL2Isometry ℂ (transportHaarMeasure ρ)
    (fun x : ℝ ↦ Real.exp (2 * Real.pi * s * ρ.invFun x))
    (ae_of_all _ fun _ ↦ Real.exp_pos _)
    (aemeasurable_exp_mul_invFun_haar ρ _)

/-- Almost-everywhere evaluation of `transportWeightL2ₗᵢ F ρ s` under `transportHaarMeasure ρ`. -/
theorem coeFn_transportWeightL2ₗᵢ (ρ : TransportOrderIso) (s : ℝ)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    (transportWeightL2ₗᵢ F ρ s f : ℝ → F) =ᵐ[transportHaarMeasure ρ]
      fun x : ℝ ↦ transportWeight ρ s x • f x := by
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ (transportHaarMeasure ρ)
    (fun x : ℝ ↦ Real.exp (2 * Real.pi * s * ρ.invFun x))
    (ae_of_all _ fun _ ↦ Real.exp_pos _) (aemeasurable_exp_mul_invFun_haar ρ _) f] with x hx
  change (transportWeightL2ₗᵢ F ρ s f : ℝ → F) x = _ at hx
  rw [hx, Real.sqrt_eq_rpow, ← Real.exp_mul, transportWeight_def]
  congr 2
  ring

/-- Almost-everywhere evaluation of `(transportWeightL2ₗᵢ F ρ s).symm` under
`transportWeightedMeasure ρ s`. -/
theorem coeFn_transportWeightL2ₗᵢ_symm (ρ : TransportOrderIso) (s : ℝ)
    (g : Lp F 2 (transportHaarMeasure ρ)) :
    ((transportWeightL2ₗᵢ F ρ s).symm g : ℝ → F) =ᵐ[transportWeightedMeasure ρ s]
      fun x : ℝ ↦ Real.exp (-Real.pi * s * ρ.invFun x) • g x := by
  refine (ae_transportWeightedMeasure_iff_haar ρ s).2 ?_
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm ℂ (transportHaarMeasure ρ)
    (fun x : ℝ ↦ Real.exp (2 * Real.pi * s * ρ.invFun x))
    (ae_of_all _ fun _ ↦ Real.exp_pos _) (aemeasurable_exp_mul_invFun_haar ρ _) g] with x hx
  change ((transportWeightL2ₗᵢ F ρ s).symm g : ℝ → F) x = _ at hx
  rw [hx, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
  congr 2
  ring

/-- Canonical $\mathbb{C}$-linear isometric equivalence
`Lp F 2 (transportHaarMeasure ρ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ)` given by precomposition
with `ρ.toFun`. -/
noncomputable def transportPullbackL2ₗᵢ (ρ : TransportOrderIso) :
    Lp F 2 (transportHaarMeasure ρ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_toFun ρ)
    (measurePreserving_indicator_invFun ρ) (ae_toFun_comp_indicator_invFun ρ)

/-- Almost-everywhere evaluation of `transportPullbackL2ₗᵢ F ρ` on `ℝ`. -/
theorem coeFn_transportPullbackL2ₗᵢ (ρ : TransportOrderIso)
    (u : Lp F 2 (transportHaarMeasure ρ)) :
    (transportPullbackL2ₗᵢ F ρ u : ℝ → F) =ᵐ[volume] fun t : ℝ ↦ u (ρ.toFun t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_toFun ρ)
    (measurePreserving_indicator_invFun ρ) (ae_toFun_comp_indicator_invFun ρ) u

/-- Almost-everywhere evaluation of `(transportPullbackL2ₗᵢ F ρ).symm` under
`transportHaarMeasure ρ`. -/
theorem coeFn_transportPullbackL2ₗᵢ_symm (ρ : TransportOrderIso)
    (h : Lp F 2 (volume : Measure ℝ)) :
    ((transportPullbackL2ₗᵢ F ρ).symm h : ℝ → F) =ᵐ[transportHaarMeasure ρ]
      fun x : ℝ ↦ h (ρ.invFun x) := by
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (measurePreserving_toFun ρ)
    (measurePreserving_indicator_invFun ρ) (ae_toFun_comp_indicator_invFun ρ) h,
    (ae_transportHaarMeasure_iff ρ).2 (ae_restrict_mem measurableSet_Ioi)] with x hx hx0
  change ((transportPullbackL2ₗᵢ F ρ).symm h : ℝ → F) x = _ at hx
  rw [hx, Function.comp_apply, Set.indicator_of_mem hx0]

/-- Almost-everywhere evaluation of `(transportPullbackL2ₗᵢ F ρ).symm` on `(0, ∞)`. -/
theorem coeFn_transportPullbackL2ₗᵢ_symm_Ioi (ρ : TransportOrderIso)
    (h : Lp F 2 (volume : Measure ℝ)) :
    ((transportPullbackL2ₗᵢ F ρ).symm h : ℝ → F) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ ↦ h (ρ.invFun x) :=
  (ae_transportHaarMeasure_iff ρ).1 (coeFn_transportPullbackL2ₗᵢ_symm F ρ h)

/-- Composite $\mathbb{C}$-linear isometric equivalence
`Lp F 2 (transportWeightedMeasure ρ s) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ)` sending `f` to
$t \mapsto e^{\pi s t} f(\rho(t))$. -/
noncomputable def transportWeightedPullbackL2ₗᵢ (ρ : TransportOrderIso) (s : ℝ) :
    Lp F 2 (transportWeightedMeasure ρ s) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (transportWeightL2ₗᵢ F ρ s).trans (transportPullbackL2ₗᵢ F ρ)

/-- Almost-everywhere evaluation of `transportWeightedPullbackL2ₗᵢ F ρ s` on `ℝ`. -/
theorem coeFn_transportWeightedPullbackL2ₗᵢ (ρ : TransportOrderIso) (s : ℝ)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    (transportWeightedPullbackL2ₗᵢ F ρ s f : ℝ → F) =ᵐ[volume]
      transportWeightedPullback ρ s f := by
  have hcomp := (measurePreserving_toFun ρ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_transportWeightL2ₗᵢ F ρ s f)
  filter_upwards [coeFn_transportPullbackL2ₗᵢ F ρ (transportWeightL2ₗᵢ F ρ s f), hcomp]
    with t ht₁ ht₂
  dsimp only [Function.comp_apply] at ht₂
  rw [transportWeightedPullbackL2ₗᵢ, LinearIsometryEquiv.trans_apply, ht₁, ht₂,
    transportWeight_def, ρ.left_inv, transportWeightedPullback_apply]

/-- Almost-everywhere evaluation of `(transportWeightedPullbackL2ₗᵢ F ρ s).symm` under
`transportWeightedMeasure ρ s`. -/
theorem coeFn_transportWeightedPullbackL2ₗᵢ_symm (ρ : TransportOrderIso) (s : ℝ)
    (g : Lp F 2 (volume : Measure ℝ)) :
    ((transportWeightedPullbackL2ₗᵢ F ρ s).symm g : ℝ → F) =ᵐ[transportWeightedMeasure ρ s]
      fun x : ℝ ↦ Real.exp (-Real.pi * s * ρ.invFun x) • g (ρ.invFun x) := by
  have h1 := coeFn_transportWeightL2ₗᵢ_symm F ρ s ((transportPullbackL2ₗᵢ F ρ).symm g)
  have h2 := (ae_transportWeightedMeasure_iff_haar ρ s).2
    (coeFn_transportPullbackL2ₗᵢ_symm F ρ g)
  filter_upwards [h1, h2] with x hx₁ hx₂
  rw [transportWeightedPullbackL2ₗᵢ, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, hx₁, hx₂]

/-- Action of `transportWeightedPullbackL2ₗᵢ F ρ s` on the `Lp` equivalence class of `f`. -/
@[simp]
theorem transportWeightedPullbackL2ₗᵢ_toLp {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf : MemLp f 2 (transportWeightedMeasure ρ s)) :
    transportWeightedPullbackL2ₗᵢ F ρ s (hf.toLp f) =
      ((memLp_two_transportWeightedMeasure_iff_pullback ρ s).1 hf).toLp
        (transportWeightedPullback ρ s f) := by
  refine Lp.ext ((coeFn_transportWeightedPullbackL2ₗᵢ F ρ s (hf.toLp f)).trans ?_)
  have hf_haar : hf.toLp f =ᵐ[transportHaarMeasure ρ] f :=
    (ae_transportWeightedMeasure_iff_haar ρ s).1 hf.coeFn_toLp
  have hcomp := (measurePreserving_toFun ρ).quasiMeasurePreserving.ae_eq_comp hf_haar
  filter_upwards [hcomp,
    ((memLp_two_transportWeightedMeasure_iff_pullback ρ s).1 hf).coeFn_toLp] with t ht₁ ht₂
  dsimp only [Function.comp_apply] at ht₁
  rw [ht₂, transportWeightedPullback_apply, transportWeightedPullback_apply, ht₁]

end PullbackIsometries

/-! ### Integral and unitary transport Fourier transforms -/

section IntegralFourier

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Unweighted transport Fourier transform
$\mathcal{F}_\rho f(\xi) = \int_0^\infty f(x)\,e^{-2\pi i \xi \rho^{-1}(x)}\,d\mu_\rho(x)$. -/
noncomputable def transportBaseFourier (ρ : TransportOrderIso) (f : ℝ → F) (ξ : ℝ) : F :=
  ∫ x : ℝ, Real.fourierChar (-⟪ρ.invFun x, ξ⟫_ℝ) • f x ∂transportHaarMeasure ρ

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportBaseFourier`. -/
theorem transportBaseFourier_def (ρ : TransportOrderIso) (f : ℝ → F) (ξ : ℝ) :
    transportBaseFourier ρ f ξ =
      ∫ x : ℝ, Real.fourierChar (-⟪ρ.invFun x, ξ⟫_ℝ) • f x ∂transportHaarMeasure ρ :=
  by rfl

/-- Reduction of `transportBaseFourier` to the standard Euclidean Fourier integral on `ℝ`. -/
theorem transportBaseFourier_eq_fourier_pullback (ρ : TransportOrderIso) (f : ℝ → F) (ξ : ℝ) :
    transportBaseFourier ρ f ξ = 𝓕 (fun t : ℝ ↦ f (ρ.toFun t)) ξ := by
  rw [transportBaseFourier_def, integral_transportHaar_eq_integral_toFun, Real.fourier_eq]
  simp_rw [ρ.left_inv]

/-- Explicit integral formula on `(0, ∞)` for `transportBaseFourier`. -/
theorem transportBaseFourier_eq_integral_Ioi (ρ : TransportOrderIso) (f : ℝ → F) (ξ : ℝ) :
    transportBaseFourier ρ f ξ =
      ∫ x : ℝ in Set.Ioi 0,
        (Complex.exp (-2 * (ξ : ℂ) * I * Real.pi * (ρ.invFun x : ℂ)) *
          ((deriv ρ.invFun x : ℝ) : ℂ)) • f x := by
  have hfun : (fun t : ℝ ↦ Real.fourierChar (-⟪t, ξ⟫_ℝ) • f (ρ.toFun t)) =
      fun t : ℝ ↦ Complex.exp (-2 * (ξ : ℂ) * I * Real.pi * (ρ.invFun (ρ.toFun t) : ℂ)) •
        f (ρ.toFun t) := by
    ext t
    change (Real.fourierChar (-⟪t, ξ⟫_ℝ) : ℂ) • f (ρ.toFun t) = _
    congr 1
    rw [Real.fourierChar_apply, Real.inner_apply, ρ.left_inv]
    congr 1
    push_cast
    ring
  rw [transportBaseFourier_eq_fourier_pullback, Real.fourier_eq, hfun,
    ← integral_Ioi_deriv_invFun_smul_eq ρ
      (fun x : ℝ ↦ Complex.exp (-2 * (ξ : ℂ) * I * Real.pi * (ρ.invFun x : ℂ)) • f x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← Complex.coe_smul, smul_smul, mul_comm]

/-- Zero function has zero `transportBaseFourier`. -/
@[simp]
theorem transportBaseFourier_zero (ρ : TransportOrderIso) :
    transportBaseFourier ρ (0 : ℝ → F) = 0 := by
  ext ξ; simp [transportBaseFourier_def]

/-- Scalar homogeneity of `transportBaseFourier`. -/
@[simp]
theorem transportBaseFourier_const_smul (ρ : TransportOrderIso) (c : ℂ) (f : ℝ → F) :
    transportBaseFourier ρ (c • f) = c • transportBaseFourier ρ f := by
  ext ξ
  rw [Pi.smul_apply, transportBaseFourier_eq_fourier_pullback,
    transportBaseFourier_eq_fourier_pullback, show (fun t : ℝ ↦ (c • f) (ρ.toFun t)) =
      c • fun t ↦ f (ρ.toFun t) by rfl, Real.fourier_const_smul, Pi.smul_apply]

/-- Negation commutes with `transportBaseFourier`. -/
@[simp]
theorem transportBaseFourier_neg (ρ : TransportOrderIso) (f : ℝ → F) :
    transportBaseFourier ρ (-f) = -transportBaseFourier ρ f := by
  simpa only [neg_one_smul] using transportBaseFourier_const_smul ρ (-1) f

/-- Weighted transport Fourier transform $\mathcal{F}_{\rho, s} = \mathcal{F}_\rho \circ T_s$
sending `f` to $\xi \mapsto \int_0^\infty f(x) e^{(-2\xi i + s)\pi \rho^{-1}(x)}\,d\mu_\rho(x)$. -/
noncomputable def transportFourier (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (ξ : ℝ) : F :=
  transportBaseFourier ρ (fun x : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun x) • f x) ξ

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportFourier`. -/
theorem transportFourier_def (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (ξ : ℝ) :
    transportFourier ρ s f ξ =
      transportBaseFourier ρ (fun x : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun x) • f x) ξ :=
  by rfl

/-- At `s = 0`, `transportFourier ρ 0` reduces to `transportBaseFourier ρ`. -/
@[simp]
theorem transportFourier_zero_order (ρ : TransportOrderIso) (f : ℝ → F) :
    transportFourier ρ 0 f = transportBaseFourier ρ f := by
  ext ξ
  simp [transportFourier_def]

/-- Reduction of `transportFourier ρ s` to the Euclidean Fourier transform of
`transportWeightedPullback ρ s f`. -/
theorem transportFourier_eq_fourier_pullback (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F)
    (ξ : ℝ) :
    transportFourier ρ s f ξ = 𝓕 (transportWeightedPullback ρ s f) ξ := by
  rw [transportFourier_def, transportBaseFourier_eq_fourier_pullback]
  simp_rw [ρ.left_inv]
  rfl

/-- Explicit integral over `(0, ∞)` for `transportFourier ρ s f ξ`. -/
theorem transportFourier_eq_integral_Ioi (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (ξ : ℝ) :
    transportFourier ρ s f ξ =
      ∫ x : ℝ in Set.Ioi 0,
        (Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) *
          ((deriv ρ.invFun x : ℝ) : ℂ)) • f x := by
  rw [transportFourier_def, transportBaseFourier_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_exp]
  congr 1
  calc
    Complex.exp (-2 * (ξ : ℂ) * I * Real.pi * (ρ.invFun x : ℂ)) * ((deriv ρ.invFun x : ℝ) : ℂ) *
        Complex.exp ((Real.pi * s * ρ.invFun x : ℝ) : ℂ)
      = (Complex.exp (-2 * (ξ : ℂ) * I * Real.pi * (ρ.invFun x : ℂ)) *
          Complex.exp ((Real.pi * s * ρ.invFun x : ℝ) : ℂ)) * ((deriv ρ.invFun x : ℝ) : ℂ) := by
          ring
    _ = Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) *
          ((deriv ρ.invFun x : ℝ) : ℂ) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Zero function has zero `transportFourier`. -/
@[simp]
theorem transportFourier_zero (ρ : TransportOrderIso) (s : ℝ) :
    transportFourier ρ s (0 : ℝ → F) = 0 := by
  ext ξ
  simp [transportFourier_eq_fourier_pullback, Real.fourier_eq]

/-- Scalar homogeneity of `transportFourier`. -/
@[simp]
theorem transportFourier_const_smul (ρ : TransportOrderIso) (s : ℝ) (c : ℂ) (f : ℝ → F) :
    transportFourier ρ s (c • f) = c • transportFourier ρ s f := by
  ext ξ
  rw [Pi.smul_apply, transportFourier_eq_fourier_pullback,
    transportWeightedPullback_smul, Real.fourier_const_smul, Pi.smul_apply,
    ← transportFourier_eq_fourier_pullback]

/-- Negation commutes with `transportFourier`. -/
@[simp]
theorem transportFourier_neg (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    transportFourier ρ s (-f) = -transportFourier ρ s f := by
  simpa only [neg_one_smul] using transportFourier_const_smul ρ s (-1) f

/-- Additivity of `transportFourier` under pullback integrability. -/
theorem transportFourier_add {ρ : TransportOrderIso} {s : ℝ} {f g : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume)
    (hg : Integrable (transportWeightedPullback ρ s g) volume) :
    transportFourier ρ s (f + g) = transportFourier ρ s f + transportFourier ρ s g := by
  ext ξ
  rw [Pi.add_apply, transportFourier_eq_fourier_pullback, transportWeightedPullback_add,
    hf.fourier_add hg, Pi.add_apply, transportFourier_eq_fourier_pullback,
    transportFourier_eq_fourier_pullback]

/-- Subtraction formula for `transportFourier` under pullback integrability. -/
theorem transportFourier_sub {ρ : TransportOrderIso} {s : ℝ} {f g : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume)
    (hg : Integrable (transportWeightedPullback ρ s g) volume) :
    transportFourier ρ s (f - g) = transportFourier ρ s f - transportFourier ρ s g := by
  ext ξ
  rw [Pi.sub_apply, transportFourier_eq_fourier_pullback, transportWeightedPullback_sub,
    hf.fourier_sub hg, Pi.sub_apply, transportFourier_eq_fourier_pullback,
    transportFourier_eq_fourier_pullback]

/-- Continuity of `transportFourier ρ s f` when `transportWeightedPullback ρ s f` is integrable. -/
theorem continuous_transportFourier {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume) :
    Continuous (transportFourier ρ s f) := by
  have hfun : transportFourier ρ s f = 𝓕 (transportWeightedPullback ρ s f) :=
    funext (transportFourier_eq_fourier_pullback ρ s f)
  rw [hfun]
  exact hf.continuous_fourier

/-- Uniform norm bound `‖transportFourier ρ s f ξ‖ ≤ ∫ t, ‖transportWeightedPullback ρ s f t‖`. -/
theorem norm_transportFourier_le (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) (ξ : ℝ) :
    ‖transportFourier ρ s f ξ‖ ≤ ∫ t : ℝ, ‖transportWeightedPullback ρ s f t‖ := by
  rw [transportFourier_eq_fourier_pullback]
  exact Real.norm_fourier_le_integral_norm _ _

/-- Riemann--Lebesgue decay of `transportFourier ρ s f` along `cocompact ℝ`. -/
theorem tendsto_transportFourier_cocompact (ρ : TransportOrderIso) (s : ℝ) (f : ℝ → F) :
    Tendsto (transportFourier ρ s f) (cocompact ℝ) (𝓝 0) := by
  have hfun : transportFourier ρ s f = 𝓕 (transportWeightedPullback ρ s f) :=
    funext (transportFourier_eq_fourier_pullback ρ s f)
  rw [hfun]
  exact Real.zero_at_infty_fourier _

/-- Inverse transport Fourier integral
`x ↦ e^{-π s ρ⁻¹(x)} ∫ ξ, e^{2π i ξ ρ⁻¹(x)} g(ξ) dξ`. -/
noncomputable def transportFourierInv (ρ : TransportOrderIso) (s : ℝ) (g : ℝ → F) (x : ℝ) : F :=
  Real.exp (-Real.pi * s * ρ.invFun x) • (𝓕⁻ g) (ρ.invFun x)

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportFourierInv`. -/
theorem transportFourierInv_def (ρ : TransportOrderIso) (s : ℝ) (g : ℝ → F) (x : ℝ) :
    transportFourierInv ρ s g x = Real.exp (-Real.pi * s * ρ.invFun x) • (𝓕⁻ g) (ρ.invFun x) :=
  by rfl

/-- Integral representation of `transportFourierInv ρ s g x`. -/
theorem transportFourierInv_eq_integral (ρ : TransportOrderIso) (s : ℝ) (g : ℝ → F) (x : ℝ) :
    transportFourierInv ρ s g x =
      ∫ ξ : ℝ,
        Complex.exp ((2 * (ξ : ℂ) * I - (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) • g ξ := by
  rw [transportFourierInv_def, Real.fourierInv_eq]
  calc
    Real.exp (-Real.pi * s * ρ.invFun x) •
        ∫ ξ : ℝ, Real.fourierChar ⟪ξ, ρ.invFun x⟫_ℝ • g ξ
      = ∫ ξ : ℝ,
          Real.exp (-Real.pi * s * ρ.invFun x) • (Real.fourierChar ⟪ξ, ρ.invFun x⟫_ℝ • g ξ) := by
        simpa only [← Complex.coe_smul] using
          (integral_smul (Real.exp (-Real.pi * s * ρ.invFun x) : ℂ)
            (fun ξ : ℝ ↦ Real.fourierChar ⟪ξ, ρ.invFun x⟫_ℝ • g ξ)).symm
    _ = ∫ ξ : ℝ,
          Complex.exp ((2 * (ξ : ℂ) * I - (s : ℂ)) * Real.pi * (ρ.invFun x : ℂ)) • g ξ := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      change Real.exp (-Real.pi * s * ρ.invFun x) •
          ((Real.fourierChar ⟪ξ, ρ.invFun x⟫_ℝ : ℂ) • g ξ) = _
      rw [← Complex.coe_smul, smul_smul, Real.fourierChar_apply, Real.inner_apply,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring

end IntegralFourier

section UnitaryPlancherelAndInversion

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Unitary transport Plancherel isometry**
$\mathcal{F}_{\rho, s} : L^2_{\rho, s} \xrightarrow{\sim} L^2(\mathbb{R})$. -/
noncomputable def transportFourierₗᵢ (ρ : TransportOrderIso) (s : ℝ) :
    Lp F 2 (transportWeightedMeasure ρ s) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (transportWeightedPullbackL2ₗᵢ F ρ s).trans (Lp.fourierTransformₗᵢ ℝ F)

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportFourierₗᵢ`. -/
theorem transportFourierₗᵢ_def (ρ : TransportOrderIso) (s : ℝ) :
    transportFourierₗᵢ F ρ s =
      (transportWeightedPullbackL2ₗᵢ F ρ s).trans (Lp.fourierTransformₗᵢ ℝ F) :=
  by rfl

/-- `transportFourierₗᵢ F ρ s` preserves $L^2$ norms. -/
theorem norm_transportFourierₗᵢ (ρ : TransportOrderIso) (s : ℝ)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    ‖transportFourierₗᵢ F ρ s f‖ = ‖f‖ :=
  (transportFourierₗᵢ F ρ s).norm_map f

/-- `transportFourierₗᵢ F ρ s` preserves $L^2$ inner products. -/
theorem inner_transportFourierₗᵢ (ρ : TransportOrderIso) (s : ℝ)
    (f g : Lp F 2 (transportWeightedMeasure ρ s)) :
    ⟪transportFourierₗᵢ F ρ s f, transportFourierₗᵢ F ρ s g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (transportFourierₗᵢ F ρ s).inner_map_map f g

variable {F}

omit [CompleteSpace F] in
private lemma lp_two_norm_sq_eq_integral {μ : Measure ℝ} (h : Lp F 2 μ) :
    ‖h‖ ^ 2 = ∫ x : ℝ, ‖h x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner h h)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (h x)

/-- On $L^1 \cap L^2$, `transportFourierₗᵢ F ρ s (hf₂.toLp f)` agrees Lebesgue-almost everywhere
on `ℝ` with the integral `transportFourier ρ s f`. -/
theorem coeFn_transportFourierₗᵢ_toLp {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf₁ : Integrable (transportWeightedPullback ρ s f) volume)
    (hf₂ : MemLp f 2 (transportWeightedMeasure ρ s)) :
    (transportFourierₗᵢ F ρ s (hf₂.toLp f) : ℝ → F) =ᵐ[volume] transportFourier ρ s f := by
  have hg₂ := (memLp_two_transportWeightedMeasure_iff_pullback ρ s).1 hf₂
  rw [transportFourierₗᵢ_def, LinearIsometryEquiv.trans_apply, transportWeightedPullbackL2ₗᵢ_toLp]
  filter_upwards [hf₁.coeFn_fourier_toLp hg₂] with ξ hξ
  change (Lp.fourierTransformₗᵢ ℝ F (hg₂.toLp (transportWeightedPullback ρ s f)) : ℝ → F) ξ =
    _ at hξ
  rw [hξ, transportFourier_eq_fourier_pullback]

/-- On $L^1 \cap L^2$, `(transportFourierₗᵢ F ρ s).symm (hg₂.toLp g)` agrees
`transportWeightedMeasure ρ s`-almost everywhere with `transportFourierInv ρ s g`. -/
theorem coeFn_transportFourierₗᵢ_symm_toLp {ρ : TransportOrderIso} {s : ℝ} {g : ℝ → F}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ((transportFourierₗᵢ F ρ s).symm (hg₂.toLp g) : ℝ → F) =ᵐ[transportWeightedMeasure ρ s]
      transportFourierInv ρ s g := by
  let u : Lp F 2 (volume : Measure ℝ) := 𝓕⁻ (hg₂.toLp g)
  have hu : (u : ℝ → F) =ᵐ[volume] 𝓕⁻ g := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq u
      hg₁.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply (hg₂.toLp g) hg₁ hg₂.coeFn_toLp φ
  have hsymm : (transportFourierₗᵢ F ρ s).symm (hg₂.toLp g) =
      (transportWeightedPullbackL2ₗᵢ F ρ s).symm u := by
    rw [transportFourierₗᵢ_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
    rfl
  rw [hsymm]
  have hcomp := (ae_transportWeightedMeasure_iff_haar ρ s).2
    ((measurePreserving_indicator_invFun ρ).quasiMeasurePreserving.ae_eq_comp hu)
  filter_upwards [coeFn_transportWeightedPullbackL2ₗᵢ_symm F ρ s u, hcomp,
    (ae_transportWeightedMeasure_iff ρ s).2 (ae_restrict_mem measurableSet_Ioi)]
    with x hx₁ hx₂ hx0
  dsimp only [Function.comp_apply] at hx₂
  rw [Set.indicator_of_mem hx0] at hx₂
  rw [hx₁, hx₂, transportFourierInv_def]

/-- **Almost-everywhere transport Fourier inversion on $L^1$**: if `transportWeightedPullback ρ s f`
and `transportFourier ρ s f` are both integrable on `ℝ`, then
`transportFourierInv ρ s (transportFourier ρ s f)` equals `f` almost everywhere with respect to
`transportWeightedMeasure ρ s` (and hence on `(0, ∞)`). -/
theorem transportFourierInv_transportFourier_ae_eq {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume)
    (hFf : Integrable (transportFourier ρ s f) volume) :
    transportFourierInv ρ s (transportFourier ρ s f) =ᵐ[transportWeightedMeasure ρ s] f := by
  let g : ℝ → F := transportWeightedPullback ρ s f
  have hFg : Integrable (𝓕 g) volume := by
    simpa only [funext (transportFourier_eq_fourier_pullback ρ s f)] using hFf
  let u : Lp F 1 volume := (memLp_one_iff_integrable.2 hf).toLp g
  let v : Lp F 1 volume := (memLp_one_iff_integrable.2 hFg).toLp (𝓕 g)
  have hu : (u : ℝ → F) =ᵐ[volume] g := (memLp_one_iff_integrable.2 hf).coeFn_toLp
  have hv : (v : ℝ → F) =ᵐ[volume] 𝓕 g := (memLp_one_iff_integrable.2 hFg).coeFn_toLp
  have hFuv : 𝓕 (u : 𝓢'(ℝ, F)) = (v : 𝓢'(ℝ, F)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hf hu φ, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hv.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hae_v : 𝓕⁻ (v : ℝ → F) = 𝓕⁻ (𝓕 g) := by
    ext t
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hv.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hae_g : g =ᵐ[volume] 𝓕⁻ (𝓕 g) :=
    hu.symm.trans ((Lp.ae_eq_fourierInv_of_fourier_eq hFuv).trans (ae_of_all _ (congrFun hae_v)))
  have hcomp := (ae_transportWeightedMeasure_iff_haar ρ s).2
    ((measurePreserving_indicator_invFun ρ).quasiMeasurePreserving.ae_eq_comp hae_g)
  filter_upwards [hcomp,
    (ae_transportWeightedMeasure_iff ρ s).2 (ae_restrict_mem measurableSet_Ioi)] with x hx hx0
  have hxpos : (0 : ℝ) < x := hx0
  dsimp only [Function.comp_apply] at hx
  rw [Set.indicator_of_mem hx0] at hx
  have hFf_eq : transportFourier ρ s f = 𝓕 g := funext (transportFourier_eq_fourier_pullback ρ s f)
  rw [transportFourierInv_def, hFf_eq, ← hx]
  dsimp only [g]
  rw [transportWeightedPullback_apply, ρ.right_inv hxpos, smul_smul, ← Real.exp_add,
    show -Real.pi * s * ρ.invFun x + Real.pi * s * ρ.invFun x = 0 by ring, Real.exp_zero,
    one_smul]

/-- **Continuous transport Fourier inversion on `(0, ∞)`**: if `f` is continuous on `(0, ∞)` and
both `transportWeightedPullback ρ s f` and `transportFourier ρ s f` are integrable on `ℝ`, then
`transportFourierInv ρ s (transportFourier ρ s f) x = f x` for every `x > 0`. -/
theorem transportFourierInv_transportFourier_eq_on_Ioi {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hfcont : ContinuousOn f (Set.Ioi 0))
    (hf : Integrable (transportWeightedPullback ρ s f) volume)
    (hFf : Integrable (transportFourier ρ s f) volume) :
    EqOn (transportFourierInv ρ s (transportFourier ρ s f)) f (Set.Ioi 0) := by
  have hcont_inv : ContinuousOn (transportFourierInv ρ s (transportFourier ρ s f)) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.exp (-Real.pi * s * ρ.invFun x)) (Set.Ioi 0) :=
      Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ρ.continuousOn_invFun)
        (mapsTo_univ _ _)
    have h2 : ContinuousOn (fun x : ℝ ↦ 𝓕⁻ (transportFourier ρ s f) (ρ.invFun x)) (Set.Ioi 0) :=
      hFf.continuous_fourierInv.continuousOn.comp ρ.continuousOn_invFun (mapsTo_univ _ _)
    exact h1.smul h2
  have hae_Ioi : transportFourierInv ρ s (transportFourier ρ s f) =ᵐ[volume.restrict (Set.Ioi 0)]
      f :=
    (ae_transportWeightedMeasure_iff ρ s).1 (transportFourierInv_transportFourier_ae_eq hf hFf)
  exact Measure.eqOn_of_ae_eq hae_Ioi hcont_inv hfcont
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)

/-- **Injectivity on $L^1$**: if two integrable-pullback functions have identical transport Fourier
transforms, they agree almost everywhere on `(0, ∞)`. -/
theorem ae_eq_of_transportFourier_eq {ρ : TransportOrderIso} {s : ℝ} {f g : ℝ → F}
    (hf : Integrable (transportWeightedPullback ρ s f) volume)
    (hg : Integrable (transportWeightedPullback ρ s g) volume)
    (heq : transportFourier ρ s f = transportFourier ρ s g) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] g := by
  have hdiff : Integrable (transportWeightedPullback ρ s (f - g)) volume := by
    rw [transportWeightedPullback_sub]
    exact hf.sub hg
  have hF0 : transportFourier ρ s (f - g) = 0 := by
    rw [transportFourier_sub hf hg, heq, sub_self]
  have hae := (ae_transportWeightedMeasure_iff ρ s).1
    (transportFourierInv_transportFourier_ae_eq hdiff (by rw [hF0]; exact integrable_zero ℝ F _))
  filter_upwards [hae] with x hx
  have hinv0 : transportFourierInv ρ s (0 : ℝ → F) x = 0 := by
    simp [transportFourierInv_def, Real.fourierInv_eq]
  rw [hF0, hinv0] at hx
  exact sub_eq_zero.1 hx.symm

/-- **Plancherel's theorem on $L^1 \cap L^2$** for `transportFourier`: `transportFourier ρ s f` lies
in `L²(ℝ)` and has `L²` norm equal to the `L²(transportWeightedMeasure ρ s)` norm of `f`. -/
theorem transportFourier_plancherel_norm_sq {ρ : TransportOrderIso} {s : ℝ} {f : ℝ → F}
    (hf₁ : Integrable (transportWeightedPullback ρ s f) volume)
    (hf₂ : MemLp f 2 (transportWeightedMeasure ρ s)) :
    (∫ ξ : ℝ, ‖transportFourier ρ s f ξ‖ ^ 2) =
      ∫ x : ℝ, ‖f x‖ ^ 2 ∂transportWeightedMeasure ρ s := by
  have hnorm_lp : ‖transportFourierₗᵢ F ρ s (hf₂.toLp f)‖ ^ 2 = ‖hf₂.toLp f‖ ^ 2 := by
    rw [norm_transportFourierₗᵢ]
  have h1 : ‖transportFourierₗᵢ F ρ s (hf₂.toLp f)‖ ^ 2 =
      ∫ ξ : ℝ, ‖transportFourier ρ s f ξ‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_integral]
    exact integral_congr_ae ((coeFn_transportFourierₗᵢ_toLp hf₁ hf₂).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  have h2 : ‖hf₂.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 ∂transportWeightedMeasure ρ s := by
    rw [lp_two_norm_sq_eq_integral]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← h1, hnorm_lp, h2]

end UnitaryPlancherelAndInversion

/-! ### Transport Fourier transform of Borel measures -/

section MeasureFourier

/-- Kernel weight $z \mapsto e^{\pi s \rho^{-1}(z)} (\rho^{-1})'(z)$ appearing in Condition
`\eqref{conditionker}` and in $\mathcal{F}_{\rho, s}(P)$. -/
noncomputable def transportKernelWeight (ρ : TransportOrderIso) (s z : ℝ) : ℝ :=
  Real.exp (Real.pi * s * ρ.invFun z) * deriv ρ.invFun z

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportKernelWeight`. -/
theorem transportKernelWeight_def (ρ : TransportOrderIso) (s z : ℝ) :
    transportKernelWeight ρ s z = Real.exp (Real.pi * s * ρ.invFun z) * deriv ρ.invFun z :=
  by rfl

/-- Positivity of `transportKernelWeight ρ s z` for every `z > 0`. -/
theorem transportKernelWeight_pos (ρ : TransportOrderIso) (s : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < transportKernelWeight ρ s z :=
  mul_pos (Real.exp_pos _) (ρ.deriv_invFun_pos hz)

/-- Nonnegativity of `transportKernelWeight ρ s z` for every `z > 0`. -/
theorem transportKernelWeight_nonneg (ρ : TransportOrderIso) (s : ℝ) {z : ℝ} (hz : 0 < z) :
    0 ≤ transportKernelWeight ρ s z :=
  (transportKernelWeight_pos ρ s hz).le

/-- Transport Fourier transform of a Borel measure `P` on `(0, ∞)`:
$\mathcal{F}_{\rho, s}(P)(\xi) = \int_0^\infty e^{(-2\xi i + s)\pi \rho^{-1}(z)}
(\rho^{-1})'(z)\,dP(z)$. -/
noncomputable def transportMeasureFourier (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (ξ : ℝ) : ℂ :=
  ∫ z : ℝ in Set.Ioi 0,
    Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
      ((deriv ρ.invFun z : ℝ) : ℂ) ∂P

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportMeasureFourier`. -/
theorem transportMeasureFourier_def (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) (ξ : ℝ) :
    transportMeasureFourier ρ s P ξ =
      ∫ z : ℝ in Set.Ioi 0,
        Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
          ((deriv ρ.invFun z : ℝ) : ℂ) ∂P :=
  by rfl

private lemma norm_transportMeasureFourier_integrand {ρ : TransportOrderIso} {s : ℝ} {ξ z : ℝ}
    (hz : 0 < z) :
    ‖Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
        ((deriv ρ.invFun z : ℝ) : ℂ)‖ = transportKernelWeight ρ s z := by
  have hre :
      ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)).re =
        Real.pi * s * ρ.invFun z := by
    simp [add_mul, mul_assoc]
    ring
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_of_nonneg
    (ρ.deriv_invFun_pos hz).le, transportKernelWeight_def]

/-- Under Condition `\eqref{conditionker}`, the integrand of `transportMeasureFourier ρ s P ξ`
is `P`-integrable on `(0, ∞)` for every `ξ : ℝ`. -/
theorem integrableOn_transportMeasureFourier_integrand {ρ : TransportOrderIso} {s : ℝ}
    {P : Measure ℝ} (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (ξ : ℝ) :
    IntegrableOn
      (fun z : ℝ ↦ Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
        ((deriv ρ.invFun z : ℝ) : ℂ))
      (Set.Ioi 0) P := by
  have hcont : ContinuousOn
      (fun z : ℝ ↦ Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
        ((deriv ρ.invFun z : ℝ) : ℂ))
      (Set.Ioi 0) :=
    (Complex.continuous_exp.continuousOn.comp
      ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        ρ.continuousOn_invFun (mapsTo_univ _ _))))
      (mapsTo_univ _ _)).mul
      (Complex.continuous_ofReal.continuousOn.comp ρ.continuousOn_deriv_invFun (mapsTo_univ _ _))
  refine hP.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [norm_transportMeasureFourier_integrand hz]

/-- Uniform `L^∞` bound
`‖transportMeasureFourier ρ s P ξ‖ ≤ ∫ z in Set.Ioi 0, transportKernelWeight ρ s z ∂P`. -/
theorem norm_transportMeasureFourier_le (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (ξ : ℝ) :
    ‖transportMeasureFourier ρ s P ξ‖ ≤ ∫ z : ℝ in Set.Ioi 0, transportKernelWeight ρ s z ∂P := by
  rw [transportMeasureFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
    fun z hz ↦ ?_)
  exact norm_transportMeasureFourier_integrand hz

/-- Under Condition `\eqref{conditionker}`, `transportMeasureFourier ρ s P` is continuous on `ℝ`. -/
theorem continuous_transportMeasureFourier {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    Continuous (transportMeasureFourier ρ s P) := by
  refine continuous_of_dominated
    (F := fun ξ z : ℝ ↦
      Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
        ((deriv ρ.invFun z : ℝ) : ℂ))
    (fun ξ ↦ (integrableOn_transportMeasureFourier_integrand hP ξ).aestronglyMeasurable)
    (fun ξ ↦ ?_) hP ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [norm_transportMeasureFourier_integrand hz]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
    fun_prop

/-- Under Condition `\eqref{conditionker}`, `transportMeasureFourier ρ s P` belongs to
`MemLp · ∞ volume`. -/
theorem memLp_top_transportMeasureFourier {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    MemLp (transportMeasureFourier ρ s P) ∞ volume :=
  memLp_top_of_bound (continuous_transportMeasureFourier hP).aestronglyMeasurable
    (∫ z : ℝ in Set.Ioi 0, transportKernelWeight ρ s z ∂P)
    (ae_of_all _ (norm_transportMeasureFourier_le ρ s P))

/-- Exact evaluation of `transportMeasureFourier` on a Dirac measure `Measure.dirac a` (`a > 0`). -/
@[simp]
theorem transportMeasureFourier_dirac (ρ : TransportOrderIso) (s : ℝ) {a : ℝ} (ha : 0 < a)
    (ξ : ℝ) :
    transportMeasureFourier ρ s (Measure.dirac a) ξ =
      Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun a : ℂ)) *
        ((deriv ρ.invFun a : ℝ) : ℂ) := by
  rw [transportMeasureFourier_def, restrict_dirac' measurableSet_Ioi]
  simp [ha]

end MeasureFourier

/-! ### Paley--Wiener spaces and Fourier multipliers -/

section PaleyWiener

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Closed subspace of `Lp F 2 (volume : Measure ℝ)` consisting of functions vanishing almost
everywhere outside a subset `U : Set ℝ`. -/
def fourierSupportSubmodule (U : Set ℝ) : ClosedSubmodule ℂ (Lp F 2 (volume : Measure ℝ)) where
  carrier := {g : Lp F 2 (volume : Measure ℝ) | ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → g ξ = 0}
  zero_mem' := by
    change ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → (0 : Lp F 2 (volume : Measure ℝ)) ξ = 0
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℝ)] with ξ hξ _
    exact hξ
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    change ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → (g₁ + g₂ : Lp F 2 (volume : Measure ℝ)) ξ = 0
    filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with ξ hadd h1 h2 hnot
    rw [hadd, Pi.add_apply, h1 hnot, h2 hnot, add_zero]
  smul_mem' c g hg := by
    change ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → (c • g : Lp F 2 (volume : Measure ℝ)) ξ = 0
    filter_upwards [Lp.coeFn_smul c g, hg] with ξ hsmul h hnot
    rw [hsmul, Pi.smul_apply, h hnot, smul_zero]
  isClosed' := by
    rw [← isSeqClosed_iff_isClosed]
    intro u g hu hlim
    change ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → (g : Lp F 2 (volume : Measure ℝ)) ξ = 0
    obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hzero : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ n : ℕ, ξ ∉ U → u (ns n) ξ = 0 :=
      ae_all_iff.2 fun n ↦ hu (ns n)
    filter_upwards [hae, hzero] with ξ hξlim hξzero hnot
    have hconst : (fun n : ℕ ↦ u (ns n) ξ) = fun _ ↦ (0 : F) :=
      funext fun n ↦ hξzero n hnot
    rw [hconst] at hξlim
    exact (tendsto_const_nhds_iff.1 hξlim).symm

variable {F}

/-- Membership characterization for `fourierSupportSubmodule F U`. -/
theorem mem_fourierSupportSubmodule_iff {U : Set ℝ} {g : Lp F 2 (volume : Measure ℝ)} :
    g ∈ fourierSupportSubmodule F U ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → g ξ = 0 :=
  Iff.rfl

end PaleyWiener

section PaleyWienerAndMultipliers

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Paley--Wiener subspace `PW_{ρ, s}(U)` of `Lp F 2 (transportWeightedMeasure ρ s)` consisting of
functions whose transport Fourier transform vanishes almost everywhere outside `U`. -/
noncomputable def transportPaleyWiener (ρ : TransportOrderIso) (s : ℝ) (U : Set ℝ) :
    ClosedSubmodule ℂ (Lp F 2 (transportWeightedMeasure ρ s)) :=
  (fourierSupportSubmodule F U).comap
    (transportFourierₗᵢ F ρ s).toLinearIsometry.toContinuousLinearMap

variable {F}

/-- Membership characterization for `transportPaleyWiener F ρ s U`. -/
@[grind =]
theorem mem_transportPaleyWiener_iff {ρ : TransportOrderIso} {s : ℝ} {U : Set ℝ}
    {f : Lp F 2 (transportWeightedMeasure ρ s)} :
    f ∈ transportPaleyWiener F ρ s U ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ U → (transportFourierₗᵢ F ρ s f : ℝ → F) ξ = 0 :=
  Iff.rfl

/-- Monotonicity of `transportPaleyWiener F ρ s U` with respect to `U`. -/
theorem transportPaleyWiener_mono {ρ : TransportOrderIso} {s : ℝ} {U V : Set ℝ} (hUV : U ⊆ V) :
    transportPaleyWiener F ρ s U ≤ transportPaleyWiener F ρ s V := by
  intro f hf
  rw [mem_transportPaleyWiener_iff] at hf ⊢
  filter_upwards [hf] with ξ hξ hnotV
  exact hξ (fun hU ↦ hnotV (hUV hU))

/-- When `U = Set.univ`, `transportPaleyWiener F ρ s Set.univ` is the whole space `⊤`. -/
@[simp]
theorem transportPaleyWiener_univ (ρ : TransportOrderIso) (s : ℝ) :
    transportPaleyWiener F ρ s Set.univ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_transportPaleyWiener_iff]
  exact ae_of_all _ fun ξ hnot ↦ absurd (Set.mem_univ ξ) hnot

variable (F)

/-- Bounded Fourier multiplier on `Lp F 2 (transportWeightedMeasure ρ s)` with symbol
`m : Lp ℂ ∞ volume`: $f \mapsto \mathcal{F}_{\rho, s}^{-1}(m \cdot \mathcal{F}_{\rho, s} f)$. -/
noncomputable def transportFourierMultiplierCLM (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp F 2 (transportWeightedMeasure ρ s) →L[ℂ] Lp F 2 (transportWeightedMeasure ρ s) :=
  (transportWeightedPullbackL2ₗᵢ F ρ s).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.fourierMultiplierCLM F m ∘L
      (transportWeightedPullbackL2ₗᵢ F ρ s).toLinearIsometry.toContinuousLinearMap

variable {F}

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportFourierMultiplierCLM`. -/
theorem transportFourierMultiplierCLM_def (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    transportFourierMultiplierCLM F ρ s m =
      (transportWeightedPullbackL2ₗᵢ F ρ s).symm.toLinearIsometry.toContinuousLinearMap ∘L
        Lp.fourierMultiplierCLM F m ∘L
          (transportWeightedPullbackL2ₗᵢ F ρ s).toLinearIsometry.toContinuousLinearMap :=
  by rfl

private lemma transportFourierMultiplierCLM_eq_conj_mul (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    transportFourierₗᵢ F ρ s (transportFourierMultiplierCLM F ρ s m f) =
      (m • (transportFourierₗᵢ F ρ s f : Lp F 2 (volume : Measure ℝ))) := by
  rw [transportFourierₗᵢ_def, LinearIsometryEquiv.trans_apply,
    transportFourierMultiplierCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  exact Lp.fourier_fourierMultiplierCLM m (transportWeightedPullbackL2ₗᵢ F ρ s f)

/-- On the transport Fourier side, `transportFourierMultiplierCLM` acts by pointwise scalar
multiplication by `m`. -/
@[simp]
theorem transportFourierₗᵢ_transportFourierMultiplierCLM (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    (transportFourierₗᵢ F ρ s (transportFourierMultiplierCLM F ρ s m f) : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦ m ξ • (transportFourierₗᵢ F ρ s f : ℝ → F) ξ := by
  rw [transportFourierMultiplierCLM_eq_conj_mul]
  exact Lp.coeFn_lpSMul (r := 2) m (transportFourierₗᵢ F ρ s f)

/-- Operator norm bound `‖transportFourierMultiplierCLM F ρ s m f‖ ≤ ‖m‖ * ‖f‖`. -/
theorem norm_transportFourierMultiplierCLM_apply_le (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    ‖transportFourierMultiplierCLM F ρ s m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_transportFourierₗᵢ F ρ s, transportFourierMultiplierCLM_eq_conj_mul,
    ← norm_transportFourierₗᵢ F ρ s f]
  exact Lp.norm_smul_le m (transportFourierₗᵢ F ρ s f)

/-- Operator norm bound `‖transportFourierMultiplierCLM F ρ s m‖ ≤ ‖m‖`. -/
theorem norm_transportFourierMultiplierCLM_le (ρ : TransportOrderIso) (s : ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    ‖transportFourierMultiplierCLM F ρ s m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m)
    (norm_transportFourierMultiplierCLM_apply_le ρ s m)

/-- Constant symbols give scalar multiples of the identity operator. -/
theorem transportFourierMultiplierCLM_of_ae_eq_const {ρ : TransportOrderIso} {s : ℝ}
    {m : Lp ℂ ∞ (volume : Measure ℝ)} {c : ℂ} (hm : m =ᵐ[volume] fun _ ↦ c) :
    transportFourierMultiplierCLM F ρ s m =
      c • ContinuousLinearMap.id ℂ (Lp F 2 (transportWeightedMeasure ρ s)) := by
  ext1 f
  apply (transportFourierₗᵢ F ρ s).injective
  rw [transportFourierMultiplierCLM_eq_conj_mul, smul_apply]
  change (m • transportFourierₗᵢ F ρ s f : Lp F 2 (volume : Measure ℝ)) =
    transportFourierₗᵢ F ρ s (c • f)
  rw [map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (transportFourierₗᵢ F ρ s f),
    Lp.coeFn_smul c (transportFourierₗᵢ F ρ s f), hm] with ξ h1 h2 h3
  simp [h1, h2, h3]

/-- Composition of transport Fourier multipliers multiplies their symbols. -/
theorem transportFourierMultiplierCLM_comp (ρ : TransportOrderIso) (s : ℝ)
    (m₁ m₂ : Lp ℂ ∞ (volume : Measure ℝ)) :
    transportFourierMultiplierCLM F ρ s m₁ ∘L transportFourierMultiplierCLM F ρ s m₂ =
      transportFourierMultiplierCLM F ρ s (m₁ • m₂ : Lp ℂ ∞ (volume : Measure ℝ)) := by
  ext1 f
  apply (transportFourierₗᵢ F ρ s).injective
  rw [ContinuousLinearMap.comp_apply, transportFourierMultiplierCLM_eq_conj_mul,
    transportFourierMultiplierCLM_eq_conj_mul, transportFourierMultiplierCLM_eq_conj_mul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m₁ (m₂ • transportFourierₗᵢ F ρ s f : Lp F 2 volume),
    Lp.coeFn_lpSMul (r := 2) m₂ (transportFourierₗᵢ F ρ s f),
    Lp.coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp ℂ ∞ volume) (transportFourierₗᵢ F ρ s f),
    Lp.coeFn_lpSMul (r := ∞) m₁ m₂] with ξ h1 h2 h3 h4
  simp [h1, h2, h3, h4, smul_smul]

/-- Every transport Fourier multiplier leaves every Paley--Wiener subspace
`transportPaleyWiener F ρ s U` invariant. -/
theorem transportFourierMultiplierCLM_mem_paleyWiener (ρ : TransportOrderIso) (s : ℝ)
    (U : Set ℝ) (m : Lp ℂ ∞ (volume : Measure ℝ))
    {f : Lp F 2 (transportWeightedMeasure ρ s)}
    (hf : f ∈ transportPaleyWiener F ρ s U) :
    transportFourierMultiplierCLM F ρ s m f ∈ transportPaleyWiener F ρ s U := by
  rw [mem_transportPaleyWiener_iff] at hf ⊢
  filter_upwards [transportFourierₗᵢ_transportFourierMultiplierCLM ρ s m f, hf] with ξ h1 h2 hnot
  rw [h1, h2 hnot, smul_zero]

variable (F)

/-- Restriction of `transportFourierMultiplierCLM F ρ s m` to the Paley--Wiener subspace
`transportPaleyWiener F ρ s U`. -/
noncomputable def transportFourierMultiplierPW (ρ : TransportOrderIso) (s : ℝ) (U : Set ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    transportPaleyWiener F ρ s U →L[ℂ] transportPaleyWiener F ρ s U :=
  ContinuousLinearMap.codRestrict
    ((transportFourierMultiplierCLM F ρ s m).comp
      (transportPaleyWiener F ρ s U).toSubmodule.subtypeL)
    (transportPaleyWiener F ρ s U).toSubmodule
    fun f ↦ transportFourierMultiplierCLM_mem_paleyWiener ρ s U m f.2

variable {F}

/-- Action of `transportFourierMultiplierPW` on a Paley--Wiener element. -/
@[simp]
theorem transportFourierMultiplierPW_apply (ρ : TransportOrderIso) (s : ℝ) (U : Set ℝ)
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (f : transportPaleyWiener F ρ s U) :
    ((transportFourierMultiplierPW F ρ s U m f : transportPaleyWiener F ρ s U) :
        Lp F 2 (transportWeightedMeasure ρ s)) =
      transportFourierMultiplierCLM F ρ s m (f : Lp F 2 (transportWeightedMeasure ρ s)) := by
  rw [transportFourierMultiplierPW]
  rfl

private lemma transportFourierMultiplierPW_comp_id {ρ : TransportOrderIso} {s : ℝ} {U : Set ℝ}
    {m₁ m₂ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hmul : ∀ f : transportPaleyWiener F ρ s U, ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → (m₁ ξ * m₂ ξ) • (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ =
        (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ)
    (f : transportPaleyWiener F ρ s U) :
    transportFourierMultiplierPW F ρ s U m₁ (transportFourierMultiplierPW F ρ s U m₂ f) = f := by
  apply Subtype.ext
  apply (transportFourierₗᵢ F ρ s).injective
  rw [transportFourierMultiplierPW_apply, transportFourierMultiplierPW_apply,
    ← ContinuousLinearMap.comp_apply, transportFourierMultiplierCLM_comp,
    transportFourierMultiplierCLM_eq_conj_mul]
  apply Lp.ext
  have hfU : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∉ U → (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ = 0 :=
    (mem_transportPaleyWiener_iff).1 f.2
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp ℂ ∞ volume)
      (transportFourierₗᵢ F ρ s f.1),
    Lp.coeFn_lpSMul (r := ∞) m₁ m₂, hmul f, hfU] with ξ hsmul hprod hmem hnot
  rw [hsmul, Pi.smul_apply', hprod, Pi.smul_apply']
  by_cases hU : ξ ∈ U
  · exact hmem hU
  · simp [hnot hU]

/-- **Bounded invertibility on Paley--Wiener spaces**: if the symbol `m : Lp ℂ ∞ volume` satisfies
`M ≤ ‖m ξ‖` for almost every `ξ ∈ U` with `0 < M`, then `transportFourierMultiplierPW F ρ s U m`
is a topological linear isomorphism (`ContinuousLinearEquiv`) of `transportPaleyWiener F ρ s U` onto
itself, with inverse norm bound `≤ M⁻¹`. -/
noncomputable def transportFourierMultiplierPWEquiv {ρ : TransportOrderIso} {s : ℝ} {U : Set ℝ}
    {m : Lp ℂ ∞ (volume : Measure ℝ)} {M : ℝ} (hM : 0 < M)
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∈ U → M ≤ ‖m ξ‖) :
    transportPaleyWiener F ρ s U ≃L[ℂ] transportPaleyWiener F ρ s U :=
  let mInvFun : ℝ → ℂ := fun ξ ↦ if M ≤ ‖m ξ‖ then (m ξ)⁻¹ else 0
  have hmInv_meas : AEStronglyMeasurable mInvFun volume := by
    have hset : MeasurableSet {ξ : ℝ | M ≤ ‖m ξ‖} :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable m).norm.measurable
    exact ((Lp.stronglyMeasurable m).measurable.inv.aestronglyMeasurable.indicator hset).congr
      (ae_of_all _ fun ξ ↦ by
        by_cases h : M ≤ ‖m ξ‖ <;> simp [mInvFun, Set.indicator, h])
  have hmInv_mem : MemLp mInvFun ∞ volume := by
    refine memLp_top_of_bound hmInv_meas M⁻¹ (ae_of_all _ fun ξ ↦ ?_)
    by_cases h : M ≤ ‖m ξ‖
    · simp only [mInvFun, h, ↓reduceIte, norm_inv]
      exact inv_anti₀ hM h
    · simp only [mInvFun, h, ↓reduceIte, norm_zero]
      exact inv_nonneg.2 hM.le
  let mInv : Lp ℂ ∞ volume := hmInv_mem.toLp mInvFun
  { toLinearMap := (transportFourierMultiplierPW F ρ s U m).toLinearMap
    invFun := transportFourierMultiplierPW F ρ s U mInv
    left_inv := transportFourierMultiplierPW_comp_id fun f ↦ by
      filter_upwards [hmInv_mem.coeFn_toLp, hm_lower] with ξ hcoe hlow hU
      have hle : M ≤ ‖m ξ‖ := hlow hU
      have hne : m ξ ≠ 0 := norm_pos_iff.1 (hM.trans_le hle)
      dsimp only [mInv]
      rw [hcoe]
      simp [mInvFun, hle, inv_mul_cancel₀ hne]
    right_inv := transportFourierMultiplierPW_comp_id fun f ↦ by
      filter_upwards [hmInv_mem.coeFn_toLp, hm_lower] with ξ hcoe hlow hU
      have hle : M ≤ ‖m ξ‖ := hlow hU
      have hne : m ξ ≠ 0 := norm_pos_iff.1 (hM.trans_le hle)
      dsimp only [mInv]
      rw [hcoe]
      simp [mInvFun, hle, mul_inv_cancel₀ hne]
    continuous_toFun := (transportFourierMultiplierPW F ρ s U m).continuous
    continuous_invFun := (transportFourierMultiplierPW F ρ s U mInv).continuous }

/-- Operator-norm bound on the inverse `(transportFourierMultiplierPWEquiv hM hm_lower).symm`. -/
theorem norm_transportFourierMultiplierPWEquiv_symm_apply_le {ρ : TransportOrderIso} {s : ℝ}
    {U : Set ℝ} {m : Lp ℂ ∞ (volume : Measure ℝ)} {M : ℝ} (hM : 0 < M)
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∈ U → M ≤ ‖m ξ‖)
    (f : transportPaleyWiener F ρ s U) :
    ‖((transportFourierMultiplierPWEquiv hM hm_lower).symm f :
        Lp F 2 (transportWeightedMeasure ρ s))‖ ≤
      M⁻¹ * ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ := by
  let g := (transportFourierMultiplierPWEquiv hM hm_lower).symm f
  have happly : transportFourierMultiplierPW F ρ s U m g = f :=
    (transportFourierMultiplierPWEquiv hM hm_lower).apply_symm_apply f
  have hnorm_sq : M ^ 2 * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 ≤
      ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 := by
    have hRHS : ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 =
        ∫ ξ : ℝ,
          ‖(transportFourierₗᵢ F ρ s
            (transportFourierMultiplierCLM F ρ s m g.1) : ℝ → F) ξ‖ ^ 2 := by
      rw [← transportFourierMultiplierPW_apply ρ s U m g, happly,
        ← norm_transportFourierₗᵢ F ρ s f.1, lp_two_norm_sq_eq_integral]
    have hgU : ∀ᵐ ξ ∂(volume : Measure ℝ),
        ξ ∉ U → (transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ = 0 :=
      (mem_transportPaleyWiener_iff).1 g.2
    rw [← norm_transportFourierₗᵢ F ρ s g.1, lp_two_norm_sq_eq_integral, ← integral_const_mul, hRHS]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) ?_ ?_
    · exact (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    · filter_upwards [transportFourierₗᵢ_transportFourierMultiplierCLM ρ s m g.1,
        hm_lower, hgU] with ξ hmult hlow hgnot
      rw [hmult]
      by_cases hU : ξ ∈ U
      · rw [norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le (hlow hU) 2) (sq_nonneg _)
      · simp [hgnot hU]
  have hle : M * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖ ≤
      ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ := by
    nlinarith [norm_nonneg (g : Lp F 2 (transportWeightedMeasure ρ s)),
      norm_nonneg (f : Lp F 2 (transportWeightedMeasure ρ s))]
  calc
    ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖
      = M⁻¹ * (M * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    _ ≤ M⁻¹ * ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hM.le)

end PaleyWienerAndMultipliers

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness: for any `ρ : TransportOrderIso` and `s : ℝ`, pulling back the standard
Gaussian `t ↦ e^{-t²}` gives a nonzero element of `Lp ℂ 2 (transportWeightedMeasure ρ s)`. -/
theorem exists_memLp_two_transportWeightedMeasure_ne_zero (ρ : TransportOrderIso) (s : ℝ) :
    ∃ f : ℝ → ℂ,
      MemLp f 2 (transportWeightedMeasure ρ s) ∧
      Integrable (transportWeightedPullback ρ s f) volume ∧
      ∃ x > 0, f x ≠ 0 := by
  let f : ℝ → ℂ := fun x ↦
    ((Real.exp (-Real.pi * s * ρ.invFun x - (ρ.invFun x) ^ 2) : ℝ) : ℂ)
  have hpull : transportWeightedPullback ρ s f =
      fun t : ℝ ↦ ((Real.exp (-(t ^ 2)) : ℝ) : ℂ) := by
    ext t
    rw [transportWeightedPullback_apply]
    simp only [f, ρ.left_inv, Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hint_gauss : Integrable (fun t : ℝ ↦ ((Real.exp (-(t ^ 2)) : ℝ) : ℂ)) volume := by
    have hr := integrable_exp_neg_mul_sq zero_lt_one
    have hr' : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
      simpa only [neg_mul, one_mul] using hr
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hr'
  have hmem_gauss : MemLp (fun t : ℝ ↦ ((Real.exp (-(t ^ 2)) : ℝ) : ℂ)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hint_gauss.aestronglyMeasurable]
    refine hint_gauss.norm.mono'
      (hint_gauss.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun t ↦ ?_)
    simp only [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [sq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg t))) (Real.exp_pos (-(t ^ 2))).le
  refine ⟨f, (memLp_two_transportWeightedMeasure_iff_pullback ρ s).2 ?_, ?_, ρ.idPt,
    ρ.idPt_pos, ?_⟩
  · simpa only [hpull] using hmem_gauss
  · simpa only [hpull] using hint_gauss
  · simp [f]

/-- Non-tautology witness: the constant function `1 : ℝ → ℂ` is never in
`MemLp · 2 (transportWeightedMeasure ρ s)` because $\int_{\mathbb{R}} e^{2\pi s t}\,dt = \infty$. -/
theorem not_memLp_two_transportWeightedMeasure_const_one (ρ : TransportOrderIso) (s : ℝ) :
    ¬ MemLp (1 : ℝ → ℂ) 2 (transportWeightedMeasure ρ s) := by
  rw [memLp_two_transportWeightedMeasure_iff_pullback]
  intro h
  have hres : MemLp (transportWeightedPullback ρ s (1 : ℝ → ℂ)) 2
      (volume.restrict (if 0 ≤ s then Set.Ici 0 else Set.Iic 0)) := h.restrict _
  have hbdd : ∀ t ∈ (if 0 ≤ s then Set.Ici (0 : ℝ) else Set.Iic (0 : ℝ)),
      (1 : ℝ) ≤ ‖transportWeightedPullback ρ s (1 : ℝ → ℂ) t‖ := by
    intro t ht
    rw [norm_transportWeightedPullback]
    simp only [Pi.one_apply, norm_one, mul_one, Real.one_le_exp_iff]
    split_ifs at ht with hs
    · exact mul_nonneg (mul_nonneg Real.pi_pos.le hs) ht
    · have hs' : s ≤ 0 := le_of_not_ge hs
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hs') ht
  have hmeas_set : MeasurableSet (if 0 ≤ s then Set.Ici (0 : ℝ) else Set.Iic (0 : ℝ)) := by
    split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  have hvol_top : volume (if 0 ≤ s then Set.Ici (0 : ℝ) else Set.Iic (0 : ℝ)) = ⊤ := by
    split_ifs <;> simp [Real.volume_Ici, Real.volume_Iic]
  have h1mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
      (volume.restrict (if 0 ≤ s then Set.Ici 0 else Set.Iic 0)) := by
    refine hres.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hmeas_set] with t ht
    simpa only [norm_one] using hbdd t ht
  rw [memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top] at h1mem
  rcases h1mem with h0 | hlt
  · exact absurd h0 one_ne_zero
  · rw [Measure.restrict_apply_univ, hvol_top] at hlt
    exact lt_irrefl _ hlt

end Witnesses

end PaperLib.MeasureTheory
