module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Compact Convex Poincaré Exhaustion and Smooth Log-Concave Approximation

Elementary, self-contained approximation infrastructure for log-concave probability measures on a
finite-dimensional real inner product space $E$:

1. **Compact convex exhaustion and local Poincaré inequality**
   (`PaperLib.MeasureTheory.exists_compact_convex_poincare`): every log-concave probability
   measure $\mu = \rho\,\mathrm{d}x$ is supported on the open convex interior
   $\Omega = \mathrm{int}\{\rho > 0\}$, which is exhausted by compact convex sets
   $K_n \subseteq \Omega$ on which $\rho$ is bounded above and below by positive constants; on
   each $K_n$, segment integration plus the change of variables $z = (1 - t)x + ty$ yields an
   explicit Poincaré inequality for $C_c^1(E)$ functions.
2. **Smooth log-concave approximation via Moreau–Yosida inf-convolution and even mollification**
   (`PaperLib.MeasureTheory.exists_smooth_logConcave_approx`): for every log-concave probability
   measure $\mu = \rho\,\mathrm{d}x$ and every $\varepsilon > 0$, there exist a smooth convex
   potential $V \in C^\infty(E)$ with probability density $p = \mathrm{e}^{-V}$ and
   $\eta \in [0, \varepsilon)$ satisfying $\rho \le (1 + \eta)\,p$ everywhere and
   $\int |p - \rho| \le 2\eta$.

## Main declarations

- `PaperLib.MeasureTheory.exists_compact_convex_poincare`
- `PaperLib.MeasureTheory.exists_smooth_logConcave_approx`

##: compact convex exhaustion
with elementary segment-integration Poincaré inequality, and Moreau–Yosida inf-convolution with
even smooth mollification for general log-concave probability measures.

## References

- B. Klartag (2009), "A Berry–Esseen type inequality for convex bodies with an unconditional
  basis", *Probab. Theory Related Fields* **145**, no. 1–2, 1–33
  (DOI: `10.1007/s00440-008-0158-6`).
- F. Barthe and B. Klartag (2020), "Spectral gaps, symmetries and log-concave perturbations",
  *Bull. Hellenic Math. Soc.* **64**, 1–31.
- M. Payne and H. F. Weinberger (1960), "An optimal Poincaré inequality for convex domains",
  *Arch. Ration. Mech. Anal.* **5**, 286–292 (DOI: `10.1007/BF00252910`).
- J.-J. Moreau (1965), "Proximité et dualité dans un espace hilbertien",
  *Bull. Soc. Math. France* **93**, 273–299 (DOI: `10.24033/bsmf.1625`).
-/

public section

noncomputable section

open Convex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.MeasureTheory

section LogConcaveApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Real Density Extraction and Open Convex Support -/

private lemma exists_real_logConcave_density {μ : Measure E} (hlc : IsLogConcaveMeasure μ) :
    ∃ (ρ : E → ℝ) (x₀ : E) (A B : ℝ),
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      0 < A ∧ 0 < B ∧
      (∀ x, ρ x ≤ A * Real.exp (-B * ‖x - x₀‖)) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      Integrable ρ volume ∧
      ∫ x, ρ x = 1 ∧
      Convex ℝ {x : E | 0 < ρ x} ∧
      ConvexOn ℝ {x : E | 0 < ρ x} (fun x ↦ -Real.log (ρ x)) ∧
      (interior {x : E | 0 < ρ x}).Nonempty ∧
      μ (interior {x : E | 0 < ρ x})ᶜ = 0 := by
  have hprob : IsProbabilityMeasure μ := hlc.isProbabilityMeasure
  rcases hlc.2 with ⟨ρe, hρm, hρlc, hμρ⟩
  obtain ⟨x₀, A, B, hA, hB, hbound⟩ :=
    IsLogConcaveMeasure.exists_exp_decay_density hprob hρlc hμρ
  set ρ : E → ℝ := fun x ↦ (ρe x).toReal
  have hρ_ne_top : ∀ x, ρe x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x)
  have hρ_ofReal : ∀ x, ENNReal.ofReal (ρ x) = ρe x := fun x ↦
    ENNReal.ofReal_toReal (hρ_ne_top x)
  have hρ_meas : Measurable ρ := hρm.ennreal_toReal
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_le : ∀ x, ρ x ≤ A * Real.exp (-B * ‖x - x₀‖) := fun x ↦ by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    rw [hμρ]; congr 1; ext x; exact (hρ_ofReal x).symm
  have hlint_one : ∫⁻ x, ENNReal.ofReal (ρ x) = 1 := by
    have hu := hprob.measure_univ
    rwa [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hρ_int : Integrable ρ volume := by
    refine ⟨hρ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖ρ x‖ₑ = ∫⁻ x, ENNReal.ofReal (ρ x) :=
      lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal (hρ_nonneg x)]
    rw [heq, hlint_one]
    exact ENNReal.one_lt_top
  have hρ_integral_one : ∫ x, ρ x = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nonneg)
    rw [hlint_one] at h1
    have h2 : (ENNReal.ofReal (∫ x, ρ x)).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg hρ_nonneg), ENNReal.toReal_one] at h2
  have hS_eq : {x : E | 0 < ρ x} = {x : E | 0 < ρe x} := by
    ext x; simp only [mem_ofPred_eq, ρ]
    exact ⟨fun h ↦ ENNReal.toReal_pos_iff.mp h |>.1,
      fun h ↦ ENNReal.toReal_pos h.ne' (hρ_ne_top x)⟩
  have hS_conv : Convex ℝ {x : E | 0 < ρ x} := by
    rw [hS_eq]; exact hρlc.convex_gt 0
  have hU0_conv : ConvexOn ℝ {x : E | 0 < ρ x} (fun x ↦ -Real.log (ρ x)) := by
    refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 < ρ x := hx
    have hy' : 0 < ρ y := hy
    have hlc_xy := hρlc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
    rw [← hρ_ofReal x, ← hρ_ofReal y, ← hρ_ofReal (a • x + b • y),
      ENNReal.ofReal_rpow_of_pos hx', ENNReal.ofReal_rpow_of_pos hy',
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx'.le a)] at hlc_xy
    have hreal : ρ x ^ a * ρ y ^ b ≤ ρ (a • x + b • y) :=
      (ENNReal.ofReal_le_ofReal_iff (hρ_nonneg _)).mp hlc_xy
    have hpos_lhs : 0 < ρ x ^ a * ρ y ^ b :=
      mul_pos (Real.rpow_pos_of_pos hx' a) (Real.rpow_pos_of_pos hy' b)
    have hlog := Real.log_le_log hpos_lhs hreal
    rw [Real.log_mul (Real.rpow_pos_of_pos hx' a).ne' (Real.rpow_pos_of_pos hy' b).ne',
      Real.log_rpow hx', Real.log_rpow hy'] at hlog
    dsimp only; rw [smul_eq_mul, smul_eq_mul]; linarith
  have hvol_S_pos : 0 < volume {x : E | 0 < ρ x} := by
    by_contra hle; push Not at hle
    have hzero : volume {x : E | 0 < ρ x} = 0 := nonpos_iff_eq_zero.mp hle
    have hae : ρ =ᵐ[volume] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
      simp only [not_lt] at hx
      exact le_antisymm hx (hρ_nonneg x)
    have : ∫ x, ρ x = 0 := by rw [integral_congr_ae hae]; simp
    linarith
  have hΩ_ne : (interior {x : E | 0 < ρ x}).Nonempty :=
    (hS_conv.addHaar_pos_iff_interior_nonempty (μ := (volume : Measure E))).mp hvol_S_pos
  have hμ_Ωc : μ (interior {x : E | 0 < ρ x})ᶜ = 0 := by
    rw [hμ_eq, withDensity_apply _ isOpen_interior.isClosed_compl.measurableSet]
    have hfr : volume (frontier {x : E | 0 < ρ x}) = 0 :=
      hS_conv.addHaar_frontier (μ := (volume : Measure E))
    have hae_zero :
        ∀ᵐ x ∂volume.restrict (interior {x : E | 0 < ρ x})ᶜ, ENNReal.ofReal (ρ x) = 0 := by
      rw [ae_restrict_iff' isOpen_interior.isClosed_compl.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfr] with x hx_not_fr hx_compl
      have hx_not_S : x ∉ {y : E | 0 < ρ y} := by
        intro hxS
        have hx_cl : x ∈ closure {y : E | 0 < ρ y} := subset_closure hxS
        exact hx_not_fr ⟨hx_cl, hx_compl⟩
      simp only [mem_ofPred_eq, not_lt] at hx_not_S
      simp [le_antisymm hx_not_S (hρ_nonneg x)]
    rw [lintegral_congr_ae hae_zero]; simp
  exact ⟨ρ, x₀, A, B, hρ_meas, hρ_nonneg, hA, hB, hρ_le, hμ_eq, hρ_int, hρ_integral_one,
    hS_conv, hU0_conv, hΩ_ne, hμ_Ωc⟩

/-! ### 2. Compact Convex Exhaustion and Elementary Convex Poincaré Inequality -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma sq_mean_le_mean_sq {ν : Measure E} {K : Set E} (hK : MeasurableSet K)
    (hK_pos : 0 < ν.real K) (hK_fin : ν K ≠ ⊤) {g : E → ℝ}
    (hg_int : IntegrableOn g K ν) (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) K ν) :
    ((ν.real K)⁻¹ * ∫ y in K, g y ∂ν) ^ 2 ≤ (ν.real K)⁻¹ * ∫ y in K, g y ^ 2 ∂ν := by
  set c : ℝ := (ν.real K)⁻¹ * ∫ y in K, g y ∂ν
  have hnonneg : 0 ≤ ∫ y in K, (g y ^ 2 - 2 * c * g y + c ^ 2) ∂ν :=
    setIntegral_nonneg hK fun y _ ↦ by
      have : g y ^ 2 - 2 * c * g y + c ^ 2 = (g y - c) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have hexpand : ∫ y in K, (g y ^ 2 - 2 * c * g y + c ^ 2) ∂ν =
      (∫ y in K, g y ^ 2 ∂ν) - 2 * c * (∫ y in K, g y ∂ν) + ν.real K * c ^ 2 := by
    have hsub : IntegrableOn (fun y ↦ g y ^ 2 - 2 * c * g y) K ν :=
      hg2_int.sub (hg_int.const_mul (2 * c))
    rw [integral_add hsub (integrableOn_const hK_fin),
      integral_sub hg2_int (hg_int.const_mul (2 * c) : IntegrableOn (fun y ↦ 2 * c * g y) K ν),
      integral_const_mul, setIntegral_const, smul_eq_mul]
  have hmul : ∫ y in K, g y ∂ν = ν.real K * c := by
    dsimp [c]; field_simp [hK_pos.ne']
  rw [hmul] at hexpand
  have h1 : ν.real K * c ^ 2 ≤ ∫ y in K, g y ^ 2 ∂ν := by linarith
  calc c ^ 2 = (ν.real K)⁻¹ * (ν.real K * c ^ 2) := by field_simp [hK_pos.ne']
    _ ≤ (ν.real K)⁻¹ * ∫ y in K, g y ^ 2 ∂ν :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma segment_diff_sq_le {w : E → ℝ} (hw : ContDiff ℝ 1 w) {x y : E} {D : ℝ}
    (hD : ‖y - x‖ ≤ D) :
    (w x - w y) ^ 2 ≤ D ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const x using 1
      simp
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id' t).smul_const y
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ w (γ s)) ⟪gradient w (γ t), y - x⟫ t := fun t ↦ by
    have hwd := (hw.differentiable one_ne_zero (γ t)).hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ w (γ s)) (fderiv ℝ w (γ t) (y - x)) t :=
      hwd.comp_hasDerivAt t (hγ_deriv t)
    have h2 : fderiv ℝ w (γ t) (y - x) = ⟪gradient w (γ t), y - x⟫ := by
      rw [gradient, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    exact h2 ▸ h1
  have hgrad_cont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hw.continuous_fderiv one_ne_zero)
  have hγ_cont : Continuous γ := by fun_prop
  have hinner_cont : Continuous (fun t : ℝ ↦ ⟪gradient w (γ t), y - x⟫) :=
    (hgrad_cont.comp hγ_cont).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient w (γ t), y - x⟫ = w y - w x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hcomp_deriv t) (hinner_cont.intervalIntegrable 0 1)
    simpa [γ] using h
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hftc
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) hD
  have hcs : (∫ t in Ioc (0 : ℝ) 1, ⟪gradient w (γ t), y - x⟫) ^ 2 ≤
      ∫ t in Ioc (0 : ℝ) 1, ⟪gradient w (γ t), y - x⟫ ^ 2 := by
    have hIoc_m : MeasurableSet (Ioc (0 : ℝ) 1) := measurableSet_Ioc
    have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by simp
    have hfin : volume (Ioc (0 : ℝ) 1) ≠ ⊤ := by simp
    set g : ℝ → ℝ := fun t ↦ ⟪gradient w (γ t), y - x⟫
    have hg_int : IntegrableOn g (Ioc 0 1) volume := hinner_cont.integrableOn_Ioc
    have hg2_int : IntegrableOn (fun t ↦ g t ^ 2) (Ioc 0 1) volume :=
      (hinner_cont.pow 2).integrableOn_Ioc
    set c : ℝ := ∫ t in Ioc (0 : ℝ) 1, g t
    have hnonneg : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, (g t ^ 2 - 2 * c * g t + c ^ 2) :=
      setIntegral_nonneg hIoc_m fun t _ ↦ by
        have : g t ^ 2 - 2 * c * g t + c ^ 2 = (g t - c) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    have hexpand : ∫ t in Ioc (0 : ℝ) 1, (g t ^ 2 - 2 * c * g t + c ^ 2) =
        (∫ t in Ioc (0 : ℝ) 1, g t ^ 2) - 2 * c * c + c ^ 2 := by
      have hsub : IntegrableOn (fun t ↦ g t ^ 2 - 2 * c * g t) (Ioc 0 1) volume :=
        hg2_int.sub (hg_int.const_mul (2 * c))
      rw [integral_add hsub (integrableOn_const hfin),
        integral_sub hg2_int (hg_int.const_mul (2 * c) : IntegrableOn (fun t ↦ 2 * c * g t) _ _),
        integral_const_mul, setIntegral_const, smul_eq_mul, hvol, one_mul]
    linarith
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ⟪gradient w (γ t), y - x⟫ ^ 2 ≤ D ^ 2 * ‖gradient w (γ t)‖ ^ 2 := fun t _ ↦ by
    have h1 : |⟪gradient w (γ t), y - x⟫| ≤ ‖gradient w (γ t)‖ * D :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
    have h2 : |⟪gradient w (γ t), y - x⟫| ^ 2 ≤ (‖gradient w (γ t)‖ * D) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith [show (‖gradient w (γ t)‖ * D) ^ 2 = D ^ 2 * ‖gradient w (γ t)‖ ^ 2 by ring]
  have hmono : ∫ t in Ioc (0 : ℝ) 1, ⟪gradient w (γ t), y - x⟫ ^ 2 ≤
      D ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖gradient w (γ t)‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hinner_cont.pow 2).integrableOn_Ioc
      ((continuous_const.mul ((hgrad_cont.comp hγ_cont).norm.pow 2)).integrableOn_Ioc)
      measurableSet_Ioc hpt
  have hsq : (w x - w y) ^ 2 = (w y - w x) ^ 2 := by ring
  rw [hsq, ← hftc]
  exact hcs.trans hmono

private lemma setIntegral_affine_le_of_compact_convex {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {g : E → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ z, 0 ≤ g z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {y : E} (hy : y ∈ K) :
    ∫ x in K, g ((1 - t) • x + t • y) ≤
      ((1 - t) ^ Module.finrank ℝ E)⁻¹ * ∫ z in K, g z := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hsmul : ∫ x in K, g ((1 - t) • x + t • y) =
      ((1 - t) ^ Module.finrank ℝ E)⁻¹ * ∫ u in (1 - t) • K, g (u + t • y) := by
    simpa [smul_eq_mul] using
      Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E))
        (fun u ↦ g (u + t • y)) K h1t
  rw [hsmul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg h1t.le _))
  have hK1_meas : MeasurableSet ((1 - t) • K) := by
    have hsm : (1 - t) • K = ((fun x : E ↦ (1 - t)⁻¹ • x) ⁻¹' K) := by
      ext u; simp [mem_smul_set_iff_inv_smul_mem₀ h1t.ne']
    rw [hsm]
    exact hK_meas.preimage (continuous_const_smul _).measurable
  have hK_int : Integrable (K.indicator g) volume :=
    (hg_cont.continuousOn.integrableOn_compact hK_comp).integrable_indicator hK_meas
  have htr_int : Integrable (fun z ↦ ((1 - t) • K).indicator (fun u ↦ g (u + t • y)) (z - t • y))
      volume := by
    refine hK_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (((hg_cont.comp (continuous_id.add continuous_const)).measurable.indicator
        hK1_meas).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    · by_cases hz : z - t • y ∈ (1 - t) • K
      · obtain ⟨x, hxK, hxu⟩ := hz
        have hz_eq : z = (1 - t) • x + t • y := eq_add_of_sub_eq hxu.symm
        have hzK : z ∈ K := hz_eq ▸ hK_conv hxK hy h1t.le ht0 (by ring)
        have hz' : z - t • y ∈ (1 - t) • K := ⟨x, hxK, hxu⟩
        rw [indicator_of_mem hz', indicator_of_mem hzK, sub_add_cancel,
          Real.norm_of_nonneg (hg_nonneg z)]
      · rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun w _ ↦ hg_nonneg w) z
  rw [← integral_indicator hK1_meas, ← integral_indicator hK_meas,
    ← integral_sub_right_eq_self _ (t • y)]
  refine integral_mono htr_int hK_int fun z ↦ ?_
  by_cases hz : z - t • y ∈ (1 - t) • K
  · obtain ⟨x, hxK, hxu⟩ := hz
    have hz_eq : z = (1 - t) • x + t • y := eq_add_of_sub_eq hxu.symm
    have hzK : z ∈ K := hz_eq ▸ hK_conv hxK hy h1t.le ht0 (by ring)
    have hz' : z - t • y ∈ (1 - t) • K := ⟨x, hxK, hxu⟩
    rw [indicator_of_mem hz', indicator_of_mem hzK, sub_add_cancel]
  · rw [indicator_of_notMem hz]
    exact indicator_nonneg (fun w _ ↦ hg_nonneg w) z

private lemma convex_compact_double_integral_le {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {g : E → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ z, 0 ≤ g z) :
    ∫ x in K, (∫ y in K, ∫ t in Ioc (0 : ℝ) 1, g ((1 - t) • x + t • y)) ≤
      (2 : ℝ) ^ Module.finrank ℝ E * volume.real K * ∫ z in K, g z := by
  set d : ℕ := Module.finrank ℝ E
  set μK : Measure E := volume.restrict K
  set μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμK_fin : IsFiniteMeasure μK := ⟨by simp [μK, hK_comp.measure_lt_top]⟩
  have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hcont3 : Continuous (fun p : (E × E) × ℝ ↦ g ((1 - p.2) • p.1.1 + p.2 • p.1.2)) := by
    exact hg_cont.comp (by fun_prop)
  have hbdd3 : ∃ M : ℝ, ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g ((1 - t) • x + t • y)‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((hK_comp.prod hK_comp).prod isCompact_Icc).exists_bound_of_continuousOn
      hcont3.continuousOn
    exact ⟨M, fun x hx y hy t ht ↦ hM ((x, y), t) ⟨⟨hx, hy⟩, ht⟩⟩
  obtain ⟨M, hM⟩ := hbdd3
  have hint_prod : Integrable (fun p : (E × E) × ℝ ↦ g ((1 - p.2) • p.1.1 + p.2 • p.1.2))
      ((μK.prod μK).prod μI) := by
    refine Integrable.mono' (integrable_const M) hcont3.aestronglyMeasurable ?_
    have hK_ae : ∀ᵐ x ∂μK, x ∈ K := ae_restrict_mem hK_comp.isClosed.measurableSet
    have hI_ae : ∀ᵐ t ∂μI, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hKK_ae : ∀ᵐ p ∂(μK.prod μK), p.1 ∈ K ∧ p.2 ∈ K := by
      rw [Measure.ae_prod_iff_ae_ae (hK_comp.isClosed.measurableSet.prod
        hK_comp.isClosed.measurableSet)]
      filter_upwards [hK_ae] with x hx
      filter_upwards [hK_ae] with y hy
      exact ⟨hx, hy⟩
    rw [Measure.ae_prod_iff_ae_ae (by
      exact measurableSet_le (hcont3.norm.measurable) measurable_const)]
    filter_upwards [hKK_ae] with p ⟨hx, hy⟩
    filter_upwards [hI_ae] with t ht
    exact hM p.1 hx p.2 hy t (Ioc_subset_Icc_self ht)
  have hswap1 : ∫ x in K, (∫ y in K, ∫ t in Ioc (0 : ℝ) 1, g ((1 - t) • x + t • y)) =
      ∫ p : E × E, (∫ t : ℝ, g ((1 - t) • p.1 + t • p.2) ∂μI) ∂(μK.prod μK) := by
    have hinner_int : Integrable (fun p : E × E ↦ ∫ t : ℝ, g ((1 - t) • p.1 + t • p.2) ∂μI)
        (μK.prod μK) := hint_prod.integral_prod_left
    exact (integral_prod _ hinner_int).symm
  have hswap2 : ∫ p : E × E, (∫ t : ℝ, g ((1 - t) • p.1 + t • p.2) ∂μI) ∂(μK.prod μK) =
      ∫ t : ℝ, (∫ p : E × E, g ((1 - t) • p.1 + t • p.2) ∂(μK.prod μK)) ∂μI :=
    integral_integral_swap hint_prod
  rw [hswap1, hswap2]
  have hslice_le : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫ p : E × E, g ((1 - t) • p.1 + t • p.2) ∂(μK.prod μK) ≤
        (2 : ℝ) ^ d * volume.real K * ∫ z in K, g z := fun t ht ↦ by
    have hslice_int : Integrable (fun p : E × E ↦ g ((1 - t) • p.1 + t • p.2)) (μK.prod μK) := by
      let ft : E × E → ℝ := fun p ↦ g ((1 - t) • p.1 + t • p.2)
      have hft_cont : Continuous ft := hg_cont.comp (by fun_prop)
      refine Integrable.mono' (integrable_const M) hft_cont.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae
        (measurableSet_le hft_cont.norm.measurable measurable_const)]
      filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
      filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with y hy
      exact hM x hx y hy t (Ioc_subset_Icc_self ht)
    by_cases ht_half : t ≤ 1 / 2
    · rw [integral_prod_symm _ hslice_int]
      have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith
      have hpow_le : ((1 - t) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
        have h1 : (2 : ℝ)⁻¹ ^ d ≤ (1 - t) ^ d :=
          pow_le_pow_left₀ (by norm_num) (by linarith) d
        calc ((1 - t) ^ d)⁻¹ ≤ ((2 : ℝ)⁻¹ ^ d)⁻¹ :=
              inv_anti₀ (pow_pos (by norm_num) d) h1
          _ = (2 : ℝ) ^ d := by rw [inv_pow, inv_inv]
      have hinner_le : ∀ y ∈ K, ∫ x in K, g ((1 - t) • x + t • y) ≤
          (2 : ℝ) ^ d * ∫ z in K, g z := fun y hy ↦ by
        refine (setIntegral_affine_le_of_compact_convex hK_comp hK_conv hg_cont hg_nonneg
          ht.1.le (by linarith) hy).trans ?_
        exact mul_le_mul_of_nonneg_right hpow_le
          (setIntegral_nonneg hK_comp.isClosed.measurableSet fun z _ ↦ hg_nonneg z)
      calc ∫ y in K, ∫ x in K, g ((1 - t) • x + t • y)
          ≤ ∫ _y in K, ((2 : ℝ) ^ d * ∫ z in K, g z) :=
            setIntegral_mono_on hslice_int.integral_prod_right
              (integrableOn_const hK_comp.measure_lt_top.ne)
              hK_comp.isClosed.measurableSet hinner_le
        _ = (2 : ℝ) ^ d * volume.real K * ∫ z in K, g z := by
            rw [setIntegral_const, smul_eq_mul]; ring
    · push Not at ht_half
      rw [integral_prod _ hslice_int]
      have ht_pow_le : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
        have h1 : (2 : ℝ)⁻¹ ^ d ≤ t ^ d :=
          pow_le_pow_left₀ (by norm_num) (by linarith) d
        calc (t ^ d)⁻¹ ≤ ((2 : ℝ)⁻¹ ^ d)⁻¹ :=
              inv_anti₀ (pow_pos (by norm_num) d) h1
          _ = (2 : ℝ) ^ d := by rw [inv_pow, inv_inv]
      have hinner_le : ∀ x ∈ K, ∫ y in K, g ((1 - t) • x + t • y) ≤
          (2 : ℝ) ^ d * ∫ z in K, g z := fun x hx ↦ by
        have hsub : 1 - (1 - t) = t := by ring
        have hcomm : (fun y ↦ g ((1 - t) • x + t • y)) =
            (fun y ↦ g ((1 - (1 - t)) • y + (1 - t) • x)) := by
          ext y; rw [hsub, add_comm]
        rw [hcomm]
        have h1 := setIntegral_affine_le_of_compact_convex hK_comp hK_conv hg_cont hg_nonneg
          (sub_nonneg.mpr ht.2) (by linarith) hx
        refine h1.trans ?_
        rw [hsub]
        exact mul_le_mul_of_nonneg_right ht_pow_le
          (setIntegral_nonneg hK_comp.isClosed.measurableSet fun z _ ↦ hg_nonneg z)
      calc ∫ x in K, ∫ y in K, g ((1 - t) • x + t • y)
          ≤ ∫ _x in K, ((2 : ℝ) ^ d * ∫ z in K, g z) :=
            setIntegral_mono_on hslice_int.integral_prod_left
              (integrableOn_const hK_comp.measure_lt_top.ne)
              hK_comp.isClosed.measurableSet hinner_le
        _ = (2 : ℝ) ^ d * volume.real K * ∫ z in K, g z := by
            rw [setIntegral_const, smul_eq_mul]; ring
  calc ∫ t in Ioc (0 : ℝ) 1, ∫ p : E × E, g ((1 - t) • p.1 + t • p.2) ∂(μK.prod μK)
      ≤ ∫ _t in Ioc (0 : ℝ) 1, ((2 : ℝ) ^ d * volume.real K * ∫ z in K, g z) :=
        setIntegral_mono_on hint_prod.integral_prod_right
          (integrableOn_const (by simp))
          measurableSet_Ioc hslice_le
    _ = (2 : ℝ) ^ d * volume.real K * ∫ z in K, g z := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num

private lemma poincare_on_compact_convex {μ : Measure E} [IsFiniteMeasure μ]
    {ρ : E → ℝ} (hρm : Measurable ρ) (hρnn : ∀ x, 0 ≤ ρ x)
    (hμρ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {K : Set E} (hK_comp : IsCompact K) (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_pos : 0 < μ.real K) {cK MK D : ℝ} (hcK_pos : 0 < cK) (hMK_pos : 0 < MK) (hD_pos : 0 < D)
    (hmin : ∀ x ∈ K, cK ≤ ρ x) (hmax : ∀ x ∈ K, ρ x ≤ MK)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ D)
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x in K, (w x - (μ.real K)⁻¹ * ∫ y in K, w y ∂μ) ^ 2 ∂μ ≤
      ((μ.real K)⁻¹ * MK ^ 2 * D ^ 2 * (2 : ℝ) ^ Module.finrank ℝ E *
        volume.real K * cK⁻¹) * ∫ x, ‖gradient w x‖ ^ 2 ∂μ := by
  set wbar : ℝ := (μ.real K)⁻¹ * ∫ y in K, w y ∂μ
  have hw_cont : Continuous w := hw.continuous
  have hgrad_cont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hw.continuous_fderiv one_ne_zero)
  have hμK_fin : μ K ≠ ⊤ := measure_ne_top μ K
  have hstep1 : ∀ x ∈ K, (w x - wbar) ^ 2 ≤ (μ.real K)⁻¹ * ∫ y in K, (w x - w y) ^ 2 ∂μ :=
    fun x _ ↦ by
      have hg_cont : Continuous (fun y ↦ w x - w y) := continuous_const.sub hw_cont
      have hg_int : IntegrableOn (fun y ↦ w x - w y) K μ :=
        hg_cont.continuousOn.integrableOn_compact hK_comp
      have hg2_int : IntegrableOn (fun y ↦ (w x - w y) ^ 2) K μ :=
        (hg_cont.pow 2).continuousOn.integrableOn_compact hK_comp
      have hmean : (μ.real K)⁻¹ * ∫ y in K, (w x - w y) ∂μ = w x - wbar := by
        rw [integral_sub (integrableOn_const hμK_fin)
          (hw_cont.continuousOn.integrableOn_compact hK_comp),
          setIntegral_const, smul_eq_mul, mul_sub]
        have h1 : (μ.real K)⁻¹ * (μ.real K * w x) = w x := by field_simp [hK_pos.ne']
        rw [h1]
      rw [← hmean]
      exact sq_mean_le_mean_sq hK_meas hK_pos hμK_fin hg_int hg2_int
  have hμ_set_eq : ∀ φ : E → ℝ, ∫ z in K, φ z ∂μ = ∫ z in K, ρ z * φ z := fun φ ↦ by
    rw [← integral_indicator hK_meas, hμρ,
      integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator hK_meas]
    congr 1; ext z
    by_cases hz : z ∈ K <;> simp [hz, ENNReal.toReal_ofReal (hρnn z), smul_eq_mul]
  have hμ_set_le : ∀ {φ : E → ℝ}, Continuous φ → (∀ z, 0 ≤ φ z) →
      ∫ z in K, φ z ∂μ ≤ MK * ∫ z in K, φ z := fun {φ} hφc hφnn ↦ by
    rw [hμ_set_eq, ← integral_const_mul]
    have hMK_int : IntegrableOn (fun z ↦ MK * φ z) K volume :=
      (continuous_const.mul hφc).continuousOn.integrableOn_compact hK_comp
    refine setIntegral_mono_on ?_ hMK_int
      hK_meas fun z hz ↦ mul_le_mul_of_nonneg_right (hmax z hz) (hφnn z)
    refine hMK_int.mono' (hρm.mul hφc.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK_meas] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (hρnn z) (hφnn z))]
    exact mul_le_mul_of_nonneg_right (hmax z hz) (hφnn z)
  have hinner_vol : ∀ x ∈ K,
      ∫ y in K, (w x - w y) ^ 2 ∂μ ≤ MK * ∫ y in K, (w x - w y) ^ 2 := fun x _ ↦
    hμ_set_le ((continuous_const.sub hw_cont).pow 2) (fun _ ↦ sq_nonneg _)
  have houter_cont : Continuous (fun x ↦ ∫ y in K, (w x - w y) ^ 2) := by
    have h1 : ∀ x, ∫ y in K, (w x - w y) ^ 2 =
        volume.real K * w x ^ 2 - 2 * w x * (∫ y in K, w y) + ∫ y in K, w y ^ 2 := fun x ↦ by
      have hexp : (fun y ↦ (w x - w y) ^ 2) = fun y ↦ w x ^ 2 - 2 * w x * w y + w y ^ 2 := by
        ext y; ring
      have hc_int : IntegrableOn (fun _ : E ↦ w x ^ 2) K volume :=
        integrableOn_const hK_comp.measure_lt_top.ne
      have hlin_int : IntegrableOn (fun y : E ↦ 2 * w x * w y) K volume :=
        (hw_cont.continuousOn.integrableOn_compact hK_comp).const_mul (2 * w x)
      have hsub_int : IntegrableOn (fun y : E ↦ w x ^ 2 - 2 * w x * w y) K volume :=
        hc_int.sub hlin_int
      have hsq_int : IntegrableOn (fun y : E ↦ w y ^ 2) K volume :=
        (hw_cont.pow 2).continuousOn.integrableOn_compact hK_comp
      rw [hexp, integral_add hsub_int hsq_int, integral_sub hc_int hlin_int,
        setIntegral_const, smul_eq_mul, integral_const_mul]
    simp_rw [h1]
    fun_prop
  have hstep2 : ∫ x in K, (w x - wbar) ^ 2 ∂μ ≤
      (μ.real K)⁻¹ * MK ^ 2 * ∫ x in K, ∫ y in K, (w x - w y) ^ 2 := by
    have h1 : ∫ x in K, (w x - wbar) ^ 2 ∂μ ≤
        ∫ x in K, ((μ.real K)⁻¹ * MK * ∫ y in K, (w x - w y) ^ 2) ∂μ := by
      refine setIntegral_mono_on
        (((hw_cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact hK_comp)
        ((continuous_const.mul houter_cont).continuousOn.integrableOn_compact hK_comp)
        hK_meas fun x hx ↦ ?_
      calc (w x - wbar) ^ 2
          ≤ (μ.real K)⁻¹ * ∫ y in K, (w x - w y) ^ 2 ∂μ := hstep1 x hx
        _ ≤ (μ.real K)⁻¹ * (MK * ∫ y in K, (w x - w y) ^ 2) :=
          mul_le_mul_of_nonneg_left (hinner_vol x hx) (inv_nonneg.mpr hK_pos.le)
        _ = (μ.real K)⁻¹ * MK * ∫ y in K, (w x - w y) ^ 2 := by ring
    have h2 : ∫ x in K, (∫ y in K, (w x - w y) ^ 2) ∂μ ≤
        MK * ∫ x in K, ∫ y in K, (w x - w y) ^ 2 :=
      hμ_set_le houter_cont fun _ ↦
        setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _
    rw [integral_const_mul] at h1
    calc ∫ x in K, (w x - wbar) ^ 2 ∂μ
        ≤ (μ.real K)⁻¹ * MK * ∫ x in K, (∫ y in K, (w x - w y) ^ 2) ∂μ := h1
      _ ≤ (μ.real K)⁻¹ * MK * (MK * ∫ x in K, ∫ y in K, (w x - w y) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (μ.real K)⁻¹ * MK ^ 2 * ∫ x in K, ∫ y in K, (w x - w y) ^ 2 := by ring
  have hstep3 : ∫ x in K, (∫ y in K, (w x - w y) ^ 2) ≤
      D ^ 2 * ∫ x in K, (∫ y in K, ∫ t in Ioc (0 : ℝ) 1,
        ‖gradient w ((1 - t) • x + t • y)‖ ^ 2) := by
    have hg_cont : Continuous (fun z ↦ ‖gradient w z‖ ^ 2) := hgrad_cont.norm.pow 2
    have hIcc01 : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    have hinner_int_y : ∀ x, IntegrableOn
        (fun y ↦ ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2) K volume :=
      fun x ↦ by
        have hcont_t : Continuous (fun p : E × ℝ ↦ ‖gradient w ((1 - p.2) • x + p.2 • p.1)‖ ^ 2) :=
          hg_cont.comp (by fun_prop)
        obtain ⟨M0, hM0⟩ := (hK_comp.prod hIcc01).exists_bound_of_continuousOn hcont_t.continuousOn
        refine Integrable.mono' (integrableOn_const (C := M0) hK_comp.measure_lt_top.ne)
          (hcont_t.measurable.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hK_meas] with y hy
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
        calc ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2
            ≤ ∫ _t in Ioc (0 : ℝ) 1, M0 :=
              setIntegral_mono_on
                ((hg_cont.comp (by fun_prop)).integrableOn_Ioc)
                (integrableOn_const (by simp))
                measurableSet_Ioc fun t ht ↦ by
                  have hbd := hM0 (y, t) ⟨hy, Ioc_subset_Icc_self ht⟩
                  rw [Real.norm_of_nonneg (sq_nonneg _)] at hbd
                  exact hbd
          _ = M0 := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
              norm_num
    have houter_int_x : IntegrableOn
        (fun x ↦ ∫ y in K, ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2)
        K volume := by
      have hcont3 : Continuous (fun p : (E × E) × ℝ ↦
          ‖gradient w ((1 - p.2) • p.1.1 + p.2 • p.1.2)‖ ^ 2) := hg_cont.comp (by fun_prop)
      obtain ⟨M0, hM0⟩ := ((hK_comp.prod hK_comp).prod hIcc01).exists_bound_of_continuousOn
        hcont3.continuousOn
      have hmeas : StronglyMeasurable (fun x ↦
          ∫ y in K, ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2) := by
        have h1 : StronglyMeasurable (fun p : E × E ↦
            ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • p.1 + t • p.2)‖ ^ 2) :=
          hcont3.measurable.stronglyMeasurable.integral_prod_right'
        exact h1.integral_prod_right'
      refine Integrable.mono'
        (integrableOn_const (C := volume.real K * M0) hK_comp.measure_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK_meas] with x hx
      rw [Real.norm_of_nonneg (setIntegral_nonneg hK_meas fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
      calc ∫ y in K, ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2
          ≤ ∫ _y in K, M0 :=
            setIntegral_mono_on (hinner_int_y x)
              (integrableOn_const hK_comp.measure_lt_top.ne) hK_meas fun y hy ↦ by
                calc ∫ t in Ioc (0 : ℝ) 1, ‖gradient w ((1 - t) • x + t • y)‖ ^ 2
                    ≤ ∫ _t in Ioc (0 : ℝ) 1, M0 :=
                      setIntegral_mono_on
                        ((hg_cont.comp (by fun_prop)).integrableOn_Ioc)
                        (integrableOn_const (by simp))
                        measurableSet_Ioc fun t ht ↦ by
                          have hbd := hM0 ((x, y), t) ⟨⟨hx, hy⟩, Ioc_subset_Icc_self ht⟩
                          rw [Real.norm_of_nonneg (sq_nonneg _)] at hbd
                          exact hbd
                  _ = M0 := by
                      rw [setIntegral_const, smul_eq_mul,
                        Real.volume_real_Ioc_of_le (by norm_num)]
                      norm_num
        _ = volume.real K * M0 := by rw [setIntegral_const, smul_eq_mul]
    rw [← integral_const_mul]
    refine setIntegral_mono_on (houter_cont.continuousOn.integrableOn_compact hK_comp)
      (houter_int_x.const_mul (D ^ 2)) hK_meas fun x hx ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (((continuous_const.sub hw_cont).pow 2).continuousOn.integrableOn_compact hK_comp)
      ((hinner_int_y x).const_mul (D ^ 2)) hK_meas fun y hy ↦ ?_
    exact segment_diff_sq_le hw (hdiam x hx y hy)
  have hstep4 : ∫ z in K, ‖gradient w z‖ ^ 2 ≤ cK⁻¹ * ∫ z, ‖gradient w z‖ ^ 2 ∂μ := by
    have hgrad_int_μ : Integrable (fun z ↦ ‖gradient w z‖ ^ 2) μ := by
      have hgrad_cs : HasCompactSupport (gradient w) :=
        (hwc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)
      have hcs : HasCompactSupport (fun z ↦ ‖gradient w z‖ ^ 2) :=
        hgrad_cs.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp)
      exact (hgrad_cont.norm.pow 2).integrable_of_hasCompactSupport hcs
    have h1 : cK * ∫ z in K, ‖gradient w z‖ ^ 2 ≤ ∫ z in K, ‖gradient w z‖ ^ 2 ∂μ := by
      rw [hμ_set_eq, ← integral_const_mul]
      have hMKg_int : IntegrableOn (fun z ↦ MK * ‖gradient w z‖ ^ 2) K volume :=
        (continuous_const.mul (hgrad_cont.norm.pow 2)).continuousOn.integrableOn_compact hK_comp
      refine setIntegral_mono_on
        ((continuous_const.mul (hgrad_cont.norm.pow 2)).continuousOn.integrableOn_compact hK_comp)
        ?_ hK_meas fun z hz ↦ mul_le_mul_of_nonneg_right (hmin z hz) (sq_nonneg _)
      refine hMKg_int.mono' (hρm.mul (hgrad_cont.norm.pow 2).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK_meas] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (hρnn z) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hmax z hz) (sq_nonneg _)
    have h2 : ∫ z in K, ‖gradient w z‖ ^ 2 ∂μ ≤ ∫ z, ‖gradient w z‖ ^ 2 ∂μ :=
      setIntegral_le_integral hgrad_int_μ (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫ z in K, ‖gradient w z‖ ^ 2
        = cK⁻¹ * (cK * ∫ z in K, ‖gradient w z‖ ^ 2) := by field_simp [hcK_pos.ne']
      _ ≤ cK⁻¹ * ∫ z, ‖gradient w z‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hcK_pos.le)
  have hstep5 := convex_compact_double_integral_le hK_comp hK_conv (hgrad_cont.norm.pow 2)
    (fun _ ↦ sq_nonneg _)
  calc ∫ x in K, (w x - wbar) ^ 2 ∂μ
      ≤ (μ.real K)⁻¹ * MK ^ 2 * ∫ x in K, ∫ y in K, (w x - w y) ^ 2 := hstep2
    _ ≤ (μ.real K)⁻¹ * MK ^ 2 *
          (D ^ 2 * ((2 : ℝ) ^ Module.finrank ℝ E * volume.real K *
            ∫ z in K, ‖gradient w z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep5 (sq_nonneg D)))
          (by positivity)
    _ ≤ (μ.real K)⁻¹ * MK ^ 2 *
          (D ^ 2 * ((2 : ℝ) ^ Module.finrank ℝ E * volume.real K *
            (cK⁻¹ * ∫ z, ‖gradient w z‖ ^ 2 ∂μ))) := by
        gcongr
    _ = ((μ.real K)⁻¹ * MK ^ 2 * D ^ 2 * (2 : ℝ) ^ Module.finrank ℝ E *
          volume.real K * cK⁻¹) * ∫ x, ‖gradient w x‖ ^ 2 ∂μ := by ring

/-- **Compact convex exhaustion with local Poincaré inequality**: for every log-concave probability
measure $\mu$ on $E$, every $f \in L^2(\mu)$, and every $\varepsilon > 0$, there exist a compact
measurable set $K \subseteq E$ and a constant $C > 0$ such that $\mu(K) \ge 1/2$,
$\int_{K^c} f^2\,\mathrm{d}\mu < \varepsilon$, and every $w \in C_c^1(E)$ satisfies the local
Poincaré inequality
$$\int_K \bigl(w - \bar{w}_K\bigr)^2\,\mathrm{d}\mu \le C \int_E \|\nabla w\|^2\,\mathrm{d}\mu,
  \qquad \bar{w}_K := \frac{1}{\mu(K)} \int_K w\,\mathrm{d}\mu.$$ -/
theorem exists_compact_convex_poincare {μ : Measure E} (hlc : IsLogConcaveMeasure μ)
    {f : E → ℝ} (hf2 : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set E) (C : ℝ),
      IsCompact K ∧ MeasurableSet K ∧ 0 < C ∧ (1 / 2 : ℝ) ≤ μ.real K ∧
      (∫ x in Kᶜ, f x ^ 2 ∂μ) < ε ∧
      ∀ w : E → ℝ, ContDiff ℝ 1 w → HasCompactSupport w →
        ∫ x in K, (w x - (μ.real K)⁻¹ * ∫ y in K, w y ∂μ) ^ 2 ∂μ ≤
          C * ∫ x, ‖gradient w x‖ ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure μ := hlc.isProbabilityMeasure
  obtain ⟨ρ, _x₀, _A, _B, hρm, hρnn, _hA, _hB, _hρle, hμρ, _hρint, _hρ1,
    hS_conv, hU0_conv, ⟨y₀, hy₀⟩, hμ_Ωc⟩ := exists_real_logConcave_density hlc
  set S : Set E := {x : E | 0 < ρ x}
  set Ω : Set E := interior S
  have hΩ_open : IsOpen Ω := isOpen_interior
  have hΩ_conv : Convex ℝ Ω := hS_conv.interior
  set Kn : ℕ → Set E := fun n ↦
    closedBall y₀ ((n : ℝ) + 1) ∩ {x : E | ball x (((n : ℝ) + 1)⁻¹) ⊆ Ω}
  have hKn_closed : ∀ n, IsClosed (Kn n) := fun n ↦ by
    refine isClosed_closedBall.inter ?_
    rw [← isOpen_compl_iff]
    have hcompl : {x : E | ball x (((n : ℝ) + 1)⁻¹) ⊆ Ω}ᶜ =
        ⋃ z ∈ Ωᶜ, ball z (((n : ℝ) + 1)⁻¹) := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_subset, mem_iUnion, mem_ball]
      constructor
      · rintro ⟨z, hz, hzΩ⟩; exact ⟨z, hzΩ, by rwa [dist_comm]⟩
      · rintro ⟨z, hzΩ, hz⟩; exact ⟨z, by rwa [dist_comm], hzΩ⟩
    rw [hcompl]
    exact isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hKn_comp : ∀ n, IsCompact (Kn n) := fun n ↦
    (isCompact_closedBall y₀ ((n : ℝ) + 1)).of_isClosed_subset (hKn_closed n) inter_subset_left
  have hKn_conv : ∀ n, Convex ℝ (Kn n) := fun n ↦ by
    refine (convex_closedBall y₀ ((n : ℝ) + 1)).inter ?_
    intro x hx y hy a b ha hb hab z hz
    simp only [mem_ofPred_eq] at hx hy ⊢
    set v : E := z - (a • x + b • y)
    have hv : ‖v‖ < ((n : ℝ) + 1)⁻¹ := by
      simpa [v, Metric.mem_ball, dist_eq_norm] using hz
    have hxv : x + v ∈ Ω := hx (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    have hyv : y + v ∈ Ω := hy (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    have hz_eq : z = a • (x + v) + b • (y + v) := by
      dsimp [v]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_sub_cancel]
    rw [hz_eq]
    exact hΩ_conv hxv hyv ha hb hab
  have hKn_sub_Ω : ∀ n, Kn n ⊆ Ω := fun n x hx ↦
    hx.2 (mem_ball_self (by positivity))
  have hKn_mono : Monotone Kn := fun m n hmn x ⟨h1, h2⟩ ↦ by
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    refine ⟨closedBall_subset_closedBall hle h1, ?_⟩
    exact (ball_subset_ball (inv_anti₀ (by positivity) hle)).trans h2
  have hKn_union : ⋃ n, Kn n = Ω := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩; exact hKn_sub_Ω n hx
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (dist x y₀)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hr
      set n : ℕ := max n₁ n₂
      refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · simp only [mem_closedBall]
        have : (n₁ : ℝ) ≤ (n : ℝ) + 1 := by
          have : n₁ ≤ n := le_max_left _ _
          linarith [Nat.cast_le (α := ℝ).mpr this]
        linarith
      · have hle : ((n : ℝ) + 1)⁻¹ ≤ r := by
          have h1 : (n₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have : n₂ ≤ n := le_max_right _ _
            exact_mod_cast Nat.add_le_add_right this 1
          exact (inv_anti₀ (by positivity) h1).trans (by simpa [one_div] using hn₂.le)
        exact (ball_subset_ball hle).trans hball
  have hμ_Ω : μ Ω = 1 := by
    have h1 := measure_add_measure_compl hΩ_open.measurableSet (μ := μ)
    rw [hμ_Ωc, add_zero, hprob.measure_univ] at h1
    exact h1
  have hμ_Kn_tendsto : Tendsto (fun n ↦ μ.real (Kn n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦ μ (Kn n)) atTop (nhds (μ (⋃ n, Kn n))) :=
      tendsto_measure_iUnion_atTop hKn_mono
    rw [hKn_union, hμ_Ω] at h1
    have h2 := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
    simpa [Measure.real, Function.comp_def] using h2
  have htail_tendsto : Tendsto (fun n ↦ ∫ x in (Kn n)ᶜ, f x ^ 2 ∂μ) atTop (nhds 0) := by
    have heq : ∀ n, ∫ x in (Kn n)ᶜ, f x ^ 2 ∂μ =
        ∫ x, (Kn n)ᶜ.indicator (fun y ↦ f y ^ 2) x ∂μ := fun n ↦
      (integral_indicator (hKn_closed n).isOpen_compl.measurableSet).symm
    simp_rw [heq]
    have hf2_int : Integrable (fun x ↦ f x ^ 2) μ := hf2.integrable_sq
    have hlim : Tendsto (fun n ↦ ∫ x, (Kn n)ᶜ.indicator (fun y ↦ f y ^ 2) x ∂μ) atTop
        (nhds (∫ _x, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
        (fun n ↦ hf2_int.aestronglyMeasurable.indicator (hKn_closed n).isOpen_compl.measurableSet)
        hf2_int (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · by_cases hx : x ∈ (Kn n)ᶜ
        · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ_Ωc] with x hx_not_compl
        have hxΩ : x ∈ Ω := not_not.mp hx_not_compl
        rw [← hKn_union, mem_iUnion] at hxΩ
        obtain ⟨N, hN⟩ := hxΩ
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hxn : x ∈ Kn n := hKn_mono hn hN
        rw [indicator_of_notMem (by simpa using hxn)]
    simpa using hlim
  have hev1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ μ.real (Kn n) :=
    (hμ_Kn_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hev2 : ∀ᶠ n in atTop, (∫ x in (Kn n)ᶜ, f x ^ 2 ∂μ) < ε :=
    htail_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
  set K : Set E := Kn N
  have hK_comp : IsCompact K := hKn_comp N
  have hK_meas : MeasurableSet K := (hKn_closed N).measurableSet
  have hK_conv : Convex ℝ K := hKn_conv N
  have hK_sub_Ω : K ⊆ Ω := hKn_sub_Ω N
  have hK_pos : 0 < μ.real K := by linarith
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hK_pos
  have hU0_cont_Ω : ContinuousOn (fun x ↦ -Real.log (ρ x)) Ω :=
    (hU0_conv.subset interior_subset hΩ_conv).continuousOn hΩ_open
  have hρ_cont_Ω : ContinuousOn ρ Ω := by
    have h1 : ContinuousOn (fun x ↦ Real.exp (-(-Real.log (ρ x)))) Ω :=
      (Real.continuous_exp.comp continuous_neg).comp_continuousOn hU0_cont_Ω
    refine h1.congr fun x hx ↦ ?_
    have hxS : 0 < ρ x := interior_subset hx
    simp [Real.exp_log hxS]
  have hρ_cont_K : ContinuousOn ρ K := hρ_cont_Ω.mono hK_sub_Ω
  obtain ⟨x_min, hx_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hρ_cont_K
  obtain ⟨x_max, hx_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hρ_cont_K
  set cK : ℝ := ρ x_min
  set MK : ℝ := ρ x_max
  have hcK_pos : 0 < cK := interior_subset (hK_sub_Ω hx_min)
  have hMK_pos : 0 < MK := interior_subset (hK_sub_Ω hx_max)
  have hvolK_pos : 0 < volume.real K := by
    by_contra hle; push Not at hle
    have hvol0 : volume K = 0 := by
      have h1 : volume.real K = 0 := le_antisymm hle ENNReal.toReal_nonneg
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h1
      exact h1.resolve_right hK_comp.measure_lt_top.ne
    have hμK0 : μ K = 0 := by
      rw [hμρ, withDensity_apply _ hK_meas]
      simp [Measure.restrict_eq_zero.mpr hvol0]
    simp [Measure.real, hμK0] at hK_pos
  set D : ℝ := 2 * ((N : ℝ) + 1)
  have hD_pos : 0 < D := by positivity
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ D := fun x hx y hy ↦ by
    have hx' : ‖x - y₀‖ ≤ (N : ℝ) + 1 := by simpa [dist_eq_norm] using hx.1
    have hy' : ‖y - y₀‖ ≤ (N : ℝ) + 1 := by simpa [dist_eq_norm] using hy.1
    calc ‖y - x‖ = ‖(y - y₀) - (x - y₀)‖ := by congr 1; abel
      _ ≤ ‖y - y₀‖ + ‖x - y₀‖ := norm_sub_le _ _
      _ ≤ D := by linarith
  set C : ℝ := (μ.real K)⁻¹ * MK ^ 2 * D ^ 2 * (2 : ℝ) ^ Module.finrank ℝ E *
    volume.real K * cK⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨K, C, hK_comp, hK_meas, hC_pos, hN1, hN2, fun w hw hwc ↦
    poincare_on_compact_convex hρm hρnn hμρ hK_comp hK_meas hK_conv hK_pos
      hcK_pos hMK_pos hD_pos (fun x hx ↦ hmin hx) (fun x hx ↦ hmax hx) hdiam hw hwc⟩

/-! ### 3. Moreau–Yosida Inf-Convolution and Smooth Log-Concave Approximation -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma moreau_lower_bound {A B lam : ℝ} (hB : 0 < B)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {x₀ x y : E} {u : ℝ}
    (hu : -Real.log A + B * ‖y - x₀‖ ≤ u) :
    -Real.log A - B ^ 2 / 2 + B * ‖x - x₀‖ ≤
      u + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ∧
    -Real.log A - B ^ 2 / 2 + B * ‖x - x₀‖ ≤
      u + (2 * lam)⁻¹ * ‖x - y‖ ^ 2 := by
  have htri : ‖x - x₀‖ ≤ ‖y - x₀‖ + ‖x - y‖ := by
    calc ‖x - x₀‖ = ‖(y - x₀) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x - y‖ := norm_add_le _ _
  have hsq : 0 ≤ (‖x - y‖ - B) ^ 2 / 2 := by positivity
  have h1 : -Real.log A - B ^ 2 / 2 + B * ‖x - x₀‖ ≤ u + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htri hB.le, hu, hsq]
  have hinv : (1 / 2 : ℝ) ≤ (2 * lam)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  exact ⟨h1, by nlinarith [h1, mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖x - y‖)]⟩

/-- **Smooth log-concave approximation via Moreau–Yosida regularization**: every log-concave
probability measure $\mu$ on $E$ admits a nonnegative measurable density $\rho \in L^1(\mathrm{d}x)$
such that for every $\varepsilon > 0$ there exist a smooth convex potential $V \in C^\infty(E)$
and $\eta \in [0, \varepsilon)$ with probability density $p(x) = \mathrm{e}^{-V(x)}$ satisfying
$\rho(x) \le (1 + \eta)\,p(x)$ for all $x \in E$ and $\int |p - \rho| \le 2\eta$. -/
theorem exists_smooth_logConcave_approx {μ : Measure E} (hlc : IsLogConcaveMeasure μ) :
    ∃ ρ : E → ℝ,
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      Integrable ρ volume ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (V : E → ℝ) (η : ℝ),
          ContDiff ℝ ∞ V ∧ ConvexOn ℝ Set.univ V ∧
          IsProbabilityMeasure
            (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) ∧
          Integrable (fun x ↦ Real.exp (-V x)) volume ∧
          0 ≤ η ∧ η < ε ∧
          (∀ x : E, ρ x ≤ (1 + η) * Real.exp (-V x)) ∧
          ∫ x, |Real.exp (-V x) - ρ x| ≤ 2 * η := by
  obtain ⟨ρ, x₀, A, B, hρm, hρnn, hA, hB, hρle, hμρ, hρint, hρ1,
    hS_conv, hU0_conv, hΩ_ne, _hμ_Ωc⟩ := exists_real_logConcave_density hlc
  set S : Set E := {x : E | 0 < ρ x}
  set Ω : Set E := interior S
  set U0 : E → ℝ := fun x ↦ -Real.log (ρ x)
  have hS_ne : S.Nonempty := hΩ_ne.mono interior_subset
  have hU0_lb : ∀ y ∈ S, -Real.log A + B * ‖y - x₀‖ ≤ U0 y := fun y hy ↦ by
    have hlog := Real.log_le_log hy (hρle y)
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp [U0]; linarith
  set L0 : E → ℝ := fun x ↦ -Real.log A - B ^ 2 / 2 + B * ‖x - x₀‖
  set G : E → ℝ := fun x ↦ (A * Real.exp (B ^ 2 / 2)) * Real.exp (-(B * ‖x - x₀‖))
  have hG_int : Integrable G volume := by
    have hbase : Integrable (fun x : E ↦ Real.exp (-(B * ‖x‖))) volume :=
      TauCeti.integrable_exp_neg_mul_norm volume hB
    exact (hbase.comp_sub_right x₀).const_mul (A * Real.exp (B ^ 2 / 2))
  have hG_eq : ∀ x, Real.exp (-L0 x) = G x := fun x ↦ by
    dsimp [L0, G]
    rw [show -(-Real.log A - B ^ 2 / 2 + B * ‖x - x₀‖) =
      Real.log A + B ^ 2 / 2 + -(B * ‖x - x₀‖) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hA]
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hlam_le1 : ∀ n, lam n ≤ 1 := fun n ↦ by
    dsimp [lam]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  set Un : ℕ → E → ℝ := fun n x ↦
    sInf ((fun y : E ↦ U0 y + (2 * lam n)⁻¹ * ‖x - y‖ ^ 2) '' S)
  have hUn_bdd : ∀ n x, BddBelow ((fun y : E ↦ U0 y + (2 * lam n)⁻¹ * ‖x - y‖ ^ 2) '' S) :=
    fun n x ↦ ⟨L0 x, by
      rintro _ ⟨y, hy, rfl⟩
      exact (moreau_lower_bound hB (hlam_pos n) (hlam_le1 n) (hU0_lb y hy)).2⟩
  have hUn_ge_L0 : ∀ n x, L0 x ≤ Un n x := fun n x ↦
    le_csInf (hS_ne.image _) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (moreau_lower_bound hB (hlam_pos n) (hlam_le1 n) (hU0_lb y hy)).2)
  have hUn_le_U0 : ∀ n x, x ∈ S → Un n x ≤ U0 x := fun n x hx ↦
    (csInf_le (hUn_bdd n x) ⟨x, hx, rfl⟩).trans_eq (by simp)
  have hUn_conv : ∀ n, ConvexOn ℝ Set.univ (Un n) := fun n ↦ by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne.image _) (lt_add_of_pos_right (Un n x₁) hδ)
    obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hlt₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne.image _) (lt_add_of_pos_right (Un n x₂) hδ)
    set y : E := a • y₁ + b • y₂
    have hyS : y ∈ S := hS_conv hy₁ hy₂ ha hb hab
    have hU0_y : U0 y ≤ a * U0 y₁ + b * U0 y₂ := by
      simpa [smul_eq_mul] using hU0_conv.2 hy₁ hy₂ ha hb hab
    have hnorm_sq : ‖(a • x₁ + b • x₂) - y‖ ^ 2 ≤
        a * ‖x₁ - y₁‖ ^ 2 + b * ‖x₂ - y₂‖ ^ 2 := by
      have heq : (a • x₁ + b • x₂) - y = a • (x₁ - y₁) + b • (x₂ - y₂) := by
        dsimp [y]; rw [smul_sub, smul_sub]; abel
      rw [heq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial,
        mul_pow, mul_pow]
      have hcs : ⟪x₁ - y₁, x₂ - y₂⟫ ≤ (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2) / 2 := by
        have h1 : ⟪x₁ - y₁, x₂ - y₂⟫ ≤ ‖x₁ - y₁‖ * ‖x₂ - y₂‖ :=
          real_inner_le_norm _ _
        nlinarith [sq_nonneg (‖x₁ - y₁‖ - ‖x₂ - y₂‖)]
      have hmul_cs : 2 * (a * (b * ⟪x₁ - y₁, x₂ - y₂⟫)) ≤
          a * b * (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2) := by
        nlinarith [mul_nonneg ha hb, hcs]
      have ha2 : a ^ 2 + a * b = a := by nlinarith
      have hb2 : b ^ 2 + a * b = b := by nlinarith
      nlinarith [hmul_cs, ha2, hb2]
    have hle_y : Un n (a • x₁ + b • x₂) ≤ U0 y + (2 * lam n)⁻¹ * ‖(a • x₁ + b • x₂) - y‖ ^ 2 :=
      csInf_le (hUn_bdd n _) ⟨y, hyS, rfl⟩
    have hc_pos : 0 ≤ (2 * lam n)⁻¹ := by positivity
    calc Un n (a • x₁ + b • x₂)
        ≤ a * (U0 y₁ + (2 * lam n)⁻¹ * ‖x₁ - y₁‖ ^ 2) +
            b * (U0 y₂ + (2 * lam n)⁻¹ * ‖x₂ - y₂‖ ^ 2) := by
          nlinarith [hle_y, hU0_y, mul_le_mul_of_nonneg_left hnorm_sq hc_pos]
      _ ≤ a * (Un n x₁ + δ) + b * (Un n x₂ + δ) := by
          nlinarith [mul_le_mul_of_nonneg_left hlt₁.le ha, mul_le_mul_of_nonneg_left hlt₂.le hb]
      _ = a * Un n x₁ + b * Un n x₂ + δ := by nlinarith
  have hUn_cont : ∀ n, Continuous (Un n) := fun n ↦
    continuousOn_univ.mp ((hUn_conv n).continuousOn isOpen_univ)
  have hUn_semiconcave : ∀ n x h,
      (Un n (x + h) + Un n (x - h)) / 2 ≤ Un n x + (2 * lam n)⁻¹ * ‖h‖ ^ 2 := fun n x h ↦ by
    have hbound : ∀ r ∈ (fun y : E ↦ U0 y + (2 * lam n)⁻¹ * ‖x - y‖ ^ 2) '' S,
        (Un n (x + h) + Un n (x - h)) / 2 - (2 * lam n)⁻¹ * ‖h‖ ^ 2 ≤ r := by
      rintro _ ⟨y, hy, rfl⟩
      have hplus : Un n (x + h) ≤ U0 y + (2 * lam n)⁻¹ * ‖(x + h) - y‖ ^ 2 :=
        csInf_le (hUn_bdd n _) ⟨y, hy, rfl⟩
      have hminus : Un n (x - h) ≤ U0 y + (2 * lam n)⁻¹ * ‖(x - h) - y‖ ^ 2 :=
        csInf_le (hUn_bdd n _) ⟨y, hy, rfl⟩
      have hpar : ‖(x + h) - y‖ ^ 2 + ‖(x - h) - y‖ ^ 2 = 2 * ‖x - y‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
        have h1 : (x + h) - y = (x - y) + h := by abel
        have h2 : (x - h) - y = (x - y) - h := by abel
        have ha := norm_add_sq_real (x - y) h
        have hb := norm_sub_sq_real (x - y) h
        rw [h1, h2]
        linarith
      have hpar' : (2 * lam n)⁻¹ * ‖(x + h) - y‖ ^ 2 + (2 * lam n)⁻¹ * ‖(x - h) - y‖ ^ 2 =
          (2 * lam n)⁻¹ * (2 * ‖x - y‖ ^ 2 + 2 * ‖h‖ ^ 2) := by
        rw [← mul_add, hpar]
      linarith
    have hinf := le_csInf (hS_ne.image _) hbound
    linarith
  set φn : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨lam n / 2, lam n, half_pos (hlam_pos n), half_lt_self (hlam_pos n)⟩
  set ψn : ℕ → E → ℝ := fun n ↦ (φn n).normed volume
  set Utn : ℕ → E → ℝ := fun n ↦ ψn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Un n
  have hUtn_smooth : ∀ n, ContDiff ℝ ∞ (Utn n) := fun n ↦
    (φn n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φn n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞)))
      (hUn_cont n).locallyIntegrable
  have hUtn_eq : ∀ n x, Utn n x = ∫ t, ψn n t * Un n (x - t) := fun n x ↦ by
    simp [Utn, MeasureTheory.convolution_def]
  have hUtn_int_sub : ∀ n x, Integrable (fun t ↦ ψn n t * Un n (x - t)) volume := fun n x ↦ by
    have hcont : Continuous (fun t ↦ ψn n t * Un n (x - t)) :=
      (φn n).continuous_normed.mul ((hUn_cont n).comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun t ↦ ψn n t * Un n (x - t)) :=
      (φn n).hasCompactSupport_normed.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hUtn_int_add : ∀ n x, Integrable (fun t ↦ ψn n t * Un n (x + t)) volume := fun n x ↦ by
    have hcont : Continuous (fun t ↦ ψn n t * Un n (x + t)) :=
      (φn n).continuous_normed.mul ((hUn_cont n).comp (continuous_const.add continuous_id))
    have hcs : HasCompactSupport (fun t ↦ ψn n t * Un n (x + t)) :=
      (φn n).hasCompactSupport_normed.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hUtn_conv : ∀ n, ConvexOn ℝ Set.univ (Utn n) := fun n ↦ by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul, hUtn_eq, hUtn_eq, hUtn_eq,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hUtn_int_sub n x₁).const_mul a) ((hUtn_int_sub n x₂).const_mul b)]
    refine integral_mono (hUtn_int_sub n (a • x₁ + b • x₂))
      (((hUtn_int_sub n x₁).const_mul a).add ((hUtn_int_sub n x₂).const_mul b)) fun t ↦ ?_
    have hpt : (a • x₁ + b • x₂) - t = a • (x₁ - t) + b • (x₂ - t) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hpt]
    have hcvx := (hUn_conv n).2 (mem_univ (x₁ - t)) (mem_univ (x₂ - t)) ha hb hab
    rw [smul_eq_mul, smul_eq_mul] at hcvx
    have hψnn : 0 ≤ ψn n t := (φn n).nonneg_normed t
    nlinarith [mul_le_mul_of_nonneg_left hcvx hψnn]
  have hUtn_symm : ∀ n x,
      Utn n x = ∫ t, ψn n t * ((Un n (x + t) + Un n (x - t)) / 2) := fun n x ↦ by
    have hneg : ∫ t, ψn n t * Un n (x + t) = ∫ t, ψn n t * Un n (x - t) := by
      rw [← integral_neg_eq_self (fun t ↦ ψn n t * Un n (x - t)) volume]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [ψn, (φn n).normed_neg, sub_neg_eq_add]
    have hsum : ∫ t, ψn n t * ((Un n (x + t) + Un n (x - t)) / 2) =
        ((∫ t, ψn n t * Un n (x + t)) + (∫ t, ψn n t * Un n (x - t))) / 2 := by
      have heq : (fun t ↦ ψn n t * ((Un n (x + t) + Un n (x - t)) / 2)) =
          fun t ↦ (ψn n t * Un n (x + t) + ψn n t * Un n (x - t)) / 2 := by ext t; ring
      rw [heq, integral_div, integral_add (hUtn_int_add n x) (hUtn_int_sub n x)]
    rw [hsum, hneg, hUtn_eq]; ring
  have hUtn_ge_Un : ∀ n x, Un n x ≤ Utn n x := fun n x ↦ by
    rw [hUtn_symm]
    have h1 : Un n x = ∫ t, ψn n t * Un n x := by
      rw [integral_mul_const, (φn n).integral_normed, one_mul]
    rw [h1]
    have hint_sym : Integrable (fun t ↦ ψn n t * ((Un n (x + t) + Un n (x - t)) / 2)) volume := by
      have heq : (fun t ↦ ψn n t * ((Un n (x + t) + Un n (x - t)) / 2)) =
          fun t ↦ (ψn n t * Un n (x + t) + ψn n t * Un n (x - t)) / 2 := by ext t; ring
      rw [heq]; exact ((hUtn_int_add n x).add (hUtn_int_sub n x)).div_const 2
    refine integral_mono ((φn n).integrable_normed.mul_const (Un n x)) hint_sym fun t ↦ ?_
    have hmid := (hUn_conv n).2 (mem_univ (x + t)) (mem_univ (x - t))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • (x + t) + (1 / 2 : ℝ) • (x - t) = x := by
      rw [smul_add, smul_sub]; module
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hmid
    have hmid' : Un n x ≤ (Un n (x + t) + Un n (x - t)) / 2 := by linarith
    exact mul_le_mul_of_nonneg_left hmid' ((φn n).nonneg_normed t)
  have hUtn_le_Un : ∀ n x, Utn n x ≤ Un n x + lam n / 2 := fun n x ↦ by
    rw [hUtn_symm]
    have h1 : Un n x + lam n / 2 = ∫ t, ψn n t * (Un n x + lam n / 2) := by
      rw [integral_mul_const, (φn n).integral_normed, one_mul]
    rw [h1]
    have hint_sym : Integrable (fun t ↦ ψn n t * ((Un n (x + t) + Un n (x - t)) / 2)) volume := by
      have heq : (fun t ↦ ψn n t * ((Un n (x + t) + Un n (x - t)) / 2)) =
          fun t ↦ (ψn n t * Un n (x + t) + ψn n t * Un n (x - t)) / 2 := by ext t; ring
      rw [heq]; exact ((hUtn_int_add n x).add (hUtn_int_sub n x)).div_const 2
    refine integral_mono hint_sym ((φn n).integrable_normed.mul_const _) fun t ↦ ?_
    by_cases ht : t ∈ Function.support (ψn n)
    · rw [(φn n).support_normed_eq] at ht
      have htnorm : ‖t‖ < lam n := by simpa [φn, Metric.mem_ball, dist_zero_right] using ht
      have hsc := hUn_semiconcave n x t
      have hsq : (2 * lam n)⁻¹ * ‖t‖ ^ 2 ≤ lam n / 2 := by
        have hpos := hlam_pos n
        have h1 : ‖t‖ ^ 2 ≤ (lam n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htnorm.le 2
        calc (2 * lam n)⁻¹ * ‖t‖ ^ 2 ≤ (2 * lam n)⁻¹ * (lam n) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = lam n / 2 := by field_simp [hpos.ne']
      exact mul_le_mul_of_nonneg_left (hsc.trans (by linarith)) ((φn n).nonneg_normed t)
    · simp only [Function.mem_support, not_not] at ht
      simp [ht]
  set qn : ℕ → E → ℝ := fun n x ↦ Real.exp (-Utn n x)
  have hqn_dom : ∀ n x, ‖qn n x‖ ≤ G x := fun n x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← hG_eq x]
    exact Real.exp_le_exp.mpr (neg_le_neg ((hUn_ge_L0 n x).trans (hUtn_ge_Un n x)))
  have hqn_int : ∀ n, Integrable (qn n) volume := fun n ↦
    hG_int.mono' (Real.continuous_exp.comp (hUtn_smooth n).continuous.neg).aestronglyMeasurable
      (ae_of_all _ (hqn_dom n))
  have hρ_le_qn : ∀ n x, ρ x ≤ Real.exp (lam n / 2) * qn n x := fun n x ↦ by
    by_cases hxS : x ∈ S
    · have h1 : Utn n x ≤ U0 x + lam n / 2 :=
        (hUtn_le_Un n x).trans (by linarith [hUn_le_U0 n x hxS])
      have h2 : -U0 x ≤ lam n / 2 + -Utn n x := by linarith
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_add] at h3
      have h4 : Real.exp (-U0 x) = ρ x := by dsimp [U0]; rw [neg_neg, Real.exp_log hxS]
      simpa [qn, h4] using h3
    · have hρ0 : ρ x = 0 := by
        simp only [S, mem_ofPred_eq, not_lt] at hxS
        exact le_antisymm hxS (hρnn x)
      rw [hρ0]; positivity
  have hqn_ae_tendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ qn n x) atTop (nhds (ρ x)) := by
    have hfr : volume (frontier S) = 0 := hS_conv.addHaar_frontier (μ := (volume : Measure E))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfr] with x hx_not_fr
    by_cases hx_cl : x ∈ closure S
    · have hxΩ : x ∈ Ω := by
        by_contra hnot
        exact hx_not_fr ⟨hx_cl, hnot⟩
      have hU0_cont_Ω : ContinuousOn U0 Ω :=
        (hU0_conv.subset interior_subset hS_conv.interior).continuousOn isOpen_interior
      have hUtn_lim : Tendsto (fun n ↦ Utn n x) atTop (nhds (U0 x)) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        have hnhds := (hU0_cont_Ω x hxΩ).continuousAt (isOpen_interior.mem_nhds hxΩ)
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hnhds (τ / 2) (half_pos hτ)
        have hlam_tend : Tendsto (fun n ↦ lam n / 2) atTop (nhds 0) := by
          simpa [lam, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlam_tend (τ / 2) (half_pos hτ))
        have hgrow : Tendsto (fun n ↦ L0 x + ((2 * lam n)⁻¹ - 1 / 2) * δ ^ 2) atTop atTop := by
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2 - 1 / 2) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
              (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun n : ℕ ↦ L0 x + (((n : ℝ) + 1) / 2 - 1 / 2) * δ ^ 2)
              atTop atTop :=
            tendsto_const_nhds.add_atTop (h1.atTop_mul_const (sq_pos_of_pos hδ))
          refine h2.congr fun n ↦ ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          dsimp [lam]
          field_simp [hpos.ne']
        obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp hgrow (U0 x - τ / 2)).exists_forall_of_atTop
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have h1 : lam n / 2 < τ / 2 := by
          have h1' := hN₁ n (le_trans (le_max_left _ _) hn)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (half_pos (hlam_pos n))] at h1'
        have h2 : U0 x - τ / 2 ≤ L0 x + ((2 * lam n)⁻¹ - 1 / 2) * δ ^ 2 :=
          hN₂ n (le_trans (le_max_right _ _) hn)
        have hlow : U0 x - τ / 2 ≤ Un n x := by
          refine le_csInf (hS_ne.image _) ?_
          rintro _ ⟨y, hyS, rfl⟩
          by_cases hyd : dist y x < δ
          · have hclose := hδ_ball hyd
            rw [Real.dist_eq] at hclose
            have h3 : U0 x - τ / 2 ≤ U0 y := by linarith [(abs_lt.mp hclose).1]
            have h4 : 0 ≤ (2 * lam n)⁻¹ * ‖x - y‖ ^ 2 := by positivity
            linarith
          · push Not at hyd
            have hnorm_ge : δ ≤ ‖x - y‖ := by
              rw [dist_comm, dist_eq_norm] at hyd; exact hyd
            have hL0 : L0 x ≤ U0 y + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
              (moreau_lower_bound (x := x) hB (hlam_pos n) (hlam_le1 n) (hU0_lb y hyS)).1
            have hcoeff : 0 ≤ (2 * lam n)⁻¹ - 1 / 2 := by
              have hinv : (1 / 2 : ℝ) ≤ (2 * lam n)⁻¹ := by
                rw [one_div]; exact inv_anti₀ (by positivity) (by linarith [hlam_le1 n])
              linarith
            have hsq_ge : δ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hδ.le hnorm_ge 2
            have hmul : ((2 * lam n)⁻¹ - 1 / 2) * δ ^ 2 ≤
                ((2 * lam n)⁻¹ - 1 / 2) * ‖x - y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_ge hcoeff
            have hdist : ((2 * lam n)⁻¹ - 1 / 2) * ‖x - y‖ ^ 2 =
                (2 * lam n)⁻¹ * ‖x - y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by ring
            linarith
        have hup : Utn n x ≤ U0 x + lam n / 2 :=
          (hUtn_le_Un n x).trans (by linarith [hUn_le_U0 n x (interior_subset hxΩ)])
        have hlow' : U0 x - τ / 2 ≤ Utn n x := hlow.trans (hUtn_ge_Un n x)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hlim := (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hUtn_lim
      have hexp : Real.exp (-U0 x) = ρ x := by
        dsimp [U0]; rw [neg_neg, Real.exp_log (interior_subset hxΩ)]
      simpa [qn, hexp, Function.comp_def] using hlim
    · have hx_not_S : x ∉ S := fun hxS ↦ hx_cl (subset_closure hxS)
      have hρ0 : ρ x = 0 := by
        simp only [S, mem_ofPred_eq, not_lt] at hx_not_S
        exact le_antisymm hx_not_S (hρnn x)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx_cl
      have hUtn_top : Tendsto (fun n ↦ Utn n x) atTop atTop := by
        have hgrow : Tendsto (fun n ↦ L0 x + ((2 * lam n)⁻¹ - 1 / 2) * δ ^ 2) atTop atTop := by
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2 - 1 / 2) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
              (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun n : ℕ ↦ L0 x + (((n : ℝ) + 1) / 2 - 1 / 2) * δ ^ 2)
              atTop atTop :=
            tendsto_const_nhds.add_atTop (h1.atTop_mul_const (sq_pos_of_pos hδ))
          refine h2.congr fun n ↦ ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          dsimp [lam]
          field_simp [hpos.ne']
        refine tendsto_atTop_mono (fun n ↦ ?_) hgrow
        refine (le_csInf (hS_ne.image _) ?_).trans (hUtn_ge_Un n x)
        rintro _ ⟨y, hyS, rfl⟩
        have hyd : δ ≤ ‖x - y‖ := by
          by_contra hlt; push Not at hlt
          have hy_ball : y ∈ ball x δ := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt
          exact hball hy_ball (subset_closure hyS)
        have hL0 : L0 x ≤ U0 y + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
          (moreau_lower_bound (x := x) hB (hlam_pos n) (hlam_le1 n) (hU0_lb y hyS)).1
        have hcoeff : 0 ≤ (2 * lam n)⁻¹ - 1 / 2 := by
          have hinv : (1 / 2 : ℝ) ≤ (2 * lam n)⁻¹ := by
            rw [one_div]; exact inv_anti₀ (by positivity) (by linarith [hlam_le1 n])
          linarith
        have hmul : ((2 * lam n)⁻¹ - 1 / 2) * δ ^ 2 ≤ ((2 * lam n)⁻¹ - 1 / 2) * ‖x - y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hyd 2) hcoeff
        have hdist : ((2 * lam n)⁻¹ - 1 / 2) * ‖x - y‖ ^ 2 =
            (2 * lam n)⁻¹ * ‖x - y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by ring
        linarith
      rw [hρ0]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hUtn_top)
  set Zn : ℕ → ℝ := fun n ↦ ∫ x, qn n x
  have hZn_tendsto : Tendsto Zn atTop (nhds 1) := by
    rw [← hρ1]
    exact tendsto_integral_of_dominated_convergence G
      (fun n ↦ (hqn_int n).aestronglyMeasurable) hG_int
      (fun n ↦ ae_of_all _ (hqn_dom n)) hqn_ae_tendsto
  have hZn_ge : ∀ n, 1 ≤ Zn n * Real.exp (lam n / 2) := fun n ↦ by
    have h1 : ∫ x, ρ x ≤ ∫ x, Real.exp (lam n / 2) * qn n x :=
      integral_mono hρint ((hqn_int n).const_mul _) (hρ_le_qn n)
    rw [hρ1, integral_const_mul, mul_comm] at h1
    exact h1
  have hZn_pos : ∀ n, 0 < Zn n := fun n ↦ by
    have h1 := hZn_ge n
    have hexp : 0 < Real.exp (lam n / 2) := Real.exp_pos _
    nlinarith
  set ηn : ℕ → ℝ := fun n ↦ Zn n * Real.exp (lam n / 2) - 1
  have hηn_nonneg : ∀ n, 0 ≤ ηn n := fun n ↦ sub_nonneg.mpr (hZn_ge n)
  have hηn_tendsto : Tendsto ηn atTop (nhds 0) := by
    have hlam0 : Tendsto (fun n ↦ lam n / 2) atTop (nhds 0) := by
      simpa [lam, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    have hexp1 : Tendsto (fun n ↦ Real.exp (lam n / 2)) atTop (nhds 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hlam0
    simpa [ηn] using (hZn_tendsto.mul hexp1).sub_const 1
  refine ⟨ρ, hρm, hρnn, hμρ, hρint, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hηn_tendsto.eventually (gt_mem_nhds hε)).exists
  set V : E → ℝ := fun x ↦ Utn n x + Real.log (Zn n)
  set p : E → ℝ := fun x ↦ Real.exp (-V x)
  have hp_eq : ∀ x, p x = (Zn n)⁻¹ * qn n x := fun x ↦ by
    dsimp [p, V, qn]
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (Zn n)), Real.exp_log (hZn_pos n), mul_comm]
  have hp_int : Integrable p volume := by
    simpa [funext hp_eq] using (hqn_int n).const_mul (Zn n)⁻¹
  have hp_one : ∫ x, p x = 1 := by
    rw [show p = fun x ↦ (Zn n)⁻¹ * qn n x from funext hp_eq, integral_const_mul]
    exact inv_mul_cancel₀ (hZn_pos n).ne'
  have hν_prob : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hp_one, ENNReal.ofReal_one]
  have hV_smooth : ContDiff ℝ ∞ V := (hUtn_smooth n).add contDiff_const
  have hV_conv : ConvexOn ℝ Set.univ V := (hUtn_conv n).add (convexOn_const _ convex_univ)
  have hρ_le_p : ∀ x, ρ x ≤ (1 + ηn n) * p x := fun x ↦ by
    rw [hp_eq]
    have hcoeff : (1 + ηn n) * (Zn n)⁻¹ = Real.exp (lam n / 2) := by
      dsimp [ηn]; field_simp [(hZn_pos n).ne']; ring
    rw [← mul_assoc, hcoeff]
    exact hρ_le_qn n x
  have hL1_le : ∫ x, |p x - ρ x| ≤ 2 * ηn n := by
    set r : E → ℝ := fun x ↦ (1 + ηn n) * p x - ρ x
    have hr_int : Integrable r volume := (hp_int.const_mul (1 + ηn n)).sub hρint
    have hr_nonneg : ∀ x, 0 ≤ r x := fun x ↦ sub_nonneg.mpr (hρ_le_p x)
    have hpt : ∀ x, |p x - ρ x| ≤ r x + ηn n * p x := fun x ↦ by
      have heq : p x - ρ x = r x - ηn n * p x := by dsimp [r]; ring
      rw [heq]
      calc |r x - ηn n * p x| ≤ |r x| + |ηn n * p x| := abs_sub _ _
        _ = r x + ηn n * p x := by
          rw [abs_of_nonneg (hr_nonneg x),
            abs_of_nonneg (mul_nonneg (hηn_nonneg n) (Real.exp_pos _).le)]
    have h1 : ∫ x, |p x - ρ x| ≤ ∫ x, (r x + ηn n * p x) :=
      integral_mono (hp_int.sub hρint).abs (hr_int.add (hp_int.const_mul (ηn n))) hpt
    have h2 : ∫ x, (r x + ηn n * p x) = 2 * ηn n := by
      rw [integral_add hr_int (hp_int.const_mul (ηn n)),
        integral_sub (hp_int.const_mul (1 + ηn n)) hρint,
        integral_const_mul, integral_const_mul, hp_one, hρ1]
      ring
    linarith
  exact ⟨V, ηn n, hV_smooth, hV_conv, hν_prob, hp_int, hηn_nonneg n, hn, hρ_le_p, hL1_le⟩

end LogConcaveApprox

end PaperLib.MeasureTheory
