module

public import PaperLib.Probability.SingularSPDE.TorusBesov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Periodic Space-Time White Noise, Parabolic Mollifiers, Walsh Integrals, and Classical SPDEs

Foundations (under standard Lean axioms) for periodic space-time white noise on $\mathbb{R} \times
\mathbb{T}^d$,
parabolic and spatially-even mollifiers, smooth modifications of mollified white noise, periodic
Walsh integration, mild multiplicative SHE on $\mathbb{T}^1$, classical renormalized $\Phi^4_3$
and 1D KPZ PDEs with the exact Cole–Hopf equivalence, and sharpness counterexamples.

## Main declarations

* Parabolic mollifiers: `IsParabolicMollifier`, `IsSpatiallyEvenMollifier`, `parabolicRescale`,
  `parabolicRescale_integral_eq_one`, `exists_isSpatiallyEvenMollifier`,
  `exists_not_isSpatiallyEvenMollifier`,
  `exists_isParabolicMollifier_not_isSpatiallyEvenMollifier`.
* Periodic white noise & smooth modifications: `torusQuotient`, `torusLift`,
  `torusSpaceTimeMeasure`, `IsTorusSpaceTimeWhiteNoise`, `torusPeriodizedKernel`,
  `IsSmoothMollifiedWhiteNoiseFor`, `IsSmoothMollifiedWhiteNoiseFor.ae_forall_eq`,
  `exists_isTorusSpaceTimeWhiteNoise_nontrivial`,
  `exists_isSmoothMollifiedWhiteNoiseFor_nontrivial`.
* Periodic 1D heat kernel, Walsh integral & mild SHE: `torusHeatKernel1D`, `torusHeatFlow1D`,
  `torusWalshPredictableSubspace`, `IsTorusPredictableWalshIntegrand`, `IsTorusWalshIntegralFor`,
  `torusSheMildIntegrand`, `IsMildTorusMultiplicativeSheFor`,
  `IsMildTorusMultiplicativeSheSolution`, `IsUniqueMildTorusMultiplicativeSheSolution`.
* Classical $\Phi^4_3$ & 1D KPZ PDEs and Cole–Hopf: `torusPartialDeriv`, `torusFunLaplacian`,
  `phiFourCounterterm`, `kpzCounterterm`, `IsClassicalPhiFourSolution`,
  `IsClassicalLinearHeatSolution`, `IsClassicalKpzSolution`,
  `isClassicalKpzSolution_iff_exp_heat`, `exp_isClassicalHeat_of_isClassicalKpzSolution`,
  `isClassicalPhiFourSolution_zero`, `isClassicalKpzSolution_linear_drift`.
* Errata & sharpness witnesses: `kpzZeroSpikeFun`, `kpzZeroSpikeFun_ae_eq_zero`,
  `torusDistribution_ofRealFun_kpzZeroSpikeFun`, `memTorusBesovHolder_kpzZeroSpikeFun`,
  `not_continuous_kpzZeroSpikeFun`, `exp_kpzZeroSpikeFun_zero_ne_one`,
  `not_exists_isClassicalKpzSolution_kpzZeroSpikeFun`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Parabolic and spatially-even space-time mollifiers -/

/-- Smooth compactly supported unit-integral mollifier on $\mathbb{R} \times \mathbb{R}^d$. -/
def IsParabolicMollifier (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∫ tx : ℝ × (Fin d → ℝ), ρ tx) = 1

/-- Defining characterization of `IsParabolicMollifier`. -/
@[simp, grind =] lemma isParabolicMollifier_iff (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) :
    IsParabolicMollifier d ρ ↔
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∫ tx : ℝ × (Fin d → ℝ), ρ tx) = 1 := Iff.rfl

/-- Every parabolic mollifier is integrable on $\mathbb{R} \times \mathbb{R}^d$. -/
lemma IsParabolicMollifier.integrable {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (h : IsParabolicMollifier d ρ) : Integrable ρ :=
  h.1.continuous.integrable_of_hasCompactSupport h.2.1

/-- Spatially even parabolic mollifier satisfying $\rho(t, -x) = \rho(t, x)$. -/
def IsSpatiallyEvenMollifier (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  IsParabolicMollifier d ρ ∧ ∀ (t : ℝ) (x : Fin d → ℝ), ρ (t, -x) = ρ (t, x)

/-- Defining characterization of `IsSpatiallyEvenMollifier`. -/
@[simp, grind =] lemma isSpatiallyEvenMollifier_iff (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) :
    IsSpatiallyEvenMollifier d ρ ↔
      IsParabolicMollifier d ρ ∧ ∀ (t : ℝ) (x : Fin d → ℝ), ρ (t, -x) = ρ (t, x) := Iff.rfl

/-- Parabolically rescaled mollifier
$\rho_\varepsilon(t, x) = \varepsilon^{-(d + 2)} \rho(t / \varepsilon^2, \varepsilon^{-1} x)$ for
$\varepsilon > 0$ (and $0$ for $\varepsilon \le 0$). -/
noncomputable def parabolicRescale (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) (ε : ℝ)
    (tx : ℝ × (Fin d → ℝ)) : ℝ :=
  if 0 < ε then (ε ^ (d + 2))⁻¹ * ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) else 0

/-- Evaluation of `parabolicRescale` at positive scale $\varepsilon > 0$. -/
@[simp, grind =] lemma parabolicRescale_of_pos {d : ℕ} (ρ : ℝ × (Fin d → ℝ) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (tx : ℝ × (Fin d → ℝ)) :
    parabolicRescale d ρ ε tx = (ε ^ (d + 2))⁻¹ * ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) := by
  simp [parabolicRescale, hε]

/-- `parabolicRescale` vanishes at nonpositive scale $\varepsilon \le 0$. -/
@[simp, grind =] lemma parabolicRescale_of_nonpos {d : ℕ} (ρ : ℝ × (Fin d → ℝ) → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (tx : ℝ × (Fin d → ℝ)) : parabolicRescale d ρ ε tx = 0 := by
  simp [parabolicRescale, not_lt.mpr hε]

/-- Smoothness is preserved under `parabolicRescale`. -/
theorem parabolicRescale_contDiff {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (ε : ℝ) : ContDiff ℝ ∞ (parabolicRescale d ρ ε) := by
  by_cases hε : 0 < ε
  · rw [show parabolicRescale d ρ ε =
        fun tx : ℝ × (Fin d → ℝ) ↦ (ε ^ (d + 2))⁻¹ * ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) from
      funext fun tx ↦ parabolicRescale_of_pos ρ hε tx]
    exact contDiff_const.mul (hρ.comp ((contDiff_fst.div_const _).prodMk
      (contDiff_snd.const_smul ε⁻¹)))
  · rw [show parabolicRescale d ρ ε = 0 from
      funext fun tx ↦ parabolicRescale_of_nonpos ρ (not_lt.mp hε) tx]
    exact contDiff_const

/-- Compact support is preserved under `parabolicRescale`. -/
theorem parabolicRescale_hasCompactSupport {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hρ : HasCompactSupport ρ) (ε : ℝ) : HasCompactSupport (parabolicRescale d ρ ε) := by
  by_cases hε : 0 < ε
  · let e : (ℝ × (Fin d → ℝ)) ≃ₜ (ℝ × (Fin d → ℝ)) :=
      { toFun := fun tx ↦ (tx.1 / ε ^ 2, ε⁻¹ • tx.2)
        invFun := fun sy ↦ (ε ^ 2 * sy.1, ε • sy.2)
        left_inv := fun ⟨t, x⟩ ↦ Prod.ext (mul_div_cancel₀ t (pow_ne_zero 2 hε.ne'))
          (smul_inv_smul₀ hε.ne' x)
        right_inv := fun ⟨s, y⟩ ↦ Prod.ext (mul_div_cancel_left₀ s (pow_ne_zero 2 hε.ne'))
          (inv_smul_smul₀ hε.ne' y)
        continuous_toFun := (continuous_fst.div_const _).prodMk (continuous_snd.const_smul ε⁻¹)
        continuous_invFun := (continuous_const.mul continuous_fst).prodMk
          (continuous_snd.const_smul ε) }
    rw [show parabolicRescale d ρ ε = fun tx ↦ (ε ^ (d + 2))⁻¹ * ρ (e tx) from
      funext fun tx ↦ parabolicRescale_of_pos ρ hε tx]
    exact (hρ.comp_homeomorph e).mul_left
  · rw [show parabolicRescale d ρ ε = 0 from
      funext fun tx ↦ parabolicRescale_of_nonpos ρ (not_lt.mp hε) tx]
    exact HasCompactSupport.zero

/-- Parabolic rescaling preserves total space-time mass for $\varepsilon > 0$. -/
theorem parabolicRescale_integral_eq_one {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hρ : IsParabolicMollifier d ρ) {ε : ℝ} (hε : 0 < ε) :
    (∫ tx : ℝ × (Fin d → ℝ), parabolicRescale d ρ ε tx) = 1 := by
  have hint : Integrable (fun tx : ℝ × (Fin d → ℝ) ↦ ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2)) := by
    have h1 := ((parabolicRescale_contDiff hρ.1 ε).continuous.integrable_of_hasCompactSupport
      (μ := volume) (parabolicRescale_hasCompactSupport hρ.2.1 ε)).const_mul (ε ^ (d + 2))
    refine h1.congr (.of_forall fun tx ↦ ?_); dsimp only
    rw [parabolicRescale_of_pos ρ hε, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  rw [show parabolicRescale d ρ ε =
      fun tx : ℝ × (Fin d → ℝ) ↦ (ε ^ (d + 2))⁻¹ * ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) from
    funext fun tx ↦ parabolicRescale_of_pos ρ hε tx,
    integral_const_mul, Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ t : ℝ, (∫ x : Fin d → ℝ, ρ (t / ε ^ 2, ε⁻¹ • x)) =
      ε ^ d * ∫ y : Fin d → ℝ, ρ (t / ε ^ 2, y) := fun t ↦ by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y ↦ ρ (t / ε ^ 2, y)) hε.le,
      Module.finrank_fin_fun, smul_eq_mul]
  simp_rw [hinner]
  rw [integral_const_mul, Measure.integral_comp_div (fun s ↦ ∫ y : Fin d → ℝ, ρ (s, y)),
    abs_of_pos (pow_pos hε 2), smul_eq_mul, ← integral_prod _ hρ.integrable,
    ← Measure.volume_eq_prod, hρ.2.2, mul_one, pow_add, mul_inv]
  field_simp [hε.ne']

/-- Parabolic rescaling preserves `IsParabolicMollifier` at positive scale $\varepsilon > 0$. -/
theorem IsParabolicMollifier.parabolicRescale {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hρ : IsParabolicMollifier d ρ) {ε : ℝ} (hε : 0 < ε) :
    IsParabolicMollifier d (parabolicRescale d ρ ε) :=
  ⟨parabolicRescale_contDiff hρ.1 ε, parabolicRescale_hasCompactSupport hρ.2.1 ε,
    parabolicRescale_integral_eq_one hρ hε⟩

/-- Parabolic rescaling preserves `IsSpatiallyEvenMollifier` at positive scale $\varepsilon > 0$. -/
theorem IsSpatiallyEvenMollifier.parabolicRescale {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier d ρ) {ε : ℝ} (hε : 0 < ε) :
    IsSpatiallyEvenMollifier d (parabolicRescale d ρ ε) :=
  ⟨hρ.1.parabolicRescale hε, fun t x ↦ by
    rw [parabolicRescale_of_pos ρ hε, parabolicRescale_of_pos ρ hε, smul_neg, hρ.2]⟩

private noncomputable def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition ((25 / 16 - t ^ 2) / (25 / 16 - 16 / 25))

private lemma contDiff_bump1D : ContDiff ℝ ∞ bump1D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private lemma support_bump1D_subset : Function.support bump1D ⊆ Icc (-2) 2 := fun t ht ↦ by
  rw [Function.mem_support] at ht
  refine ⟨by by_contra h; exact ht (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))),
    by by_contra h; exact ht (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)))⟩

private lemma integral_bump1D_pos : 0 < ∫ t : ℝ, bump1D t := by
  have hint : Integrable bump1D := contDiff_bump1D.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_bump1D_subset)
  rw [integral_pos_iff_support_of_nonneg (f := bump1D)
    (fun _ ↦ Real.smoothTransition.nonneg _) hint]
  have hsub : Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ Function.support bump1D := fun t ht ↦ by
    rw [Function.mem_support, bump1D, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by norm_num)).mpr (by nlinarith [ht.1, ht.2]))]
    exact one_ne_zero
  exact (show (0 : ℝ≥0∞) < volume (Ioo (-1 / 2 : ℝ) (1 / 2)) by rw [Real.volume_Ioo]; norm_num
    ).trans_le (measure_mono hsub)

private noncomputable def normBump1D (t : ℝ) : ℝ := (∫ s : ℝ, bump1D s)⁻¹ * bump1D t

private lemma integral_normBump1D : ∫ t : ℝ, normBump1D t = 1 := by
  dsimp only [normBump1D]; rw [integral_const_mul, inv_mul_cancel₀ integral_bump1D_pos.ne']

private lemma normBump1D_nonneg (t : ℝ) : 0 ≤ normBump1D t :=
  mul_nonneg (inv_nonneg.mpr integral_bump1D_pos.le) (Real.smoothTransition.nonneg _)

private lemma normBump1D_zero_pos : 0 < normBump1D 0 :=
  mul_pos (inv_pos.mpr integral_bump1D_pos) <| by
    rw [bump1D, Real.smoothTransition.one_of_one_le (by norm_num)]; exact zero_lt_one

private noncomputable def shiftedBumpMollifier (d : ℕ) (c : Fin d → ℝ)
    (tx : ℝ × (Fin d → ℝ)) : ℝ :=
  normBump1D tx.1 * ∏ i : Fin d, normBump1D (tx.2 i - c i)

private lemma isParabolicMollifier_shifted (d : ℕ) (c : Fin d → ℝ) :
    IsParabolicMollifier d (shiftedBumpMollifier d c) := by
  have hcd1 : ContDiff ℝ ∞ normBump1D := contDiff_const.mul contDiff_bump1D
  have hcd : ContDiff ℝ ∞ (shiftedBumpMollifier d c) :=
    (hcd1.comp contDiff_fst).mul (contDiff_prod fun i _ ↦
      hcd1.comp (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp contDiff_snd).sub contDiff_const))
  have hcs : HasCompactSupport (shiftedBumpMollifier d c) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_univ_pi fun i : Fin d ↦
        isCompact_Icc (a := c i - 2) (b := c i + 2))) fun ⟨t, x⟩ htx ↦ ?_
    rw [Function.mem_support] at htx
    refine ⟨support_bump1D_subset fun h0 ↦ htx (by simp [shiftedBumpMollifier, normBump1D, h0]),
      fun i _ ↦ ?_⟩
    have hmem := support_bump1D_subset (a := x i - c i) fun h0 ↦ htx <| by
      have h0' : normBump1D (x i - c i) = 0 := by simp [normBump1D, h0]
      dsimp only [shiftedBumpMollifier]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0', mul_zero]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hint : (∫ tx : ℝ × (Fin d → ℝ), shiftedBumpMollifier d c tx) = 1 := by
    dsimp only [shiftedBumpMollifier]
    rw [Measure.volume_eq_prod,
      integral_prod_mul normBump1D (fun x : Fin d → ℝ ↦ ∏ i, normBump1D (x i - c i)),
      integral_normBump1D, one_mul, volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (fun i : Fin d ↦ fun r ↦ normBump1D (r - c i))]
    simp [integral_sub_right_eq_self, integral_normBump1D]
  exact ⟨hcd, hcs, hint⟩

/-- Positive witness for `IsSpatiallyEvenMollifier` on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem exists_isSpatiallyEvenMollifier (d : ℕ) :
    ∃ ρ : ℝ × (Fin d → ℝ) → ℝ, IsSpatiallyEvenMollifier d ρ :=
  ⟨shiftedBumpMollifier d 0, isParabolicMollifier_shifted d 0,
    fun t x ↦ by simp [shiftedBumpMollifier, normBump1D, bump1D]⟩

/-- Positive witness for `IsParabolicMollifier` on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem exists_isParabolicMollifier (d : ℕ) :
    ∃ ρ : ℝ × (Fin d → ℝ) → ℝ, IsParabolicMollifier d ρ :=
  ⟨shiftedBumpMollifier d 0, isParabolicMollifier_shifted d 0⟩

/-- Non-tautology witness: the zero function fails `IsParabolicMollifier`. -/
theorem not_isParabolicMollifier_zero (d : ℕ) : ¬ IsParabolicMollifier d 0 := fun h ↦ by
  have h1 := h.2.2; simp at h1

/-- Non-tautology witness for `IsSpatiallyEvenMollifier` in every dimension $d \in \mathbb{N}$. -/
theorem exists_not_isSpatiallyEvenMollifier (d : ℕ) :
    ∃ ρ : ℝ × (Fin d → ℝ) → ℝ, ¬ IsSpatiallyEvenMollifier d ρ :=
  ⟨0, fun h ↦ not_isParabolicMollifier_zero d h.1⟩

/-- Sharpness witness: for $d \ge 1$, spatial translation yields a non-even parabolic mollifier. -/
theorem exists_isParabolicMollifier_not_isSpatiallyEvenMollifier {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℝ × (Fin d → ℝ) → ℝ, IsParabolicMollifier d ρ ∧ ¬ IsSpatiallyEvenMollifier d ρ := by
  let i₀ : Fin d := ⟨0, by omega⟩; let e₀ : Fin d → ℝ := Pi.single i₀ 1
  refine ⟨shiftedBumpMollifier d e₀, isParabolicMollifier_shifted d e₀, fun heven ↦ ?_⟩
  have hneq := heven.2 0 e₀
  have hzero : normBump1D ((-e₀) i₀ - e₀ i₀) = 0 := by
    simp only [Pi.neg_apply, e₀, Pi.single_eq_same, normBump1D, bump1D]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have hlhs : shiftedBumpMollifier d e₀ (0, -e₀) = 0 := by
    dsimp only [shiftedBumpMollifier]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
  have hrhs : 0 < shiftedBumpMollifier d e₀ (0, e₀) := by
    simp only [shiftedBumpMollifier, sub_self, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact mul_pos normBump1D_zero_pos (pow_pos normBump1D_zero_pos d)
  linarith

/-! ### Periodic space-time white noise and smooth mollified modifications -/

/-- Canonical quotient map $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$. -/
def torusQuotient (d : ℕ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : AddCircle (1 : ℝ))

/-- Coordinate evaluation of the torus quotient map `torusQuotient`. -/
@[simp, grind =] lemma torusQuotient_apply (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    torusQuotient d x i = (x i : AddCircle (1 : ℝ)) := rfl

/-- `torusQuotient` maps $0$ to $0$. -/
@[simp] lemma torusQuotient_zero (d : ℕ) : torusQuotient d 0 = 0 := by
  ext i; exact QuotientAddGroup.mk_zero _

/-- Additivity of the torus quotient map `torusQuotient`. -/
lemma torusQuotient_add (d : ℕ) (x y : Fin d → ℝ) :
    torusQuotient d (x + y) = torusQuotient d x + torusQuotient d y := by
  ext i; exact QuotientAddGroup.mk_add _ (x i) (y i)

/-- `torusQuotient d` is an open quotient map from $\mathbb{R}^d$ onto $\mathbb{T}^d$. -/
lemma isOpenQuotientMap_torusQuotient (d : ℕ) : IsOpenQuotientMap (torusQuotient d) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- Canonical fundamental-domain lift $\mathbb{T}^d \to [0, 1)^d \subset \mathbb{R}^d$. -/
noncomputable def torusLift {d : ℕ} (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)

/-- Coordinate evaluation of the fundamental-domain lift `torusLift`. -/
@[simp, grind =] lemma torusLift_apply {d : ℕ} (x : UnitAddTorus (Fin d)) (i : Fin d) :
    torusLift x i = (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) := rfl

/-- Right-inverse property `torusQuotient d (torusLift x) = x`. -/
@[simp] lemma torusQuotient_torusLift {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusLift x) = x := by
  ext i; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x i)

/-- Space-time product measure $\mathrm{d}t \otimes \mathrm{d}x$ on
$\mathbb{R} \times \mathbb{T}^d$. -/
noncomputable def torusSpaceTimeMeasure (d : ℕ) : Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin d)))

/-- The space-time product measure `torusSpaceTimeMeasure d` is $\sigma$-finite. -/
instance instSigmaFiniteTorusSpaceTimeMeasure (d : ℕ) : SigmaFinite (torusSpaceTimeMeasure d) :=
  inferInstanceAs
    (SigmaFinite ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin d)))))

/-- Centered Gaussian isonormal space-time white noise on $L^2(\mathbb{R} \times \mathbb{T}^d)$
over a probability space $(\Omega, \mu)$. -/
structure IsTorusSpaceTimeWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ) : Prop where
  /-- Joint Gaussianity of `W`. -/
  isGaussianProcess : IsGaussianProcess W μ
  /-- Vanishing at $0$ almost surely. -/
  map_zero : W 0 =ᵐ[μ] 0
  /-- Almost-sure additivity on $L^2(\mathbb{R} \times \mathbb{T}^d)$. -/
  map_add : ∀ φ₁ φ₂, MemLp φ₁ 2 (torusSpaceTimeMeasure d) →
    MemLp φ₂ 2 (torusSpaceTimeMeasure d) → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂
  /-- Almost-sure scalar homogeneity on $L^2(\mathbb{R} \times \mathbb{T}^d)$. -/
  map_smul : ∀ (c : ℝ) φ, MemLp φ 2 (torusSpaceTimeMeasure d) → W (c • φ) =ᵐ[μ] c • W φ
  /-- Centered expectation on $L^2(\mathbb{R} \times \mathbb{T}^d)$. -/
  integral_eq_zero : ∀ φ, MemLp φ 2 (torusSpaceTimeMeasure d) → ∫ om, W φ om ∂μ = 0
  /-- $L^2(\mathbb{R} \times \mathbb{T}^d)$ covariance isometry. -/
  integral_mul_eq : ∀ φ₁ φ₂, MemLp φ₁ 2 (torusSpaceTimeMeasure d) →
    MemLp φ₂ 2 (torusSpaceTimeMeasure d) →
    ∫ om, W φ₁ om * W φ₂ om ∂μ = ∫ z, φ₁ z * φ₂ z ∂torusSpaceTimeMeasure d

/-- The underlying measure $\mu$ of a periodic space-time white noise is a probability measure. -/
lemma IsTorusSpaceTimeWhiteNoise.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise d μ W) : IsProbabilityMeasure μ :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Every evaluation `W φ` of periodic space-time white noise belongs to $L^2(\mu)$. -/
lemma IsTorusSpaceTimeWhiteNoise.memLp_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise d μ W) (φ : ℝ × UnitAddTorus (Fin d) → ℝ) :
    MemLp (W φ) 2 μ :=
  (hW.isGaussianProcess.hasGaussianLaw_eval φ).memLp_two

/-- Covariance isometry $\mathrm{Cov}(W(\varphi_1), W(\varphi_2)) = \int \varphi_1 \varphi_2$. -/
theorem IsTorusSpaceTimeWhiteNoise.covariance_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise d μ W) {φ₁ φ₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : MemLp φ₁ 2 (torusSpaceTimeMeasure d)) (h₂ : MemLp φ₂ 2 (torusSpaceTimeMeasure d)) :
    cov[W φ₁, W φ₂; μ] = ∫ z, φ₁ z * φ₂ z ∂torusSpaceTimeMeasure d := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rw [covariance_eq_sub (hW.memLp_two φ₁) (hW.memLp_two φ₂), hW.integral_eq_zero φ₁ h₁, zero_mul,
    sub_zero]
  simpa [Pi.mul_apply] using hW.integral_mul_eq φ₁ φ₂ h₁ h₂

/-- Almost-everywhere noise invariance of `IsTorusSpaceTimeWhiteNoise`. -/
theorem IsTorusSpaceTimeWhiteNoise.congr_noise {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W₁ W₂ : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (h : IsTorusSpaceTimeWhiteNoise d μ W₁) :
    IsTorusSpaceTimeWhiteNoise d μ W₂ where
  isGaussianProcess := h.isGaussianProcess.congr hW
  map_zero := (hW 0).symm.trans h.map_zero
  map_add φ₁ φ₂ h₁ h₂ := (hW _).symm.trans ((h.map_add φ₁ φ₂ h₁ h₂).trans ((hW φ₁).add (hW φ₂)))
  map_smul c φ hφ := (hW _).symm.trans ((h.map_smul c φ hφ).trans ((hW φ).const_smul c))
  integral_eq_zero φ hφ := (integral_congr_ae (hW φ).symm).trans (h.integral_eq_zero φ hφ)
  integral_mul_eq φ₁ φ₂ h₁ h₂ :=
    (integral_congr_ae ((hW φ₁).symm.mul (hW φ₂).symm)).trans (h.integral_mul_eq φ₁ φ₂ h₁ h₂)

/-- Non-tautology witness: the constant-$1$ functional fails `IsTorusSpaceTimeWhiteNoise`. -/
theorem not_isTorusSpaceTimeWhiteNoise_const_one {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (μ : Measure Ω) : ¬ IsTorusSpaceTimeWhiteNoise d μ (fun _ _ ↦ (1 : ℝ)) := by
  intro hW; have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hint : ∫ _ : Ω, (1 : ℝ) ∂μ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hW.map_zero
  simp at hint

/-- Positive `[Nontrivial]` witness: canonical Hilbert-space realization of periodic space-time
white noise on `Lp ℝ 2 (torusSpaceTimeMeasure d) → ℝ` via `gaussianProcessLaw`. -/
theorem exists_isTorusSpaceTimeWhiteNoise_nontrivial (d : ℕ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ), IsTorusSpaceTimeWhiteNoise d μ W := by
  classical
  let H := Lp ℝ 2 (torusSpaceTimeMeasure d)
  let K : H → H → ℝ := fun u v ↦ inner ℝ u v
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (id : H → H)
  let μ : Measure (H → ℝ) := gaussianProcessLaw (0 : H → ℝ) K hK
  let toL2 : (ℝ × UnitAddTorus (Fin d) → ℝ) → H := fun φ ↦
    if h : MemLp φ 2 (torusSpaceTimeMeasure d) then h.toLp φ else 0
  let W : (ℝ × UnitAddTorus (Fin d) → ℝ) → (H → ℝ) → ℝ := fun φ om ↦ om (toL2 φ)
  have hgp : IsGaussianProcess W μ :=
    (isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK).comp_right toL2
  have hmean : ∀ u : H, ∫ om, om u ∂μ = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ a : H, MemLp (fun om : H → ℝ ↦ om a) 2 μ := fun a ↦
    ((isGaussianProcess_eval_gaussianProcessLaw 0 K hK).hasGaussianLaw_eval a).memLp_two
  have hmul : ∀ u v : H, ∫ om, om u * om v ∂μ = inner ℝ u v := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, covariance_eval_gaussianProcessLaw 0 K hK u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hi : ∀ a b : H, Integrable (fun om : H → ℝ ↦ om a * om b) μ := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → H),
      ∫ om, (∑ i : Fin n, c i * om (u i)) ^ 2 ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i) (u j) := fun c u ↦ by
    have hexp : ∀ om : H → ℝ, (∑ i, c i * om (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (om (u i) * om (u j)) := fun om ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
  have hzero_sq : ∀ {f : (H → ℝ) → ℝ}, MemLp f 2 μ → (∫ om, f om ^ 2 ∂μ = 0) → f =ᵐ[μ] 0 :=
    fun hf h0 ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
      filter_upwards [hae] with om hom; exact sq_eq_zero_iff.mp hom
  have htoL2 : ∀ {φ} (h : MemLp φ 2 (torusSpaceTimeMeasure d)), toL2 φ = h.toLp φ :=
    fun h ↦ by simp only [toL2, h, ↓reduceDIte]
  refine ⟨H → ℝ,
    Function.Surjective.nontrivial (f := fun om : H → ℝ ↦ om 0) fun r ↦ ⟨fun _ ↦ r, rfl⟩,
    inferInstance, μ, W, ⟨hgp, ?_, ?_, ?_, fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩⟩
  · have h0 : toL2 0 = 0 := by
      rw [htoL2 MemLp.zero]
      exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact hzero_sq (hlp _) (by simp [W, h0, sq, hmul])
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toL2 (φ₁ + φ₂) = toL2 φ₁ + toL2 φ₂ := by
      rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]; exact MemLp.toLp_add h₁ h₂
    have hzero := hzero_sq ((hlp (toL2 (φ₁ + φ₂))).sub ((hlp (toL2 φ₁)).add (hlp (toL2 φ₂)))) (by
      let u := toL2 φ₁; let v := toL2 φ₂
      let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let p : Fin 3 → H := fun i ↦ if i = 0 then u + v else if i = 1 then u else v
      have hfn : (fun om : H → ℝ ↦ (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2) =
          fun om ↦ (∑ i : Fin 3, c i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hadd, Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq c p]
      simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false,
        inner_add_left, inner_add_right, real_inner_comm v u]
      ring)
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · intro c φ hφ
    have hsm : toL2 (c • φ) = c • toL2 φ := by
      rw [htoL2 (hφ.const_smul c), htoL2 hφ]; exact MemLp.toLp_const_smul c hφ
    have hzero := hzero_sq ((hlp (toL2 (c • φ))).sub ((hlp (toL2 φ)).const_mul c)) (by
      let u := toL2 φ
      let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
      let p : Fin 2 → H := fun i ↦ if i = 0 then c • u else u
      have hfn : (fun om : H → ℝ ↦ (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2) =
          fun om ↦ (∑ i : Fin 2, a i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hsm, Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq a p]
      simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · rw [show (fun om ↦ W φ₁ om * W φ₂ om) = fun om ↦ om (toL2 φ₁) * om (toL2 φ₂) from rfl,
      hmul, htoL2 h₁, htoL2 h₂, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂; simp [hz₁, hz₂, mul_comm]

/-- Periodized rescaled space-time mollifier kernel
$\rho_\varepsilon^{\mathrm{per}}(t, x) = \sum_{k \in \mathbb{Z}^d} \rho_\varepsilon(t, x + k)$
on $\mathbb{R} \times \mathbb{T}^d$. -/
noncomputable def torusPeriodizedKernel (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) (ε : ℝ)
    (tx : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, parabolicRescale d ρ ε (tx.1, torusLift tx.2 + fun i ↦ (k i : ℝ))

/-- Definitional formula for `torusPeriodizedKernel`. -/
@[simp, grind =] lemma torusPeriodizedKernel_apply (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) (ε : ℝ)
    (tx : ℝ × UnitAddTorus (Fin d)) :
    torusPeriodizedKernel d ρ ε tx =
      ∑' k : Fin d → ℤ, parabolicRescale d ρ ε (tx.1, torusLift tx.2 + fun i ↦ (k i : ℝ)) := rfl

/-- `torusPeriodizedKernel` vanishes for nonpositive scale $\varepsilon \le 0$. -/
lemma torusPeriodizedKernel_of_nonpos {d : ℕ} (ρ : ℝ × (Fin d → ℝ) → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (tx : ℝ × UnitAddTorus (Fin d)) : torusPeriodizedKernel d ρ ε tx = 0 := by
  simp [torusPeriodizedKernel, hε]

/-- Periodization invariance of `torusPeriodizedKernel` along `torusQuotient d`. -/
theorem torusPeriodizedKernel_torusQuotient (d : ℕ) (ρ : ℝ × (Fin d → ℝ) → ℝ) (ε : ℝ)
    (t : ℝ) (y : Fin d → ℝ) :
    torusPeriodizedKernel d ρ ε (t, torusQuotient d y) =
      ∑' k : Fin d → ℤ, parabolicRescale d ρ ε (t, y + fun i ↦ (k i : ℝ)) := by
  let n : Fin d → ℤ := fun i ↦ ⌊y i⌋
  have hshift : ∀ i : Fin d, torusLift (torusQuotient d y) i = y i - (n i : ℝ) := fun i ↦ by
    have hq : ((y i - (n i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_sub,
        show ((n i : ℝ) : AddCircle (1 : ℝ)) = (n i : ℤ) • ((1 : ℝ) : AddCircle (1 : ℝ)) by
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one],
        AddCircle.coe_period, smul_zero, sub_zero]
    have hmem : y i - (n i : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    rw [torusLift_apply, torusQuotient_apply, ← hq, AddCircle.equivIco_coe_eq hmem]
  rw [torusPeriodizedKernel_apply]
  have hcongr : (fun k : Fin d → ℤ ↦
      parabolicRescale d ρ ε (t, torusLift (torusQuotient d y) + fun i ↦ (k i : ℝ))) =
      fun k ↦ parabolicRescale d ρ ε (t, y + fun i ↦ ((k - n) i : ℝ)) :=
    funext fun k ↦ congrArg (parabolicRescale d ρ ε) (Prod.ext rfl (funext fun i ↦ by
      dsimp only
      rw [Pi.add_apply, Pi.add_apply, hshift i, Pi.sub_apply, Int.cast_sub]; ring))
  exact (tsum_congr fun k ↦ congr_fun hcongr k).trans
    ((Equiv.subRight n).tsum_eq fun k : Fin d → ℤ ↦
      parabolicRescale d ρ ε (t, y + fun i ↦ (k i : ℝ)))

private lemma lattice_mem_box_of_norm_le {d : ℕ} {y : Fin d → ℝ} {k : Fin d → ℤ} {R B : ℝ}
    {M : ℕ} (hy : ∀ i, |y i| ≤ B) (hball : ‖y + fun i ↦ (k i : ℝ)‖ ≤ R)
    (hM : R + B ≤ (M : ℝ)) :
    k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
  have hi : |y i + (k i : ℝ)| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y + fun j ↦ (k j : ℝ)) i)).trans hball
  have htri := abs_sub_abs_le_abs_add (k i : ℝ) (y i); rw [add_comm] at htri
  have hkabs : |(k i : ℝ)| ≤ (M : ℝ) := by linarith [hy i]
  exact ⟨by exact_mod_cast (abs_le.mp hkabs).1, by exact_mod_cast (abs_le.mp hkabs).2⟩

/-- For compactly supported $\rho$, `torusPeriodizedKernel` is a uniform finite lattice sum. -/
theorem torusPeriodizedKernel_eq_sum_of_hasCompactSupport {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hρ : HasCompactSupport ρ) (ε : ℝ) :
    ∃ S : Finset (Fin d → ℤ), ∀ tx : ℝ × UnitAddTorus (Fin d),
      torusPeriodizedKernel d ρ ε tx =
        ∑ k ∈ S, parabolicRescale d ρ ε (tx.1, torusLift tx.2 + fun i ↦ (k i : ℝ)) := by
  obtain ⟨R, hR⟩ :=
    (parabolicRescale_hasCompactSupport hρ ε).isCompact.isBounded.subset_closedBall 0
  let M : ℕ := Nat.ceil (max 0 R) + 1
  refine ⟨Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ),
    fun tx ↦ tsum_eq_sum fun k hk ↦ ?_⟩
  by_contra hne
  have hmem := hR (subset_tsupport _ hne); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  refine hk (lattice_mem_box_of_norm_le (B := 1) (fun i ↦ ?_) ((le_max_right _ _).trans hmem) ?_)
  · rw [torusLift_apply]; have hl := (AddCircle.equivIco (1 : ℝ) 0 (tx.2 i)).2
    exact abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  · have hceil : R ≤ (Nat.ceil (max 0 R) : ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
    have hM : (M : ℝ) = (Nat.ceil (max 0 R) : ℝ) + 1 := by simp [M]
    linarith

/-- Smoothness of the periodic lift of `torusPeriodizedKernel` for smooth compactly supported
$\rho$. -/
theorem contDiff_torusPeriodizedKernel_comp_quotient {d : ℕ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    (hcd : ContDiff ℝ ∞ ρ) (hcs : HasCompactSupport ρ) (ε : ℝ) :
    ContDiff ℝ ∞ fun w : ℝ × (Fin d → ℝ) ↦
      torusPeriodizedKernel d ρ ε (w.1, torusQuotient d w.2) := by
  rw [contDiff_iff_contDiffAt]; intro ⟨t₀, y₀⟩
  obtain ⟨R, hR⟩ :=
    (parabolicRescale_hasCompactSupport hcs ε).isCompact.isBounded.subset_closedBall 0
  let M : ℕ := Nat.ceil (max 0 R + ‖y₀‖) + 1
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcdS : ContDiff ℝ ∞ fun w : ℝ × (Fin d → ℝ) ↦
      ∑ k ∈ S, parabolicRescale d ρ ε (w.1, w.2 + fun i ↦ (k i : ℝ)) :=
    ContDiff.sum fun k _ ↦ (parabolicRescale_contDiff hcd ε).comp
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  refine hcdS.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (t₀, y₀) zero_lt_one] with ⟨t, y⟩ hty
  rw [torusPeriodizedKernel_torusQuotient]; refine tsum_eq_sum fun k hk ↦ ?_
  by_contra hne
  have hmem := hR (subset_tsupport _ hne); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hy : ‖y - y₀‖ < 1 := (le_max_right _ _).trans_lt
    (by simpa [Prod.dist_eq, dist_eq_norm] using hty)
  have hyn : ‖y‖ ≤ ‖y₀‖ + 1 := by linarith [norm_sub_norm_le y y₀]
  refine hk (lattice_mem_box_of_norm_le (B := ‖y₀‖ + 1)
    (fun i ↦ ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y i)).trans hyn)
    ((le_max_right _ _).trans hmem) ?_)
  have hceil : max 0 R + ‖y₀‖ ≤ (Nat.ceil (max 0 R + ‖y₀‖) : ℝ) := Nat.le_ceil _
  have hM : (M : ℝ) = (Nat.ceil (max 0 R + ‖y₀‖) : ℝ) + 1 := by simp [M]
  linarith [le_max_right 0 R]

/-- Smooth space-time modification $\xi_\varepsilon : \Omega \to \mathbb{R} \times \mathbb{T}^d
\to \mathbb{R}$ of mollified periodic white noise agreeing a.s. with
$W(\rho_\varepsilon^{\mathrm{per}}(t - \cdot, x - \cdot))$ at every $(t, x)$. -/
def IsSmoothMollifiedWhiteNoiseFor {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ) (ρ : ℝ × (Fin d → ℝ) → ℝ) (ε : ℝ)
    (ξEps : Ω → ℝ × UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ᵐ om ∂μ, ContDiff ℝ ∞ fun w : ℝ × (Fin d → ℝ) ↦ ξEps om (w.1, torusQuotient d w.2)) ∧
    (∀ z : ℝ × UnitAddTorus (Fin d), Measurable fun om ↦ ξEps om z) ∧
    ∀ tx : ℝ × UnitAddTorus (Fin d),
      (fun om ↦ ξEps om tx) =ᵐ[μ]
        fun om ↦ W (fun sy ↦ torusPeriodizedKernel d ρ ε (tx.1 - sy.1, tx.2 - sy.2)) om

/-- Definitional characterization of `IsSmoothMollifiedWhiteNoiseFor`. -/
@[simp, grind =] lemma isSmoothMollifiedWhiteNoiseFor_iff {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (μ : Measure Ω) (W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ) (ρ : ℝ × (Fin d → ℝ) → ℝ)
    (ε : ℝ) (ξEps : Ω → ℝ × UnitAddTorus (Fin d) → ℝ) :
    IsSmoothMollifiedWhiteNoiseFor d μ W ρ ε ξEps ↔
      (∀ᵐ om ∂μ, ContDiff ℝ ∞ fun w : ℝ × (Fin d → ℝ) ↦ ξEps om (w.1, torusQuotient d w.2)) ∧
        (∀ z : ℝ × UnitAddTorus (Fin d), Measurable fun om ↦ ξEps om z) ∧
        ∀ tx : ℝ × UnitAddTorus (Fin d),
          (fun om ↦ ξEps om tx) =ᵐ[μ]
            fun om ↦ W (fun sy ↦ torusPeriodizedKernel d ρ ε (tx.1 - sy.1, tx.2 - sy.2)) om :=
  Iff.rfl

/-- Almost-sure sample continuity on $\mathbb{R} \times \mathbb{T}^d$. -/
lemma IsSmoothMollifiedWhiteNoiseFor.ae_continuous {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    {ε : ℝ} {ξEps : Ω → ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : IsSmoothMollifiedWhiteNoiseFor d μ W ρ ε ξEps) :
    ∀ᵐ om ∂μ, Continuous (ξEps om) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient d)) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient d)
  filter_upwards [h.1] with om hom
  exact hq.isQuotientMap.continuous_iff.mpr hom.continuous

/-- Almost-everywhere noise invariance of `IsSmoothMollifiedWhiteNoiseFor`. -/
theorem IsSmoothMollifiedWhiteNoiseFor.congr_noise {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W₁ W₂ : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    {ε : ℝ} {ξEps : Ω → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (h : IsSmoothMollifiedWhiteNoiseFor d μ W₁ ρ ε ξEps) :
    IsSmoothMollifiedWhiteNoiseFor d μ W₂ ρ ε ξEps :=
  ⟨h.1, h.2.1, fun tx ↦ (h.2.2 tx).trans (hW _)⟩

/-- Pathwise indistinguishability of any two smooth modifications of the same mollified white
noise on $\mathbb{R} \times \mathbb{T}^d$. -/
theorem IsSmoothMollifiedWhiteNoiseFor.ae_forall_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin d) → ℝ) → Ω → ℝ} {ρ : ℝ × (Fin d → ℝ) → ℝ}
    {ε : ℝ} {ξ₁ ξ₂ : Ω → ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : IsSmoothMollifiedWhiteNoiseFor d μ W ρ ε ξ₁)
    (h₂ : IsSmoothMollifiedWhiteNoiseFor d μ W ρ ε ξ₂) :
    ∀ᵐ om ∂μ, ∀ z : ℝ × UnitAddTorus (Fin d), ξ₁ om z = ξ₂ om z := by
  obtain ⟨D₀, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (ℝ × UnitAddTorus (Fin d))
  have hae : ∀ᵐ om ∂μ, ∀ z ∈ D₀, ξ₁ om z = ξ₂ om z :=
    (ae_ball_iff hD_cnt).mpr fun z _ ↦ (h₁.2.2 z).trans (h₂.2.2 z).symm
  filter_upwards [h₁.ae_continuous, h₂.ae_continuous, hae] with om hc₁ hc₂ hom z
  exact closure_minimal (fun w hw ↦ hom w hw) (isClosed_eq hc₁ hc₂) (hD_dense z)

private lemma torusPeriodizedKernel_std_zero_pos :
    0 < torusPeriodizedKernel 1 (shiftedBumpMollifier 1 0) 1 (0, 0) := by
  have hl0 : torusLift (0 : UnitAddTorus (Fin 1)) = 0 := by
    ext i; rw [torusLift_apply, Pi.zero_apply,
      show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from
        (QuotientAddGroup.mk_zero _).symm, AddCircle.equivIco_coe_eq ⟨le_rfl, by norm_num⟩]; rfl
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦
    parabolicRescale 1 (shiftedBumpMollifier 1 0) 1 (0, torusLift (0 : UnitAddTorus (Fin 1)) +
      fun i ↦ (k i : ℝ))
  let S : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-2 : ℤ) 2
  have hzero : ∀ k ∉ S, f k = 0 := fun k hk ↦ by
    by_contra hne
    have h0 : normBump1D (k 0 : ℝ) ≠ 0 := fun hz ↦ hne <| by simp [f, hl0, shiftedBumpMollifier, hz]
    have hmem := support_bump1D_subset (a := (k 0 : ℝ)) fun hb ↦ h0 (by simp [normBump1D, hb])
    refine hk (Fintype.mem_piFinset.mpr fun i ↦ ?_)
    fin_cases i; exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  rw [torusPeriodizedKernel_apply, tsum_eq_sum hzero]
  have hnn : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; rw [parabolicRescale_of_pos _ zero_lt_one]
    exact mul_nonneg (by positivity)
      (mul_nonneg (normBump1D_nonneg _) (Finset.prod_nonneg fun _ _ ↦ normBump1D_nonneg _))
  have h0_pos : 0 < f 0 := by
    dsimp only [f]; rw [parabolicRescale_of_pos _ zero_lt_one, hl0]
    simp only [one_pow, inv_one, one_mul, zero_div, one_smul, shiftedBumpMollifier,
      Pi.zero_apply, Int.cast_zero, Fin.prod_univ_one, zero_add, sub_zero]
    exact mul_pos normBump1D_zero_pos normBump1D_zero_pos
  exact h0_pos.trans_le (Finset.single_le_sum (fun k _ ↦ hnn k) (by simp [S]))

/-- Positive `[Nontrivial]` witness for `IsSmoothMollifiedWhiteNoiseFor`. -/
theorem exists_isSmoothMollifiedWhiteNoiseFor_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (ρ : ℝ × (Fin 1 → ℝ) → ℝ)
      (ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) (om : Ω),
      IsProbabilityMeasure μ ∧ IsParabolicMollifier 1 ρ ∧
        IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ 1 ξEps ∧ ξEps om (0, 0) ≠ 0 := by
  let ρ := shiftedBumpMollifier 1 0; have hρ := isParabolicMollifier_shifted 1 0
  let K := torusPeriodizedKernel 1 ρ 1
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac 1, fun φ r ↦ r * φ (0, 0), ρ,
    fun r tx ↦ r * K tx, 1, inferInstance, hρ, ⟨.of_forall fun r ↦ contDiff_const.mul
      (contDiff_torusPeriodizedKernel_comp_quotient hρ.1 hρ.2.1 1),
      fun _ ↦ measurable_id.mul_const _, fun tx ↦ .of_forall fun r ↦ by simp [K]⟩,
    by simpa [K, ρ] using torusPeriodizedKernel_std_zero_pos.ne'⟩

/-- Non-tautology witness for `IsSmoothMollifiedWhiteNoiseFor`. -/
theorem exists_not_isSmoothMollifiedWhiteNoiseFor :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (ρ : ℝ × (Fin 1 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ IsParabolicMollifier 1 ρ ∧
        ¬ IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ 1 0 := by
  let ρ := shiftedBumpMollifier 1 0; have hρ := isParabolicMollifier_shifted 1 0
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac 1, fun φ r ↦ r * φ (0, 0), ρ,
    inferInstance, hρ, fun h0 ↦ ?_⟩
  have h1 := integral_congr_ae (h0.2.2 (0, 0))
  simp only [Pi.zero_apply, sub_zero, integral_zero, integral_dirac, one_mul] at h1
  exact torusPeriodizedKernel_std_zero_pos.ne h1

/-! ### Periodic 1D heat kernel, Walsh integral, and mild SHE -/

/-- Periodic 1D heat kernel
$p_t(x) = \sum_{k \in \mathbb{Z}} e^{-4\pi^2 k^2 t} \cos(2\pi k x)$ for $t > 0$
(and $0$ for $t \le 0$). -/
noncomputable def torusHeatKernel1D (t : ℝ) (x : UnitAddTorus (Fin 1)) : ℝ :=
  if 0 < t then
    ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (fourier k (x 0) : ℂ).re
  else 0

/-- Evaluation of `torusHeatKernel1D` for positive time $t > 0$. -/
@[simp, grind =] lemma torusHeatKernel1D_of_pos {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    torusHeatKernel1D t x =
      ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (fourier k (x 0) : ℂ).re := by
  simp [torusHeatKernel1D, ht]

/-- `torusHeatKernel1D` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma torusHeatKernel1D_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : UnitAddTorus (Fin 1)) :
    torusHeatKernel1D t x = 0 := by
  simp [torusHeatKernel1D, not_lt.mpr ht]

/-- Spatial evenness $p_t(-x) = p_t(x)$ of `torusHeatKernel1D`. -/
lemma torusHeatKernel1D_neg (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusHeatKernel1D t (-x) = torusHeatKernel1D t x := by
  by_cases ht : 0 < t
  · rw [torusHeatKernel1D_of_pos ht, torusHeatKernel1D_of_pos ht]
    refine tsum_congr fun k ↦ congrArg _ ?_
    change (fourier k (-(x 0)) : ℂ).re = _
    have hconj : (fourier k (-(x 0)) : ℂ) = starRingEnd ℂ (fourier k (x 0) : ℂ) := by
      simp [fourier_apply]
    rw [hconj, Complex.conj_re]
  · rw [torusHeatKernel1D_of_nonpos (not_lt.mp ht), torusHeatKernel1D_of_nonpos (not_lt.mp ht)]

private lemma summable_exp_heat1D {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * t) := by
    rw [← summable_nat_add_iff 1]
    refine ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
      |>.mul_left (4 * Real.pi ^ 2 * t)⁻¹).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    have hpos : (0 : ℝ) < 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by positivity
    rw [show -4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t =
        -(4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) by ring, Real.exp_neg]
    refine (inv_anti₀ hpos (by linarith [Real.add_one_le_exp (4 * Real.pi ^ 2 *
      ((n + 1 : ℕ) : ℝ) ^ 2 * t)])).trans_eq ?_
    simp only [Function.comp_apply]; field_simp
  exact Summable.of_nat_of_neg hnat (by simpa using hnat)

/-- Continuity of `torusHeatKernel1D t` on $\mathbb{T}^1$ for every $t > 0$. -/
theorem continuous_torusHeatKernel1D {t : ℝ} (ht : 0 < t) : Continuous (torusHeatKernel1D t) := by
  rw [show torusHeatKernel1D t = fun x ↦
      ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (fourier k (x 0) : ℂ).re from
    funext fun x ↦ torusHeatKernel1D_of_pos ht x]
  refine continuous_tsum (fun k ↦ continuous_const.mul
    (Complex.continuous_re.comp ((fourier k).continuous.comp (continuous_apply (0 : Fin 1)))))
    (summable_exp_heat1D ht) fun k x ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))

/-- Unit mass $\int_{\mathbb{T}^1} p_t(x)\,\mathrm{d}x = 1$ for $t > 0$. -/
theorem integral_torusHeatKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ x : UnitAddTorus (Fin 1), torusHeatKernel1D t x = 1 := by
  let F : ℤ → UnitAddTorus (Fin 1) → ℝ := fun k x ↦
    Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (fourier k (x 0) : ℂ).re
  have hbound : ∀ k x, ‖F k x‖ ≤ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := fun k x ↦ by
    dsimp only [F]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  have hint : ∀ k : ℤ, Integrable (F k) volume := fun k ↦
    (continuous_const.mul (Complex.continuous_re.comp ((fourier k).continuous.comp
      (continuous_apply (0 : Fin 1))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hns : Summable fun k : ℤ ↦ ∫ x : UnitAddTorus (Fin 1), ‖F k x‖ :=
    (summable_exp_heat1D ht).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun k ↦ (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
        (.of_forall (hbound k))).trans_eq (by simp)
  rw [show (fun x : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t x) = fun x ↦ ∑' k : ℤ, F k x from
      funext fun x ↦ torusHeatKernel1D_of_pos ht x,
    ← integral_tsum_of_summable_integral_norm hint hns]
  have hterm : ∀ k : ℤ, ∫ x : UnitAddTorus (Fin 1), F k x = if k = 0 then 1 else 0 := fun k ↦ by
    rw [show (fun x : UnitAddTorus (Fin 1) ↦ F k x) = fun x ↦
      Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) * (fourier k (x 0) : ℂ).re from rfl,
      integral_const_mul, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    have hi : ∫ x : UnitAddTorus (Fin 1), (fourier k (x 0) : ℂ).re
        ∂Measure.pi (fun _ : Fin 1 ↦ AddCircle.haarAddCircle) =
        ∫ u : AddCircle (1 : ℝ), (fourier k u : ℂ).re ∂AddCircle.haarAddCircle :=
      (MeasureTheory.measurePreserving_funUnique
        (AddCircle.haarAddCircle (T := (1 : ℝ))) (Fin 1)).integral_comp'
        (g := fun u : AddCircle (1 : ℝ) ↦ (fourier k u : ℂ).re)
    rw [hi, show (fun u : AddCircle (1 : ℝ) ↦ (fourier k u : ℂ).re) =
        fun u ↦ Complex.reCLM (fourier k u : ℂ) from rfl,
      ContinuousLinearMap.integral_comp_comm Complex.reCLM
        ((fourier k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    have hfc : ∫ u : AddCircle (1 : ℝ), (fourier k u : ℂ) ∂AddCircle.haarAddCircle =
        if k = 0 then 1 else 0 := by
      have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      simpa [fourierCoeff, smul_eq_mul, Pi.single_apply, eq_comm] using
        congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
    rw [hfc]; split_ifs with hk <;> [subst hk; skip] <;> simp
  simp_rw [hterm]; rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [hk]]; simp

/-- Deterministic periodic 1D heat flow $(e^{t\Delta} w_0)(x) = \int_{\mathbb{T}^1} p_t(x - y)
w_0(y)\,\mathrm{d}y$ for $t > 0$ (and $w_0(x)$ for $t \le 0$). -/
noncomputable def torusHeatFlow1D (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) : ℝ :=
  if t ≤ 0 then w₀ x else ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t (x - y) * w₀ y

/-- For $t \le 0$, `torusHeatFlow1D w₀ t` returns the initial datum `w₀`. -/
@[simp, grind =] lemma torusHeatFlow1D_of_nonpos (w₀ : UnitAddTorus (Fin 1) → ℝ) {t : ℝ}
    (ht : t ≤ 0) (x : UnitAddTorus (Fin 1)) : torusHeatFlow1D w₀ t x = w₀ x := by
  simp [torusHeatFlow1D, ht]

/-- Constant profiles are invariant under `torusHeatFlow1D`. -/
@[simp] theorem torusHeatFlow1D_const (c t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D (fun _ ↦ c) t x = c := by
  by_cases ht : t ≤ 0
  · exact torusHeatFlow1D_of_nonpos _ ht x
  · rw [torusHeatFlow1D, ite_eq_right_iff.mpr fun h ↦ absurd h ht, integral_mul_const]
    have heven : (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (x - y)) =
        fun y ↦ torusHeatKernel1D t (y + -x) := funext fun y ↦ by
      rw [← torusHeatKernel1D_neg, neg_sub, sub_eq_add_neg]
    rw [heven, integral_add_right_eq_self (torusHeatKernel1D t) (-x),
      integral_torusHeatKernel1D (not_le.mp ht), one_mul]

/-- Mild Duhamel integrand
$(s, y, \omega) \mapsto \mathbf{1}_{(0, t]}(s)\,\sigma\,p_{t - s}(x - y)\,w(\omega)(s, y)$ for the
periodic 1D multiplicative stochastic heat equation. -/
noncomputable def torusSheMildIntegrand {Ω : Type*} {T : ℝ} (σ : ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) (t : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin 1)) (sy : ℝ × UnitAddTorus (Fin 1)) (om : Ω) : ℝ :=
  if h : 0 < sy.1 ∧ sy.1 ≤ t.1 then
    σ * torusHeatKernel1D (t.1 - sy.1) (x - sy.2) *
      w om (⟨sy.1, ⟨h.1.le, h.2.trans t.2.2⟩⟩, sy.2)
  else 0

/-- `torusSheMildIntegrand` vanishes at nonpositive integration times $s \le 0$. -/
@[simp, grind =] lemma torusSheMildIntegrand_of_nonpos {Ω : Type*} {T : ℝ} (σ : ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) (t : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin 1)) {sy : ℝ × UnitAddTorus (Fin 1)} (h : sy.1 ≤ 0) (om : Ω) :
    torusSheMildIntegrand σ w t x sy om = 0 := by
  simp [torusSheMildIntegrand, not_lt.mpr h]

section WalshAndMildShe

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Closed Hilbert subspace of predictable square-integrable Walsh integrands on
$(0, T] \times \mathbb{T}^1$. -/
noncomputable def torusWalshPredictableSubspace (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    Submodule ℝ (Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ)) :=
  (Submodule.span ℝ {u : Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ) |
    (∃ (ψ : ℝ × UnitAddTorus (Fin 1) → ℝ) (_ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
      (h_lp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ ψ p.1) 2
        ((torusSpaceTimeMeasure 1).prod μ)),
      (∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
    ∃ (a b : ℝ) (φ : UnitAddTorus (Fin 1) → ℝ) (Y : Ω → ℝ)
      (h_lp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
        2 ((torusSpaceTimeMeasure 1).prod μ)),
      0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))) ∧
        Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _}).topologicalClosure

/-- Predictable square-integrable periodic Walsh integrand predicate on
$(0, T] \times \mathbb{T}^1$. -/
def IsTorusPredictableWalshIntegrand (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) : Prop :=
  ∃ hH : MemLp (Function.uncurry H) 2 ((torusSpaceTimeMeasure 1).prod μ),
    hH.toLp (Function.uncurry H) ∈ torusWalshPredictableSubspace μ ℱ T

/-- The zero integrand is a predictable periodic Walsh integrand. -/
lemma isTorusPredictableWalshIntegrand_zero (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    IsTorusPredictableWalshIntegrand μ ℱ T 0 := by
  have h0_lp : MemLp (Function.uncurry (0 : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ)) 2
      ((torusSpaceTimeMeasure 1).prod μ) := MemLp.zero
  refine ⟨h0_lp, ?_⟩
  have hto : h0_lp.toLp (Function.uncurry (0 : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ)) = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [h0_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 ((torusSpaceTimeMeasure 1).prod μ)]
      with _ h1 h2; exact h1.trans h2.symm
  rw [hto]; exact (torusWalshPredictableSubspace μ ℱ T).zero_mem

/-- Adapted periodic Walsh stochastic integral operator $J$ on $(0, T] \times \mathbb{T}^1$ driven
by space-time white noise $W$, satisfying causality, independent future increments, agreement on
deterministic kernels and predictable rectangles, linearity, and the Itô–Walsh isometry. -/
structure IsTorusWalshIntegralFor (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ)
    (J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ) : Prop where
  /-- Driving noise `W` is centered Gaussian white noise on $\mathbb{R} \times \mathbb{T}^1$. -/
  whiteNoise : IsTorusSpaceTimeWhiteNoise 1 μ W
  /-- Past kernels supported in $\{s \le t\}$ are almost surely $\mathcal{F}_t$-measurable. -/
  causal_past : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
    MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z : ℝ × UnitAddTorus (Fin 1), t < z.1 → ψ z = 0) →
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y
  /-- Future kernels supported in $\{s > t\}$ are independent of $\mathcal{F}_t$. -/
  indep_future : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
    MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ z = 0) →
    ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ
  /-- Agreement with `W` on deterministic $L^2((0, T] \times \mathbb{T}^1)$ kernels. -/
  det_eq : ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ, MemLp ψ 2 (torusSpaceTimeMeasure 1) →
    (∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ∉ Ioc 0 T → ψ z = 0) → J (fun z _ ↦ ψ z) =ᵐ[μ] W ψ
  /-- Agreement with `W` on bounded elementary predictable rectangles. -/
  rect_eq : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → ∀ φ : UnitAddTorus (Fin 1) → ℝ,
    MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))) →
    ∀ Y : Ω → ℝ, Measurable[ℱ a] Y → MemLp Y ⊤ μ →
      J (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) =ᵐ[μ]
        fun om ↦ Y om * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) om
  /-- Almost-sure additivity on predictable Walsh integrands. -/
  map_add : ∀ H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ,
    IsTorusPredictableWalshIntegrand μ ℱ T H₁ → IsTorusPredictableWalshIntegrand μ ℱ T H₂ →
    J (H₁ + H₂) =ᵐ[μ] J H₁ + J H₂
  /-- Almost-sure scalar homogeneity on predictable Walsh integrands. -/
  map_smul : ∀ (c : ℝ) (H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ),
    IsTorusPredictableWalshIntegrand μ ℱ T H → J (c • H) =ᵐ[μ] c • J H
  /-- Itô–Walsh $L^2$-isometry and zero expectation on predictable Walsh integrands. -/
  isometry : ∀ H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ, IsTorusPredictableWalshIntegrand μ ℱ T H →
    MemLp (J H) 2 μ ∧ (∫ om, J H om ∂μ = 0) ∧
      (∫ om, (J H om) ^ 2 ∂μ) = ∫ zom, (H zom.1 zom.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ)

/-- Almost-sure vanishing of a periodic Walsh integral operator on the zero integrand. -/
lemma IsTorusWalshIntegralFor.map_zero_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J) : J 0 =ᵐ[μ] 0 :=
  (hJ.det_eq 0 MemLp.zero fun _ _ ↦ rfl).trans hJ.whiteNoise.map_zero

/-- Almost-everywhere noise invariance of `IsTorusWalshIntegralFor`. -/
theorem IsTorusWalshIntegralFor.congr_noise {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W₁ W₂ : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (hJ : IsTorusWalshIntegralFor μ ℱ T W₁ J) :
    IsTorusWalshIntegralFor μ ℱ T W₂ J where
  whiteNoise := hJ.whiteNoise.congr_noise hW
  causal_past t ht ψ hψ hsupp :=
    let ⟨Y, hY, hae⟩ := hJ.causal_past t ht ψ hψ hsupp; ⟨Y, hY, (hW ψ).symm.trans hae⟩
  indep_future t ht ψ hψ hsupp A hA := by
    have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (hJ.indep_future t ht ψ hψ hsupp A hA)
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
    have hs_ae : (W₁ ψ ⁻¹' s : Set Ω) =ᵐ[μ] (W₂ ψ ⁻¹' s : Set Ω) := (hW ψ).preimage s
    rw [← measure_congr (hs_ae.inter EventuallyEqSet.rfl), ← measure_congr hs_ae]
    exact hind s u hs hu
  det_eq ψ hψ hsupp := (hJ.det_eq ψ hψ hsupp).trans (hW ψ)
  rect_eq a b ha hab hbT φ hφ Y hYm hYb := by
    refine (hJ.rect_eq a b ha hab hbT φ hφ Y hYm hYb).trans ?_
    filter_upwards [hW _] with om hom; rw [hom]
  map_add := hJ.map_add
  map_smul := hJ.map_smul
  isometry := hJ.isometry

/-- Non-tautology witness: for $T > 0$, the zero operator fails `IsTorusWalshIntegralFor`. -/
theorem not_isTorusWalshIntegralFor_zero (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) {T : ℝ}
    (hT : 0 < T) (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) :
    ¬ IsTorusWalshIntegralFor μ ℱ T W (fun _ _ ↦ 0) := by
  intro hJ; have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let s : Set (ℝ × UnitAddTorus (Fin 1)) := Ioc 0 T ×ˢ univ
  have hs_meas : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hs_vol : torusSpaceTimeMeasure 1 s = ENNReal.ofReal T := by
    rw [torusSpaceTimeMeasure, Measure.prod_prod, Real.volume_Ioc, sub_zero, measure_univ, mul_one]
  have hψ : MemLp (s.indicator fun _ ↦ (1 : ℝ)) 2 (torusSpaceTimeMeasure 1) :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet 1 (Or.inr (by simp [hs_vol]))
  have h_lp : MemLp (Function.uncurry
      (fun (z : ℝ × UnitAddTorus (Fin 1)) (_ : Ω) ↦ s.indicator (fun _ ↦ (1 : ℝ)) z))
      2 ((torusSpaceTimeMeasure 1).prod μ) := hψ.comp_fst μ
  have hisom := (hJ.isometry _ ⟨h_lp, Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Or.inl ⟨_, hψ, h_lp, fun z hz ↦ indicator_of_notMem (fun hm : z ∈ s ↦ hz hm.1) _, rfl⟩))⟩).2.2
  have hcongr : (fun zom : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
      (s.indicator (fun _ ↦ (1 : ℝ)) zom.1) ^ 2) =
      (s ×ˢ (univ : Set Ω)).indicator fun _ ↦ (1 : ℝ) := by
    ext ⟨z, _⟩; by_cases hz : z ∈ s <;> simp [hz]
  rw [hcongr, integral_indicator (hs_meas.prod MeasurableSet.univ), setIntegral_const,
    Measure.real_def, Measure.prod_prod, hs_vol, measure_univ, mul_one,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_one] at hisom
  simp only [zero_pow two_ne_zero, integral_zero] at hisom; linarith

/-- Mild Itô–Walsh solution $w : \Omega \to C([0, T] \times \mathbb{T}^1, \mathbb{R})$ to
$\partial_t w = \partial_{xx} w + \sigma\,w\,\xi$ relative to $(\mathcal{F}, J)$. -/
def IsMildTorusMultiplicativeSheFor (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T σ : ℝ)
    (J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ) (w₀ : UnitAddTorus (Fin 1) → ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) : Prop :=
  (∀ (t : Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)), Measurable[ℱ t.1] fun om ↦ w om (t, x)) ∧
    (∃ M ≥ (0 : ℝ), ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      MemLp (fun om ↦ w om z) 2 μ ∧ ∫ om, (w om z) ^ 2 ∂μ ≤ M) ∧
    (∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : UnitAddTorus (Fin 1)), w om (⟨0, h0⟩, x) = w₀ x) ∧
    ∀ (t : Icc (0 : ℝ) T), 0 < t.1 → ∀ x : UnitAddTorus (Fin 1),
      IsTorusPredictableWalshIntegrand μ ℱ T (torusSheMildIntegrand σ w t x) ∧
        (fun om ↦ w om (t, x)) =ᵐ[μ]
          fun om ↦ torusHeatFlow1D w₀ t.1 x + J (torusSheMildIntegrand σ w t x) om

/-- Mild Itô–Walsh solution $w : \Omega \to C([0, T] \times \mathbb{T}^1, \mathbb{R})$ to
$\partial_t w = \partial_{xx} w + w\,\xi$ on $[0, T] \times \mathbb{T}^1$. -/
def IsMildTorusMultiplicativeSheSolution (μ : Measure Ω) (T : ℝ)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (w₀ : UnitAddTorus (Fin 1) → ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) : Prop :=
  ∃ (ℱ : Filtration ℝ mΩ) (J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ),
    IsTorusWalshIntegralFor μ ℱ T W J ∧ IsMildTorusMultiplicativeSheFor μ ℱ T 1 J w₀ w

/-- Unique mild Itô–Walsh solution to $\partial_t w = \partial_{xx} w + w\,\xi$ across all valid
Walsh integrals. -/
def IsUniqueMildTorusMultiplicativeSheSolution (μ : Measure Ω) (T : ℝ)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (w₀ : UnitAddTorus (Fin 1) → ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) : Prop :=
  ∃ (ℱ : Filtration ℝ mΩ) (J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ),
    IsTorusWalshIntegralFor μ ℱ T W J ∧ IsMildTorusMultiplicativeSheFor μ ℱ T 1 J w₀ w ∧
      ∀ (J' : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ), IsTorusWalshIntegralFor μ ℱ T W J' →
        ∀ w' : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
          IsMildTorusMultiplicativeSheFor μ ℱ T 1 J' w₀ w' → w' =ᵐ[μ] w

/-- Almost-everywhere noise invariance of `IsMildTorusMultiplicativeSheSolution`. -/
theorem IsMildTorusMultiplicativeSheSolution.congr_noise {μ : Measure Ω} {T : ℝ}
    {W₁ W₂ : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} {w₀ : UnitAddTorus (Fin 1) → ℝ}
    {w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (h : IsMildTorusMultiplicativeSheSolution μ T W₁ w₀ w) :
    IsMildTorusMultiplicativeSheSolution μ T W₂ w₀ w :=
  let ⟨ℱ, J, hJ, hw⟩ := h; ⟨ℱ, J, hJ.congr_noise hW, hw⟩

/-- Almost-everywhere noise invariance of `IsUniqueMildTorusMultiplicativeSheSolution`. -/
theorem IsUniqueMildTorusMultiplicativeSheSolution.congr_noise {μ : Measure Ω} {T : ℝ}
    {W₁ W₂ : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} {w₀ : UnitAddTorus (Fin 1) → ℝ}
    {w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hW : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) (h : IsUniqueMildTorusMultiplicativeSheSolution μ T W₁ w₀ w) :
    IsUniqueMildTorusMultiplicativeSheSolution μ T W₂ w₀ w :=
  let ⟨ℱ, J, hJ, hw, hu⟩ := h
  ⟨ℱ, J, hJ.congr_noise hW, hw,
    fun J' hJ' w' hw' ↦ hu J' (hJ'.congr_noise fun φ ↦ (hW φ).symm) w' hw'⟩

/-- Non-tautology witness: $0$ fails `IsMildTorusMultiplicativeSheSolution` for $w_0 \equiv 1$. -/
theorem not_isMildTorusMultiplicativeSheSolution_zero [Nonempty Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) :
    ¬ IsMildTorusMultiplicativeSheSolution μ 1 W (fun _ ↦ 1) 0 := by
  rintro ⟨_, _, _, _, _, hinit, _⟩
  simpa using hinit (left_mem_Icc.mpr zero_le_one) (Classical.arbitrary Ω) 0

end WalshAndMildShe

/-! ### Classical $\Phi^4_3$ & 1D KPZ PDEs and the Cole–Hopf identity -/

/-- Spatial directional derivative $\partial_{x_i} g(x)$ along coordinate $i$ on $\mathbb{T}^d$. -/
noncomputable def torusPartialDeriv {d : ℕ} (i : Fin d) (g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun r : ℝ ↦ g (Function.update x i (x i + (r : AddCircle (1 : ℝ))))) 0

/-- Defining derivative formula for `torusPartialDeriv`. -/
@[simp, grind =] lemma torusPartialDeriv_apply {d : ℕ} (i : Fin d) (g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusPartialDeriv i g x =
      deriv (fun r : ℝ ↦ g (Function.update x i (x i + (r : AddCircle (1 : ℝ))))) 0 := rfl

/-- Constant functions have zero directional derivative on $\mathbb{T}^d$. -/
lemma torusPartialDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusPartialDeriv i (fun _ ↦ c) x = 0 := by simp [torusPartialDeriv]

/-- Spatial Laplacian $\Delta g(x) = \sum_{i = 1}^d \partial_{x_i}^2 g(x)$ on $\mathbb{T}^d$. -/
noncomputable def torusFunLaplacian {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, torusPartialDeriv i (torusPartialDeriv i g) x

/-- Defining second-derivative sum formula for `torusFunLaplacian`. -/
@[simp, grind =] lemma torusFunLaplacian_apply {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusFunLaplacian g x = ∑ i : Fin d, torusPartialDeriv i (torusPartialDeriv i g) x := rfl

/-- Constant functions have zero spatial Laplacian on $\mathbb{T}^d$. -/
lemma torusFunLaplacian_const {d : ℕ} (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusFunLaplacian (fun _ ↦ c) x = 0 := by simp [torusFunLaplacian]

/-- Two-loop BPHZ mass renormalization counterterm
$C_\varepsilon^\Phi = 3\lambda_0 c_1 \varepsilon^{-1} - 9\lambda_0^2 c_2 \log(\varepsilon^{-1})$
for dynamical $\Phi^4_3$ on $\mathbb{T}^3$. -/
noncomputable def phiFourCounterterm (lam₀ c₁ c₂ ε : ℝ) : ℝ :=
  3 * lam₀ * c₁ * ε⁻¹ - 9 * lam₀ ^ 2 * c₂ * Real.log (ε⁻¹)

/-- BPHZ renormalization counterterm $C_\varepsilon^{\mathrm{KPZ}} = c_0 \varepsilon^{-1} + c_1$
for 1D KPZ on $\mathbb{T}^1$. -/
noncomputable def kpzCounterterm (c₀ c₁ ε : ℝ) : ℝ := c₀ * ε⁻¹ + c₁

/-- Definitional formula for `kpzCounterterm`. -/
lemma kpzCounterterm_def (c₀ c₁ ε : ℝ) : kpzCounterterm c₀ c₁ ε = c₀ * ε⁻¹ + c₁ := rfl

/-- Classical smooth solution $u$ on $[0, T] \times \mathbb{T}^3$ to the renormalized $\Phi^4_3$
equation $\partial_t u = \Delta u - u^3 + c\,u + \xi$ with initial condition $u(0, \cdot) = u_0$. -/
def IsClassicalPhiFourSolution (T c : ℝ) (ξ : ℝ × UnitAddTorus (Fin 3) → ℝ)
    (u₀ : UnitAddTorus (Fin 3) → ℝ) (u : ℝ × UnitAddTorus (Fin 3) → ℝ) : Prop :=
  ContinuousOn u (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun w : ℝ × (Fin 3 → ℝ) ↦ u (w.1, torusQuotient 3 w.2)) (Ioc 0 T ×ˢ univ) ∧
    (∀ x : UnitAddTorus (Fin 3), u (0, x) = u₀ x) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 3),
      HasDerivWithinAt (fun s : ℝ ↦ u (s, x))
        (torusFunLaplacian (fun y ↦ u (t, y)) x - (u (t, x)) ^ 3 + c * u (t, x) + ξ (t, x))
        (Ioc 0 T) t

/-- Classical smooth solution $w$ on $[0, T] \times \mathbb{T}^1$ to the linear multiplicative
heat equation $\partial_t w = \partial_{xx} w + (\xi - c) w$ with $w(0, \cdot) = w_0$. -/
def IsClassicalLinearHeatSolution (T c : ℝ) (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (w : ℝ × UnitAddTorus (Fin 1) → ℝ) : Prop :=
  ContinuousOn w (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) ↦ w (z.1, torusQuotient 1 z.2)) (Ioc 0 T ×ˢ univ) ∧
    (∀ x : UnitAddTorus (Fin 1), w (0, x) = w₀ x) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1),
      HasDerivWithinAt (fun s : ℝ ↦ w (s, x))
        (torusFunLaplacian (fun y ↦ w (t, y)) x + (ξ (t, x) - c) * w (t, x)) (Ioc 0 T) t

/-- Classical smooth solution $h$ on $[0, T] \times \mathbb{T}^1$ to the renormalized 1D KPZ
equation $\partial_t h = \partial_{xx} h + (\partial_x h)^2 - c + \xi$ with $h(0, \cdot) = h_0$. -/
def IsClassicalKpzSolution (T c : ℝ) (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ)
    (h₀ : UnitAddTorus (Fin 1) → ℝ) (h : ℝ × UnitAddTorus (Fin 1) → ℝ) : Prop :=
  ContinuousOn h (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun w : ℝ × (Fin 1 → ℝ) ↦ h (w.1, torusQuotient 1 w.2)) (Ioc 0 T ×ˢ univ) ∧
    (∀ x : UnitAddTorus (Fin 1), h (0, x) = h₀ x) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1),
      HasDerivWithinAt (fun s : ℝ ↦ h (s, x))
        (torusFunLaplacian (fun y ↦ h (t, y)) x +
          (torusPartialDeriv 0 (fun y ↦ h (t, y)) x) ^ 2 - c + ξ (t, x))
        (Ioc 0 T) t

private lemma contDiff_torus1D_slice {T : ℝ} {f : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) ↦ f (z.1, torusQuotient 1 z.2))
      (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)) :
    ContDiff ℝ ∞ fun r : ℝ ↦ f (t, Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))) := by
  have heq : (fun r : ℝ ↦ f (t, Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))) =
      fun r : ℝ ↦ f (t, torusQuotient 1 (torusLift x + fun _ : Fin 1 ↦ r)) :=
    funext fun r ↦ congrArg (fun y ↦ f (t, y)) (funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Function.update_self, torusQuotient_add, torusQuotient_torusLift, Pi.add_apply,
        torusQuotient_apply])
  rw [heq]
  exact hf.comp_contDiff
    (contDiff_const.prodMk (contDiff_const.add (contDiff_pi.mpr fun _ ↦ contDiff_id)))
    fun _ ↦ ⟨ht, mem_univ _⟩

private lemma torusFunLaplacian_exp_1D {g : UnitAddTorus (Fin 1) → ℝ}
    (hg : ∀ x : UnitAddTorus (Fin 1),
      ContDiff ℝ ∞ fun r : ℝ ↦ g (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))))
    (x : UnitAddTorus (Fin 1)) :
    torusFunLaplacian (fun y ↦ Real.exp (g y)) x =
      Real.exp (g x) * (torusFunLaplacian g x + (torusPartialDeriv 0 g x) ^ 2) := by
  let s : ℝ → ℝ := fun r ↦ g (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))
  have hs_cd : ContDiff ℝ ∞ s := hg x
  have hs_deriv : ∀ r : ℝ,
      torusPartialDeriv 0 g (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ)))) = deriv s r :=
    fun r ↦ by
      rw [torusPartialDeriv_apply, show (fun u : ℝ ↦ g (Function.update (Function.update x 0
          (x 0 + (r : AddCircle (1 : ℝ)))) 0 ((Function.update x 0
          (x 0 + (r : AddCircle (1 : ℝ)))) 0 + (u : AddCircle (1 : ℝ))))) =
          s ∘ fun u : ℝ ↦ r + u from funext fun u ↦ by
        dsimp only [Function.comp_apply, s]
        congr 1; ext i; fin_cases i; simp [QuotientAddGroup.mk_add, add_assoc]]
      have hlin : HasDerivAt (fun u : ℝ ↦ r + u) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add r
      simpa using ((hs_cd.differentiable (by simp) (r + 0)).hasDerivAt.comp 0 hlin).deriv
  have hexp_deriv : ∀ y : UnitAddTorus (Fin 1),
      torusPartialDeriv 0 (fun z ↦ Real.exp (g z)) y = Real.exp (g y) * torusPartialDeriv 0 g y :=
    fun y ↦ by
      rw [torusPartialDeriv_apply, torusPartialDeriv_apply]
      simpa [Function.update_eq_self] using ((hg y).differentiable (by simp) 0).hasDerivAt.exp.deriv
  have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (s r)) (Real.exp (s 0) * deriv s 0) 0 :=
    ((hs_cd.differentiable (by simp) 0).hasDerivAt).exp
  have hd2 : HasDerivAt (deriv s) (deriv (deriv s) 0) 0 :=
    (((by simpa using hs_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) s).deriv').differentiable
      (by simp) 0).hasDerivAt
  have hmul_d : HasDerivAt (fun r : ℝ ↦ Real.exp (s r) * deriv s r)
      (Real.exp (s 0) * deriv s 0 * deriv s 0 + Real.exp (s 0) * deriv (deriv s) 0) 0 := hd1.mul hd2
  have hlap_g : torusFunLaplacian g x = deriv (deriv s) 0 := by
    rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply]; simp_rw [hs_deriv]
  rw [torusFunLaplacian_apply, Fin.sum_univ_one, torusPartialDeriv_apply,
    show (fun r : ℝ ↦ torusPartialDeriv 0 (fun z ↦ Real.exp (g z))
      (Function.update x 0 (x 0 + (r : AddCircle (1 : ℝ))))) =
      fun r : ℝ ↦ Real.exp (s r) * deriv s r from funext fun r ↦ by rw [hexp_deriv, hs_deriv],
    hmul_d.deriv, hlap_g, show s 0 = g x by simp [s],
    show deriv s 0 = torusPartialDeriv 0 g x by simp [s]]
  ring

/-- **Classical Cole–Hopf equivalence (under standard Lean axioms)**: a smooth field $h$ solves 1D
KPZ
$\partial_t h = \partial_{xx} h + (\partial_x h)^2 - c + \xi$ on $[0, T] \times \mathbb{T}^1$ iff
$w = \exp(h)$ solves $\partial_t w = \partial_{xx} w + (\xi - c) w$ with $w(0, \cdot) = \exp(h_0)$.
-/
theorem isClassicalKpzSolution_iff_exp_heat {T c : ℝ} {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    {h₀ : UnitAddTorus (Fin 1) → ℝ} {h : ℝ × UnitAddTorus (Fin 1) → ℝ} :
    IsClassicalKpzSolution T c ξ h₀ h ↔
      IsClassicalLinearHeatSolution T c ξ (fun x ↦ Real.exp (h₀ x)) (fun z ↦ Real.exp (h z)) := by
  constructor
  · rintro ⟨hcont, hcd, hinit, hpde⟩
    refine ⟨Real.continuous_exp.comp_continuousOn hcont, hcd.exp,
      fun x ↦ by dsimp only; rw [hinit x], fun t ht x ↦ ?_⟩
    have hlap := torusFunLaplacian_exp_1D (g := fun y ↦ h (t, y))
      (fun y ↦ contDiff_torus1D_slice hcd ht y) x
    refine ((hpde t ht x).exp).congr_deriv ?_; rw [hlap]; ring
  · rintro ⟨hcont, hcd, hinit, hpde⟩
    have hcd_h : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin 1 → ℝ) ↦ h (w.1, torusQuotient 1 w.2))
        (Ioc 0 T ×ˢ univ) :=
      (hcd.log fun _ _ ↦ (Real.exp_pos _).ne').congr fun _ _ ↦ (Real.log_exp _).symm
    refine ⟨(hcont.log fun _ _ ↦ (Real.exp_pos _).ne').congr fun _ _ ↦ (Real.log_exp _).symm,
      hcd_h, fun x ↦ Real.exp_injective (hinit x), fun t ht x ↦ ?_⟩
    have hlap := torusFunLaplacian_exp_1D (g := fun y ↦ h (t, y))
      (fun y ↦ contDiff_torus1D_slice hcd_h ht y) x
    have hlog_d := ((hpde t ht x).log (Real.exp_pos (h (t, x))).ne').congr
      (fun s _ ↦ (Real.log_exp (h (s, x))).symm) (Real.log_exp (h (t, x))).symm
    refine hlog_d.congr_deriv ?_
    have hne : Real.exp (h (t, x)) ≠ 0 := (Real.exp_pos _).ne'
    rw [hlap]; field_simp [hne]; ring

/-- Forward classical Cole–Hopf transformation. -/
theorem exp_isClassicalHeat_of_isClassicalKpzSolution {T c : ℝ} {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    {h₀ : UnitAddTorus (Fin 1) → ℝ} {h : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hh : IsClassicalKpzSolution T c ξ h₀ h) :
    IsClassicalLinearHeatSolution T c ξ (fun x ↦ Real.exp (h₀ x)) (fun z ↦ Real.exp (h z)) :=
  isClassicalKpzSolution_iff_exp_heat.mp hh

/-- Zero-noise zero-datum base-case witness for `IsClassicalPhiFourSolution`. -/
theorem isClassicalPhiFourSolution_zero (T c : ℝ) : IsClassicalPhiFourSolution T c 0 0 0 :=
  ⟨continuousOn_const, contDiffOn_const, fun _ ↦ rfl, fun t _ _ ↦ by
    simpa [torusFunLaplacian] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩

/-- Nonzero equilibrium witness: $u \equiv 1$ solves $\partial_t u = \Delta u - u^3 + u$. -/
theorem isClassicalPhiFourSolution_const_one (T : ℝ) :
    IsClassicalPhiFourSolution T 1 0 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨continuousOn_const, contDiffOn_const, fun _ ↦ rfl, fun t _ _ ↦ by
    simpa [torusFunLaplacian] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt⟩

/-- Non-tautology witness: $u \equiv 1$ fails `IsClassicalPhiFourSolution` at $c = 0, \xi = 0$. -/
theorem not_isClassicalPhiFourSolution_const_one_zero_mass {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalPhiFourSolution T 0 0 (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨_, _, _, hpde⟩
  have hd := (hpde (T / 2) ⟨by linarith, by linarith⟩ 0).hasDerivAt
    (Ioc_mem_nhds (by linarith) (by linarith))
  have heq := hd.unique (hasDerivAt_const (T / 2) (1 : ℝ)); simp at heq

/-- Positive `[Nontrivial]` witness for `IsClassicalPhiFourSolution`. -/
theorem exists_isClassicalPhiFourSolution_nontrivial :
    ∃ u : ℝ × UnitAddTorus (Fin 3) → ℝ, Nontrivial (UnitAddTorus (Fin 3)) ∧
      IsClassicalPhiFourSolution 1 1 0 (fun _ ↦ 1) u ∧ u ≠ 0 :=
  ⟨fun _ ↦ 1, nontrivial_unitAddTorus_of_pos (by omega), isClassicalPhiFourSolution_const_one 1,
    fun h ↦ one_ne_zero (congr_fun h (0, 0))⟩

/-- Constant-datum linear-drift witness: $h(t, x) = a - c\,t$ solves 1D KPZ with $\xi = 0$. -/
theorem isClassicalKpzSolution_linear_drift (T c a : ℝ) :
    IsClassicalKpzSolution T c 0 (fun _ ↦ a) (fun z ↦ a - c * z.1) :=
  ⟨(continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn,
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn,
    fun _ ↦ by simp, fun t _ _ ↦ by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ a - c * s) (-c) (Ioc 0 T) t := by
        simpa using ((hasDerivAt_id t).const_mul c |>.const_sub a).hasDerivWithinAt
      simpa using hd⟩

/-- Non-tautology witness: $h \equiv 0$ fails `IsClassicalKpzSolution` at $c = 1, \xi = 0$. -/
theorem not_isClassicalKpzSolution_zero {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalKpzSolution T 1 0 0 0 := by
  rintro ⟨_, _, _, hpde⟩
  have hd := (hpde (T / 2) ⟨by linarith, by linarith⟩ 0).hasDerivAt
    (Ioc_mem_nhds (by linarith) (by linarith))
  have heq := hd.unique (hasDerivAt_const (T / 2) (0 : ℝ)); simp at heq

/-- Positive `[Nontrivial]` witness for `IsClassicalKpzSolution`. -/
theorem exists_isClassicalKpzSolution_nontrivial :
    ∃ h : ℝ × UnitAddTorus (Fin 1) → ℝ, Nontrivial (UnitAddTorus (Fin 1)) ∧
      IsClassicalKpzSolution 1 0 0 (fun _ ↦ 1) h ∧ h ≠ 0 :=
  ⟨fun _ ↦ 1, nontrivial_unitAddTorus_of_pos le_rfl,
    by simpa using isClassicalKpzSolution_linear_drift 1 0 1,
    fun h ↦ one_ne_zero (congr_fun h (0, 0))⟩

/-! ### Under standard Lean axioms, errata & sharpness witnesses (`kpzZeroSpikeFun`) -/

/-- Discontinuous origin-spike initial profile $h_0(x) = \mathbf{1}_{\{0\}}(x)$ on $\mathbb{T}^1$:
Haar-a.e. zero (hence distributionally $0 \in \mathcal{C}^\beta(\mathbb{T}^1)$ for every $\beta$),
yet discontinuous with $\exp(h_0(0)) = e \neq 1 = \exp(0)$. -/
noncomputable def kpzZeroSpikeFun (x : UnitAddTorus (Fin 1)) : ℝ := if x = 0 then 1 else 0

/-- Origin value `kpzZeroSpikeFun 0 = 1`. -/
@[simp, grind =] lemma kpzZeroSpikeFun_zero : kpzZeroSpikeFun 0 = 1 := by simp [kpzZeroSpikeFun]

/-- Off-origin vanishing of `kpzZeroSpikeFun`. -/
lemma kpzZeroSpikeFun_of_ne_zero {x : UnitAddTorus (Fin 1)} (hx : x ≠ 0) :
    kpzZeroSpikeFun x = 0 := by simp [kpzZeroSpikeFun, hx]

private noncomputable def kpzHarmonicPt (n : ℕ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : AddCircle (1 : ℝ))

private lemma kpzHarmonicPt_mem_Ico (n : ℕ) : ((n + 2 : ℝ)⁻¹ : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
  ⟨by positivity, by rw [zero_add]; exact inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma kpzHarmonicPt_ne_zero (n : ℕ) : kpzHarmonicPt n ≠ 0 := fun h ↦ by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (kpzHarmonicPt_mem_Ico n)
    ⟨le_rfl, by norm_num⟩).mp (by simpa [kpzHarmonicPt] using congr_fun h 0)
  exact (inv_pos.mpr (by positivity : (0 : ℝ) < n + 2)).ne' heq

private lemma kpzHarmonicPt_injective : Function.Injective kpzHarmonicPt := fun m n hmn ↦ by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have heq := inv_injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    (kpzHarmonicPt_mem_Ico m) (kpzHarmonicPt_mem_Ico n)).mp (congr_fun hmn 0))
  exact Nat.cast_injective (R := ℝ) (by linarith)

/-- `kpzZeroSpikeFun` vanishes Haar-almost everywhere on $\mathbb{T}^1$. -/
theorem kpzZeroSpikeFun_ae_eq_zero : kpzZeroSpikeFun =ᵐ[volume] 0 := by
  have hnull : (volume : Measure (UnitAddTorus (Fin 1))) ({0} : Set _) = 0 := by
    by_contra hne
    have hdisj : Pairwise fun m n : ℕ ↦
        Disjoint ({kpzHarmonicPt m} : Set (UnitAddTorus (Fin 1))) {kpzHarmonicPt n} :=
      fun m n hmn ↦ disjoint_singleton.mpr fun h ↦ hmn (kpzHarmonicPt_injective h)
    have htrans : ∀ n : ℕ, (volume : Measure (UnitAddTorus (Fin 1))) ({kpzHarmonicPt n}) =
        (volume : Measure (UnitAddTorus (Fin 1))) ({0}) := fun n ↦ by
      rw [show ({kpzHarmonicPt n} : Set _) = (fun y ↦ y + -kpzHarmonicPt n) ⁻¹' {0} by ext; simp,
        measure_preimage_add_right]
    have htop : (⊤ : ℝ≥0∞) ≤ 1 := calc
      (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (volume : Measure (UnitAddTorus (Fin 1))) ({0}) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hne).symm
      _ = ∑' n : ℕ, (volume : Measure (UnitAddTorus (Fin 1))) ({kpzHarmonicPt n}) := by
        simp_rw [htrans]
      _ = (volume : Measure (UnitAddTorus (Fin 1))) (⋃ n, {kpzHarmonicPt n}) :=
        (measure_iUnion hdisj fun _ ↦ measurableSet_singleton _).symm
      _ ≤ (volume : Measure (UnitAddTorus (Fin 1))) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
    exact ENNReal.one_ne_top (top_unique htop)
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null (fun x hx ↦ by by_contra hx0; exact hx (kpzZeroSpikeFun_of_ne_zero hx0))
    hnull

/-- As a periodic distribution, `kpzZeroSpikeFun` is identically $0$. -/
@[simp] theorem torusDistribution_ofRealFun_kpzZeroSpikeFun :
    TorusDistribution.ofRealFun kpzZeroSpikeFun = 0 := by
  ext k
  rw [TorusDistribution.ofRealFun_val, Submodule.coe_zero, Pi.zero_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [kpzZeroSpikeFun_ae_eq_zero] with x hx; simp [hx]

/-- `kpzZeroSpikeFun` has identical periodic Besov regularity $\mathcal{C}^\beta(\mathbb{T}^1)$
to $0$ for every $\beta \in \mathbb{R}$. -/
theorem memTorusBesovHolder_kpzZeroSpikeFun (β : ℝ) :
    MemTorusBesovHolder (canonicalLPChi 1) (canonicalLPRho 1) β
      (TorusDistribution.ofRealFun kpzZeroSpikeFun) := by
  rw [torusDistribution_ofRealFun_kpzZeroSpikeFun]; exact MemTorusBesovHolder.zero _ _ β

/-- `kpzZeroSpikeFun` is discontinuous on $\mathbb{T}^1$. -/
theorem not_continuous_kpzZeroSpikeFun : ¬ Continuous kpzZeroSpikeFun := fun hcont ↦ by
  have htend : Tendsto kpzHarmonicPt atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro _
    have hreal : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    change Tendsto (fun n : ℕ ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (0 : AddCircle (1 : ℝ)))
    rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from
      (QuotientAddGroup.mk_zero _).symm]
    exact ((continuous_quotient_mk' : Continuous fun r : ℝ ↦ (r : AddCircle (1 : ℝ))).tendsto
      0).comp hreal
  have hval : Tendsto (kpzZeroSpikeFun ∘ kpzHarmonicPt) atTop (𝓝 (kpzZeroSpikeFun 0)) :=
    (hcont.tendsto 0).comp htend
  rw [show kpzZeroSpikeFun ∘ kpzHarmonicPt = fun _ ↦ (0 : ℝ) from
    funext fun n ↦ kpzZeroSpikeFun_of_ne_zero (kpzHarmonicPt_ne_zero n),
    kpzZeroSpikeFun_zero] at hval
  exact one_ne_zero (tendsto_nhds_unique hval tendsto_const_nhds)

/-- Pointwise Cole–Hopf mismatch at the origin: $\exp(h_0(0)) = \exp(1) \neq 1 = \exp(0)$. -/
theorem exp_kpzZeroSpikeFun_zero_ne_one : Real.exp (kpzZeroSpikeFun 0) ≠ Real.exp 0 := by
  rw [kpzZeroSpikeFun_zero]; exact Real.exp_injective.ne one_ne_zero

/-- Erratum witness: no classical 1D KPZ solution exists with discontinuous Haar-null spike initial
datum `kpzZeroSpikeFun` on any positive horizon $T > 0$. -/
theorem not_exists_isClassicalKpzSolution_kpzZeroSpikeFun {T c : ℝ} (hT : 0 < T)
    (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    ¬ ∃ h : ℝ × UnitAddTorus (Fin 1) → ℝ, IsClassicalKpzSolution T c ξ kpzZeroSpikeFun h := by
  rintro ⟨h, hcont, _, hinit, _⟩
  have hslice : Continuous fun x : UnitAddTorus (Fin 1) ↦ h (0, x) := by
    rw [← continuousOn_univ]
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨left_mem_Icc.mpr hT.le, mem_univ x⟩
  rw [show (fun x : UnitAddTorus (Fin 1) ↦ h (0, x)) = kpzZeroSpikeFun from funext hinit] at hslice
  exact not_continuous_kpzZeroSpikeFun hslice

end ProbabilityTheory
