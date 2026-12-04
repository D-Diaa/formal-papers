module

public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.Analysis.MvPolynomial.SphericalTranslation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Spherical Steklov Averages and Pawelke's Smoothing Operator

On the Euclidean unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`) with polar surface
measure `volume.toSphere` (`σₛ n`) and $L^p(\mathbb{S}^{n-1})$ (`1 ≤ p ≤ ∞`), we develop:

1. **Pawelke's Steklov weight and mass** (`steklovWeight`, `steklovMass`):
   $w_\theta(u) = \sin^{n-2} u \int_u^\theta \sin^{-(n-2)}\tau\,d\tau$ on $(0, \theta)$,
   $G(\theta) = \int_0^\theta w_\theta(u)\,du$, its Legendre–Gegenbauer ODE identity,
   monotonicity, strict positivity on $(0, \pi)$, sharp quadratic bounds
   $\frac{\theta^2}{2(n-1)} \le G(\theta) \le \frac{\theta^2}{2}$ on $(0, \pi/2]$, and
   $|G(\theta) - (1 - \cos\theta)/(n-1)| \le \theta^4 / 4$.
2. **Pawelke's $L^p$ spherical Steklov operator $V_\theta$** (`sphericalSteklovLp`):
   contractive averaging operator $V_\theta f = G(\theta)^{-1} \int_0^\theta w_\theta(u) S_u f\,du$,
   spectral multiplier formula, commutativity, exact fundamental identity
   $\Delta_\theta^r g = G(\theta)^r V_\theta^r(\widetilde{\Delta}^r g)$, iterated smoothing
   $\widetilde{\Delta}^r(V_\theta^r f) = G(\theta)^{-r} \Delta_\theta^r f$, Minkowski bound
   $\|V_\theta f - f\|_p \le \omega^2(f, \theta)_p$, and pointwise convergence on $C(\mathbb{S})$.

The companion module `PaperLib.Analysis.MvPolynomial.SphericalPoincare` builds on this module
to establish the spherical Green's kernel, $L^p$ spherical Poincaré inequality, global `[0, π]`
difference bounds, and the two-term Voronovskaya–Taylor estimate.

## Main declarations

* `MvPolynomial.intervalIntegral_triangle_swap_and_integrable`,
  `MvPolynomial.hasDerivAt_sin_pow_mul_deriv_sphericalLegendrePoly`,
  `MvPolynomial.sin_pow_mul_deriv_sphericalLegendrePoly_eq_integral`.
* `MvPolynomial.steklovWeight`, `MvPolynomial.steklovWeight_def`,
  `MvPolynomial.steklovWeight_of_mem`, `MvPolynomial.steklovWeight_eq_zero_of_not_mem`,
  `MvPolynomial.steklovWeight_zero_right`,
  `MvPolynomial.steklovWeight_nonneg`, `MvPolynomial.intervalIntegrable_steklovWeight`,
  `MvPolynomial.steklovMass`, `MvPolynomial.steklovMass_def`, `MvPolynomial.steklovMass_zero`,
  `MvPolynomial.steklovMass_nonneg`, `MvPolynomial.steklovMass_eq_integral_pi`,
  `MvPolynomial.steklovMass_mono`, `MvPolynomial.steklovMass_ge`, `MvPolynomial.steklovMass_le`,
  `MvPolynomial.steklovMass_pos`,
  `MvPolynomial.integral_steklovWeight_mul_sphericalLegendrePoly`,
  `MvPolynomial.integral_steklovWeight_mul_sphericalLegendrePoly_eq`,
  `MvPolynomial.abs_steklovMass_sub_one_sub_cos_div_le`.
* `MvPolynomial.sphericalSteklovLp`, `MvPolynomial.sphericalSteklovLp_def`,
  `MvPolynomial.sphericalSteklovLp_of_mem_Ioo`, `MvPolynomial.sphericalSteklovLp_zero`,
  `MvPolynomial.opNorm_sphericalSteklovLp_le`, `MvPolynomial.norm_sphericalSteklovLp_le`,
  `MvPolynomial.zonalProjectionLp_sphericalSteklovLp`,
  `MvPolynomial.commute_sphericalSteklovLp_sphericalTranslationLp`,
  `MvPolynomial.commute_sphericalSteklovLp`,
  `MvPolynomial.commute_sphericalSteklovLp_sphericalDiffOp`,
  `MvPolynomial.sphericalTranslationLp_sub_self_eq_steklovMass_smul`,
  `MvPolynomial.sphericalDiffOp_eq_steklovMass_pow_smul`,
  `MvPolynomial.hasWeakSphereLaplaceBeltrami_sphericalSteklovLp`,
  `MvPolynomial.hasWeakSphereLaplaceBeltrami_sphericalSteklovLp_pow`,
  `MvPolynomial.norm_sphericalSteklovLp_sub_self_le`,
  `MvPolynomial.tendsto_sphericalSteklovFun_at_zero`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MvPolynomial

noncomputable section

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Shared 1D integration and trigonometric helpers -/

private lemma ae_ne_restrict_volume (s : Set ℝ) (c : ℝ) :
    ∀ᵐ u : ℝ ∂volume.restrict s, u ≠ c :=
  ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le)

private lemma sin_pow_nonneg_of_Icc {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ Real.sin t ^ m :=
  pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) m

private lemma sin_pow_pos_of_Ioo {m : ℕ} {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < Real.sin t ^ m :=
  pow_pos (Real.sin_pos_of_pos_of_lt_pi ht0 htpi) m

private lemma intervalIntegrable_sin_pow (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ m) volume a b :=
  (Real.continuous_sin.pow m).intervalIntegrable a b

private lemma integral_zero_pi_eq_integral_zero_of_eq_zero_Ioc {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθpi : θ ≤ Real.pi) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 Real.pi)
    (hzero : ∀ u ∈ Ioc θ Real.pi, f u = 0) :
    ∫ u in (0 : ℝ)..Real.pi, f u = ∫ u in (0 : ℝ)..θ, f u := by
  have h1 := hf.mono_set (by
    rw [uIcc_of_le hθ0, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right hθpi)
  have h2 := hf.mono_set (by
    rw [uIcc_of_le hθpi, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left hθ0)
  have htail : ∫ u in θ..Real.pi, f u = 0 := by
    rw [intervalIntegral.integral_of_le hθpi]
    exact integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hzero)
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2, htail, add_zero]

/-- Fubini swap and marginal interval integrability for a bounded measurable kernel on the
open triangle `{(u, τ) : 0 < u < τ < b}`. -/
theorem intervalIntegral_triangle_swap_and_integrable {b C : ℝ} (hb : 0 < b) {K : ℝ → ℝ → ℝ}
    (hK_sm : StronglyMeasurable (Function.uncurry K))
    (hK_bd : ∀ u τ, 0 < u → u < τ → τ < b → |K u τ| ≤ C) :
    IntervalIntegrable (fun u : ℝ ↦ ∫ τ in u..b, K u τ) volume 0 b ∧
      IntervalIntegrable (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, K u τ) volume 0 b ∧
      ∫ u in (0 : ℝ)..b, ∫ τ in u..b, K u τ =
        ∫ τ in (0 : ℝ)..b, ∫ u in (0 : ℝ)..τ, K u τ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 b)
  let G : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 < p.2}).indicator (Function.uncurry K)
  have hG_int : Integrable G (ν.prod ν) := by
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    refine (integrable_const (max C 0)).mono'
      (hK_sm.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet).aestronglyMeasurable
      ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_ne_restrict_volume (Ioc 0 b) b)] with p h1 h2 hb2
    by_cases hlt : p.1 < p.2
    · rw [show G p = K p.1 p.2 by
        dsimp only [G]; rw [indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 < q.2} from hlt)]; rfl,
        Real.norm_eq_abs]
      exact (hK_bd p.1 p.2 h1.1 hlt (lt_of_le_of_ne h2.2 hb2)).trans (le_max_left _ _)
    · rw [show G p = 0 by
        dsimp only [G]; rw [indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 < q.2} from hlt)],
        norm_zero]
      exact le_max_right _ _
  have hLHS_ae :
      (fun u : ℝ ↦ ∫ τ : ℝ, G (u, τ) ∂ν) =ᵐ[ν] fun u ↦ ∫ τ in u..b, K u τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hcongr : (fun τ : ℝ ↦ G (u, τ)) =ᵐ[ν] (Ioc u b).indicator (K u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      by_cases hlt : u < τ
      · simp [G, indicator_of_mem, hlt, hτ.2]
      · simp [G, indicator_of_notMem, hlt, show τ ∉ Ioc u b from fun h ↦ hlt h.1]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_eq_left hu.1.le, min_self,
      ← intervalIntegral.integral_of_le hu.2]
  have hRHS_ae :
      (fun τ : ℝ ↦ ∫ u : ℝ, G (u, τ) ∂ν) =ᵐ[ν] fun τ ↦ ∫ u in (0 : ℝ)..τ, K u τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hcongr : (fun u : ℝ ↦ G (u, τ)) =ᵐ[ν] (Ioc 0 τ).indicator (fun u ↦ K u τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_restrict_volume (Ioc 0 b) τ] with
        u hu hune
      by_cases hlt : u < τ
      · simp [G, indicator_of_mem, hlt, hu.1, hlt.le]
      · simp [G, indicator_of_notMem, hlt,
          show u ∉ Ioc 0 τ from fun h ↦ hlt (lt_of_le_of_ne h.2 hune)]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hτ.2,
      ← intervalIntegral.integral_of_le hτ.1.le]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hG_int.integral_prod_left.congr hLHS_ae),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hG_int.integral_prod_right.congr hRHS_ae), ?_⟩
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
    ← integral_congr_ae hLHS_ae, ← integral_congr_ae hRHS_ae,
    MeasureTheory.integral_integral_swap (f := fun u τ ↦ G (u, τ)) hG_int]

private lemma sin_pow_mul_inv_sin_pow_le {m : ℕ} {θ u τ : ℝ} (hθpi : θ < Real.pi)
    (hu0 : 0 ≤ u) (huτ : u ≤ τ) (hτθ : τ ≤ θ) (hτ0 : 0 < τ) :
    Real.sin u ^ m * (Real.sin τ ^ m)⁻¹ ≤ ((Real.sin θ)⁻¹) ^ m := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hτ0 hτθ) hθpi
  have hsinτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ0 (hτθ.trans_lt hθpi)
  have hbase : Real.sin u * (Real.sin τ)⁻¹ ≤ (Real.sin θ)⁻¹ := by
    by_cases hτhalf : τ ≤ Real.pi / 2
    · have h1 : Real.sin u * (Real.sin τ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hsinτ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hτhalf huτ
      exact h1.trans ((one_le_inv₀ hsinθ).mpr (Real.sin_le_one θ))
    · push Not at hτhalf
      have hanti : Real.sin θ ≤ Real.sin τ := by
        rw [← Real.sin_pi_sub θ, ← Real.sin_pi_sub τ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact ((mul_le_mul_of_nonneg_right (Real.sin_le_one u) (inv_nonneg.mpr hsinτ.le)).trans_eq
        (one_mul _)).trans ((inv_le_inv₀ hsinτ hsinθ).mpr hanti)
  rw [← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hu0 ((huτ.trans hτθ).trans hθpi.le))
    (inv_nonneg.mpr hsinτ.le)) hbase m

private lemma continuousOn_inv_sin_pow {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun τ : ℝ ↦ (Real.sin τ ^ m)⁻¹) (Icc a b) :=
  ContinuousOn.inv₀ (Real.continuous_sin.pow m).continuousOn fun _ hτ ↦
    (sin_pow_pos_of_Ioo (ha.trans_le hτ.1) (hτ.2.trans_lt hb)).ne'

/-- Derivative identity for the spherical Legendre–Gegenbauer ODE in Sturm–Liouville form. -/
theorem hasDerivAt_sin_pow_mul_deriv_sphericalLegendrePoly {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -(Real.sin t ^ (n - 1)) *
        (Polynomial.derivative (sphericalLegendrePoly n j)).eval (Real.cos t))
      (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) * Real.sin τ ^ (n - 2) *
        (sphericalLegendrePoly n j).eval (Real.cos τ)) τ := by
  set P : Polynomial ℝ := sphericalLegendrePoly n j
  have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.sin t ^ (n - 1)))
      (-(((n - 1 : ℕ) : ℝ) * Real.sin τ ^ (n - 1 - 1) * Real.cos τ)) τ :=
    ((Real.hasDerivAt_sin τ).pow (n - 1)).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (Real.cos t))
      (P.derivative.derivative.eval (Real.cos τ) * (-Real.sin τ)) τ :=
    (P.derivative.hasDerivAt (Real.cos τ)).comp τ (Real.hasDerivAt_cos τ)
  refine (h1.mul h2).congr_deriv ?_
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hode := congrArg (Polynomial.eval (Real.cos τ)) (Polynomial.gegenbauerPoly_ode ℝ lam j)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode
  set c : ℝ := ((Polynomial.gegenbauerPoly ℝ lam j).eval 1)⁻¹
  have hP_ode : (1 - Real.cos τ ^ 2) * P.derivative.derivative.eval (Real.cos τ) -
      ((n : ℝ) - 1) * Real.cos τ * P.derivative.eval (Real.cos τ) +
      (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) * P.eval (Real.cos τ) = 0 := by
    rw [show P = Polynomial.C c * Polynomial.gegenbauerPoly ℝ lam j from rfl,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show 2 * lam + 1 = (n : ℝ) - 1 by dsimp only [lam]; ring,
      show 2 * lam = (n : ℝ) - 2 by dsimp only [lam]; ring] at hode
    linear_combination c * hode
  have hpow2 : Real.sin τ ^ (n - 1) * Real.sin τ = Real.sin τ ^ (n - 2) * Real.sin τ ^ 2 := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [show Real.sin τ ^ (n - 1 - 1) = Real.sin τ ^ (n - 2) from rfl, hcast]
  linear_combination Real.sin τ ^ (n - 2) * hP_ode +
    P.derivative.derivative.eval (Real.cos τ) * (hpow2 + Real.sin τ ^ (n - 2) * Real.sin_sq τ)

/-- Integrated Sturm–Liouville ODE for the spherical Legendre polynomial `P_j^n(cos u)`. -/
theorem sin_pow_mul_deriv_sphericalLegendrePoly_eq_integral {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    (τ : ℝ) :
    -(Real.sin τ ^ (n - 1)) *
        (Polynomial.derivative (sphericalLegendrePoly n j)).eval (Real.cos τ) =
      -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) *
          (sphericalLegendrePoly n j).eval (Real.cos u) := by
  have hcont : Continuous (fun u : ℝ ↦
      -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) * Real.sin u ^ (n - 2) *
        (sphericalLegendrePoly n j).eval (Real.cos u)) :=
    (continuous_const.mul (Real.continuous_sin.pow _)).mul
      ((sphericalLegendrePoly n j).continuous.comp Real.continuous_cos)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_sin_pow_mul_deriv_sphericalLegendrePoly hn j u)
    (hcont.intervalIntegrable 0 τ)
  rw [Real.sin_zero, zero_pow (by omega), neg_zero, zero_mul, sub_zero] at hftc
  have hpull : (fun u : ℝ ↦ -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) * Real.sin u ^ (n - 2) *
      (sphericalLegendrePoly n j).eval (Real.cos u)) =
      fun u ↦ -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        (Real.sin u ^ (n - 2) * (sphericalLegendrePoly n j).eval (Real.cos u)) :=
    funext fun _ ↦ by ring
  rw [hpull, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-! ### Section 1: Pawelke Steklov weight, mass, and Legendre ODE identity -/

section SteklovWeight

/-- Pawelke's spherical Steklov angular weight
$w_\theta(u) = \sin^{n-2} u \int_u^\theta \sin^{-(n-2)}\tau\,d\tau$ on $(0, \theta)$,
extended by `0` outside `(0, θ)`. -/
def steklovWeight (n : ℕ) (θ u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) θ then
    Real.sin u ^ (n - 2) * ∫ τ in u..θ, (Real.sin τ ^ (n - 2))⁻¹
  else 0

/-- Definitional unfolding of `MvPolynomial.steklovWeight`. -/
theorem steklovWeight_def (n : ℕ) (θ u : ℝ) :
    steklovWeight n θ u =
      if u ∈ Ioo (0 : ℝ) θ then
        Real.sin u ^ (n - 2) * ∫ τ in u..θ, (Real.sin τ ^ (n - 2))⁻¹
      else 0 := rfl

/-- Evaluation of `steklovWeight` on `(0, θ)`. -/
theorem steklovWeight_of_mem {n : ℕ} {θ u : ℝ} (hu : u ∈ Ioo (0 : ℝ) θ) :
    steklovWeight n θ u =
      Real.sin u ^ (n - 2) * ∫ τ in u..θ, (Real.sin τ ^ (n - 2))⁻¹ := by
  simp [steklovWeight_def, hu]

/-- `steklovWeight` vanishes outside `(0, θ)`. -/
@[simp]
theorem steklovWeight_eq_zero_of_not_mem {n : ℕ} {θ u : ℝ} (hu : u ∉ Ioo (0 : ℝ) θ) :
    steklovWeight n θ u = 0 := by
  simp [steklovWeight_def, hu]

/-- `steklovWeight` vanishes at `u = 0`. -/
theorem steklovWeight_zero_right (n : ℕ) (θ : ℝ) : steklovWeight n θ 0 = 0 :=
  steklovWeight_eq_zero_of_not_mem (by simp)

/-- Pawelke's Steklov mass $G(\theta) = \int_0^\theta w_\theta(u)\,du$. -/
def steklovMass (n : ℕ) (θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, steklovWeight n θ u

/-- Definitional unfolding of `MvPolynomial.steklovMass`. -/
theorem steklovMass_def (n : ℕ) (θ : ℝ) :
    steklovMass n θ = ∫ u in (0 : ℝ)..θ, steklovWeight n θ u := rfl

/-- `steklovMass` vanishes at `θ = 0`. -/
@[simp]
theorem steklovMass_zero (n : ℕ) : steklovMass n 0 = 0 := by
  rw [steklovMass_def, intervalIntegral.integral_same]

/-- Nonnegativity of `steklovWeight n θ u` for `θ ≤ π`. -/
theorem steklovWeight_nonneg {n : ℕ} {θ : ℝ} (hθ : θ ≤ Real.pi) (u : ℝ) :
    0 ≤ steklovWeight n θ u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) θ
  · rw [steklovWeight_of_mem hu]
    exact mul_nonneg (sin_pow_nonneg_of_Icc hu.1.le (hu.2.le.trans hθ))
      (intervalIntegral.integral_nonneg hu.2.le fun τ hτ ↦
        inv_nonneg.mpr (sin_pow_nonneg_of_Icc (hu.1.le.trans hτ.1) (hτ.2.trans hθ)))
  · rw [steklovWeight_eq_zero_of_not_mem hu]

/-- Nonnegativity of `steklovMass n θ` for `0 ≤ θ ≤ π`. -/
theorem steklovMass_nonneg {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    0 ≤ steklovMass n θ :=
  intervalIntegral.integral_nonneg hθ0 fun u _ ↦ steklovWeight_nonneg hθpi u

private lemma steklovWeight_fubini {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun u : ℝ ↦ steklovWeight n θ u * φ u) volume 0 θ ∧
      IntervalIntegrable (fun τ : ℝ ↦ (Real.sin τ ^ (n - 2))⁻¹ *
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u) volume 0 θ ∧
      ∫ u in (0 : ℝ)..θ, steklovWeight n θ u * φ u =
        ∫ τ in (0 : ℝ)..θ, (Real.sin τ ^ (n - 2))⁻¹ *
          ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := θ)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let K : ℝ → ℝ → ℝ :=
    fun u τ ↦ Real.sin u ^ (n - 2) * (Real.sin τ ^ (n - 2))⁻¹ * φ u
  have hK_sm : StronglyMeasurable (Function.uncurry K) :=
    ((((Real.continuous_sin.pow _).comp continuous_fst).measurable.mul
      (((Real.continuous_sin.pow _).comp continuous_snd).measurable.inv)).mul
      (hφ.comp continuous_fst).measurable).stronglyMeasurable
  obtain ⟨hL_int, hR_int, hswap⟩ := intervalIntegral_triangle_swap_and_integrable hθ0 hK_sm
    (C := ((Real.sin θ)⁻¹) ^ (n - 2) * max M 0) fun u τ hu0 huτ hτθ ↦ by
      dsimp only [K]
      rw [abs_mul, abs_of_nonneg (mul_nonneg
        (sin_pow_nonneg_of_Icc hu0.le ((huτ.trans hτθ).le.trans hθpi.le))
        (inv_nonneg.mpr (sin_pow_nonneg_of_Icc (hu0.trans huτ).le (hτθ.le.trans hθpi.le))))]
      have hφ_bd : |φ u| ≤ M := by
        simpa [Real.norm_eq_abs] using hM u ⟨hu0.le, (huτ.trans hτθ).le⟩
      exact mul_le_mul (sin_pow_mul_inv_sin_pow_le hθpi hu0.le huτ.le hτθ.le (hu0.trans huτ))
        (hφ_bd.trans (le_max_left _ _)) (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hsinθ.le) _)
  have hL_ae : (fun u : ℝ ↦ ∫ τ in u..θ, K u τ) =ᵐ[volume.restrict (Ioc 0 θ)]
      fun u ↦ steklovWeight n θ u * φ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_restrict_volume (Ioc 0 θ) θ] with
      u hu hne
    rw [steklovWeight_of_mem ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩]
    have hpull : (fun τ : ℝ ↦ K u τ) = fun τ ↦ (Real.sin u ^ (n - 2) * φ u) *
        (Real.sin τ ^ (n - 2))⁻¹ := funext fun _ ↦ by dsimp only [K]; ring
    rw [hpull, intervalIntegral.integral_const_mul]; ring
  have hR_eq : (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, K u τ) =
      fun τ ↦ (Real.sin τ ^ (n - 2))⁻¹ *
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u :=
    funext fun τ ↦ by
      have hpull : (fun u : ℝ ↦ K u τ) = fun u ↦ (Real.sin τ ^ (n - 2))⁻¹ *
          (Real.sin u ^ (n - 2) * φ u) := funext fun _ ↦ by dsimp only [K]; ring
      rw [hpull, intervalIntegral.integral_const_mul]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hθ0.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hθ0.le).mp hL_int).congr hL_ae),
    hR_eq ▸ hR_int, ?_⟩
  rw [intervalIntegral.integral_of_le hθ0.le, ← integral_congr_ae hL_ae,
    ← intervalIntegral.integral_of_le hθ0.le, hswap, hR_eq]

/-- Interval integrability of `steklovWeight n θ` on `[0, π]` for `0 < θ < π`. -/
theorem intervalIntegrable_steklovWeight {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    IntervalIntegrable (steklovWeight n θ) volume 0 Real.pi := by
  have h1 : IntervalIntegrable (steklovWeight n θ) volume 0 θ := by
    simpa only [mul_one] using (steklovWeight_fubini (n := n) hθ0 hθpi continuous_const
      (φ := fun _ ↦ 1)).1
  have h2 : IntervalIntegrable (steklovWeight n θ) volume θ Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθpi.le]
    refine (integrableOn_zero (μ := volume) (s := Ioc θ Real.pi)).congr_fun (fun u hu ↦ ?_)
      measurableSet_Ioc
    exact (steklovWeight_eq_zero_of_not_mem fun h ↦ not_lt.mpr hu.1.le h.2).symm
  exact h1.trans h2

/-- On `0 ≤ θ ≤ π`, `steklovMass n θ` equals the integral of `steklovWeight n θ` on `[0, π]`. -/
theorem steklovMass_eq_integral_pi {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    steklovMass n θ = ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · rw [steklovMass_def, intervalIntegral.integral_same]
    exact ((intervalIntegral.integral_congr fun u _ ↦
      steklovWeight_eq_zero_of_not_mem (by simp)).trans intervalIntegral.integral_zero).symm
  · rcases eq_or_lt_of_le hθpi with rfl | hθlt
    · rfl
    · exact (integral_zero_pi_eq_integral_zero_of_eq_zero_Ioc hθ0 hθpi
        (intervalIntegrable_steklovWeight hθpos hθlt) fun u hu ↦
          steklovWeight_eq_zero_of_not_mem fun h ↦ not_lt.mpr hu.1.le h.2).symm

/-- Monotonicity of `steklovMass n θ` for `0 ≤ θ₁ ≤ θ₂ < π`. -/
theorem steklovMass_mono {n : ℕ} {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h2pi : θ₂ < Real.pi) :
    steklovMass n θ₁ ≤ steklovMass n θ₂ := by
  rcases eq_or_lt_of_le h1 with rfl | h1pos
  · rw [steklovMass_def, intervalIntegral.integral_same]; exact steklovMass_nonneg h12 h2pi.le
  · have h2pos : 0 < θ₂ := h1pos.trans_le h12
    rw [steklovMass_eq_integral_pi h1 (h12.trans h2pi.le),
      steklovMass_eq_integral_pi h2pos.le h2pi.le]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (intervalIntegrable_steklovWeight h1pos (h12.trans_lt h2pi))
      (intervalIntegrable_steklovWeight h2pos h2pi) fun u _ ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) θ₁
    · rw [steklovWeight_of_mem hu, steklovWeight_of_mem ⟨hu.1, hu.2.trans_le h12⟩]
      refine mul_le_mul_of_nonneg_left ?_
        (sin_pow_nonneg_of_Icc hu.1.le ((hu.2.le.trans h12).trans h2pi.le))
      have hi1 := (continuousOn_inv_sin_pow (m := n - 2) hu.1
        (h12.trans_lt h2pi)).intervalIntegrable_of_Icc (μ := volume) hu.2.le
      have hi2 := (continuousOn_inv_sin_pow (m := n - 2) h1pos h2pi).intervalIntegrable_of_Icc
        (μ := volume) h12
      have hnn : 0 ≤ ∫ τ in θ₁..θ₂, (Real.sin τ ^ (n - 2))⁻¹ :=
        intervalIntegral.integral_nonneg h12 fun τ hτ ↦
          inv_nonneg.mpr (sin_pow_nonneg_of_Icc (h1.trans hτ.1) (hτ.2.trans h2pi.le))
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume) hi1 hi2]
    · rw [steklovWeight_eq_zero_of_not_mem hu]; exact steklovWeight_nonneg h2pi.le u

/-- **Key Legendre ODE identity for `steklovWeight`** (`3 ≤ n`, `j : ℕ`, `0 < θ < π`):
`-j(j + n - 2) * ∫ u in 0..π, steklovWeight n θ u * P_j^n(cos u) = P_j^n(cos θ) - 1`. -/
theorem integral_steklovWeight_mul_sphericalLegendrePoly {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        ∫ u in (0 : ℝ)..Real.pi,
          steklovWeight n θ u * (sphericalLegendrePoly n j).eval (Real.cos u) =
      (sphericalLegendrePoly n j).eval (Real.cos θ) - 1 := by
  have hφ_cont : Continuous fun u : ℝ ↦ (sphericalLegendrePoly n j).eval (Real.cos u) :=
    (sphericalLegendrePoly n j).continuous.comp Real.continuous_cos
  rw [integral_zero_pi_eq_integral_zero_of_eq_zero_Ioc hθ0.le hθpi.le
      ((intervalIntegrable_steklovWeight (n := n) hθ0 hθpi).mul_continuousOn
        hφ_cont.continuousOn)
      (fun u hu ↦ by
        rw [steklovWeight_eq_zero_of_not_mem fun h ↦ not_lt.mpr hu.1.le h.2, zero_mul]),
    (steklovWeight_fubini hθ0 hθpi hφ_cont).2.2, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ τ in (0 : ℝ)..θ,
      -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        ((Real.sin τ ^ (n - 2))⁻¹ *
          ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) *
            (sphericalLegendrePoly n j).eval (Real.cos u)) =
      ∫ τ in (0 : ℝ)..θ,
        (Polynomial.derivative (sphericalLegendrePoly n j)).eval (Real.cos τ) *
          (-Real.sin τ) := by
    rw [intervalIntegral.integral_of_le hθ0.le, intervalIntegral.integral_of_le hθ0.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hsin_ne := (sin_pow_pos_of_Ioo (m := n - 2) hτ.1 (hτ.2.trans_lt hθpi)).ne'
    have hpow : Real.sin τ ^ (n - 1) = Real.sin τ ^ (n - 2) * Real.sin τ := by
      rw [← pow_succ]; congr 1; omega
    rw [mul_left_comm, ← sin_pow_mul_deriv_sphericalLegendrePoly_eq_integral hn j τ, hpow]
    field_simp [hsin_ne]
  rw [hcongr]
  have hcont_d : Continuous fun τ : ℝ ↦
      (Polynomial.derivative (sphericalLegendrePoly n j)).eval (Real.cos τ) * (-Real.sin τ) :=
    ((Polynomial.derivative (sphericalLegendrePoly n j)).continuous.comp Real.continuous_cos).mul
      Real.continuous_sin.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ ((sphericalLegendrePoly n j).hasDerivAt (Real.cos τ)).comp τ
      (Real.hasDerivAt_cos τ))
    (hcont_d.intervalIntegrable 0 θ)
  dsimp only [Function.comp_def] at hftc
  rw [hftc, Real.cos_zero, eval_sphericalLegendrePoly_one hn j]

/-- Explicit Legendre integral of `steklovWeight` (`3 ≤ n`, `j : ℕ`, `0 < θ < π`). -/
theorem integral_steklovWeight_mul_sphericalLegendrePoly_eq {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∫ u in (0 : ℝ)..Real.pi,
        steklovWeight n θ u * (sphericalLegendrePoly n j).eval (Real.cos u) =
      if j = 0 then steklovMass n θ
      else (1 - (sphericalLegendrePoly n j).eval (Real.cos θ)) /
        ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) := by
  split_ifs with hj
  · subst hj; simp [steklovMass_eq_integral_pi hθ0.le hθpi.le]
  · have hlam : (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) ≠ 0 := by
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact (eq_div_iff hlam).mpr
      (by linarith [integral_steklovWeight_mul_sphericalLegendrePoly hn j hθ0 hθpi])

/-- Sharp quadratic lower bound `θ ^ 2 / (2 * (n - 1)) ≤ steklovMass n θ` on `(0, π / 2]`. -/
theorem steklovMass_ge {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθhalf : θ ≤ Real.pi / 2) :
    θ ^ 2 / (2 * ((n : ℝ) - 1)) ≤ steklovMass n θ := by
  have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
  obtain ⟨_, hint_rhs, hswap⟩ := steklovWeight_fubini (n := n) hθ0 hθpi continuous_const
    (φ := fun _ ↦ 1)
  simp only [mul_one] at hint_rhs hswap
  rw [steklovMass_def, hswap]
  have hlow : ∫ τ in (0 : ℝ)..θ, τ / ((n : ℝ) - 1) ≤
      ∫ τ in (0 : ℝ)..θ,
        (Real.sin τ ^ (n - 2))⁻¹ * ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) := by
    refine intervalIntegral.integral_mono_ae_restrict hθ0.le
      ((continuous_id.div_const _).intervalIntegrable 0 θ) hint_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_restrict_volume (Icc 0 θ) 0] with
      τ hτ hτne
    have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτne)
    have hsinτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτpos (hτ.2.trans_lt hθpi)
    have hint_ge : (τ / ((n : ℝ) - 1)) * Real.sin τ ^ (n - 2) ≤
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) := by
      have hpow_int : ∫ u in (0 : ℝ)..τ, ((u / τ) * Real.sin τ) ^ (n - 2) =
          (τ / ((n : ℝ) - 1)) * Real.sin τ ^ (n - 2) := by
        have heq : (fun u : ℝ ↦ ((u / τ) * Real.sin τ) ^ (n - 2)) =
            fun u ↦ (Real.sin τ / τ) ^ (n - 2) * u ^ (n - 2) := funext fun u ↦ by
          rw [← mul_pow]; congr 1; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
        have hcast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
        have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [hcast, div_pow, show τ ^ (n - 2 + 1) = τ ^ (n - 2) * τ by rw [pow_succ]]
        field_simp [(pow_pos hτpos _).ne', hn1_ne]
      rw [← hpow_int]
      refine intervalIntegral.integral_mono_on hτpos.le
        ((((continuous_id.div_const τ).mul continuous_const).pow _).intervalIntegrable 0 τ)
        (intervalIntegrable_sin_pow _ 0 τ) fun u hu ↦
          pow_le_pow_left₀ (mul_nonneg (div_nonneg hu.1 hτpos.le) hsinτ.le) ?_ _
      have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hτpos.le, hτ.2.trans hθpi.le⟩ (sub_nonneg.mpr (div_le_one_of_le₀ hu.2 hτpos.le))
        (div_nonneg hu.1 hτpos.le) (by ring)
      simpa [smul_eq_mul, div_mul_cancel₀ u hτpos.ne'] using h
    have heq : τ / ((n : ℝ) - 1) =
        (Real.sin τ ^ (n - 2))⁻¹ * ((τ / ((n : ℝ) - 1)) * Real.sin τ ^ (n - 2)) := by
      field_simp [(pow_pos hsinτ _).ne']
    exact heq ▸ mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr (pow_nonneg hsinτ.le _))
  have hval : ∫ τ in (0 : ℝ)..θ, τ / ((n : ℝ) - 1) = θ ^ 2 / (2 * ((n : ℝ) - 1)) := by
    rw [intervalIntegral.integral_div, integral_id]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
  linarith

/-- Sharp quadratic upper bound `steklovMass n θ ≤ θ ^ 2 / 2` on `(0, π / 2]`. -/
theorem steklovMass_le {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2) :
    steklovMass n θ ≤ θ ^ 2 / 2 := by
  have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
  rw [steklovMass_def]
  have hint_w := (intervalIntegrable_steklovWeight (n := n) hθ0 hθpi).mono_set
    (by rw [uIcc_of_le hθ0.le, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right hθpi.le)
  have hle : ∫ u in (0 : ℝ)..θ, steklovWeight n θ u ≤ ∫ u in (0 : ℝ)..θ, (θ - u) := by
    refine intervalIntegral.integral_mono_ae_restrict hθ0.le hint_w
      ((continuous_const.sub continuous_id).intervalIntegrable 0 θ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_restrict_volume (Icc 0 θ) 0,
      ae_ne_restrict_volume (Icc 0 θ) θ] with u hu hne0 hneθ
    have hu_oo : u ∈ Ioo (0 : ℝ) θ :=
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hne0), lt_of_le_of_ne hu.2 hneθ⟩
    rw [steklovWeight_of_mem hu_oo, ← intervalIntegral.integral_const_mul]
    have hi := ((continuousOn_inv_sin_pow (m := n - 2) hu_oo.1 hθpi).const_mul
      (Real.sin u ^ (n - 2))).intervalIntegrable_of_Icc (μ := volume) hu_oo.2.le
    calc ∫ τ in u..θ, Real.sin u ^ (n - 2) * (Real.sin τ ^ (n - 2))⁻¹
        ≤ ∫ _τ in u..θ, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hu_oo.2.le hi intervalIntegrable_const fun τ hτ ↦ by
            rw [← div_eq_mul_inv,
              div_le_one (sin_pow_pos_of_Ioo (hu_oo.1.trans_le hτ.1) (hτ.2.trans_lt hθpi))]
            exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hθpi.le))
              (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, Real.pi_pos])
                (hτ.2.trans hθhalf) hτ.1) _
      _ = θ - u := by simp
  have hval : ∫ u in (0 : ℝ)..θ, (θ - u) = θ ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ ↦ θ) (g := fun u ↦ u)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 θ),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]; ring
  linarith

/-- Strict positivity `0 < steklovMass n θ` for all `3 ≤ n` and `0 < θ < π`. -/
theorem steklovMass_pos {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < steklovMass n θ := by
  set θ₀ : ℝ := min θ (Real.pi / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min hθ0 Real.pi_div_two_pos
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlow : 0 < θ₀ ^ 2 / (2 * ((n : ℝ) - 1)) := by
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    positivity
  exact hlow.trans_le ((steklovMass_ge hn hθ₀_pos (min_le_right _ _)).trans
    (steklovMass_mono hθ₀_pos.le (min_le_left _ _) hθpi))

/-- Quartic mass comparison: for `3 ≤ n` and `0 < θ ≤ π / 2`,
`|steklovMass n θ - (1 - cos θ) / (n - 1)| ≤ θ ^ 4 / 4`. -/
theorem abs_steklovMass_sub_one_sub_cos_div_le {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2) :
    |steklovMass n θ - (1 - Real.cos θ) / ((n : ℝ) - 1)| ≤ θ ^ 4 / 4 := by
  have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
  have h1 := integral_steklovWeight_mul_sphericalLegendrePoly_eq hn 1 hθ0 hθpi
  simp only [one_ne_zero, ↓reduceIte, sphericalLegendrePoly_one hn, Polynomial.eval_X,
    Nat.cast_one, one_mul] at h1
  have h1' : ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * Real.cos u =
      (1 - Real.cos θ) / ((n : ℝ) - 1) := by convert h1 using 2; ring
  have hint_w := intervalIntegrable_steklovWeight (n := n) hθ0 hθpi
  have hdiff : steklovMass n θ - (1 - Real.cos θ) / ((n : ℝ) - 1) =
      ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (1 - Real.cos u) := by
    rw [steklovMass_eq_integral_pi hθ0.le hθpi.le, ← h1',
      ← intervalIntegral.integral_sub hint_w
        (hint_w.mul_continuousOn Real.continuous_cos.continuousOn)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hdiff, abs_of_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le fun u _ ↦
    mul_nonneg (steklovWeight_nonneg hθpi.le u) (sub_nonneg.mpr (Real.cos_le_one u)))]
  have hle : ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (1 - Real.cos u) ≤
      (θ ^ 2 / 2) * steklovMass n θ := by
    rw [steklovMass_eq_integral_pi hθ0.le hθpi.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hint_w.mul_continuousOn (continuous_const.sub Real.continuous_cos).continuousOn)
      (hint_w.const_mul _) fun u _ ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) θ
    · have hcos_bd : 1 - Real.cos u ≤ u ^ 2 / 2 := by
        have hsin_sq : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
          have := Real.cos_two_mul (u / 2)
          rw [show 2 * (u / 2) = u by ring] at this
          linarith [Real.sin_sq_add_cos_sq (u / 2)]
        have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        linarith
      rw [mul_comm (θ ^ 2 / 2)]
      exact mul_le_mul_of_nonneg_left
        (hcos_bd.trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hu.1.le hu.2.le 2) zero_le_two))
        (steklovWeight_nonneg hθpi.le u)
    · rw [steklovWeight_eq_zero_of_not_mem hu]; simp
  exact (hle.trans
    (mul_le_mul_of_nonneg_left (steklovMass_le hθ0 hθhalf) (by positivity))).trans_eq (by ring)

end SteklovWeight

/-! ### Section 2: Pawelke's $L^p$ spherical Steklov operator $V_\theta$ -/

section SphericalSteklovLp

/-- Pawelke's $L^p$ spherical Steklov averaging operator
$V_\theta f = G(\theta)^{-1} \int_0^\theta w_\theta(u) S_u f\,du$ for `θ ∈ (0, π)`, totalized to
the identity outside `(0, π)` (`3 ≤ n`, `1 ≤ p ≤ ∞`). -/
def sphericalSteklovLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ : ℝ) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  if hθ : 0 < θ ∧ θ < Real.pi then
    (steklovMass n θ)⁻¹ •
      sphericalAngularIntegralLp n p hn (steklovWeight n θ)
        (intervalIntegrable_steklovWeight hθ.1 hθ.2)
  else
    ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n))

/-- Definitional unfolding of `MvPolynomial.sphericalSteklovLp`. -/
theorem sphericalSteklovLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) :
    sphericalSteklovLp n p hn θ =
      if hθ : 0 < θ ∧ θ < Real.pi then
        (steklovMass n θ)⁻¹ •
          sphericalAngularIntegralLp n p hn (steklovWeight n θ)
            (intervalIntegrable_steklovWeight hθ.1 hθ.2)
      else
        ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) := rfl

/-- Explicit expression of `sphericalSteklovLp` for `0 < θ < π`. -/
theorem sphericalSteklovLp_of_mem_Ioo {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    sphericalSteklovLp n p hn θ =
      (steklovMass n θ)⁻¹ •
        sphericalAngularIntegralLp n p hn (steklovWeight n θ)
          (intervalIntegrable_steklovWeight hθ0 hθpi) := by
  simp [sphericalSteklovLp_def, hθ0, hθpi]

/-- At `θ = 0`, `sphericalSteklovLp` is the identity operator. -/
@[simp]
theorem sphericalSteklovLp_zero (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) :
    sphericalSteklovLp n p hn 0 = ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) := by
  simp [sphericalSteklovLp_def]

/-- Contraction bound `‖sphericalSteklovLp n p hn θ‖ ≤ 1` for all `θ : ℝ`. -/
theorem opNorm_sphericalSteklovLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) :
    ‖sphericalSteklovLp n p hn θ‖ ≤ 1 := by
  by_cases hθ : 0 < θ ∧ θ < Real.pi
  · rw [sphericalSteklovLp_of_mem_Ioo hn hθ.1 hθ.2, norm_smul, Real.norm_eq_abs]
    have hGpos : 0 < steklovMass n θ := steklovMass_pos hn hθ.1 hθ.2
    rw [abs_of_pos (inv_pos.mpr hGpos)]
    have habs : ∫ u in (0 : ℝ)..Real.pi, |steklovWeight n θ u| = steklovMass n θ := by
      rw [steklovMass_eq_integral_pi hθ.1.le hθ.2.le]
      exact intervalIntegral.integral_congr fun u _ ↦
        abs_of_nonneg (steklovWeight_nonneg hθ.2.le u)
    exact (mul_le_mul_of_nonneg_left (opNorm_sphericalAngularIntegralLp_le hn _)
      (inv_nonneg.mpr hGpos.le)).trans_eq (by rw [habs, inv_mul_cancel₀ hGpos.ne'])
  · simp only [sphericalSteklovLp_def, hθ, ↓reduceDIte]; exact ContinuousLinearMap.norm_id_le

/-- Contraction bound `‖sphericalSteklovLp n p hn θ f‖ ≤ ‖f‖`. -/
theorem norm_sphericalSteklovLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    ‖sphericalSteklovLp n p hn θ f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_sphericalSteklovLp_le hn θ))

/-- Harmonic eigenvalue formula for `sphericalSteklovLp` (`0 < θ < π`). -/
theorem zonalProjectionLp_sphericalSteklovLp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphericalSteklovLp n p hn θ f) =
      ((steklovMass n θ)⁻¹ *
        ∫ u in (0 : ℝ)..Real.pi,
          steklovWeight n θ u * (sphericalLegendrePoly n j).eval (Real.cos u)) •
        zonalProjectionLp n p hn j f := by
  rw [sphericalSteklovLp_of_mem_Ioo hn hθ0 hθpi, smul_apply, map_smul,
    zonalProjectionLp_sphericalAngularIntegralLp, smul_smul]

private lemma zonalProjectionLp_sphericalSteklovLp_pow {n j : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (((sphericalSteklovLp n p hn θ) ^ r) f) =
      ((steklovMass n θ)⁻¹ *
        ∫ u in (0 : ℝ)..Real.pi,
          steklovWeight n θ u * (sphericalLegendrePoly n j).eval (Real.cos u)) ^ r •
        zonalProjectionLp n p hn j f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      zonalProjectionLp_sphericalSteklovLp hn hθ0 hθpi, ih, smul_smul, pow_succ']

/-- Commutativity of `sphericalSteklovLp` with `sphericalTranslationLp`. -/
theorem commute_sphericalSteklovLp_sphericalTranslationLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (θ₁ θ₂ : ℝ) :
    Commute (sphericalSteklovLp n p hn θ₁) (sphericalTranslationLp n p hn θ₂) := by
  by_cases hθ : 0 < θ₁ ∧ θ₁ < Real.pi
  · rw [sphericalSteklovLp_of_mem_Ioo hn hθ.1 hθ.2]
    exact (commute_sphericalAngularIntegralLp_sphericalTranslationLp hn _ θ₂).smul_left _
  · simp only [sphericalSteklovLp_def, hθ, ↓reduceDIte, ← ContinuousLinearMap.one_def]
    exact Commute.one_left _

/-- Mutual commutativity of `sphericalSteklovLp` operators. -/
theorem commute_sphericalSteklovLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (θ₁ θ₂ : ℝ) :
    Commute (sphericalSteklovLp n p hn θ₁) (sphericalSteklovLp n p hn θ₂) := by
  by_cases h1 : 0 < θ₁ ∧ θ₁ < Real.pi
  · by_cases h2 : 0 < θ₂ ∧ θ₂ < Real.pi
    · rw [sphericalSteklovLp_of_mem_Ioo hn h1.1 h1.2,
        sphericalSteklovLp_of_mem_Ioo hn h2.1 h2.2]
      exact ((commute_sphericalAngularIntegralLp hn _ _).smul_left _).smul_right _
    · simp only [sphericalSteklovLp_def, h2, ↓reduceDIte, ← ContinuousLinearMap.one_def]
      exact Commute.one_right _
  · simp only [sphericalSteklovLp_def, h1, ↓reduceDIte, ← ContinuousLinearMap.one_def]
    exact Commute.one_left _

/-- Commutativity of `sphericalSteklovLp` with `sphericalDiffOp`. -/
theorem commute_sphericalSteklovLp_sphericalDiffOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (θ₁ : ℝ) (r : ℕ) (θ₂ : ℝ) :
    Commute (sphericalSteklovLp n p hn θ₁) (sphericalDiffOp n p hn r θ₂) := by
  rw [sphericalDiffOp_def, ← ContinuousLinearMap.one_def]
  exact ((commute_sphericalSteklovLp_sphericalTranslationLp hn θ₁ θ₂).sub_right
    (Commute.one_right _)).pow_right r

/-- **Iterated fundamental identity**: for `0 < θ < π`, `r : ℕ`, and
`HasWeakSphereLaplaceBeltrami n p hn r g h`, `Δ_θ^r g = G(θ)^r • (V_θ^r h)`. -/
theorem sphericalDiffOp_eq_steklovMass_pow_smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) {r : ℕ}
    {g h : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn r g h) :
    sphericalDiffOp n p hn r θ g =
      (steklovMass n θ ^ r) • ((sphericalSteklovLp n p hn θ) ^ r) h := by
  have hGne : steklovMass n θ ≠ 0 := (steklovMass_pos hn hθ0 hθpi).ne'
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, map_smul, zonalProjectionLp_sphericalDiffOp,
    zonalProjectionLp_sphericalSteklovLp_pow hn hθ0 hθpi, hgh j, smul_smul, smul_smul]
  have hcoef : steklovMass n θ ^ r *
      ((steklovMass n θ)⁻¹ *
        ∫ u in (0 : ℝ)..Real.pi,
          steklovWeight n θ u * (sphericalLegendrePoly n j).eval (Real.cos u)) ^ r *
      (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2))) ^ r =
      ((sphericalLegendrePoly n j).eval (Real.cos θ) - 1) ^ r := by
    rw [← mul_pow, ← mul_pow]; congr 1
    rw [mul_inv_cancel_left₀ hGne, mul_comm,
      integral_steklovWeight_mul_sphericalLegendrePoly hn j hθ0 hθpi]
  rw [hcoef, sub_self]

/-- **Exact fundamental identity**: for `0 < θ < π` and
`HasWeakSphereLaplaceBeltrami n p hn 1 g h`, `S_θ g - g = G(θ) • V_θ h`. -/
theorem sphericalTranslationLp_sub_self_eq_steklovMass_smul {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {g h : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    sphericalTranslationLp n p hn θ g - g =
      (steklovMass n θ) • sphericalSteklovLp n p hn θ h := by
  simpa only [pow_one, sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply] using
    sphericalDiffOp_eq_steklovMass_pow_smul hθ0 hθpi hgh

/-- **Iterated smoothing property**: for `0 < θ < π`, `r : ℕ`, and any `f : Lp ℝ p (σₛ n)`,
`(V_θ ^ r) f` lies in $W_p^{2r}(\mathbb{S}^{n-1})$ with weak $r$-th Laplace–Beltrami image
`((steklovMass n θ)⁻¹ ^ r) • sphericalDiffOp n p hn r θ f`. -/
theorem hasWeakSphereLaplaceBeltrami_sphericalSteklovLp_pow {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (r : ℕ)
    (f : Lp ℝ p (σₛ n)) :
    HasWeakSphereLaplaceBeltrami n p hn r (((sphericalSteklovLp n p hn θ) ^ r) f)
      (((steklovMass n θ)⁻¹ ^ r) • sphericalDiffOp n p hn r θ f) := by
  intro j
  rw [map_smul, zonalProjectionLp_sphericalDiffOp,
    zonalProjectionLp_sphericalSteklovLp_pow hn hθ0 hθpi, smul_smul, smul_smul]
  congr 1; rw [← mul_pow, ← mul_pow]; congr 1
  rw [← mul_assoc, mul_comm (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2))), mul_assoc,
    integral_steklovWeight_mul_sphericalLegendrePoly hn j hθ0 hθpi]

/-- **Exact single-step smoothing property**: for `0 < θ < π` and any `f : Lp ℝ p (σₛ n)`,
`V_θ f` lies in $W_p^2(\mathbb{S}^{n-1})$ with weak Laplace–Beltrami image
`G(θ)⁻¹ • (S_θ f - f)`. -/
theorem hasWeakSphereLaplaceBeltrami_sphericalSteklovLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (f : Lp ℝ p (σₛ n)) :
    HasWeakSphereLaplaceBeltrami n p hn 1 (sphericalSteklovLp n p hn θ f)
      ((steklovMass n θ)⁻¹ • (sphericalTranslationLp n p hn θ f - f)) := by
  simpa only [pow_one, sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply] using
    hasWeakSphereLaplaceBeltrami_sphericalSteklovLp_pow hn hθ0 hθpi 1 f

private lemma eLpNorm_angularIntegral_sub_le {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 Real.pi) {g : (𝕊 n) → ℝ}
    (hg_sm : StronglyMeasurable g) {C : ℝ}
    (hu_eLp : ∀ᵐ u : ℝ ∂(volume.restrict (Ioc (0 : ℝ) Real.pi)),
      w u = 0 ∨ eLpNorm (fun x : 𝕊 n ↦ sphericalTranslationFun n u g x - g x) p (σₛ n) ≤
        ENNReal.ofReal C) :
    eLpNorm (fun x : 𝕊 n ↦ ∫ u in (0 : ℝ)..Real.pi,
        w u * (sphericalTranslationFun n u g x - g x)) p (σₛ n) ≤
      (∫⁻ u : ℝ, ‖w u‖ₑ ∂volume.restrict (Ioc (0 : ℝ) Real.pi)) * ENNReal.ofReal C := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let w' : ℝ → ℝ := hw.1.aestronglyMeasurable.mk w
  have hw' : w =ᵐ[ν] w' := hw.1.aestronglyMeasurable.ae_eq_mk
  have hw'_sm : StronglyMeasurable w' := hw.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hdiff_sm : StronglyMeasurable
      fun q : (𝕊 n) × ℝ ↦ sphericalTranslationFun n q.2 g q.1 - g q.1 :=
    ((stronglyMeasurable_sphericalTranslationFun_uncurry (by omega) hg_sm).comp_measurable
      measurable_swap).sub (hg_sm.comp_measurable measurable_fst)
  have hsm_int : StronglyMeasurable fun x : 𝕊 n ↦
      ∫ u in (0 : ℝ)..Real.pi, w u * (sphericalTranslationFun n u g x - g x) := by
    have heq : (fun x : 𝕊 n ↦ ∫ u in (0 : ℝ)..Real.pi,
          w u * (sphericalTranslationFun n u g x - g x)) =
        fun x : 𝕊 n ↦ ∫ u : ℝ, w' u * (sphericalTranslationFun n u g x - g x) ∂ν :=
      funext fun x ↦ by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le]
        exact integral_congr_ae (hw'.mono fun u hu ↦ by dsimp only; rw [hu])
    rw [heq]; exact ((hw'_sm.comp_measurable measurable_snd).mul hdiff_sm).integral_prod_right'
  by_cases hpinf : p = ∞
  · subst hpinf
    rw [eLpNorm_exponent_top hsm_int.aestronglyMeasurable, eLpNormEssSup]
    let E : Set ((𝕊 n) × ℝ) :=
      {q | ENNReal.ofReal C < ‖sphericalTranslationFun n q.2 g q.1 - g q.1‖ₑ ∧ w' q.2 ≠ 0}
    have hEm : MeasurableSet E :=
      (measurableSet_lt measurable_const hdiff_sm.eNorm).inter
        ((hw'_sm.comp_measurable measurable_snd).measurable (measurableSet_singleton 0).compl)
    have hE0 : ((σₛ n).prod ν) E = 0 := by
      rw [Measure.prod_apply_symm hEm]
      have hu0 : ∀ᵐ u : ℝ ∂ν, (σₛ n) ((fun x : 𝕊 n ↦ (x, u)) ⁻¹' E) = 0 := by
        filter_upwards [hu_eLp, hw'] with u hu hwu
        rcases hu with hw0 | hle
        · have hzero : (fun x : 𝕊 n ↦ (x, u)) ⁻¹' E = ∅ := by ext x; simp [E, ← hwu, hw0]
          rw [hzero, measure_empty]
        · have hdu := (aestronglyMeasurable_sphericalTranslationFun (by omega) u
            hg_sm.aestronglyMeasurable).sub hg_sm.aestronglyMeasurable
          rw [show (fun x : 𝕊 n ↦ sphericalTranslationFun n u g x - g x) =
            sphericalTranslationFun n u g - g from rfl, eLpNorm_exponent_top hdu,
            eLpNormEssSup] at hle
          have hnot_x : ∀ᵐ x ∂(σₛ n), (x, u) ∉ E :=
            (ae_le_essSup (f := fun x : 𝕊 n ↦ ‖sphericalTranslationFun n u g x - g x‖ₑ)).mono
              fun x hx hmem ↦ (not_lt.mpr (hx.trans hle)) hmem.1
          exact measure_mono_null (fun x (hx : (x, u) ∈ E) ↦ Classical.not_not.mpr hx)
            (ae_iff.mp hnot_x)
      rw [lintegral_congr_ae hu0, lintegral_zero]
    have hae_E : ∀ᵐ x ∂(σₛ n), ∀ᵐ u : ℝ ∂ν, w u = 0 ∨
        ‖sphericalTranslationFun n u g x - g x‖ₑ ≤ ENNReal.ofReal C := by
      refine (Measure.ae_ae_of_ae_prod (ae_iff.mpr
        (measure_mono_null (fun q hq ↦ Classical.not_not.mp hq) hE0))).mono fun x hx ↦ ?_
      filter_upwards [hx, hw'] with u hxu hwu
      exact (eq_or_ne (w u) 0).imp_right fun hne ↦
        not_lt.mp fun hlt ↦ hxu ⟨hlt, by rwa [← hwu]⟩
    refine essSup_le_of_ae_le _ (hae_E.mono fun x hx ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    calc ‖∫ u : ℝ, w u * (sphericalTranslationFun n u g x - g x) ∂ν‖ₑ
        ≤ ∫⁻ u : ℝ, ‖w u * (sphericalTranslationFun n u g x - g x)‖ₑ ∂ν :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u : ℝ, ‖w u‖ₑ * ENNReal.ofReal C ∂ν :=
          lintegral_mono_ae (hx.mono fun u hu ↦ by
            rw [eNorm_mul]; rcases hu with hw0 | hbd
            · simp [hw0]
            · exact mul_le_mul_of_nonneg_left hbd zero_le)
      _ = (∫⁻ u : ℝ, ‖w u‖ₑ ∂ν) * ENNReal.ofReal C :=
          lintegral_mul_const'' _ hw.1.aestronglyMeasurable.eNorm
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hsm_int.aestronglyMeasurable]
    have hpr_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpinf hp
    have hpr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr_ge
    let F : (𝕊 n) → ℝ → ℝ≥0∞ :=
      fun x u ↦ ‖w u‖ₑ * ‖sphericalTranslationFun n u g x - g x‖ₑ
    have hF_ae : AEMeasurable (Function.uncurry F) ((σₛ n).prod ν) :=
      ((hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul hdiff_sm.aestronglyMeasurable).eNorm.congr
          (ae_of_all _ fun q ↦ by simp [F, Function.uncurry, eNorm_mul])
    have hpt : ∀ x : 𝕊 n,
        ‖∫ u in (0 : ℝ)..Real.pi, w u * (sphericalTranslationFun n u g x - g x)‖ₑ ^ p.toReal ≤
          (∫⁻ u : ℝ, F x u ∂ν) ^ p.toReal := fun x ↦ by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono fun u ↦ by simp [F, eNorm_mul])) hpr_pos.le
    have hL : ∀ᵐ u : ℝ ∂ν, (∫⁻ x : 𝕊 n, F x u ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) ≤
        ‖w u‖ₑ * ENNReal.ofReal C := hu_eLp.mono fun u hu ↦ by
      rcases hu with hw0 | hle
      · simp [F, hw0, ENNReal.zero_rpow_of_pos hpr_pos, hpr_pos]
      · have hdu := (aestronglyMeasurable_sphericalTranslationFun (by omega) u
          hg_sm.aestronglyMeasurable).sub hg_sm.aestronglyMeasurable
        have hcongr : ∫⁻ x : 𝕊 n, F x u ^ p.toReal ∂(σₛ n) =
            ‖w u‖ₑ ^ p.toReal *
              ∫⁻ x : 𝕊 n, ‖sphericalTranslationFun n u g x - g x‖ₑ ^ p.toReal ∂(σₛ n) := by
          simp_rw [F, ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
          exact lintegral_const_mul'' _ (hdu.eNorm.pow_const p.toReal)
        rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
        rw [show (fun x : 𝕊 n ↦ sphericalTranslationFun n u g x - g x) =
          sphericalTranslationFun n u g - g from rfl,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpinf hdu] at hle
        exact mul_le_mul_of_nonneg_left hle zero_le
    calc (∫⁻ x : 𝕊 n,
            ‖∫ u in (0 : ℝ)..Real.pi,
              w u * (sphericalTranslationFun n u g x - g x)‖ₑ ^ p.toReal ∂(σₛ n)) ^
            (1 / p.toReal)
        ≤ (∫⁻ x : 𝕊 n, (∫⁻ u : ℝ, F x u ∂ν) ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ ≤ ∫⁻ u : ℝ, (∫⁻ x : 𝕊 n, F x u ^ p.toReal ∂(σₛ n)) ^ (1 / p.toReal) ∂ν :=
          TauCeti.lintegral_Lp_lintegral_le hF_ae hpr_ge
      _ ≤ ∫⁻ u : ℝ, ‖w u‖ₑ * ENNReal.ofReal C ∂ν := lintegral_mono_ae hL
      _ = (∫⁻ u : ℝ, ‖w u‖ₑ ∂ν) * ENNReal.ofReal C :=
          lintegral_mul_const'' _ hw.1.aestronglyMeasurable.eNorm

private lemma sphericalSteklovLp_sub_self_coeFn {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (f : Lp ℝ p (σₛ n)) :
    ((sphericalSteklovLp n p hn θ f - f : Lp ℝ p (σₛ n)) : (𝕊 n) → ℝ) =ᵐ[σₛ n]
      (steklovMass n θ)⁻¹ • fun x : 𝕊 n ↦ ∫ u in (0 : ℝ)..Real.pi,
        steklovWeight n θ u *
          (sphericalTranslationFun n u ((Lp.aestronglyMeasurable f).mk f) x -
            ((Lp.aestronglyMeasurable f).mk f) x) := by
  have hn1 : 1 ≤ n := by omega
  have hGpos : 0 < steklovMass n θ := steklovMass_pos hn hθ0 hθpi
  have hw_int := intervalIntegrable_steklovWeight (n := n) hθ0 hθpi
  let ν : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
  let g : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfg : (f : (𝕊 n) → ℝ) =ᵐ[σₛ n] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_int : Integrable g (σₛ n) := (integrable_toSphere_of_lp f).congr hfg
  have hw_ν : Integrable (steklovWeight n θ) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hw_int
  have hprod_S : Integrable (fun q : (𝕊 n) × ℝ ↦
      steklovWeight n θ q.2 * sphericalTranslationFun n q.2 g q.1) ((σₛ n).prod ν) := by
    have hsm : AEStronglyMeasurable (fun q : (𝕊 n) × ℝ ↦
        steklovWeight n θ q.2 * sphericalTranslationFun n q.2 g q.1) ((σₛ n).prod ν) :=
      (hw_ν.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((stronglyMeasurable_sphericalTranslationFun_uncurry hn1 hg_sm).comp_measurable
          measurable_swap).aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
    have hL1 : ∀ u : ℝ, ∫⁻ x : 𝕊 n, ‖steklovWeight n θ u * sphericalTranslationFun n u g x‖ₑ
          ∂(σₛ n) ≤ ‖steklovWeight n θ u‖ₑ * ∫⁻ y : 𝕊 n, ‖g y‖ₑ ∂(σₛ n) := fun u ↦ by
      simp_rw [eNorm_mul]
      have hSu := aestronglyMeasurable_sphericalTranslationFun (by omega) u
        hg_sm.aestronglyMeasurable
      rw [lintegral_const_mul'' _ hSu.eNorm]
      have hcon := eLpNorm_sphericalTranslationFun_le (by omega : 2 ≤ n) (p := 1) le_rfl u
        hg_sm.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hSu,
        eLpNorm_one_eq_lintegral_eNorm hg_sm.aestronglyMeasurable] at hcon
      exact mul_le_mul_of_nonneg_left hcon zero_le
    exact ((lintegral_mono hL1).trans_eq
      (lintegral_mul_const'' _ hw_ν.aestronglyMeasurable.eNorm)).trans_lt
        (ENNReal.mul_lt_top hw_ν.2 hg_int.2)
  have hprod_ae : ∀ᵐ x ∂(σₛ n), ∀ᵐ u : ℝ ∂ν,
      sphericalTranslationFun n u (f : (𝕊 n) → ℝ) x = sphericalTranslationFun n u g x := by
    have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
    obtain ⟨A, hA_sub, hA_m, hA_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
    let slice : ℝ → (𝕊 n) → ℝ≥0∞ := fun u x ↦
      ∫⁻ ξ : 𝕊 (n - 1), A.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 u x ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1))
    have hm_slice : Measurable (Function.uncurry slice) :=
      ((measurable_const.indicator hA_m).comp
        (measurable_geodesicPoint_uncurry hn1)).lintegral_prod_right'
    have hu_zero : ∀ u : ℝ, ∫⁻ x : 𝕊 n, slice u x ∂(σₛ n) = 0 := fun u ↦ by
      have hm_u : Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦
          A.indicator (1 : (𝕊 n) → ℝ≥0∞) (geodesicPoint hn1 u p.1 p.2) :=
        (measurable_const.indicator hA_m).comp (measurable_geodesicPoint_fixed_theta hn1 u)
      have hmap := lintegral_map (μ := (σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1))))
        (f := A.indicator (1 : (𝕊 n) → ℝ≥0∞)) (measurable_const.indicator hA_m)
        (measurable_geodesicPoint_fixed_theta hn1 u)
      rw [map_geodesicPoint_eq_toSphere (by omega) u, lintegral_indicator_one hA_m, hA_zero] at hmap
      rw [← lintegral_prod _ hm_u.aemeasurable, ← hmap]
    have hswap0 : ∫⁻ x : 𝕊 n, ∫⁻ u : ℝ, slice u x ∂ν ∂(σₛ n) = 0 := by
      rw [← lintegral_lintegral_swap hm_slice.aemeasurable]; simp [hu_zero]
    filter_upwards [(lintegral_eq_zero_iff
      (hm_slice.comp measurable_swap).lintegral_prod_right').mp hswap0] with x hx
    filter_upwards [(lintegral_eq_zero_iff
      (hm_slice.comp (measurable_id.prodMk measurable_const))).mp hx] with u hu
    have hξ_ae := (lintegral_eq_zero_iff ((measurable_const.indicator hA_m).comp
      (continuous_geodesicPoint_right hn1 u x).measurable)).mp hu
    rw [sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
    exact integral_congr_ae (hξ_ae.mono fun ξ hξ ↦ by
      by_contra hne; simp [Set.indicator_of_mem (hA_sub hne)] at hξ)
  rw [sphericalSteklovLp_of_mem_Ioo hn hθ0 hθpi, smul_apply]
  filter_upwards [Lp.coeFn_sub
      ((steklovMass n θ)⁻¹ • sphericalAngularIntegralLp n p hn (steklovWeight n θ) hw_int f) f,
    Lp.coeFn_smul (steklovMass n θ)⁻¹
      (sphericalAngularIntegralLp n p hn (steklovWeight n θ) hw_int f),
    sphericalAngularIntegralLp_coeFn hn hw_int f, hprod_ae, hfg,
    hprod_S.prod_right_ae] with x hsub hsmul hang hSu hxfg hx_int
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul ⊢
  rw [hsub, hsmul, hang, sphericalAngularIntegralFun_def, hxfg]
  have h1 : IntervalIntegrable
      (fun u : ℝ ↦ steklovWeight n θ u * sphericalTranslationFun n u g x) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hx_int
  have hcongr : ∫ u in (0 : ℝ)..Real.pi,
      steklovWeight n θ u * sphericalTranslationFun n u (f : (𝕊 n) → ℝ) x =
      ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * sphericalTranslationFun n u g x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (hSu.mono fun u hu ↦ by dsimp only; rw [hu])
  have hsub_int : ∫ u in (0 : ℝ)..Real.pi,
      steklovWeight n θ u * (sphericalTranslationFun n u g x - g x) =
      (∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * sphericalTranslationFun n u g x) -
        steklovMass n θ * g x := by
    rw [steklovMass_eq_integral_pi hθ0.le hθpi.le, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub h1 (hw_int.mul_const (g x))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, hsub_int]; field_simp [hGpos.ne']

/-- **Approximation bound for `sphericalSteklovLp`** (`3 ≤ n`, `1 ≤ p ≤ ∞`, `0 < θ < π`):
`‖V_θ f - f‖_p ≤ ω^2(f, θ)_p`. -/
theorem norm_sphericalSteklovLp_sub_self_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (f : Lp ℝ p (σₛ n)) :
    ‖sphericalSteklovLp n p hn θ f - f‖ ≤ sphericalModulusOfSmoothness n p hn 1 f θ := by
  have hn1 : 1 ≤ n := by omega
  have hGpos : 0 < steklovMass n θ := steklovMass_pos hn hθ0 hθpi
  have hw_int := intervalIntegrable_steklovWeight (n := n) hθ0 hθpi
  let ν : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
  let g : (𝕊 n) → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfg : (f : (𝕊 n) → ℝ) =ᵐ[σₛ n] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hw_ν : Integrable (steklovWeight n θ) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hw_int
  let avgDiff : (𝕊 n) → ℝ := fun x ↦ ∫ u in (0 : ℝ)..Real.pi,
    steklovWeight n θ u * (sphericalTranslationFun n u g x - g x)
  have hu_eLp : ∀ᵐ u : ℝ ∂ν, steklovWeight n θ u = 0 ∨
      eLpNorm (fun x : 𝕊 n ↦ sphericalTranslationFun n u g x - g x) p (σₛ n) ≤
        ENNReal.ofReal (sphericalModulusOfSmoothness n p hn 1 f θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases huθ : u ≤ θ
    · right
      have hqmp : QuasiMeasurePreserving (fun q : (𝕊 n) × (𝕊 (n - 1)) ↦
          geodesicPoint hn1 u q.1 q.2) ((σₛ n).prod (uniformSphereMeasure (𝔼 (n - 1)))) (σₛ n) :=
        ⟨(measurable_geodesicPoint_fixed_theta hn1 u).aemeasurable,
          by rw [map_geodesicPoint_eq_toSphere (by omega) u]⟩
      have hSg_ae : (fun x : 𝕊 n ↦ sphericalTranslationFun n u g x - g x) =ᵐ[σₛ n]
          (sphericalDiffOp n p hn 1 u f : (𝕊 n) → ℝ) := by
        rw [sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply]
        filter_upwards [Measure.ae_ae_of_ae_prod (hqmp.ae hfg),
          sphericalTranslationLp_coeFn hn u f, Lp.coeFn_sub (sphericalTranslationLp n p hn u f) f,
          hfg] with x hξ hS hsub hxfg
        simp only [Pi.sub_apply] at hsub
        rw [hsub, hS, hxfg, sphericalTranslationFun_def hn1, sphericalTranslationFun_def hn1]
        congr 1; exact integral_congr_ae (hξ.mono fun _ h ↦ h.symm)
      rw [eLpNorm_congr_ae hSg_ae,
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (sphericalDiffOp n p hn 1 u f)).ne,
        ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (le_sphericalModulusOfSmoothness hn 1 f ⟨hu.1, huθ⟩)
    · exact Or.inl (steklovWeight_eq_zero_of_not_mem fun h ↦ not_lt.mpr h.2.le (not_le.mp huθ))
  have hinner : eLpNorm avgDiff p (σₛ n) ≤ ENNReal.ofReal (steklovMass n θ) *
      ENNReal.ofReal (sphericalModulusOfSmoothness n p hn 1 f θ) := by
    have hw_lint : ∫⁻ u : ℝ, ‖steklovWeight n θ u‖ₑ ∂ν = ENNReal.ofReal (steklovMass n θ) := by
      rw [steklovMass_eq_integral_pi hθ0.le hθpi.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        ofReal_integral_eq_lintegral_ofReal hw_ν
          (ae_of_all _ fun u ↦ steklovWeight_nonneg hθpi.le u)]
      exact lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (steklovWeight_nonneg hθpi.le u)
    rw [← hw_lint]; exact eLpNorm_angularIntegral_sub_le hn Fact.out hw_int hg_sm hu_eLp
  have hsc : eLpNorm ((steklovMass n θ)⁻¹ • avgDiff) p (σₛ n) ≤
      ENNReal.ofReal (sphericalModulusOfSmoothness n p hn 1 f θ) := by
    refine (eLpNorm_const_smul_le (c := (steklovMass n θ)⁻¹) (f := avgDiff) (p := p)
      (μ := σₛ n)).trans ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hGpos.le)]
    exact (mul_le_mul_of_nonneg_left hinner zero_le).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hGpos.le),
        inv_mul_cancel₀ hGpos.ne', ENNReal.ofReal_one, one_mul])
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eLpNorm_congr_ae (sphericalSteklovLp_sub_self_coeFn hn hθ0 hθpi f)).le.trans hsc)).trans_eq
    (ENNReal.toReal_ofReal (sphericalModulusOfSmoothness_nonneg hn 1 f θ))

private lemma tendsto_steklovWeight_average_at_zero {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ}
    (hφ : Continuous φ) :
    Tendsto (fun θ ↦ (steklovMass n θ)⁻¹ * ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * φ u)
      (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (x := (0 : ℝ))) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδpos Real.pi_div_two_pos)] with θ hθ
  have hθ0 : 0 < θ := hθ.1
  have hθpi : θ < Real.pi := (hθ.2.trans_le (min_le_right _ _)).trans (half_lt_self Real.pi_pos)
  have hGpos : 0 < steklovMass n θ := steklovMass_pos hn hθ0 hθpi
  have hw_int := intervalIntegrable_steklovWeight (n := n) hθ0 hθpi
  have hdiff :
      (steklovMass n θ)⁻¹ * (∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * φ u) - φ 0 =
      (steklovMass n θ)⁻¹ * ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (φ u - φ 0) := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (hw_int.mul_continuousOn hφ.continuousOn) (hw_int.mul_const (φ 0))
    have hmul : ∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (φ u - φ 0) =
        (∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * φ u) - steklovMass n θ * φ 0 := by
      rw [steklovMass_eq_integral_pi hθ0.le hθpi.le, ← intervalIntegral.integral_mul_const, ← hsub]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul]; field_simp [hGpos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hGpos)]
  have hbd : |∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (φ u - φ 0)| ≤
      (ε / 2) * steklovMass n θ := by
    calc |∫ u in (0 : ℝ)..Real.pi, steklovWeight n θ u * (φ u - φ 0)|
        ≤ ∫ u in (0 : ℝ)..Real.pi, |steklovWeight n θ u * (φ u - φ 0)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ u in (0 : ℝ)..Real.pi, (ε / 2) * steklovWeight n θ u := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le
            ((hw_int.mul_continuousOn (hφ.sub continuous_const).continuousOn).abs)
            (hw_int.const_mul (ε / 2)) fun u _ ↦ ?_
          by_cases hu : u ∈ Ioo (0 : ℝ) θ
          · rw [abs_mul, abs_of_nonneg (steklovWeight_nonneg hθpi.le u), mul_comm (ε / 2)]
            refine mul_le_mul_of_nonneg_left ?_ (steklovWeight_nonneg hθpi.le u)
            have hfu := hδ (by
              rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
              exact hu.2.trans (hθ.2.trans_le (min_le_left _ _)))
            rw [Real.dist_eq] at hfu; exact hfu.le
          · rw [steklovWeight_eq_zero_of_not_mem hu]; simp
      _ = (ε / 2) * steklovMass n θ := by
          rw [intervalIntegral.integral_const_mul, ← steklovMass_eq_integral_pi hθ0.le hθpi.le]
  exact ((mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hGpos.le)).trans_eq
    (by field_simp [hGpos.ne'])).trans_lt (half_lt_self hε)

/-- **Pointwise convergence for continuous functions** (`3 ≤ n`): as `θ → 0⁺`,
`G(θ)⁻¹ * ∫_0^π w_θ(u) S_u f(x) du → f(x)` for every `f : C(𝕊 n, ℝ)` and `x : 𝕊 n`. -/
theorem tendsto_sphericalSteklovFun_at_zero {n : ℕ} (hn : 3 ≤ n) (f : C(𝕊 n, ℝ)) (x : 𝕊 n) :
    Tendsto
      (fun θ ↦ (steklovMass n θ)⁻¹ * sphericalAngularIntegralFun n (steklovWeight n θ) f x)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  have hcont : Continuous ((fun p : ℝ × (𝕊 n) ↦ sphericalTranslationFun n p.1 (⇑f) p.2) ∘
      fun u : ℝ ↦ (u, x)) :=
    (continuous_sphericalTranslationFun_uncurry (by omega) f.continuous).comp
      (continuous_prodMk.mpr ⟨continuous_id, continuous_const⟩)
  have h := tendsto_steklovWeight_average_at_zero hn hcont
  dsimp only [Function.comp_def] at h
  rw [sphericalTranslationFun_zero (by omega) (⇑f) x] at h
  simpa only [sphericalAngularIntegralFun_def] using h

end SphericalSteklovLp

end

end MvPolynomial
