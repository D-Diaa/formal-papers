module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Probability.LogSobolev.BakryEmery
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Boltzmann–Gibbs Measures, Moments, Mollification, and Fisher Information

This module provides the foundational measure-theoretic and analytic infrastructure for
strongly log-concave Boltzmann–Gibbs measures
`MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U` on
`EuclideanSpace ℝ (Fin d)`:

1. **Gibbs measure normalization and polynomial moments**: proves probability normalization
   (`PaperLib.ProbabilityTheory.isProbabilityMeasure_gibbsMeasure`), polynomial-exponential
   integrability (`PaperLib.ProbabilityTheory.integrable_norm_pow_mul_exp_neg`), and finiteness of
   all Wasserstein moments (`PaperLib.ProbabilityTheory.hasFiniteMoment_gibbsMeasure`) when `U` is
   `μ`-strongly convex on `univ` (`0 < μ`).
2. **Coordinate integration by parts and smooth Fisher information**: establishes coordinatewise
   integration by parts on `EuclideanSpace ℝ (Fin d)`
   (`PaperLib.ProbabilityTheory.integral_mul_lineDeriv_eq_neg`) and the smooth Fisher information
   identity and upper bound `∫ x, ‖gradient U x‖ ^ 2 ∂(gibbsMeasure volume 1 U) ≤ L * d`.
3. **Smooth bump mollification and general Fisher information**: constructs smooth bump
   mollifications `PaperLib.ProbabilityTheory.mollifyPotential` preserving `μ`-strong convexity and
   `L`-Lipschitz gradient with uniform exponential-quadratic tail control, and lifts the
   stationary Fisher information bound
   `∫ x, ‖gradient U x‖ ^ 2 ∂(gibbsMeasure volume 1 U) ≤ L * d` to arbitrary differentiable
   `μ`-strongly convex potentials with `L`-Lipschitz gradient.

## Main definitions

* `PaperLib.ProbabilityTheory.mollifyBump`, `PaperLib.ProbabilityTheory.mollifyPotential`.

## Main results

* `PaperLib.ProbabilityTheory.isProbabilityMeasure_gibbsMeasure`,
  `PaperLib.ProbabilityTheory.integrable_norm_rpow_mul_exp_neg`,
  `PaperLib.ProbabilityTheory.integrable_norm_pow_mul_exp_neg`,
  `PaperLib.ProbabilityTheory.integrable_norm_pow_gibbsMeasure`,
  `PaperLib.ProbabilityTheory.hasFiniteMoment_gibbsMeasure`.
* `PaperLib.ProbabilityTheory.norm_single_fin`,
  `PaperLib.ProbabilityTheory.gradient_apply_eq_fderiv_single`,
  `PaperLib.ProbabilityTheory.integral_mul_lineDeriv_eq_neg`,
  `PaperLib.ProbabilityTheory.integral_norm_gradient_sq_gibbsMeasure_eq_sum_fderiv`,
  `PaperLib.ProbabilityTheory.integral_norm_gradient_sq_gibbsMeasure_le`.
* `PaperLib.ProbabilityTheory.mollifyBump_rIn`, `PaperLib.ProbabilityTheory.mollifyBump_rOut`,
  `PaperLib.ProbabilityTheory.mollifyPotential_def`,
  `PaperLib.ProbabilityTheory.mollifyPotential_zero`.

## References

* A. S. Dalalyan, *Theoretical guarantees for approximate sampling from smooth and log-concave
  densities*, J. R. Stat. Soc. Ser. B 79 (2017), 651–676, DOI: 10.1111/rssb.12183.
* A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin
  algorithm*, Ann. Appl. Probab. 27 (2017), 1551–1587, DOI: 10.1214/16-AAP1238.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, DOI: 10.1007/978-3-540-34514-5.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology WithLp
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Boltzmann–Gibbs measure, normalization, and finite moments -/

section GibbsMeasureAndMoments

variable {d : ℕ}

/-- Probability normalization of `MeasureTheory.gibbsMeasure volume 1 U` when `U` is `μ`-strongly
convex on `univ` with `0 < μ`. -/
theorem isProbabilityMeasure_gibbsMeasure {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) :
    IsProbabilityMeasure (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  simpa only [MeasureTheory.gibbsMeasure_def, one_mul] using
    Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hμ

private lemma rpow_mul_exp_neg_le {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    r ^ q * Real.exp (-r) ≤ 1 + (⌈q⌉₊.factorial : ℝ) := by
  let n : ℕ := ⌈q⌉₊
  have hpow_le : r ^ q ≤ 1 + r ^ n := by
    rcases le_total r 1 with hr1 | hr1
    · have h1 : r ^ q ≤ 1 := Real.rpow_le_one hr hr1 hq
      linarith [pow_nonneg hr n]
    · have hqn : q ≤ (n : ℝ) := Nat.le_ceil q
      have h1 : r ^ q ≤ r ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hqn
      rw [Real.rpow_natCast] at h1
      linarith
  have hexp_pow : r ^ n * Real.exp (-r) ≤ (n.factorial : ℝ) := by
    have hsum := Real.pow_div_factorial_le_exp r hr n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : r ^ n ≤ (n.factorial : ℝ) * Real.exp r := by
      rw [mul_comm]
      exact (div_le_iff₀ hfac).mp hsum
    calc r ^ n * Real.exp (-r)
        ≤ ((n.factorial : ℝ) * Real.exp r) * Real.exp (-r) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r)).le
      _ = (n.factorial : ℝ) * (Real.exp r * Real.exp (-r)) := by ring
      _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc r ^ q * Real.exp (-r)
      ≤ (1 + r ^ n) * Real.exp (-r) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-r)).le
    _ = Real.exp (-r) + r ^ n * Real.exp (-r) := by ring
    _ ≤ 1 + (n.factorial : ℝ) := add_le_add (Real.exp_le_one_iff.mpr (by linarith)) hexp_pow

private lemma exists_two_mul_norm_sub_le_of_strongConvexOn {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) :
    ∃ C : ℝ, ∀ x : Euc(d), 2 * ‖x‖ - C ≤ U x := by
  obtain ⟨A, B, hquad⟩ := Measure.exists_quadratic_le_of_strongConvexOn hU
  refine ⟨(A + 2) ^ 2 / (2 * μ) + B, fun x ↦ ?_⟩
  have hsq : 0 ≤ (μ / 2) * (‖x‖ - (A + 2) / μ) ^ 2 := by positivity
  have heq : (μ / 2) * (‖x‖ - (A + 2) / μ) ^ 2 =
      (μ / 2) * ‖x‖ ^ 2 - (A + 2) * ‖x‖ + (A + 2) ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']
    ring
  linarith [hquad x]

/-- Integrability of `‖x‖ ^ q * exp (-2 * ‖x‖)` against Lebesgue volume for any `q ≥ 0`. -/
theorem integrable_norm_rpow_mul_exp_neg_two_norm {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ q * Real.exp (-2 * ‖x‖)) volume := by
  let K : ℝ := 1 + (⌈q⌉₊.factorial : ℝ)
  have hcont_pow : Continuous (fun x : Euc(d) ↦ ‖x‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hq
  have hmeas : AEStronglyMeasurable
      (fun x : Euc(d) ↦ ‖x‖ ^ q * Real.exp (-2 * ‖x‖)) volume :=
    (hcont_pow.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).aestronglyMeasurable
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure (Euc(d))) one_pos).const_mul
    K).mono' hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ q * Real.exp (-2 * ‖x‖) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hexp_eq : Real.exp (-2 * ‖x‖) = Real.exp (-‖x‖) * Real.exp (-‖x‖) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp_eq, ← mul_assoc]
  calc (‖x‖ ^ q * Real.exp (-‖x‖)) * Real.exp (-‖x‖)
      ≤ K * Real.exp (-‖x‖) :=
        mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_le (norm_nonneg x) hq) (Real.exp_pos _).le
    _ = K * Real.exp (-(1 * ‖x‖)) := by simp [K]

/-- Integrability of `‖x‖ ^ q * exp (-U x)` against Lebesgue volume for any `q ≥ 0` when `U` is
`μ`-strongly convex on `univ` (`0 < μ`). -/
theorem integrable_norm_rpow_mul_exp_neg {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ q * Real.exp (-U x)) volume := by
  obtain ⟨C, hlin⟩ := exists_two_mul_norm_sub_le_of_strongConvexOn hμ hU
  have hcont_pow : Continuous (fun x : Euc(d) ↦ ‖x‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hq
  have hcont_U : Continuous U :=
    continuousOn_univ.mp ((hU.convexOn fun _ ↦ by positivity).continuousOn isOpen_univ)
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ ‖x‖ ^ q * Real.exp (-U x)) volume :=
    (hcont_pow.mul (Real.continuous_exp.comp hcont_U.neg)).aestronglyMeasurable
  refine ((integrable_norm_rpow_mul_exp_neg_two_norm hq).const_mul (Real.exp C)).mono'
    hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ q * Real.exp (-U x) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q) (Real.exp_pos (-U x)).le
  rw [Real.norm_of_nonneg hnn]
  have hexp_le : Real.exp (-U x) ≤ Real.exp C * Real.exp (-2 * ‖x‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlin x])
  calc ‖x‖ ^ q * Real.exp (-U x)
      ≤ ‖x‖ ^ q * (Real.exp C * Real.exp (-2 * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (norm_nonneg x) q)
    _ = Real.exp C * (‖x‖ ^ q * Real.exp (-2 * ‖x‖)) := by ring

/-- Integrability of `‖x‖ ^ n * exp (-U x)` against Lebesgue volume for every `n : ℕ` when `U` is
`μ`-strongly convex on `univ` (`0 < μ`). -/
theorem integrable_norm_pow_mul_exp_neg {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) (n : ℕ) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ n * Real.exp (-U x)) volume := by
  simpa only [Real.rpow_natCast] using integrable_norm_rpow_mul_exp_neg hμ hU (Nat.cast_nonneg n)

/-- Integrability of `‖x‖ ^ q` (`0 ≤ q`) under `gibbsMeasure volume 1 U` when `U` is
`μ`-strongly convex on `univ` (`0 < μ`). -/
theorem integrable_norm_rpow_gibbsMeasure {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ q)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  rw [MeasureTheory.gibbsMeasure_def, integrable_tilted_iff (by
    simpa only [one_mul] using Measure.integrable_exp_neg_of_strongConvexOn hU hμ)]
  simpa only [one_mul, smul_eq_mul, mul_comm (Real.exp (-U _))] using
    integrable_norm_rpow_mul_exp_neg hμ hU hq

/-- Integrability of `‖x‖ ^ n` (`n : ℕ`) under `gibbsMeasure volume 1 U` when `U` is
`μ`-strongly convex on `univ` (`0 < μ`). -/
theorem integrable_norm_pow_gibbsMeasure {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) (n : ℕ) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ n)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  simpa only [Real.rpow_natCast] using integrable_norm_rpow_gibbsMeasure hμ hU (Nat.cast_nonneg n)

/-- Finiteness of all `p`-moments (`p : ℝ≥0`) for `gibbsMeasure volume 1 U` when `U` is
`μ`-strongly convex on `univ` (`0 < μ`). -/
theorem hasFiniteMoment_gibbsMeasure {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) (p : ℝ≥0) :
    TauCeti.HasFiniteMoment p (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact TauCeti.hasFiniteMoment_def.mpr
      ⟨0, memLp_zero_iff_aestronglyMeasurable.mpr measurable_edist_right.aestronglyMeasurable⟩
  · have _ := isProbabilityMeasure_gibbsMeasure hμ hU
    have hp_pos : (0 : ℝ) < p := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (ENNReal.coe_ne_zero.mpr hp) ENNReal.coe_ne_top (0 : Euc(d))
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)]
    have heq : (fun y : Euc(d) ↦ edist (0 : Euc(d)) y ^ ((p : ℝ≥0∞).toReal)) =
        fun y : Euc(d) ↦ ‖‖y‖ ^ (p : ℝ)‖ₑ := by
      ext y
      rw [edist_dist, dist_zero_left, ENNReal.coe_toReal, Real.eNorm_of_nonneg (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp_pos.le]
    rw [heq]
    exact (integrable_norm_rpow_gibbsMeasure hμ hU hp_pos.le).hasFiniteIntegral.ne

/-- Finiteness of `p`-moments for any `p : ℝ≥0∞` with `p ≠ ⊤` under `gibbsMeasure volume 1 U`. -/
theorem hasFiniteMoment_gibbsMeasure_of_ne_top {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU : StrongConvexOn univ μ U) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    TauCeti.HasFiniteMoment p (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  lift p to ℝ≥0 using hp
  exact hasFiniteMoment_gibbsMeasure hμ hU p

end GibbsMeasureAndMoments

/-! ### Section 2: Coordinate integration by parts and smooth Fisher information -/

section SmoothFisherInformation

private lemma single_inner_apply {d : ℕ} (v : Euc(d)) (i : Fin d) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  simp [EuclideanSpace.inner_single_right]

/-- Norm of the `i`-th canonical coordinate unit vector in `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_single_fin {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Euc(d))‖ = 1 := by
  simp

/-- Coordinate `i` of `gradient f x` equals `fderiv ℝ f x (EuclideanSpace.single i 1)`. -/
theorem gradient_apply_eq_fderiv_single {d : ℕ} (f : Euc(d) → ℝ) (x : Euc(d)) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← single_inner_apply (gradient f x) i, inner_gradient_left]

private lemma insertNth_toLp_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t y) =
      WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) 0 y) +
        t • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  refine Fin.succAboveCases i (by simp [Fin.insertNth_apply_same])
    (fun k ↦ by simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne i k]) j

/-- **Coordinate integration by parts on `EuclideanSpace ℝ (Fin d)`**: if `f` and `g` admit
directional derivatives `f'` and `g'` along coordinate `i` and `f * g'`, `f' * g`, `f * g` are
Lebesgue-integrable, then `∫ x, f x * g' x ∂volume = - ∫ x, f' x * g x ∂volume`. -/
theorem integral_mul_lineDeriv_eq_neg {d : ℕ} (i : Fin d)
    {f g f' g' : Euc(d) → ℝ}
    (hf : ∀ x : Euc(d), HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i (1 : ℝ)))
      (f' x) 0)
    (hg : ∀ x : Euc(d), HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i (1 : ℝ)))
      (g' x) 0)
    (hfg' : Integrable (fun x : Euc(d) ↦ f x * g' x) volume)
    (hf'g : Integrable (fun x : Euc(d) ↦ f' x * g x) volume)
    (hfg : Integrable (fun x : Euc(d) ↦ f x * g x) volume) :
    ∫ x : Euc(d), f x * g' x ∂volume = - ∫ x : Euc(d), f' x * g x ∂volume := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let e_vec : Euc(n + 1) := EuclideanSpace.single i (1 : ℝ)
    let Φ : Euc(n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
    have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) :=
      (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
    have hΦ_symm_mp : MeasurePreserving Φ.symm (volume.prod volume) volume := hΦ_mp.symm
    have hΦ_symm_apply : ∀ p : ℝ × (Fin n → ℝ),
        Φ.symm p = WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) 0 p.2) + p.1 • e_vec := fun p ↦ by
      change WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) = _
      exact insertNth_toLp_eq_add_smul i p.1 p.2
    have h1_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Φ.symm p) * g' (Φ.symm p))
        (volume.prod volume) :=
      (hΦ_symm_mp.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hfg'
    have h2_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f' (Φ.symm p) * g (Φ.symm p))
        (volume.prod volume) :=
      (hΦ_symm_mp.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hf'g
    have h3_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Φ.symm p) * g (Φ.symm p))
        (volume.prod volume) :=
      (hΦ_symm_mp.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hfg
    have h1_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
        Integrable (fun t : ℝ ↦ f (Φ.symm (t, y)) * g' (Φ.symm (t, y))) volume :=
      h1_prod.prod_left_ae
    have h2_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
        Integrable (fun t : ℝ ↦ f' (Φ.symm (t, y)) * g (Φ.symm (t, y))) volume :=
      h2_prod.prod_left_ae
    have h3_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
        Integrable (fun t : ℝ ↦ f (Φ.symm (t, y)) * g (Φ.symm (t, y))) volume :=
      h3_prod.prod_left_ae
    have hslice : ∀ᵐ y : Fin n → ℝ ∂volume,
        ∫ t : ℝ, f (Φ.symm (t, y)) * g' (Φ.symm (t, y)) ∂volume =
          - ∫ t : ℝ, f' (Φ.symm (t, y)) * g (Φ.symm (t, y)) ∂volume := by
      filter_upwards [h1_ae, h2_ae, h3_ae] with y hy1 hy2 hy3
      have hderiv_shift : ∀ {φ φ' : Euc(n + 1) → ℝ},
          (∀ x, HasDerivAt (fun s : ℝ ↦ φ (x + s • e_vec)) (φ' x) 0) →
          ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (Φ.symm (s, y))) (φ' (Φ.symm (t, y))) t := by
        intro φ φ' hφ t
        have hcomp := (hφ (Φ.symm (t, y))).comp_of_eq t ((hasDerivAt_id t).sub_const t)
          (sub_self t).symm
        simp only [id_eq, mul_one] at hcomp
        refine hcomp.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        dsimp only [Function.comp_def]
        rw [hΦ_symm_apply, hΦ_symm_apply, add_assoc, ← add_smul, add_sub_cancel]
      exact integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ ↦ hderiv_shift hf t) (fun t _ ↦ hderiv_shift hg t) hy1 hy2 hy3
    rw [← hΦ_symm_mp.integral_comp', ← hΦ_symm_mp.integral_comp']
    rw [integral_prod_symm _ h1_prod, integral_prod_symm _ h2_prod]
    rw [integral_congr_ae hslice, integral_neg]

private lemma lineDeriv_gradient_coord {d : ℕ} {U : Euc(d) → ℝ} (hU : ContDiff ℝ 2 U)
    (i : Fin d) (x : Euc(d)) :
    HasDerivAt (fun t : ℝ ↦ gradient U (x + t • EuclideanSpace.single i (1 : ℝ)) i)
      (fderiv ℝ (gradient U) x (EuclideanSpace.single i (1 : ℝ)) i) 0 := by
  let e : Euc(d) := EuclideanSpace.single i (1 : ℝ)
  have hgrad_c1 : ContDiff ℝ 1 (gradient U) := by
    change ContDiff ℝ 1 (fun z ↦ (InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ U z))
    exact ((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff).comp
      (hU.fderiv_right (m := 1) (by norm_num))
  have h1 : HasFDerivAt (fun z : Euc(d) ↦ gradient U z i)
      ((InnerProductSpace.toDual ℝ (Euc(d)) e).comp (fderiv ℝ (gradient U) x)) x := by
    have heq : (fun z : Euc(d) ↦ gradient U z i) =
        fun z ↦ InnerProductSpace.toDual ℝ (Euc(d)) e (gradient U z) := by
      ext z
      simp [e, gradient_apply_eq_fderiv_single]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc(d)) e).hasFDerivAt.comp x
      (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
  have hcomp := h1.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hcomp' : HasDerivAt (fun t : ℝ ↦ gradient U (x + t • e) i)
      ⟪fderiv ℝ (gradient U) x e, e⟫_ℝ 0 := by
    simpa only [Function.comp_def, e, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm] using hcomp
  simpa only [e, single_inner_apply] using hcomp'

/-- Directional derivative of `t ↦ exp (-U (x + t • e))` at `0`. -/
theorem lineDeriv_exp_neg {d : ℕ} {U : Euc(d) → ℝ} (hU : Differentiable ℝ U)
    (e x : Euc(d)) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-U (x + t • e)))
      (-(fderiv ℝ U x e) * Real.exp (-U x)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
  have hU_line : HasDerivAt (fun t : ℝ ↦ -U (x + t • e)) (-(fderiv ℝ U x e)) 0 :=
    ((hU x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).neg.congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  exact (hU_line.exp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [mul_comm])

/-- **Smooth stationary Fisher information identity and bound**: for `ContDiff ℝ 2 U` with
`StrongConvexOn univ μ U` (`0 < μ`) and `LipschitzWith L (gradient U)`,
`∫ x, ‖gradient U x‖ ^ 2 ∂(gibbsMeasure volume 1 U)` equals
`∫ x, ∑ i, fderiv ℝ (gradient U) x e_i i ∂(gibbsMeasure volume 1 U)` and is at most `L * d`. -/
theorem integral_norm_gradient_sq_gibbsMeasure_eq_sum_fderiv {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_c2 : ContDiff ℝ 2 U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) :
    ∫ x, ‖gradient U x‖ ^ 2 ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) =
      ∫ x, ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i
        ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ∧
    ∫ x, ‖gradient U x‖ ^ 2 ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ≤
      (L : ℝ) * d := by
  have hexp_int := Measure.integrable_exp_neg_of_strongConvexOn hU_sc hμ
  have hgrad_growth : ∀ x : Euc(d), ‖gradient U x‖ ≤ ‖gradient U 0‖ + L * ‖x‖ := fun x ↦ by
    have h1 := hU_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    linarith [norm_sub_norm_le (gradient U x) (gradient U 0)]
  have h0_int := integrable_norm_pow_mul_exp_neg hμ hU_sc 0
  have h1_int := integrable_norm_pow_mul_exp_neg hμ hU_sc 1
  have h2_int := integrable_norm_pow_mul_exp_neg hμ hU_sc 2
  have hgrad_c1 : ContDiff ℝ 1 (gradient U) := by
    change ContDiff ℝ 1 (fun z ↦ (InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ U z))
    exact ((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff).comp
      (hU_c2.fderiv_right (m := 1) (by norm_num))
  have hibp : ∀ i : Fin d,
      ∫ x : Euc(d), (gradient U x i) ^ 2 * Real.exp (-U x) ∂volume =
        ∫ x : Euc(d), fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i *
          Real.exp (-U x) ∂volume := by
    intro i
    let e : Euc(d) := EuclideanSpace.single i (1 : ℝ)
    have hfg' : Integrable (fun x : Euc(d) ↦
        gradient U x i * (-gradient U x i * Real.exp (-U x))) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          gradient U x i * (-gradient U x i * Real.exp (-U x))) volume :=
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad_c1.continuous).mul
          ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            hgrad_c1.continuous).neg).mul
            (Real.continuous_exp.comp hU_c2.continuous.neg))).aestronglyMeasurable
      have hdom_int : Integrable (fun x : Euc(d) ↦
          (2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) * Real.exp (-U x)) volume := by
        have heq : (fun x : Euc(d) ↦
            (2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) * Real.exp (-U x)) =
            fun x ↦ (2 * ‖gradient U 0‖ ^ 2) * (‖x‖ ^ 0 * Real.exp (-U x)) +
              (2 * (L : ℝ) ^ 2) * (‖x‖ ^ 2 * Real.exp (-U x)) := by
          ext x; simp; ring
        rw [heq]
        exact (h0_int.const_mul _).add (h2_int.const_mul _)
      refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
      have hcoord : |gradient U x i| ≤ ‖gradient U x‖ :=
        PiLp.norm_apply_le (gradient U x) i
      have hsq : |gradient U x i| ^ 2 ≤ 2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        have hgr := hgrad_growth x
        have h1 : |gradient U x i| ^ 2 ≤ (‖gradient U 0‖ + L * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hcoord.trans hgr) 2
        nlinarith [sq_nonneg (‖gradient U 0‖ - L * ‖x‖)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hf'g : Integrable (fun x : Euc(d) ↦
        fderiv ℝ (gradient U) x e i * Real.exp (-U x)) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          fderiv ℝ (gradient U) x e i * Real.exp (-U x)) volume :=
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          ((ContinuousLinearMap.apply ℝ (Euc(d)) e).continuous.comp
            (hgrad_c1.continuous_fderiv one_ne_zero))).mul
          (Real.continuous_exp.comp hU_c2.continuous.neg)).aestronglyMeasurable
      refine (hexp_int.const_mul (L : ℝ)).mono' hmeas (.of_forall fun x ↦ ?_)
      have hle : ‖fderiv ℝ (gradient U) x e i‖ ≤ L := by
        calc ‖fderiv ℝ (gradient U) x e i‖
            ≤ ‖fderiv ℝ (gradient U) x e‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖fderiv ℝ (gradient U) x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
          _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hU_lip)
              (norm_single_fin i).le (norm_nonneg e) L.coe_nonneg
          _ = L := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hfg : Integrable (fun x : Euc(d) ↦ gradient U x i * Real.exp (-U x)) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          gradient U x i * Real.exp (-U x)) volume :=
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad_c1.continuous).mul
          (Real.continuous_exp.comp hU_c2.continuous.neg)).aestronglyMeasurable
      have hdom_int : Integrable (fun x : Euc(d) ↦
          (‖gradient U 0‖ + (L : ℝ) * ‖x‖) * Real.exp (-U x)) volume := by
        have heq : (fun x : Euc(d) ↦ (‖gradient U 0‖ + (L : ℝ) * ‖x‖) * Real.exp (-U x)) =
            fun x ↦ ‖gradient U 0‖ * (‖x‖ ^ 0 * Real.exp (-U x)) +
              (L : ℝ) * (‖x‖ ^ 1 * Real.exp (-U x)) := by
          ext x; simp; ring
        rw [heq]
        exact (h0_int.const_mul _).add (h1_int.const_mul _)
      refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
      have hcoord : |gradient U x i| ≤ ‖gradient U x‖ :=
        PiLp.norm_apply_le (gradient U x) i
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hcoord.trans (hgrad_growth x)) (Real.exp_pos _).le
    have hg_deriv : ∀ x : Euc(d), HasDerivAt (fun t : ℝ ↦ Real.exp (-U (x + t • e)))
        (-gradient U x i * Real.exp (-U x)) 0 := fun x ↦ by
      simpa only [e, ← gradient_apply_eq_fderiv_single U x i] using
        lineDeriv_exp_neg (hU_c2.differentiable (by norm_num)) e x
    have hparts := integral_mul_lineDeriv_eq_neg i (lineDeriv_gradient_coord hU_c2 i)
      hg_deriv hfg' hf'g hfg
    have heq_lhs : (fun x : Euc(d) ↦ gradient U x i * (-gradient U x i * Real.exp (-U x))) =
        fun x ↦ -((gradient U x i) ^ 2 * Real.exp (-U x)) := by
      ext x; ring
    rw [heq_lhs, integral_neg, neg_inj] at hparts
    exact hparts
  have hsum_eq : ∫ x : Euc(d), ‖gradient U x‖ ^ 2 * Real.exp (-U x) ∂volume =
      ∫ x : Euc(d), (∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i) *
        Real.exp (-U x) ∂volume := by
    have hlhs : (fun x : Euc(d) ↦ ‖gradient U x‖ ^ 2 * Real.exp (-U x)) =
        fun x ↦ ∑ i : Fin d, (gradient U x i) ^ 2 * Real.exp (-U x) := by
      ext x
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    have hrhs : (fun x : Euc(d) ↦
        (∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i) * Real.exp (-U x)) =
        fun x ↦ ∑ i : Fin d,
          fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i * Real.exp (-U x) := by
      ext x
      rw [Finset.sum_mul]
    rw [hlhs, hrhs]
    have hint_l : ∀ i ∈ Finset.univ,
        Integrable (fun x : Euc(d) ↦ (gradient U x i) ^ 2 * Real.exp (-U x)) volume := by
      intro i _
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          (gradient U x i) ^ 2 * Real.exp (-U x)) volume :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad_c1.continuous).pow 2).mul
          (Real.continuous_exp.comp hU_c2.continuous.neg)).aestronglyMeasurable
      have hdom_int : Integrable (fun x : Euc(d) ↦
          (2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) * Real.exp (-U x)) volume := by
        have heq : (fun x : Euc(d) ↦
            (2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) * Real.exp (-U x)) =
            fun x ↦ (2 * ‖gradient U 0‖ ^ 2) * (‖x‖ ^ 0 * Real.exp (-U x)) +
              (2 * (L : ℝ) ^ 2) * (‖x‖ ^ 2 * Real.exp (-U x)) := by
          ext x; simp; ring
        rw [heq]
        exact (h0_int.const_mul _).add (h2_int.const_mul _)
      refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
      have hcoord : |gradient U x i| ≤ ‖gradient U x‖ := PiLp.norm_apply_le (gradient U x) i
      have hsq : |gradient U x i| ^ 2 ≤ 2 * ‖gradient U 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        have h1 : |gradient U x i| ^ 2 ≤ (‖gradient U 0‖ + L * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hcoord.trans (hgrad_growth x)) 2
        nlinarith [sq_nonneg (‖gradient U 0‖ - L * ‖x‖)]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hint_r : ∀ i ∈ Finset.univ,
        Integrable (fun x : Euc(d) ↦ fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i *
          Real.exp (-U x)) volume := by
      intro i _
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i * Real.exp (-U x)) volume :=
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          ((ContinuousLinearMap.apply ℝ (Euc(d)) (EuclideanSpace.single i 1)).continuous.comp
            (hgrad_c1.continuous_fderiv one_ne_zero))).mul
          (Real.continuous_exp.comp hU_c2.continuous.neg)).aestronglyMeasurable
      refine (hexp_int.const_mul (L : ℝ)).mono' hmeas (.of_forall fun x ↦ ?_)
      have hle : ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i‖ ≤ L := by
        calc ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i‖
            ≤ ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖fderiv ℝ (gradient U) x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euc(d))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hU_lip)
              (norm_single_fin i).le (norm_nonneg _) L.coe_nonneg
          _ = L := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    rw [integral_finsetSum Finset.univ hint_l, integral_finsetSum Finset.univ hint_r]
    exact Finset.sum_congr rfl fun i _ ↦ hibp i
  have heq_gibbs :
      ∫ x, ‖gradient U x‖ ^ 2 ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) =
        ∫ x, ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    simp_rw [MeasureTheory.gibbsMeasure_def, integral_tilted, one_mul, smul_eq_mul,
      div_eq_inv_mul, mul_assoc, integral_const_mul, mul_comm (Real.exp (-U _))]
    rw [hsum_eq]
  refine ⟨heq_gibbs, ?_⟩
  rw [heq_gibbs]
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  have hpt : ∀ x : Euc(d),
      ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i ≤ (L : ℝ) * d := by
    intro x
    calc ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i
        ≤ ∑ _i : Fin d, (L : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i
              ≤ |fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i| := le_abs_self _
            _ = ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
            _ ≤ ‖fderiv ℝ (gradient U) x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euc(d))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hU_lip)
                (norm_single_fin i).le (norm_nonneg _) L.coe_nonneg
            _ = L := mul_one _
      _ = (L : ℝ) * d := by simp [mul_comm]
  have hint_tr : Integrable (fun x : Euc(d) ↦
      ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    refine Integrable.of_bound
      (continuousOn_univ.mp
        (continuousOn_finsetSum Finset.univ fun i _ ↦
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            ((ContinuousLinearMap.apply ℝ (Euc(d)) (EuclideanSpace.single i 1)).continuous.comp
              (hgrad_c1.continuous_fderiv one_ne_zero))).continuousOn)).aestronglyMeasurable
      ((L : ℝ) * d) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i|
        ≤ ∑ i : Fin d, |fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (L : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc |fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i|
              = ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (gradient U) x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
            _ ≤ ‖fderiv ℝ (gradient U) x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euc(d))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hU_lip)
                (norm_single_fin i).le (norm_nonneg _) L.coe_nonneg
            _ = L := mul_one _
      _ = (L : ℝ) * d := by simp [mul_comm]
  calc ∫ x, ∑ i : Fin d, fderiv ℝ (gradient U) x (EuclideanSpace.single i 1) i
        ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)
      ≤ ∫ _x : Euc(d), (L : ℝ) * d
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
        integral_mono hint_tr (integrable_const _) hpt
    _ = (L : ℝ) * d := by simp

end SmoothFisherInformation

/-! ### Section 3: Smooth bump mollification and general Fisher information -/

section MollificationAndGeneralFisher

/-- Canonical radial smooth bump function on `EuclideanSpace ℝ (Fin d)` supported in
`closedBall 0 ε`. -/
@[expose] def mollifyBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Euc(d)) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- Inner radius of `mollifyBump d hε` equals `ε / 2`. -/
@[simp] theorem mollifyBump_rIn (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (mollifyBump d hε).rIn = ε / 2 :=
  rfl

/-- Outer radius of `mollifyBump d hε` equals `ε`. -/
@[simp] theorem mollifyBump_rOut (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (mollifyBump d hε).rOut = ε :=
  rfl

/-- Smooth bump mollification `U_ε = ρ_ε * U` of a potential `U : EuclideanSpace ℝ (Fin d) → ℝ`
at scale `ε > 0`. -/
def mollifyPotential {d : ℕ} (ε : ℝ) (U : Euc(d) → ℝ) : Euc(d) → ℝ :=
  if hε : 0 < ε then
    let ρ := (mollifyBump d hε).normed (volume : Measure (Euc(d)))
    ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U
  else U

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mollifyPotential` for `0 < ε`. -/
theorem mollifyPotential_def {d : ℕ} {ε : ℝ} (hε : 0 < ε) (U : Euc(d) → ℝ) :
    mollifyPotential ε U =
      ((mollifyBump d hε).normed (volume : Measure (Euc(d)))) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        volume] U := by
  dsimp only [mollifyPotential]
  split_ifs
  rfl

/-- At `ε = 0`, `mollifyPotential 0 U` reduces to `U`. -/
@[simp] theorem mollifyPotential_zero {d : ℕ} (U : Euc(d) → ℝ) :
    mollifyPotential 0 U = U := by
  simp [mollifyPotential]

/-- Smoothness (`ContDiff ℝ ∞`) of `mollifyPotential ε U` for any continuous `U` and `ε > 0`. -/
theorem contDiff_mollifyPotential {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} (hU : Continuous U) :
    ContDiff ℝ ∞ (mollifyPotential ε U) := by
  rw [mollifyPotential_def hε]
  exact (mollifyBump d hε).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (mollifyBump d hε).contDiff_normed hU.locallyIntegrable

/-- Gradient of `mollifyPotential ε U` equals the convolution of `gradient U` with the mollifier. -/
theorem gradient_mollifyPotential_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} {L : ℝ≥0} (hU_diff : Differentiable ℝ U)
    (hU_lip : LipschitzWith L (gradient U)) :
    gradient (mollifyPotential ε U) =
      ((mollifyBump d hε).normed (volume : Measure (Euc(d)))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] gradient U := by
  let b := mollifyBump d hε
  let ρ : Euc(d) → ℝ := b.normed volume
  funext x₀
  have hfderiv_eq : ∀ z : Euc(d), fderiv ℝ U z = innerSL ℝ (gradient U z) := fun z ↦ by
    ext u
    simp [inner_gradient_left]
  have hfderiv_cont : Continuous (fderiv ℝ U) := by
    rw [show fderiv ℝ U = fun z ↦ innerSL ℝ (gradient U z) from funext hfderiv_eq]
    exact (innerSL ℝ).continuous.comp hU_lip.continuous
  let F : Euc(d) → Euc(d) → ℝ := fun x y ↦ ρ y * U (x - y)
  let F' : Euc(d) → Euc(d) → (Euc(d) →L[ℝ] ℝ) := fun x y ↦ ρ y • fderiv ℝ U (x - y)
  let bound : Euc(d) → ℝ := fun y ↦ ρ y * (‖gradient U 0‖ + (L : ℝ) * (‖x₀‖ + 1 + ε))
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    .of_forall fun x ↦ (b.continuous_normed.mul
      (hU_diff.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume :=
    (b.continuous_normed.mul (hU_diff.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (b.continuous_normed.smul
      (hfderiv_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x y‖ ≤ bound y := by
    refine .of_forall fun y x hx ↦ ?_
    by_cases hy : y ∈ tsupport ρ
    · have hts : tsupport ρ = closedBall (0 : Euc(d)) b.rOut :=
        b.tsupport_normed_eq (μ := (volume : Measure (Euc(d))))
      have hy_ball : y ∈ closedBall (0 : Euc(d)) b.rOut := hts ▸ hy
      have hy_norm : ‖y‖ ≤ b.rOut := mem_closedBall_zero_iff.mp hy_ball
      change ‖y‖ ≤ ε at hy_norm
      have hx_norm : ‖x - x₀‖ < 1 := mem_ball_iff_norm.mp hx
      have hxy_norm : ‖x - y‖ ≤ ‖x₀‖ + 1 + ε := by
        calc ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
          _ ≤ 1 + (‖x₀‖ + ‖y‖) := add_le_add hx_norm.le (norm_sub_le x₀ y)
          _ ≤ 1 + (‖x₀‖ + ε) := by linarith
          _ = ‖x₀‖ + 1 + ε := by ring
      have hgrad_le : ‖fderiv ℝ U (x - y)‖ ≤ ‖gradient U 0‖ + (L : ℝ) * (‖x₀‖ + 1 + ε) := by
        rw [hfderiv_eq]
        have h1 : ‖innerSL ℝ (gradient U (x - y))‖ ≤ ‖gradient U (x - y)‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
            simpa using abs_real_inner_le_norm (gradient U (x - y)) u
        have h2 := hU_lip.dist_le_mul (x - y) 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at h2
        have h3 := norm_sub_norm_le (gradient U (x - y)) (gradient U 0)
        have h4 := mul_le_mul_of_nonneg_left hxy_norm L.coe_nonneg
        linarith
      rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left hgrad_le (b.nonneg_normed y)
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [F', bound, hρ0]
  have bound_integrable : Integrable bound volume := b.integrable_normed.mul_const _
  have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, HasFDerivAt (fun z ↦ F z y) (F' x y) x := by
    refine .of_forall fun y x _ ↦ ?_
    have hsub : HasFDerivAt (fun z : Euc(d) ↦ z - y) (ContinuousLinearMap.id ℝ (Euc(d))) x :=
      (hasFDerivAt_id x).sub_const y
    have hcomp := ((hU_diff (x - y)).hasFDerivAt.comp x hsub).const_smul (ρ y)
    refine hcomp.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    dsimp [F]
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff
  have hmoll_eq : mollifyPotential ε U = fun x ↦ ∫ y, F x y ∂volume := by
    rw [mollifyPotential_def hε]
    ext x
    rw [convolution_def]
    rfl
  rw [hmoll_eq]
  have hint_grad : Integrable (fun y : Euc(d) ↦ ρ y • gradient U (x₀ - y)) volume :=
    (b.continuous_normed.smul
      (hU_lip.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  have hcomm : innerSL ℝ (∫ y : Euc(d), ρ y • gradient U (x₀ - y) ∂volume) =
      ∫ y : Euc(d), F' x₀ y ∂volume := by
    have heq_f' : F' x₀ =
        fun y : Euc(d) ↦ (innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)
          (ρ y • gradient U (x₀ - y)) := by
      funext y
      dsimp [F']
      rw [hfderiv_eq, map_smul]
    rw [heq_f', (innerSL ℝ : Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ)).integral_comp_comm hint_grad]
  have hdual : (InnerProductSpace.toDual ℝ (Euc(d))).symm
      (innerSL ℝ (∫ y : Euc(d), ρ y • gradient U (x₀ - y) ∂volume)) =
      ∫ y : Euc(d), ρ y • gradient U (x₀ - y) ∂volume :=
    LinearIsometryEquiv.symm_apply_apply _ _
  change (InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ (fun x ↦ ∫ y, F x y ∂volume) x₀) = _
  rw [hfd.fderiv, ← hcomm, hdual, convolution_def]
  rfl

/-- `mollifyPotential ε U` preserves the `L`-Lipschitz constant of `gradient U`. -/
theorem lipschitzWith_gradient_mollifyPotential {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} {L : ℝ≥0} (hU_diff : Differentiable ℝ U)
    (hU_lip : LipschitzWith L (gradient U)) :
    LipschitzWith L (gradient (mollifyPotential ε U)) := by
  rw [gradient_mollifyPotential_eq hε hU_diff hU_lip]
  let b := mollifyBump d hε
  let ρ : Euc(d) → ℝ := b.normed volume
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  have hint_x : Integrable (fun t ↦ ρ t • gradient U (x - t)) volume :=
    (b.continuous_normed.smul
      (hU_lip.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  have hint_y : Integrable (fun t ↦ ρ t • gradient U (y - t)) volume :=
    (b.continuous_normed.smul
      (hU_lip.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  rw [← integral_sub hint_x hint_y]
  have hsub : (fun t ↦ ρ t • gradient U (x - t) - ρ t • gradient U (y - t)) =
      fun t ↦ ρ t • (gradient U (x - t) - gradient U (y - t)) := by
    ext t; rw [smul_sub]
  rw [hsub]
  calc ‖∫ t, ρ t • (gradient U (x - t) - gradient U (y - t)) ∂volume‖
      ≤ ∫ t, (ρ t * ((L : ℝ) * ‖x - y‖)) ∂volume := by
        refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const _)
          (.of_forall fun t ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
        refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed t)
        have h1 := hU_lip.dist_le_mul (x - t) (y - t)
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using h1
    _ = (∫ t, ρ t ∂volume) * ((L : ℝ) * ‖x - y‖) := integral_mul_const _ _
    _ = (L : ℝ) * ‖x - y‖ := by rw [b.integral_normed, one_mul]

/-- Uniform gradient approximation bound
`‖gradient (mollifyPotential ε U) x - gradient U x‖ ≤ L * ε`. -/
theorem norm_gradient_mollifyPotential_sub_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} {L : ℝ≥0} (hU_diff : Differentiable ℝ U)
    (hU_lip : LipschitzWith L (gradient U)) (x : Euc(d)) :
    ‖gradient (mollifyPotential ε U) x - gradient U x‖ ≤ (L : ℝ) * ε := by
  rw [gradient_mollifyPotential_eq hε hU_diff hU_lip]
  have hd := (mollifyBump d hε).dist_normed_convolution_le (μ := volume) (x₀ := x)
    (ε := (L : ℝ) * ε) hU_lip.continuous.locallyIntegrable.aestronglyMeasurable
    fun y hy ↦ (hU_lip.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)
  rwa [dist_eq_norm] at hd

/-- Uniform global bounds on the 2nd and 3rd `iteratedFDeriv` of `mollifyPotential ε U`. -/
theorem exists_bound_iteratedFDeriv_mollifyPotential {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} {L : ℝ≥0} (hU_diff : Differentiable ℝ U)
    (hU_lip : LipschitzWith L (gradient U)) :
    (∃ M₂ : ℝ, ∀ x : Euc(d), ‖iteratedFDeriv ℝ 2 (mollifyPotential ε U) x‖ ≤ M₂) ∧
    (∃ M₃ : ℝ, ∀ x : Euc(d), ‖iteratedFDeriv ℝ 3 (mollifyPotential ε U) x‖ ≤ M₃) := by
  let b := mollifyBump d hε
  let ρ : Euc(d) → ℝ := b.normed volume
  let g : Euc(d) → Euc(d) := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient U
  have hg_eq : gradient (mollifyPotential ε U) = g :=
    gradient_mollifyPotential_eq hε hU_diff hU_lip
  have hgrad_bd : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ, ∀ x₀ : Euc(d), ‖iteratedFDeriv ℝ k g x₀‖ ≤ M := by
    intro k hk
    let Bilin := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k ↦ Euc(d)) ℝ (Euc(d))).comp (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip
    have hD_int : Integrable (fun t ↦ ‖iteratedFDeriv ℝ k ρ t‖) volume :=
      (((b.contDiff_normed (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
        (b.hasCompactSupport_normed.iteratedFDeriv k)).norm
    refine ⟨‖Bilin‖ * ((L : ℝ) * ε) * ∫ t, ‖iteratedFDeriv ℝ k ρ t‖ ∂volume, fun x₀ ↦ ?_⟩
    let u : Euc(d) → Euc(d) := fun y ↦ gradient U y - gradient U x₀
    have hu_loc : LocallyIntegrable u volume :=
      (hU_lip.continuous.sub continuous_const).locallyIntegrable
    let g_u : Euc(d) → Euc(d) := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    have hg_u_smooth : ContDiff ℝ ∞ g_u :=
      b.hasCompactSupport_normed.contDiff_convolution_left _
        (b.contDiff_normed (n := (⊤ : ℕ∞))) hu_loc
    have hg_decomp : g = g_u + fun _ ↦ gradient U x₀ := by
      ext x
      have hconv_u : Integrable (fun t ↦ ρ t • u (x - t)) volume :=
        (b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          b.continuous_normed hu_loc x).integrable
      have hconv_c : Integrable (fun t ↦ ρ t • gradient U x₀) volume :=
        b.integrable_normed.smul_const (gradient U x₀)
      have h1 : g x = ∫ t, (ρ t • u (x - t) + ρ t • gradient U x₀) ∂volume := by
        dsimp only [g, u]
        rw [convolution_def]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [smul_sub]
      rw [h1, integral_add hconv_u hconv_c, integral_smul_const, b.integral_normed, one_smul]
      rfl
    have hD_eq : iteratedFDeriv ℝ k g x₀ = iteratedFDeriv ℝ k g_u x₀ := by
      have hk0 : k ≠ 0 := by omega
      rw [hg_decomp,
        iteratedFDeriv_add_apply (hg_u_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
          contDiff_const.contDiffAt,
        iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, add_zero]
    have hiter_u : iteratedFDeriv ℝ k g_u = iteratedFDeriv ℝ k ρ ⋆[Bilin, volume] u := by
      dsimp only [g_u]
      rw [← convolution_flip,
        b.hasCompactSupport_normed.iteratedFDeriv_convolution_right (N := (⊤ : ℕ∞)) _ hu_loc
          (b.contDiff_normed (n := (⊤ : ℕ∞))) (by exact_mod_cast le_top),
        ← convolution_flip]
    rw [hD_eq, hiter_u, convolution_def]
    calc ‖∫ t, Bilin (iteratedFDeriv ℝ k ρ t) (u (x₀ - t)) ∂volume‖
        ≤ ∫ t, (‖Bilin‖ * ((L : ℝ) * ε) * ‖iteratedFDeriv ℝ k ρ t‖) ∂volume := by
          refine norm_integral_le_of_norm_le (hD_int.const_mul _) (.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ tsupport (iteratedFDeriv ℝ k ρ)
          · have ht_ρ : t ∈ tsupport ρ := tsupport_iteratedFDeriv_subset k ht
            have hts : tsupport ρ = closedBall (0 : Euc(d)) b.rOut :=
              b.tsupport_normed_eq (μ := (volume : Measure (Euc(d))))
            have ht_ball : t ∈ closedBall (0 : Euc(d)) b.rOut := hts ▸ ht_ρ
            have ht_norm : ‖t‖ ≤ b.rOut := mem_closedBall_zero_iff.mp ht_ball
            change ‖t‖ ≤ ε at ht_norm
            have hu_le : ‖u (x₀ - t)‖ ≤ (L : ℝ) * ε := by
              calc ‖gradient U (x₀ - t) - gradient U x₀‖
                  ≤ (L : ℝ) * ‖(x₀ - t) - x₀‖ := hU_lip.norm_sub_le _ _
                _ = (L : ℝ) * ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
                _ ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_left ht_norm L.coe_nonneg
            calc ‖Bilin (iteratedFDeriv ℝ k ρ t) (u (x₀ - t))‖
                ≤ ‖Bilin‖ * ‖iteratedFDeriv ℝ k ρ t‖ * ‖u (x₀ - t)‖ := Bilin.le_opNorm₂ _ _
              _ ≤ ‖Bilin‖ * ‖iteratedFDeriv ℝ k ρ t‖ * ((L : ℝ) * ε) :=
                  mul_le_mul_of_nonneg_left hu_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = ‖Bilin‖ * ((L : ℝ) * ε) * ‖iteratedFDeriv ℝ k ρ t‖ := by ring
          · simp [image_eq_zero_of_notMem_tsupport ht]
      _ = ‖Bilin‖ * ((L : ℝ) * ε) * ∫ t, ‖iteratedFDeriv ℝ k ρ t‖ ∂volume :=
          integral_const_mul _ _
  obtain ⟨M₁', hM₁'⟩ := hgrad_bd 1 le_rfl
  obtain ⟨M₂', hM₂'⟩ := hgrad_bd 2 (by norm_num)
  have hf_cinf : ContDiff ℝ ∞ (mollifyPotential ε U) :=
    contDiff_mollifyPotential hε hU_diff.continuous
  have hg_cinf : ContDiff ℝ ∞ g := by
    rw [← hg_eq]
    change ContDiff ℝ ∞ (fun z ↦ (InnerProductSpace.toDual ℝ (Euc(d))).symm
      (fderiv ℝ (mollifyPotential ε U) z))
    exact ((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff).comp
      (hf_cinf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hfd_eq : fderiv ℝ (mollifyPotential ε U) = fun z ↦ innerSL ℝ (g z) := by
    rw [← hg_eq]
    ext z u
    simp [inner_gradient_left]
  refine ⟨⟨‖(innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)‖ * max M₁' 0, fun x ↦ ?_⟩,
      ⟨‖ContinuousLinearMap.compL ℝ (Euc(d)) (Euc(d)) (Euc(d) →L[ℝ] ℝ) (innerSL ℝ)‖ *
        max M₂' 0, fun x ↦ ?_⟩⟩
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), hfd_eq]
    have hfd1 : fderiv ℝ (fun z ↦ innerSL ℝ (g z)) x =
        (innerSL ℝ).comp (fderiv ℝ g x) :=
      ((innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hg_cinf.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [norm_iteratedFDeriv_one, hfd1]
    calc ‖(innerSL ℝ).comp (fderiv ℝ g x)‖
        ≤ ‖(innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)‖ * ‖fderiv ℝ g x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ 1 g x‖ := by
          rw [norm_iteratedFDeriv_one]
      _ ≤ ‖(innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)‖ * max M₁' 0 :=
          mul_le_mul_of_nonneg_left ((hM₁' x).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [← norm_iteratedFDeriv_fderiv (n := 2), hfd_eq]
    let comp_inn : (Euc(d) →L[ℝ] Euc(d)) →L[ℝ] (Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ (Euc(d)) (Euc(d)) (Euc(d) →L[ℝ] ℝ) (innerSL ℝ)
    have hfd2 : fderiv ℝ (fderiv ℝ (fun z ↦ innerSL ℝ (g z))) x =
        comp_inn.comp (fderiv ℝ (fderiv ℝ g) x) := by
      have hfn : fderiv ℝ (fun z ↦ innerSL ℝ (g z)) = fun z ↦ comp_inn (fderiv ℝ g z) := by
        ext z u v
        have h1 : fderiv ℝ (fun z ↦ innerSL ℝ (g z)) z = (innerSL ℝ).comp (fderiv ℝ g z) :=
          ((innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ).hasFDerivAt.comp z
            ((hg_cinf.differentiable (by simp)) z).hasFDerivAt).fderiv
        rw [h1]
        rfl
      rw [hfn]
      exact (comp_inn.hasFDerivAt.comp x
        ((hg_cinf.fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x).hasFDerivAt).fderiv
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2]
    calc ‖comp_inn.comp (fderiv ℝ (fderiv ℝ g) x)‖
        ≤ ‖comp_inn‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖comp_inn‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
          rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      _ ≤ ‖comp_inn‖ * max M₂' 0 :=
          mul_le_mul_of_nonneg_left ((hM₂' x).trans (le_max_left _ _)) (norm_nonneg _)

private lemma continuous_of_strongConvexOn {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn univ μ U) : Continuous U := by
  by_cases hμ0 : 0 ≤ μ
  · exact continuousOn_univ.mp ((hU.convexOn fun _ ↦ by positivity).continuousOn isOpen_univ)
  · rw [strongConvexOn_iff_convex] at hU
    exact (continuousOn_univ.mp (hU.continuousOn isOpen_univ) |>.add
      (by fun_prop : Continuous fun x : Euc(d) ↦ μ / 2 * ‖x‖ ^ 2)).congr fun x ↦ by
        dsimp only [Pi.add_apply]; ring

/-- `mollifyPotential ε U` preserves `μ`-strong convexity on `univ`. -/
theorem strongConvexOn_mollifyPotential {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Euc(d) → ℝ} {μ : ℝ} (hU_sc : StrongConvexOn univ μ U) :
    StrongConvexOn univ μ (mollifyPotential ε U) := by
  let b := mollifyBump d hε
  let ρ : Euc(d) → ℝ := b.normed volume
  have hU_cont : Continuous U := continuous_of_strongConvexOn hU_sc
  have hint_z : ∀ z : Euc(d), Integrable (fun y : Euc(d) ↦ ρ y * U (z - y)) volume := fun z ↦
    ((b.contDiff_normed (n := (⊤ : ℕ∞))).continuous.mul
      (hU_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b_c ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [mollifyPotential_def hε]
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  have hpt : ∀ y : Euc(d),
      ρ y * U (a • x₁ + b_c • x₂ - y) ≤
        ρ y * (a * U (x₁ - y)) + ρ y * (b_c * U (x₂ - y)) -
          ρ y * (a * b_c * (μ / 2) * ‖x₁ - x₂‖ ^ 2) := fun y ↦ by
    have hy_eq : a • x₁ + b_c • x₂ - y = a • (x₁ - y) + b_c • (x₂ - y) := by
      have h1 : (a + b_c) • y = y := by rw [hab, one_smul]
      calc a • x₁ + b_c • x₂ - y
          = a • x₁ + b_c • x₂ - (a + b_c) • y := by rw [h1]
        _ = a • (x₁ - y) + b_c • (x₂ - y) := by module
    have hxdiff : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
    have hsc := hU_sc.2 (mem_univ (x₁ - y)) (mem_univ (x₂ - y)) ha hb hab
    simp only [smul_eq_mul] at hsc
    rw [← hy_eq, hxdiff] at hsc
    have hmul := mul_le_mul_of_nonneg_left hsc
      (b.nonneg_normed (μ := (volume : Measure (Euc(d)))) y)
    ring_nf at hmul ⊢
    linarith
  have h1 := (hint_z x₁).const_mul a
  have h2 := (hint_z x₂).const_mul b_c
  have h3 := (b.integrable_normed (μ := (volume : Measure (Euc(d))))).mul_const
    (a * b_c * (μ / 2) * ‖x₁ - x₂‖ ^ 2)
  have h1' : Integrable (fun y ↦ ρ y * (a * U (x₁ - y))) volume := by
    simpa only [mul_left_comm] using h1
  have h2' : Integrable (fun y ↦ ρ y * (b_c * U (x₂ - y))) volume := by
    simpa only [mul_left_comm] using h2
  have hint_sum : Integrable
      (fun y : Euc(d) ↦ ρ y * (a * U (x₁ - y)) + ρ y * (b_c * U (x₂ - y))) volume :=
    h1'.add h2'
  have hmono :
      ∫ y, ρ y * U (a • x₁ + b_c • x₂ - y) ∂volume ≤
        ∫ y, ((ρ y * (a * U (x₁ - y)) + ρ y * (b_c * U (x₂ - y))) -
          ρ y * (a * b_c * (μ / 2) * ‖x₁ - x₂‖ ^ 2)) ∂volume :=
    integral_mono (hint_z (a • x₁ + b_c • x₂)) (hint_sum.sub h3) hpt
  rw [integral_sub hint_sum h3, integral_add h1' h2'] at hmono
  have hi1 : ∫ y, ρ y * (a * U (x₁ - y)) ∂volume = a * ∫ y, ρ y * U (x₁ - y) ∂volume := by
    simpa only [mul_left_comm] using integral_const_mul a (fun y ↦ ρ y * U (x₁ - y))
  have hi2 : ∫ y, ρ y * (b_c * U (x₂ - y)) ∂volume = b_c * ∫ y, ρ y * U (x₂ - y) ∂volume := by
    simpa only [mul_left_comm] using integral_const_mul b_c (fun y ↦ ρ y * U (x₂ - y))
  have hi3 : ∫ y, ρ y * (a * b_c * (μ / 2) * ‖x₁ - x₂‖ ^ 2) ∂volume =
      a * b_c * (μ / 2) * ‖x₁ - x₂‖ ^ 2 := by
    rw [integral_mul_const, b.integral_normed, one_mul]
  rw [hi1, hi2, hi3] at hmono
  change ∫ t, ρ t * U (a • x₁ + b_c • x₂ - t) ∂volume ≤
    a * ∫ t, ρ t * U (x₁ - t) ∂volume + b_c * ∫ t, ρ t * U (x₂ - t) ∂volume -
      a * b_c * (μ / 2 * ‖x₁ - x₂‖ ^ 2)
  simpa only [mul_assoc] using hmono

/-- Uniform exponential-quadratic tail bound for `mollifyPotential ε U` across all `ε ∈ Ioc 0 1`. -/
theorem exists_uniform_exp_neg_le_mollifyPotential {d : ℕ} {U : Euc(d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hU_sc : StrongConvexOn univ μ U) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x : Euc(d),
      Real.exp (-mollifyPotential ε U x) ≤ Real.exp C * Real.exp (-2 * ‖x‖) := by
  obtain ⟨C₀, hlin⟩ := exists_two_mul_norm_sub_le_of_strongConvexOn hμ hU_sc
  refine ⟨C₀ + 2, fun {ε} hε hε1 x ↦ ?_⟩
  let b := mollifyBump d hε
  let ρ : Euc(d) → ℝ := b.normed volume
  have hU_cont : Continuous U := continuous_of_strongConvexOn hU_sc
  have hint : Integrable (fun y : Euc(d) ↦ ρ y * U (x - y)) volume :=
    ((b.contDiff_normed (n := (⊤ : ℕ∞))).continuous.mul
      (hU_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  have hpt : ∀ y : Euc(d), ρ y * (2 * ‖x‖ - (C₀ + 2)) ≤ ρ y * U (x - y) := fun y ↦ by
    by_cases hy : y ∈ tsupport ρ
    · have hts : tsupport ρ = closedBall (0 : Euc(d)) b.rOut :=
        b.tsupport_normed_eq (μ := (volume : Measure (Euc(d))))
      have hy_ball : y ∈ closedBall (0 : Euc(d)) b.rOut := hts ▸ hy
      have hy_norm_out : ‖y‖ ≤ b.rOut := mem_closedBall_zero_iff.mp hy_ball
      change ‖y‖ ≤ ε at hy_norm_out
      have hy_norm : ‖y‖ ≤ 1 := hy_norm_out.trans hε1
      have hxy_norm : ‖x‖ - 1 ≤ ‖x - y‖ := by
        have h1 := norm_add_le (x - y) y
        rw [sub_add_cancel] at h1
        linarith
      have hU_lb : 2 * ‖x‖ - (C₀ + 2) ≤ U (x - y) := by
        linarith [hlin (x - y)]
      exact mul_le_mul_of_nonneg_left hU_lb (b.nonneg_normed y)
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hρ0]
  have hlb : 2 * ‖x‖ - (C₀ + 2) ≤ mollifyPotential ε U x := by
    have hmono := integral_mono (b.integrable_normed.mul_const _) hint hpt
    rw [integral_mul_const, b.integral_normed, one_mul] at hmono
    rw [mollifyPotential_def hε, convolution_def]
    exact hmono
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Pointwise convergence `mollifyPotential (1 / (n + 1)) U x → U x` as `n → ∞`. -/
theorem tendsto_mollifyPotential {d : ℕ} {U : Euc(d) → ℝ} (hU : Continuous U) (x : Euc(d)) :
    Tendsto (fun n : ℕ ↦ mollifyPotential (1 / ((n : ℝ) + 1)) U x) atTop (𝓝 (U x)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hU.continuousAt (x := x)) (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hε_lt : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    exact ((div_lt_iff₀ hδ_pos).mp h1).trans_eq (mul_comm _ _)
  let b := mollifyBump d hε_pos
  let ρ : Euc(d) → ℝ := b.normed volume
  have hint_prod : Integrable (fun y : Euc(d) ↦ ρ y * U (x - y)) volume :=
    ((b.contDiff_normed (n := (⊤ : ℕ∞))).continuous.mul
      (hU.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  have hint_const : Integrable (fun y : Euc(d) ↦ ρ y * U x) volume :=
    b.integrable_normed.mul_const _
  rw [Real.dist_eq, mollifyPotential_def hε_pos, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hsub_eq : (∫ y, ρ y * U (x - y) ∂volume) - U x =
      ∫ y, ρ y * (U (x - y) - U x) ∂volume := by
    have hux : U x = ∫ y, ρ y * U x ∂volume := by
      rw [integral_mul_const, b.integral_normed, one_mul]
    conv_lhs => rhs; rw [hux]
    rw [← integral_sub hint_prod hint_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    ring
  rw [hsub_eq]
  have hpt : ∀ y : Euc(d), ‖ρ y * (U (x - y) - U x)‖ ≤ ρ y * (η / 2) := fun y ↦ by
    by_cases hy : y ∈ tsupport ρ
    · have hts : tsupport ρ = closedBall (0 : Euc(d)) b.rOut :=
        b.tsupport_normed_eq (μ := (volume : Measure (Euc(d))))
      have hy_ball : y ∈ closedBall (0 : Euc(d)) b.rOut := hts ▸ hy
      have hy_norm : ‖y‖ ≤ b.rOut := mem_closedBall_zero_iff.mp hy_ball
      change ‖y‖ ≤ 1 / ((n : ℝ) + 1) at hy_norm
      have hy_lt : dist (x - y) x < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hy_norm.trans_lt hε_lt
      have hU_lt : |U (x - y) - U x| < η / 2 := by
        simpa [Real.dist_eq] using hδ hy_lt
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left hU_lt.le (b.nonneg_normed y)
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hρ0]
  calc ‖∫ y, ρ y * (U (x - y) - U x) ∂volume‖
      ≤ ∫ y, ρ y * (η / 2) ∂volume :=
        norm_integral_le_of_norm_le (b.integrable_normed.mul_const (η / 2)) (.of_forall hpt)
    _ = η / 2 := by rw [integral_mul_const, b.integral_normed, one_mul]
    _ < η := half_lt_self hη

/-- **General stationary Fisher information bound**: for any differentiable potential
`U : EuclideanSpace ℝ (Fin d) → ℝ` with `StrongConvexOn univ μ U` (`0 < μ`) and
`LipschitzWith L (gradient U)`,
`∫ x, ‖gradient U x‖ ^ 2 ∂(gibbsMeasure volume 1 U) ≤ L * d`. -/
theorem integral_norm_gradient_sq_gibbsMeasure_le {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U)) :
    ∫ x, ‖gradient U x‖ ^ 2 ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ≤
      (L : ℝ) * d := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let U_n : ℕ → Euc(d) → ℝ := fun n ↦ mollifyPotential (ε n) U
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C, hC⟩ := exists_uniform_exp_neg_le_mollifyPotential hμ hU_sc
  have h0_dom := integrable_norm_rpow_mul_exp_neg_two_norm (d := d) le_rfl
  have h2_dom := integrable_norm_rpow_mul_exp_neg_two_norm (d := d) (by norm_num : (0 : ℝ) ≤ 2)
  have hsmooth_bound : ∀ n : ℕ,
      ∫ x : Euc(d), ‖gradient (U_n n) x‖ ^ 2 * Real.exp (-U_n n x) ∂volume ≤
        ((L : ℝ) * d) * ∫ x : Euc(d), Real.exp (-U_n n x) ∂volume := by
    intro n
    have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
    have hc2 : ContDiff ℝ 2 (U_n n) := hc_inf.of_le (by simp)
    have hsc := strongConvexOn_mollifyPotential (hε_pos n) hU_sc
    have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
    have hle := (integral_norm_gradient_sq_gibbsMeasure_eq_sum_fderiv hμ hc2 hsc hlip).2
    have hexp_n := Measure.integrable_exp_neg_of_strongConvexOn hsc hμ
    have hZ_pos : 0 < ∫ x : Euc(d), Real.exp (-U_n n x) ∂volume :=
      MeasureTheory.integral_exp_pos hexp_n
    rw [MeasureTheory.gibbsMeasure_def, integral_tilted] at hle
    simp_rw [one_mul, smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul,
      mul_comm (Real.exp (-U_n n _))] at hle
    have hle' := mul_le_mul_of_nonneg_left hle hZ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul, mul_comm] at hle'
    exact hle'
  have hgrad_unif : ∀ n : ℕ, ∀ x : Euc(d),
      ‖gradient (U_n n) x‖ ≤ ‖gradient U 0‖ + L + L * ‖x‖ := by
    intro n x
    have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
    have h1 := hlip.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 := norm_sub_norm_le (gradient (U_n n) x) (gradient (U_n n) 0)
    have h3 := norm_gradient_mollifyPotential_sub_le (hε_pos n) hU_diff hU_lip 0
    have h4 := norm_sub_norm_le (gradient (U_n n) 0) (gradient U 0)
    have h5 : (L : ℝ) * ε n ≤ L := by
      have := mul_le_mul_of_nonneg_left (hε_le n) L.coe_nonneg
      linarith
    linarith
  let dom_lhs : Euc(d) → ℝ := fun x ↦
    (2 * (‖gradient U 0‖ + L) ^ 2 * ‖x‖ ^ (0 : ℝ) + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ (2 : ℝ)) *
      Real.exp C * Real.exp (-2 * ‖x‖)
  have hdom_lhs_int : Integrable dom_lhs volume := by
    have heq : dom_lhs = fun x ↦
        (2 * (‖gradient U 0‖ + L) ^ 2 * Real.exp C) * (‖x‖ ^ (0 : ℝ) * Real.exp (-2 * ‖x‖)) +
        (2 * (L : ℝ) ^ 2 * Real.exp C) * (‖x‖ ^ (2 : ℝ) * Real.exp (-2 * ‖x‖)) := by
      ext x; simp [dom_lhs]; ring
    rw [heq]
    exact (h0_dom.const_mul _).add (h2_dom.const_mul _)
  have htend_lhs : Tendsto (fun n : ℕ ↦
      ∫ x : Euc(d), ‖gradient (U_n n) x‖ ^ 2 * Real.exp (-U_n n x) ∂volume) atTop
      (𝓝 (∫ x : Euc(d), ‖gradient U x‖ ^ 2 * Real.exp (-U x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence dom_lhs (fun n ↦ ?_) hdom_lhs_int
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
      have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
      exact ((hlip.continuous.norm.pow 2).mul
        (Real.continuous_exp.comp hc_inf.continuous.neg)).aestronglyMeasurable
    · have hnn : 0 ≤ ‖gradient (U_n n) x‖ ^ 2 * Real.exp (-U_n n x) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hsq : ‖gradient (U_n n) x‖ ^ 2 ≤
          2 * (‖gradient U 0‖ + L) ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        have h1 : ‖gradient (U_n n) x‖ ^ 2 ≤ ((‖gradient U 0‖ + L) + L * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith [hgrad_unif n x]) 2
        nlinarith [sq_nonneg ((‖gradient U 0‖ + L) - L * ‖x‖)]
      have hexp := hC (hε_pos n) (hε_le n) x
      calc ‖gradient (U_n n) x‖ ^ 2 * Real.exp (-U_n n x)
          ≤ (2 * (‖gradient U 0‖ + L) ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) *
              (Real.exp C * Real.exp (-2 * ‖x‖)) :=
            mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
        _ = dom_lhs x := by simp [dom_lhs]; ring
    · have hgrad_lim : Tendsto (fun n : ℕ ↦ gradient (U_n n) x) atTop (𝓝 (gradient U x)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt ((L : ℝ) / η)
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have h1 := norm_gradient_mollifyPotential_sub_le (hε_pos n) hU_diff hU_lip x
        have h2 : (L : ℝ) * ε n < η := by
          dsimp [ε]
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          have h3 : (L : ℝ) / η < (n : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
          exact ((div_lt_iff₀ hη).mp h3).trans_eq (mul_comm _ _)
        exact h1.trans_lt h2
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-U_n n x)) atTop (𝓝 (Real.exp (-U x))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_mollifyPotential hU_diff.continuous x).neg
      exact (hgrad_lim.norm.pow 2).mul hexp_lim
  let dom_rhs : Euc(d) → ℝ := fun x ↦ Real.exp C * (‖x‖ ^ (0 : ℝ) * Real.exp (-2 * ‖x‖))
  have hdom_rhs_int : Integrable dom_rhs volume := h0_dom.const_mul (Real.exp C)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ((L : ℝ) * d) * ∫ x : Euc(d), Real.exp (-U_n n x) ∂volume) atTop
      (𝓝 (((L : ℝ) * d) * ∫ x : Euc(d), Real.exp (-U x) ∂volume)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence dom_rhs
      (fun n ↦ ?_) hdom_rhs_int (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_))
    · have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
      exact (Real.continuous_exp.comp hc_inf.continuous.neg).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [dom_rhs] using hC (hε_pos n) (hε_le n) x
    · exact Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_mollifyPotential hU_diff.continuous x).neg
  have hvol_le : ∫ x : Euc(d), ‖gradient U x‖ ^ 2 * Real.exp (-U x) ∂volume ≤
      ((L : ℝ) * d) * ∫ x : Euc(d), Real.exp (-U x) ∂volume :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (.of_forall hsmooth_bound)
  have hexp_int := Measure.integrable_exp_neg_of_strongConvexOn hU_sc hμ
  have hZ_pos : 0 < ∫ x : Euc(d), Real.exp (-U x) ∂volume :=
    MeasureTheory.integral_exp_pos hexp_int
  rw [MeasureTheory.gibbsMeasure_def, integral_tilted]
  simp_rw [one_mul, smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul,
    mul_comm (Real.exp (-U _))]
  calc (∫ x : Euc(d), Real.exp (-U x) ∂volume)⁻¹ *
        ∫ x : Euc(d), ‖gradient U x‖ ^ 2 * Real.exp (-U x) ∂volume
      ≤ (∫ x : Euc(d), Real.exp (-U x) ∂volume)⁻¹ *
          (((L : ℝ) * d) * ∫ x : Euc(d), Real.exp (-U x) ∂volume) :=
        mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hZ_pos.le)
    _ = (L : ℝ) * d := by
        rw [mul_comm ((L : ℝ) * d), ← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]

end MollificationAndGeneralFisher

end PaperLib.ProbabilityTheory
