module

public import PaperLib.Optimization.SelfConcordant.BarrierMetric
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian Dikin Walk Transition Kernel

Paper-independent, universe-polymorphic formalization of the Gaussian Dikin walk Markov transition
kernel on `EuclideanSpace ℝ ι`, built directly on canonical `ProbabilityTheory.mhKernel` and
`TauCeti.Probability.multivariateGaussianPDFReal` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Interior-guarded effective metric and target density**:
   `ProbabilityTheory.Kernel.dikinEffectiveMetric` defaults to the identity matrix outside
   `interior K` so that positive definiteness of `g` is needed only on `interior K`, matching
   proper convex barrier domains `K ⊊ ℝ^ι` where `g` blows up or degenerates at the boundary.
   `ProbabilityTheory.Kernel.dikinTargetDensity` is
   `Set.indicator (interior K) (fun y ↦ exp (-f y))`, which is automatically measurable for
   measurable `f` and agrees `volume`-a.e. with `Set.indicator K (fun y ↦ exp (-f y))` whenever
   `volume (K \ interior K) = 0`
   (`ProbabilityTheory.Kernel.withDensity_dikinTargetDensity_eq_indicator`).
2. **Gaussian Dikin proposal density and acceptance probability**:
   `ProbabilityTheory.Kernel.dikinProposalDensity` and `ProbabilityTheory.Kernel.dikinAcceptProb`
   (defined directly via `ProbabilityTheory.mhAcceptProb`), together with positivity, Lebesgue
   normalization (`ProbabilityTheory.Kernel.lintegral_dikinProposalDensity`), the exact Gaussian
   proposal density ratio identity (`ProbabilityTheory.Kernel.dikinProposalDensity_div`), and the
   explicit Metropolis–Hastings acceptance formula
   (`ProbabilityTheory.Kernel.dikinAcceptProb_eq_min`).
3. **Dikin walk Markov kernel, reversibility, and stationarity**:
   `ProbabilityTheory.Kernel.dikinWalkKernel` (defined directly via `ProbabilityTheory.mhKernel`
   with no embedded measurability proof arguments), together with the Markov property, detailed
   balance, and stationarity for both the unnormalized weighted measure and
   `ProbabilityTheory.normalizedDensityMeasure`, requiring positive definiteness of `g` only on
   `interior K`.
4. **Proper-barrier non-vacuity witness**:
   `ProbabilityTheory.Kernel.dikinWalkKernel_halfLine_witness` instantiates the kernel on the
   closed half-line `K = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}` with the logarithmic barrier
   Hessian `g(x) = ((x 0)^2)⁻¹`, proving simultaneously that `¬ (g 0).PosDef` while the Dikin walk
   kernel is Markov, reversible, and leaves its target measure invariant.

## Main declarations

- `ProbabilityTheory.Kernel.dikinEffectiveMetric`, `ProbabilityTheory.Kernel.dikinTargetDensity`,
  `ProbabilityTheory.Kernel.dikinProposalDensity`, `ProbabilityTheory.Kernel.dikinAcceptProb`,
  `ProbabilityTheory.Kernel.dikinWalkKernel`.
- `ProbabilityTheory.Kernel.dikinEffectiveMetric_posDef`,
  `ProbabilityTheory.Kernel.measurable_dikinTargetDensity`,
  `ProbabilityTheory.Kernel.withDensity_dikinTargetDensity_eq_indicator`.
- `ProbabilityTheory.Kernel.dikinProposalDensity_pos`,
  `ProbabilityTheory.Kernel.lintegral_dikinProposalDensity`,
  `ProbabilityTheory.Kernel.dikinProposalDensity_div`,
  `ProbabilityTheory.Kernel.dikinAcceptProb_of_notMem_right`,
  `ProbabilityTheory.Kernel.dikinAcceptProb_eq_min`.
- `ProbabilityTheory.Kernel.isMarkovKernel_dikinWalkKernel`,
  `ProbabilityTheory.Kernel.isReversible_dikinWalkKernel`,
  `ProbabilityTheory.Kernel.invariant_dikinWalkKernel`,
  `ProbabilityTheory.Kernel.isReversible_dikinWalkKernel_normalized`,
  `ProbabilityTheory.Kernel.invariant_dikinWalkKernel_normalized`,
  `ProbabilityTheory.Kernel.dikinWalkKernel_halfLine_witness`.
-/

public section

noncomputable section

namespace ProbabilityTheory.Kernel

open MeasureTheory Set
open scoped ENNReal Matrix RealInnerProductSpace

section EffectiveMetricAndTarget

variable {ι : Type*}

/-- Interior-guarded effective metric for the Dikin walk: equals `g x` on `interior K` and the
identity matrix `1` outside `interior K`, ensuring positive definiteness everywhere whenever `g`
is positive definite on `interior K`. -/
def dikinEffectiveMetric [DecidableEq ι] (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := by
  classical
  exact if x ∈ interior K then g x else 1

/-- Definitional unfolding of `dikinEffectiveMetric`. -/
theorem dikinEffectiveMetric_def [DecidableEq ι] (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    dikinEffectiveMetric K g x = (by classical exact if x ∈ interior K then g x else 1) := by
  rfl

/-- On `interior K`, `dikinEffectiveMetric K g x` reduces to `g x`. -/
@[simp]
theorem dikinEffectiveMetric_of_mem_interior [DecidableEq ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∈ interior K) :
    dikinEffectiveMetric K g x = g x := by
  classical
  rw [dikinEffectiveMetric_def]
  simp [hx]

/-- Outside `interior K`, `dikinEffectiveMetric K g x` defaults to the identity matrix `1`. -/
@[simp]
theorem dikinEffectiveMetric_of_notMem_interior [DecidableEq ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∉ interior K) :
    dikinEffectiveMetric K g x = 1 := by
  classical
  rw [dikinEffectiveMetric_def]
  simp [hx]

/-- Whenever `g` is positive definite on `interior K`, `dikinEffectiveMetric K g x` is positive
definite at every point `x` of `EuclideanSpace ℝ ι`. -/
theorem dikinEffectiveMetric_posDef [DecidableEq ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hg : ∀ x ∈ interior K, (g x).PosDef)
    (x : EuclideanSpace ℝ ι) :
    (dikinEffectiveMetric K g x).PosDef := by
  by_cases hx : x ∈ interior K
  · rw [dikinEffectiveMetric_of_mem_interior hx]
    exact hg x hx
  · rw [dikinEffectiveMetric_of_notMem_interior hx]
    exact Matrix.PosDef.one

/-- Unnormalized log-concave target density `1_{interior K}(x) exp(-f(x))` supported on
`interior K`. -/
def dikinTargetDensity (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Set.indicator (interior K) (fun y ↦ Real.exp (-f y)) x

/-- Definitional unfolding of `dikinTargetDensity`. -/
theorem dikinTargetDensity_def (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    dikinTargetDensity K f x = Set.indicator (interior K) (fun y ↦ Real.exp (-f y)) x := by rfl

/-- On `interior K`, `dikinTargetDensity K f x` evaluates to `Real.exp (-f x)`. -/
@[simp]
theorem dikinTargetDensity_of_mem_interior {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∈ interior K) :
    dikinTargetDensity K f x = Real.exp (-f x) := by
  rw [dikinTargetDensity_def, Set.indicator_of_mem hx]

/-- Outside `interior K`, `dikinTargetDensity K f x` vanishes. -/
@[simp]
theorem dikinTargetDensity_of_notMem_interior {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∉ interior K) :
    dikinTargetDensity K f x = 0 := by
  rw [dikinTargetDensity_def, Set.indicator_of_notMem hx]

/-- Nonnegativity of `dikinTargetDensity`. -/
theorem dikinTargetDensity_nonneg (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ dikinTargetDensity K f x := by
  by_cases hx : x ∈ interior K
  · rw [dikinTargetDensity_of_mem_interior hx]
    exact (Real.exp_pos _).le
  · rw [dikinTargetDensity_of_notMem_interior hx]

/-- Strict positivity of `dikinTargetDensity` on `interior K`. -/
theorem dikinTargetDensity_pos_of_mem_interior {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∈ interior K) :
    0 < dikinTargetDensity K f x := by
  rw [dikinTargetDensity_of_mem_interior hx]
  exact Real.exp_pos _

/-- Measurability of `dikinTargetDensity K f` for any measurable potential `f` (with no
measurability assumption needed on `K`, since `interior K` is open). -/
theorem measurable_dikinTargetDensity [Finite ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) : Measurable (dikinTargetDensity K f) :=
  (Real.measurable_exp.comp hf.neg).indicator isOpen_interior.measurableSet

/-- Whenever the boundary difference `K \ interior K` has Lebesgue measure zero, weighting
Lebesgue measure by `dikinTargetDensity K f` coincides with weighting by the full `K`-indicator
density `Set.indicator K (fun y ↦ Real.exp (-f y))`. -/
theorem withDensity_dikinTargetDensity_eq_indicator [Fintype ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hvol : volume (K \ interior K) = 0) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (dikinTargetDensity K f x)) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (Set.indicator K (fun y ↦ Real.exp (-f y)) x)) := by
  refine MeasureTheory.withDensity_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hvol
  by_cases hxK : x ∈ K
  · refine ⟨hxK, fun hxint ↦ hx ?_⟩
    rw [dikinTargetDensity_of_mem_interior hxint, Set.indicator_of_mem hxK]
  · exfalso
    apply hx
    have hxint : x ∉ interior K := fun h ↦ hxK (interior_subset h)
    rw [dikinTargetDensity_of_notMem_interior hxint, Set.indicator_of_notMem hxK]

end EffectiveMetricAndTarget

section DikinWalk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian Dikin proposal density at `z` from `x`, corresponding to the covariance
`(r^2 / d) * (dikinEffectiveMetric K g x)⁻¹` on `EuclideanSpace ℝ ι`. -/
def dikinProposalDensity (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) (x z : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal x
    (((r ^ 2) / (Fintype.card ι : ℝ)) • (dikinEffectiveMetric K g x)⁻¹) z

/-- Definitional unfolding of `dikinProposalDensity`. -/
theorem dikinProposalDensity_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) (x z : EuclideanSpace ℝ ι) :
    dikinProposalDensity K g r x z =
      TauCeti.Probability.multivariateGaussianPDFReal x
        (((r ^ 2) / (Fintype.card ι : ℝ)) • (dikinEffectiveMetric K g x)⁻¹) z := by rfl

/-- On `interior K`, `dikinProposalDensity` uses the local metric inverse `(g x)⁻¹`. -/
@[simp]
theorem dikinProposalDensity_of_mem_interior {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ interior K) (z : EuclideanSpace ℝ ι) :
    dikinProposalDensity K g r x z =
      TauCeti.Probability.multivariateGaussianPDFReal x
        (((r ^ 2) / (Fintype.card ι : ℝ)) • (g x)⁻¹) z := by
  rw [dikinProposalDensity_def, dikinEffectiveMetric_of_mem_interior hx]

/-- Outside `interior K`, `dikinProposalDensity` uses the isotropic covariance
`(r^2 / d) • 1`. -/
@[simp]
theorem dikinProposalDensity_of_notMem_interior {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∉ interior K) (z : EuclideanSpace ℝ ι) :
    dikinProposalDensity K g r x z =
      TauCeti.Probability.multivariateGaussianPDFReal x
        (((r ^ 2) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)) z := by
  have hone : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : Matrix ι ι ℝ))
  rw [dikinProposalDensity_def, dikinEffectiveMetric_of_notMem_interior hx, hone]

/-- Nonnegativity of `dikinProposalDensity`. -/
theorem dikinProposalDensity_nonneg (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) (x z : EuclideanSpace ℝ ι) :
    0 ≤ dikinProposalDensity K g r x z :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

private lemma dikinCov_posDef [Nonempty ι] {A : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hA : A.PosDef) :
    (((r ^ 2) / (Fintype.card ι : ℝ)) • A⁻¹).PosDef := by
  have hc : 0 < (r ^ 2) / (Fintype.card ι : ℝ) :=
    div_pos (sq_pos_of_pos hr) (Nat.cast_pos.mpr Fintype.card_pos)
  exact hA.inv.smul hc

/-- Strict positivity of `dikinProposalDensity` at every pair `(x, z)` when `r > 0` and `g` is
positive definite on `interior K`. -/
theorem dikinProposalDensity_pos [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ interior K, (g y).PosDef) (x z : EuclideanSpace ℝ ι) :
    0 < dikinProposalDensity K g r x z :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (dikinCov_posDef hr (dikinEffectiveMetric_posDef hg x)).det_pos x z

/-- Normalization of `dikinProposalDensity` with respect to Lebesgue measure `volume` at every
point `x` when `r > 0` and `g` is positive definite on `interior K`. -/
theorem lintegral_dikinProposalDensity [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ interior K, (g y).PosDef) (x : EuclideanSpace ℝ ι) :
    ∫⁻ z, ENNReal.ofReal (dikinProposalDensity K g r x z) = 1 := by
  have hS := dikinCov_posDef hr (dikinEffectiveMetric_posDef hg x)
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ Set.univ)
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hS x)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  simpa [dikinProposalDensity_def, TauCeti.Probability.multivariateGaussianPDF_def] using h.symm

private lemma dikinCov_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A⁻¹)⁻¹ = c⁻¹ • A := by
  have hdetA : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hmul : (c • A⁻¹) * (c⁻¹ • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.nonsing_inv_mul A hdetA]
  exact Matrix.inv_eq_right_inv hmul

private lemma dikinCov_det (A : Matrix ι ι ℝ) (c : ℝ) :
    (c • A⁻¹).det = c ^ Fintype.card ι * A.det⁻¹ := by
  rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

private lemma inner_toEuclideanLin_eq_localInner (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u : EuclideanSpace ℝ ι) :
    ⟪u, (g x).toEuclideanLin u⟫ = Optimization.localInner g x u u := by
  rw [Optimization.localInner_def, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((Matrix.toLpLin 2 2) (g x)) u) i * u i = u.ofLp i * (g x *ᵥ u.ofLp) i
  rw [Matrix.toLpLin_apply, mul_comm]

/-- Exact Gaussian proposal density ratio identity for the Dikin walk between interior points
`x, z ∈ interior K` where `g x` and `g z` are positive definite:
`p(z, x) / p(x, z) = √(det g(z) / det g(x)) *`
`exp((d / (2 r²)) (‖z - x‖_{g(x)}² - ‖z - x‖_{g(z)}²))`. -/
theorem dikinProposalDensity_div [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r)
    {x z : EuclideanSpace ℝ ι} (hxK : x ∈ interior K) (hzK : z ∈ interior K)
    (hx : (g x).PosDef) (hz : (g z).PosDef) :
    dikinProposalDensity K g r z x / dikinProposalDensity K g r x z =
      Real.sqrt ((g z).det / (g x).det) *
        Real.exp ((Fintype.card ι : ℝ) / (2 * r ^ 2) *
          ((Optimization.localNorm g x (z - x)) ^ 2 -
            (Optimization.localNorm g z (z - x)) ^ 2)) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := r ^ 2 / d
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := div_pos (sq_pos_of_pos hr) hd
  have hdetx : 0 < (g x).det := hx.det_pos
  have hdetz : 0 < (g z).det := hz.det_pos
  have hSx_det : 0 < (c • (g x)⁻¹).det := (dikinCov_posDef hr hx).det_pos
  have hSz_det : 0 < (c • (g z)⁻¹).det := (dikinCov_posDef hr hz).det_pos
  have h2pi : (2 * Real.pi) ^ (-d / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne'
  rw [dikinProposalDensity_of_mem_interior hzK x, dikinProposalDensity_of_mem_interior hxK z,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [mul_div_mul_comm, mul_div_mul_comm, div_self h2pi, one_mul]
  have hdet_ratio :
      (c • (g z)⁻¹).det ^ (-(1 : ℝ) / 2) / (c • (g x)⁻¹).det ^ (-(1 : ℝ) / 2) =
        Real.sqrt ((g z).det / (g x).det) := by
    rw [← Real.div_rpow hSz_det.le hSx_det.le, dikinCov_det (g z) c, dikinCov_det (g x) c]
    have hcd : c ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hc.ne'
    have hfrac : (c ^ Fintype.card ι * (g z).det⁻¹) / (c ^ Fintype.card ι * (g x).det⁻¹) =
        ((g z).det / (g x).det)⁻¹ := by
      field_simp [hcd, hdetx.ne', hdetz.ne']
    rw [hfrac, neg_div, Real.inv_rpow (div_nonneg hdetz.le hdetx.le),
      Real.rpow_neg (div_nonneg hdetz.le hdetx.le), inv_inv, Real.sqrt_eq_rpow]
  have hexp_ratio :
      Real.exp (-⟪x - z, (c • (g z)⁻¹)⁻¹.toEuclideanLin (x - z)⟫ / 2) /
          Real.exp (-⟪z - x, (c • (g x)⁻¹)⁻¹.toEuclideanLin (z - x)⟫ / 2) =
        Real.exp (d / (2 * r ^ 2) *
          ((Optimization.localNorm g x (z - x)) ^ 2 -
            (Optimization.localNorm g z (z - x)) ^ 2)) := by
    rw [← Real.exp_sub, dikinCov_inv hz hc, dikinCov_inv hx hc, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_right,
      inner_toEuclideanLin_eq_localInner, inner_toEuclideanLin_eq_localInner,
      ← Optimization.localNorm_sq_of_posSemidef hz.posSemidef (x - z),
      ← Optimization.localNorm_sq_of_posSemidef hx.posSemidef (z - x),
      Optimization.localNorm_sub_comm g z x z]
    congr 1
    have hcinv : c⁻¹ = d / r ^ 2 := by simp [c]
    rw [hcinv]
    ring
  rw [hdet_ratio, hexp_ratio]

/-- Metropolis–Hastings acceptance probability for the Gaussian Dikin walk, built directly on
`ProbabilityTheory.mhAcceptProb`. -/
def dikinAcceptProb (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x z : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ProbabilityTheory.mhAcceptProb
    (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))
    (fun u v ↦ ENNReal.ofReal (dikinProposalDensity K g r u v)) x z

/-- Definitional unfolding of `dikinAcceptProb`. -/
theorem dikinAcceptProb_def (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x z : EuclideanSpace ℝ ι) :
    dikinAcceptProb K f g r x z =
      ProbabilityTheory.mhAcceptProb
        (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))
        (fun u v ↦ ENNReal.ofReal (dikinProposalDensity K g r u v)) x z := by rfl

/-- The Dikin acceptance probability is bounded above by `1` everywhere. -/
theorem dikinAcceptProb_le_one (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x z : EuclideanSpace ℝ ι) :
    dikinAcceptProb K f g r x z ≤ 1 :=
  ProbabilityTheory.mhAcceptProb_le_one _ _ x z

/-- From any starting point outside `interior K`, the forward target flux vanishes, so
`dikinAcceptProb` evaluates to the canonical `ProbabilityTheory.mhAcceptProb` value `1`. -/
@[simp]
theorem dikinAcceptProb_of_notMem_left {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∉ interior K) (z : EuclideanSpace ℝ ι) :
    dikinAcceptProb K f g r x z = 1 := by
  rw [dikinAcceptProb_def]
  exact ProbabilityTheory.mhAcceptProb_of_mul_eq_zero (by
    rw [dikinTargetDensity_of_notMem_interior hx, ENNReal.ofReal_zero, zero_mul])

/-- Proposals from an interior point `x ∈ interior K` with `(g x).PosDef` that land outside
`interior K` are rejected with probability `1` (acceptance probability `0`). -/
theorem dikinAcceptProb_of_notMem_right [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) {x z : EuclideanSpace ℝ ι} (hxK : x ∈ interior K) (hzK : z ∉ interior K)
    (hx : (g x).PosDef) :
    dikinAcceptProb K f g r x z = 0 := by
  have hp_pos : 0 < dikinProposalDensity K g r x z := by
    rw [dikinProposalDensity_of_mem_interior hxK z]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos (dikinCov_posDef hr hx).det_pos x z
  have hfwd_ne :
      ENNReal.ofReal (dikinTargetDensity K f x) *
        ENNReal.ofReal (dikinProposalDensity K g r x z) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact ENNReal.ofReal_ne_zero_iff.mpr (dikinTargetDensity_pos_of_mem_interior hxK)
    · exact ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  rw [dikinAcceptProb_def, ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hfwd_ne,
    dikinTargetDensity_of_notMem_interior hzK, ENNReal.ofReal_zero, zero_mul, ENNReal.zero_div,
    min_eq_right zero_le_one]

/-- Explicit Metropolis–Hastings acceptance probability for the Gaussian Dikin walk between two
interior points `x, z ∈ interior K` where `g x` and `g z` are positive definite. -/
theorem dikinAcceptProb_eq_min [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) {x z : EuclideanSpace ℝ ι} (hxK : x ∈ interior K) (hzK : z ∈ interior K)
    (hx : (g x).PosDef) (hz : (g z).PosDef) :
    dikinAcceptProb K f g r x z =
      ENNReal.ofReal (min 1 (Real.sqrt ((g z).det / (g x).det) *
        Real.exp (f x - f z + (Fintype.card ι : ℝ) / (2 * r ^ 2) *
          ((Optimization.localNorm g x (z - x)) ^ 2 -
            (Optimization.localNorm g z (z - x)) ^ 2)))) := by
  have hpx_pos : 0 < dikinProposalDensity K g r x z := by
    rw [dikinProposalDensity_of_mem_interior hxK z]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos (dikinCov_posDef hr hx).det_pos x z
  have hpz_pos : 0 < dikinProposalDensity K g r z x := by
    rw [dikinProposalDensity_of_mem_interior hzK x]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos (dikinCov_posDef hr hz).det_pos z x
  have hπx_pos : 0 < dikinTargetDensity K f x := dikinTargetDensity_pos_of_mem_interior hxK
  have hπz_pos : 0 < dikinTargetDensity K f z := dikinTargetDensity_pos_of_mem_interior hzK
  have hfwd_pos : 0 < dikinTargetDensity K f x * dikinProposalDensity K g r x z :=
    mul_pos hπx_pos hpx_pos
  have hfwd_ne :
      ENNReal.ofReal (dikinTargetDensity K f x) *
        ENNReal.ofReal (dikinProposalDensity K g r x z) ≠ 0 := by
    rw [← ENNReal.ofReal_mul hπx_pos.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr hfwd_pos
  rw [dikinAcceptProb_def, ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hfwd_ne,
    ← ENNReal.ofReal_mul hπz_pos.le, ← ENNReal.ofReal_mul hπx_pos.le,
    ← ENNReal.ofReal_div_of_pos hfwd_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 2
  rw [dikinTargetDensity_of_mem_interior hxK, dikinTargetDensity_of_mem_interior hzK,
    mul_div_mul_comm, dikinProposalDensity_div hr hxK hzK hx hz, ← Real.exp_sub,
    mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Transition kernel of the Gaussian Dikin walk on `EuclideanSpace ℝ ι`, defined directly on
canonical `ProbabilityTheory.mhKernel` with no embedded measurability proof arguments. -/
def dikinWalkKernel (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.mhKernel volume
    (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))
    (fun u v ↦ ENNReal.ofReal (dikinProposalDensity K g r u v))

/-- Definitional unfolding of `dikinWalkKernel`. -/
theorem dikinWalkKernel_def (K : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) :
    dikinWalkKernel K f g r =
      ProbabilityTheory.mhKernel volume
        (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))
        (fun u v ↦ ENNReal.ofReal (dikinProposalDensity K g r u v)) := by rfl

/-- Pointwise evaluation of `dikinWalkKernel` as its accepted density measure plus its on-site
rejection Dirac mass. -/
@[simp]
theorem dikinWalkKernel_apply {K : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) (x : EuclideanSpace ℝ ι) :
    dikinWalkKernel K f g r x =
      (volume.withDensity
          (fun z ↦ ENNReal.ofReal (dikinProposalDensity K g r x z))).withDensity
          (dikinAcceptProb K f g r x) +
        (∫⁻ z, (1 - dikinAcceptProb K f g r x z)
            ∂(volume.withDensity
              (fun z ↦ ENNReal.ofReal (dikinProposalDensity K g r x z)))) •
          Measure.dirac x := by
  have hπ : Measurable (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y)) :=
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
  have hq : Measurable
      (Function.uncurry (fun u v ↦ ENNReal.ofReal (dikinProposalDensity K g r u v))) :=
    hp_meas.ennreal_ofReal
  rw [dikinWalkKernel_def,
    ProbabilityTheory.mhKernel_apply volume hπ hq (fun _ _ ↦ ENNReal.ofReal_ne_top) x,
    ProbabilityTheory.acceptRejectRejectionProb_apply,
    ProbabilityTheory.proposalDensityKernel_apply volume hq x]
  rfl

/-- `dikinWalkKernel` is a Markov kernel whenever `r > 0`, `g` is positive definite on
`interior K`, `dikinProposalDensity K g r` is jointly measurable, and `f` is measurable. -/
theorem isMarkovKernel_dikinWalkKernel [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hg : ∀ x ∈ interior K, (g x).PosDef)
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) :
    IsMarkovKernel (dikinWalkKernel K f g r) :=
  ProbabilityTheory.isMarkovKernel_mhKernel volume
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
    hp_meas.ennreal_ofReal
    (fun x ↦ lintegral_dikinProposalDensity hr hg x)

/-- Detailed balance (reversibility) of `dikinWalkKernel` with respect to the unnormalized target
measure `volume.withDensity (fun x ↦ ENNReal.ofReal (dikinTargetDensity K f x))`. -/
theorem isReversible_dikinWalkKernel {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) :
    (dikinWalkKernel K f g r).IsReversible
      (volume.withDensity (fun x ↦ ENNReal.ofReal (dikinTargetDensity K f x))) :=
  ProbabilityTheory.isReversible_mhKernel volume
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
    hp_meas.ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (invariance) of the unnormalized target measure under `dikinWalkKernel` whenever
`r > 0` and `g` is positive definite on `interior K`. -/
theorem invariant_dikinWalkKernel [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hg : ∀ x ∈ interior K, (g x).PosDef)
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) :
    (dikinWalkKernel K f g r).Invariant
      (volume.withDensity (fun x ↦ ENNReal.ofReal (dikinTargetDensity K f x))) :=
  ProbabilityTheory.invariant_mhKernel volume
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
    hp_meas.ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun x ↦ lintegral_dikinProposalDensity hr hg x)

/-- Detailed balance (reversibility) of `dikinWalkKernel` with respect to the normalized target
density measure `ProbabilityTheory.normalizedDensityMeasure`. -/
theorem isReversible_dikinWalkKernel_normalized {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) :
    (dikinWalkKernel K f g r).IsReversible
      (ProbabilityTheory.normalizedDensityMeasure volume
        (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure volume
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
    hp_meas.ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (invariance) of the normalized target density measure under `dikinWalkKernel`
whenever `r > 0` and `g` is positive definite on `interior K`. -/
theorem invariant_dikinWalkKernel_normalized [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 < r) (hg : ∀ x ∈ interior K, (g x).PosDef)
    (hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g r)))
    (hf_meas : Measurable f) :
    (dikinWalkKernel K f g r).Invariant
      (ProbabilityTheory.normalizedDensityMeasure volume
        (fun y ↦ ENNReal.ofReal (dikinTargetDensity K f y))) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure volume
    (measurable_dikinTargetDensity hf_meas).ennreal_ofReal
    hp_meas.ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun x ↦ lintegral_dikinProposalDensity hr hg x)

end DikinWalk

section Witness

private lemma halfLine_pos_of_mem_interior {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ interior {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}) : 0 < x 0 := by
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0 - ε / 2]
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hsub : y 0 - x 0 = -(ε / 2) := by
      change (x 0 - ε / 2) - x 0 = -(ε / 2)
      ring
    rw [hsub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hyK : 0 ≤ y 0 := interior_subset (hball hy_ball)
  change 0 ≤ x 0 - ε / 2 at hyK
  linarith

private lemma fin1_const_mat_eq_smul_one (a : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ a) = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma fin1_smul_one_inv {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, one_mul]

private lemma toEuclideanLin_one_apply (u : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = u := by
  ext i
  change (((Matrix.toLpLin 2 2) (1 : Matrix (Fin 1) (Fin 1) ℝ)) u) i = u i
  rw [Matrix.toLpLin_apply, Matrix.one_mulVec]

/-- Proper-barrier non-vacuity witness: on the closed half-line
`K = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}` with the logarithmic barrier Hessian
`g x = Matrix.of fun _ _ ↦ ((x 0) ^ 2)⁻¹`, exponential potential `f x = x 0`, and radius `r = 1`,
the metric `g` fails positive definiteness at the boundary point `0`, yet `dikinWalkKernel K f g 1`
is a Markov kernel that is reversible and leaves its target measure invariant. -/
theorem dikinWalkKernel_halfLine_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ ((x 0) ^ 2)⁻¹
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let κ := dikinWalkKernel K f g 1
    let πμ := volume.withDensity (fun x ↦ ENNReal.ofReal (dikinTargetDensity K f x))
    ¬ (g 0).PosDef ∧ IsMarkovKernel κ ∧ κ.IsReversible πμ ∧ κ.Invariant πμ := by
  dsimp only
  set K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  set g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x ↦ Matrix.of fun _ _ ↦ ((x 0) ^ 2)⁻¹
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hnot_pd : ¬ (g 0).PosDef := by
    intro hpd
    have hdet : 0 < (g 0).det := hpd.det_pos
    simp [g] at hdet
  have hg : ∀ x ∈ interior K, (g x).PosDef := by
    intro x hx
    have hx_pos : 0 < x 0 := halfLine_pos_of_mem_interior hx
    have hgx : g x = ((x 0) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      fin1_const_mat_eq_smul_one _
    rw [hgx]
    exact Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hx_pos))
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hf_meas : Measurable f := hproj.measurable
  classical
  have hp_eq :
      Function.uncurry (dikinProposalDensity K g 1) =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          if p.1 ∈ interior K then
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((p.1 0) ^ 2) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(((p.1 0) ^ 2)⁻¹ * (p.2 0 - p.1 0) ^ 2) / 2)
          else
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(p.2 0 - p.1 0) ^ 2 / 2) := by
    funext ⟨x, z⟩
    change dikinProposalDensity K g 1 x z = _
    by_cases hx : x ∈ interior K
    · have hx_pos : 0 < x 0 := halfLine_pos_of_mem_interior hx
      have hx2_ne : (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
      have hgx : g x = ((x 0) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        fin1_const_mat_eq_smul_one _
      have hgx_inv : (g x)⁻¹ = (x 0) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hgx, fin1_smul_one_inv (inv_ne_zero hx2_ne), inv_inv]
      have hgx_inv_inv : ((g x)⁻¹)⁻¹ = ((x 0) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hgx_inv, fin1_smul_one_inv hx2_ne]
      have hinner :
          ⟪z - x, ((g x)⁻¹)⁻¹.toEuclideanLin (z - x)⟫ =
            ((x 0) ^ 2)⁻¹ * (z 0 - x 0) ^ 2 := by
        rw [hgx_inv_inv, map_smul, LinearMap.smul_apply, inner_smul_right,
          toEuclideanLin_one_apply, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, dikinProposalDensity_of_mem_interior hx z,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Nat.cast_one, one_pow, div_one, one_smul]
      rw [hinner, hgx_inv, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
    · have hone : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin 1) (Fin 1) ℝ))
      have hinner : ⟪z - x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (z - x)⟫ =
          (z 0 - x 0) ^ 2 := by
        rw [toEuclideanLin_one_apply, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, dikinProposalDensity_of_notMem_interior hx z,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Nat.cast_one, one_pow, div_one, one_smul, Matrix.det_one,
        Real.one_rpow, mul_one, hone, hinner]
  have hp_meas : Measurable (Function.uncurry (dikinProposalDensity K g 1)) := by
    rw [hp_eq]
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      hproj.measurable.comp measurable_fst
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      hproj.measurable.comp measurable_snd
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | p.1 ∈ interior K} :=
      isOpen_interior.measurableSet.preimage measurable_fst
    refine Measurable.ite hset ?_ ?_
    · exact ((measurable_const.mul ((hm1.pow_const 2).pow_const _)).mul
        (Real.measurable_exp.comp
          ((((hm1.pow_const 2).inv.mul ((hm2.sub hm1).pow_const 2)).neg).div_const 2)))
    · exact measurable_const.mul
        (Real.measurable_exp.comp ((((hm2.sub hm1).pow_const 2).neg).div_const 2))
  exact ⟨hnot_pd,
    isMarkovKernel_dikinWalkKernel zero_lt_one hg hp_meas hf_meas,
    isReversible_dikinWalkKernel hp_meas hf_meas,
    invariant_dikinWalkKernel zero_lt_one hg hp_meas hf_meas⟩

end Witness

end ProbabilityTheory.Kernel

end

end
