module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Strongly Super-Gaussian Potentials, Tangent Minorizers, and Likelihood Kernels

Strongly super-Gaussian (SSG) log-density potentials, convex-duality tangent minorizers
(Palmer--Wipf--Kreutz-Delgado--Rao), canonical heavy-tailed and logistic SSG potentials, and
Type I and Type II SSG regression likelihood kernels with quadratic tangent minorizers.

## Main declarations

* `ProbabilityTheory.IsSuperGaussianPotential`,
  `ProbabilityTheory.IsRegularSuperGaussianPotential`,
  `ProbabilityTheory.HasLipschitzSqPotential`: regularity, convexity, monotonicity,
  and squared-input Lipschitz predicates for strongly super-Gaussian potentials.
* `ProbabilityTheory.tangentSlope`, `ProbabilityTheory.tangentIntercept`,
  `ProbabilityTheory.tangentSlope_nonpos`, `ProbabilityTheory.hasDerivAt_tangentSlope`,
  `ProbabilityTheory.hasDerivAt_tangentIntercept`,
  `ProbabilityTheory.deriv_tangentIntercept_eq_neg_sq_mul_deriv_tangentSlope`,
  `ProbabilityTheory.tangentMinorizer_log_le`, `ProbabilityTheory.tangentMinorizer_log_eq_iff`:
  quadratic tangent slope and intercept with calculus and convex-duality minorization API.
* `ProbabilityTheory.ssgLikelihood`, `ProbabilityTheory.ssgTangentMinorizer`,
  `ProbabilityTheory.ssgTangentMinorizer_le_ssgLikelihood`,
  `ProbabilityTheory.ssgTangentMinorizer_eq_ssgLikelihood_iff`: general strongly super-Gaussian
  likelihood functions and exact-contact Gaussian-form tangent minorizers.
* `ProbabilityTheory.laplacePotential`, `ProbabilityTheory.studentTPotential`,
  `ProbabilityTheory.logisticPotential`, `ProbabilityTheory.exp_logisticPotential_sq_eq`,
  `ProbabilityTheory.isSuperGaussianPotential_laplacePotential`,
  `ProbabilityTheory.isRegularSuperGaussianPotential_studentTPotential`,
  `ProbabilityTheory.hasLipschitzSqPotential_studentTPotential`,
  `ProbabilityTheory.isSuperGaussianPotential_logisticPotential`: canonical SSG potentials and their
  regularity, convexity, and Lipschitz properties.
* `ProbabilityTheory.typeISsgPartition`, `ProbabilityTheory.typeISsgMoment`,
  `ProbabilityTheory.HasTypeISsgMoments`, `ProbabilityTheory.typeISsgUnnormLikelihood`,
  `ProbabilityTheory.typeISsgDensity`, `ProbabilityTheory.typeISsgTangentMinorizer`,
  `ProbabilityTheory.typeIISsgUnnormLikelihood`, `ProbabilityTheory.typeIISsgTangentMinorizer`,
  `ProbabilityTheory.typeISsgTangentMinorizer_le`, `ProbabilityTheory.typeIISsgTangentMinorizer_le`:
  Type I and Type II SSG regression kernels, normalization moments, tangent minorizers, and
  concrete Student-$t$ witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Strongly super-Gaussian potential predicates -/

/-- A potential `h : ℝ → ℝ` is strongly super-Gaussian (SSG) if it is convex and antitone on
`[0, ∞)` and `C²` on `(0, ∞)`. -/
def IsSuperGaussianPotential (h : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ici 0) h ∧ AntitoneOn h (Ici 0) ∧ ContDiffOn ℝ 2 h (Ioi 0)

/-- Unfolding identity for `IsSuperGaussianPotential`. -/
theorem isSuperGaussianPotential_def :
    IsSuperGaussianPotential =
      fun h ↦ ConvexOn ℝ (Ici 0) h ∧ AntitoneOn h (Ici 0) ∧ ContDiffOn ℝ 2 h (Ioi 0) := by
  rfl

/-- Characterization of `IsSuperGaussianPotential`. -/
@[simp]
theorem isSuperGaussianPotential_iff (h : ℝ → ℝ) :
    IsSuperGaussianPotential h ↔
      ConvexOn ℝ (Ici 0) h ∧ AntitoneOn h (Ici 0) ∧ ContDiffOn ℝ 2 h (Ioi 0) := by
  rfl

/-- A potential `h : ℝ → ℝ` is a regular strongly super-Gaussian potential if it is `C³` on
`(0, ∞)` with derivatives up to order `3` continuous on `[0, ∞)`, strictly antitone on `[0, ∞)`
tending to `-∞` at `+∞`, and strictly positive second derivative on `(0, ∞)`. -/
def IsRegularSuperGaussianPotential (h : ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 3 h (Ioi 0) ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn (deriv h) (Ici 0) ∧
    ContinuousOn (deriv (deriv h)) (Ici 0) ∧
    ContinuousOn (deriv (deriv (deriv h))) (Ici 0)) ∧
  (StrictAntiOn h (Ici 0) ∧ Tendsto h atTop atBot) ∧
  (∀ t : ℝ, 0 < t → 0 < deriv (deriv h) t)

/-- Unfolding identity for `IsRegularSuperGaussianPotential`. -/
theorem isRegularSuperGaussianPotential_def :
    IsRegularSuperGaussianPotential = fun h ↦
      (ContDiffOn ℝ 3 h (Ioi 0) ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn (deriv h) (Ici 0) ∧
        ContinuousOn (deriv (deriv h)) (Ici 0) ∧
        ContinuousOn (deriv (deriv (deriv h))) (Ici 0)) ∧
      (StrictAntiOn h (Ici 0) ∧ Tendsto h atTop atBot) ∧
      (∀ t : ℝ, 0 < t → 0 < deriv (deriv h) t) := by
  rfl

/-- Characterization of `IsRegularSuperGaussianPotential`. -/
@[simp]
theorem isRegularSuperGaussianPotential_iff (h : ℝ → ℝ) :
    IsRegularSuperGaussianPotential h ↔
      (ContDiffOn ℝ 3 h (Ioi 0) ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn (deriv h) (Ici 0) ∧
        ContinuousOn (deriv (deriv h)) (Ici 0) ∧
        ContinuousOn (deriv (deriv (deriv h))) (Ici 0)) ∧
      (StrictAntiOn h (Ici 0) ∧ Tendsto h atTop atBot) ∧
      (∀ t : ℝ, 0 < t → 0 < deriv (deriv h) t) := by
  rfl

namespace IsRegularSuperGaussianPotential

variable {h : ℝ → ℝ}

/-- A regular SSG potential is `C³` on `(0, ∞)`. -/
theorem contDiffOn (hh : IsRegularSuperGaussianPotential h) : ContDiffOn ℝ 3 h (Ioi 0) :=
  hh.1.1

/-- A regular SSG potential is continuous on `[0, ∞)`. -/
theorem continuousOn (hh : IsRegularSuperGaussianPotential h) : ContinuousOn h (Ici 0) :=
  hh.1.2.1

/-- The first derivative of a regular SSG potential is continuous on `[0, ∞)`. -/
theorem continuousOn_deriv (hh : IsRegularSuperGaussianPotential h) :
    ContinuousOn (deriv h) (Ici 0) :=
  hh.1.2.2.1

/-- The second derivative of a regular SSG potential is continuous on `[0, ∞)`. -/
theorem continuousOn_deriv_deriv (hh : IsRegularSuperGaussianPotential h) :
    ContinuousOn (deriv (deriv h)) (Ici 0) :=
  hh.1.2.2.2.1

/-- The third derivative of a regular SSG potential is continuous on `[0, ∞)`. -/
theorem continuousOn_deriv_deriv_deriv (hh : IsRegularSuperGaussianPotential h) :
    ContinuousOn (deriv (deriv (deriv h))) (Ici 0) :=
  hh.1.2.2.2.2

/-- A regular SSG potential is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn (hh : IsRegularSuperGaussianPotential h) : StrictAntiOn h (Ici 0) :=
  hh.2.1.1

/-- A regular SSG potential is antitone on `[0, ∞)`. -/
theorem antitoneOn (hh : IsRegularSuperGaussianPotential h) : AntitoneOn h (Ici 0) :=
  hh.strictAntiOn.antitoneOn

/-- A regular SSG potential diverges to `-∞` at `+∞`. -/
theorem tendsto_atBot (hh : IsRegularSuperGaussianPotential h) : Tendsto h atTop atBot :=
  hh.2.1.2

/-- A regular SSG potential has strictly positive second derivative on `(0, ∞)`. -/
theorem secondDeriv_pos (hh : IsRegularSuperGaussianPotential h) :
    ∀ t : ℝ, 0 < t → 0 < deriv (deriv h) t :=
  hh.2.2

/-- A regular SSG potential is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn (hh : IsRegularSuperGaussianPotential h) :
    StrictConvexOn ℝ (Ici 0) h := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hh.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  simpa [Function.iterate_succ, Function.iterate_zero] using hh.secondDeriv_pos x hx

/-- A regular SSG potential is convex on `[0, ∞)`. -/
theorem convexOn (hh : IsRegularSuperGaussianPotential h) : ConvexOn ℝ (Ici 0) h :=
  hh.strictConvexOn.convexOn

/-- Every regular SSG potential is an SSG potential. -/
theorem isSuperGaussianPotential (hh : IsRegularSuperGaussianPotential h) :
    IsSuperGaussianPotential h :=
  ⟨hh.convexOn, hh.antitoneOn, hh.contDiffOn.of_le (by norm_num)⟩

end IsRegularSuperGaussianPotential

/-- A potential `h : ℝ → ℝ` has `K`-Lipschitz squared composition if `0 < K` and `t ↦ h (t ^ 2)`
is globally `K`-Lipschitz on `ℝ`. -/
def HasLipschitzSqPotential (h : ℝ → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ LipschitzWith (Real.toNNReal K) (fun t : ℝ ↦ h (t ^ 2))

/-- Unfolding identity for `HasLipschitzSqPotential`. -/
theorem hasLipschitzSqPotential_def :
    HasLipschitzSqPotential =
      fun h K ↦ 0 < K ∧ LipschitzWith (Real.toNNReal K) (fun t : ℝ ↦ h (t ^ 2)) := by
  rfl

/-- Characterization of `HasLipschitzSqPotential`. -/
@[simp]
theorem hasLipschitzSqPotential_iff (h : ℝ → ℝ) (K : ℝ) :
    HasLipschitzSqPotential h K ↔
      0 < K ∧ LipschitzWith (Real.toNNReal K) (fun t : ℝ ↦ h (t ^ 2)) := by
  rfl

/-! ### Tangent minorizer slope, intercept, calculus, and convex duality -/

/-- The quadratic tangent slope `A(t) = h'(t^2)` associated with a potential `h`. -/
noncomputable def tangentSlope (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv h (t ^ 2)

/-- Unfolding identity for `tangentSlope`. -/
theorem tangentSlope_def (h : ℝ → ℝ) : tangentSlope h = fun t ↦ deriv h (t ^ 2) := by
  rfl

/-- Evaluation of `tangentSlope`. -/
@[simp]
theorem tangentSlope_apply (h : ℝ → ℝ) (t : ℝ) : tangentSlope h t = deriv h (t ^ 2) := by
  rfl

/-- Symmetry of `tangentSlope` under sign flip. -/
theorem tangentSlope_neg (h : ℝ → ℝ) (t : ℝ) : tangentSlope h (-t) = tangentSlope h t := by
  simp [tangentSlope_apply]

/-- The quadratic tangent intercept `γ(t) = h(t^2) - t^2 h'(t^2)` associated with a potential
`h`. -/
noncomputable def tangentIntercept (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  h (t ^ 2) - t ^ 2 * deriv h (t ^ 2)

/-- Unfolding identity for `tangentIntercept`. -/
theorem tangentIntercept_def (h : ℝ → ℝ) :
    tangentIntercept h = fun t ↦ h (t ^ 2) - t ^ 2 * deriv h (t ^ 2) := by
  rfl

/-- Evaluation of `tangentIntercept`. -/
@[simp]
theorem tangentIntercept_apply (h : ℝ → ℝ) (t : ℝ) :
    tangentIntercept h t = h (t ^ 2) - t ^ 2 * deriv h (t ^ 2) := by
  rfl

/-- Symmetry of `tangentIntercept` under sign flip. -/
theorem tangentIntercept_neg (h : ℝ → ℝ) (t : ℝ) :
    tangentIntercept h (-t) = tangentIntercept h t := by
  simp [tangentIntercept_apply]

/-- For a potential antitone on `[0, ∞)` and differentiable at `t ^ 2`, the tangent slope is
nonpositive. -/
theorem tangentSlope_nonpos {h : ℝ → ℝ} (hanti : AntitoneOn h (Ici 0)) {t : ℝ}
    (hdiff : DifferentiableAt ℝ h (t ^ 2)) : tangentSlope h t ≤ 0 := by
  rw [tangentSlope_apply]
  have hlim :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * (h (t ^ 2 + ε) - h (t ^ 2))) (𝓝[>] 0) (𝓝 (deriv h (t ^ 2))) := by
    have hsub : Ioi (t ^ 2) ⊆ ({t ^ 2} : Set ℝ)ᶜ := fun x hx hxeq ↦
      ne_of_gt (show t ^ 2 < x from hx) hxeq
    have hd := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono (t ^ 2) hsub)
    have hcomp : Tendsto (fun ε : ℝ ↦ t ^ 2 + ε) (𝓝[>] 0) (𝓝[>] (t ^ 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hadd : Tendsto (fun ε : ℝ ↦ t ^ 2 + ε) (𝓝 (0 : ℝ)) (𝓝 (t ^ 2 + 0)) :=
          tendsto_const_nhds.add tendsto_id
        simpa using hadd.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε
        exact lt_add_of_pos_right (t ^ 2) hε0
    have h1 := hd.comp hcomp
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [slope_def_field, div_eq_inv_mul]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hle : h (t ^ 2 + ε) ≤ h (t ^ 2) :=
    hanti ht2 (show (0 : ℝ) ≤ t ^ 2 + ε by linarith) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε0.le) (sub_nonpos.mpr hle)

/-- Derivative of `tangentSlope h` at `t` via the chain rule. -/
theorem hasDerivAt_tangentSlope {h : ℝ → ℝ} {t d₂ : ℝ}
    (hd : HasDerivAt (deriv h) d₂ (t ^ 2)) :
    HasDerivAt (tangentSlope h) (2 * t * d₂) t := by
  rw [tangentSlope_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hcomp : HasDerivAt (deriv h ∘ fun s : ℝ ↦ s ^ 2) (d₂ * (2 * t)) t :=
    HasDerivAt.comp t hd hsq
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hcomp

/-- Derivative of `tangentIntercept h` at `t`. -/
theorem hasDerivAt_tangentIntercept {h : ℝ → ℝ} {t d₂ : ℝ}
    (h₁ : HasDerivAt h (deriv h (t ^ 2)) (t ^ 2))
    (h₂ : HasDerivAt (deriv h) d₂ (t ^ 2)) :
    HasDerivAt (tangentIntercept h) (-(t ^ 2) * (2 * t * d₂)) t := by
  rw [tangentIntercept_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hcomp₁ : HasDerivAt (fun s : ℝ ↦ h (s ^ 2)) (deriv h (t ^ 2) * (2 * t)) t :=
    HasDerivAt.comp t h₁ hsq
  have hcomp₂ : HasDerivAt (fun s : ℝ ↦ deriv h (s ^ 2)) (2 * t * d₂) t := by
    simpa [tangentSlope_def] using hasDerivAt_tangentSlope h₂
  have hprod := hsq.mul hcomp₂
  convert hcomp₁.sub hprod using 1
  ring

/-- The envelope identity `γ'(t) = -t^2 A'(t)` relating the derivatives of the tangent intercept
and tangent slope. -/
theorem deriv_tangentIntercept_eq_neg_sq_mul_deriv_tangentSlope {h : ℝ → ℝ} {t : ℝ}
    (h₁ : DifferentiableAt ℝ h (t ^ 2)) (h₂ : DifferentiableAt ℝ (deriv h) (t ^ 2)) :
    deriv (tangentIntercept h) t = -(t ^ 2) * deriv (tangentSlope h) t := by
  rw [(hasDerivAt_tangentIntercept h₁.hasDerivAt h₂.hasDerivAt).deriv,
    (hasDerivAt_tangentSlope h₂.hasDerivAt).deriv]

/-- Exact contact of the log-scale tangent minorizer at `z = ξ`. -/
theorem tangentMinorizer_log_self (h : ℝ → ℝ) (ξ : ℝ) :
    tangentSlope h ξ * ξ ^ 2 + tangentIntercept h ξ = h (ξ ^ 2) := by
  rw [tangentSlope_apply, tangentIntercept_apply]
  ring

/-- Convex-duality first-order tangent inequality on `[0, ∞)` applied to squared arguments. -/
theorem tangentMinorizer_log_le {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) h) {ξ : ℝ}
    (hdiff : DifferentiableAt ℝ h (ξ ^ 2)) (z : ℝ) :
    tangentSlope h ξ * z ^ 2 + tangentIntercept h ξ ≤ h (z ^ 2) := by
  rw [tangentSlope_apply, tangentIntercept_apply]
  set u : ℝ := ξ ^ 2
  set v : ℝ := z ^ 2
  have hu : u ∈ Ici (0 : ℝ) := sq_nonneg ξ
  have hv : v ∈ Ici (0 : ℝ) := sq_nonneg z
  have hsub : deriv h u * (v - u) ≤ h v - h u := by
    by_cases hvu : v = u
    · simp [hvu]
    · have hlim :
          Tendsto (fun θ : ℝ ↦ (h (u + θ * (v - u)) - h u) / θ) (𝓝[>] 0)
            (𝓝 (deriv h u * (v - u))) := by
        have hlin : HasDerivAt (fun θ : ℝ ↦ u + θ * (v - u)) (v - u) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u
          simpa using h1
        have hdiff0 : HasDerivAt h (deriv h u) (u + (0 : ℝ) * (v - u)) := by
          have h0 : u + (0 : ℝ) * (v - u) = u := by ring
          rw [h0]
          exact hdiff.hasDerivAt
        have hcomp : HasDerivAt (fun θ : ℝ ↦ h (u + θ * (v - u))) (deriv h u * (v - u)) 0 :=
          HasDerivAt.comp (0 : ℝ) hdiff0 hlin
        have hsub0 : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx hxeq ↦
          ne_of_gt (show (0 : ℝ) < x from hx) hxeq
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub0)
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with θ _
        simp [slope_def_field]
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
      have hθ0 : 0 < θ := hθ.1
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
      have hcomb : (1 - θ) • u + θ • v = u + θ * (v - u) := by
        simp only [smul_eq_mul]
        ring
      have hcv := hconv.2 hu hv hθ1 hθ0.le (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ hθ0]
      linarith
  linarith

/-- Strict-convexity characterization of exact contact for the log-scale tangent minorizer:
equality holds if and only if `|z| = ξ` (for `0 ≤ ξ`). -/
theorem tangentMinorizer_log_eq_iff {h : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Ici 0) h) {ξ : ℝ}
    (hdiff : DifferentiableAt ℝ h (ξ ^ 2)) (hξ : 0 ≤ ξ) (z : ℝ) :
    tangentSlope h ξ * z ^ 2 + tangentIntercept h ξ = h (z ^ 2) ↔ |z| = ξ := by
  constructor
  · intro heq
    by_contra hne
    have hsq_ne : z ^ 2 ≠ ξ ^ 2 := by
      intro hsq
      apply hne
      have habs : |z| = |ξ| := by
        have h1 := congrArg Real.sqrt hsq
        simpa [Real.sqrt_sq_eq_abs] using h1
      rwa [abs_of_nonneg hξ] at habs
    set u : ℝ := ξ ^ 2
    set v : ℝ := z ^ 2
    have hu : u ∈ Ici (0 : ℝ) := sq_nonneg ξ
    have hv : v ∈ Ici (0 : ℝ) := sq_nonneg z
    set m : ℝ := (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v
    have hm0 : 0 ≤ m := by positivity
    have hstrict : h m < (1 / 2 : ℝ) * h u + (1 / 2 : ℝ) * h v := by
      simpa [m, smul_eq_mul] using hconv.2 hu hv (Ne.symm hsq_ne) (by norm_num) (by norm_num)
        (by norm_num)
    have hle := tangentMinorizer_log_le hconv.convexOn hdiff (Real.sqrt m)
    rw [Real.sq_sqrt hm0, tangentSlope_apply, tangentIntercept_apply] at hle
    rw [tangentSlope_apply, tangentIntercept_apply] at heq
    have hmid : deriv h u * (m - u) ≤ h m - h u := by linarith
    have hvu : m - u = (v - u) / 2 := by simp only [m]; ring
    rw [hvu] at hmid
    linarith
  · intro habs
    have hsq : z ^ 2 = ξ ^ 2 := by
      rw [← sq_abs z, habs]
    rw [hsq]
    exact tangentMinorizer_log_self h ξ

/-! ### General strongly super-Gaussian likelihood and tangent minorizer -/

/-- General strongly super-Gaussian likelihood kernel
`L(ζ) = r * exp(s * ζ + t * h(ζ^2))`. -/
noncomputable def ssgLikelihood (h : ℝ → ℝ) (r s t ζ : ℝ) : ℝ :=
  r * Real.exp (s * ζ + t * h (ζ ^ 2))

/-- Unfolding identity for `ssgLikelihood`. -/
theorem ssgLikelihood_def (h : ℝ → ℝ) :
    ssgLikelihood h = fun r s t ζ ↦ r * Real.exp (s * ζ + t * h (ζ ^ 2)) := by
  rfl

/-- Evaluation of `ssgLikelihood`. -/
@[simp]
theorem ssgLikelihood_apply (h : ℝ → ℝ) (r s t ζ : ℝ) :
    ssgLikelihood h r s t ζ = r * Real.exp (s * ζ + t * h (ζ ^ 2)) := by
  rfl

/-- Positivity of `ssgLikelihood` for `0 < r`. -/
theorem ssgLikelihood_pos (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (s t ζ : ℝ) :
    0 < ssgLikelihood h r s t ζ := by
  rw [ssgLikelihood_apply]
  exact mul_pos hr (Real.exp_pos _)

/-- Gaussian-form quadratic tangent minorizer of `ssgLikelihood` around `ξ`:
`M(ζ; ξ) = r * exp(s * ζ + t * A(ξ) * ζ^2 + t * γ(ξ))`. -/
noncomputable def ssgTangentMinorizer (h : ℝ → ℝ) (r s t ζ ξ : ℝ) : ℝ :=
  r * Real.exp (s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ)

/-- Unfolding identity for `ssgTangentMinorizer`. -/
theorem ssgTangentMinorizer_def (h : ℝ → ℝ) :
    ssgTangentMinorizer h = fun r s t ζ ξ ↦
      r * Real.exp (s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ) := by
  rfl

/-- Evaluation of `ssgTangentMinorizer`. -/
@[simp]
theorem ssgTangentMinorizer_apply (h : ℝ → ℝ) (r s t ζ ξ : ℝ) :
    ssgTangentMinorizer h r s t ζ ξ =
      r * Real.exp (s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ) := by
  rfl

/-- Positivity of `ssgTangentMinorizer` for `0 < r`. -/
theorem ssgTangentMinorizer_pos (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (s t ζ ξ : ℝ) :
    0 < ssgTangentMinorizer h r s t ζ ξ := by
  rw [ssgTangentMinorizer_apply]
  exact mul_pos hr (Real.exp_pos _)

/-- Exact contact of `ssgTangentMinorizer` with `ssgLikelihood` whenever `|ζ| = ξ`. -/
theorem ssgTangentMinorizer_self (h : ℝ → ℝ) (r s t : ℝ) {ζ ξ : ℝ} (hζ : |ζ| = ξ) :
    ssgTangentMinorizer h r s t ζ ξ = ssgLikelihood h r s t ζ := by
  have hsq : ζ ^ 2 = ξ ^ 2 := by
    rw [← sq_abs ζ, hζ]
  rw [ssgTangentMinorizer_apply, ssgLikelihood_apply]
  congr 2
  have hself := tangentMinorizer_log_self h ξ
  rw [← hsq] at hself
  calc
    s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ
        = s * ζ + t * (tangentSlope h ξ * ζ ^ 2 + tangentIntercept h ξ) := by ring
    _ = s * ζ + t * h (ζ ^ 2) := by rw [hself]

/-- Global minorization `ssgTangentMinorizer ≤ ssgLikelihood` for convex potentials on `[0, ∞)`
with `0 ≤ r` and `0 ≤ t`. -/
theorem ssgTangentMinorizer_le_ssgLikelihood {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) h)
    {r s t ζ ξ : ℝ} (hdiff : DifferentiableAt ℝ h (ξ ^ 2)) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ssgTangentMinorizer h r s t ζ ξ ≤ ssgLikelihood h r s t ζ := by
  rw [ssgTangentMinorizer_apply, ssgLikelihood_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr
  have hle := tangentMinorizer_log_le hconv hdiff ζ
  have hmul : t * (tangentSlope h ξ * ζ ^ 2 + tangentIntercept h ξ) ≤ t * h (ζ ^ 2) :=
    mul_le_mul_of_nonneg_left hle ht
  linarith

/-- Strict-convexity contact characterization: `ssgTangentMinorizer = ssgLikelihood` if and only
if `|ζ| = ξ` (when `0 < r`, `0 < t`, and `0 ≤ ξ`). -/
theorem ssgTangentMinorizer_eq_ssgLikelihood_iff {h : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Ici 0) h)
    {r s t ζ ξ : ℝ} (hdiff : DifferentiableAt ℝ h (ξ ^ 2)) (hr : 0 < r) (ht : 0 < t)
    (hξ : 0 ≤ ξ) :
    ssgTangentMinorizer h r s t ζ ξ = ssgLikelihood h r s t ζ ↔ |ζ| = ξ := by
  rw [ssgTangentMinorizer_apply, ssgLikelihood_apply, mul_right_inj' hr.ne', Real.exp_eq_exp]
  have hlin :
      s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ = s * ζ + t * h (ζ ^ 2) ↔
        tangentSlope h ξ * ζ ^ 2 + tangentIntercept h ξ = h (ζ ^ 2) := by
    constructor
    · intro heq
      have h1 : t * (tangentSlope h ξ * ζ ^ 2 + tangentIntercept h ξ) = t * h (ζ ^ 2) := by
        linarith
      exact mul_left_cancel₀ ht.ne' h1
    · intro heq
      calc
        s * ζ + t * tangentSlope h ξ * ζ ^ 2 + t * tangentIntercept h ξ
            = s * ζ + t * (tangentSlope h ξ * ζ ^ 2 + tangentIntercept h ξ) := by ring
        _ = s * ζ + t * h (ζ ^ 2) := by rw [heq]
  exact hlin.trans (tangentMinorizer_log_eq_iff hconv hdiff hξ ζ)

/-! ### Canonical strongly super-Gaussian potentials -/

/-- The Laplace potential `h(t) = -√t`. -/
noncomputable def laplacePotential (t : ℝ) : ℝ :=
  -Real.sqrt t

/-- Unfolding identity for `laplacePotential`. -/
theorem laplacePotential_def : laplacePotential = fun t ↦ -Real.sqrt t := by
  rfl

/-- Evaluation of `laplacePotential`. -/
@[simp]
theorem laplacePotential_apply (t : ℝ) : laplacePotential t = -Real.sqrt t := by
  rfl

/-- Evaluation of `laplacePotential` on a square: `laplacePotential (z ^ 2) = -|z|`. -/
theorem laplacePotential_sq (z : ℝ) : laplacePotential (z ^ 2) = -|z| := by
  rw [laplacePotential_apply, Real.sqrt_sq_eq_abs]

/-- The Laplace potential is strongly super-Gaussian. -/
theorem isSuperGaussianPotential_laplacePotential :
    IsSuperGaussianPotential laplacePotential := by
  refine ⟨?_, ?_, ?_⟩
  · have hstrict : StrictConvexOn ℝ (Ici 0) laplacePotential := by
      refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
        Real.continuous_sqrt.neg.continuousOn ?_
      intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := hx
      have hd1 : ∀ y ∈ Ioi (0 : ℝ),
          deriv laplacePotential y = -(2 * Real.sqrt y)⁻¹ := by
        intro y hy
        rw [laplacePotential_def]
        simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt hy)).neg.deriv
      have hd2 : HasDerivAt (fun y : ℝ ↦ -(2 * Real.sqrt y)⁻¹)
          ((4 * Real.sqrt x * x)⁻¹) x := by
        have hsqrt := Real.hasDerivAt_sqrt hxpos.ne'
        have hmul : HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (2 * (1 / (2 * Real.sqrt x))) x :=
          hsqrt.const_mul 2
        have hinv := hmul.inv (by positivity)
        have hneg := hinv.neg
        convert hneg using 1
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
        field_simp
        nlinarith [hsq]
      have hderiv_eq : deriv (deriv laplacePotential) x = (4 * Real.sqrt x * x)⁻¹ := by
        have hEq : deriv laplacePotential =ᶠ[𝓝 x] fun y ↦ -(2 * Real.sqrt y)⁻¹ := by
          filter_upwards [isOpen_Ioi.mem_nhds hxpos] with y hy
          exact hd1 y hy
        rw [hEq.deriv_eq, hd2.deriv]
      simpa [Function.iterate_succ, Function.iterate_zero, hderiv_eq] using
        (by positivity : 0 < (4 * Real.sqrt x * x)⁻¹)
    exact hstrict.convexOn
  · intro x _ y _ hxy
    simp only [laplacePotential_apply, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt hxy
  · rw [laplacePotential_def]
    refine ContDiffOn.neg ?_
    intro x hx
    exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt

/-- The Student-$t$ potential `h_ν(t) = -((ν + 1) / 2) * log (1 + t / ν)`. -/
noncomputable def studentTPotential (ν t : ℝ) : ℝ :=
  -((ν + 1) / 2) * Real.log (1 + t / ν)

/-- Unfolding identity for `studentTPotential`. -/
theorem studentTPotential_def (ν : ℝ) :
    studentTPotential ν = fun t ↦ -((ν + 1) / 2) * Real.log (1 + t / ν) := by
  rfl

/-- Evaluation of `studentTPotential`. -/
@[simp]
theorem studentTPotential_apply (ν t : ℝ) :
    studentTPotential ν t = -((ν + 1) / 2) * Real.log (1 + t / ν) := by
  rfl

/-- Evaluation of `studentTPotential` on a square. -/
theorem studentTPotential_sq (ν z : ℝ) :
    studentTPotential ν (z ^ 2) = -((ν + 1) / 2) * Real.log (1 + z ^ 2 / ν) := by
  rfl

private lemma studentTPotential_hasDerivAt {ν t : ℝ} (hν : 0 < ν) (ht : -ν < t) :
    HasDerivAt (studentTPotential ν) (-((ν + 1) / 2) / (ν + t)) t := by
  have hpos : 0 < ν + t := by linarith
  have harg : 0 < 1 + t / ν := by
    have : 1 + t / ν = (ν + t) / ν := by field_simp
    rw [this]
    positivity
  rw [studentTPotential_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / ν) (1 / ν) t := by
    simpa using ((hasDerivAt_id t).div_const ν).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s / ν)) ((1 / ν) / (1 + t / ν)) t :=
    hlin.log harg.ne'
  convert hlog.const_mul (-((ν + 1) / 2)) using 1
  field_simp

private lemma studentTPotential_deriv_eq {ν t : ℝ} (hν : 0 < ν) (ht : -ν < t) :
    deriv (studentTPotential ν) t = -((ν + 1) / 2) / (ν + t) :=
  (studentTPotential_hasDerivAt hν ht).deriv

private lemma studentTPotential_deriv2_eq {ν t : ℝ} (hν : 0 < ν) (ht : -ν < t) :
    deriv (deriv (studentTPotential ν)) t = ((ν + 1) / 2) / (ν + t) ^ 2 := by
  have hpos : 0 < ν + t := by linarith
  have hEq : deriv (studentTPotential ν) =ᶠ[𝓝 t] fun s ↦ -((ν + 1) / 2) / (ν + s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (-ν) from ht)] with s hs
    exact studentTPotential_deriv_eq hν hs
  rw [hEq.deriv_eq]
  have hden : HasDerivAt (fun s : ℝ ↦ ν + s) 1 t := (hasDerivAt_id t).const_add ν
  have hdiv := (hasDerivAt_const t (-((ν + 1) / 2))).div hden hpos.ne'
  convert hdiv.deriv using 1
  ring

private lemma studentTPotential_deriv3_eq {ν t : ℝ} (hν : 0 < ν) (ht : -ν < t) :
    deriv (deriv (deriv (studentTPotential ν))) t = -(ν + 1) / (ν + t) ^ 3 := by
  have hpos : 0 < ν + t := by linarith
  have hEq : deriv (deriv (studentTPotential ν)) =ᶠ[𝓝 t]
      fun s ↦ ((ν + 1) / 2) / (ν + s) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (-ν) from ht)] with s hs
    exact studentTPotential_deriv2_eq hν hs
  rw [hEq.deriv_eq]
  have hden : HasDerivAt (fun s : ℝ ↦ (ν + s) ^ 2) (2 * (ν + t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ν + s) 1 t := (hasDerivAt_id t).const_add ν
    have hpow : HasDerivAt (fun s : ℝ ↦ (ν + s) ^ 2) (2 * (ν + t) ^ (2 - 1) * 1) t :=
      hlin.pow 2
    simpa using hpow
  have hdiv := (hasDerivAt_const t ((ν + 1) / 2)).div hden (pow_ne_zero 2 hpos.ne')
  convert hdiv.deriv using 1
  field_simp
  ring

/-- For every degree of freedom `ν > 0`, the Student-$t$ potential is a regular strongly
super-Gaussian potential. -/
theorem isRegularSuperGaussianPotential_studentTPotential {ν : ℝ} (hν : 0 < ν) :
    IsRegularSuperGaussianPotential (studentTPotential ν) := by
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-ν) := fun t ht ↦ by
    have ht0 : (0 : ℝ) ≤ t := ht
    change -ν < t
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [studentTPotential_def]
    refine ContDiffOn.mul contDiffOn_const ?_
    refine ContDiffOn.log ?_ ?_
    · exact contDiffOn_const.add (contDiffOn_id.div_const ν)
    · intro x hx
      have hx0 : 0 < x := hx
      have : 0 < 1 + x / ν := by positivity
      exact this.ne'
  · rw [studentTPotential_def]
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · exact continuousOn_const.add (continuousOn_id.div_const ν)
    · intro x hx
      have hx0 : 0 ≤ x := hx
      have : 0 < 1 + x / ν := by positivity
      exact this.ne'
  · have hcont : ContinuousOn (fun s : ℝ ↦ -((ν + 1) / 2) / (ν + s)) (Ici 0) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun s hs ↦ by
        have hs0 : 0 ≤ s := hs
        linarith)
    exact hcont.congr fun s hs ↦ studentTPotential_deriv_eq hν (hsub hs)
  · have hcont : ContinuousOn (fun s : ℝ ↦ ((ν + 1) / 2) / (ν + s) ^ 2) (Ici 0) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) (fun s hs ↦ by
        have hs0 : 0 ≤ s := hs
        positivity)
    exact hcont.congr fun s hs ↦ studentTPotential_deriv2_eq hν (hsub hs)
  · have hcont : ContinuousOn (fun s : ℝ ↦ -(ν + 1) / (ν + s) ^ 3) (Ici 0) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3) (fun s hs ↦ by
        have hs0 : 0 ≤ s := hs
        positivity)
    exact hcont.congr fun s hs ↦ studentTPotential_deriv3_eq hν (hsub hs)
  · intro x hx y hy hxy
    simp only [studentTPotential_apply]
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x / ν := by positivity
    have hlt : 1 + x / ν < 1 + y / ν := by
      have : x / ν < y / ν := div_lt_div_of_pos_right hxy hν
      linarith
    have hlog : Real.log (1 + x / ν) < Real.log (1 + y / ν) := Real.log_lt_log h1 hlt
    have hc : -((ν + 1) / 2) < 0 := by linarith
    exact mul_lt_mul_of_neg_left hlog hc
  · rw [studentTPotential_def]
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t / ν) atTop atTop := by
      have hdiv : Tendsto (fun t : ℝ ↦ t / ν) atTop atTop :=
        tendsto_id.atTop_div_const hν
      exact tendsto_atTop_add_const_left atTop (1 : ℝ) hdiv
    have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + t / ν)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    have hc : -((ν + 1) / 2) < 0 := by linarith
    exact h2.const_mul_atTop_of_neg hc
  · intro t ht
    rw [studentTPotential_deriv2_eq hν (by linarith)]
    positivity

/-- For every `ν > 0`, the Student-$t$ potential is strongly super-Gaussian. -/
theorem isSuperGaussianPotential_studentTPotential {ν : ℝ} (hν : 0 < ν) :
    IsSuperGaussianPotential (studentTPotential ν) :=
  (isRegularSuperGaussianPotential_studentTPotential hν).isSuperGaussianPotential

/-- For every `ν > 0`, the squared Student-$t$ potential `t ↦ studentTPotential ν (t ^ 2)` is
globally Lipschitz with sharp constant `(ν + 1) / (2 * √ν)`. -/
theorem hasLipschitzSqPotential_studentTPotential {ν : ℝ} (hν : 0 < ν) :
    HasLipschitzSqPotential (studentTPotential ν) ((ν + 1) / (2 * Real.sqrt ν)) := by
  have hK : 0 < (ν + 1) / (2 * Real.sqrt ν) := by positivity
  refine ⟨hK, ?_⟩
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ studentTPotential ν (s ^ 2))
      (-(ν + 1) * t / (ν + t ^ 2)) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have ht : -ν < t ^ 2 := by nlinarith [sq_nonneg t]
    have hcomp : HasDerivAt (fun s : ℝ ↦ studentTPotential ν (s ^ 2))
        (-((ν + 1) / 2) / (ν + t ^ 2) * (2 * t)) t := by
      have hc : HasDerivAt (studentTPotential ν ∘ fun s : ℝ ↦ s ^ 2)
          (-((ν + 1) / 2) / (ν + t ^ 2) * (2 * t)) t :=
        HasDerivAt.comp t (studentTPotential_hasDerivAt hν ht) hsq
      simpa [Function.comp_def] using hc
    convert hcomp using 1
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) (fun t ↦ ?_)
  rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK.le,
    Real.norm_eq_abs]
  have hden : 0 < ν + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < ν + 1)]
  have hamgm : 2 * Real.sqrt ν * |t| ≤ ν + t ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt ν - |t|) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- The logistic SSG potential `h(t) = -log (2 * cosh (√t / 2))`. -/
noncomputable def logisticPotential (t : ℝ) : ℝ :=
  -Real.log (2 * Real.cosh (Real.sqrt t / 2))

/-- Unfolding identity for `logisticPotential`. -/
theorem logisticPotential_def :
    logisticPotential = fun t ↦ -Real.log (2 * Real.cosh (Real.sqrt t / 2)) := by
  rfl

/-- Evaluation of `logisticPotential`. -/
@[simp]
theorem logisticPotential_apply (t : ℝ) :
    logisticPotential t = -Real.log (2 * Real.cosh (Real.sqrt t / 2)) := by
  rfl

/-- Exponential identity connecting the logistic SSG potential to the standard Bernoulli / binomial
logistic likelihood `exp(a * z) / (1 + exp z) ^ b`. -/
theorem exp_logisticPotential_sq_eq (a b z : ℝ) :
    Real.exp ((a - b / 2) * z + b * logisticPotential (z ^ 2)) =
      Real.exp (a * z) / (1 + Real.exp z) ^ b := by
  rw [logisticPotential_apply, Real.sqrt_sq_eq_abs]
  have hcosh_abs : Real.cosh (|z| / 2) = Real.cosh (z / 2) := by
    rw [show |z| / 2 = |z / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      Real.cosh_abs]
  rw [hcosh_abs]
  have h2cosh : 2 * Real.cosh (z / 2) = Real.exp (-(z / 2)) * (1 + Real.exp z) := by
    rw [Real.cosh_eq]
    have hsum : Real.exp (-(z / 2)) * Real.exp z = Real.exp (z / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [mul_add (Real.exp (-(z / 2))) 1 (Real.exp z)]
  have hpos : 0 < 1 + Real.exp z := by positivity
  have hlog : Real.log (2 * Real.cosh (z / 2)) = -(z / 2) + Real.log (1 + Real.exp z) := by
    rw [h2cosh, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  rw [hlog, Real.rpow_def_of_pos hpos, ← Real.exp_sub]
  congr 1
  ring

private lemma logisticPotential_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt logisticPotential
      (-(Real.sinh (Real.sqrt t / 2) / (4 * Real.sqrt t * Real.cosh (Real.sqrt t / 2)))) t := by
  rw [logisticPotential_def]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hhalf : HasDerivAt (fun s : ℝ ↦ Real.sqrt s / 2) ((1 / (2 * Real.sqrt t)) / 2) t :=
    hsqrt.div_const 2
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (Real.sqrt s / 2))
      (Real.sinh (Real.sqrt t / 2) * ((1 / (2 * Real.sqrt t)) / 2)) t := by
    simpa [Function.comp_def] using
      HasDerivAt.comp t (Real.hasDerivAt_cosh (Real.sqrt t / 2)) hhalf
  have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.cosh (Real.sqrt s / 2))
      (2 * (Real.sinh (Real.sqrt t / 2) * ((1 / (2 * Real.sqrt t)) / 2))) t :=
    hcosh.const_mul 2
  have hpos : 0 < 2 * Real.cosh (Real.sqrt t / 2) := by
    have := Real.cosh_pos (Real.sqrt t / 2)
    positivity
  have hlog := hmul.log hpos.ne'
  convert hlog.neg using 1
  have hsqp : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hcpos : 0 < Real.cosh (Real.sqrt t / 2) := Real.cosh_pos _
  field_simp
  ring

/-- The logistic potential is differentiable at every strictly positive argument. -/
theorem differentiableAt_logisticPotential {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ logisticPotential t :=
  (logisticPotential_hasDerivAt ht).differentiableAt

private lemma lt_sinh_mul_cosh {u : ℝ} (hu : 0 < u) : u < Real.sinh u * Real.cosh u := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ Real.sinh x * Real.cosh x - x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((Real.continuous_sinh.mul Real.continuous_cosh).sub continuous_id).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh y * Real.cosh y - y)
          (Real.cosh x * Real.cosh x + Real.sinh x * Real.sinh x - 1) x := by
        exact ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).sub (hasDerivAt_id x)
      rw [hd.deriv]
      have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      have hsp : 0 < Real.sinh x := by
        rw [Real.sinh_eq]
        have hx0 : 0 < x := hx
        have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
        linarith
      nlinarith
  have h0 : (0 : ℝ) ∈ Ici 0 := le_refl 0
  have hlt := hmono h0 hu.le hu
  simp only [Real.sinh_zero, Real.cosh_zero, mul_one, sub_self] at hlt
  linarith

/-- The logistic SSG potential is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_logisticPotential :
    StrictConvexOn ℝ (Ici 0) logisticPotential := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) ?_ ?_
  · rw [logisticPotential_def]
    refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
    · exact (continuous_const.mul
        (Real.continuous_cosh.comp (Real.continuous_sqrt.div_const 2))).continuousOn
    · intro x _
      have := Real.cosh_pos (Real.sqrt x / 2)
      positivity
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hx
    set u : ℝ := Real.sqrt x / 2
    have hu : 0 < u := by positivity
    have hEq : deriv logisticPotential =ᶠ[𝓝 x]
        fun s ↦ -(Real.sinh (Real.sqrt s / 2) /
          (8 * (Real.sqrt s / 2) * Real.cosh (Real.sqrt s / 2))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with s hs
      rw [(logisticPotential_hasDerivAt hs).deriv]
      ring
    have hφ : HasDerivAt (fun y : ℝ ↦ -(Real.sinh y / (8 * y * Real.cosh y)))
        ((Real.sinh u * Real.cosh u - u) / (8 * u ^ 2 * Real.cosh u ^ 2)) u := by
      have hden : HasDerivAt (fun y : ℝ ↦ 8 * y * Real.cosh y)
          (8 * Real.cosh u + 8 * u * Real.sinh u) u := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 8 * y) 8 u := by
          simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
        have hmul := h1.mul (Real.hasDerivAt_cosh u)
        convert hmul using 1
      have hcpos : 0 < Real.cosh u := Real.cosh_pos u
      have hdiv := (Real.hasDerivAt_sinh u).div hden (by positivity)
      convert hdiv.neg using 1
      have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
      field_simp
      nlinarith
    have hinner : HasDerivAt (fun s : ℝ ↦ Real.sqrt s / 2) ((1 / (2 * Real.sqrt x)) / 2) x :=
      (Real.hasDerivAt_sqrt hxpos.ne').div_const 2
    have hcomp := HasDerivAt.comp x hφ hinner
    have hd2 : deriv (deriv logisticPotential) x =
        ((Real.sinh u * Real.cosh u - u) / (8 * u ^ 2 * Real.cosh u ^ 2)) *
          ((1 / (2 * Real.sqrt x)) / 2) := by
      rw [hEq.deriv_eq]
      exact hcomp.deriv
    have hnum : 0 < Real.sinh u * Real.cosh u - u := sub_pos.mpr (lt_sinh_mul_cosh hu)
    have hcpos : 0 < Real.cosh u := Real.cosh_pos u
    simpa [Function.iterate_succ, Function.iterate_zero, hd2] using
      (by positivity :
        0 < ((Real.sinh u * Real.cosh u - u) / (8 * u ^ 2 * Real.cosh u ^ 2)) *
          ((1 / (2 * Real.sqrt x)) / 2))

/-- The logistic potential is strongly super-Gaussian. -/
theorem isSuperGaussianPotential_logisticPotential :
    IsSuperGaussianPotential logisticPotential := by
  refine ⟨strictConvexOn_logisticPotential.convexOn, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [logisticPotential_apply, neg_le_neg_iff]
    have hle : Real.sqrt x / 2 ≤ Real.sqrt y / 2 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hxy) (by norm_num)
    have hcosh : Real.cosh (Real.sqrt x / 2) ≤ Real.cosh (Real.sqrt y / 2) := by
      have hmono : MonotoneOn Real.cosh (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
          (fun z _ ↦ (Real.hasDerivAt_cosh z).differentiableAt.differentiableWithinAt)
          fun z hz ↦ by
            rw [interior_Ici] at hz
            rw [(Real.hasDerivAt_cosh z).deriv, Real.sinh_eq]
            have h1 : Real.exp (-z) ≤ Real.exp z :=
              Real.exp_le_exp.mpr (by linarith [show 0 < z from hz])
            linarith
      exact hmono (show (0 : ℝ) ≤ Real.sqrt x / 2 by positivity)
        (show (0 : ℝ) ≤ Real.sqrt y / 2 by positivity) hle
    exact Real.log_le_log (by have := Real.cosh_pos (Real.sqrt x / 2); positivity)
      (by linarith)
  · rw [logisticPotential_def]
    refine ContDiffOn.neg (ContDiffOn.log ?_ ?_)
    · refine ContDiffOn.mul contDiffOn_const ?_
      refine Real.contDiff_cosh.comp_contDiffOn (ContDiffOn.div_const ?_ 2)
      intro x hx
      exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
    · intro x _
      have := Real.cosh_pos (Real.sqrt x / 2)
      positivity

/-! ### Type I and Type II SSG likelihood kernels and Type I moments -/

/-- The Type I SSG partition function `Z(h) = ∫ exp(h(s^2)) ds`. -/
noncomputable def typeISsgPartition (h : ℝ → ℝ) : ℝ :=
  ∫ s : ℝ, Real.exp (h (s ^ 2))

/-- Unfolding identity for `typeISsgPartition`. -/
theorem typeISsgPartition_def :
    typeISsgPartition = fun h ↦ ∫ s : ℝ, Real.exp (h (s ^ 2)) := by
  rfl

/-- Evaluation of `typeISsgPartition`. -/
@[simp]
theorem typeISsgPartition_apply (h : ℝ → ℝ) :
    typeISsgPartition h = ∫ s : ℝ, Real.exp (h (s ^ 2)) := by
  rfl

/-- The Type I SSG partition function is always nonnegative. -/
theorem typeISsgPartition_nonneg (h : ℝ → ℝ) : 0 ≤ typeISsgPartition h :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The `k`-th absolute moment of the standardized Type I SSG density. -/
noncomputable def typeISsgMoment (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  (typeISsgPartition h)⁻¹ * ∫ s : ℝ, |s| ^ k * Real.exp (h (s ^ 2))

/-- Unfolding identity for `typeISsgMoment`. -/
theorem typeISsgMoment_def (h : ℝ → ℝ) :
    typeISsgMoment h =
      fun k ↦ (typeISsgPartition h)⁻¹ * ∫ s : ℝ, |s| ^ k * Real.exp (h (s ^ 2)) := by
  rfl

/-- Evaluation of `typeISsgMoment`. -/
@[simp]
theorem typeISsgMoment_apply (h : ℝ → ℝ) (k : ℕ) :
    typeISsgMoment h k = (typeISsgPartition h)⁻¹ * ∫ s : ℝ, |s| ^ k * Real.exp (h (s ^ 2)) := by
  rfl

/-- Every Type I SSG absolute moment is nonnegative. -/
theorem typeISsgMoment_nonneg (h : ℝ → ℝ) (k : ℕ) : 0 ≤ typeISsgMoment h k := by
  rw [typeISsgMoment_apply]
  refine mul_nonneg (inv_nonneg.mpr (typeISsgPartition_nonneg h)) ?_
  exact integral_nonneg fun s ↦ mul_nonneg (pow_nonneg (abs_nonneg s) k) (Real.exp_pos _).le

/-- Moment existence predicate for a Type I SSG potential `h` up to order `k`. -/
def HasTypeISsgMoments (h : ℝ → ℝ) (k : ℕ) : Prop :=
  Integrable (fun s : ℝ ↦ Real.exp (h (s ^ 2))) ∧
    0 < typeISsgPartition h ∧
    ∀ j ∈ Finset.Icc 1 k, Integrable (fun s : ℝ ↦ |s| ^ j * Real.exp (h (s ^ 2)))

/-- Unfolding identity for `HasTypeISsgMoments`. -/
theorem hasTypeISsgMoments_def :
    HasTypeISsgMoments = fun h k ↦
      Integrable (fun s : ℝ ↦ Real.exp (h (s ^ 2))) ∧
        0 < typeISsgPartition h ∧
        ∀ j ∈ Finset.Icc 1 k, Integrable (fun s : ℝ ↦ |s| ^ j * Real.exp (h (s ^ 2))) := by
  rfl

/-- Characterization of `HasTypeISsgMoments`. -/
@[simp]
theorem hasTypeISsgMoments_iff (h : ℝ → ℝ) (k : ℕ) :
    HasTypeISsgMoments h k ↔
      Integrable (fun s : ℝ ↦ Real.exp (h (s ^ 2))) ∧
        0 < typeISsgPartition h ∧
        ∀ j ∈ Finset.Icc 1 k, Integrable (fun s : ℝ ↦ |s| ^ j * Real.exp (h (s ^ 2))) := by
  rfl

section RegressionKernels

variable {ι : Type*} [Fintype ι]

/-- Unnormalized Type I SSG regression likelihood kernel
`√τsq * exp(h(τsq * (y - ⟪x, β⟫_ℝ)^2))`. -/
noncomputable def typeISsgUnnormLikelihood (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι)
    (τsq y : ℝ) : ℝ :=
  Real.sqrt τsq * Real.exp (h (τsq * (y - ⟪x, β⟫_ℝ) ^ 2))

/-- Unfolding identity for `typeISsgUnnormLikelihood`. -/
theorem typeISsgUnnormLikelihood_def (h : ℝ → ℝ) :
    typeISsgUnnormLikelihood (ι := ι) h =
      fun x β τsq y ↦ Real.sqrt τsq * Real.exp (h (τsq * (y - ⟪x, β⟫_ℝ) ^ 2)) := by
  rfl

/-- Evaluation of `typeISsgUnnormLikelihood`. -/
@[simp]
theorem typeISsgUnnormLikelihood_apply (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι) (τsq y : ℝ) :
    typeISsgUnnormLikelihood h x β τsq y =
      Real.sqrt τsq * Real.exp (h (τsq * (y - ⟪x, β⟫_ℝ) ^ 2)) := by
  rfl

/-- Bridge expressing `typeISsgUnnormLikelihood` as an instance of `ssgLikelihood` for `0 ≤ τsq`. -/
theorem typeISsgUnnormLikelihood_eq_ssgLikelihood (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι)
    {τsq : ℝ} (hτ : 0 ≤ τsq) (y : ℝ) :
    typeISsgUnnormLikelihood h x β τsq y =
      ssgLikelihood h (Real.sqrt τsq) 0 1 (Real.sqrt τsq * (y - ⟪x, β⟫_ℝ)) := by
  rw [typeISsgUnnormLikelihood_apply, ssgLikelihood_apply]
  congr 2
  rw [mul_pow, Real.sq_sqrt hτ]
  ring

/-- Normalized Type I SSG regression density `(Z(h))⁻¹ * typeISsgUnnormLikelihood`. -/
noncomputable def typeISsgDensity (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι) (τsq y : ℝ) : ℝ :=
  (typeISsgPartition h)⁻¹ * typeISsgUnnormLikelihood h x β τsq y

/-- Unfolding identity for `typeISsgDensity`. -/
theorem typeISsgDensity_def (h : ℝ → ℝ) :
    typeISsgDensity (ι := ι) h =
      fun x β τsq y ↦ (typeISsgPartition h)⁻¹ * typeISsgUnnormLikelihood h x β τsq y := by
  rfl

/-- Evaluation of `typeISsgDensity`. -/
@[simp]
theorem typeISsgDensity_apply (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι) (τsq y : ℝ) :
    typeISsgDensity h x β τsq y =
      (typeISsgPartition h)⁻¹ * typeISsgUnnormLikelihood h x β τsq y := by
  rfl

/-- Tangent minorizer of the unnormalized Type I SSG regression likelihood around `ξ`. -/
noncomputable def typeISsgTangentMinorizer (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι)
    (τsq y ξ : ℝ) : ℝ :=
  Real.sqrt τsq *
    Real.exp (tangentSlope h ξ * (τsq * (y - ⟪x, β⟫_ℝ) ^ 2) + tangentIntercept h ξ)

/-- Unfolding identity for `typeISsgTangentMinorizer`. -/
theorem typeISsgTangentMinorizer_def (h : ℝ → ℝ) :
    typeISsgTangentMinorizer (ι := ι) h = fun x β τsq y ξ ↦
      Real.sqrt τsq *
        Real.exp (tangentSlope h ξ * (τsq * (y - ⟪x, β⟫_ℝ) ^ 2) + tangentIntercept h ξ) := by
  rfl

/-- Evaluation of `typeISsgTangentMinorizer`. -/
@[simp]
theorem typeISsgTangentMinorizer_apply (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι) (τsq y ξ : ℝ) :
    typeISsgTangentMinorizer h x β τsq y ξ =
      Real.sqrt τsq *
        Real.exp (tangentSlope h ξ * (τsq * (y - ⟪x, β⟫_ℝ) ^ 2) + tangentIntercept h ξ) := by
  rfl

/-- Bridge expressing `typeISsgTangentMinorizer` as an instance of `ssgTangentMinorizer` for
`0 ≤ τsq`. -/
theorem typeISsgTangentMinorizer_eq_ssgTangentMinorizer (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι)
    {τsq : ℝ} (hτ : 0 ≤ τsq) (y ξ : ℝ) :
    typeISsgTangentMinorizer h x β τsq y ξ =
      ssgTangentMinorizer h (Real.sqrt τsq) 0 1 (Real.sqrt τsq * (y - ⟪x, β⟫_ℝ)) ξ := by
  rw [typeISsgTangentMinorizer_apply, ssgTangentMinorizer_apply]
  congr 2
  rw [mul_pow, Real.sq_sqrt hτ]
  ring

/-- Exact contact of `typeISsgTangentMinorizer` when `τsq * (y - ⟪x, β⟫_ℝ)^2 = ξ^2`. -/
theorem typeISsgTangentMinorizer_self (h : ℝ → ℝ) (x β : EuclideanSpace ℝ ι)
    {τsq y ξ : ℝ} (hcontact : τsq * (y - ⟪x, β⟫_ℝ) ^ 2 = ξ ^ 2) :
    typeISsgTangentMinorizer h x β τsq y ξ = typeISsgUnnormLikelihood h x β τsq y := by
  rw [typeISsgTangentMinorizer_apply, typeISsgUnnormLikelihood_apply, hcontact,
    tangentMinorizer_log_self]

/-- Global minorization of `typeISsgUnnormLikelihood` by `typeISsgTangentMinorizer` for convex
potentials on `[0, ∞)` and `0 ≤ τsq`. -/
theorem typeISsgTangentMinorizer_le {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) h)
    (x β : EuclideanSpace ℝ ι) {τsq y ξ : ℝ} (hdiff : DifferentiableAt ℝ h (ξ ^ 2))
    (hτ : 0 ≤ τsq) :
    typeISsgTangentMinorizer h x β τsq y ξ ≤ typeISsgUnnormLikelihood h x β τsq y := by
  rw [typeISsgTangentMinorizer_eq_ssgTangentMinorizer h x β hτ y ξ,
    typeISsgUnnormLikelihood_eq_ssgLikelihood h x β hτ y]
  exact ssgTangentMinorizer_le_ssgLikelihood hconv hdiff (Real.sqrt_nonneg τsq) zero_le_one

/-- Unnormalized Type II (logistic) SSG regression likelihood kernel
`exp((a - b / 2) * ⟪x, β⟫_ℝ + b * logisticPotential (⟪x, β⟫_ℝ^2))`. -/
noncomputable def typeIISsgUnnormLikelihood (a b : ℝ) (x β : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * logisticPotential (⟪x, β⟫_ℝ ^ 2))

/-- Unfolding identity for `typeIISsgUnnormLikelihood`. -/
theorem typeIISsgUnnormLikelihood_def (a b : ℝ) :
    typeIISsgUnnormLikelihood (ι := ι) a b =
      fun x β ↦ Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * logisticPotential (⟪x, β⟫_ℝ ^ 2)) := by
  rfl

/-- Evaluation of `typeIISsgUnnormLikelihood`. -/
@[simp]
theorem typeIISsgUnnormLikelihood_apply (a b : ℝ) (x β : EuclideanSpace ℝ ι) :
    typeIISsgUnnormLikelihood a b x β =
      Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * logisticPotential (⟪x, β⟫_ℝ ^ 2)) := by
  rfl

/-- Bridge expressing `typeIISsgUnnormLikelihood` as an instance of `ssgLikelihood`. -/
theorem typeIISsgUnnormLikelihood_eq_ssgLikelihood (a b : ℝ) (x β : EuclideanSpace ℝ ι) :
    typeIISsgUnnormLikelihood a b x β =
      ssgLikelihood logisticPotential 1 (a - b / 2) b ⟪x, β⟫_ℝ := by
  simp [typeIISsgUnnormLikelihood_apply, ssgLikelihood_apply]

/-- Closed-form logistic expression for `typeIISsgUnnormLikelihood`. -/
theorem typeIISsgUnnormLikelihood_eq (a b : ℝ) (x β : EuclideanSpace ℝ ι) :
    typeIISsgUnnormLikelihood a b x β =
      Real.exp (a * ⟪x, β⟫_ℝ) / (1 + Real.exp ⟪x, β⟫_ℝ) ^ b := by
  rw [typeIISsgUnnormLikelihood_apply, exp_logisticPotential_sq_eq]

/-- Tangent minorizer of the unnormalized Type II SSG regression likelihood around `ξ`. -/
noncomputable def typeIISsgTangentMinorizer (a b : ℝ) (x β : EuclideanSpace ℝ ι) (ξ : ℝ) : ℝ :=
  Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * tangentSlope logisticPotential ξ * ⟪x, β⟫_ℝ ^ 2 +
    b * tangentIntercept logisticPotential ξ)

/-- Unfolding identity for `typeIISsgTangentMinorizer`. -/
theorem typeIISsgTangentMinorizer_def (a b : ℝ) :
    typeIISsgTangentMinorizer (ι := ι) a b = fun x β ξ ↦
      Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * tangentSlope logisticPotential ξ * ⟪x, β⟫_ℝ ^ 2 +
        b * tangentIntercept logisticPotential ξ) := by
  rfl

/-- Evaluation of `typeIISsgTangentMinorizer`. -/
@[simp]
theorem typeIISsgTangentMinorizer_apply (a b : ℝ) (x β : EuclideanSpace ℝ ι) (ξ : ℝ) :
    typeIISsgTangentMinorizer a b x β ξ =
      Real.exp ((a - b / 2) * ⟪x, β⟫_ℝ + b * tangentSlope logisticPotential ξ * ⟪x, β⟫_ℝ ^ 2 +
        b * tangentIntercept logisticPotential ξ) := by
  rfl

/-- Bridge expressing `typeIISsgTangentMinorizer` as an instance of `ssgTangentMinorizer`. -/
theorem typeIISsgTangentMinorizer_eq_ssgTangentMinorizer (a b : ℝ) (x β : EuclideanSpace ℝ ι)
    (ξ : ℝ) :
    typeIISsgTangentMinorizer a b x β ξ =
      ssgTangentMinorizer logisticPotential 1 (a - b / 2) b ⟪x, β⟫_ℝ ξ := by
  simp [typeIISsgTangentMinorizer_apply, ssgTangentMinorizer_apply]

/-- Exact contact of `typeIISsgTangentMinorizer` whenever `|⟪x, β⟫_ℝ| = ξ`. -/
theorem typeIISsgTangentMinorizer_self (a b : ℝ) (x β : EuclideanSpace ℝ ι) {ξ : ℝ}
    (hξ : |⟪x, β⟫_ℝ| = ξ) :
    typeIISsgTangentMinorizer a b x β ξ = typeIISsgUnnormLikelihood a b x β := by
  rw [typeIISsgTangentMinorizer_eq_ssgTangentMinorizer,
    typeIISsgUnnormLikelihood_eq_ssgLikelihood]
  exact ssgTangentMinorizer_self logisticPotential 1 (a - b / 2) b hξ

/-- Global minorization of `typeIISsgUnnormLikelihood` by `typeIISsgTangentMinorizer` for `0 ≤ b`
and `ξ ≠ 0`. -/
theorem typeIISsgTangentMinorizer_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x β : EuclideanSpace ℝ ι)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    typeIISsgTangentMinorizer a b x β ξ ≤ typeIISsgUnnormLikelihood a b x β := by
  rw [typeIISsgTangentMinorizer_eq_ssgTangentMinorizer,
    typeIISsgUnnormLikelihood_eq_ssgLikelihood]
  exact ssgTangentMinorizer_le_ssgLikelihood strictConvexOn_logisticPotential.convexOn
    (differentiableAt_logisticPotential (sq_pos_of_ne_zero hξ)) zero_le_one hb

end RegressionKernels

/-! ### Non-degenerate Student-$t$ witness -/

/-- Non-degenerate witness: the Student-$t$ potential with `ν = 5` degrees of freedom is a regular
strongly super-Gaussian potential. -/
theorem isRegularSuperGaussianPotential_studentT_five :
    IsRegularSuperGaussianPotential (studentTPotential 5) :=
  isRegularSuperGaussianPotential_studentTPotential (by norm_num)

/-- Non-degenerate Lipschitz witness: the squared Student-$t$ potential with `ν = 5` is globally
Lipschitz with constant `(5 + 1) / (2 * √5)`. -/
theorem hasLipschitzSqPotential_studentT_five :
    HasLipschitzSqPotential (studentTPotential 5) ((5 + 1) / (2 * Real.sqrt 5)) :=
  hasLipschitzSqPotential_studentTPotential (by norm_num)

end ProbabilityTheory

end
