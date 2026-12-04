module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses
public import PaperLib.Geometry.StrebelDessinModuli.ConeRigidity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conical Singularities and Intrinsic Singular Distance on Spherical Cone Metrics

Foundations (Lean with standard axioms) for Troyanov's conical singularity condition and the
intrinsic singular distance on `ConeSphericalMetric`, including Möbius invariance, path
concatenation, finiteness, and the metric axioms.

## Main declarations

* `SphericalConeGeometry.HasConicalSingularityAt`,
  `SphericalConeGeometry.hasConicalSingularityAt_iff_divisor`: Troyanov's local chart asymptotic
  condition for a conical singularity of angle `2π α` (`α > 0`, `α ≠ 1`) and equivalence with
  conical divisor multiplicity `α - 1`.
* `SphericalConeGeometry.chartDensity`, `SphericalConeGeometry.coneSpeed`,
  `SphericalConeGeometry.IsAdmissibleConePath`, `SphericalConeGeometry.conePathLength`,
  `SphericalConeGeometry.distSingular`: piecewise-`C¹` admissible curves avoiding the singular
  locus on `(0, 1)`, intrinsic singular length, and the metric `distSingular` (finiteness,
  symmetry, triangle inequality, positive definiteness, and `GL (Fin 2) ℂ` Möbius invariance).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Interval Manifold MatrixGroups RealInnerProductSpace

namespace SphericalConeGeometry

open TauCeti.RiemannSurface

/-! ### 1. Troyanov Conical Singularities on `OnePoint ℂ` -/

/-- Analytical Troyanov condition for `g : ConeSphericalMetric` to have a conical singularity of
angle `2π α` (`α > 0`, `α ≠ 1`) at `p : OnePoint ℂ`. In a local holomorphic chart centered at `p`,
`(1 / 2) log ρ - (α - 1) log |z|` extends continuously across the origin. -/
def HasConicalSingularityAt (g : ConeSphericalMetric) (p : OnePoint ℂ) (α : ℝ) : Prop :=
  0 < α ∧ α ≠ 1 ∧ p.elim
    (∃ ψ₀ : ℝ, Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ (-4 : ℝ) * g.density w⁻¹)
      - (α - 1) * Real.log ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 ψ₀))
    (fun z₀ : ℂ ↦ ∃ ψ₀ : ℝ, Tendsto (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (g.density z) -
      (α - 1) * Real.log ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 ψ₀))

/-- Definitional characterization of `HasConicalSingularityAt`. -/
lemma hasConicalSingularityAt_def (g : ConeSphericalMetric) (p : OnePoint ℂ) (α : ℝ) :
    HasConicalSingularityAt g p α ↔ 0 < α ∧ α ≠ 1 ∧ p.elim
      (∃ ψ₀ : ℝ, Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ (-4 : ℝ) * g.density w⁻¹)
        - (α - 1) * Real.log ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 ψ₀))
      (fun z₀ : ℂ ↦ ∃ ψ₀ : ℝ, Tendsto (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (g.density z) -
        (α - 1) * Real.log ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 ψ₀)) := Iff.rfl

/-- Characterization of `HasConicalSingularityAt` at a finite point `z₀ : ℂ`. -/
@[simp] lemma hasConicalSingularityAt_coe_iff (g : ConeSphericalMetric) (z₀ : ℂ) (α : ℝ) :
    HasConicalSingularityAt g (z₀ : OnePoint ℂ) α ↔ 0 < α ∧ α ≠ 1 ∧
      ∃ ψ₀ : ℝ, Tendsto (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (g.density z) -
        (α - 1) * Real.log ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 ψ₀) := Iff.rfl

/-- Characterization of `HasConicalSingularityAt` at `∞ : OnePoint ℂ`. -/
@[simp] lemma hasConicalSingularityAt_infty_iff (g : ConeSphericalMetric) (α : ℝ) :
    HasConicalSingularityAt g ∞ α ↔ 0 < α ∧ α ≠ 1 ∧
      ∃ ψ₀ : ℝ, Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ (-4 : ℝ) * g.density w⁻¹)
        - (α - 1) * Real.log ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 ψ₀) := Iff.rfl

/-- Positivity of the cone angle parameter `α` at a conical singularity. -/
theorem HasConicalSingularityAt.pos {g : ConeSphericalMetric} {p : OnePoint ℂ} {α : ℝ}
    (h : HasConicalSingularityAt g p α) : 0 < α := h.1

/-- Non-regularity (`α ≠ 1`) of the cone angle parameter at a conical singularity. -/
theorem HasConicalSingularityAt.ne_one {g : ConeSphericalMetric} {p : OnePoint ℂ} {α : ℝ}
    (h : HasConicalSingularityAt g p α) : α ≠ 1 := h.2.1

private lemma tendsto_log_chart_of_asymptotic {f : ℂ → ℝ} {β c : ℝ} (hc : 0 < c)
    (hf_pos : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 0 < f w)
    (ht : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (-(2 * β)) * f w) (𝓝[≠] (0 : ℂ)) (𝓝 c)) :
    Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (f w) - β * Real.log ‖w‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 ((1 / 2 : ℝ) * Real.log c)) := by
  refine (tendsto_const_nhds.mul ((Real.continuousAt_log hc.ne').tendsto.comp ht)).congr' ?_
  filter_upwards [hf_pos, self_mem_nhdsWithin] with w hfw hw0
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  dsimp only [Function.comp_apply]
  rw [Real.log_mul (Real.rpow_pos_of_pos hnw _).ne' hfw.ne', Real.log_rpow hnw]; ring

private lemma divisor_eq_of_chart_limit {f : ℂ → ℝ} {β α c ψ₀ : ℝ} (hc : 0 < c)
    (hf_pos : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 0 < f w)
    (htβ : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (-(2 * β)) * f w) (𝓝[≠] (0 : ℂ)) (𝓝 c))
    (htα : Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (f w) - (α - 1) * Real.log ‖w‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 ψ₀)) : β = α - 1 := by
  by_contra hne
  let k : ℝ := (α - 1) - β; have hk : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have ht_r : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin fun _ h ↦
      Complex.ofReal_ne_zero.mpr h.ne'⟩
  have hcomp : Tendsto (fun t : ℝ ↦ k * Real.log t) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * Real.log c - ψ₀)) :=
    (((tendsto_log_chart_of_asymptotic hc hf_pos htβ).sub htα).comp ht_r).congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht0 ↦ by
        simp only [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg ht0.le, k]; ring)
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero
    (k⁻¹ * ((1 / 2 : ℝ) * Real.log c - ψ₀))
    ((hcomp.const_mul k⁻¹).congr fun t ↦ by simp [← mul_assoc, inv_mul_cancel₀ hk])

/-- **Equivalence between Troyanov conical singularity and conical divisor weight**: for any
`α > 0` with `α ≠ 1`, `HasConicalSingularityAt g p α ↔ g.divisor p = α - 1`. -/
theorem hasConicalSingularityAt_iff_divisor (g : ConeSphericalMetric) (p : OnePoint ℂ)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    HasConicalSingularityAt g p α ↔ g.divisor p = α - 1 := by
  cases p with
  | infty =>
    obtain ⟨c, hc, htc⟩ := g.asymptotic_infty
    have hpre : ((fun w : ℂ ↦ ((w⁻¹ : ℂ) : OnePoint ℂ)) ⁻¹'
        (g.divisor.support : Set (OnePoint ℂ))).Finite := g.divisor.support.finite_toSet.preimage
      fun _ _ _ _ h ↦ inv_injective (OnePoint.coe_injective h)
    have hf_pos : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖w‖ ^ (-4 : ℝ) * g.density w⁻¹ := by
      filter_upwards [eventually_nhdsWithin_avoid_finite hpre 0, self_mem_nhdsWithin] with w hw hw0
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _) (g.density_pos w⁻¹ hw)
    have htc_rw : ∀ β, g.divisor ∞ = β → Tendsto (fun w : ℂ ↦ ‖w‖ ^ (-(2 * β)) *
        (‖w‖ ^ (-4 : ℝ) * g.density w⁻¹)) (𝓝[≠] (0 : ℂ)) (𝓝 c) := fun β hβ ↦ htc.congr' <|
      eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        dsimp only; rw [← mul_assoc, ← Real.rpow_add hnw, ← sub_eq_add_neg, hβ]
    exact ⟨fun ⟨_, _, _, htψ⟩ ↦ divisor_eq_of_chart_limit hc hf_pos (htc_rw _ rfl) htψ,
      fun hdiv ↦ ⟨hα, hα1, _, tendsto_log_chart_of_asymptotic hc hf_pos (htc_rw _ hdiv)⟩⟩
  | coe z₀ =>
    obtain ⟨c, hc, htc⟩ := g.asymptotic_coe z₀
    have had : Tendsto (fun w : ℂ ↦ z₀ + w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] z₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_add z₀ :
        Tendsto (fun w : ℂ ↦ z₀ + w) (𝓝 0) (𝓝 z₀)).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by simpa using hw⟩
    have hf_pos : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 0 < g.density (z₀ + w) :=
      had.eventually ((eventually_nhdsWithin_avoid_finite
        (g.divisor.support.finite_toSet.preimage OnePoint.coe_injective.injOn) z₀).mono
        fun z hz ↦ g.density_pos z hz)
    have htc_rw : ∀ β, g.divisor (z₀ : OnePoint ℂ) = β →
        Tendsto (fun w : ℂ ↦ ‖w‖ ^ (-(2 * β)) * g.density (z₀ + w)) (𝓝[≠] (0 : ℂ)) (𝓝 c) :=
      fun β hβ ↦ (htc.comp had).congr fun w ↦ by simp [Function.comp_apply, hβ]
    refine ⟨fun ⟨_, _, _, htψ⟩ ↦ divisor_eq_of_chart_limit hc hf_pos (htc_rw _ rfl)
        ((htψ.comp had).congr fun w ↦ by simp [Function.comp_apply]),
      fun hdiv ↦ ⟨hα, hα1, (1 / 2 : ℝ) * Real.log c, ?_⟩⟩
    have hsub : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (tendsto_id (x := 𝓝 z₀)).sub_const z₀ :
        Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun z hz ↦ sub_ne_zero.mpr hz⟩
    exact ((tendsto_log_chart_of_asymptotic hc hf_pos (htc_rw _ hdiv)).comp hsub).congr
      fun z ↦ by simp [Function.comp_apply]

/-- Conical divisor value determined by `HasConicalSingularityAt`. -/
theorem HasConicalSingularityAt.divisor_eq {g : ConeSphericalMetric} {p : OnePoint ℂ} {α : ℝ}
    (h : HasConicalSingularityAt g p α) : g.divisor p = α - 1 :=
  (hasConicalSingularityAt_iff_divisor g p h.pos h.ne_one).mp h

/-- Any conical singularity lies in the support of `g.divisor`. -/
theorem HasConicalSingularityAt.mem_support {g : ConeSphericalMetric} {p : OnePoint ℂ} {α : ℝ}
    (h : HasConicalSingularityAt g p α) : p ∈ g.divisor.support := by
  rw [Finsupp.mem_support_iff, h.divisor_eq]; exact sub_ne_zero.mpr h.ne_one

/-- Uniqueness of the cone angle parameter at a point. -/
theorem HasConicalSingularityAt.unique {g : ConeSphericalMetric} {p : OnePoint ℂ}
    {α₁ α₂ : ℝ} (h₁ : HasConicalSingularityAt g p α₁) (h₂ : HasConicalSingularityAt g p α₂) :
    α₁ = α₂ := by linarith [h₁.divisor_eq, h₂.divisor_eq]

/-- Möbius pullback invariance of `HasConicalSingularityAt`. -/
@[simp] theorem hasConicalSingularityAt_pullback_iff (g : ConeSphericalMetric)
    (A : GL (Fin 2) ℂ) (p : OnePoint ℂ) (α : ℝ) :
    HasConicalSingularityAt (g.pullback A) p α ↔ HasConicalSingularityAt g (A • p) α := by
  by_cases hα : 0 < α ∧ α ≠ 1
  · rw [hasConicalSingularityAt_iff_divisor _ p hα.1 hα.2,
      hasConicalSingularityAt_iff_divisor _ (A • p) hα.1 hα.2,
      ConeSphericalMetric.divisor_pullback_apply]
  · simp only [hasConicalSingularityAt_def, not_and_or] at hα ⊢
    exact ⟨fun h ↦ absurd ⟨h.1, h.2.1⟩ (not_and_or.mpr hα),
      fun h ↦ absurd ⟨h.1, h.2.1⟩ (not_and_or.mpr hα)⟩

/-- `coaxialConeMetric α hα` (`α ≠ 1`) has a conical singularity of angle `2π α` at `0`. -/
theorem hasConicalSingularityAt_coaxialConeMetric_zero {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    HasConicalSingularityAt (coaxialConeMetric α hα) ((0 : ℂ) : OnePoint ℂ) α := by
  rw [hasConicalSingularityAt_iff_divisor _ _ hα hα1]; simp

/-- `coaxialConeMetric α hα` (`α ≠ 1`) has a conical singularity of angle `2π α` at `∞`. -/
theorem hasConicalSingularityAt_coaxialConeMetric_infty {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    HasConicalSingularityAt (coaxialConeMetric α hα) ∞ α := by
  rw [hasConicalSingularityAt_iff_divisor _ _ hα hα1]; simp

/-- Sharpness witness: the smooth round spherical metric has no conical singularities. -/
theorem not_hasConicalSingularityAt_roundSphereMetric (p : OnePoint ℂ) (α : ℝ) :
    ¬ HasConicalSingularityAt roundSphereMetric p α := fun h ↦ by
  have hs := h.mem_support; simp at hs

/-! ### 2. Admissible Paths, Singular Length, and Intrinsic Singular Distance -/

/-- Preferred-chart conformal density of `g` at `x : OnePoint ℂ`: `g.density z` at `x = z` and
the inverted-chart density `(g.pullback su2InvGL).density 0` at `x = ∞`. -/
def chartDensity (g : ConeSphericalMetric) (x : OnePoint ℂ) : ℝ :=
  x.elim ((g.pullback su2InvGL).density 0) g.density

/-- Definitional unfolding of `chartDensity`. -/
lemma chartDensity_def (g : ConeSphericalMetric) (x : OnePoint ℂ) :
    chartDensity g x = x.elim ((g.pullback su2InvGL).density 0) g.density := by rfl

/-- Evaluation of `chartDensity` at a finite point `z : ℂ`. -/
@[simp] lemma chartDensity_coe (g : ConeSphericalMetric) (z : ℂ) :
    chartDensity g (z : OnePoint ℂ) = g.density z := by rw [chartDensity_def]; rfl

/-- Evaluation of `chartDensity` at `∞`. -/
@[simp] lemma chartDensity_infty (g : ConeSphericalMetric) :
    chartDensity g ∞ = (g.pullback su2InvGL).density 0 := by rw [chartDensity_def]; rfl

/-- `chartDensity g x` is strictly positive away from `g.divisor.support`. -/
theorem chartDensity_pos {g : ConeSphericalMetric} {x : OnePoint ℂ}
    (hx : x ∉ g.divisor.support) : 0 < chartDensity g x := by
  cases x with
  | infty =>
    rw [chartDensity_infty]; exact (g.pullback su2InvGL).density_pos 0
      (by simpa [Finsupp.mem_support_iff, su2InvGL_smul_coe] using hx)
  | coe z => rw [chartDensity_coe]; exact g.density_pos z hx

/-- Instantaneous `g`-speed of a curve `γ : ℝ → OnePoint ℂ` at time `t`, measured in the
preferred chart of `OnePoint ℂ` at `γ t`. -/
def coneSpeed (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (chartDensity g (γ t)) * ‖deriv (fun s ↦ chartAt ℂ (γ t) (γ s)) t‖

/-- Definitional unfolding of `coneSpeed`. -/
lemma coneSpeed_def (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) (t : ℝ) :
    coneSpeed g γ t =
      Real.sqrt (chartDensity g (γ t)) * ‖deriv (fun s ↦ chartAt ℂ (γ t) (γ s)) t‖ := by rfl

/-- Nonnegativity of `coneSpeed`. -/
lemma coneSpeed_nonneg (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) (t : ℝ) :
    0 ≤ coneSpeed g γ t := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- At any `t` where `γ t ≠ ∞`, `coneSpeed` simplifies to the affine-chart formula. -/
lemma coneSpeed_coe (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) {t : ℝ} (ht : γ t ≠ ∞) :
    coneSpeed g γ t =
      Real.sqrt (g.density (affineChart (γ t))) * ‖deriv (affineChart ∘ γ) t‖ := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp ht
  rw [coneSpeed_def, ← hz, chartDensity_coe, OnePoint.affineChart_coe, OnePoint.chartAt_coe]; rfl

/-- A curve `γ : ℝ → OnePoint ℂ` is *admissible* for `g` from `p` to `q` if it joins `p` to `q`
continuously on `[0, 1]`, avoids `g.divisor.support` on `(0, 1)`, is `C¹` outside finitely many
interior breakpoints, and has integrable `g`-speed on `(0, 1)`. -/
def IsAdmissibleConePath (g : ConeSphericalMetric) (p q : OnePoint ℂ)
    (γ : ℝ → OnePoint ℂ) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Ioo 0 1, γ t ∉ g.divisor.support) ∧
    (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) ∧
    IntegrableOn (coneSpeed g γ) (Ioo 0 1)

/-- Definitional characterization of `IsAdmissibleConePath`. -/
lemma isAdmissibleConePath_iff (g : ConeSphericalMetric) (p q : OnePoint ℂ)
    (γ : ℝ → OnePoint ℂ) :
    IsAdmissibleConePath g p q γ ↔
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Icc 0 1) ∧
        (∀ t ∈ Ioo 0 1, γ t ∉ g.divisor.support) ∧
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) ∧
        IntegrableOn (coneSpeed g γ) (Ioo 0 1) := Iff.rfl

/-- Total `g`-length of a curve `γ : ℝ → OnePoint ℂ` over `(0, 1)`. -/
def conePathLength (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) : ℝ :=
  ∫ t in Ioo 0 1, coneSpeed g γ t

/-- Definitional unfolding of `conePathLength`. -/
lemma conePathLength_def (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) :
    conePathLength g γ = ∫ t in Ioo 0 1, coneSpeed g γ t := by rfl

/-- Nonnegativity of `conePathLength`. -/
lemma conePathLength_nonneg (g : ConeSphericalMetric) (γ : ℝ → OnePoint ℂ) :
    0 ≤ conePathLength g γ := setIntegral_nonneg measurableSet_Ioo fun t _ ↦ coneSpeed_nonneg g γ t

private lemma coneSpeed_congr_nhds (g : ConeSphericalMetric) {γ₁ γ₂ : ℝ → OnePoint ℂ} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝 t] γ₂) : coneSpeed g γ₁ t = coneSpeed g γ₂ t := by
  have hc : (fun s ↦ chartAt ℂ (γ₁ t) (γ₁ s)) =ᶠ[𝓝 t] (fun s ↦ chartAt ℂ (γ₂ t) (γ₂ s)) :=
    h.mono fun s hs ↦ by dsimp only; rw [hs, h.eq_of_nhds]
  rw [coneSpeed_def, coneSpeed_def, hc.deriv_eq, h.eq_of_nhds]

private lemma differentiableAt_chart_of_contMDiffAt {γ : ℝ → OnePoint ℂ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) :
    DifferentiableAt ℝ (fun s ↦ chartAt ℂ (γ t) (γ s)) t := by
  have hd := (hγ.mdifferentiableAt one_ne_zero).2
  simp only [DifferentiableWithinAtProp, mfld_simps] at hd
  exact hd.differentiableAt Filter.univ_mem

private lemma differentiableAt_affineChart_of_contMDiffAt {γ : ℝ → OnePoint ℂ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) (hne : γ t ≠ ∞) :
    DifferentiableAt ℝ (affineChart ∘ γ) t := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
  have hev : (affineChart ∘ γ) =ᶠ[𝓝 t] fun s ↦ chartAt ℂ (γ t) (γ s) :=
    (hγ.continuousAt.eventually
      (OnePoint.isClosed_infty.isOpen_compl.mem_nhds hne)).mono fun s hs ↦ by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hs
      simp [Function.comp_apply, ← hz, OnePoint.chartAt_coe, ← hw]
  exact (differentiableAt_chart_of_contMDiffAt hγ).congr_of_eventuallyEq hev

private lemma coneSpeed_reverse_ae {g : ConeSphericalMetric} {γ : ℝ → OnePoint ℂ}
    {F : Finset ℝ} (hdiff : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      coneSpeed g (fun s ↦ γ (1 - s)) t = coneSpeed g γ (1 - t) := by
  classical
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (compl_mem_ae_iff.mpr
    ((F.image (fun x : ℝ ↦ 1 - x)).finite_toSet.measure_zero volume))] with t ht htn
  have h1t : 1 - t ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun hm ↦ htn (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1 - t, hm, by ring⟩))⟩
  have hd : HasDerivAt (fun s ↦ chartAt ℂ (γ (1 - t)) (γ (1 - s)))
      ((-1 : ℝ) • deriv (fun s ↦ chartAt ℂ (γ (1 - t)) (γ s)) (1 - t)) t := by
    simpa [Function.comp_def] using
      (differentiableAt_chart_of_contMDiffAt (hdiff _ h1t)).hasDerivAt.scomp t
        ((hasDerivAt_id' t).const_sub 1)
  rw [coneSpeed_def, coneSpeed_def, hd.deriv, neg_one_smul, norm_neg]

/-- Reversing parametrization `t ↦ γ (1 - t)` preserves admissibility. -/
theorem IsAdmissibleConePath.reverse {g : ConeSphericalMetric} {p q : OnePoint ℂ}
    {γ : ℝ → OnePoint ℂ} (hγ : IsAdmissibleConePath g p q γ) :
    IsAdmissibleConePath g q p (fun t ↦ γ (1 - t)) := by
  classical
  rcases (isAdmissibleConePath_iff g p q γ).mp hγ with ⟨h0, h1, hcont, hsupp, ⟨F, hdiff⟩, hint⟩
  refine ⟨by simpa using h1, by simpa using h0,
    hcont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun t ht ↦ hsupp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ⟨F.image (fun x : ℝ ↦ 1 - x), fun t ht ↦ (hdiff (1 - t)
      ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, fun hm ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨1 - t, hm, by ring⟩))⟩).comp t
      ((contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt)⟩, ?_⟩
  have hrev : IntegrableOn (fun t ↦ coneSpeed g γ (1 - t)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint ⊢
    simpa using (hint.comp_sub_left 1).symm
  exact hrev.congr ((coneSpeed_reverse_ae hdiff).mono fun _ ht ↦ ht.symm)

/-- Reversing parametrization preserves `conePathLength`. -/
theorem conePathLength_reverse {g : ConeSphericalMetric} {p q : OnePoint ℂ}
    {γ : ℝ → OnePoint ℂ} (hγ : IsAdmissibleConePath g p q γ) :
    conePathLength g (fun t ↦ γ (1 - t)) = conePathLength g γ := by
  rcases (isAdmissibleConePath_iff g p q γ).mp hγ with ⟨_, _, _, _, ⟨F, hdiff⟩, _⟩
  rw [conePathLength_def, conePathLength_def, integral_congr_ae (coneSpeed_reverse_ae hdiff),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (coneSpeed g γ) 1]
  simp [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma su2InvGL_mul_su2InvGL : su2InvGL * su2InvGL = (-1 : GL (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, su2InvGL_00, su2InvGL_01, su2InvGL_10, su2InvGL_11]

private lemma neg_one_smul_onePoint (x : OnePoint ℂ) : (-1 : GL (Fin 2) ℂ) • x = x := by
  cases x <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]

private lemma pullback_su2InvGL_mul (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) :
    (g.pullback su2InvGL).pullback (su2InvGL * A) = g.pullback A := by
  have hneg : g.pullback (-1 : GL (Fin 2) ℂ) = g := by
    ext z
    · by_cases hz : (z : OnePoint ℂ) ∈ g.divisor.support
      · rw [(g.pullback (-1)).density_eq_zero z (by simpa [neg_one_smul_onePoint] using hz),
          g.density_eq_zero z hz]
      · rw [ConeSphericalMetric.density_pullback_of_den_ne_zero g (-1)
          (by simpa [neg_one_smul_onePoint] using hz) (by simp)]
        simp [Matrix.det_fin_two]
    · simp
  rw [ConeSphericalMetric.pullback_mul, ← mul_assoc, su2InvGL_mul_su2InvGL,
    ← ConeSphericalMetric.pullback_mul, hneg]

private lemma coneSpeed_smul_coe_coe (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    {γ : ℝ → OnePoint ℂ} {t : ℝ} (hcont : ContinuousAt γ t)
    (hdiff : DifferentiableAt ℝ (affineChart ∘ γ) t) (ht : γ t ≠ ∞) (hAt : A • γ t ≠ ∞)
    (hns : γ t ∉ (g.pullback A).divisor.support) :
    coneSpeed g (fun s ↦ A • γ s) t = coneSpeed (g.pullback A) γ t := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp ht
  have hz_eq : affineChart (γ t) = z := by simp [← hz]
  have hden : A 1 0 * z + A 1 1 ≠ 0 :=
    fun h0 ↦ hAt (by rw [← hz, OnePoint.smul_some_eq_infty_iff.mpr h0])
  have hAw : A • (z : OnePoint ℂ) =
      (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_some_eq_ite]; simp [hden]
  have hev : (affineChart ∘ (fun s ↦ A • γ s)) =ᶠ[𝓝 t]
      fun s ↦ (A 0 0 * affineChart (γ s) + A 0 1) / (A 1 0 * affineChart (γ s) + A 1 1) := by
    filter_upwards [hcont.eventually (OnePoint.isClosed_infty.isOpen_compl.mem_nhds ht),
      ((continuousAt_const.mul hdiff.continuousAt).add continuousAt_const).eventually_ne
        (by simpa [hz_eq] using hden)] with s hs hds
    obtain ⟨zs, hzs⟩ := OnePoint.ne_infty_iff_exists.mp hs
    simp [Function.comp_apply, ← hzs, OnePoint.smul_some_eq_ite, show A 1 0 * zs + A 1 1 ≠ 0 from
      by simpa [← hzs] using hds]
  have hm : HasDerivAt (fun w : ℂ ↦ (A 0 0 * w + A 0 1) / (A 1 0 * w + A 1 1))
      ((A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2) z :=
    ((((hasDerivAt_id' z).const_mul (A 0 0)).add_const (A 0 1)).div
      (((hasDerivAt_id' z).const_mul (A 1 0)).add_const (A 1 1)) hden).congr_deriv
      (by rw [Matrix.det_fin_two]; ring)
  have hcomp : HasDerivAt (affineChart ∘ (fun s ↦ A • γ s))
      (((A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2) *
        deriv (affineChart ∘ γ) t) t :=
    (((hz_eq ▸ hm.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      hdiff.hasDerivAt).congr_of_eventuallyEq hev).congr_deriv
      (by simp [hz_eq, smul_eq_mul, mul_comm])
  have hnsA : A • (z : OnePoint ℂ) ∉ g.divisor.support := by
    simpa [Finsupp.mem_support_iff, ConeSphericalMetric.divisor_pullback_apply, ← hz] using hns
  rw [coneSpeed_coe g (fun s ↦ A • γ s) hAt, coneSpeed_coe (g.pullback A) γ ht,
    hcomp.deriv, norm_mul, ← hz, hAw, OnePoint.affineChart_coe, OnePoint.affineChart_coe,
    ConeSphericalMetric.density_pullback_of_den_ne_zero g A (by simpa [← hz] using hns) hden,
    Real.sqrt_mul (g.density_pos _ (hAw ▸ hnsA)).le, Real.sqrt_sq (norm_nonneg _), ← mul_assoc]

private lemma coneSpeed_smul_coe (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    {γ : ℝ → OnePoint ℂ} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t)
    (ht : γ t ≠ ∞) (hns : γ t ∉ (g.pullback A).divisor.support) :
    coneSpeed g (fun s ↦ A • γ s) t = coneSpeed (g.pullback A) γ t := by
  have hda := differentiableAt_affineChart_of_contMDiffAt hγ ht
  by_cases hAt : A • γ t = ∞
  · let B := su2InvGL * A
    have hBt : B • γ t = ((0 : ℂ) : OnePoint ℂ) := by simp [B, mul_smul, hAt, su2InvGL_smul_infty]
    have hBne : B • γ t ≠ ∞ := by rw [hBt]; exact OnePoint.coe_ne_infty 0
    have hev_inv : (invChart ∘ (fun s ↦ A • γ s)) =ᶠ[𝓝 t] (affineChart ∘ (fun s ↦ B • γ s)) :=
      (((OnePoint.instContinuousConstSMul.continuous_const_smul A).continuousAt.comp
        hγ.continuousAt).eventually_ne (by dsimp; rw [hAt]; exact OnePoint.infty_ne_coe 0)).mono
        fun s hs ↦ by simp [B, mul_smul, (affineChart_su2InvGL_smul (by simpa using hs)).symm]
    have hLHS : coneSpeed g (fun s ↦ A • γ s) t =
        coneSpeed (g.pullback su2InvGL) (fun s ↦ B • γ s) t := by
      rw [coneSpeed_def, hAt, chartDensity_infty, OnePoint.chartAt_infty,
        coneSpeed_coe (g.pullback su2InvGL) (fun s ↦ B • γ s) hBne, hBt, OnePoint.affineChart_coe]
      exact congrArg (√((g.pullback su2InvGL).density 0) * ‖·‖) hev_inv.deriv_eq
    rw [hLHS, coneSpeed_smul_coe_coe (g.pullback su2InvGL) B hγ.continuousAt hda ht hBne
      (by rwa [pullback_su2InvGL_mul]), pullback_su2InvGL_mul]
  · exact coneSpeed_smul_coe_coe g A hγ.continuousAt hda ht hAt hns

private lemma coneSpeed_smul_ae (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    {γ : ℝ → OnePoint ℂ} (hsupp : ∀ t ∈ Ioo 0 1, γ t ∉ (g.pullback A).divisor.support)
    {F : Finset ℝ} (hdiff : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      coneSpeed g (fun s ↦ A • γ s) t = coneSpeed (g.pullback A) γ t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (F.finite_toSet.measure_zero volume))] with t ht htn
  have hγ := hdiff t ⟨ht, htn⟩; have hns := hsupp t ht
  by_cases hinf : γ t = ∞
  · let η : ℝ → OnePoint ℂ := fun s ↦ su2InvGL • γ s
    have hη_md := ((OnePoint.instContMDiffConstSMulGLReal.contMDiff_const_smul
      su2InvGL).contMDiffAt).comp t hγ
    have hη_ne : η t ≠ ∞ := by
      change su2InvGL • γ t ≠ ∞; rw [hinf, su2InvGL_smul_infty]; exact OnePoint.coe_ne_infty 0
    have hγ_eq : (fun s ↦ su2InvGL • η s) = γ := funext fun s ↦ by
      simp [η, ← mul_smul, su2InvGL_mul_su2InvGL]
    have hns_η : η t ∉ ((g.pullback A).pullback su2InvGL).divisor.support := by
      rwa [Finsupp.mem_support_iff, ConeSphericalMetric.divisor_pullback_apply,
        congrFun hγ_eq t, ← Finsupp.mem_support_iff]
    have hRHS := coneSpeed_smul_coe (g.pullback A) su2InvGL hη_md hη_ne hns_η
    change coneSpeed (g.pullback A) (fun s ↦ su2InvGL • η s) t = _ at hRHS
    rw [hγ_eq] at hRHS
    have hA_eq : (fun s ↦ A • γ s) = fun s ↦ (A * su2InvGL) • η s :=
      funext fun s ↦ by rw [mul_smul, congrFun hγ_eq s]
    rw [hRHS, ConeSphericalMetric.pullback_mul, hA_eq]
    exact coneSpeed_smul_coe g (A * su2InvGL) hη_md hη_ne
      (by rwa [← ConeSphericalMetric.pullback_mul])
  · exact coneSpeed_smul_coe g A hγ hinf hns

/-- Left Möbius action `γ ↦ A • γ` transports admissibility between `g.pullback A` and `g`. -/
theorem isAdmissibleConePath_smul_iff (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    (p q : OnePoint ℂ) (γ : ℝ → OnePoint ℂ) :
    IsAdmissibleConePath g (A • p) (A • q) (fun t ↦ A • γ t) ↔
      IsAdmissibleConePath (g.pullback A) p q γ := by
  have himp (g' : ConeSphericalMetric) (B : GL (Fin 2) ℂ) (p' q' : OnePoint ℂ)
      (η : ℝ → OnePoint ℂ) (hη : IsAdmissibleConePath (g'.pullback B) p' q' η) :
      IsAdmissibleConePath g' (B • p') (B • q') (fun t ↦ B • η t) := by
    rcases (isAdmissibleConePath_iff _ _ _ _).mp hη with ⟨h0, h1, hcont, hsupp, ⟨F, hdiff⟩, hint⟩
    exact ⟨by simp [h0], by simp [h1],
      (OnePoint.instContinuousConstSMul.continuous_const_smul B).comp_continuousOn hcont,
      fun t ht ↦ by simpa [Finsupp.mem_support_iff] using hsupp t ht,
      ⟨F, fun t ht ↦ ((OnePoint.instContMDiffConstSMulGLReal.contMDiff_const_smul
        B).contMDiffAt).comp t (hdiff t ht)⟩,
      hint.congr ((coneSpeed_smul_ae g' B hsupp hdiff).mono fun _ ht ↦ ht.symm)⟩
  refine ⟨fun h ↦ ?_, fun h ↦ himp g A p q γ h⟩
  simpa using himp (g.pullback A) A⁻¹ (A • p) (A • q) (fun t ↦ A • γ t)
    (by simpa [ConeSphericalMetric.pullback_mul] using h)

/-- Left Möbius action preserves `conePathLength` for admissible curves. -/
theorem conePathLength_smul {g : ConeSphericalMetric} (A : GL (Fin 2) ℂ) {p q : OnePoint ℂ}
    {γ : ℝ → OnePoint ℂ} (hγ : IsAdmissibleConePath (g.pullback A) p q γ) :
    conePathLength g (fun t ↦ A • γ t) = conePathLength (g.pullback A) γ := by
  rcases (isAdmissibleConePath_iff _ _ _ _).mp hγ with ⟨_, _, _, hsupp, ⟨F, hdiff⟩, _⟩
  rw [conePathLength_def, conePathLength_def]
  exact integral_congr_ae (coneSpeed_smul_ae g A hsupp hdiff)

/-- Intrinsic singular distance between `p, q : OnePoint ℂ` with respect to `g`. -/
def distSingular (g : ConeSphericalMetric) (p q : OnePoint ℂ) : ℝ :=
  sInf (conePathLength g '' {γ | IsAdmissibleConePath g p q γ})

/-- Definitional unfolding of `distSingular`. -/
lemma distSingular_def (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    distSingular g p q = sInf (conePathLength g '' {γ | IsAdmissibleConePath g p q γ}) := by rfl

/-- Nonnegativity of `distSingular`. -/
theorem distSingular_nonneg (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    0 ≤ distSingular g p q :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ conePathLength_nonneg g _

/-- Upper bound on `distSingular` from any admissible curve. -/
theorem distSingular_le_conePathLength {g : ConeSphericalMetric} {p q : OnePoint ℂ}
    {γ : ℝ → OnePoint ℂ} (hγ : IsAdmissibleConePath g p q γ) :
    distSingular g p q ≤ conePathLength g γ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ conePathLength_nonneg g _⟩ ⟨γ, hγ, rfl⟩

/-- Möbius pullback invariance of `distSingular`. -/
@[simp] theorem distSingular_pullback (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    (p q : OnePoint ℂ) :
    distSingular (g.pullback A) p q = distSingular g (A • p) (A • q) := by
  rw [distSingular_def, distSingular_def]; congr 1; ext L; constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨fun t ↦ A • γ t, (isAdmissibleConePath_smul_iff g A p q γ).mpr hγ,
      conePathLength_smul A hγ⟩
  · rintro ⟨η, hη, rfl⟩
    let γ : ℝ → OnePoint ℂ := fun t ↦ A⁻¹ • η t
    have hsm : (fun t ↦ A • γ t) = η := funext fun t ↦ by simp [γ]
    have hγ : IsAdmissibleConePath (g.pullback A) p q γ := by
      rw [← isAdmissibleConePath_smul_iff g A p q γ, hsm]; exact hη
    exact ⟨γ, hγ, by rw [← conePathLength_smul A hγ, hsm]⟩

/-! ### 2b. Path Concatenation, Finiteness, and Metric Axioms for `distSingular` -/

private lemma continuousAt_density_of_notMem {g : ConeSphericalMetric} {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ g.divisor.support) : ContinuousAt g.density z := by
  have hev : ∀ᶠ w in 𝓝 z, 0 < g.density w := by
    have hnh := eventually_nhdsWithin_avoid_finite
      (g.divisor.support.finite_toSet.preimage OnePoint.coe_injective.injOn) z
    rw [eventually_nhdsWithin_iff] at hnh
    exact hnh.mono fun w hw ↦ (eq_or_ne w z).elim (fun h ↦ h ▸ g.density_pos z hz)
      (fun h ↦ g.density_pos w (hw h))
  exact (Real.continuous_exp.continuousAt.comp (g.smooth_log_density z hz).continuousAt).congr
    (hev.mono fun w hw ↦ Real.exp_log hw)

private lemma exists_radial_bound_at_zero (g : ConeSphericalMetric) :
    ∃ c > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) δ \ {0}, (z : OnePoint ℂ) ∉ g.divisor.support ∧
      (c / 2) * ‖z‖ ^ (2 * g.divisor ((0 : ℂ) : OnePoint ℂ)) ≤ g.density z ∧
      g.density z ≤ (c + 1) * ‖z‖ ^ (2 * g.divisor ((0 : ℂ) : OnePoint ℂ)) := by
  obtain ⟨c, hc, htc⟩ := g.asymptotic_coe 0
  obtain ⟨δ₁, hδ₁, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp htc (min (c / 2) 1)
    (lt_min (half_pos hc) one_pos)
  obtain ⟨δ₂, hδ₂, havoid⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (eventually_nhdsWithin_avoid_finite
      (g.divisor.support.finite_toSet.preimage OnePoint.coe_injective.injOn) 0)
  refine ⟨c, hc, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ⟨hzb, hz0⟩ ↦ ?_⟩
  have hz0' : z ≠ 0 := by simpa using hz0
  have hdist : dist z 0 < min δ₁ δ₂ := by simpa [mem_ball] using hzb
  have hb := hbound hz0' (lt_of_lt_of_le hdist (min_le_left _ _))
  simp only [sub_zero, Real.dist_eq, abs_lt] at hb
  have hnw : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
  have hrpos := (Real.rpow_pos_of_pos hnw (2 * g.divisor ((0 : ℂ) : OnePoint ℂ))).le
  have hcan : (‖z‖ ^ (-(2 * g.divisor ((0 : ℂ) : OnePoint ℂ))) * g.density z) *
      ‖z‖ ^ (2 * g.divisor ((0 : ℂ) : OnePoint ℂ)) = g.density z := by
    rw [mul_assoc, mul_comm (g.density z), ← mul_assoc, ← Real.rpow_add hnw,
      neg_add_cancel, Real.rpow_zero, one_mul]
  exact ⟨havoid ⟨lt_of_lt_of_le hdist (min_le_right _ _), hz0'⟩,
    hcan ▸ mul_le_mul_of_nonneg_right (by linarith [hb.1, min_le_left (c / 2) 1]) hrpos,
    hcan ▸ mul_le_mul_of_nonneg_right (by linarith [hb.2, min_le_right (c / 2) 1]) hrpos⟩

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
  simp only [slope_def_module, Complex.real_smul]
  rw [← Complex.ofReal_sub, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs))]

private lemma hasDerivAt_ofReal_comp {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (u s : ℂ)) (u' : ℂ) t := by
  simpa [Function.comp_def, Complex.real_smul] using (hasDerivAt_ofReal (u t)).scomp t hu

private lemma contMDiffAt_coe_of_contDiffAt {f : ℝ → ℂ} {t : ℝ} (hf : ContDiffAt ℝ 1 f t) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun s ↦ (f s : OnePoint ℂ)) t := by
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ ((↑) : ℂ → OnePoint ℂ) := by
    simpa using (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ
  exact (hc.of_le le_top).contMDiffAt.comp t (hf.contMDiffAt (n := 1))

private lemma sq_sqrt_mul_rpow {c r d : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (Real.sqrt c * r ^ d) ^ 2 = c * r ^ (2 * d) := by
  rw [mul_pow, Real.sq_sqrt hc, ← Real.rpow_natCast (r ^ d) 2, ← Real.rpow_mul hr,
    show d * ((2 : ℕ) : ℝ) = 2 * d by push_cast; ring]

private lemma exists_small_rpow_lt {C α ε δ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) δ, C * r ^ α < ε := by
  have ht : Tendsto (fun r : ℝ ↦ C * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨r, hr0, hrδ, hr⟩ := ((eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h).and
    ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ)).and
      (ht.eventually (gt_mem_nhds hε)))).exists
  exact ⟨r, ⟨hr0, hrδ⟩, hr⟩

private lemma isAdmissibleConePath_of_coe_Ioo (g : ConeSphericalMetric) (p q : OnePoint ℂ)
    {γ : ℝ → OnePoint ℂ} {f f' : ℝ → ℂ} (h0 : γ 0 = p) (h1 : γ 1 = q)
    (hcont : ContinuousOn γ (Icc 0 1)) (hcoe : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = (f t : OnePoint ℂ))
    (hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, (f t : OnePoint ℂ) ∉ g.divisor.support)
    (hcd : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 1 f t)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hint : IntegrableOn (fun t ↦ Real.sqrt (g.density (f t)) * ‖f' t‖) (Ioo 0 1)) :
    IsAdmissibleConePath g p q γ ∧
      conePathLength g γ = ∫ t in Ioo 0 1, Real.sqrt (g.density (f t)) * ‖f' t‖ := by
  have hsp : ∀ t ∈ Ioo (0 : ℝ) 1, coneSpeed g γ t = Real.sqrt (g.density (f t)) * ‖f' t‖ := by
    intro t ht
    have hev : (affineChart ∘ γ) =ᶠ[𝓝 t] f :=
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hcoe).mono fun s hs ↦ by
        simp [Function.comp_apply, hs]
    rw [coneSpeed_coe g γ (by rw [hcoe t ht]; exact OnePoint.coe_ne_infty _),
      hcoe t ht, OnePoint.affineChart_coe, hev.deriv_eq, (hder t ht).deriv]
  refine ⟨⟨h0, h1, hcont, fun t ht ↦ by rw [hcoe t ht]; exact hsupp t ht,
    ⟨∅, fun t ht ↦ (contMDiffAt_coe_of_contDiffAt (hcd t ht.1)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht.1) hcoe)⟩,
    hint.congr (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ (hsp t ht).symm)⟩,
    integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ hsp t ht)⟩

private lemma radial_from_zero_admissible {g : ConeSphericalMetric} {c δ : ℝ}
    (hbound : ∀ z ∈ ball (0 : ℂ) δ \ {0}, (z : OnePoint ℂ) ∉ g.divisor.support ∧
      g.density z ≤ (c + 1) * ‖z‖ ^ (2 * g.divisor ((0 : ℂ) : OnePoint ℂ)))
    (hc : 0 ≤ c + 1) {w : ℂ} (hw0 : w ≠ 0) (hwδ : ‖w‖ < δ) :
    IsAdmissibleConePath g ((0 : ℂ) : OnePoint ℂ) (w : OnePoint ℂ)
      (fun t ↦ (((t : ℂ) * w) : OnePoint ℂ)) ∧
      conePathLength g (fun t ↦ (((t : ℂ) * w) : OnePoint ℂ)) ≤
        Real.sqrt (c + 1) / (g.divisor ((0 : ℂ) : OnePoint ℂ) + 1) *
          ‖w‖ ^ (g.divisor ((0 : ℂ) : OnePoint ℂ) + 1) := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) * w; let d₀ := g.divisor ((0 : ℂ) : OnePoint ℂ)
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ ball (0 : ℂ) δ \ {0} := fun t ht ↦
    ⟨by simp only [f, mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; nlinarith [ht.2, hwδ, hnw],
      by simp [f, Complex.ofReal_ne_zero.mpr ht.1.ne', hw0]⟩
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (g.density (f t)) * ‖w‖ ≤
        Real.sqrt (c + 1) * ‖w‖ ^ (d₀ + 1) * t ^ d₀ := fun t ht ↦ by
    have hnorm : ‖f t‖ = t * ‖w‖ := by simp [f, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hsq := Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg
      (mul_pos ht.1 hnw).le _), (sq_sqrt_mul_rpow hc (mul_pos ht.1 hnw).le).symm ▸
      hnorm ▸ (hbound (f t) (hmem t ht)).2⟩
    calc Real.sqrt (g.density (f t)) * ‖w‖
        ≤ (Real.sqrt (c + 1) * (t * ‖w‖) ^ d₀) * ‖w‖ := mul_le_mul_of_nonneg_right hsq hnw.le
      _ = Real.sqrt (c + 1) * ‖w‖ ^ (d₀ + 1) * t ^ d₀ := by
          rw [Real.mul_rpow ht.1.le hnw.le, Real.rpow_add_one hnw.ne']; ring
  have hcont_sp : ContinuousOn (fun t ↦ Real.sqrt (g.density (f t)) * ‖w‖) (Ioo 0 1) :=
    fun t ht ↦ ((Real.continuous_sqrt.continuousAt.comp ((continuousAt_density_of_notMem
      (hbound _ (hmem t ht)).1).comp (by fun_prop : Continuous f).continuousAt)).mul
      continuousAt_const).continuousWithinAt
  have hint_ub : IntegrableOn (fun t : ℝ ↦ Real.sqrt (c + 1) * ‖w‖ ^ (d₀ + 1) * t ^ d₀)
      (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_rpow' (g.gt_neg_one _)).const_mul _)
  have hint : IntegrableOn (fun t ↦ Real.sqrt (g.density (f t)) * ‖w‖) (Ioo 0 1) :=
    hint_ub.mono' (hcont_sp.aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnw.le)]; exact hle t ht)
  obtain ⟨hadm, hlen⟩ := isAdmissibleConePath_of_coe_Ioo g ((0 : ℂ) : OnePoint ℂ) (w : OnePoint ℂ)
    (γ := OnePoint.some ∘ f) (f := f) (by simp [f]) (by simp [f])
    (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn (fun _ _ ↦ rfl)
    (fun t ht ↦ (hbound _ (hmem t ht)).1)
    (fun _ _ ↦ ((Complex.ofRealCLM.contDiff.mul contDiff_const).of_le le_top).contDiffAt)
    (fun t _ ↦ by simpa [f] using (hasDerivAt_ofReal t).mul_const w) hint
  refine ⟨hadm, hlen ▸ (setIntegral_mono_on hint hint_ub measurableSet_Ioo hle).trans_eq ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (g.gt_neg_one _)), Real.one_rpow,
    Real.zero_rpow (by linarith [g.gt_neg_one ((0 : ℂ) : OnePoint ℂ)] : d₀ + 1 ≠ 0), sub_zero]
  simp only [d₀]; ring

private lemma segment_admissible {g : ConeSphericalMetric} {z₁ z₂ : ℂ}
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1,
      ((((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) : OnePoint ℂ) ∉ g.divisor.support) :
    IsAdmissibleConePath g z₁ z₂
      (fun t ↦ ((((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) : OnePoint ℂ)) := by
  let f : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hsp : ContinuousOn (fun t ↦ Real.sqrt (g.density (f t)) * ‖z₂ - z₁‖) (Icc 0 1) :=
    fun t ht ↦ ((Real.continuous_sqrt.continuousAt.comp ((continuousAt_density_of_notMem
      (havoid t ht)).comp (by fun_prop : Continuous f).continuousAt (x := t))).mul
      continuousAt_const).continuousWithinAt
  exact (isAdmissibleConePath_of_coe_Ioo g z₁ z₂ (γ := OnePoint.some ∘ f) (f := f)
    (by simp [f]) (by simp [f]) (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
    (fun _ _ ↦ rfl) (fun t ht ↦ havoid t (Ioo_subset_Icc_self ht))
    (fun _ _ ↦ ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      contDiff_const).add (Complex.ofRealCLM.contDiff.mul contDiff_const)).of_le le_top).contDiffAt)
    (fun t _ ↦ ((hasDerivAt_ofReal_comp ((hasDerivAt_id' t).const_sub 1)).mul_const z₁).add
      ((hasDerivAt_ofReal t).mul_const z₂) |>.congr_deriv (by push_cast; ring))
    (hsp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).1

private lemma coneSpeed_affine_Ioo {g : ConeSphericalMetric} {γ : ℝ → OnePoint ℂ}
    {a c p q : ℝ} (hc : 0 < c) (hpq : p ≤ q)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Ioo p q)), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (a + c * t))
    (hint : IntegrableOn (coneSpeed g γ) (Ioo (a + c * p) (a + c * q))) :
    IntegrableOn (coneSpeed g (fun s ↦ γ (a + c * s))) (Ioo p q) ∧
      ∫ t in Ioo p q, coneSpeed g (fun s ↦ γ (a + c * s)) t =
        ∫ u in Ioo (a + c * p) (a + c * q), coneSpeed g γ u := by
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo p q)),
      coneSpeed g (fun s ↦ γ (a + c * s)) t = c * coneSpeed g γ (a + c * t) := by
    filter_upwards [hdiff] with t ht
    rw [coneSpeed_def, coneSpeed_def]
    have hcomp := (differentiableAt_chart_of_contMDiffAt ht).hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id' t).const_mul c).const_add a :
        HasDerivAt (fun s : ℝ ↦ a + c * s) c t)
    change _ * ‖deriv ((fun s ↦ chartAt ℂ (γ (a + c * t)) (γ s)) ∘ (fun s ↦ a + c * s)) t‖ = _
    rw [hcomp.deriv, norm_smul, Real.norm_of_nonneg hc.le]; ring
  have hle : a + c * p ≤ a + c * q := add_le_add_right (mul_le_mul_of_nonneg_left hpq hc.le) a
  have h1 := (((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr hint).comp_add_left
    a).comp_mul_left (c := c)
  rw [show (a + c * p - a) / c = p by field_simp [hc.ne']; ring,
    show (a + c * q - a) / c = q by field_simp [hc.ne']; ring] at h1
  have hc_int : IntervalIntegrable (fun t ↦ c * coneSpeed g γ (a + c * t)) volume p q :=
    (show IntervalIntegrable (fun t ↦ coneSpeed g γ (a + c * t)) volume p q by
      simpa only [add_comm] using h1).const_mul c
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mp hc_int).congr
    (hae.mono fun _ ht ↦ ht.symm), ?_⟩
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ coneSpeed g γ (a + u)) hc.ne',
    intervalIntegral.integral_comp_add_left, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul, add_comm a (c * p), add_comm a (c * q),
    add_comm (c * p) a, add_comm (c * q) a, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo]

private def concatPath (γ₁ γ₂ : ℝ → OnePoint ℂ) (t : ℝ) : OnePoint ℂ :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

private lemma isAdmissibleConePath_concat {g : ConeSphericalMetric} {p x q : OnePoint ℂ}
    {γ₁ γ₂ : ℝ → OnePoint ℂ} (hx : x ∉ g.divisor.support)
    (h₁ : IsAdmissibleConePath g p x γ₁) (h₂ : IsAdmissibleConePath g x q γ₂) :
    IsAdmissibleConePath g p q (concatPath γ₁ γ₂) ∧
      conePathLength g (concatPath γ₁ γ₂) = conePathLength g γ₁ + conePathLength g γ₂ := by
  classical
  rcases (isAdmissibleConePath_iff _ _ _ _).mp h₁ with ⟨h10, h11, h1c, h1s, ⟨F₁, h1d⟩, h1i⟩
  rcases (isAdmissibleConePath_iff _ _ _ _).mp h₂ with ⟨h20, h21, h2c, h2s, ⟨F₂, h2d⟩, h2i⟩
  have hcont : ContinuousOn (concatPath γ₁ γ₂) (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (h1c.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ by
        rw [concatPath, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]; rfl
    · exact (h2c.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ by
        by_cases hteq : t = 1 / 2
        · subst hteq; simp [concatPath, h11]; norm_num [h20]
        · rw [concatPath, ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm h ht.1) hteq]; rfl
  have hsupp : ∀ t ∈ Ioo (0 : ℝ) 1, concatPath γ₁ γ₂ t ∉ g.divisor.support := fun t ht ↦ by
    by_cases hle : t ≤ 1 / 2
    · by_cases hteq : t = 1 / 2
      · subst hteq; simp [concatPath, h11, hx]
      · rw [concatPath, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        exact h1s (2 * t) ⟨by linarith [ht.1], by linarith [lt_of_le_of_ne hle hteq]⟩
    · rw [concatPath, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact h2s (2 * t - 1) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  let F : Finset ℝ :=
    insert (1 / 2) (F₁.image (fun y : ℝ ↦ y / 2) ∪ F₂.image (fun y : ℝ ↦ (y + 1) / 2))
  have hnot1 : ∀ t ∈ Ioo 0 (1 / 2) \ (F : Set ℝ), 2 * t ∉ (F₁ : Set ℝ) := fun t ⟨_, htn⟩ hm ↦
    htn (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨2 * t, hm, by ring⟩))))
  have hnot2 : ∀ t ∈ Ioo (1 / 2) 1 \ (F : Set ℝ), 2 * t - 1 ∉ (F₂ : Set ℝ) := fun t ⟨_, htn⟩ hm ↦
    htn (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨2 * t - 1, hm, by ring⟩))))
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (concatPath γ₁ γ₂) t := fun t ⟨ht, htn⟩ ↦ by
    have hne : t ≠ 1 / 2 := fun h ↦ htn (Finset.mem_coe.mpr (by rw [h]; simp [F]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((h1d (2 * t) ⟨⟨by linarith [ht.1], by linarith⟩, hnot1 t ⟨⟨ht.1, hlt⟩, htn⟩⟩).comp
        t ((contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
          rw [concatPath, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]; rfl)
    · exact ((h2d (2 * t - 1) ⟨⟨by linarith, by linarith [ht.2]⟩,
        hnot2 t ⟨⟨hgt, ht.2⟩, htn⟩⟩).comp t (((contDiff_const.mul contDiff_id).sub
          contDiff_const).contDiffAt.contMDiffAt)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          rw [concatPath, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]; rfl)
  have hnull : volume (F : Set ℝ) = 0 := F.finite_toSet.measure_zero volume
  have he1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 (1 / 2))),
      coneSpeed g (concatPath γ₁ γ₂) t = coneSpeed g (fun s ↦ γ₁ (0 + 2 * s)) t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ coneSpeed_congr_nhds g
      (eventually_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ by
        rw [concatPath, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]; simp only [zero_add])
  have he2 : ∀ᵐ t ∂(volume.restrict (Ioo (1 / 2) 1)),
      coneSpeed g (concatPath γ₁ γ₂) t = coneSpeed g (fun s ↦ γ₂ (-1 + 2 * s)) t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ coneSpeed_congr_nhds g
      (eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by
        rw [concatPath, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]; ring_nf)
  obtain ⟨hi1b, hi1e⟩ := coneSpeed_affine_Ioo (g := g) (γ := γ₁) (a := 0) (c := 2) (p := 0)
    (q := 1 / 2) zero_lt_two (by norm_num) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (compl_mem_ae_iff.mpr
        hnull)] with t ht htn
      simpa using h1d (2 * t) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hnot1 t ⟨ht, htn⟩⟩)
    (by norm_num; exact h1i)
  obtain ⟨hi2b, hi2e⟩ := coneSpeed_affine_Ioo (g := g) (γ := γ₂) (a := -1) (c := 2) (p := 1 / 2)
    (q := 1) zero_lt_two (by norm_num) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (compl_mem_ae_iff.mpr
        hnull)] with t ht htn
      simpa [sub_eq_add_neg, add_comm] using
        h2d (2 * t - 1) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hnot2 t ⟨ht, htn⟩⟩)
    (by norm_num; exact h2i)
  have hi1 : IntegrableOn (coneSpeed g (concatPath γ₁ γ₂)) (Ioo 0 (1 / 2)) :=
    hi1b.congr (he1.mono fun _ h ↦ h.symm)
  have hi2co : IntegrableOn (coneSpeed g (concatPath γ₁ γ₂)) (Ico (1 / 2) 1) :=
    IntegrableOn.congr_set_ae (hi2b.congr (he2.mono fun _ h ↦ h.symm)) Ioo_ae_eq_Ico.symm
  have hun : Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2) 1 = Ioo 0 1 :=
    Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le.mpr h1.2) h2.1
  refine ⟨⟨by simp [concatPath, h10], by
      rw [concatPath, ite_eq_right_iff.mpr (by intro h; norm_num at h)]; norm_num [h21],
    hcont, hsupp, ⟨F, hdiff⟩, hun ▸ hi1.union hi2co⟩, ?_⟩
  rw [conePathLength_def, conePathLength_def, conePathLength_def]
  conv_lhs => rw [← hun, setIntegral_union hdisj measurableSet_Ico hi1 hi2co,
    setIntegral_congr_set Ioo_ae_eq_Ico.symm, integral_congr_ae he1, integral_congr_ae he2,
    hi1e, hi2e]
  norm_num

private lemma isAdmissibleConePath_reparam_Icc {g : ConeSphericalMetric}
    {γ : ℝ → OnePoint ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hcont : ContinuousOn γ (Icc 0 1)) (hsupp : ∀ t ∈ Ioo 0 1, γ t ∉ g.divisor.support)
    {F : Finset ℝ} (hdiff : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ t)
    (hint : IntegrableOn (coneSpeed g γ) (Ioo 0 1)) :
    IsAdmissibleConePath g (γ a) (γ b) (fun t ↦ γ (a + (b - a) * t)) ∧
      conePathLength g (fun t ↦ γ (a + (b - a) * t)) = ∫ t in Ioo a b, coneSpeed g γ t := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, a + (b - a) * t ∈ Ioo 0 1 := fun t ht ↦
    ⟨by nlinarith [ht.1, hba, ha], by nlinarith [ht.2, hba, hb]⟩
  let F' : Finset ℝ := F.image (fun u : ℝ ↦ (u - a) / (b - a))
  have hnot : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F' : Set ℝ), a + (b - a) * t ∉ (F : Set ℝ) :=
    fun t ⟨_, htn⟩ hm ↦ htn (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨a + (b - a) * t, hm, by field_simp [hba.ne']; ring⟩))
  obtain ⟨hc_int, hc_eq⟩ := coneSpeed_affine_Ioo (g := g) (γ := γ) (a := a) (c := b - a)
    (p := 0) (q := 1) hba zero_le_one (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (F'.finite_toSet.measure_zero volume))] with
        t ht htn
      exact hdiff _ ⟨hmem t ht, hnot t ⟨ht, htn⟩⟩)
    (by simpa [mul_zero, mul_one, add_zero, add_sub_cancel] using
      hint.mono_set (Ioo_subset_Ioo ha hb))
  refine ⟨⟨by simp, by simp [add_sub_cancel],
    hcont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht ↦ ⟨by nlinarith [ht.1, hba, ha], by nlinarith [ht.2, hba, hb]⟩,
    fun t ht ↦ hsupp _ (hmem t ht),
    ⟨F', fun t ht ↦ (hdiff _ ⟨hmem t ht.1, hnot t ht⟩).comp t
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt.contMDiffAt)⟩,
    hc_int⟩, ?_⟩
  rw [conePathLength_def]; simpa [mul_zero, mul_one, add_zero, add_sub_cancel] using hc_eq

private lemma exists_two_seg_path {g : ConeSphericalMetric} {z₁ z₂ : ℂ}
    (hz₁ : (z₁ : OnePoint ℂ) ∉ g.divisor.support)
    (hz₂ : (z₂ : OnePoint ℂ) ∉ g.divisor.support) :
    ∃ γ, IsAdmissibleConePath g z₁ z₂ γ := by
  by_cases hzz : z₁ = z₂
  · subst hzz; exact ⟨_, segment_admissible fun t _ ↦ by
      rwa [show ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₁ = z₁ by push_cast; ring]⟩
  let v : ℂ := (z₂ - z₁) * Complex.I
  let mid : ℝ → ℂ := fun r ↦ ((1 / 2 : ℝ) : ℂ) * (z₁ + z₂) + (r : ℂ) * v
  let bad (w : ℂ) (s : ℂ) : ℝ := ((s - w) / (z₂ - z₁)).im / (2 * ((s - w) / (z₂ - z₁)).re)
  let S : Finset ℂ := g.divisor.support.preimage ((↑) : ℂ → OnePoint ℂ)
    (fun _ _ _ _ h ↦ OnePoint.coe_injective h)
  obtain ⟨r, -, hr_not⟩ := ((Ioi_infinite (0 : ℝ)).sdiff
    (S.image (bad z₁) ∪ S.image fun s ↦ -bad z₂ s).finite_toSet).nonempty
  have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hzz)
  have hseg1 : ∀ t ∈ Icc (0 : ℝ) 1,
      ((((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * mid r) : OnePoint ℂ) ∉ g.divisor.support := by
    intro t ht hsupp; rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hz₁ (by simpa using hsupp)
    · let s : ℂ := ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * mid r
      have hdiv : (s - z₁) / (z₂ - z₁) = ((t / 2 : ℝ) : ℂ) + ((t * r : ℝ) : ℂ) * Complex.I := by
        rw [show s - z₁ = (t : ℂ) * (((1 / 2 : ℝ) : ℂ) * (z₂ - z₁) + (r : ℂ) * v) by
          simp only [s, mid]; push_cast; ring]
        dsimp only [v]; field_simp [hne]; push_cast; ring
      have hbad : bad z₁ s = r := by
        simp [bad, hdiv, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
        field_simp [ht0.ne']
      exact hr_not (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨s, Finset.mem_preimage.mpr hsupp, hbad⟩))
  have hseg2 : ∀ t ∈ Icc (0 : ℝ) 1,
      ((((1 - t : ℝ) : ℂ) * mid r + (t : ℂ) * z₂) : OnePoint ℂ) ∉ g.divisor.support := by
    intro t ht hsupp; rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hz₂ (by simpa using hsupp)
    · let s : ℂ := ((1 - t : ℝ) : ℂ) * mid r + (t : ℂ) * z₂
      have hdiv : (s - z₂) / (z₂ - z₁) =
          ((-((1 - t) / 2) : ℝ) : ℂ) + (((1 - t) * r : ℝ) : ℂ) * Complex.I := by
        rw [show s - z₂ = ((1 - t : ℝ) : ℂ) * (((-(1 / 2) : ℝ) : ℂ) * (z₂ - z₁) + (r : ℂ) * v) by
          simp only [s, mid]; push_cast; ring]
        dsimp only [v]; field_simp [hne]; push_cast; ring
      have hbad : -bad z₂ s = r := by
        simp [bad, hdiv, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
        field_simp [sub_ne_zero.mpr ht1.ne']
      exact hr_not (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_preimage.mpr hsupp, hbad⟩))
  exact ⟨_, (isAdmissibleConePath_concat (by simpa using hseg1 1 (by simp))
    (segment_admissible hseg1) (segment_admissible hseg2)).1⟩

private lemma exists_radial_point (g : ConeSphericalMetric) (p : OnePoint ℂ) :
    ∃ z : ℂ, (z : OnePoint ℂ) ∉ g.divisor.support ∧ ∃ γ, IsAdmissibleConePath g p z γ := by
  obtain ⟨A, -, hAp⟩ := exists_su2_smul_eq_zero p
  have hAp_inv : A⁻¹ • ((0 : ℂ) : OnePoint ℂ) = p := by rw [← hAp, inv_smul_smul]
  obtain ⟨c, _, δ, hδ, hbound⟩ := exists_radial_bound_at_zero (g.pullback A⁻¹)
  have hinf : ({w : ℂ | w ∈ ball (0 : ℂ) δ \ {0}}).Infinite :=
    ((Ioo_infinite hδ).image Complex.ofReal_injective.injOn).mono <| by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨by simp [mem_ball, Real.norm_of_nonneg hr.1.le, hr.2], by simp [hr.1.ne']⟩
  have hbad : ({w : ℂ | A⁻¹ • (w : OnePoint ℂ) = ∞}).Finite :=
    (Set.finite_singleton ((A • (∞ : OnePoint ℂ)).elim 0 id)).subset fun w hw ↦ by
      have hw' : (w : OnePoint ℂ) = A • (∞ : OnePoint ℂ) := by rw [← hw, smul_inv_smul]
      simp [← hw']
  obtain ⟨w, hwb, hAne⟩ := (hinf.sdiff hbad).nonempty
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hAne
  have hadm_p := (isAdmissibleConePath_smul_iff g A⁻¹ ((0 : ℂ) : OnePoint ℂ) (w : OnePoint ℂ)
    (fun t ↦ (((t : ℂ) * w) : OnePoint ℂ))).mpr (radial_from_zero_admissible
    (fun z hzb ↦ ⟨(hbound z hzb).1, (hbound z hzb).2.2⟩) (by positivity)
    (by simpa using hwb.2) (by simpa [mem_ball] using hwb.1)).1
  exact ⟨z, by rw [hz]; simpa [Finsupp.mem_support_iff] using (hbound w hwb).1, _,
    by simpa [hAp_inv, ← hz] using hadm_p⟩

/-- Every pair of points `p, q : OnePoint ℂ` is joined by an admissible curve, so `distSingular`
is finite everywhere. -/
theorem exists_admissibleConePath (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    ∃ γ, IsAdmissibleConePath g p q γ := by
  obtain ⟨z₁, hz₁, _, hγ₁⟩ := exists_radial_point g p
  obtain ⟨z₂, hz₂, _, hγ₂⟩ := exists_radial_point g q
  obtain ⟨_, hγm⟩ := exists_two_seg_path hz₁ hz₂
  exact ⟨_, (isAdmissibleConePath_concat hz₂ (isAdmissibleConePath_concat hz₁ hγ₁ hγm).1
    hγ₂.reverse).1⟩

/-- Lower bound on `distSingular g p q` when every admissible path has length `≥ L`. -/
theorem le_distSingular {g : ConeSphericalMetric} {p q : OnePoint ℂ} {L : ℝ}
    (hL : ∀ γ, IsAdmissibleConePath g p q γ → L ≤ conePathLength g γ) :
    L ≤ distSingular g p q := by
  rw [distSingular_def]
  obtain ⟨γ₀, hγ₀⟩ := exists_admissibleConePath g p q
  exact le_csInf ⟨conePathLength g γ₀, γ₀, hγ₀, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hL γ hγ

/-- Zero self-distance for `distSingular`. -/
@[simp] theorem distSingular_self (g : ConeSphericalMetric) (p : OnePoint ℂ) :
    distSingular g p p = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (distSingular_nonneg g p p)
  rw [zero_add]
  obtain ⟨A, -, hAp⟩ := exists_su2_smul_eq_zero p
  rw [show p = A⁻¹ • ((0 : ℂ) : OnePoint ℂ) by rw [← hAp, inv_smul_smul], ← distSingular_pullback]
  obtain ⟨c, _, δ, hδ, hbound⟩ := exists_radial_bound_at_zero (g.pullback A⁻¹)
  let g' := g.pullback A⁻¹; let α := g'.divisor ((0 : ℂ) : OnePoint ℂ) + 1
  have hα : 0 < α := by linarith [g'.gt_neg_one ((0 : ℂ) : OnePoint ℂ)]
  obtain ⟨r, ⟨hr0, hrδ⟩, hr_eps⟩ :=
    exists_small_rpow_lt (C := 2 * (Real.sqrt (c + 1) / α)) hα hε hδ
  have hw0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hwδ : ‖(r : ℂ)‖ < δ := by simpa [Real.norm_of_nonneg hr0.le] using hrδ
  obtain ⟨hγ_adm, hγ_len⟩ := radial_from_zero_admissible
    (fun z hzb ↦ ⟨(hbound z hzb).1, (hbound z hzb).2.2⟩) (by positivity) hw0 hwδ
  have hloop := isAdmissibleConePath_concat
    (hbound (r : ℂ) ⟨by simpa [mem_ball] using hwδ, by simpa using hw0⟩).1
    hγ_adm hγ_adm.reverse
  refine (distSingular_le_conePathLength hloop.1).trans ?_
  rw [hloop.2, conePathLength_reverse hγ_adm, ← two_mul]
  have hmul := mul_le_mul_of_nonneg_left hγ_len zero_le_two
  simp only [Complex.norm_real, Real.norm_of_nonneg hr0.le] at hmul
  change 2 * conePathLength g' _ ≤ 2 * (Real.sqrt (c + 1) / α * r ^ α) at hmul
  linarith [hmul, hr_eps]

/-- Symmetry of `distSingular`. -/
theorem distSingular_comm (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    distSingular g p q = distSingular g q p := by
  have hle : ∀ x y : OnePoint ℂ, distSingular g x y ≤ distSingular g y x := fun x y ↦
    le_distSingular fun γ hγ ↦ (conePathLength_reverse hγ).symm ▸
      distSingular_le_conePathLength hγ.reverse
  exact le_antisymm (hle p q) (hle q p)

private lemma sub_le_integral_of_hasDerivAt_off_countable
    {f u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : s.Countable)
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ s, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ u t)
    (hu : IntegrableOn u (Ioo a b)) : f b - f a ≤ ∫ t in Ioo a b, u t := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), deriv f t ≤ u t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hs.measure_zero volume))] with t ht hts
    obtain ⟨d, hd, hle⟩ := hderiv t ⟨ht, hts⟩; rw [hd.deriv]; exact (le_abs_self d).trans hle
  have hle_i : ∀ᵐ t ∂(volume.restrict (Ι a b)), ‖deriv f t‖ ≤ u t := by
    rw [uIoc_of_le hab_lt.le, ← Ioo_union_right hab_lt]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.union (measurableSet_singleton b)),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b)),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hs.measure_zero volume))] with t ht htb hts
    rcases ht with ht | htb'
    · obtain ⟨d, hd, hle⟩ := hderiv t ⟨ht, hts⟩; simpa [hd.deriv] using hle
    · exact absurd htb' htb
  have hf_int : IntervalIntegrable (deriv f) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab_lt.le).mpr hu).mono_fun'
      (measurable_deriv f).aestronglyMeasurable hle_i
  have hftc : ∫ t in Ioo a b, deriv f t = f b - f a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_lt.le]
    exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab_lt.le hs hf
      (fun t ht ↦ by obtain ⟨d, hd, _⟩ := hderiv t ht; rwa [hd.deriv]) hf_int
  rw [← hftc]
  exact MeasureTheory.integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab_lt.le).mp hf_int) hu hae

private lemma norm_hasDerivAt_of_ne_zero {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) (hne : z t ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ ‖z s‖) d t ∧ |d| ≤ ‖z'‖ := by
  have hsq : HasDerivAt (fun s ↦ inner ℝ (z s) (z s)) (2 * inner ℝ (z t) z') t := by
    have h2 := hz.inner ℝ hz; rwa [real_inner_comm (z t) z', ← two_mul] at h2
  have hne_sq : inner ℝ (z t) (z t) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hrt := (hsq.sqrt hne_sq).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ norm_eq_sqrt_real_inner (z s))
  rw [← norm_eq_sqrt_real_inner] at hrt
  refine ⟨(2 * inner ℝ (z t) z') / (2 * ‖z t‖), hrt, ?_⟩
  have hnz : ‖z t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [show (2 * inner ℝ (z t) z') / (2 * ‖z t‖) = inner ℝ (z t) z' / ‖z t‖ by field_simp [hnz],
    abs_div, abs_of_pos (norm_pos_iff.mpr hne)]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
    (by simpa [mul_comm] using abs_real_inner_le_norm (z t) z')

private lemma exists_ball_avoid_point (p : OnePoint ℂ) (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ r > 0, p ∉ OnePoint.some '' closedBall (0 : ℂ) r := by
  cases p with
  | infty => exact ⟨1, one_pos, fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h⟩
  | coe z =>
    have hnw : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hp (by simp [h0])
    exact ⟨‖z‖ / 2, half_pos hnw, fun ⟨w, hw, hwe⟩ ↦ by
      obtain rfl := OnePoint.coe_injective hwe
      simp only [mem_closedBall, dist_zero_right] at hw; linarith⟩

private lemma exists_conePath_lt (g : ConeSphericalMetric) (p q : OnePoint ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ, IsAdmissibleConePath g p q γ ∧ conePathLength g γ < distSingular g p q + ε := by
  obtain ⟨γ₀, hγ₀⟩ := exists_admissibleConePath g p q
  let S : Set ℝ := conePathLength g '' {γ | IsAdmissibleConePath g p q γ}
  have hlt : sInf S < distSingular g p q + ε := by rw [← distSingular_def]; linarith
  have hbb : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact conePathLength_nonneg g _⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hlt'⟩ := (csInf_lt_iff hbb ⟨conePathLength g γ₀, γ₀, hγ₀, rfl⟩).mp hlt
  exact ⟨γ, hγ, hlt'⟩

private lemma circularArc_admissible {g : ConeSphericalMetric} {c δ ρ : ℝ}
    (hρ0 : 0 < ρ) (hρδ : ρ < δ)
    (hbound : ∀ z ∈ ball (0 : ℂ) δ \ {0}, (z : OnePoint ℂ) ∉ g.divisor.support ∧
      g.density z ≤ (c + 1) * ‖z‖ ^ (2 * g.divisor ((0 : ℂ) : OnePoint ℂ)))
    (hc : 0 ≤ c + 1) (z₁ z₂ : ℂ) (hz₁ : ‖z₁‖ = ρ) (hz₂ : ‖z₂‖ = ρ) :
    let η : ℝ → OnePoint ℂ := fun t ↦
      (((ρ : ℂ) * Complex.exp ((((1 - t) * z₁.arg + t * z₂.arg : ℝ) : ℂ) * Complex.I)) :
        OnePoint ℂ)
    IsAdmissibleConePath g z₁ z₂ η ∧ conePathLength g η ≤
      2 * Real.pi * Real.sqrt (c + 1) * ρ ^ (g.divisor ((0 : ℂ) : OnePoint ℂ) + 1) := by
  intro η; let θ₁ := z₁.arg; let θ₂ := z₂.arg; let d₀ := g.divisor ((0 : ℂ) : OnePoint ℂ)
  let f : ℝ → ℂ :=
    fun t ↦ (ρ : ℂ) * Complex.exp ((((1 - t) * θ₁ + t * θ₂ : ℝ) : ℂ) * Complex.I)
  have hf_norm : ∀ t : ℝ, ‖f t‖ = ρ := fun t ↦ by
    dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf_mem : ∀ t : ℝ, f t ∈ ball (0 : ℂ) δ \ {0} := fun t ↦
    ⟨by simpa [mem_ball, hf_norm t] using hρδ,
      fun h0 ↦ hρ0.ne' ((hf_norm t).symm.trans (by rw [h0, norm_zero]))⟩
  have hf_der : ∀ t : ℝ, HasDerivAt f (f t * (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ₁ + s * θ₂) (θ₂ - θ₁) t :=
      ((((hasDerivAt_id' t).const_sub 1).mul_const θ₁).add
        ((hasDerivAt_id' t).mul_const θ₂)).congr_deriv (by ring)
    simpa [f, mul_assoc] using ((hasDerivAt_ofReal_comp hlin).mul_const Complex.I).cexp.const_mul
      (ρ : ℂ)
  have hnd : ∀ t : ℝ, ‖f t * (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I)‖ = ρ * |θ₂ - θ₁| := fun t ↦ by
    rw [norm_mul, hf_norm t, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
  have hsp : Continuous (fun t ↦ Real.sqrt (g.density (f t)) *
      ‖f t * (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I)‖) :=
    (Real.continuous_sqrt.comp (continuous_iff_continuousAt.mpr fun t ↦
      (continuousAt_density_of_notMem (hbound _ (hf_mem t)).1).comp
        (by fun_prop : Continuous f).continuousAt)).mul
      ((continuous_congr hnd).mpr continuous_const)
  have hle : ∀ t : ℝ, Real.sqrt (g.density (f t)) * ‖f t * (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * Real.sqrt (c + 1) * ρ ^ (d₀ + 1) := fun t ↦ by
    rw [hnd t]
    have hsq := Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hρ0.le _), (sq_sqrt_mul_rpow hc hρ0.le).symm ▸
      hf_norm t ▸ (hbound (f t) (hf_mem t)).2⟩
    have h1 := Complex.arg_mem_Ioc z₁; have h2 := Complex.arg_mem_Ioc z₂
    calc Real.sqrt (g.density (f t)) * (ρ * |θ₂ - θ₁|)
        ≤ (Real.sqrt (c + 1) * ρ ^ d₀) * (ρ * (2 * Real.pi)) := mul_le_mul hsq
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h1.2, h2.1],
            by linarith [h1.1, h2.2]⟩) hρ0.le) (by positivity) (by positivity)
      _ = 2 * Real.pi * Real.sqrt (c + 1) * ρ ^ (d₀ + 1) := by
          rw [Real.rpow_add_one hρ0.ne']; ring
  obtain ⟨hadm, hlen⟩ := isAdmissibleConePath_of_coe_Ioo g (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ)
    (γ := OnePoint.some ∘ f) (f := f)
    (by simpa [f, θ₁, hz₁] using congrArg OnePoint.some (Complex.norm_mul_exp_arg_mul_I z₁))
    (by simpa [f, θ₂, hz₂] using congrArg OnePoint.some (Complex.norm_mul_exp_arg_mul_I z₂))
    (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn (fun _ _ ↦ rfl)
    (fun t _ ↦ (hbound _ (hf_mem t)).1)
    (fun _ _ ↦ ((contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℂ).restrict_scalars ℝ).comp
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const |>.add
        (contDiff_id.mul contDiff_const))).mul contDiff_const))).of_le le_top).contDiffAt)
    (fun t _ ↦ hf_der t) (hsp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine ⟨hadm, ?_⟩
  rw [show η = OnePoint.some ∘ f from rfl, hlen]
  exact (setIntegral_mono_on (hsp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun t _ ↦ hle t).trans (by simp [d₀])

private lemma hitting_closedBall_boundary_right {γ : ℝ → OnePoint ℂ} {ρ : ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = ((0 : ℂ) : OnePoint ℂ))
    (h1 : γ 1 ∉ OnePoint.some '' closedBall (0 : ℂ) ρ) (hρ0 : 0 < ρ) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ z₁ : ℂ, ‖z₁‖ = ρ ∧ γ t₁ = (z₁ : OnePoint ℂ) ∧
      ∀ t ∈ Ico 0 t₁, γ t ∈ OnePoint.some '' ball (0 : ℂ) ρ := by
  let S : Set ℝ := Icc 0 1 ∩ {t : ℝ | γ t ∉ OnePoint.some '' ball (0 : ℂ) ρ}
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_compl_iff.mpr (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball))
  let t₁ := sInf S
  have ht₁ : t₁ ∈ S := hSc.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩,
    fun ⟨z, hz, hze⟩ ↦ h1 ⟨z, ball_subset_closedBall hz, hze⟩⟩ ⟨0, fun _ (ht : _ ∈ S) ↦ ht.1.1⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 fun h ↦ ht₁.2 ⟨0, mem_ball_self hρ0, h ▸ h0.symm⟩
  have hco : ∀ t ∈ Ico 0 t₁, γ t ∈ OnePoint.some '' ball (0 : ℂ) ρ := fun t ht ↦ by
    by_contra hnot; exact absurd (csInf_le ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
      ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, hnot⟩) (not_le.mpr ht.2)
  have hle_f : 𝓝[<] t₁ ≤ 𝓝[Icc 0 1] t₁ := nhdsWithin_le_iff.mpr
    (mem_of_superset (Ico_mem_nhdsLT ht₁_pos) fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁.1.2⟩)
  obtain ⟨z₁, hz₁_cb, hz₁_eq⟩ := ((isCompact_closedBall (0 : ℂ) ρ).image
    OnePoint.continuous_coe).isClosed.mem_of_tendsto ((hc t₁ ht₁.1).mono_left hle_f)
    (eventually_of_mem (Ico_mem_nhdsLT ht₁_pos) fun s hs ↦
      let ⟨w, hw, hwe⟩ := hco s hs; ⟨w, ball_subset_closedBall hw, hwe⟩)
  exact ⟨t₁, ⟨ht₁_pos, lt_of_le_of_ne ht₁.1.2 fun h ↦ h1 ⟨z₁, hz₁_cb, hz₁_eq.trans (h ▸ rfl)⟩⟩,
    z₁, le_antisymm (by simpa [mem_closedBall] using hz₁_cb)
      (not_lt.mp fun hlt ↦ ht₁.2 ⟨z₁, by simpa [mem_ball] using hlt, hz₁_eq⟩),
    hz₁_eq.symm, hco⟩

private lemma hitting_closedBall_boundary_left {γ : ℝ → OnePoint ℂ} {ρ : ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∉ OnePoint.some '' closedBall (0 : ℂ) ρ)
    (h1 : γ 1 = ((0 : ℂ) : OnePoint ℂ)) (hρ0 : 0 < ρ) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ z₁ : ℂ, ‖z₁‖ = ρ ∧ γ t₁ = (z₁ : OnePoint ℂ) := by
  obtain ⟨s, hs, z₁, hn, he, _⟩ := hitting_closedBall_boundary_right
    (hc.comp (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn
      fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by simpa using h1) (by simpa using h0) hρ0
  exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, z₁, hn, he⟩

private lemma distSingular_triangle_zero (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    distSingular g p q ≤ distSingular g p ((0 : ℂ) : OnePoint ℂ) +
      distSingular g ((0 : ℂ) : OnePoint ℂ) q := by
  by_cases hp0 : p = ((0 : ℂ) : OnePoint ℂ); · subst hp0; simp
  by_cases hq0 : q = ((0 : ℂ) : OnePoint ℂ); · subst hq0; simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, _, δ, hδ, hbound⟩ := exists_radial_bound_at_zero g
  have hα : 0 < g.divisor ((0 : ℂ) : OnePoint ℂ) + 1 := by
    linarith [g.gt_neg_one ((0 : ℂ) : OnePoint ℂ)]
  obtain ⟨rp, hrp, hp_out⟩ := exists_ball_avoid_point p hp0
  obtain ⟨rq, hrq, hq_out⟩ := exists_ball_avoid_point q hq0
  obtain ⟨ρ, ⟨hρ0, hρ_top⟩, hρ_eps⟩ := exists_small_rpow_lt
    (C := 2 * Real.pi * Real.sqrt (c + 1)) hα (by positivity : 0 < ε / 3)
    (lt_min hδ (lt_min hrp hrq))
  have hρδ : ρ < δ := lt_of_lt_of_le hρ_top (min_le_left _ _)
  have hnot : ∀ {u : OnePoint ℂ} {ru : ℝ}, ρ ≤ ru → u ∉ OnePoint.some '' closedBall (0 : ℂ) ru →
      u ∉ OnePoint.some '' closedBall (0 : ℂ) ρ := fun hle hu ⟨z, hz, hze⟩ ↦
    hu ⟨z, closedBall_subset_closedBall hle hz, hze⟩
  obtain ⟨γ₁, hγ₁, hL₁⟩ := exists_conePath_lt g p ((0 : ℂ) : OnePoint ℂ) (by positivity : 0 < ε / 3)
  obtain ⟨γ₂, hγ₂, hL₂⟩ := exists_conePath_lt g ((0 : ℂ) : OnePoint ℂ) q (by positivity : 0 < ε / 3)
  rcases (isAdmissibleConePath_iff _ _ _ _).mp hγ₁ with ⟨h10, h11, h1c, h1s, ⟨F₁, h1d⟩, h1i⟩
  rcases (isAdmissibleConePath_iff _ _ _ _).mp hγ₂.reverse with
    ⟨h2r0, h2r1, h2rc, h2rs, ⟨F₂r, h2rd⟩, h2ri⟩
  obtain ⟨t₁, ht₁, z₁, hz₁n, hz₁e⟩ := hitting_closedBall_boundary_left h1c
    (h10.symm ▸ hnot (le_trans hρ_top.le (le_trans (min_le_right _ _) (min_le_left _ _))) hp_out)
    h11 hρ0
  obtain ⟨t₂r, ht₂r, z₂, hz₂n, hz₂e⟩ := hitting_closedBall_boundary_left h2rc
    (h2r0.symm ▸ hnot (le_trans hρ_top.le (le_trans (min_le_right _ _) (min_le_right _ _))) hq_out)
    h2r1 hρ0
  have hz_not : ∀ z : ℂ, ‖z‖ = ρ → (z : OnePoint ℂ) ∉ g.divisor.support := fun z hz ↦
    (hbound z ⟨by simpa [mem_ball, hz] using hρδ,
      fun h0 ↦ hρ0.ne' (hz.symm.trans (by rw [mem_singleton_iff.mp h0, norm_zero]))⟩).1
  obtain ⟨hp1_adm, hp1_len⟩ :=
    isAdmissibleConePath_reparam_Icc le_rfl ht₁.1 ht₁.2.le h1c h1s h1d h1i
  obtain ⟨hp2_adm, hp2_len⟩ :=
    isAdmissibleConePath_reparam_Icc le_rfl ht₂r.1 ht₂r.2.le h2rc h2rs h2rd h2ri
  rw [h10, hz₁e] at hp1_adm; rw [h2r0, hz₂e] at hp2_adm
  obtain ⟨harc_adm, harc_len⟩ := circularArc_admissible hρ0 hρδ
    (fun z hzb ↦ ⟨(hbound z hzb).1, (hbound z hzb).2.2⟩) (by positivity) z₁ z₂ hz₁n hz₂n
  have h12 := isAdmissibleConePath_concat (hz_not z₁ hz₁n) hp1_adm harc_adm
  have h123 := isAdmissibleConePath_concat (hz_not z₂ hz₂n) h12.1 hp2_adm.reverse
  have hle_L1 : conePathLength g (fun t ↦ γ₁ (0 + (t₁ - 0) * t)) ≤ conePathLength g γ₁ :=
    hp1_len ▸ conePathLength_def g γ₁ ▸ setIntegral_mono_set h1i
      (Eventually.of_forall fun t ↦ coneSpeed_nonneg g γ₁ t)
      (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo le_rfl ht₁.2.le h)
  have hle_L2 : conePathLength g (fun t ↦ γ₂ (1 - (0 + (t₂r - 0) * (1 - t)))) ≤
      conePathLength g γ₂ := by
    rw [conePathLength_reverse hp2_adm, hp2_len, ← conePathLength_reverse hγ₂, conePathLength_def]
    exact setIntegral_mono_set h2ri (Eventually.of_forall fun t ↦ coneSpeed_nonneg g _ t)
      (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo le_rfl ht₂r.2.le h)
  have hlen := distSingular_le_conePathLength h123.1
  rw [h123.2, h12.2] at hlen; linarith [hlen, hle_L1, hle_L2, harc_len, hρ_eps, hL₁, hL₂]

/-- Triangle inequality for `distSingular`. -/
theorem distSingular_triangle (g : ConeSphericalMetric) (p x q : OnePoint ℂ) :
    distSingular g p q ≤ distSingular g p x + distSingular g x q := by
  by_cases hx : x ∈ g.divisor.support
  · obtain ⟨A, -, hAx⟩ := exists_su2_smul_eq_zero x
    simpa [← hAx] using distSingular_triangle_zero (g.pullback A⁻¹) (A • p) (A • q)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ₁, hγ₁, hL₁⟩ := exists_conePath_lt g p x (by positivity : 0 < ε / 2)
    obtain ⟨γ₂, hγ₂, hL₂⟩ := exists_conePath_lt g x q (by positivity : 0 < ε / 2)
    have hc := isAdmissibleConePath_concat hx hγ₁ hγ₂
    linarith [distSingular_le_conePathLength hc.1, hc.2]

private lemma continuousOn_affineChart_comp {γ : ℝ → OnePoint ℂ} {s : Set ℝ}
    (hc : ContinuousOn γ s) (hne : ∀ t ∈ s, γ t ≠ ∞) :
    ContinuousOn (affineChart ∘ γ) s := fun t ht ↦ by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff]
  refine (hc t ht).congr (fun u hu ↦ ?_) ?_
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hne u hu); simp [← hw]
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hne t ht); simp [← hw]

private lemma distSingular_pos_of_ne_zero (g : ConeSphericalMetric) {q : OnePoint ℂ}
    (hq : q ≠ ((0 : ℂ) : OnePoint ℂ)) : 0 < distSingular g ((0 : ℂ) : OnePoint ℂ) q := by
  obtain ⟨c, hc, δ, hδ, hbound⟩ := exists_radial_bound_at_zero g
  let α := g.divisor ((0 : ℂ) : OnePoint ℂ) + 1
  have hα : 0 < α := by linarith [g.gt_neg_one ((0 : ℂ) : OnePoint ℂ)]
  obtain ⟨rq, hrq, hq_out⟩ := exists_ball_avoid_point q hq
  let ρ := min (δ / 2) rq
  have hρ0 : 0 < ρ := lt_min (half_pos hδ) hrq
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hq_not : q ∉ OnePoint.some '' closedBall (0 : ℂ) ρ := fun ⟨z, hz, hze⟩ ↦
    hq_out ⟨z, closedBall_subset_closedBall (min_le_right _ _) hz, hze⟩
  refine lt_of_lt_of_le (mul_pos (div_pos (Real.sqrt_pos.mpr (half_pos hc)) hα)
    (Real.rpow_pos_of_pos hρ0 α)) (le_distSingular fun γ hγ ↦ ?_)
  rcases (isAdmissibleConePath_iff _ _ _ _).mp hγ with ⟨h0, h1, hcont, _, ⟨F, hdiff⟩, hint⟩
  obtain ⟨t₁, ht₁, z₁, hz₁n, hz₁e, hco⟩ := hitting_closedBall_boundary_right hcont h0
    (h1.symm ▸ hq_not) hρ0
  let S₀ : Set ℝ := Icc 0 t₁ ∩ {t : ℝ | γ t = ((0 : ℂ) : OnePoint ℂ)}
  have hS₀ : IsClosed S₀ :=
    (hcont.mono (Icc_subset_Icc_right ht₁.2.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  let t₀ := sSup S₀
  have ht₀ : t₀ ∈ S₀ := hS₀.csSup_mem ⟨0, ⟨le_rfl, ht₁.1.le⟩, h0⟩ ⟨t₁, fun _ (h : _ ∈ S₀) ↦ h.1.2⟩
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀.1.2 fun h ↦ hρ0.ne' <| by
    have hz10 : z₁ = 0 := OnePoint.coe_injective (hz₁e.symm.trans (h ▸ ht₀.2))
    simpa [hz10] using hz₁n.symm
  have hne_inf : ∀ t ∈ Icc t₀ t₁, γ t ≠ ∞ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hz₁e]; exact OnePoint.coe_ne_infty _
    · obtain ⟨w, _, hwe⟩ := hco t ⟨le_trans ht₀.1.1 ht.1, hlt⟩
      rw [← hwe]; exact OnePoint.coe_ne_infty _
  have hz_ne0 : ∀ t ∈ Ioo t₀ t₁, affineChart (γ t) ≠ 0 := fun t ht h0z ↦ by
    obtain ⟨w, _, hwe⟩ := hco t ⟨le_trans ht₀.1.1 ht.1.le, ht.2⟩
    exact absurd (le_csSup ⟨t₁, fun _ (h : _ ∈ S₀) ↦ h.1.2⟩
      ⟨⟨le_trans ht₀.1.1 ht.1.le, ht.2.le⟩, by simpa [← hwe] using h0z⟩) (not_le.mpr ht.1)
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (c / 2) / α) * ‖affineChart (γ t)‖ ^ α
  have hftc := sub_le_integral_of_hasDerivAt_off_countable ht₀_lt.le F.finite_toSet.countable
    (continuousOn_const.mul ((continuousOn_affineChart_comp (hcont.mono fun _ (ht : _ ∈ Icc t₀ t₁) ↦
      ⟨le_trans ht₀.1.1 ht.1, ht.2.trans ht₁.2.le⟩) hne_inf).norm.rpow_const
      fun _ _ ↦ Or.inr hα.le))
    (fun t ⟨ht, htn⟩ ↦ by
      have hi := hne_inf t (Ioo_subset_Icc_self ht)
      obtain ⟨d₁, hd₁, hd₁_le⟩ := norm_hasDerivAt_of_ne_zero
        (differentiableAt_affineChart_of_contMDiffAt
          (hdiff t ⟨⟨lt_of_le_of_lt ht₀.1.1 ht.1, lt_of_lt_of_le ht.2 ht₁.2.le⟩, htn⟩)
          hi).hasDerivAt
        (hz_ne0 t ht)
      obtain ⟨w, hw_ball, hwe⟩ := hco t ⟨le_trans ht₀.1.1 ht.1.le, ht.2⟩
      have hzw : affineChart (γ t) = w := by simp [← hwe]
      have hsq := Real.le_sqrt_of_sq_le ((sq_sqrt_mul_rpow (half_pos hc).le (norm_nonneg w)).symm ▸
        (hbound w ⟨ball_subset_ball hρδ.le hw_ball, by simpa [hzw] using hz_ne0 t ht⟩).2.1)
      refine ⟨(Real.sqrt (c / 2) / α) * (d₁ * (α * ‖w‖ ^ (α - 1))),
        ((hd₁.rpow_const (Or.inl (norm_pos_iff.mpr (hz_ne0 t ht)).ne')).const_mul
          (Real.sqrt (c / 2) / α)).congr_deriv (by simp only [Function.comp_apply, hzw]; ring), ?_⟩
      rw [coneSpeed_coe g γ hi, hzw]
      calc |(Real.sqrt (c / 2) / α) * (d₁ * (α * ‖w‖ ^ (α - 1)))|
          = Real.sqrt (c / 2) * ‖w‖ ^ g.divisor ((0 : ℂ) : OnePoint ℂ) * |d₁| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hα.le),
              abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _),
              show α - 1 = g.divisor ((0 : ℂ) : OnePoint ℂ) by dsimp [α]; ring]
            field_simp [hα.ne']
        _ ≤ Real.sqrt (g.density w) * ‖deriv (affineChart ∘ γ) t‖ :=
            mul_le_mul hsq hd₁_le (abs_nonneg _) (Real.sqrt_nonneg _))
    (hint.mono_set (Ioo_subset_Ioo ht₀.1.1 ht₁.2.le))
  change f t₁ - f t₀ ≤ _ at hftc
  have hft0 : f t₀ = 0 := by
    dsimp [f]; rw [ht₀.2, OnePoint.affineChart_coe, norm_zero, Real.zero_rpow hα.ne', mul_zero]
  have hft1 : f t₁ = Real.sqrt (c / 2) / α * ρ ^ α := by simp [f, hz₁e, hz₁n]
  rw [hft1, hft0, sub_zero] at hftc
  exact hftc.trans (conePathLength_def g γ ▸ setIntegral_mono_set hint
    (Eventually.of_forall fun t ↦ coneSpeed_nonneg g γ t)
    (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo ht₀.1.1 ht₁.2.le h))

/-- Positive definiteness of `distSingular`. -/
theorem distSingular_pos_of_ne {g : ConeSphericalMetric} {p q : OnePoint ℂ} (hpq : p ≠ q) :
    0 < distSingular g p q := by
  obtain ⟨A, -, hAp⟩ := exists_su2_smul_eq_zero p
  have hrw : distSingular g p q = distSingular (g.pullback A⁻¹) ((0 : ℂ) : OnePoint ℂ) (A • q) := by
    rw [distSingular_pullback, ← hAp, inv_smul_smul, inv_smul_smul]
  rw [hrw]
  exact distSingular_pos_of_ne_zero (g.pullback A⁻¹)
    (fun h ↦ hpq ((MulAction.injective A) (hAp.trans h.symm)))

/-- Equivalence `distSingular g p q = 0 ↔ p = q`. -/
@[simp] theorem distSingular_eq_zero_iff (g : ConeSphericalMetric) (p q : OnePoint ℂ) :
    distSingular g p q = 0 ↔ p = q :=
  ⟨fun h ↦ by by_contra hpq; exact (distSingular_pos_of_ne hpq).ne' h,
   fun h ↦ h ▸ distSingular_self g p⟩

end SphericalConeGeometry
