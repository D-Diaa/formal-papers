module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Pointwise
public import PaperLib.Analysis.FractionalSobolev.RieszChoquard
public import Mathlib.Analysis.Distribution.TemperedDistribution

import PaperLib.Analysis.Distribution.LogarithmicLaplacian.FourierInversion
import PaperLib.Analysis.Distribution.LogarithmicLaplacian.HeatFrullani
import PaperLib.Analysis.Distribution.LogarithmicLaplacian.HelmholtzHeat
import PaperLib.Analysis.Distribution.LogarithmicLaplacian.RadialHankel
import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Remainder
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Chen–Véron Fundamental Solution of the Logarithmic Laplacian (`d ≥ 3`)

This module defines the Riesz potential of the Dirac delta `Distribution.rieszDiracKernel`,
the `d`-dimensional outgoing Helmholtz fundamental solution `Distribution.helmholtzFundSol`
expressed via `Complex.hankelH1`, the improper radial Riesz potential
`Distribution.rieszPotentialRad`, and the Chen–Véron logarithmic Laplacian kernel
`Distribution.chenVeronKernel` (`Φ_log`).

It proves base-case and hypothesis-sharpness theorems under standard Lean axioms:
* `Distribution.rieszPotentialRad_eq_integral_of_integrable`: compatibility with the Bochner
  integral whenever the integrand is Lebesgue integrable;
* `Distribution.chenVeronKernel_of_norm_eq`: radial invariance in every dimension `d`;
* `Distribution.helmholtzFundSol_three_eq`: exact closed form `Φ_1(x) = exp(i ‖x‖) / (4π ‖x‖)`
  in dimension `d = 3`;
* `Distribution.not_integrable_helmholtzFundSol_three_riesz`: non-Lebesgue-integrability of
  `y ↦ Φ_1(y) / ‖x - y‖ ^ (3 / 2)` on `ℝ³`, showing that the improper radial limit is essential;
* `Distribution.locallyIntegrable_integral_rieszDiracKernel`: local integrability of
  `x ↦ ∫ t in 0..1, rieszDiracKernel d (2 * t) x` for all `d ≥ 3`;
* `Distribution.not_integrableOn_rieszDiracKernel_two`: non-integrability of
  `t ↦ rieszDiracKernel 2 (2 * t) x` on `(0, 1)` for `x ≠ 0`, demonstrating the sharpness of
  `d ≥ 3`.

It then proves the Chen–Véron fundamental-solution theorem
`Distribution.chenVeron_fundamentalSolution_logLaplacian` (Chen–Véron 2024, *J. Funct. Anal.*
287(3):110470, Theorem 1.8) for `d ≥ 3` unconditionally from standard Lean axioms, together with
ergonomic corollaries (test-function pairing, tempered distribution extension, and independent
`L_0^1` deduction for `d ≥ 4`).

## Main declarations

* `Distribution.rieszDiracKernel`: Riesz potential kernel `c_{d, α} ‖x‖ ^ (α - d)`.
* `Distribution.helmholtzFundSol`: `d`-dimensional outgoing Helmholtz kernel `Φ_1`.
* `Distribution.rieszPotentialRad`: improper radial Riesz potential
  `lim_{R → ∞} c_{d,α} ∫_{B(0,R)}`.
* `Distribution.chenVeronKernel`: Chen–Véron kernel `Φ_log`.
* `Distribution.rieszPotentialRad_eq_integral_of_integrable`,
  `Distribution.chenVeronKernel_of_norm_eq`, `Distribution.helmholtzFundSol_three_eq`,
  `Distribution.not_integrable_helmholtzFundSol_three_riesz`,
  `Distribution.locallyIntegrable_integral_rieszDiracKernel`,
  `Distribution.not_integrableOn_rieszDiracKernel_two`: base properties and sharpness theorems.
* `Distribution.chenVeron_fundamentalSolution_logLaplacian`: Chen–Véron fundamental solution
  theorem for `d ≥ 3` (Chen–Véron 2024, Theorem 1.8).
* `Distribution.chenVeronKernel_logLaplacian_apply`,
  `Distribution.exists_norm_chenVeronKernel_le_const`,
  `Distribution.integrable_schwartz_mul_chenVeronKernel`,
  `Distribution.chenVeronKernelTempered`, `Distribution.chenVeronKernelTempered_apply`,
  `Distribution.chenVeronKernel_memLogTail_of_four_le`: corollaries.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Distribution

/-! ### 1. definitions: Riesz kernels, Helmholtz kernel `Φ_1`, and `Φ_log` (under standard Lean
  axioms) -/

section Defs

/-- Riesz potential of the Dirac delta `(I_α δ_0)(x) = c_{d, α} ‖x‖ ^ (α - d)` for `x ≠ 0`
(extended by `0` at `x = 0`), using `TauCeti.rieszPotentialConst d α`. -/
@[expose] def rieszDiracKernel (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = 0 then 0 else TauCeti.rieszPotentialConst d α * ‖x‖ ^ (α - (d : ℝ))

/-- Definitional unfolding of `Distribution.rieszDiracKernel`. -/
theorem rieszDiracKernel_def (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszDiracKernel d α x =
      if x = 0 then 0 else TauCeti.rieszPotentialConst d α * ‖x‖ ^ (α - (d : ℝ)) := rfl

@[simp, grind =]
theorem rieszDiracKernel_zero (d : ℕ) (α : ℝ) :
    rieszDiracKernel d α 0 = 0 := by
  simp [rieszDiracKernel_def]

/-- Outgoing fundamental solution `Φ_1` of the `d`-dimensional Helmholtz operator `-Δ - 1`:
`Φ_1(x) = (i / 4) * (1 / (2π ‖x‖)) ^ (d / 2 - 1) * H^{(1)}_{d / 2 - 1}(‖x‖)` for `x ≠ 0`
(extended by `0` at `x = 0`). -/
@[expose] def helmholtzFundSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if x = 0 then 0
  else (Complex.I / 4) *
    (((1 / (2 * Real.pi * ‖x‖)) ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
    Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (‖x‖ : ℂ)

/-- Definitional unfolding of `Distribution.helmholtzFundSol`. -/
theorem helmholtzFundSol_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzFundSol d x =
      if x = 0 then 0
      else (Complex.I / 4) *
        (((1 / (2 * Real.pi * ‖x‖)) ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
        Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (‖x‖ : ℂ) := rfl

@[simp, grind =]
theorem helmholtzFundSol_zero (d : ℕ) : helmholtzFundSol d 0 = 0 := by
  simp [helmholtzFundSol_def]

/-- Improper radial Riesz potential of order `α` of `f : ℝᵈ → ℂ` at `x`:
`lim_{R → ∞} c_{d, α} ∫_{y ∈ ball 0 R} f(y) / ‖x - y‖ ^ (d - α) dy`.
Using the symmetric ball-exhaustion limit is essential in dimension `d = 3`, where
`Φ_1(y) / ‖x - y‖^{3 - 2t}` oscillates and is not Lebesgue integrable on `ℝ³` for `t ≥ 1 / 2`. -/
@[expose] def rieszPotentialRad (d : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Filter.limUnder Filter.atTop (fun R : ℝ ↦
    (TauCeti.rieszPotentialConst d α : ℂ) *
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ))

/-- Definitional unfolding of `Distribution.rieszPotentialRad`. -/
theorem rieszPotentialRad_def (d : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rieszPotentialRad d α f x =
      Filter.limUnder Filter.atTop (fun R : ℝ ↦
        (TauCeti.rieszPotentialConst d α : ℂ) *
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ)) := rfl

/-- Chen–Véron logarithmic Laplacian kernel `Φ_log : ℝᵈ → ℂ`:
`Φ_log(x) = ∫_0^1 (I_{2t} δ_0)(x) dt + ∫_0^1 (I_{2t}^{rad} Φ_1)(x) dt` for `x ≠ 0`
(extended by `0` at `x = 0`). -/
@[expose] def chenVeronKernel (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if x = 0 then 0
  else ((∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x : ℝ) : ℂ) +
    ∫ t in (0 : ℝ)..1, rieszPotentialRad d (2 * t) (helmholtzFundSol d) x

/-- Definitional unfolding of `Distribution.chenVeronKernel`. -/
theorem chenVeronKernel_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    chenVeronKernel d x =
      if x = 0 then 0
      else ((∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x : ℝ) : ℂ) +
        ∫ t in (0 : ℝ)..1, rieszPotentialRad d (2 * t) (helmholtzFundSol d) x := rfl

@[simp, grind =]
theorem chenVeronKernel_zero (d : ℕ) : chenVeronKernel d 0 = 0 := by
  simp [chenVeronKernel_def]

end Defs

/-! ### 2. base properties, `d = 3` closed form, and `d = 2, 3` sharpness witnesses (under standard
  Lean axioms) -/

section StandardLeanAxiomsWitnesses

/-- Whenever `y ↦ f y / ‖x - y‖ ^ (d - α)` is Lebesgue integrable on `ℝᵈ`, the improper radial
Riesz potential `rieszPotentialRad d α f x` converges to and equals the ordinary Bochner
integral. -/
theorem tendsto_rieszPotentialRad_of_integrable {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ)) volume) :
    Tendsto
      (fun R : ℝ ↦ (TauCeti.rieszPotentialConst d α : ℂ) *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ))
      atTop
      (𝓝 ((TauCeti.rieszPotentialConst d α : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin d), f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ))) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun y ↦ f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ)
  have hlim : Tendsto (fun R : ℝ ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g y)
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), g y)) := by
    have hrewrite : (fun R : ℝ ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g y) =
        fun R : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator g y := by
      ext R
      exact (integral_indicator measurableSet_ball).symm
    rw [hrewrite]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun R ↦
        hf.aestronglyMeasurable.indicator measurableSet_ball
    · refine Eventually.of_forall fun R ↦ .of_forall fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖y‖] with R hR
      rw [Set.indicator_of_mem (by simpa [Metric.mem_ball] using hR)]
  exact hlim.const_mul (TauCeti.rieszPotentialConst d α : ℂ)

/-- Compatibility of `rieszPotentialRad` with the Bochner integral on Lebesgue-integrable
functions. -/
theorem rieszPotentialRad_eq_integral_of_integrable {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ)) volume) :
    rieszPotentialRad d α f x =
      (TauCeti.rieszPotentialConst d α : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin d), f y / ((‖x - y‖ ^ ((d : ℝ) - α) : ℝ) : ℂ) :=
  (tendsto_rieszPotentialRad_of_integrable hf).limUnder_eq

/-- Orthogonal invariance of `rieszDiracKernel`, `helmholtzFundSol`, and `rieszPotentialRad`. -/
private theorem rieszDiracKernel_of_norm_eq {d : ℕ} {α : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    rieszDiracKernel d α x = rieszDiracKernel d α y := by
  rw [rieszDiracKernel_def, rieszDiracKernel_def]
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy, hx, norm_zero])
    simp [hx, hy]
  · have hy : y ≠ 0 := fun h ↦ hx (norm_eq_zero.mp (by rw [hxy, h, norm_zero]))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), hxy]

private theorem helmholtzFundSol_of_norm_eq {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    helmholtzFundSol d x = helmholtzFundSol d y := by
  rw [helmholtzFundSol_def, helmholtzFundSol_def]
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy, hx, norm_zero])
    simp [hx, hy]
  · have hy : y ≠ 0 := fun h ↦ hx (norm_eq_zero.mp (by rw [hxy, h, norm_zero]))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), hxy]

private theorem rieszPotentialRad_helmholtz_of_norm_eq {d : ℕ} {α : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    rieszPotentialRad d α (helmholtzFundSol d) x =
      rieszPotentialRad d α (helmholtzFundSol d) y := by
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hUx : U x = y := Submodule.reflection_sub hxy
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hmeasEmb : MeasurableEmbedding (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    U.toHomeomorph.measurableEmbedding
  have hfun_eq :
      (fun R : ℝ ↦ (TauCeti.rieszPotentialConst d α : ℂ) *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          helmholtzFundSol d z / ((‖x - z‖ ^ ((d : ℝ) - α) : ℝ) : ℂ)) =
      fun R : ℝ ↦ (TauCeti.rieszPotentialConst d α : ℂ) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          helmholtzFundSol d w / ((‖y - w‖ ^ ((d : ℝ) - α) : ℝ) : ℂ) := by
    ext R
    congr 1
    have hpre : U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      ext z
      simp [Metric.mem_ball]
    have hint := hmp.setIntegral_preimage_emb hmeasEmb
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        helmholtzFundSol d w / ((‖y - w‖ ^ ((d : ℝ) - α) : ℝ) : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    rw [hpre] at hint
    rw [← hint]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    have h1 : helmholtzFundSol d (U z) = helmholtzFundSol d z :=
      helmholtzFundSol_of_norm_eq (U.norm_map z)
    have h2 : ‖y - U z‖ = ‖x - z‖ := by
      rw [← hUx, ← map_sub, U.norm_map]
    rw [h1, h2]
  rw [rieszPotentialRad_def, rieszPotentialRad_def, hfun_eq]

/-- **Radiality of `chenVeronKernel`** in every dimension `d : ℕ`: `‖x‖ = ‖y‖` implies
`chenVeronKernel d x = chenVeronKernel d y`. -/
theorem chenVeronKernel_of_norm_eq {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    chenVeronKernel d x = chenVeronKernel d y := by
  rw [chenVeronKernel_def, chenVeronKernel_def]
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy, hx, norm_zero])
    simp [hx, hy]
  · have hy : y ≠ 0 := fun h ↦ hx (norm_eq_zero.mp (by rw [hxy, h, norm_zero]))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy)]
    have h1 : (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x) =
        fun t : ℝ ↦ rieszDiracKernel d (2 * t) y :=
      funext fun _ ↦ rieszDiracKernel_of_norm_eq hxy
    have h2 : (fun t : ℝ ↦ rieszPotentialRad d (2 * t) (helmholtzFundSol d) x) =
        fun t : ℝ ↦ rieszPotentialRad d (2 * t) (helmholtzFundSol d) y :=
      funext fun _ ↦ rieszPotentialRad_helmholtz_of_norm_eq hxy
    rw [h1, h2]

/-- **`d = 3` closed form of the outgoing Helmholtz fundamental solution (under standard Lean
  axioms)**:
for every `x ∈ ℝ³ \ {0}`, `helmholtzFundSol 3 x = exp(i ‖x‖) / (4π ‖x‖)`. -/
theorem helmholtzFundSol_three_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    helmholtzFundSol 3 x =
      Complex.exp (Complex.I * (‖x‖ : ℂ)) / ((4 * Real.pi * ‖x‖ : ℝ) : ℂ) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [helmholtzFundSol_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
  have hord : ((3 : ℕ) : ℝ) / 2 - 1 = (1 / 2 : ℝ) := by norm_num
  have hordC : ((((3 : ℕ) : ℝ) / 2 - 1 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [hordC, Complex.hankelH1_one_half hr_pos, hord, ← Real.sqrt_eq_rpow]
  have hsqrt_mul :
      Real.sqrt (1 / (2 * Real.pi * ‖x‖)) * Real.sqrt (2 / (Real.pi * ‖x‖)) =
        1 / (Real.pi * ‖x‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (1 / (2 * Real.pi * ‖x‖)) * (2 / (Real.pi * ‖x‖)) =
        (1 / (Real.pi * ‖x‖)) ^ 2 := by
      have hne : Real.pi * ‖x‖ ≠ 0 := mul_ne_zero Real.pi_ne_zero hr_pos.ne'
      field_simp [hne]
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hexp : Complex.I * ((Real.sin ‖x‖ : ℂ) - Complex.I * (Real.cos ‖x‖ : ℂ)) =
      Complex.exp (Complex.I * (‖x‖ : ℂ)) := by
    rw [mul_comm Complex.I (‖x‖ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
    rw [Complex.I_sq]
    ring
  calc (Complex.I / 4) * ((Real.sqrt (1 / (2 * Real.pi * ‖x‖)) : ℝ) : ℂ) *
          (((Real.sqrt (2 / (Real.pi * ‖x‖)) : ℝ) : ℂ) *
            ((Real.sin ‖x‖ : ℂ) - Complex.I * (Real.cos ‖x‖ : ℂ)))
      = ((Real.sqrt (1 / (2 * Real.pi * ‖x‖)) * Real.sqrt (2 / (Real.pi * ‖x‖)) : ℝ) : ℂ) *
          (Complex.I * ((Real.sin ‖x‖ : ℂ) - Complex.I * (Real.cos ‖x‖ : ℂ))) / 4 := by
          push_cast; ring
    _ = ((1 / (Real.pi * ‖x‖) : ℝ) : ℂ) * Complex.exp (Complex.I * (‖x‖ : ℂ)) / 4 := by
          rw [hsqrt_mul, hexp]
    _ = Complex.exp (Complex.I * (‖x‖ : ℂ)) / ((4 * Real.pi * ‖x‖ : ℝ) : ℂ) := by
          have hne : (Real.pi * ‖x‖ : ℂ) ≠ 0 := by
            exact_mod_cast (mul_ne_zero Real.pi_ne_zero hr_pos.ne')
          push_cast; field_simp [hne]

/-- **Non-Lebesgue-integrability witness in `d = 3` (under standard Lean axioms)**: for every `x ∈
  ℝ³`,
`y ↦ Φ_1(y) / ‖x - y‖ ^ (3 / 2)` (corresponding to `t = 3 / 4`, `α = 3 / 2`) fails to be Lebesgue
integrable on `ℝ³`, showing why `rieszPotentialRad` must use the improper radial limit rather than
an ordinary Bochner integral. -/
theorem not_integrable_helmholtzFundSol_three_riesz (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        helmholtzFundSol 3 y / ((‖x - y‖ ^ ((3 : ℝ) - (3 / 2 : ℝ)) : ℝ) : ℂ)) volume := by
  intro hint
  let R : ℝ := max 1 (2 * ‖x‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hnot : ¬ IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-(5 / 2 : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin 3)) (mu := volume) hR_pos]
    norm_num
  apply hnot
  let c : ℝ := 4 * Real.pi * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ((hint.integrableOn
    (s := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ)).norm.const_mul c).mono'
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
  have hyR : R < ‖y‖ := by simpa [Metric.mem_closedBall] using hy
  have hy_pos : 0 < ‖y‖ := hR_pos.trans hyR
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hxy_le : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := by
    have h2x : 2 * ‖x‖ ≤ R := le_max_right 1 _
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ (1 / 2 : ℝ) * ‖y‖ + ‖y‖ := by linarith
      _ = (3 / 2 : ℝ) * ‖y‖ := by ring
  have hxy_pos : 0 < ‖x - y‖ := by
    have h2x : 2 * ‖x‖ ≤ R := le_max_right 1 _
    have hrev := norm_sub_norm_le y x
    rw [norm_sub_rev] at hrev
    linarith
  have hexp_sub : (3 : ℝ) - (3 / 2 : ℝ) = (3 / 2 : ℝ) := by norm_num
  have hnorm_phi : ‖helmholtzFundSol 3 y‖ = (4 * Real.pi * ‖y‖)⁻¹ := by
    rw [helmholtzFundSol_three_eq hy_ne, norm_div, Complex.norm_real,
      show Complex.I * (‖y‖ : ℂ) = (‖y‖ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg (by positivity), one_div]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), norm_div, hnorm_phi,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hexp_sub]
  have hpow_le : ‖x - y‖ ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (3 / 2 : ℝ) := by
    calc ‖x - y‖ ^ (3 / 2 : ℝ)
        ≤ ((3 / 2 : ℝ) * ‖y‖) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hxy_pos.le hxy_le (by norm_num)
      _ = (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hy_pos.le
  have hinv_le : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (3 / 2 : ℝ))⁻¹ ≤ (‖x - y‖ ^ (3 / 2 : ℝ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hxy_pos _) hpow_le
  have hrpow_id : ‖y‖ ^ (-(5 / 2 : ℝ)) = (‖y‖ * ‖y‖ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hy_pos.le]
    congr 1
    calc ‖y‖ ^ (5 / 2 : ℝ) = ‖y‖ ^ ((1 : ℝ) + (3 / 2 : ℝ)) := by norm_num
      _ = ‖y‖ ^ (1 : ℝ) * ‖y‖ ^ (3 / 2 : ℝ) := Real.rpow_add hy_pos _ _
      _ = ‖y‖ * ‖y‖ ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
  rw [hrpow_id, div_eq_mul_inv]
  have hgoal : (‖y‖ * ‖y‖ ^ (3 / 2 : ℝ))⁻¹ =
      c * ((4 * Real.pi * ‖y‖)⁻¹ * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (3 / 2 : ℝ))⁻¹) := by
    dsimp [c]
    have h1 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    have h3 : ‖y‖ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
    field_simp [h1, h2, h3, hy_pos.ne']
  rw [show (‖y‖ ^ (3 * 2⁻¹ : ℝ)) = ‖y‖ ^ (3 / 2 : ℝ) by ring_nf,
    show (‖x - y‖ ^ (3 * 2⁻¹ : ℝ)) = ‖x - y‖ ^ (3 / 2 : ℝ) by ring_nf, hgoal]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hc_pos.le

private theorem continuousOn_Gamma_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Real.Gamma (Set.Icc a b) := by
  intro s hs
  refine (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt.continuousWithinAt
  have hs_pos : 0 < s := ha.trans_le hs.1
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Dirac Riesz local integrability for `d ≥ 3` (under standard Lean axioms)**: for every `d ≥ 3`,
the Dirac Riesz integral `x ↦ ∫ t in 0..1, rieszDiracKernel d (2 * t) x` is locally integrable on
`ℝᵈ`. -/
theorem locallyIntegrable_integral_rieszDiracKernel {d : ℕ} (hd : 3 ≤ d) :
    LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
      volume := by
  have hd_pos : 0 < d := by omega
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    exact ⟨⟨e, 0, fun h ↦ one_ne_zero (α := ℝ) (by
      simpa [e] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd_pos⟩) h)⟩⟩
  have hzero_vol :
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    measure_singleton (0 : EuclideanSpace ℝ (Fin d))
  -- Upper bound `c_{d, 2t} ≤ M * t` on `t ∈ (0, 1]` using `t Γ(t) = Γ(t + 1)`.
  have hGamma_num_cont : ContinuousOn (fun t : ℝ ↦ Real.Gamma ((d : ℝ) / 2 - t)) (Set.Icc 0 1) := by
    have hsub : Set.MapsTo (fun t : ℝ ↦ (d : ℝ) / 2 - t) (Set.Icc 0 1)
        (Set.Icc ((d : ℝ) / 2 - 1) ((d : ℝ) / 2)) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine (continuousOn_Gamma_Icc (a := (d : ℝ) / 2 - 1) (b := (d : ℝ) / 2) ?_).comp
      (continuous_const.sub continuous_id).continuousOn hsub
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hGamma_den_cont : ContinuousOn (fun t : ℝ ↦ Real.Gamma (t + 1)) (Set.Icc 0 1) := by
    have hsub : Set.MapsTo (fun t : ℝ ↦ t + 1) (Set.Icc 0 1) (Set.Icc 1 2) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (continuousOn_Gamma_Icc (a := 1) (b := 2) zero_lt_one).comp
      (continuous_id.add continuous_const).continuousOn hsub
  have hcoef_cont : ContinuousOn
      (fun t : ℝ ↦ Real.Gamma ((d : ℝ) / 2 - t) /
        (Real.Gamma (t + 1) * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t)))
      (Set.Icc 0 1) := by
    refine hGamma_num_cont.div ?_ fun t ht ↦ ?_
    · exact ((hGamma_den_cont.mul continuousOn_const).mul
        ((continuous_const.rpow (continuous_const.mul continuous_id)
          (fun _ ↦ Or.inl two_ne_zero)).continuousOn))
    · have h1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith [ht.1])
      have h2 : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
      have h3 : 0 < (2 : ℝ) ^ (2 * t) := Real.rpow_pos_of_pos zero_lt_two _
      positivity
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoef_cont
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hriesz_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ TauCeti.rieszPotentialConst d (2 * t) ∧ TauCeti.rieszPotentialConst d (2 * t) ≤ M * t :=
        by
    intro t ht
    have h2t_lt : 2 * t < (d : ℝ) := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [ht.2]
    refine ⟨(TauCeti.rieszPotentialConst_pos (by linarith [ht.1]) h2t_lt).le, ?_⟩
    rw [TauCeti.rieszPotentialConst_def]
    have h1 : (((d : ℝ) - 2 * t) / 2) = (d : ℝ) / 2 - t := by ring
    have h2 : (2 * t) / 2 = t := by ring
    rw [h1, h2]
    have hgam : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one ht.1.ne'
    have hrewrite :
        Real.Gamma ((d : ℝ) / 2 - t) /
            (Real.Gamma t * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t)) =
          (Real.Gamma ((d : ℝ) / 2 - t) /
            (Real.Gamma (t + 1) * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) * t := by
      rw [hgam]
      have hgt : Real.Gamma t ≠ 0 := (Real.Gamma_pos_of_pos ht.1).ne'
      have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h2p : (2 : ℝ) ^ (2 * t) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      field_simp [ht.1.ne', hgt, hpi, h2p]
    rw [hrewrite]
    have hbd := hM₀ t ⟨ht.1.le, ht.2.le⟩
    rw [Real.norm_eq_abs] at hbd
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbd.trans (le_max_right 1 M₀))) ht.1.le
  have hkernel_eq : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ≠ 0 →
      EqOn (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x)
        (fun t : ℝ ↦ (Real.Gamma ((d : ℝ) / 2 - t) /
          (Real.Gamma (t + 1) * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) * t *
          ‖x‖ ^ (2 * t - (d : ℝ))) (Set.Ioo 0 1) := by
    intro x hx t ht
    change rieszDiracKernel d (2 * t) x = _
    rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx),
      TauCeti.rieszPotentialConst_def]
    have h1 : (((d : ℝ) - 2 * t) / 2) = (d : ℝ) / 2 - t := by ring
    have h2 : (2 * t) / 2 = t := by ring
    rw [h1, h2]
    have hgam : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one ht.1.ne'
    have hgt : Real.Gamma t ≠ 0 := (Real.Gamma_pos_of_pos ht.1).ne'
    have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2p : (2 : ℝ) ^ (2 * t) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    change Real.Gamma ((d : ℝ) / 2 - t) /
          (Real.Gamma t * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t)) *
        ‖x‖ ^ (2 * t - (d : ℝ)) =
      Real.Gamma ((d : ℝ) / 2 - t) /
          (Real.Gamma (t + 1) * Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t)) *
        t * ‖x‖ ^ (2 * t - (d : ℝ))
    rw [hgam]; field_simp [ht.1.ne', hgt, hpi, h2p]
  have hcontOn_t : ∀ {x : EuclideanSpace ℝ (Fin d)}, 0 < ‖x‖ →
      ContinuousOn (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x) (Set.Ioo 0 1) := by
    intro x hx_pos
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    refine ContinuousOn.congr ?_ (hkernel_eq hx_ne)
    exact ((hcoef_cont.mono Set.Ioo_subset_Icc_self).mul continuousOn_id).mul
      (continuousOn_const.rpow
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        (fun _ _ ↦ Or.inl hx_pos.ne'))
  have hsmall_bd : ∀ x : EuclideanSpace ℝ (Fin d), 0 < ‖x‖ → ‖x‖ < 1 / 2 →
      0 ≤ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x ∧
      (∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x) ≤
        M * (‖x‖ ^ (-(d : ℝ)) / (4 * (Real.log ‖x‖) ^ 2)) := by
    intro x hx_pos hx_lt
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    set a : ℝ := -2 * Real.log ‖x‖
    have hlog_neg : Real.log ‖x‖ < 0 := Real.log_neg hx_pos (by linarith)
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hexp_eq :
        ∀ t : ℝ, ‖x‖ ^ (2 * t - (d : ℝ)) = ‖x‖ ^ (-(d : ℝ)) * Real.exp (-a * t) := by
      intro t
      rw [show 2 * t - (d : ℝ) = -(d : ℝ) + 2 * t by ring, Real.rpow_add hx_pos]
      congr 1
      rw [Real.rpow_def_of_pos hx_pos]
      congr 1
      dsimp [a]
      ring
    have hcont_dom : Continuous (fun t : ℝ ↦ M * (t * (‖x‖ ^ (-(d : ℝ)) * Real.exp (-a * t)))) := by
      fun_prop
    have hint_k : IntervalIntegrable (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x)
          (volume.restrict (Set.Ioo 0 1)) :=
        (hcontOn_t hx_pos).aestronglyMeasurable measurableSet_Ioo
      refine ((hcont_dom.intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne), hexp_eq t]
      have hrc := hriesz_le t ht
      rw [Real.norm_of_nonneg (mul_nonneg hrc.1 (by positivity))]
      have hmul := mul_le_mul_of_nonneg_right hrc.2
        (mul_nonneg (Real.rpow_nonneg hx_pos.le (-(d : ℝ))) (Real.exp_pos (-a * t)).le)
      linarith
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x := by
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne), mul_zero,
          TauCeti.rieszPotentialConst_def]
        have h0d : (0 : ℝ) / 2 = 0 := zero_div 2
        rw [h0d, Real.Gamma_zero, zero_mul, zero_mul, div_zero, zero_mul]
      · by_cases ht1 : t < 1
        · rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne)]
          exact mul_nonneg (hriesz_le t ⟨ht_pos, ht1⟩).1 (Real.rpow_nonneg hx_pos.le _)
        · have hteq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
          subst hteq
          rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne)]
          have h2d : (2 : ℝ) < (d : ℝ) := by
            have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          exact mul_nonneg (TauCeti.rieszPotentialConst_pos (by norm_num) (by linarith)).le
            (Real.rpow_nonneg hx_pos.le _)
    refine ⟨hnn, ?_⟩
    have hant : ∫ t in (0 : ℝ)..1, t * Real.exp (-a * t) ≤ 1 / a ^ 2 := by
      let F : ℝ → ℝ := fun t ↦ -(a * t + 1) / a ^ 2 * Real.exp (-a * t)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (t * Real.exp (-a * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -(a * u + 1) / a ^ 2) (-a / a ^ 2) t := by
          have := (((hasDerivAt_id' t).const_mul a).add_const 1).neg.div_const (a ^ 2)
          simpa using this
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * t)) t := by
          simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-a)).exp)
        refine (h1.mul h2).congr_deriv ?_
        field_simp [ha_pos.ne']; ring
      have hcont_exp : Continuous (fun t : ℝ ↦ t * Real.exp (-a * t)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable 0 1)]
      dsimp only [F]
      simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
      have hneg_le : -(a + 1) / a ^ 2 * Real.exp (-a) ≤ 0 := by
        rw [neg_div, neg_mul]
        exact neg_nonpos.mpr
          (mul_nonneg (div_nonneg (add_nonneg ha_pos.le zero_le_one) (sq_nonneg a))
            (Real.exp_pos (-a)).le)
      have hgoal_eq : -(a + 1) / a ^ 2 * Real.exp (-a) - -(1 : ℝ) / a ^ 2 =
          -(a + 1) / a ^ 2 * Real.exp (-a) + 1 / a ^ 2 := by ring
      rw [hgoal_eq]
      linarith
    have hmono : (∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x) ≤
        ∫ t in (0 : ℝ)..1, M * (t * (‖x‖ ^ (-(d : ℝ)) * Real.exp (-a * t))) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_k
        (hcont_dom.intervalIntegrable 0 1) ?_
      have h01 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 ∧ t ≠ 1 := by
        have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
        have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by rw [ae_iff]; simp
        exact h0.and h1
      filter_upwards [ae_restrict_of_ae h01, ae_restrict_mem measurableSet_Icc] with t ht01 hmem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hmem.1 ht01.1.symm, lt_of_le_of_ne hmem.2 ht01.2⟩
      rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne), hexp_eq t]
      have hrc := hriesz_le t ht
      have hmul := mul_le_mul_of_nonneg_right hrc.2
        (mul_nonneg (Real.rpow_nonneg hx_pos.le (-(d : ℝ))) (Real.exp_pos (-a * t)).le)
      linarith
    calc (∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
        ≤ ∫ t in (0 : ℝ)..1, M * (t * (‖x‖ ^ (-(d : ℝ)) * Real.exp (-a * t))) := hmono
      _ = M * ‖x‖ ^ (-(d : ℝ)) * ∫ t in (0 : ℝ)..1, t * Real.exp (-a * t) := by
          have hrew : (fun t : ℝ ↦ M * (t * (‖x‖ ^ (-(d : ℝ)) * Real.exp (-a * t)))) =
              fun t ↦ (M * ‖x‖ ^ (-(d : ℝ))) * (t * Real.exp (-a * t)) := by ext t; ring
          rw [hrew, intervalIntegral.integral_const_mul]
      _ ≤ M * ‖x‖ ^ (-(d : ℝ)) * (1 / a ^ 2) :=
          mul_le_mul_of_nonneg_left hant (by positivity)
      _ = M * (‖x‖ ^ (-(d : ℝ)) / (4 * (Real.log ‖x‖) ^ 2)) := by
          dsimp [a]; ring
  have hmeas_g : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
      volume := by
    have hcont_on : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
        ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
      intro x₀ hx₀
      have hx₀_ne : x₀ ≠ 0 := hx₀
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
      let r₀ : ℝ := ‖x₀‖ / 2
      have hr₀_pos : 0 < r₀ := by positivity
      have hcont_ball : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x) x₀ := by
        let bound : ℝ → ℝ := fun _ ↦ M * max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ))
        have hdom_eq : ∀ x : EuclideanSpace ℝ (Fin d),
            ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x =
              ∫ t in Set.Ioo (0 : ℝ) 1, rieszDiracKernel d (2 * t) x := fun x ↦ by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        simp_rw [hdom_eq]
        refine continuousAt_of_dominated (bound := bound) ?_ ?_
          (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)) ?_
        · filter_upwards [Metric.ball_mem_nhds x₀ hr₀_pos] with x hx
          have hx_pos : 0 < ‖x‖ := by
            have := norm_sub_norm_le x₀ x
            have hlt : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            rw [norm_sub_rev] at hlt
            dsimp [r₀] at hlt; linarith
          exact (hcontOn_t hx_pos).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [Metric.ball_mem_nhds x₀ hr₀_pos] with x hx
          have hlt : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hx_ge : r₀ ≤ ‖x‖ := by
            have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at hlt; dsimp [r₀] at hlt ⊢; linarith
          have hx_le : ‖x‖ ≤ 3 * r₀ := by
            have := norm_sub_norm_le x x₀; dsimp [r₀] at hlt ⊢; linarith
          have hx_pos : 0 < ‖x‖ := hr₀_pos.trans_le hx_ge
          have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne)]
          have hrc := hriesz_le t ht
          rw [Real.norm_of_nonneg (mul_nonneg hrc.1 (Real.rpow_nonneg hx_pos.le _))]
          have hpow : ‖x‖ ^ (2 * t - (d : ℝ)) ≤ max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ)) := by
            have hexp_ge : -(d : ℝ) ≤ 2 * t - (d : ℝ) := by linarith [ht.1]
            have hexp_le : 2 * t - (d : ℝ) ≤ 2 := by
              have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
              linarith [ht.2]
            rcases le_or_gt 1 ‖x‖ with h1 | h1
            · exact ((Real.rpow_le_rpow_of_exponent_le h1 hexp_le).trans
                (Real.rpow_le_rpow hx_pos.le hx_le (by norm_num))).trans (le_max_right _ _)
            · have hnd_nonpos : -(d : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)
              exact ((Real.rpow_le_rpow_of_exponent_ge hx_pos h1.le hexp_ge).trans
                (Real.rpow_le_rpow_of_nonpos hr₀_pos hx_ge hnd_nonpos)).trans
                (le_max_left _ _)
          have hmax_nn : 0 ≤ max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ)) := by positivity
          calc TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ))
              ≤ (M * t) * max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ)) :=
                mul_le_mul hrc.2 hpow (Real.rpow_nonneg hx_pos.le _)
                  (mul_nonneg hM_pos.le ht.1.le)
            _ = t * (M * max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ))) := by ring
            _ ≤ 1 * (M * max (r₀ ^ (-(d : ℝ))) ((3 * r₀) ^ (2 : ℝ))) :=
                mul_le_mul_of_nonneg_right ht.2.le (mul_nonneg hM_pos.le hmax_nn)
            _ = bound t := by simp [bound]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          have hcont_x : ContinuousAt
              (fun x : EuclideanSpace ℝ (Fin d) ↦
                TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ))) x₀ :=
            continuousAt_const.mul
              ((continuous_norm.continuousAt).rpow continuousAt_const (Or.inl hx₀_pos.ne'))
          refine hcont_x.congr ?_
          filter_upwards [isOpen_ne.mem_nhds hx₀_ne] with x hx
          rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      exact hcont_ball.continuousWithinAt
    have hopen : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := isClosed_singleton.isOpen_compl
    have h1 := hcont_on.aestronglyMeasurable (μ := volume) hopen.measurableSet
    have hres : volume.restrict ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      exact compl_mem_ae_iff.mpr hzero_vol
    rwa [hres] at h1
  -- Show `x ↦ ‖x‖ ^ (-d) / (Real.log ‖x‖) ^ 2` is integrable on `ball 0 (1 / 2)`.
  have hlog_ball_int : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(d : ℝ)) / (Real.log ‖x‖) ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) volume := by
    let f_rad : ℝ → ℝ := fun r ↦ r ^ (-(d : ℝ)) / (Real.log r) ^ 2
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hrad_iff := MeasureTheory.integrableOn_fun_norm_addHaar
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (f := f_rad) (r := 1 / 2)
    rw [hdim] at hrad_iff
    change IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ f_rad ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) volume
    rw [hrad_iff]
    have heq_rad : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f_rad r)
        (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Set.Ioo (0 : ℝ) (1 / 2)) := by
      intro r hr
      change r ^ (d - 1) * (r ^ (-(d : ℝ)) / (Real.log r) ^ 2) = (r * (Real.log r) ^ 2)⁻¹
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one, mul_div_assoc', ← Real.rpow_add hr.1]
      have hexp : (d : ℝ) - 1 + -(d : ℝ) = -1 := by ring
      rw [hexp, Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
    rw [integrableOn_congr_fun heq_rad measurableSet_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcont_inv : ContinuousOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Set.Ioc 0 (1 / 2)) := by
      refine ContinuousOn.inv₀ ?_ fun r hr ↦ ?_
      · refine continuousOn_id.mul ?_
        have hsub_log : Set.Ioc (0 : ℝ) (1 / 2) ⊆ ({0} : Set ℝ)ᶜ := fun u hu ↦ ne_of_gt hu.1
        exact (Real.continuousOn_log.mono hsub_log).pow 2
      · exact mul_ne_zero hr.1.ne' (pow_ne_zero 2 (Real.log_neg hr.1 (by linarith [hr.2])).ne)
    let aseq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) / ((n : ℝ) + 2)
    have haseq_tend : Tendsto aseq atTop (𝓝 (0 : ℝ)) := by
      simpa [aseq] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have haseq_pos : ∀ n : ℕ, 0 < aseq n := fun n ↦ by dsimp [aseq]; positivity
    have haseq_lt : ∀ n : ℕ, aseq n < 1 / 2 := fun n ↦ by
      dsimp [aseq]
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_self (by norm_num) h2
    have hsub_n : ∀ n : ℕ, Set.Icc (aseq n) (1 / 2 : ℝ) ⊆ Set.Ioc (0 : ℝ) (1 / 2) :=
      fun n _ hu ↦ ⟨(haseq_pos n).trans_le hu.1, hu.2⟩
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := -(Real.log (1 / 2 : ℝ))⁻¹) (l := atTop) (a := aseq)
      (fun n ↦ (hcont_inv.mono (hsub_n n)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      haseq_tend (Eventually.of_forall fun n ↦ ?_)
    have heq_pos : ∀ u ∈ Set.Ioc (aseq n) (1 / 2 : ℝ),
        ‖(u * (Real.log u) ^ 2)⁻¹‖ = (u * (Real.log u) ^ 2)⁻¹ := fun u hu ↦ by
      have hu_pos : 0 < u := (haseq_pos n).trans hu.1
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hu_pos.le (sq_nonneg _)))]
    rw [setIntegral_congr_fun measurableSet_Ioc heq_pos,
      ← intervalIntegral.integral_of_le (haseq_lt n).le]
    have hder_n : ∀ u ∈ Set.uIcc (aseq n) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(Real.log t)⁻¹) ((u * (Real.log u) ^ 2)⁻¹) u := fun u hu ↦ by
      rw [Set.uIcc_of_le (haseq_lt n).le] at hu
      have hu0 : u ≠ 0 := ((haseq_pos n).trans_le hu.1).ne'
      have hu1 : u ≠ 1 := by linarith [hu.2]
      have hum1 : u ≠ -1 := by linarith [(haseq_pos n).trans_le hu.1]
      have h := (Real.hasDerivAt_inv_log hu0 hu1 hum1).neg
      refine h.congr_deriv ?_
      have hlu : Real.log u ≠ 0 :=
        (Real.log_neg ((haseq_pos n).trans_le hu.1) (by linarith [hu.2])).ne
      field_simp [hu0, hlu]
    have hint_n :
        IntervalIntegrable (fun u : ℝ ↦ (u * (Real.log u) ^ 2)⁻¹) volume (aseq n) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (haseq_lt n).le).mpr
        ((hcont_inv.mono (hsub_n n)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder_n hint_n]
    have hlog_neg_a : Real.log (aseq n) < 0 :=
      Real.log_neg (haseq_pos n) (by linarith [haseq_lt n])
    have hinv_a_neg : 0 ≤ -(Real.log (aseq n))⁻¹ := by linarith [inv_neg''.mpr hlog_neg_a]
    linarith
  -- Finish local integrability by splitting any compact `K` at radius `1 / 2`.
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max 1 R₀
  have hKR : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R₀))
  have hint_inner : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) volume := by
    refine ((hlog_ball_int.div_const 4).const_mul M).mono' hmeas_g.restrict ?_
    have h0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ≠ 0 :=
      compl_mem_ae_iff.mpr hzero_vol
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_ball] with x hx0 hx_mem
    have hx_lt : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball] using hx_mem
    have hbd := hsmall_bd x (norm_pos_iff.mpr hx0) hx_lt
    rw [Real.norm_of_nonneg hbd.1]
    have hrew : M * (‖x‖ ^ (-(d : ℝ)) / (4 * (Real.log ‖x‖) ^ 2)) =
        M * ((‖x‖ ^ (-(d : ℝ)) / (Real.log ‖x‖) ^ 2) / 4) := by ring
    exact hbd.2.trans_eq hrew
  have hint_outer : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..1, rieszDiracKernel d (2 * t) x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) volume := by
    let B : ℝ := M * max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ))
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    refine (integrableOn_const (C := B) hfin).mono' hmeas_g.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball)] with x hx
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx.1
    have hx_ge : 1 / 2 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx.2
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx_ge
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖rieszDiracKernel d (2 * t) x‖ ≤ B := fun t ht ↦ by
      rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx_ne)]
      have hrc := hriesz_le t ht
      rw [Real.norm_of_nonneg (mul_nonneg hrc.1 (Real.rpow_nonneg hx_pos.le _))]
      have hpow : ‖x‖ ^ (2 * t - (d : ℝ)) ≤ max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ)) := by
        have hexp_ge : -(d : ℝ) ≤ 2 * t - (d : ℝ) := by linarith [ht.1]
        have hexp_le : 2 * t - (d : ℝ) ≤ 2 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith [ht.2]
        rcases le_or_gt 1 ‖x‖ with h1 | h1
        · exact ((Real.rpow_le_rpow_of_exponent_le h1 hexp_le).trans
            (Real.rpow_le_rpow hx_pos.le hx_le (by norm_num))).trans (le_max_right _ _)
        · have hnd_nonpos : -(d : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)
          exact ((Real.rpow_le_rpow_of_exponent_ge hx_pos h1.le hexp_ge).trans
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hx_ge hnd_nonpos)).trans
            (le_max_left _ _)
      dsimp [B]
      have hmax_nn : 0 ≤ max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ)) := by positivity
      calc TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ))
          ≤ (M * t) * max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ)) :=
            mul_le_mul hrc.2 hpow (Real.rpow_nonneg hx_pos.le _) (mul_nonneg hM_pos.le ht.1.le)
        _ = t * (M * max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ))) := by ring
        _ ≤ 1 * (M * max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_right ht.2.le (mul_nonneg hM_pos.le hmax_nn)
        _ = M * max ((1 / 2 : ℝ) ^ (-(d : ℝ))) (R ^ (2 : ℝ)) := one_mul _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ t in Set.Ioo (0 : ℝ) 1, rieszDiracKernel d (2 * t) x‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖rieszDiracKernel d (2 * t) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, B := by
          have hint_n : IntegrableOn (fun t : ℝ ↦ ‖rieszDiracKernel d (2 * t) x‖)
              (Set.Ioo (0 : ℝ) 1) volume := by
            refine (integrableOn_const (C := B) (by simp)).mono'
              ((hcontOn_t hx_pos).aestronglyMeasurable measurableSet_Ioo).norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpt t ht
          refine setIntegral_mono_on hint_n (integrableOn_const (C := B) (by simp))
            measurableSet_Ioo fun t ht ↦ hpt t ht
      _ = B := by simp
  have hunion := hint_inner.union hint_outer
  refine hunion.mono_set fun x hx ↦ ?_
  by_cases hball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  · exact Or.inl hball
  · exact Or.inr ⟨hKR hx, hball⟩

/-- **Hypothesis-sharpness counterexample for `d ≥ 3`**: in dimension `d = 2`, for every `x ≠ 0`,
the Dirac Riesz integrand `t ↦ rieszDiracKernel 2 (2 * t) x` fails to be integrable on `(0, 1)`
because `c_{2, 2t} ~ (4π (1 - t))⁻¹` as `t → 1⁻`. -/
theorem not_integrableOn_rieszDiracKernel_two {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ rieszDiracKernel 2 (2 * t) x) (Set.Ioo (0 : ℝ) 1) volume := by
  intro hint
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- Show `1 / (1 - t)` is integrable on `Ioo (1 / 2) 1`, contradiction.
  have hnot_inv : ¬ IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Set.Ioo (1 / 2 : ℝ) 1) volume := by
    intro hinv
    have hshift : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ))) (Set.Ioo (0 : ℝ) (1 / 2)) volume := by
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume 1
      have hpre : e ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
        ext u
        change (1 / 2 : ℝ) < 1 - u ∧ 1 - u < 1 ↔ 0 < u ∧ u < 1 / 2
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hinv
      rw [hpre] at hcomp
      refine hcomp.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      have he : e u = 1 - u := rfl
      rw [Function.comp_apply, he, sub_sub_cancel, Real.rpow_neg_one]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hshift
    norm_num at hshift
  apply hnot_inv
  have hGam_pos_cont : ContinuousOn (fun t : ℝ ↦ Real.Gamma (2 - t)) (Set.Icc (1 / 2) 1) := by
    have hsub : Set.MapsTo (fun t : ℝ ↦ 2 - t) (Set.Icc (1 / 2 : ℝ) 1) (Set.Icc 1 (3 / 2)) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (continuousOn_Gamma_Icc (a := 1) (b := 3 / 2) zero_lt_one).comp
      (continuous_const.sub continuous_id).continuousOn hsub
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) hGam_pos_cont
  have hm_pos : 0 < Real.Gamma (2 - t_min) := Real.Gamma_pos_of_pos (by linarith [ht_min_mem.2])
  have hGam_t_cont : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_Gamma_Icc (by norm_num)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hGam_t_cont
  let M : ℝ := max 1 M₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₁)
  let rmin : ℝ := min (‖x‖ ^ (-(1 : ℝ))) 1
  have hrmin_pos : 0 < rmin := lt_min (Real.rpow_pos_of_pos hx_pos _) zero_lt_one
  let C : ℝ := (M * Real.pi * 4) / (Real.Gamma (2 - t_min) * rmin)
  have hC_pos : 0 < C := by positivity
  have hint_half : IntegrableOn (fun t : ℝ ↦ rieszDiracKernel 2 (2 * t) x)
      (Set.Ioo (1 / 2 : ℝ) 1) volume :=
    hint.mono_set fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  refine (hint_half.norm.const_mul C).mono'
    ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h1mt_pos.le)]
  rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx),
    TauCeti.rieszPotentialConst_def]
  have hnum : (((2 : ℕ) : ℝ) - 2 * t) / 2 = 1 - t := by norm_num; ring
  have hden : (2 * t) / 2 = t := by ring
  have hpi : Real.pi ^ (((2 : ℕ) : ℝ) / 2) = Real.pi := by norm_num
  rw [hnum, hden, hpi]
  have hgam_eq : Real.Gamma (1 - t) = Real.Gamma (2 - t) / (1 - t) := by
    have h := Real.Gamma_add_one h1mt_pos.ne'
    rw [show (1 - t) + 1 = 2 - t by ring] at h
    rw [h, mul_div_cancel_left₀ _ h1mt_pos.ne']
  have hgam_lb : Real.Gamma (2 - t_min) ≤ Real.Gamma (2 - t) :=
    ht_min_le ⟨ht.1.le, ht.2.le⟩
  have hgam_t_le : Real.Gamma t ≤ M := by
    have hbd := hM₁ t ⟨ht.1.le, ht.2.le⟩
    rw [Real.norm_eq_abs] at hbd
    exact (le_abs_self _).trans (hbd.trans (le_max_right 1 M₁))
  have h2t_le : (2 : ℝ) ^ (2 * t) ≤ 4 := by
    calc (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ht.2])
      _ = 4 := by norm_num
  have hpow_lb : rmin ≤ ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ)) := by
    have hexp_ge : -(1 : ℝ) ≤ 2 * t - ((2 : ℕ) : ℝ) := by norm_num; linarith [ht.1]
    have hexp_le : 2 * t - ((2 : ℕ) : ℝ) ≤ 0 := by norm_num; linarith [ht.2]
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · calc rmin ≤ ‖x‖ ^ (-(1 : ℝ)) := min_le_left _ _
        _ ≤ ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1 hexp_ge
    · calc rmin ≤ 1 := min_le_right _ _
        _ = ‖x‖ ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hx_pos h1.le hexp_le
  have hval_nn : 0 ≤ Real.Gamma (1 - t) / (Real.Gamma t * Real.pi * (2 : ℝ) ^ (2 * t)) *
      ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ)) := by
    have : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos h1mt_pos
    have : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht_pos
    have : 0 < (2 : ℝ) ^ (2 * t) := Real.rpow_pos_of_pos zero_lt_two _
    positivity
  rw [Real.norm_of_nonneg hval_nn, hgam_eq]
  have hden_le : Real.Gamma t * Real.pi * (2 : ℝ) ^ (2 * t) ≤ M * Real.pi * 4 := by
    have hgt_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht_pos
    have h2t_pos : 0 < (2 : ℝ) ^ (2 * t) := Real.rpow_pos_of_pos zero_lt_two _
    have h1 : Real.Gamma t * Real.pi ≤ M * Real.pi :=
      mul_le_mul_of_nonneg_right hgam_t_le Real.pi_pos.le
    exact mul_le_mul h1 h2t_le h2t_pos.le (by positivity)
  have hfrac_lb : (Real.Gamma (2 - t_min) / (1 - t)) / (M * Real.pi * 4) * rmin ≤
      (Real.Gamma (2 - t) / (1 - t)) / (Real.Gamma t * Real.pi * (2 : ℝ) ^ (2 * t)) *
        ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ)) := by
    have hgt_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht_pos
    have h2t_pos : 0 < (2 : ℝ) ^ (2 * t) := Real.rpow_pos_of_pos zero_lt_two _
    have hgam_t_pos : 0 ≤ Real.Gamma (2 - t) :=
      (Real.Gamma_pos_of_pos (by linarith [ht.2])).le
    have hnum_nn : 0 ≤ Real.Gamma (2 - t) / (1 - t) := div_nonneg hgam_t_pos h1mt_pos.le
    have hden_pos : 0 < Real.Gamma t * Real.pi * (2 : ℝ) ^ (2 * t) :=
      mul_pos (mul_pos hgt_pos Real.pi_pos) h2t_pos
    refine mul_le_mul ?_ hpow_lb hrmin_pos.le (div_nonneg hnum_nn hden_pos.le)
    exact div_le_div₀ hnum_nn (div_le_div_of_nonneg_right hgam_lb h1mt_pos.le)
      hden_pos hden_le
  calc (1 - t)⁻¹ = C * ((Real.Gamma (2 - t_min) / (1 - t)) / (M * Real.pi * 4) * rmin) := by
        dsimp [C]
        field_simp [h1mt_pos.ne', hm_pos.ne', hrmin_pos.ne', hM_pos.ne', Real.pi_ne_zero]
    _ ≤ C * ((Real.Gamma (2 - t) / (1 - t)) / (Real.Gamma t * Real.pi * (2 : ℝ) ^ (2 * t)) *
          ‖x‖ ^ (2 * t - ((2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hfrac_lb hC_pos.le

end StandardLeanAxiomsWitnesses

/-! ### 3. Chen–Véron Fundamental Solution Theorem (`d ≥ 3`) -/

section ChenVeronTheorem

/-- **Chen–Véron Fundamental Solution of the Logarithmic Laplacian (`d ≥ 3`)**
(H. Chen and L. Véron, *The Cauchy problem associated to the logarithmic Laplacian with an
application to the fundamental solution*, J. Funct. Anal. **287** (2024), no. 3, Paper No. 110470,
Theorem 1.8):

For every dimension `d ≥ 3`:
1. For every `t ∈ (0, 1)` and `x ∈ ℝᵈ \ {0}`, the improper radial Riesz potential
   `(I_{2t}^{rad} Φ_1)(x)` converges;
2. `chenVeronKernel d` (`Φ_log`) is locally integrable on `ℝᵈ` and belongs to `L_0^1(ℝᵈ)`;
3. There exists `C > 0` such that `‖Φ_log(x)‖ ≤ C * (‖x‖ ^ ((3 - d) / 2) / log ‖x‖)` for all
   `x ∈ ℝᵈ` with `2 ≤ ‖x‖`;
4. `log(-Δ) Φ_log = δ_0` in `𝓓'(ℝᵈ, ℂ)`, i.e.
   `logLaplacianOfLogTail (chenVeronKernel d) = Distribution.mapCLM Complex.ofRealCLM δ_0`. -/
theorem chenVeron_fundamentalSolution_logLaplacian {d : ℕ} (hd : 3 ≤ d) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∃ L : ℂ, Tendsto (fun R : ℝ ↦ (TauCeti.rieszPotentialConst d (2 * t) : ℂ) *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          helmholtzFundSol d y / ((‖x - y‖ ^ ((d : ℝ) - 2 * t) : ℝ) : ℂ)) atTop (𝓝 L)) ∧
    LocallyIntegrable (chenVeronKernel d) volume ∧
    MemLogTail (chenVeronKernel d) ∧
    (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), 2 ≤ ‖x‖ →
      ‖chenVeronKernel d x‖ ≤ C * (‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) / Real.log ‖x‖)) ∧
    logLaplacianOfLogTail (chenVeronKernel d) =
      Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (0 : EuclideanSpace ℝ (Fin d))) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdE : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hdim.symm ▸ hd
  have hhelm_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      helmholtzFundSol d y = helmholtzRadialProfile d ‖y‖ := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, helmholtzFundSol_zero, helmholtzRadialProfile_zero]
    · rw [helmholtzFundSol_def, ite_eq_right_of_eq_false _ _ (eq_false hy),
        helmholtzRadialProfile_of_pos d (norm_pos_iff.mpr hy)]
  have hcv_eq : chenVeronKernel d =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        helmholtzRadialProfile (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ‖x‖ +
          (chenVeronRemainder x : ℂ) := by
    ext x
    rw [hdim]
    by_cases hx : x = 0
    · simp [hx, chenVeronKernel_zero, helmholtzRadialProfile_zero, chenVeronRemainder_zero]
    · rw [chenVeronKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      have hdirac_eq : (fun t : ℝ ↦ rieszDiracKernel d (2 * t) x) =
          fun t ↦ TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ)) :=
        funext fun t ↦ by rw [rieszDiracKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      have hrad_ioo : EqOn
          (fun t : ℝ ↦ rieszPotentialRad d (2 * t) (helmholtzFundSol d) x)
          (fun t : ℝ ↦ helmholtzRadialProfile d ‖x‖ -
            (((Real.Gamma t)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), TauCeti.heatKernel v x *
              ∫ s in Set.Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ))
          (Set.Ioo 0 1) := fun t ht ↦ by
        dsimp only
        rw [rieszPotentialRad_def]
        simp_rw [hhelm_eq]
        have hlim := tendsto_riesz_ball_helmholtzRadialProfile hdE ht hx
        rw [hdim] at hlim
        exact hlim.limUnder_eq
      have hrad_int_eq : (∫ t in (0 : ℝ)..1, rieszPotentialRad d (2 * t) (helmholtzFundSol d) x) =
          ∫ t in (0 : ℝ)..1, (helmholtzRadialProfile d ‖x‖ -
            (((Real.Gamma t)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), TauCeti.heatKernel v x *
              ∫ s in Set.Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hrad_ioo
      have hdecomp := integral_riesz_add_helmholtz_eq_add_chenVeronRemainder hdE hx
      rw [hdim] at hdecomp
      rw [hdirac_eq, hrad_int_eq, hdecomp]
  have hmem : MemLogTail (chenVeronKernel d) := by
    rw [hcv_eq]; exact memLogTail_helmholtz_add_chenVeronRemainder hdE
  refine ⟨?_, ?_, hmem, ?_, ?_⟩
  · intro t ht x hx
    simp_rw [hhelm_eq]
    have hlim := tendsto_riesz_ball_helmholtzRadialProfile hdE ht hx
    rw [hdim] at hlim
    exact ⟨_, hlim⟩
  · rw [hcv_eq]; exact locallyIntegrable_helmholtz_add_chenVeronRemainder hdE
  · rw [hcv_eq]
    simpa [hdim] using exists_norm_helmholtz_add_chenVeronRemainder_le_div_log hdE
  · ext φ
    rw [logLaplacianOfLogTail_apply hmem φ]
    simp_rw [hcv_eq]
    rw [integral_logLaplacianPointwise_smul_helmholtz_add_chenVeronRemainder hdE φ]
    simp

/-! ### 4. Distributional Pairing and Tempered Distribution Corollaries -/

private theorem nontrivial_euclideanSpace_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have hd1 : 0 < d := by omega
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ 1
  exact ⟨⟨e, 0, fun h ↦ one_ne_zero (α := ℝ) (by
    simpa [e] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd1⟩) h)⟩⟩

/-- Distributional pairing form of the Chen–Véron theorem: for every `d ≥ 3` and every test
function `φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)`,
`∫ x, logLaplacianPointwise φ x • chenVeronKernel d x = (φ 0 : ℂ)`. -/
theorem chenVeronKernel_logLaplacian_apply {d : ℕ} (hd : 3 ≤ d)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        logLaplacianPointwise (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • chenVeronKernel d x =
      (φ 0 : ℂ) := by
  obtain ⟨_, _, hmem, _, hpde⟩ := chenVeron_fundamentalSolution_logLaplacian hd
  have h1 := congrArg (fun T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) ↦ T φ) hpde
  simpa [logLaplacianOfLogTail_apply hmem φ] using h1

/-- Uniform exterior boundedness of `chenVeronKernel d` on `{x | 2 ≤ ‖x‖}` for every `d ≥ 3`. -/
theorem exists_norm_chenVeronKernel_le_const {d : ℕ} (hd : 3 ≤ d) :
    ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin d), 2 ≤ ‖x‖ → ‖chenVeronKernel d x‖ ≤ M := by
  obtain ⟨_, _, _, ⟨C, hC, hbd⟩, _⟩ := chenVeron_fundamentalSolution_logLaplacian hd
  refine ⟨C / Real.log 2, div_pos hC (Real.log_pos one_lt_two), fun x hx ↦ ?_⟩
  have hlog : Real.log 2 ≤ Real.log ‖x‖ := Real.log_le_log zero_lt_two hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_le : ((3 : ℝ) - (d : ℝ)) / 2 ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow_le : ‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) ≤ 1 := by
    calc ‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2)
        ≤ ‖x‖ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      _ = 1 := Real.rpow_zero _
  calc ‖chenVeronKernel d x‖
      ≤ C * (‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) / Real.log ‖x‖) := hbd x hx
    _ ≤ C * (1 / Real.log 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ zero_le_one hpow_le hlog2_pos hlog) hC.le
    _ = C / Real.log 2 := by ring

/-- Integrability of `φ * chenVeronKernel d` for every Schwartz function `φ : 𝓢(ℝᵈ, ℂ)` when
`d ≥ 3`. -/
theorem integrable_schwartz_mul_chenVeronKernel {d : ℕ} (hd : 3 ≤ d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ φ x * chenVeronKernel d x) volume := by
  obtain ⟨_, hloc, _, _, _⟩ := chenVeron_fundamentalSolution_logLaplacian hd
  obtain ⟨M, _, hbd⟩ := exists_norm_chenVeronKernel_le_const hd
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ φ x * chenVeronKernel d x) volume :=
    φ.continuous.aestronglyMeasurable.mul hloc.aestronglyMeasurable
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ φ x * chenVeronKernel d x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) volume := by
    obtain ⟨B, hB⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
      |>.exists_bound_of_continuousOn φ.continuous.continuousOn
    refine ((hloc.integrableOn_isCompact (isCompact_closedBall 0 2)).norm.const_mul (max 0 B)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_right 0 B)) (norm_nonneg _)
  have hout : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ φ x * chenVeronKernel d x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ volume := by
    refine ((φ.integrable.integrableOn (s := (Metric.closedBall 0 2)ᶜ)).norm.const_mul M).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx2 : 2 ≤ ‖x‖ := le_of_lt (by simpa [Metric.mem_closedBall] using hx)
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd x hx2) (norm_nonneg _)
  rw [← integrableOn_univ,
    ← Set.union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)]
  exact hball.union hout

/-- Tempered distribution `T_{Φ_log} ∈ 𝓢'(ℝᵈ, ℂ)` induced by `chenVeronKernel d` for `d ≥ 3`. -/
def chenVeronKernelTempered {d : ℕ} (hd : 3 ≤ d) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  let hloc := (chenVeron_fundamentalSolution_logLaplacian hd).2.1
  let hM := exists_norm_chenVeronKernel_le_const hd
  let I_ball : ℝ := ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2, ‖chenVeronKernel d x‖
  let I_tail : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ (-(d + 1 : ℝ))
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    (SchwartzMap.mkCLMtoNormedSpace
      (fun φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦
        ∫ x : EuclideanSpace ℝ (Fin d), φ x * chenVeronKernel d x)
      (fun φ ψ ↦ by
        have hadd : (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ + ψ) x * chenVeronKernel d x) =
            fun x ↦ φ x * chenVeronKernel d x + ψ x * chenVeronKernel d x := by
          ext x; simp [add_mul]
        rw [hadd, integral_add (integrable_schwartz_mul_chenVeronKernel hd φ)
          (integrable_schwartz_mul_chenVeronKernel hd ψ)])
      (fun c φ ↦ by
        have hsm : (fun x : EuclideanSpace ℝ (Fin d) ↦ (c • φ) x * chenVeronKernel d x) =
            fun x ↦ c • (φ x * chenVeronKernel d x) := by
          ext x; simp [smul_eq_mul, mul_assoc]
        rw [hsm, integral_smul, RingHom.id_apply])
      ⟨{(0, 0), (d + 1, 0)}, I_ball + hM.choose * (2 : ℝ) ^ (d + 1) * I_tail,
        by
          have h1 : 0 ≤ I_ball := integral_nonneg fun _ ↦ norm_nonneg _
          have h2 : 0 ≤ I_tail :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
          have h3 : 0 ≤ hM.choose := hM.choose_spec.1.le
          exact add_nonneg h1 (mul_nonneg (mul_nonneg h3 (pow_nonneg zero_le_two _)) h2),
        fun φ ↦ by
          let S : ℝ := (({(0, 0), (d + 1, 0)} : Finset (ℕ × ℕ)).sup
            (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2)) φ
          have hS_nn : 0 ≤ S := apply_nonneg _ _
          have hS0 : ∀ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ ≤ S := fun x ↦ by
            have h1 : ‖φ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
              simpa [norm_iteratedFDeriv_zero] using φ.le_seminorm ℂ 0 0 x
            have h2 : SchwartzMap.seminorm ℂ 0 0 φ ≤ S :=
              Seminorm.le_def.mp
                (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
                  (by simp : (0, 0) ∈ ({(0, 0), (d + 1, 0)} : Finset (ℕ × ℕ)))) φ
            exact h1.trans h2
          have hSd : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (d + 1) * ‖φ x‖ ≤ S := fun x ↦ by
            have h1 : ‖x‖ ^ (d + 1) * ‖φ x‖ ≤ SchwartzMap.seminorm ℂ (d + 1) 0 φ := by
              simpa [norm_iteratedFDeriv_zero] using φ.le_seminorm ℂ (d + 1) 0 x
            have h2 : SchwartzMap.seminorm ℂ (d + 1) 0 φ ≤ S :=
              Seminorm.le_def.mp
                (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
                  (by simp : (d + 1, 0) ∈ ({(0, 0), (d + 1, 0)} : Finset (ℕ × ℕ)))) φ
            exact h1.trans h2
          have htail_cont : Continuous
              (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(d + 1 : ℝ))) :=
            (continuous_const.add continuous_norm).rpow continuous_const
              fun x ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne'
          have htail_int : Integrable
              (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(d + 1 : ℝ))) volume := by
            have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
              nontrivial_euclideanSpace_of_three_le hd
            have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
              finrank_euclideanSpace_fin
            have hout : IntegrableOn
                (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(d + 1 : ℝ)))
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
              have hrpow : IntegrableOn
                  (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(d + 1 : ℝ)))
                  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
                rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
                  (E := EuclideanSpace ℝ (Fin d)) (mu := volume) one_pos, hdim]
                linarith
              refine hrpow.mono' htail_cont.aestronglyMeasurable.restrict ?_
              filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
              have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
              have hneg_le : -(d + 1 : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
              exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx1) (by linarith) hneg_le
            have hball : IntegrableOn
                (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(d + 1 : ℝ)))
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
              htail_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
            rw [← integrableOn_univ,
              ← Set.union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)]
            exact hball.union hout
          have hint_full := integrable_schwartz_mul_chenVeronKernel hd φ
          have hsplit : (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x * chenVeronKernel d x‖) =
              (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
                ‖φ x * chenVeronKernel d x‖) +
              (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ,
                ‖φ x * chenVeronKernel d x‖) := by
            rw [← setIntegral_union disjoint_compl_right
                isClosed_closedBall.measurableSet.compl hint_full.norm.integrableOn
                hint_full.norm.integrableOn, Set.union_compl_self, setIntegral_univ]
          have hb1 : (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
                ‖φ x * chenVeronKernel d x‖) ≤ I_ball * S := by
            calc (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
                    ‖φ x * chenVeronKernel d x‖)
                ≤ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
                    S * ‖chenVeronKernel d x‖ := by
                  refine setIntegral_mono_on hint_full.norm.integrableOn
                    ((hloc.integrableOn_isCompact (isCompact_closedBall 0 2)).norm.const_mul S)
                    measurableSet_closedBall fun x _ ↦ ?_
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (hS0 x) (norm_nonneg _)
              _ = S * I_ball := integral_const_mul S _
              _ = I_ball * S := mul_comm S I_ball
          have hb2 : (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ,
                ‖φ x * chenVeronKernel d x‖) ≤ hM.choose * (2 : ℝ) ^ (d + 1) * I_tail * S := by
            calc (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ,
                    ‖φ x * chenVeronKernel d x‖)
                ≤ ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ,
                    (hM.choose * (2 : ℝ) ^ (d + 1) * S) * (1 + ‖x‖) ^ (-(d + 1 : ℝ)) := by
                  refine setIntegral_mono_on hint_full.norm.integrableOn
                    (htail_int.integrableOn.const_mul _)
                    isClosed_closedBall.measurableSet.compl fun x hx ↦ ?_
                  have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
                  have h1x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
                  have hpow : (1 + ‖x‖) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * ‖x‖ ^ (d + 1) := by
                    rw [← mul_pow]
                    exact pow_le_pow_left₀ (by positivity) h1x (d + 1)
                  have hphi : ‖φ x‖ ≤ (2 : ℝ) ^ (d + 1) * S * (1 + ‖x‖) ^ (-(d + 1 : ℝ)) := by
                    rw [Real.rpow_neg (by positivity),
                      show (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
                      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by positivity) _)]
                    calc ‖φ x‖ * (1 + ‖x‖) ^ (d + 1)
                        ≤ ‖φ x‖ * ((2 : ℝ) ^ (d + 1) * ‖x‖ ^ (d + 1)) :=
                          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
                      _ = (2 : ℝ) ^ (d + 1) * (‖x‖ ^ (d + 1) * ‖φ x‖) := by ring
                      _ ≤ (2 : ℝ) ^ (d + 1) * S :=
                          mul_le_mul_of_nonneg_left (hSd x) (by positivity)
                  rw [norm_mul]
                  calc ‖φ x‖ * ‖chenVeronKernel d x‖
                      ≤ ((2 : ℝ) ^ (d + 1) * S * (1 + ‖x‖) ^ (-(d + 1 : ℝ))) * hM.choose :=
                        mul_le_mul hphi (hM.choose_spec.2 x hx2.le) (norm_nonneg _) (by positivity)
                    _ = (hM.choose * (2 : ℝ) ^ (d + 1) * S) * (1 + ‖x‖) ^ (-(d + 1 : ℝ)) := by ring
              _ ≤ ∫ x : EuclideanSpace ℝ (Fin d),
                    (hM.choose * (2 : ℝ) ^ (d + 1) * S) * (1 + ‖x‖) ^ (-(d + 1 : ℝ)) := by
                  refine setIntegral_le_integral (htail_int.const_mul _) (.of_forall fun x ↦ ?_)
                  have hMpos : 0 < hM.choose := hM.choose_spec.1
                  have hrp : 0 ≤ (1 + ‖x‖) ^ (-(d + 1 : ℝ)) := Real.rpow_nonneg (by positivity) _
                  positivity
              _ = (hM.choose * (2 : ℝ) ^ (d + 1) * S) * I_tail := integral_const_mul _ _
              _ = hM.choose * (2 : ℝ) ^ (d + 1) * I_tail * S := by ring
          calc ‖∫ x : EuclideanSpace ℝ (Fin d), φ x * chenVeronKernel d x‖
              ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖φ x * chenVeronKernel d x‖ :=
                norm_integral_le_integral_norm _
            _ = (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
                  ‖φ x * chenVeronKernel d x‖) +
                (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ,
                  ‖φ x * chenVeronKernel d x‖) :=
                hsplit
            _ ≤ I_ball * S + hM.choose * (2 : ℝ) ^ (d + 1) * I_tail * S := add_le_add hb1 hb2
            _ = (I_ball + hM.choose * (2 : ℝ) ^ (d + 1) * I_tail) * S := by ring⟩)

/-- Evaluation formula for `Distribution.chenVeronKernelTempered`. -/
theorem chenVeronKernelTempered_apply {d : ℕ} (hd : 3 ≤ d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    chenVeronKernelTempered hd φ =
      ∫ x : EuclideanSpace ℝ (Fin d), φ x * chenVeronKernel d x := by
  dsimp only [chenVeronKernelTempered]
  rw [ContinuousLinearMap.toPointwiseConvergenceCLM_apply]
  rfl

/-- Independent `d ≥ 4` deduction: for every `d ≥ 4`, local integrability together with the
Chen–Véron exterior decay bound `|Φ_log(x)| ≤ C |x|^{(3 - d) / 2} / log |x|` yields
`MemLogTail (chenVeronKernel d)` via `memLogTail_of_locallyIntegrable_of_rpow_decay`. -/
theorem chenVeronKernel_memLogTail_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    MemLogTail (chenVeronKernel d) := by
  have hd3 : 3 ≤ d := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_three_le hd3
  obtain ⟨_, hloc, _, ⟨C, hC, hbd⟩, _⟩ := chenVeron_fundamentalSolution_logLaplacian hd3
  refine memLogTail_of_locallyIntegrable_of_rpow_decay hloc
    (C := C / Real.log 2) (α := ((d : ℝ) - 3) / 2)
    (div_nonneg hC.le (Real.log_pos one_lt_two).le) ?_ ?_
  · have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro x hx
    have hlog : Real.log 2 ≤ Real.log ‖x‖ := Real.log_le_log zero_lt_two hx
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp : -(((d : ℝ) - 3) / 2) = ((3 : ℝ) - (d : ℝ)) / 2 := by ring
    rw [hexp]
    calc ‖chenVeronKernel d x‖
        ≤ C * (‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) / Real.log ‖x‖) := hbd x hx
      _ ≤ C * (‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) / Real.log 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) hlog2_pos hlog) hC.le
      _ = (C / Real.log 2) * ‖x‖ ^ (((3 : ℝ) - (d : ℝ)) / 2) := by ring

end ChenVeronTheorem

end Distribution

end
