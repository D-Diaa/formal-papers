/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatMaximal
public import PaperLib.Analysis.SemigroupMultiplier.KernelMeasurability
public import PaperLib.Analysis.SemigroupMultiplier.LittlewoodPaleyKernel
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Cutoffs

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Spectral Multiplier Kernels, Condition `(P_q)`, and Scale-Invariant Sobolev Norm `(S_q)`

Develops the canonical pointwise spectral multiplier heat kernels `M_t(x, y)` and `M̃_{t, R}(x, y)`,
their exact pointwise factorization and Fourier / time-derivative representations, the
scale-invariant Plancherel condition `(P_q)`, and the scale-invariant Sobolev condition `(S_q)`.

## Main definitions and results

* `MeasureTheory.weightedMultiplierSymbol`, `MeasureTheory.multiplierDampSymbol`,
  `MeasureTheory.multiplierKernelLp`, `MeasureTheory.scaledHeatKernel`,
  `MeasureTheory.heatMultiplierKernel`, `MeasureTheory.tildeMultiplierKernel`:
  canonical proof-free `L²` and continuous-in-`t ≥ 0` pointwise spectral multiplier kernels,
  exact joint measurability (`measurable_iSup_enorm_scaledHeatKernel`), exact pointwise
  factorization `M_t(x, y) = ∫ u, M̃_{t, R}(x, u) P_{R⁻¹}(u, y) dμ(u)`
  (`heatMultiplierKernel_eq_integral_tildeMultiplierKernel`), Fourier representation
  (`scaledHeatKernel_eq_integral_fourier`), and time-derivative integral formula
  (`heatMultiplierKernel_zero_sub_eq_integral`).
* `MeasureTheory.HasScalePlancherelBound`: scale-invariant Plancherel condition `(P_q)`
  (`\label{def:sm-plancherel-cond}`), implying absolute continuity of `E` on `(0, ∞)`
  (`HasScalePlancherelBound.proj_eq_zero_of_volume_eq_zero`) and the `L²` maximal kernel bound
  (`HasScalePlancherelBound.lintegral_sq_iSup_enorm_heatMultiplierKernel_le`).
* `MeasureTheory.scaleSobolevNorm`, `MeasureTheory.HasScaleSobolevBound`: scale-invariant Sobolev
  condition `(S_q)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real ContDiff
open Filter Metric Set TauCeti FourierTransform TemperedDistribution
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Canonical Pointwise Multiplier Kernels and Exact Representations -/

section MultiplierKernels

/-- Damped, smoothly weighted dyadic symbol
`λ ↦ 1_{0 < R ∧ λ ∈ [R/2, 2R]} · exp(λ / R) · w(λ / R) · m(λ)` for a continuous weight `w`. -/
def weightedMultiplierSymbol (R : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (m : BoundedBorelFunction ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam ↦ if 0 < R ∧ lam ∈ Icc (R / 2) (2 * R) then
      ((Real.exp (lam / R) * w (lam / R) : ℝ) : ℂ) * m lam else 0)
    (Measurable.ite
      (show MeasurableSet {lam : ℝ | 0 < R ∧ lam ∈ Icc (R / 2) (2 * R)} by
        by_cases hR : 0 < R
        · convert (measurableSet_Icc : MeasurableSet (Icc (R / 2) (2 * R))) using 1
          ext lam; simp [hR]
        · convert MeasurableSet.empty using 1
          ext lam; simp [hR])
      ((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (measurable_id.div_const R)).mul
          (hw.measurable.comp (measurable_id.div_const R)))).mul m.measurable)
      measurable_const)
    (by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (1 / 2 : ℝ) 2) (f := w) hw.continuousOn
      refine ⟨Real.exp 2 * max M 0 * ‖m‖, by positivity, fun lam ↦ ?_⟩
      split_ifs with h
      · rcases h with ⟨hR, hlo, hhi⟩
        have hdiv_lo : (1 / 2 : ℝ) ≤ lam / R := (le_div_iff₀ hR).mpr (by linarith)
        have hdiv_hi : lam / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hw_le : |w (lam / R)| ≤ max M 0 :=
          (by simpa [Real.norm_eq_abs] using hM (lam / R) ⟨hdiv_lo, hdiv_hi⟩ :
            |w (lam / R)| ≤ M).trans (le_max_left _ _)
        have h1 : Real.exp (lam / R) ≤ Real.exp 2 := Real.exp_le_exp.mpr hdiv_hi
        have h2 : ‖m lam‖ ≤ ‖m‖ := m.norm_coe_le_norm lam
        gcongr
      · rw [norm_zero]; positivity)

/-- Definitional evaluation of `weightedMultiplierSymbol`. -/
@[simp]
theorem weightedMultiplierSymbol_apply (R : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (m : BoundedBorelFunction ℝ) (lam : ℝ) :
    weightedMultiplierSymbol R w hw m lam =
      if 0 < R ∧ lam ∈ Icc (R / 2) (2 * R) then
        ((Real.exp (lam / R) * w (lam / R) : ℝ) : ℂ) * m lam else 0 :=
  BoundedBorelFunction.ofFunction_apply _ _ _ lam

/-- Exponentially damped dyadic symbol
`λ ↦ 1_{0 < R ∧ λ ∈ [R/2, 2R]} · exp(a · λ / R) · m(λ)`. -/
def multiplierDampSymbol (R a : ℝ) (m : BoundedBorelFunction ℝ) : BoundedBorelFunction ℝ :=
  weightedMultiplierSymbol R (fun u ↦ Real.exp ((a - 1) * u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) m

/-- Definitional evaluation of `multiplierDampSymbol`. -/
@[simp]
theorem multiplierDampSymbol_apply (R a : ℝ) (m : BoundedBorelFunction ℝ) (lam : ℝ) :
    multiplierDampSymbol R a m lam =
      if 0 < R ∧ lam ∈ Icc (R / 2) (2 * R) then
        ((Real.exp (a * lam / R) : ℝ) : ℂ) * m lam else 0 := by
  simp only [multiplierDampSymbol, weightedMultiplierSymbol_apply]
  split_ifs
  · congr 2; rw [← Real.exp_add]; congr 1; ring
  · rfl

section KernelDefs

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Canonical `Lp ℂ 2 μ` multiplier kernel slice `K_{m(A)}(·, y)` for a dyadic multiplier `m`
at scale `R > 0`, defined as `P_{1/(2R)} G_R(A) k_{1/(2R), y}`. -/
def multiplierKernelLp (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (y : Y) : Lp ℂ 2 μ :=
  semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
    (E.integral (multiplierDampSymbol R 1 m) (kernelSliceLp μ P (1 / (2 * R)) y))

/-- Definitional unfolding of `MeasureTheory.multiplierKernelLp`. -/
theorem multiplierKernelLp_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (y : Y) :
    multiplierKernelLp E P R m y =
      semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
        (E.integral (multiplierDampSymbol R 1 m) (kernelSliceLp μ P (1 / (2 * R)) y)) :=
  rfl

/-- General canonical continuous-in-`t ≥ 0` pointwise kernel
`⟪k_{1/(2R), x}, P_t G(A) k_{1/(2R), y}⟫_ℂ` at scale `R` and bounded Borel symbol `G`. -/
def scaledHeatKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (G : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) : ℂ :=
  ⟪kernelSliceLp μ P (1 / (2 * R)) x,
    semigroupOp E (t : ℂ) (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ

/-- Definitional unfolding of `MeasureTheory.scaledHeatKernel`. -/
theorem scaledHeatKernel_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (G : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) :
    scaledHeatKernel E P R G t x y =
      ⟪kernelSliceLp μ P (1 / (2 * R)) x,
        semigroupOp E (t : ℂ) (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ :=
  rfl

/-- Canonical continuous-in-`t ≥ 0` pointwise kernel `M_t(x, y)` of `P_t m(A)`.
At `t = 0` this gives the canonical pointwise kernel `K_{m(A)}(x, y)`. -/
def heatMultiplierKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) : ℂ :=
  scaledHeatKernel E P R (multiplierDampSymbol R 1 m) t x y

/-- Definitional unfolding of `MeasureTheory.heatMultiplierKernel`. -/
theorem heatMultiplierKernel_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) :
    heatMultiplierKernel E P R m t x y =
      ⟪kernelSliceLp μ P (1 / (2 * R)) x,
        semigroupOp E (t : ℂ)
          (E.integral (multiplierDampSymbol R 1 m) (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ :=
  rfl

/-- `heatMultiplierKernel` equals `scaledHeatKernel` for `multiplierDampSymbol R 1 m`. -/
theorem heatMultiplierKernel_eq_scaledHeatKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (P : ℝ → Y → Y → ℝ) (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) :
    heatMultiplierKernel E P R m t x y =
      scaledHeatKernel E P R (multiplierDampSymbol R 1 m) t x y :=
  rfl

/-- Auxiliary damped kernel `M̃_{t, R}(x, y)` of `P_t e^{A/R} m(A)`, satisfying the exact pointwise
factorization `M_t(x, y) = ∫ u, M̃_{t, R}(x, u) · P_{R⁻¹}(u, y) ∂μ`. -/
def tildeMultiplierKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) : ℂ :=
  scaledHeatKernel E P R (multiplierDampSymbol R 2 m) t x y

/-- Definitional unfolding of `MeasureTheory.tildeMultiplierKernel`. -/
theorem tildeMultiplierKernel_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) :
    tildeMultiplierKernel E P R m t x y =
      ⟪kernelSliceLp μ P (1 / (2 * R)) x,
        semigroupOp E (t : ℂ)
          (E.integral (multiplierDampSymbol R 2 m) (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ :=
  rfl

/-- `tildeMultiplierKernel` equals `scaledHeatKernel` for `multiplierDampSymbol R 2 m`. -/
theorem tildeMultiplierKernel_eq_scaledHeatKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (P : ℝ → Y → Y → ℝ) (R : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) (x y : Y) :
    tildeMultiplierKernel E P R m t x y =
      scaledHeatKernel E P R (multiplierDampSymbol R 2 m) t x y :=
  rfl

/-- `t ↦ scaledHeatKernel E P R G t x y` is continuous on `[0, ∞)`. -/
theorem continuousOn_scaledHeatKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (G : BoundedBorelFunction ℝ) (x y : Y) :
    ContinuousOn (fun t : ℝ ↦ scaledHeatKernel E P R G t x y) (Ici 0) := by
  have hcomp : ContinuousOn
      (fun t : ℝ ↦ semigroupOp E (t : ℂ) (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)))
      (Ici 0) :=
    (continuousOn_semigroupOp_apply E _).comp Complex.continuous_ofReal.continuousOn
      fun t ht ↦ by simpa using ht
  exact continuous_const.continuousOn.inner hcomp

/-- By continuity in `t > 0`, the supremum over `t > 0` equals the countable supremum over
positive rationals. -/
theorem iSup_enorm_scaledHeatKernel_eq_rat (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (G : BoundedBorelFunction ℝ) (x y : Y) :
    (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y‖ₑ) =
      ⨆ q : {q : ℚ // (0 : ℚ) < q}, ‖scaledHeatKernel E P R G (q.1 : ℝ) x y‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ ‖scaledHeatKernel E P R G s x y‖ₑ) t :=
      continuous_eNorm.continuousAt.comp
        ((continuousOn_scaledHeatKernel E P R G x y).continuousAt (Ici_mem_nhds ht))
    by_contra hlt
    rw [not_le] at hlt
    have hnhds : {s : ℝ | (⨆ q : {q : ℚ // (0 : ℚ) < q},
        ‖scaledHeatKernel E P R G (q.1 : ℝ) x y‖ₑ) < ‖scaledHeatKernel E P R G s x y‖ₑ} ∈ 𝓝 t :=
      hcont (isOpen_Ioi.mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (Ioi_mem_nhds ht))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
    have hq_mem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (show (0 : ℝ) < q by linarith [mem_Ioi.mp ht])
    have hq_gt := (hball hq_mem).1
    exact not_lt_of_ge (le_iSup (fun r : {r : ℚ // (0 : ℚ) < r} ↦
      ‖scaledHeatKernel E P R G (r.1 : ℝ) x y‖ₑ) ⟨q, hq_pos⟩) hq_gt
  · refine iSup_le fun ⟨q, hq⟩ ↦ ?_
    exact le_iSup (fun t : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R G t.1 x y‖ₑ)
      ⟨(q : ℝ), Set.mem_Ioi.mpr (by exact_mod_cast hq)⟩

/-- Pointwise bound at `t = 0` by the supremum over `t > 0`, by right-continuity at `0`. -/
theorem enorm_scaledHeatKernel_zero_le_iSup (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ)
    (R : ℝ) (G : BoundedBorelFunction ℝ) (x y : Y) :
    ‖scaledHeatKernel E P R G 0 x y‖ₑ ≤ ⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y‖ₑ := by
  have hlim : Tendsto (fun n : ℕ ↦ ‖scaledHeatKernel E P R G (1 / ((n : ℝ) + 1)) x y‖ₑ) atTop
      (𝓝 ‖scaledHeatKernel E P R G 0 x y‖ₑ) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Ici (0 : ℝ)] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun n ↦ Set.mem_Ici.mpr (by positivity))
    exact (continuous_eNorm.continuousAt.tendsto).comp
      (((continuousOn_scaledHeatKernel E P R G x y).continuousWithinAt le_rfl).tendsto.comp h1)
  exact le_of_tendsto hlim (.of_forall fun n ↦
    le_iSup (fun t : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R G t.1 x y‖ₑ)
      ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩)

end KernelDefs

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Exact joint measurability of `(x, y) ↦ scaledHeatKernel E P R G t x y` on `Y × Y`. -/
theorem measurable_uncurry_scaledHeatKernel {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (G : BoundedBorelFunction ℝ) (t : ℝ) :
    Measurable fun p : Y × Y ↦ scaledHeatKernel E P R G t p.1 p.2 :=
  measurable_uncurry_inner_kernelSliceLp hD hUG hK (by positivity : 0 < 1 / (2 * R))
    ((semigroupOp E (t : ℂ)).comp (E.integral G))

/-- Joint measurability of `(x, y) ↦ ⨆ t > 0, ‖scaledHeatKernel E P R G t x y‖ₑ` on `Y × Y`. -/
theorem measurable_iSup_enorm_scaledHeatKernel {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (G : BoundedBorelFunction ℝ) :
    Measurable fun p : Y × Y ↦ ⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 p.1 p.2‖ₑ := by
  simp_rw [iSup_enorm_scaledHeatKernel_eq_rat]
  exact Measurable.iSup fun q ↦ (measurable_uncurry_scaledHeatKernel hD hUG hK hR G q.1).eNorm

/-- Under Chapman–Kolmogorov, for `t > 0` and `R > 0`, `scaledHeatKernel E P R G t x y` is
pointwise equal everywhere to `∫ w, P_t(x, w) · (P_{1/(2R)} G(A) k_{1/(2R), y})(w) dμ(w)`. -/
theorem scaledHeatKernel_eq_integral_of_pos {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (G : BoundedBorelFunction ℝ) (x y : Y) :
    scaledHeatKernel E P R G t x y =
      ∫ w, (P t x w : ℂ) *
        (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
          (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)) : Y → ℂ) w ∂μ := by
  have hs : 0 < 1 / (2 * R) := by positivity
  rw [scaledHeatKernel_def]
  calc ⟪kernelSliceLp μ P (1 / (2 * R)) x,
          semigroupOp E (t : ℂ) (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ
      = ⟪semigroupOp E (t : ℂ) (kernelSliceLp μ P (1 / (2 * R)) x),
          E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ := by
        rw [inner_semigroupOp_left]; simp only [Complex.conj_ofReal]
    _ = ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (kernelSliceLp μ P t x),
          E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ := by
        congr 1
        rw [kernelSliceLp_eq_realKernelLp hD hUG hs x (hK.measurable_left hs x),
          kernelSliceLp_eq_realKernelLp hD hUG ht x (hK.measurable_left ht x),
          hCK.semigroupOp_realKernelLp_eq hD hUG hK ht hs x,
          hCK.semigroupOp_realKernelLp_eq hD hUG hK hs ht x]
        have hadd : t + 1 / (2 * R) = 1 / (2 * R) + t := add_comm _ _
        simp_rw [hadd]
    _ = ⟪kernelSliceLp μ P t x, semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
          (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y))⟫_ℂ := by
        rw [inner_semigroupOp_left]; simp only [Complex.conj_ofReal]
    _ = ∫ w, (P t w x : ℂ) * (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
          (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)) : Y → ℂ) w ∂μ :=
        inner_kernelSliceLp hD hUG ht x (hK.measurable_left ht x) _
    _ = ∫ w, (P t x w : ℂ) * (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
          (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)) : Y → ℂ) w ∂μ :=
        integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm ht x w])

/-- Pointwise identification of `⨆ t > 0, ‖scaledHeatKernel E P R G t x y‖ₑ` with the heat maximal
function of `P_{1/(2R)} G(A) k_{1/(2R), y}`. -/
theorem iSup_enorm_scaledHeatKernel_eq_heatMaximalOp {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {R : ℝ} (hR : 0 < R) (G : BoundedBorelFunction ℝ) (x y : Y) :
    (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y‖ₑ) =
      heatMaximalOp μ P (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
        (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)) : Y → ℂ) x := by
  rw [heatMaximalOp_def]
  refine iSup_congr fun ⟨t, ht⟩ ↦ ?_
  rw [scaledHeatKernel_eq_integral_of_pos hD hUG hK hCK hR ht G x y]

/-- **Exact pointwise factorization** `M_t(x, y) = ∫ u, M̃_{t, R}(x, u) · P_{R⁻¹}(u, y) ∂μ`
for all `R > 0`, `t : ℝ`, and `x, y : Y`. -/
theorem heatMultiplierKernel_eq_integral_tildeMultiplierKernel
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (m : BoundedBorelFunction ℝ) (x y : Y) :
    heatMultiplierKernel E P R m t x y =
      ∫ u, tildeMultiplierKernel E P R m t x u * (P R⁻¹ u y : ℂ) ∂μ := by
  have hs : 0 < 1 / (2 * R) := by positivity
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (semigroupOp E (t : ℂ)).comp (E.integral (multiplierDampSymbol R 2 m))
  let w : Lp ℂ 2 μ := T.adjoint (kernelSliceLp μ P (1 / (2 * R)) x)
  have hMtilde_ae : (fun u ↦ tildeMultiplierKernel E P R m t x u) =ᵐ[μ]
      fun u ↦ conj ((semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) w : Y → ℂ) u) := by
    filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hs w] with u hu
    have h1 : tildeMultiplierKernel E P R m t x u =
        conj ⟪kernelSliceLp μ P (1 / (2 * R)) u, w⟫_ℂ := by
      rw [tildeMultiplierKernel_def]
      change ⟪kernelSliceLp μ P (1 / (2 * R)) x, T (kernelSliceLp μ P (1 / (2 * R)) u)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
    rw [h1, inner_kernelSliceLp hD hUG hs u (hK.measurable_left hs u) w, hu]
    congr 1
    exact integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hK.symm hs u v])
  have hint_eq : (∫ u, tildeMultiplierKernel E P R m t x u * (P R⁻¹ u y : ℂ) ∂μ) =
      ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) w, kernelSliceLp μ P R⁻¹ y⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hMtilde_ae, kernelSliceLp_coe_ae hD hUG hRi y (hK.measurable_left hRi y)]
      with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, mul_comm]
  rw [hint_eq, inner_semigroupOp_left]
  simp only [Complex.conj_ofReal]
  have hswap : semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (kernelSliceLp μ P R⁻¹ y) =
      semigroupOp E ((R⁻¹ : ℝ) : ℂ) (kernelSliceLp μ P (1 / (2 * R)) y) := by
    rw [kernelSliceLp_eq_realKernelLp hD hUG hRi y (hK.measurable_left hRi y),
      kernelSliceLp_eq_realKernelLp hD hUG hs y (hK.measurable_left hs y),
      hCK.semigroupOp_realKernelLp_eq hD hUG hK hs hRi y,
      hCK.semigroupOp_realKernelLp_eq hD hUG hK hRi hs y]
    have hadd : 1 / (2 * R) + R⁻¹ = R⁻¹ + 1 / (2 * R) := add_comm _ _
    simp_rw [hadd]
  rw [hswap]
  symm
  change ⟪T.adjoint (kernelSliceLp μ P (1 / (2 * R)) x),
      semigroupOp E ((R⁻¹ : ℝ) : ℂ) (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left, heatMultiplierKernel_def]
  change ⟪kernelSliceLp μ P (1 / (2 * R)) x,
      (semigroupOp E (t : ℂ)).comp ((E.integral (multiplierDampSymbol R 2 m)).comp
        (semigroupOp E ((R⁻¹ : ℝ) : ℂ))) (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ = _
  have hprod : (E.integral (multiplierDampSymbol R 2 m)).comp (semigroupOp E ((R⁻¹ : ℝ) : ℂ)) =
      E.integral (multiplierDampSymbol R 1 m) := by
    rw [semigroupOp_def]
    change E.integral (multiplierDampSymbol R 2 m) *
        E.integral (semigroupSymbol ((R⁻¹ : ℝ) : ℂ)) = _
    rw [← map_mul]
    congr 1
    ext lam
    simp only [BoundedBorelFunction.mul_apply, multiplierDampSymbol_apply,
      semigroupSymbol_apply_of_re_nonneg (show 0 ≤ ((R⁻¹ : ℝ) : ℂ).re by simp [hRi.le])]
    split_ifs with h1 h2
    · rw [Complex.ofReal_exp, Complex.ofReal_exp]
      have hmul : Complex.exp ((2 * lam / R : ℝ) : ℂ) * m lam *
          Complex.exp (-((R⁻¹ : ℝ) : ℂ) * (lam : ℂ)) =
          (Complex.exp ((2 * lam / R : ℝ) : ℂ) * Complex.exp (-((R⁻¹ : ℝ) : ℂ) * (lam : ℂ))) *
            m lam := by ring
      rw [hmul, ← Complex.exp_add]
      congr 2
      push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    · exfalso; exact h2 (by linarith [h1.1, h1.2.1])
    · rw [zero_mul]
    · rw [zero_mul]
  rw [hprod]; rfl

/-- General Fubini + polarization identity for integral representations of spectral symbols. -/
private lemma inner_integral_eq_integral_of_rep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : ProjValMeasure ℝ H)
    (F : BoundedBorelFunction ℝ) (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (K : ℝ → BoundedBorelFunction ℝ)
    (hK_meas : Measurable (Function.uncurry fun ξ lam : ℝ ↦ K ξ lam))
    (hK_bdd : ∀ ξ lam, ‖K ξ lam‖ ≤ 1)
    (hrep : ∀ lam, F lam = ∫ ξ : ℝ, φ ξ * K ξ lam) (u v : H) :
    ⟪u, E.integral F v⟫_ℂ = ∫ ξ : ℝ, φ ξ * ⟪u, E.integral (K ξ) v⟫_ℂ := by
  have hdiag : ∀ w : H, ⟪w, E.integral F w⟫_ℂ = ∫ ξ : ℝ, φ ξ * ⟪w, E.integral (K ξ) w⟫_ℂ := by
    intro w
    rw [← E.integral_diag_eq_inner_integral F w]
    simp_rw [← E.integral_diag_eq_inner_integral (K _) w]
    have hprod : Integrable (Function.uncurry fun lam ξ : ℝ ↦ φ ξ * K ξ lam)
        ((E.diag w).prod volume) := by
      have hsm : AEStronglyMeasurable (Function.uncurry fun lam ξ : ℝ ↦ φ ξ * K ξ lam)
          ((E.diag w).prod volume) :=
        (hφ.aestronglyMeasurable.comp_snd).mul
          (hK_meas.comp measurable_swap).aestronglyMeasurable
      refine ⟨hsm, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
      have hle : ∀ ξ : ℝ, ∫⁻ lam : ℝ, ‖φ ξ * K ξ lam‖ₑ ∂(E.diag w) ≤
          ‖φ ξ‖ₑ * (E.diag w) Set.univ := fun ξ ↦ by
        calc ∫⁻ lam : ℝ, ‖φ ξ * K ξ lam‖ₑ ∂(E.diag w)
            ≤ ∫⁻ _ : ℝ, ‖φ ξ‖ₑ ∂(E.diag w) := lintegral_mono fun lam ↦ by
              rw [eNorm_mul]
              calc ‖φ ξ‖ₑ * ‖K ξ lam‖ₑ ≤ ‖φ ξ‖ₑ * 1 := by
                    gcongr
                    calc ‖K ξ lam‖ₑ = ENNReal.ofReal ‖K ξ lam‖ := (ofReal_norm _).symm
                      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hK_bdd ξ lam)
                      _ = 1 := ENNReal.ofReal_one
                _ = ‖φ ξ‖ₑ := mul_one _
          _ = ‖φ ξ‖ₑ * (E.diag w) Set.univ := by rw [lintegral_const]
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_mul_const'' _ hφ.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top hφ.2 (measure_lt_top (E.diag w) Set.univ)
    calc ∫ lam, F lam ∂(E.diag w)
        = ∫ lam, (∫ ξ, φ ξ * K ξ lam) ∂(E.diag w) := by simp_rw [hrep]
      _ = ∫ ξ, ∫ lam, φ ξ * K ξ lam ∂(E.diag w) := integral_integral_swap hprod
      _ = ∫ ξ, φ ξ * ∫ lam, K ξ lam ∂(E.diag w) := by simp_rw [integral_const_mul]
  have hint_diag : ∀ w : H, Integrable (fun ξ : ℝ ↦ φ ξ * ⟪w, E.integral (K ξ) w⟫_ℂ) volume := by
    intro w
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ⟪w, E.integral (K ξ) w⟫_ℂ) volume := by
      simp_rw [← E.integral_diag_eq_inner_integral (K _) w]
      exact (hK_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    refine (hφ.norm.const_mul (‖w‖ ^ 2)).mono' (hφ.aestronglyMeasurable.mul hmeas)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖⟪w, E.integral (K ξ) w⟫_ℂ‖ ≤ ‖w‖ * ‖E.integral (K ξ) w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (1 * ‖w‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (E.norm_integral_le zero_le_one (hK_bdd ξ)) (norm_nonneg _))
      _ = ‖w‖ ^ 2 := by ring
  have hpol : ∀ (A : H →L[ℂ] H),
      4 * ⟪u, A v⟫_ℂ = ⟪u + v, A (u + v)⟫_ℂ - ⟪u - v, A (u - v)⟫_ℂ -
        Complex.I * ⟪u + Complex.I • v, A (u + Complex.I • v)⟫_ℂ +
        Complex.I * ⟪u - Complex.I • v, A (u - Complex.I • v)⟫_ℂ := fun A ↦ by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  have h4 : (4 : ℂ) * ⟪u, E.integral F v⟫_ℂ =
      (4 : ℂ) * ∫ ξ : ℝ, φ ξ * ⟪u, E.integral (K ξ) v⟫_ℂ := by
    have h12 : (∫ ξ, φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ) -
        (∫ ξ, φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ) =
        ∫ ξ, (φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ) :=
      (integral_sub (hint_diag (u + v)) (hint_diag (u - v))).symm
    have h123 : (∫ ξ, (φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ)) -
        (∫ ξ, Complex.I * (φ ξ * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ)) =
        ∫ ξ, (φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ -
          Complex.I * (φ ξ * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ)) :=
      (integral_sub ((hint_diag (u + v)).sub (hint_diag (u - v)))
        ((hint_diag (u + Complex.I • v)).const_mul Complex.I)).symm
    have h1234 : (∫ ξ, (φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ -
          Complex.I * (φ ξ * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ))) +
        (∫ ξ, Complex.I * (φ ξ * ⟪u - Complex.I • v, E.integral (K ξ) (u - Complex.I • v)⟫_ℂ)) =
        ∫ ξ, (φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ -
          Complex.I * (φ ξ * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ) +
          Complex.I * (φ ξ * ⟪u - Complex.I • v, E.integral (K ξ) (u - Complex.I • v)⟫_ℂ)) :=
      (integral_add (((hint_diag (u + v)).sub (hint_diag (u - v))).sub
        ((hint_diag (u + Complex.I • v)).const_mul Complex.I))
        ((hint_diag (u - Complex.I • v)).const_mul Complex.I)).symm
    rw [hpol (E.integral F), hdiag (u + v), hdiag (u - v), hdiag (u + Complex.I • v),
      hdiag (u - Complex.I • v), ← integral_const_mul, ← integral_const_mul,
      h12, h123, h1234, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hξ := hpol (E.integral (K ξ))
    calc φ ξ * ⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
          φ ξ * ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ -
          Complex.I * (φ ξ * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ) +
          Complex.I * (φ ξ * ⟪u - Complex.I • v, E.integral (K ξ) (u - Complex.I • v)⟫_ℂ)
        = φ ξ * (⟪u + v, E.integral (K ξ) (u + v)⟫_ℂ -
            ⟪u - v, E.integral (K ξ) (u - v)⟫_ℂ -
            Complex.I * ⟪u + Complex.I • v, E.integral (K ξ) (u + Complex.I • v)⟫_ℂ +
            Complex.I * ⟪u - Complex.I • v, E.integral (K ξ) (u - Complex.I • v)⟫_ℂ) := by ring
      _ = φ ξ * (4 * ⟪u, E.integral (K ξ) v⟫_ℂ) := by rw [← hξ]
      _ = 4 * (φ ξ * ⟪u, E.integral (K ξ) v⟫_ℂ) := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- **Fourier representation (`eq_Mt`)**: if `n ∈ C(ℝ) ∩ L¹(ℝ)` with `𝓕 n ∈ L¹(ℝ)` satisfies
`n(λ / R) = exp(-t λ) G(λ)` for all `λ ≥ 0`, then
`scaledHeatKernel E P R G t x y = ∫ ξ, 𝓕 n ξ · complexKernel ... ((1 - 2π i ξ)/R) x y dξ`. -/
theorem scaledHeatKernel_eq_integral_fourier {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    (G : BoundedBorelFunction ℝ) (n : ℝ → ℂ) (hn_cont : Continuous n)
    (hn_int : Integrable n volume) (hFn_int : Integrable (𝓕 n) volume)
    (hmatch : ∀ lam : ℝ, 0 ≤ lam → ((Real.exp (-t * lam) : ℝ) : ℂ) * G lam = n (lam / R))
    (x y : Y) :
    scaledHeatKernel E P R G t x y =
      ∫ ξ : ℝ, 𝓕 n ξ *
        complexKernel E hD hUG hK
          (z := ((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ))
          (by simp [hR]) x y := by
  have hs : 0 < 1 / (2 * R) := by positivity
  let K : ℝ → BoundedBorelFunction ℝ := fun ξ ↦
    semigroupSymbol (Complex.I * (((-(2 * π * ξ) * R⁻¹ : ℝ) : ℂ)))
  have hK_re : ∀ ξ : ℝ, (Complex.I * (((-(2 * π * ξ) * R⁻¹ : ℝ) : ℂ))).re = 0 := fun ξ ↦ by simp
  have hK_meas : Measurable (Function.uncurry fun ξ lam : ℝ ↦ K ξ lam) := by
    have heq : (Function.uncurry fun ξ lam : ℝ ↦ K ξ lam) =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.2 then
          Complex.exp (((2 * π * (p.2 / R) * p.1 : ℝ) : ℂ) * Complex.I) else 0 := by
      ext ⟨ξ, lam⟩
      simp only [Function.uncurry_apply_pair, K,
        semigroupSymbol_apply_of_re_nonneg (hK_re ξ).ge]
      split_ifs
      · congr 1; push_cast; ring
      · rfl
    rw [heq]
    refine Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_snd.div_const R)).mul measurable_fst)).mul
        measurable_const)
  have hK_bdd : ∀ ξ lam : ℝ, ‖K ξ lam‖ ≤ 1 := fun ξ lam ↦ norm_semigroupSymbol_le_one _ lam
  have hrep : ∀ lam : ℝ, (semigroupSymbol (t : ℂ) * G) lam = ∫ ξ : ℝ, 𝓕 n ξ * K ξ lam := by
    intro lam
    simp only [BoundedBorelFunction.mul_apply,
      semigroupSymbol_apply_of_re_nonneg (show 0 ≤ (t : ℂ).re by simp [ht])]
    by_cases hlam : 0 ≤ lam
    · simp only [hlam, ↓reduceIte]
      have hLHS : Complex.exp (-(t : ℂ) * (lam : ℂ)) * G lam = n (lam / R) := by
        rw [← hmatch lam hlam]; congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hLHS]
      have hinv : 𝓕⁻ (𝓕 n) (lam / R) = n (lam / R) :=
        hn_int.fourierInv_fourier_eq hFn_int hn_cont.continuousAt
      rw [← hinv, Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [K, semigroupSymbol_apply_of_re_nonneg (hK_re ξ).ge, hlam, ↓reduceIte,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]; congr 2; push_cast; ring
    · simp [hlam, K]
  have hcomp_eq :
      semigroupOp E (t : ℂ) (E.integral G (kernelSliceLp μ P (1 / (2 * R)) y)) =
        E.integral (semigroupSymbol (t : ℂ) * G) (kernelSliceLp μ P (1 / (2 * R)) y) := by
    rw [semigroupOp_def, map_mul]
    rfl
  rw [scaledHeatKernel_def, hcomp_eq,
    inner_integral_eq_integral_of_rep E (semigroupSymbol (t : ℂ) * G) (𝓕 n) hFn_int K hK_meas
      hK_bdd hrep]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  rw [complexKernel_def]
  have hre_half : ((((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).re) / 2 =
      1 / (2 * R) := by simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, sub_self, Complex.sub_im, Complex.one_im, zero_sub]; field_simp [hR.ne']
  have him : ((((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).im) =
      -(2 * π * ξ) * R⁻¹ := by simp
  rw [kernelSliceLp_eq_realKernelLp hD hUG hs x (hK.measurable_left hs x),
    kernelSliceLp_eq_realKernelLp hD hUG hs y (hK.measurable_left hs y), ← semigroupOp_def]
  simp only [him]
  congr 1
  · congr 1; exact hre_half.symm
  · congr 2; exact hre_half.symm

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Exact time-integral difference formula
`M_0(x, y) - M_{r²}(x, y) = R · ∫ t in Ioc 0 (r^2), M'_t(x, y) dt` for `r : ℝ`, where
`M'_t` is the weighted kernel with linear factor `w(u) = u`. -/
theorem heatMultiplierKernel_zero_sub_eq_integral (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (P : ℝ → Y → Y → ℝ) {R : ℝ} (hR : 0 < R) (r : ℝ) (m : BoundedBorelFunction ℝ)
    (x y : Y) :
    heatMultiplierKernel E P R m 0 x y - heatMultiplierKernel E P R m (r ^ 2) x y =
      (R : ℂ) * ∫ t in Ioc (0 : ℝ) (r ^ 2),
        scaledHeatKernel E P R (weightedMultiplierSymbol R id continuous_id m) t x y := by
  let G1 := multiplierDampSymbol R 1 m
  let Gw := weightedMultiplierSymbol R id continuous_id m
  let F : BoundedBorelFunction ℝ := (semigroupSymbol 0 - semigroupSymbol ((r ^ 2 : ℝ) : ℂ)) * G1
  let K : ℝ → BoundedBorelFunction ℝ := fun t ↦ semigroupSymbol (t : ℂ) * Gw
  have hGw_norm : ∀ lam : ℝ, ‖Gw lam‖ ≤ 2 * Real.exp 2 * ‖m‖ := fun lam ↦ by
    simp only [Gw, weightedMultiplierSymbol_apply, id_eq]
    split_ifs with h
    · have hdiv_lo : (1 / 2 : ℝ) ≤ lam / R := (le_div_iff₀ h.1).mpr (by linarith [h.2.1])
      have hdiv_hi : lam / R ≤ 2 := (div_le_iff₀ h.1).mpr (by linarith [h.2.2])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by linarith)]
      have h1 : Real.exp (lam / R) ≤ Real.exp 2 := Real.exp_le_exp.mpr hdiv_hi
      have h2 : ‖m lam‖ ≤ ‖m‖ := m.norm_coe_le_norm lam
      calc Real.exp (lam / R) * (lam / R) * ‖m lam‖
          ≤ Real.exp 2 * 2 * ‖m‖ := by gcongr
        _ = 2 * Real.exp 2 * ‖m‖ := by ring
    · rw [norm_zero]; positivity
  set B : ℝ := max (2 * Real.exp 2 * ‖m‖) 1
  have hB : 0 < B := by positivity
  let K' : ℝ → BoundedBorelFunction ℝ := fun t ↦ ((B⁻¹ : ℝ) : ℂ) • K t
  have hK'_bdd : ∀ t lam, ‖K' t lam‖ ≤ 1 := fun t lam ↦ by
    simp only [K', K, BoundedBorelFunction.smul_apply, BoundedBorelFunction.mul_apply,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc B⁻¹ * (‖semigroupSymbol (t : ℂ) lam‖ * ‖Gw lam‖)
        ≤ B⁻¹ * (1 * B) := by
          gcongr
          · exact norm_semigroupSymbol_le_one _ lam
          · exact (hGw_norm lam).trans (le_max_left _ _)
      _ = 1 := by field_simp [hB.ne']
  have hK'_meas : Measurable (Function.uncurry fun t lam : ℝ ↦ K' t lam) := by
    have hsemi : Measurable (Function.uncurry fun t lam : ℝ ↦ semigroupSymbol (t : ℂ) lam) := by
      have heq : (Function.uncurry fun t lam : ℝ ↦ semigroupSymbol (t : ℂ) lam) =
          fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
            (if 0 ≤ p.2 then Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ)) else 0) else 0 := by
        ext ⟨t, lam⟩
        by_cases ht : 0 ≤ t
        · simp [ht, semigroupSymbol_apply_of_re_nonneg (show 0 ≤ (t : ℂ).re by simpa using ht)]
        · simp [ht, semigroupSymbol_of_re_lt_zero
            (show (t : ℂ).re < 0 by simpa using lt_of_not_ge ht)]
      rw [heq]
      refine Measurable.ite (measurableSet_Ici.preimage measurable_fst)
        (Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_ measurable_const)
        measurable_const
      exact Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
          (Complex.continuous_ofReal.measurable.comp measurable_snd))
    exact measurable_const.mul (hsemi.mul (Gw.measurable.comp measurable_snd))
  let φ : ℝ → ℂ := (Ioc (0 : ℝ) (r ^ 2)).indicator (fun _ ↦ ((R * B : ℝ) : ℂ))
  have hφ : Integrable φ volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hr2_re : (0 : ℝ) ≤ ((r ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact sq_nonneg r
  have hrep : ∀ lam : ℝ, F lam = ∫ t : ℝ, φ t * K' t lam := by
    intro lam
    have hint_eq : (∫ t : ℝ, φ t * K' t lam) =
        ((R : ℂ) * Gw lam) * ∫ t in Ioc (0 : ℝ) (r ^ 2), semigroupSymbol (t : ℂ) lam := by
      have hfun : (fun t : ℝ ↦ φ t * K' t lam) =
          (Ioc (0 : ℝ) (r ^ 2)).indicator
            (fun t : ℝ ↦ ((R : ℂ) * Gw lam) * semigroupSymbol (t : ℂ) lam) := by
        ext t; by_cases ht : t ∈ Ioc (0 : ℝ) (r ^ 2)
        · simp only [φ, K', K, ht, Set.indicator_of_mem, BoundedBorelFunction.smul_apply,
            BoundedBorelFunction.mul_apply]
          push_cast; field_simp [hB.ne']
        · simp [φ, ht]
      rw [hfun, integral_indicator measurableSet_Ioc, integral_const_mul]
    rw [hint_eq]
    simp only [F, G1, Gw, BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      multiplierDampSymbol_apply, weightedMultiplierSymbol_apply, id_eq,
      semigroupSymbol_apply_of_re_nonneg (show 0 ≤ (0 : ℂ).re by simp),
      semigroupSymbol_apply_of_re_nonneg hr2_re]
    by_cases hmem : 0 < R ∧ lam ∈ Icc (R / 2) (2 * R)
    · have hlam_pos : 0 < lam := by linarith [hmem.1, hmem.2.1]
      have hlam_nn : 0 ≤ lam := hlam_pos.le
      simp only [hmem, and_self, ↓reduceIte, hlam_nn, neg_zero, zero_mul, Complex.exp_zero]
      have hftc : (∫ t in Ioc (0 : ℝ) (r ^ 2), semigroupSymbol (t : ℂ) lam) =
          (1 - Complex.exp (-((r ^ 2 : ℝ) : ℂ) * (lam : ℂ))) / (lam : ℂ) := by
        have hcongr : EqOn (fun t : ℝ ↦ semigroupSymbol (t : ℂ) lam)
            (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (lam : ℂ))) (Ioc 0 (r ^ 2)) := fun t ht ↦ by
          dsimp only
          rw [semigroupSymbol_apply_of_re_nonneg (show 0 ≤ (t : ℂ).re by simp [ht.1.le])]
          simp only [hlam_nn, ↓reduceIte]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le (sq_nonneg r)]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) (r ^ 2),
            HasDerivAt (fun s : ℝ ↦ -Complex.exp (-(s : ℂ) * (lam : ℂ)) / (lam : ℂ))
              (Complex.exp (-(t : ℂ) * (lam : ℂ))) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * (lam : ℂ)) (-(lam : ℂ)) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const (lam : ℂ)
          have h2 := (h1.cexp.neg).div_const (lam : ℂ)
          convert h2 using 1
          have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
          field_simp [hlam_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
        simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
        field_simp [hlam_ne]; ring
      rw [hftc]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      push_cast; field_simp [hR_ne, hlam_ne]
    · simp only [hmem, ↓reduceIte, mul_zero, zero_mul]
  have hinner := inner_integral_eq_integral_of_rep E F φ hφ K' hK'_meas hK'_bdd hrep
    (kernelSliceLp μ P (1 / (2 * R)) x) (kernelSliceLp μ P (1 / (2 * R)) y)
  have hLHS : ⟪kernelSliceLp μ P (1 / (2 * R)) x,
      E.integral F (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ =
      heatMultiplierKernel E P R m 0 x y - heatMultiplierKernel E P R m (r ^ 2) x y := by
    simp only [F, map_mul, map_sub, mul_apply_eq_comp, sub_apply,
      inner_sub_right, heatMultiplierKernel_def, semigroupOp_def, Complex.ofReal_zero, G1]
  rw [← hLHS, hinner]
  have hfun : (fun t : ℝ ↦ φ t * ⟪kernelSliceLp μ P (1 / (2 * R)) x,
        E.integral (K' t) (kernelSliceLp μ P (1 / (2 * R)) y)⟫_ℂ) =
      (Ioc (0 : ℝ) (r ^ 2)).indicator
        (fun t : ℝ ↦ (R : ℂ) * scaledHeatKernel E P R Gw t x y) := by
    ext t; by_cases ht : t ∈ Ioc (0 : ℝ) (r ^ 2)
    · simp only [φ, K', K, ht, Set.indicator_of_mem, map_smul, map_mul,
        smul_apply, mul_apply_eq_comp, inner_smul_right, scaledHeatKernel_def, semigroupOp_def]
      push_cast; field_simp [hB.ne']
    · simp [φ, ht]
  rw [hfun, integral_indicator measurableSet_Ioc, integral_const_mul]

end MultiplierKernels

/-! ### 2. Scale-Invariant Plancherel Condition `(P_q)` and Sobolev Condition `(S_q)` -/

section PlancherelAndSobolev

section PlancherelDef

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Condition `(P_q)`: scale-invariant `L²` Plancherel kernel estimate for `2 ≤ q ≤ ∞` with
constant `C_P > 0`: for every `R > 0`, every bounded Borel `m` supported in `[R/2, 2R]`, and
every `y : Y`,
`∫⁻ x, ‖K_{m(A)}(x, y)‖ₑ² dμ(x) ≤ C_P · μ(B(y, R^{-1/2}))⁻¹ · ‖m(R ·)‖_{L^q(ℝ)}²`. -/
def HasScalePlancherelBound (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (μ : Measure Y)
    (P : ℝ → Y → Y → ℝ) (q : ℝ≥0∞) (C_P : ℝ) : Prop :=
  2 ≤ q ∧ 0 < C_P ∧
    ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      ∀ y : Y,
        ∫⁻ x, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
          ENNReal.ofReal (C_P * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2

/-- Definitional unfolding of `MeasureTheory.HasScalePlancherelBound`. -/
theorem hasScalePlancherelBound_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (μ : Measure Y)
    (P : ℝ → Y → Y → ℝ) (q : ℝ≥0∞) (C_P : ℝ) :
    HasScalePlancherelBound E μ P q C_P ↔
      2 ≤ q ∧ 0 < C_P ∧
        ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
          (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
          ∀ y : Y,
            ∫⁻ x, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
              ENNReal.ofReal (C_P * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
                (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2 :=
  Iff.rfl

/-- Equivalence characterization of `MeasureTheory.HasScalePlancherelBound`. -/
theorem hasScalePlancherelBound_iff {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {q : ℝ≥0∞} {C_P : ℝ} :
    HasScalePlancherelBound E μ P q C_P ↔
      2 ≤ q ∧ 0 < C_P ∧
        ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
          (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
          ∀ y : Y,
            ∫⁻ x, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
              ENNReal.ofReal (C_P * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
                (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2 :=
  Iff.rfl

end PlancherelDef

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Under `(D)`, `(UG)`, `IsSemigroupKernel`, and `(P_q)`, the spectral measure `E` is absolutely
continuous with respect to Lebesgue measure on `(0, ∞)`. -/
theorem HasScalePlancherelBound.proj_eq_zero_of_volume_eq_zero
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hP : HasScalePlancherelBound E μ P q C_P)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_pos : s ⊆ Ioi 0) (hvol : volume s = 0) :
    E.proj s hs = 0 := by
  have hpiece : ∀ k : ℤ,
      E.proj (s ∩ Icc ((2 : ℝ) ^ k / 2) (2 * (2 : ℝ) ^ k)) (hs.inter measurableSet_Icc) = 0 := by
    intro k
    set R : ℝ := (2 : ℝ) ^ k
    have hR : 0 < R := zpow_pos two_pos k
    have hsR : 0 < 1 / (2 * R) := by positivity
    let s' : Set ℝ := s ∩ Icc (R / 2) (2 * R)
    have hs' : MeasurableSet s' := hs.inter measurableSet_Icc
    let m : BoundedBorelFunction ℝ := BoundedBorelFunction.indicator s' hs' 1
    have hmsupp : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0 := fun lam hlam ↦ by
      simp [m, s', hlam]
    have hm_zero_ae : (fun lam : ℝ ↦ m (R * lam)) =ᵐ[volume] 0 := by
      have hpre : volume ((fun lam : ℝ ↦ R * lam) ⁻¹' s') = 0 := by
        have hsub : (fun lam : ℝ ↦ R * lam) ⁻¹' s' ⊆ (fun lam : ℝ ↦ R * lam) ⁻¹' s :=
          Set.preimage_mono Set.inter_subset_left
        refine measure_mono_null hsub ?_
        rw [Real.volume_preimage_mul_left hR.ne', hvol, mul_zero]
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun lam hlam ↦ ?_) hpre
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hlam
      by_contra hnot
      have hnot' : R * lam ∉ s' := hnot
      exact hlam (by simp [m, hnot'])
    have heLp0 : eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume = 0 := by
      rw [eLpNorm_congr_ae hm_zero_ae, eLpNorm_zero]
    have hker0 : ∀ y : Y, multiplierKernelLp E P R m y = 0 := fun y ↦ by
      have hle := hP.2.2 hR m hmsupp y
      rw [heLp0, zero_pow two_ne_zero, mul_zero] at hle
      have hzero : ∫⁻ x, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 ∂μ = 0 :=
        le_antisymm hle bot_le
      have hae0 : ∀ᵐ x ∂μ, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 = 0 :=
        (lintegral_eq_zero_iff ((Lp.stronglyMeasurable _).eNorm.pow_const 2)).mp hzero
      ext1
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
      rw [hx2, Pi.zero_apply]
      have : ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ = 0 := by
        by_contra hne
        exact pow_ne_zero 2 hne hx1
      exact eNorm_eq_zero.mp this
    have hsR_re : (0 : ℝ) ≤ ((1 / (2 * R) : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; exact hsR.le
    have hsym : semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) * multiplierDampSymbol R 1 m *
        semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) = m := by
      ext lam
      simp only [BoundedBorelFunction.mul_apply, multiplierDampSymbol_apply,
        semigroupSymbol_apply_of_re_nonneg hsR_re]
      by_cases hmem : lam ∈ Icc (R / 2) (2 * R)
      · have hlam : 0 ≤ lam := by linarith [hR, hmem.1]
        simp only [hR, hmem, hlam, and_self, ↓reduceIte]
        have heq : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
            (((Real.exp (1 * lam / R) : ℝ) : ℂ) * m lam) *
            Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) =
            (Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
              Complex.exp (((1 * lam / R : ℝ) : ℂ)) *
              Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ))) * m lam := by
          rw [Complex.ofReal_exp]; ring
        rw [heq, ← Complex.exp_add, ← Complex.exp_add]
        have hzero_exp : -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) + ((1 * lam / R : ℝ) : ℂ) +
            -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) = 0 := by
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          push_cast; field_simp [hRne]; ring
        rw [hzero_exp, Complex.exp_zero, one_mul]
      · simp [hmem, m, s']
    have hop0 : E.integral m = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have hinner0 : ∀ v : Lp ℂ 2 μ, ⟪v, E.integral m f⟫_ℂ = 0 := fun v ↦ by
        let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
          (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)).comp (E.integral (multiplierDampSymbol R 1 m))
        have hrepr : ∀ y : Y, ⟪kernelSliceLp μ P (1 / (2 * R)) y, A.adjoint v⟫_ℂ = 0 := fun y ↦ by
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪multiplierKernelLp E P R m y, v⟫_ℂ = 0
          rw [hker0 y, inner_zero_left]
        have hP_adj : semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (A.adjoint v) = 0 := by
          ext1
          filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR (A.adjoint v),
            Lp.coeFn_zero ℂ 2 μ] with y hy1 hy2
          rw [hy1, hy2, Pi.zero_apply]
          have hsym_int : (∫ w, (P (1 / (2 * R)) y w : ℂ) * (A.adjoint v : Y → ℂ) w ∂μ) =
              ⟪kernelSliceLp μ P (1 / (2 * R)) y, A.adjoint v⟫_ℂ := by
            rw [inner_kernelSliceLp hD hUG hsR y (hK.measurable_left hsR y)]
            exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hsR y w])
          rw [hsym_int, hrepr y]
        have hsym_op : E.integral m = A.comp (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)) := by
          have h1 := congrArg E.integral hsym.symm
          rw [map_mul, map_mul] at h1
          exact h1
        calc ⟪v, E.integral m f⟫_ℂ
            = ⟪v, A (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f)⟫_ℂ := by rw [hsym_op]; rfl
          _ = ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (A.adjoint v), f⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, inner_semigroupOp_left]
              simp only [Complex.conj_ofReal]
          _ = 0 := by rw [hP_adj, inner_zero_left]
      have hself := hinner0 (E.integral m f)
      rw [inner_self_eq_zero] at hself
      exact hself
    simpa [m, E.integral_indicator hs'] using hop0
  have hcover : s = ⋃ k : ℤ, s ∩ Icc ((2 : ℝ) ^ k / 2) (2 * (2 : ℝ) ^ k) := by
    ext x; constructor
    · intro hx
      have hx_pos : 0 < x := hs_pos hx
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      set k : ℤ := ⌊Real.log x / Real.log 2⌋
      refine Set.mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
      · have hk_le : (k : ℝ) * Real.log 2 ≤ Real.log x :=
          (le_div_iff₀ hlog2).mp (Int.floor_le _)
        have hle : (2 : ℝ) ^ k ≤ x := by
          calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
            _ = Real.exp (Real.log 2 * (k : ℝ)) := Real.rpow_def_of_pos two_pos _
            _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
            _ = x := Real.exp_log hx_pos
        linarith
      · have hk_lt : Real.log x < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
        have hlt : x < 2 * (2 : ℝ) ^ k := by
          calc x = Real.exp (Real.log x) := (Real.exp_log hx_pos).symm
            _ < Real.exp (Real.log 2 * ((k : ℝ) + 1)) := Real.exp_lt_exp.mpr (by linarith)
            _ = (2 : ℝ) ^ ((k : ℝ) + 1) := (Real.rpow_def_of_pos two_pos _).symm
            _ = (2 : ℝ) ^ (k : ℝ) * 2 := by rw [Real.rpow_add two_pos, Real.rpow_one]
            _ = 2 * (2 : ℝ) ^ k := by rw [Real.rpow_intCast, mul_comm]
        exact hlt.le
    · intro hx; obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx; exact hxk.1
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hnorm : ‖E.proj s hs f‖ ^ 2 = 0 := by
    have hdiag_zero : (E.diag f) s = 0 := by
      rw [hcover]
      refine measure_iUnion_null fun k ↦ ?_
      have hpk := hpiece k
      have : ((E.diag f) (s ∩ Icc ((2 : ℝ) ^ k / 2) (2 * (2 : ℝ) ^ k))).toReal = 0 := by
        rw [← E.norm_sq_proj_apply _ (hs.inter measurableSet_Icc) f, hpk]; simp
      exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right
        (measure_ne_top (E.diag f) _)
    rw [E.norm_sq_proj_apply s hs f, hdiag_zero, ENNReal.toReal_zero]
  simpa using hnorm

/-- `L²` maximal kernel bound: combining `(P_q)` with the `L²` boundedness of the
heat maximal operator `heatMaximalOp`. -/
theorem HasScalePlancherelBound.lintegral_sq_iSup_enorm_heatMultiplierKernel_le
    [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) :
    ∃ C_M > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      ∀ y : Y,
        ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) ^ 2 ∂μ ≤
          ENNReal.ofReal (C_M * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2 := by
  obtain ⟨C_h, hCh, hheat⟩ := hUG.lintegral_rpow_heatMaximalOp_le hD (p := 2) (by norm_num)
  refine ⟨C_h * C_P, mul_pos hCh hP.2.1, fun {R} hR m hm y ↦ ?_⟩
  have heq : ∀ x : Y, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) =
      heatMaximalOp μ P (multiplierKernelLp E P R m y : Y → ℂ) x := fun x ↦
    iSup_enorm_scaledHeatKernel_eq_heatMaximalOp hD hUG hK hCK hR (multiplierDampSymbol R 1 m) x y
  simp_rw [heq]
  have h1 := hheat (f := (multiplierKernelLp E P R m y : Y → ℂ))
    (Lp.aestronglyMeasurable _).aemeasurable
  simp only [ENNReal.rpow_two] at h1
  calc ∫⁻ x, (heatMaximalOp μ P (multiplierKernelLp E P R m y : Y → ℂ) x) ^ 2 ∂μ
      ≤ ENNReal.ofReal C_h * ∫⁻ x, ‖(multiplierKernelLp E P R m y : Y → ℂ) x‖ₑ ^ 2 ∂μ := h1
    _ ≤ ENNReal.ofReal C_h * (ENNReal.ofReal (C_P * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2) :=
        mul_le_mul_right (hP.2.2 hR m hm y) _
    _ = ENNReal.ofReal (C_h * C_P * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (fun lam : ℝ ↦ m (R * lam)) q volume) ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCh.le, mul_assoc C_h C_P]

/-- Scale-invariant Bessel-potential Sobolev norm
`M_{q, β}(m) = ⨆ t > 0, ‖η(·) m(t ·)‖_{W^{q, β}(ℝ)}`. -/
def scaleSobolevNorm (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), besselPotentialNorm q β (fun x : ℝ ↦ (η x : ℂ) * m (t.1 * x))

/-- Definitional unfolding of `MeasureTheory.scaleSobolevNorm`. -/
theorem scaleSobolevNorm_def (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ) :
    scaleSobolevNorm η q β m =
      ⨆ t : Ioi (0 : ℝ), besselPotentialNorm q β (fun x : ℝ ↦ (η x : ℂ) * m (t.1 * x)) :=
  rfl

/-- **Scale-invariant Sobolev condition `(S_q)`**: `M_{q, β}(m) < ⊤` with `1 ≤ q`. -/
def HasScaleSobolevBound (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ) : Prop :=
  1 ≤ q ∧ scaleSobolevNorm η q β m < ⊤

/-- Definitional unfolding of `MeasureTheory.HasScaleSobolevBound`. -/
theorem hasScaleSobolevBound_def (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ) :
    HasScaleSobolevBound η q β m ↔ 1 ≤ q ∧ scaleSobolevNorm η q β m < ⊤ :=
  Iff.rfl

/-- Equivalence characterization of `MeasureTheory.HasScaleSobolevBound`. -/
theorem hasScaleSobolevBound_iff {η : ℝ → ℝ} {q : ℝ≥0∞} {β : ℝ} {m : ℝ → ℂ} :
    HasScaleSobolevBound η q β m ↔ 1 ≤ q ∧ scaleSobolevNorm η q β m < ⊤ :=
  Iff.rfl

theorem besselPotentialNorm_le_scaleSobolevNorm (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ)
    {t : ℝ} (ht : 0 < t) :
    besselPotentialNorm q β (fun x : ℝ ↦ (η x : ℂ) * m (t * x)) ≤ scaleSobolevNorm η q β m :=
  le_iSup (fun s : Ioi (0 : ℝ) ↦ besselPotentialNorm q β (fun x ↦ (η x : ℂ) * m (s.1 * x)))
    ⟨t, ht⟩

@[simp]
theorem scaleSobolevNorm_conj (η : ℝ → ℝ) (q : ℝ≥0∞) (β : ℝ) (m : ℝ → ℂ) :
    scaleSobolevNorm η q β (fun x : ℝ ↦ conj (m x)) = scaleSobolevNorm η q β m := by
  simp only [scaleSobolevNorm_def]
  refine iSup_congr fun t ↦ ?_
  have heq : (fun x : ℝ ↦ (η x : ℂ) * conj (m (t.1 * x))) =
      fun x : ℝ ↦ conj ((η x : ℂ) * m (t.1 * x)) := funext fun x ↦ by simp
  rw [heq, besselPotentialNorm_conj]

@[simp]
theorem scaleSobolevNorm_zero (η : ℝ → ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) :
    scaleSobolevNorm η q β 0 = 0 := by
  simp only [scaleSobolevNorm_def, Pi.zero_apply, mul_zero]
  refine le_antisymm (iSup_le fun _ ↦ ?_) bot_le
  exact le_of_eq (besselPotentialNorm_fun_zero hq β)

theorem scaleSobolevNorm_const_mul (η : ℝ → ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (c : ℂ)
    (m : ℝ → ℂ) :
    scaleSobolevNorm η q β (fun x ↦ c * m x) = ‖c‖ₑ * scaleSobolevNorm η q β m := by
  simp only [scaleSobolevNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  have heq : (fun x : ℝ ↦ (η x : ℂ) * (c * m (t.1 * x))) =
      c • (fun x : ℝ ↦ (η x : ℂ) * m (t.1 * x)) := funext fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, besselPotentialNorm_smul hq]

/-- Positive `[Nontrivial]` witness for `HasScalePlancherelBound`: the Dirac spectral measure
at `0` on `L²(ℝ, volume)` satisfies `(P_2)` with `C_P = 1`. -/
theorem hasScalePlancherelBound_dirac_zero_real :
    HasScalePlancherelBound (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 0)
      volume realGaussianKernel 2 1 := by
  refine ⟨le_rfl, zero_lt_one, fun {R} hR m _ y ↦ ?_⟩
  have hsym0 : multiplierDampSymbol R 1 m 0 = 0 := by
    simp only [multiplierDampSymbol_apply, mem_Icc, ite_eq_right_iff]
    intro h; linarith [h.1, h.2.1]
  have hker0 : multiplierKernelLp (μ := (volume : Measure ℝ))
      (diracProjValMeasure 0) realGaussianKernel R m y = 0 := by
    rw [multiplierKernelLp_def]
    have hI : (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 0).integral
        (multiplierDampSymbol R 1 m) = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have hsq : ‖(diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 0).integral
          (multiplierDampSymbol R 1 m) f‖ ^ 2 = 0 := by
        rw [ProjValMeasure.norm_sq_integral_apply]
        have hdiag_supp : ∀ᵐ lam ∂((diracProjValMeasure
            (H := Lp ℂ 2 (volume : Measure ℝ)) 0).diag f), lam = 0 := by
          rw [ae_iff]
          have h0 : ((diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 0).diag f)
              {lam : ℝ | ¬lam = 0} =
              (ENNReal.ofReal (‖f‖ ^ 2) • Measure.dirac (0 : ℝ)) {lam : ℝ | ¬lam = 0} := rfl
          rw [h0]
          simp
        refine integral_eq_zero_of_ae (hdiag_supp.mono fun lam hlam ↦ ?_)
        simp [hlam, hsym0]
      simpa using hsq
    simp [hI]
  rw [hker0]
  have hae0 : ∀ᵐ x ∂(volume : Measure ℝ),
      ‖((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ₑ ^ 2 = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    simp only [hx, Pi.zero_apply, eNorm_zero, zero_pow two_ne_zero]
  rw [(lintegral_eq_zero_iff' ((Lp.stronglyMeasurable _).eNorm.pow_const 2).aemeasurable).mpr hae0]
  exact bot_le

/-- Negative `[Nontrivial]` witness for `HasScalePlancherelBound`: a Dirac spectral atom at `1`
on `L²(ℝ, volume)` fails `(P_q)` for every `q` and every `C_P`. -/
theorem not_hasScalePlancherelBound_dirac_one_real (q : ℝ≥0∞) (C_P : ℝ) :
    ¬ HasScalePlancherelBound (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1)
      volume realGaussianKernel q C_P := by
  intro hP
  have hvol0 : volume ({1} : Set ℝ) = 0 := Real.volume_singleton
  let m : BoundedBorelFunction ℝ := BoundedBorelFunction.indicator {1} (measurableSet_singleton 1) 1
  have hmsupp : ∀ lam : ℝ, lam ∉ Icc ((1 : ℝ) / 2) (2 * 1) → m lam = 0 := fun lam hlam ↦ by
    have hne : lam ≠ 1 := fun h ↦ hlam (by subst h; constructor <;> norm_num)
    simp [m, hne]
  have hm0 : eLpNorm (fun lam : ℝ ↦ m (1 * lam)) q volume = 0 := by
    have hae : (fun lam : ℝ ↦ m (1 * lam)) =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun lam hlam ↦ ?_) hvol0
      by_contra hne
      exact hlam (by simp [m, hne])
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  have hle := hP.2.2 zero_lt_one m hmsupp 0
  rw [hm0, zero_pow two_ne_zero, mul_zero] at hle
  have hker0 : multiplierKernelLp (μ := (volume : Measure ℝ))
      (diracProjValMeasure 1) realGaussianKernel 1 m 0 = 0 := by
    have hae0 : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖(multiplierKernelLp (μ := (volume : Measure ℝ))
          (diracProjValMeasure 1) realGaussianKernel 1 m 0 : ℝ → ℂ) x‖ₑ ^ 2 = 0 :=
      (lintegral_eq_zero_iff ((Lp.stronglyMeasurable _).eNorm.pow_const 2)).mp
        (le_antisymm hle bot_le)
    ext1
    filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx1 hx2
    rw [hx2, Pi.zero_apply]
    exact eNorm_eq_zero.mp (by by_contra hne; exact pow_ne_zero 2 hne hx1)
  have heval_dirac : ∀ (g : BoundedBorelFunction ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)),
      (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1).integral g v = g 1 • v := by
    intro g v
    have hsq : ‖(diracProjValMeasure 1).integral
        (g - g 1 • (1 : BoundedBorelFunction ℝ)) v‖ ^ 2 = 0 := by
      rw [ProjValMeasure.norm_sq_integral_apply]
      have hae1 : ∀ᵐ lam ∂((diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1).diag v),
          lam = 1 := by
        rw [ae_iff]
        have h0 : ((diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1).diag v)
            {lam : ℝ | ¬lam = 1} =
            (ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (1 : ℝ)) {lam : ℝ | ¬lam = 1} := rfl
        rw [h0]
        simp
      refine integral_eq_zero_of_ae (hae1.mono fun lam hlam ↦ by simp [hlam])
    have hzero : (diracProjValMeasure 1).integral
        (g - g 1 • (1 : BoundedBorelFunction ℝ)) v = 0 := by
      simpa using hsq
    have hone : (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1).integral 1 = 1 :=
      map_one _
    rw [map_sub, map_smul, hone, sub_apply, sub_eq_zero] at hzero
    exact hzero
  have hker_eq : multiplierKernelLp (μ := (volume : Measure ℝ))
      (diracProjValMeasure 1) realGaussianKernel 1 m 0 =
      (Complex.exp (-(1 / 2 : ℂ)) * ((Real.exp 1 : ℝ) : ℂ)) •
        kernelSliceLp (volume : Measure ℝ) realGaussianKernel (1 / 2) 0 := by
    rw [multiplierKernelLp_def, semigroupOp_def, heval_dirac, heval_dirac, smul_smul]
    congr 1
    · simp only [semigroupSymbol_apply_of_re_nonneg
          (by norm_num : (0 : ℝ) ≤ ((1 / (2 * 1) : ℝ) : ℂ).re),
        zero_le_one, ↓reduceIte, multiplierDampSymbol_apply, zero_lt_one, mem_Icc, true_and]
      have h1mem : (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 2 * 1 := by norm_num
      simp only [h1mem, m, BoundedBorelFunction.indicator_apply, mul_one, div_one]
      norm_num
    · norm_num
  rw [hker_eq] at hker0
  have hcoeff_ne : Complex.exp (-(1 / 2 : ℂ)) * ((Real.exp 1 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne')
  have hslice0 : kernelSliceLp (volume : Measure ℝ) realGaussianKernel (1 / 2) 0 = 0 :=
    (smul_eq_zero.mp hker0).resolve_left hcoeff_ne
  have hUG_r : HasUpperGaussianBound (volume : Measure ℝ) realGaussianKernel (Real.sqrt π)⁻¹ 4 :=
    hasUpperGaussianBound_realGaussianKernel
  have hD_r : IsPolyDoublingMeasure (volume : Measure ℝ) 1 1 :=
    isPolyDoublingMeasure_volume_real
  have hmeas_r : Measurable (fun x : ℝ ↦ realGaussianKernel (1 / 2) x 0) := by
    simp_rw [realGaussianKernel_def]; fun_prop
  have hae_r := kernelSliceLp_coe_ae hD_r hUG_r (by norm_num : (0 : ℝ) < 1 / 2) 0 hmeas_r
  rw [hslice0] at hae_r
  have hae_pos : ∀ᵐ x ∂(volume : Measure ℝ), (realGaussianKernel (1 / 2) x 0 : ℂ) = 0 := by
    filter_upwards [hae_r, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
    exact h1.symm.trans h2
  have hne : ∀ x : ℝ, (realGaussianKernel (1 / 2) x 0 : ℂ) ≠ 0 := fun x ↦ by
    rw [Complex.ofReal_ne_zero, realGaussianKernel_def]
    positivity
  have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False := hae_pos.mono fun x hx ↦ hne x hx
  simp [ae_iff] at hfalse

/-- Positive `[Nontrivial]` witness for `HasScaleSobolevBound`: constant `m = 1` satisfies `(S_2)`
for `dyadicPartitionCutoff`. -/
theorem hasScaleSobolevBound_const_one (β : ℝ) :
    HasScaleSobolevBound dyadicPartitionCutoff 2 β (fun _ ↦ (1 : ℂ)) := by
  refine ⟨by norm_num, ?_⟩
  simp only [scaleSobolevNorm_def, mul_one]
  refine (iSup_le fun _ ↦ le_rfl).trans_lt ?_
  have hsch : ContDiff ℝ ∞ (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp dyadicPartitionCutoff_contDiff
  have hcs : HasCompactSupport (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ)) :=
    dyadicPartitionCutoff_hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hsch
  have hφ : (φ : ℝ → ℂ) = fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) := rfl
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [← hφ, besselPotentialNorm_schwartzMap_eq]
  exact eNorm_lt_top

/-- Negative `[Nontrivial]` witness for `HasScaleSobolevBound`: the unbounded multiplier
`m(λ) = λ` fails `(S_2)` for `dyadicPartitionCutoff` and every `β > 0`. -/
theorem not_hasScaleSobolevBound_id {β : ℝ} (hβ : 0 < β) :
    ¬ HasScaleSobolevBound dyadicPartitionCutoff 2 β (fun x : ℝ ↦ (x : ℂ)) := by
  intro hS
  obtain ⟨C, hC, hemb⟩ := exists_eLpNorm_le_besselPotentialNorm (q := 2) (by norm_num) hβ
  have hpos_eLp : 0 < eLpNorm (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) 2 volume := by
    by_contra h0
    have heq0 : eLpNorm (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) 2 volume = 0 :=
      le_antisymm (not_lt.mp h0) bot_le
    have hcont : Continuous (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) :=
      (Complex.continuous_ofReal.comp dyadicPartitionCutoff_contDiff.continuous).mul
        Complex.continuous_ofReal
    have hae0 : (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp heq0
    have hev : ∀ x : ℝ, (dyadicPartitionCutoff x : ℂ) * (x : ℂ) = 0 :=
      fun x ↦ congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae0) x
    have h54 := hev (5 / 4)
    have hne : ((dyadicPartitionCutoff (5 / 4) : ℂ) * ((5 / 4 : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr dyadicPartitionCutoff_pos_witness.ne')
        (Complex.ofReal_ne_zero.mpr (by norm_num))
    exact hne h54
  have hfin : eLpNorm (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) 2 volume < ⊤ := by
    have hcont : Continuous (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) :=
      (Complex.continuous_ofReal.comp dyadicPartitionCutoff_contDiff.continuous).mul
        Complex.continuous_ofReal
    have hcs : HasCompactSupport (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) :=
      (dyadicPartitionCutoff_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    exact (hcont.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume)).eLpNorm_lt_top
  set M := scaleSobolevNorm dyadicPartitionCutoff 2 β (fun x : ℝ ↦ (x : ℂ))
  have hMfin : M < ⊤ := hS.2
  have hbound : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * eLpNorm (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) 2 volume ≤
        ENNReal.ofReal C * M := fun t ht ↦ by
    have hfun : (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * ((t * x : ℝ) : ℂ)) =
        (t : ℂ) • (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) := funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hcont_t : Continuous (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * ((t * x : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp dyadicPartitionCutoff_contDiff.continuous).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    have hint : Integrable (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * ((t * x : ℝ) : ℂ)) volume :=
      hcont_t.integrable_of_hasCompactSupport
        ((dyadicPartitionCutoff_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
    have h1 := hemb _ hint
    rw [hfun, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, ← hfun] at h1
    exact h1.trans (mul_le_mul_right
      (besselPotentialNorm_le_scaleSobolevNorm dyadicPartitionCutoff 2 β _ ht) _)
  set a := (eLpNorm (fun x : ℝ ↦ (dyadicPartitionCutoff x : ℂ) * (x : ℂ)) 2 volume).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hpos_eLp.ne' hfin.ne
  have hreal : ∀ t : ℝ, 0 < t → t * a ≤ C * M.toReal := fun t ht ↦ by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin.ne) (hbound t ht)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC.le] at h1
    exact h1
  have hcontra := hreal ((C * M.toReal + 1) / a) (div_pos (by positivity) ha_pos)
  rw [div_mul_cancel₀ _ ha_pos.ne'] at hcontra
  linarith

end PlancherelAndSobolev

end MeasureTheory
