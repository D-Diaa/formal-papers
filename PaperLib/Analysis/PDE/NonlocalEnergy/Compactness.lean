module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Basic
public import PaperLib.Analysis.PDE.NonlocalEnergy.PoincareDecay
public import Mathlib.MeasureTheory.Function.UnifTight

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Whole-Space Nonlocal Energy `L²`-Compactness (Jarohs--Weth)

This module proves the whole-space nonlocal energy `L²`-compactness theorem of Jarohs and Weth
for interaction kernels `j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞` that are non-integrable near the
origin (`IsNonIntegrableKernel j`). No symmetry or pointwise fractional lower bound on `j` is
required for the general compactness criterion.

The proof constructs truncated unit-ball kernels `j_k(z) = 1_{B(0, 1)}(z) min(j(z), k)` with
total mass `α_k = ∫⁻ z, j_k z` diverging to `∞` by monotone convergence, normalizes them to
`L¹`-probability densities `η_k = α_k⁻¹ j_k`, and bounds the `L²` translation increments of
`f ∈ L²(ℝⁿ; F)` via convolution `T_k f(x) = ∫ z, η_k(z) • f(x - z)`:
- Jensen's inequality on the probability measure `η_k(z) dz` together with Tonelli's theorem gives
  `‖f - T_k f‖_{L²} ≤ (α_k⁻¹ * nonlocalEnergy univ j f) ^ (1 / 2)`.
- Young's `L¹ * L² → L²` convolution bound applied to the shifted density `η_k(· + h) - η_k` gives
  `‖(T_k f)(· + h) - T_k f‖_{L²} ≤ (∫⁻ z, ‖η_k (z + h) - η_k z‖ₑ) * ‖f‖_{L²}`.
- Combining both estimates with `L¹`-continuity of translations yields uniform `L²`-translation
  equicontinuity for any family with uniformly bounded `L²` norm and nonlocal energy, and hence
  relative compactness via the Fréchet--Kolmogorov criterion.

## Main declarations

- `PaperLib.NonlocalEnergy.truncatedKernel`, `PaperLib.NonlocalEnergy.truncatedKernel_def`,
  `PaperLib.NonlocalEnergy.truncatedKernel_zero`,
  `PaperLib.NonlocalEnergy.truncatedKernel_zero_kernel`,
  `PaperLib.NonlocalEnergy.truncatedKernel_le`,
  `PaperLib.NonlocalEnergy.truncatedKernel_le_natCast`,
  `PaperLib.NonlocalEnergy.truncatedKernel_lt_top`,
  `PaperLib.NonlocalEnergy.truncatedKernel_mono`,
  `PaperLib.NonlocalEnergy.aemeasurable_truncatedKernel`: truncated unit-ball kernels.
- `PaperLib.NonlocalEnergy.truncatedKernelMass`,
  `PaperLib.NonlocalEnergy.truncatedKernelMass_def`,
  `PaperLib.NonlocalEnergy.truncatedKernelMass_zero`,
  `PaperLib.NonlocalEnergy.truncatedKernelMass_zero_kernel`,
  `PaperLib.NonlocalEnergy.truncatedKernelMass_lt_top`,
  `PaperLib.NonlocalEnergy.truncatedKernelMass_mono`,
  `PaperLib.NonlocalEnergy.iSup_truncatedKernelMass`,
  `PaperLib.NonlocalEnergy.iSup_truncatedKernelMass_eq_top`,
  `PaperLib.NonlocalEnergy.exists_truncatedKernelMass_gt`: total mass and divergence as `k → ∞`.
- `PaperLib.NonlocalEnergy.normalizedTruncatedKernel`,
  `PaperLib.NonlocalEnergy.normalizedTruncatedKernel_def`,
  `PaperLib.NonlocalEnergy.normalizedTruncatedKernel_zero`,
  `PaperLib.NonlocalEnergy.normalizedTruncatedKernel_zero_kernel`,
  `PaperLib.NonlocalEnergy.normalizedTruncatedKernel_nonneg`,
  `PaperLib.NonlocalEnergy.integrable_normalizedTruncatedKernel`,
  `PaperLib.NonlocalEnergy.integral_normalizedTruncatedKernel`,
  `PaperLib.NonlocalEnergy.ofReal_normalizedTruncatedKernel_le`: normalized `L¹` mollifier kernels.
- `PaperLib.NonlocalEnergy.eLpNorm_sub_convolution_le`,
  `PaperLib.NonlocalEnergy.eLpNorm_convolution_translate_sub_le`,
  `PaperLib.NonlocalEnergy.eLpNorm_comp_add_sub_le_of_normalizedTruncatedKernel`: mollification
  approximation, Young translation bound, and combined translation estimate.
- `PaperLib.NonlocalEnergy.unifEquicontinuous_translate_of_nonlocalEnergy`: uniform
  `L²`-translation equicontinuity under uniform `L²` and nonlocal-energy bounds.
- `PaperLib.NonlocalEnergy.isCompact_closure_of_nonlocalEnergy_unifTight`,
  `PaperLib.NonlocalEnergy.isCompact_closure_of_nonlocalEnergy_bounded_support`,
  `PaperLib.NonlocalEnergy.exists_subseq_tendsto_L2_and_ae_of_nonlocalEnergy_bounded_support`:
  relative compactness and extraction of `L²`- and a.e.-convergent subsequences.
- `PaperLib.NonlocalEnergy.measurable_fractionalKernel`,
  `PaperLib.NonlocalEnergy.isCompact_closure_of_fractionalKernel_bounded_support`,
  `PaperLib.NonlocalEnergy.exists_nontrivial_compact_family_fractionalKernel`: fractional Sobolev
  compactness specialization and non-degenerate finite-energy witness.

## References

- S. Jarohs and T. Weth, *Local compactness and nonvanishing for weakly singular nonlocal
  quadratic forms*, Nonlinear Anal. 193 (2020), 111431.
-/

public section

noncomputable section

namespace PaperLib.NonlocalEnergy

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal Topology

/-! ### Truncated Kernels and Normalized Mollifiers -/

section TruncatedKernels

variable {n : ℕ}

/-- Truncated unit-ball kernel `z ↦ 1_{B(0, 1)}(z) * min (j z) k` in `ℝ≥0∞`. -/
def truncatedKernel (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator fun z ↦ min (j z) (k : ℝ≥0∞)

/-- Definitional unfolding of `truncatedKernel`. -/
theorem truncatedKernel_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel j k z =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
        (fun w ↦ min (j w) (k : ℝ≥0∞)) z := by
  rfl

/-- At truncation level `0`, `truncatedKernel j 0` vanishes identically. -/
@[simp]
theorem truncatedKernel_zero (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel j 0 z = 0 := by
  simp [truncatedKernel_def]

/-- Truncating the zero kernel yields the zero function. -/
@[simp]
theorem truncatedKernel_zero_kernel (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) k z = 0 := by
  simp [truncatedKernel_def]

/-- Pointwise domination of `truncatedKernel j k` by `j`. -/
theorem truncatedKernel_le (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel j k z ≤ j z := by
  rw [truncatedKernel_def]
  by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [Set.indicator_of_mem hz]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem hz]
    exact zero_le

/-- Uniform upper bound `truncatedKernel j k z ≤ k`. -/
theorem truncatedKernel_le_natCast (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel j k z ≤ k := by
  rw [truncatedKernel_def]
  by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [Set.indicator_of_mem hz]
    exact min_le_right _ _
  · rw [Set.indicator_of_notMem hz]
    exact zero_le

/-- Pointwise finiteness of `truncatedKernel j k`. -/
theorem truncatedKernel_lt_top (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    truncatedKernel j k z < ⊤ :=
  (truncatedKernel_le_natCast j k z).trans_lt (ENNReal.natCast_lt_top k)

/-- Monotonicity of `truncatedKernel j` in the truncation level `k`. -/
theorem truncatedKernel_mono (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Monotone (truncatedKernel j) := by
  intro k₁ k₂ hk z
  rw [truncatedKernel_def, truncatedKernel_def]
  by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact min_le_min le_rfl (Nat.cast_le.mpr hk)
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- Almost-everywhere measurability of `truncatedKernel j k` when `j` is a.e. measurable. -/
theorem aemeasurable_truncatedKernel {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (k : ℕ) :
    AEMeasurable (truncatedKernel j k) volume := by
  have heq : truncatedKernel j k =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator fun z ↦ min (j z) (k : ℝ≥0∞) :=
    funext fun z ↦ truncatedKernel_def j k z
  rw [heq]
  exact (hj.inf aemeasurable_const).indicator measurableSet_ball

/-- Total mass `α_k = ∫⁻ z, truncatedKernel j k z` of the `k`-th truncated unit-ball kernel. -/
def truncatedKernelMass (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, truncatedKernel j k z ∂volume

/-- Definitional unfolding of `truncatedKernelMass`. -/
theorem truncatedKernelMass_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ) :
    truncatedKernelMass j k = ∫⁻ z, truncatedKernel j k z ∂volume := by
  rfl

/-- At truncation level `0`, `truncatedKernelMass j 0` vanishes. -/
@[simp]
theorem truncatedKernelMass_zero (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    truncatedKernelMass j 0 = 0 := by
  simp [truncatedKernelMass_def]

/-- The truncated mass of the zero kernel vanishes at every truncation level. -/
@[simp]
theorem truncatedKernelMass_zero_kernel (k : ℕ) :
    truncatedKernelMass (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) k = 0 := by
  simp [truncatedKernelMass_def]

/-- Finiteness of `truncatedKernelMass j k` for every kernel `j` and truncation level `k`. -/
theorem truncatedKernelMass_lt_top (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ) :
    truncatedKernelMass j k < ⊤ := by
  rw [truncatedKernelMass_def]
  have hle : ∀ z, truncatedKernel j k z ≤
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ (k : ℝ≥0∞)) z := by
    intro z
    rw [truncatedKernel_def]
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      exact min_le_right _ _
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) measure_ball_lt_top

/-- Monotonicity of `truncatedKernelMass j` in the truncation level `k`. -/
theorem truncatedKernelMass_mono (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Monotone (truncatedKernelMass j) :=
  fun _ _ hk ↦ lintegral_mono (truncatedKernel_mono j hk)

/-- Monotone convergence of `truncatedKernelMass j k` to the unit-ball integral of `j`. -/
theorem iSup_truncatedKernelMass {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) :
    ⨆ k : ℕ, truncatedKernelMass j k =
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, j z ∂volume := by
  have hsup_pt : ∀ z, (⨆ k : ℕ, truncatedKernel j k z) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator j z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [Set.indicator_of_mem hz]
      refine le_antisymm (iSup_le fun k ↦ truncatedKernel_le j k z) ?_
      by_cases hjz : j z = ⊤
      · rw [hjz]
        have heq : (fun k : ℕ ↦ truncatedKernel j k z) = fun k : ℕ ↦ (k : ℝ≥0∞) := by
          ext1 k
          rw [truncatedKernel_def, Set.indicator_of_mem hz, hjz, min_eq_right le_top]
        rw [heq, ENNReal.iSup_natCast]
      · let k : ℕ := Nat.ceil (j z).toReal
        have hjk : j z ≤ k := by
          rw [← ENNReal.ofReal_toReal hjz, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.le_ceil (j z).toReal)
        have hEq : truncatedKernel j k z = j z := by
          rw [truncatedKernel_def, Set.indicator_of_mem hz, min_eq_left hjk]
        rw [← hEq]
        exact le_iSup (fun m ↦ truncatedKernel j m z) k
    · simp [truncatedKernel_def, hz]
  calc
    ⨆ k : ℕ, truncatedKernelMass j k
        = ∫⁻ z, ⨆ k : ℕ, truncatedKernel j k z ∂volume :=
          (lintegral_iSup' (aemeasurable_truncatedKernel hj)
            (ae_of_all _ fun z _ _ hk ↦ truncatedKernel_mono j hk z)).symm
    _ = ∫⁻ z, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator j z ∂volume :=
          lintegral_congr hsup_pt
    _ = ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, j z ∂volume :=
          lintegral_indicator measurableSet_ball _

/-- Divergence of `truncatedKernelMass j k` to `⊤` for an a.e. measurable non-integrable kernel. -/
theorem iSup_truncatedKernelMass_eq_top {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j) :
    ⨆ k : ℕ, truncatedKernelMass j k = ⊤ := by
  rw [iSup_truncatedKernelMass hj, (isNonIntegrableKernel_def j).mp hni 1 zero_lt_one]

/-- Arbitrarily large finite total mass `R < truncatedKernelMass j k` for an a.e. measurable
non-integrable kernel `j`. -/
theorem exists_truncatedKernelMass_gt {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j) {R : ℝ≥0∞} (hR : R ≠ ⊤) :
    ∃ k : ℕ, R < truncatedKernelMass j k := by
  have hlt : R < ⨆ k : ℕ, truncatedKernelMass j k := by
    rw [iSup_truncatedKernelMass_eq_top hj hni]
    exact lt_top_iff_ne_top.mpr hR
  exact lt_iSup_iff.mp hlt

/-- Normalized real-valued mollifier density `η_k(z) = α_k⁻¹ * (truncatedKernel j k z).toReal`
associated with the `k`-th truncated unit-ball kernel. -/
def normalizedTruncatedKernel (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (truncatedKernelMass j k).toReal⁻¹ * (truncatedKernel j k z).toReal

/-- Definitional unfolding of `normalizedTruncatedKernel`. -/
theorem normalizedTruncatedKernel_def (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    normalizedTruncatedKernel j k z =
      (truncatedKernelMass j k).toReal⁻¹ * (truncatedKernel j k z).toReal := by
  rfl

/-- At truncation level `0`, `normalizedTruncatedKernel j 0` vanishes identically. -/
@[simp]
theorem normalizedTruncatedKernel_zero (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) :
    normalizedTruncatedKernel j 0 z = 0 := by
  simp [normalizedTruncatedKernel_def]

/-- The normalized truncated kernel of the zero kernel vanishes identically. -/
@[simp]
theorem normalizedTruncatedKernel_zero_kernel (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    normalizedTruncatedKernel (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) k z = 0 := by
  simp [normalizedTruncatedKernel_def]

/-- Nonnegativity of `normalizedTruncatedKernel j k`. -/
theorem normalizedTruncatedKernel_nonneg (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ normalizedTruncatedKernel j k z :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private lemma integrable_toReal_truncatedKernel {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (k : ℕ) :
    Integrable (fun z ↦ (truncatedKernel j k z).toReal) volume := by
  refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable
    (aemeasurable_truncatedKernel hj k)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ z, ‖(truncatedKernel j k z).toReal‖ₑ = truncatedKernel j k z := fun z ↦ by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (truncatedKernel_lt_top j k z).ne]
  simp_rw [heq]
  exact truncatedKernelMass_lt_top j k

/-- Global `L¹` integrability of `normalizedTruncatedKernel j k` when `j` is a.e. measurable. -/
theorem integrable_normalizedTruncatedKernel {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (k : ℕ) :
    Integrable (normalizedTruncatedKernel j k) volume := by
  have hfun : normalizedTruncatedKernel j k =
      fun z ↦ (truncatedKernelMass j k).toReal⁻¹ * (truncatedKernel j k z).toReal :=
    funext fun z ↦ normalizedTruncatedKernel_def j k z
  rw [hfun]
  exact (integrable_toReal_truncatedKernel hj k).const_mul _

/-- Unit-mass normalization `∫ z, normalizedTruncatedKernel j k z = 1` whenever
`0 < truncatedKernelMass j k`. -/
theorem integral_normalizedTruncatedKernel {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) {k : ℕ} (hpos : 0 < truncatedKernelMass j k) :
    ∫ z, normalizedTruncatedKernel j k z ∂volume = 1 := by
  have hmass_pos : 0 < (truncatedKernelMass j k).toReal :=
    ENNReal.toReal_pos hpos.ne' (truncatedKernelMass_lt_top j k).ne
  have hint_eq :
      ∫ z, (truncatedKernel j k z).toReal ∂volume = (truncatedKernelMass j k).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal (integrable_toReal_truncatedKernel hj k)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    have hl : (∫⁻ z, ENNReal.ofReal (truncatedKernel j k z).toReal ∂volume) =
        truncatedKernelMass j k := by
      rw [truncatedKernelMass_def]
      exact lintegral_congr fun z ↦ ENNReal.ofReal_toReal (truncatedKernel_lt_top j k z).ne
    rw [hl] at hof
    have hnn : 0 ≤ ∫ z, (truncatedKernel j k z).toReal ∂volume :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [← ENNReal.toReal_ofReal hnn, hof]
  simp_rw [normalizedTruncatedKernel_def]
  rw [integral_const_mul, hint_eq, inv_mul_cancel₀ hmass_pos.ne']

/-- Pointwise extended-nonnegative domination of `normalizedTruncatedKernel j k` by
`(truncatedKernelMass j k)⁻¹ * j`. -/
theorem ofReal_normalizedTruncatedKernel_le (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {k : ℕ} (hpos : 0 < truncatedKernelMass j k) (z : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (normalizedTruncatedKernel j k z) ≤ (truncatedKernelMass j k)⁻¹ * j z := by
  have hmass_pos : 0 < (truncatedKernelMass j k).toReal :=
    ENNReal.toReal_pos hpos.ne' (truncatedKernelMass_lt_top j k).ne
  rw [normalizedTruncatedKernel_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos hmass_pos,
    ENNReal.ofReal_toReal (truncatedKernelMass_lt_top j k).ne,
    ENNReal.ofReal_toReal (truncatedKernel_lt_top j k z).ne]
  exact mul_le_mul_right (truncatedKernel_le j k z) _

end TruncatedKernels

/-! ### Mollification Approximation and Young Translation Bounds -/

section MollificationBounds

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma two_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num

omit [NormedSpace ℝ F] [CompleteSpace F] in
private lemma enorm_sq_eq_ofReal_norm_sq (v : F) :
    ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg v)]

private lemma convolutionLp_ae_eq_integral {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : Integrable η volume) (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(TauCeti.convolutionLp two_ne_top η volume f) =ᵐ[volume]
      fun x ↦ ∫ z, η z • f (x - z) ∂volume := by
  have htoLp : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hae := TauCeti.convolutionLp_ae_eq_convolution two_ne_top hη (Lp.memLp f)
  rw [htoLp] at hae
  exact hae.trans (ae_of_all _ fun x ↦ convolution_lsmul)

private lemma enorm_sub_convolutionLp_le {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hη_nonneg : ∀ z, 0 ≤ η z) (hη_int : Integrable η volume)
    (hη_one : ∫ z, η z ∂volume = 1)
    (hη_le : ∀ z, ENNReal.ofReal (η z) ≤ C * j z)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖f - TauCeti.convolutionLp two_ne_top η volume f‖ₑ ≤
      (C * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) := by
  set T : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.convolutionLp two_ne_top η volume f
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (η z)
  have hρ_aem : AEMeasurable ρ volume := hη_int.aemeasurable.ennreal_ofReal
  set ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity ρ
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη_int (ae_of_all _ hη_nonneg),
      hη_one, ENNReal.ofReal_one]
  -- Express `T - f` as the `L²`-valued Bochner integral of weighted translation increments.
  have hdiff : T - f = ∫ z, η z • (volume.translateLp 2 (-z) f - f) ∂volume := by
    have hf_eq : f = ∫ z, η z • f ∂volume := by
      rw [integral_smul_const, hη_one, one_smul]
    calc
      T - f = (∫ z, η z • volume.translateLp 2 (-z) f ∂volume) - ∫ z, η z • f ∂volume := by
            dsimp only [T]
            rw [TauCeti.convolutionLp_apply two_ne_top hη_int f, ← hf_eq]
      _ = ∫ z, (η z • volume.translateLp 2 (-z) f - η z • f) ∂volume :=
            (integral_sub (TauCeti.integrable_smul_translateLp two_ne_top hη_int f)
              (hη_int.smul_const f)).symm
      _ = ∫ z, η z • (volume.translateLp 2 (-z) f - f) ∂volume := by
            simp_rw [smul_sub]
  -- Continuity of `z ↦ ‖τ(-z) f - f‖ₑ` gives measurability for Jensen's inequality under `ν`.
  have htr_cont : Continuous
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖volume.translateLp 2 (-z) f - f‖ₑ) :=
    (((Measure.continuous_translateLp two_ne_top f).comp continuous_neg).sub
      continuous_const).eNorm
  have hstep1 : ‖f - T‖ₑ ≤ ∫⁻ z, ‖volume.translateLp 2 (-z) f - f‖ₑ ∂ν := by
    rw [← neg_sub T f, eNorm_neg, hdiff]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_aem htr_cont.measurable.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, ρ, eNorm_smul, Real.eNorm_eq_ofReal (hη_nonneg z)]
  -- Square and apply Jensen's inequality on the probability measure `ν`.
  have hstep2 : ‖f - T‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ z, ρ z * ‖volume.translateLp 2 (-z) f - f‖ₑ ^ (2 : ℝ) ∂volume := by
    calc
      ‖f - T‖ₑ ^ (2 : ℝ)
          ≤ (∫⁻ z, ‖volume.translateLp 2 (-z) f - f‖ₑ ∂ν) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hstep1 (by norm_num)
      _ ≤ ν Set.univ ^ (2 - 1 : ℝ) *
            ∫⁻ z, ‖volume.translateLp 2 (-z) f - f‖ₑ ^ (2 : ℝ) ∂ν :=
            TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (by norm_num)
      _ = ∫⁻ z, ‖volume.translateLp 2 (-z) f - f‖ₑ ^ (2 : ℝ) ∂ν := by
            rw [hν_univ, ENNReal.one_rpow, one_mul]
      _ = ∫⁻ z, ρ z * ‖volume.translateLp 2 (-z) f - f‖ₑ ^ (2 : ℝ) ∂volume :=
            lintegral_withDensity_eq_lintegral_mul₀ hρ_aem
              (ENNReal.continuous_rpow_const.measurable.comp htr_cont.measurable).aemeasurable
  -- Replace `f` by a strongly measurable representative `g` for Tonelli's theorem.
  set g : EuclideanSpace ℝ (Fin n) → F := (Lp.aestronglyMeasurable f).mk f
  have hgm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfg : (f : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume] g :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hslice : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖volume.translateLp 2 (-z) f - f‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2) ∂volume := by
    intro z
    rw [Measure.enorm_translateLp_sub (-z) f]
    have hae : (fun x ↦ f (x + -z) - f x) =ᵐ[volume] fun x ↦ g (x - z) - g x := by
      have hshift :=
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (-z)).quasiMeasurePreserving.ae_eq_comp hfg
      filter_upwards [hshift, hfg] with x hx1 hx2
      simpa only [Function.comp_apply, sub_eq_add_neg] using congrArg₂ (· - ·) hx1 hx2
    have hsm : StronglyMeasurable fun x ↦ g (x - z) - g x :=
      (hgm.comp_measurable (measurable_id.sub_const z)).sub hgm
    rw [eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) two_ne_top hsm.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ enorm_sq_eq_ofReal_norm_sq _
  have hjoint : AEMeasurable
      (Function.uncurry fun z x : EuclideanSpace ℝ (Fin n) ↦
        ρ z * ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2))
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ρ p.1)
        (volume.prod volume) := hρ_aem.comp_fst
    have h2 : Measurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖g (p.2 - p.1) - g p.2‖ ^ 2)) :=
      ((((hgm.comp_measurable (measurable_snd.sub measurable_fst)).sub
        (hgm.comp_measurable measurable_snd)).norm.measurable).pow_const 2).ennreal_ofReal
    exact h1.mul h2.aemeasurable
  -- Apply Tonelli's theorem and substitute `y = x - z`.
  have hsq : ‖f - T‖ₑ ^ (2 : ℝ) ≤ C * nonlocalEnergy Set.univ j f := by
    calc
      ‖f - T‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ z, ρ z * ∫⁻ x, ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2) ∂volume ∂volume := by
            simpa only [hslice] using hstep2
      _ = ∫⁻ z, ∫⁻ x, ρ z * ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2) ∂volume ∂volume :=
            lintegral_congr fun z ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ x, ∫⁻ z, ρ z * ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2) ∂volume ∂volume :=
            lintegral_lintegral_swap hjoint
      _ = ∫⁻ x, ∫⁻ y, ρ (x - y) * ENNReal.ofReal (‖g x - g y‖ ^ 2) ∂volume ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            have hsub := lintegral_sub_left_eq_self (μ := volume)
              (fun z ↦ ρ z * ENNReal.ofReal (‖g (x - z) - g x‖ ^ 2)) x
            rw [← hsub]
            refine lintegral_congr fun y ↦ ?_
            rw [sub_sub_cancel, norm_sub_rev]
      _ ≤ ∫⁻ x, ∫⁻ y, C * (j (x - y) * ENNReal.ofReal (‖g x - g y‖ ^ 2)) ∂volume ∂volume := by
            refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_left (hη_le (x - y)) _
      _ = C * ∫⁻ x, ∫⁻ y, j (x - y) * ENNReal.ofReal (‖g x - g y‖ ^ 2) ∂volume ∂volume := by
            simp_rw [lintegral_const_mul' _ _ hC]
      _ = C * nonlocalEnergy Set.univ j g := by
            rw [nonlocalEnergy_def, Measure.restrict_univ]
      _ = C * nonlocalEnergy Set.univ j f := by
            rw [nonlocalEnergy_congr_ae (by simpa only [Measure.restrict_univ] using hfg.symm)]
  calc
    ‖f - T‖ₑ = (‖f - T‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    _ ≤ (C * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by positivity)

private lemma enorm_translateLp_convolutionLp_sub_le {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : Integrable η volume)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (h : EuclideanSpace ℝ (Fin n)) :
    ‖volume.translateLp 2 h (TauCeti.convolutionLp two_ne_top η volume f) -
        TauCeti.convolutionLp two_ne_top η volume f‖ₑ ≤
      (∫⁻ z, ‖η (z + h) - η z‖ₑ ∂volume) * eLpNorm f 2 volume := by
  set T := TauCeti.convolutionLp (F := F) two_ne_top η volume
  set η_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ η (w + h) - η w
  have hη_shift : Integrable (fun w ↦ η (w + h)) volume := hη.comp_add_right h
  have hη_diff : Integrable η_diff volume := hη_shift.sub hη
  -- Express `τ_h (T f) - T f` as convolution with the shifted difference `η(· + h) - η`.
  have hident : volume.translateLp 2 h (T f) - T f =
      TauCeti.convolutionLp two_ne_top η_diff volume f := by
    have htr : volume.translateLp 2 h (T f) =
        ∫ w, η (w + h) • volume.translateLp 2 (-w) f ∂volume := by
      rw [TauCeti.convolutionLp_apply two_ne_top hη f,
        ← LinearIsometryEquiv.coe_toLinearIsometry,
        ← LinearIsometry.integral_comp_comm]
      have hrewrite : (fun z : EuclideanSpace ℝ (Fin n) ↦
          (volume.translateLp 2 h).toLinearIsometry (η z • volume.translateLp 2 (-z) f)) =
          fun z ↦ η z • volume.translateLp 2 (h + -z) f := by
        ext1 z
        rw [LinearIsometryEquiv.coe_toLinearIsometry, map_smul,
          ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add]
      rw [hrewrite, ← integral_add_right_eq_self
        (fun z ↦ η z • volume.translateLp 2 (h + -z) f) h]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      have harg : h + -(w + h) = -w := by abel
      rw [harg]
    rw [htr, TauCeti.convolutionLp_apply two_ne_top hη f,
      TauCeti.convolutionLp_apply two_ne_top hη_diff f,
      ← integral_sub (TauCeti.integrable_smul_translateLp two_ne_top hη_shift f)
        (TauCeti.integrable_smul_translateLp two_ne_top hη f)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [η_diff, sub_smul]
  rw [hident]
  have hnorm : ‖TauCeti.convolutionLp two_ne_top η_diff volume f‖ ≤
      (∫ w, ‖η_diff w‖ ∂volume) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le two_ne_top η_diff)
        (norm_nonneg f))
  calc
    ‖TauCeti.convolutionLp two_ne_top η_diff volume f‖ₑ
        ≤ ENNReal.ofReal ((∫ w, ‖η_diff w‖ ∂volume) * ‖f‖) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal (∫ w, ‖η_diff w‖ ∂volume) * ‖f‖ₑ := by
          rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _), ofReal_norm]
    _ = (∫⁻ w, ‖η (w + h) - η w‖ₑ ∂volume) * eLpNorm f 2 volume := by
          rw [ofReal_integral_norm_eq_lintegral_eNorm hη_diff, MeasureTheory.Lp.eNorm_def]

/-- `L²` mollification approximation bound: for a nonnegative `L¹` probability density `η`
dominated pointwise by `C * j` (with `C ≠ ⊤`), the `L²` distance between `f` and its convolution
`x ↦ ∫ z, η z • f (x - z)` is bounded by `(C * nonlocalEnergy Set.univ j f) ^ (1 / 2)`. -/
theorem eLpNorm_sub_convolution_le {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hη_nonneg : ∀ z, 0 ≤ η z) (hη_int : Integrable η volume)
    (hη_one : ∫ z, η z ∂volume = 1)
    (hη_le : ∀ z, ENNReal.ofReal (η z) ≤ C * j z)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (fun x ↦ f x - ∫ z, η z • f (x - z) ∂volume) 2 volume ≤
      (C * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) := by
  have hae : ⇑(f - TauCeti.convolutionLp two_ne_top η volume f) =ᵐ[volume]
      fun x ↦ f x - ∫ z, η z • f (x - z) ∂volume := by
    filter_upwards [Lp.coeFn_sub f (TauCeti.convolutionLp two_ne_top η volume f),
      convolutionLp_ae_eq_integral hη_int f] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  rw [← eLpNorm_congr_ae hae, ← MeasureTheory.Lp.eNorm_def]
  exact enorm_sub_convolutionLp_le hC hη_nonneg hη_int hη_one hη_le f

/-- Young's `L¹ * L² → L²` translation estimate for convolution with an integrable kernel `η`:
the `L²` translation increment of `x ↦ ∫ z, η z • f (x - z)` is bounded by
`(∫⁻ z, ‖η (z + h) - η z‖ₑ) * eLpNorm f 2 volume`. -/
theorem eLpNorm_convolution_translate_sub_le {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : Integrable η volume)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (h : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x ↦ (∫ z, η z • f (x + h - z) ∂volume) - ∫ z, η z • f (x - z) ∂volume)
        2 volume ≤
      (∫⁻ z, ‖η (z + h) - η z‖ₑ ∂volume) * eLpNorm f 2 volume := by
  have hae_conv := convolutionLp_ae_eq_integral hη f
  have hae_shift :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
      h).quasiMeasurePreserving.ae_eq_comp hae_conv
  have hae : (fun x ↦ (TauCeti.convolutionLp two_ne_top η volume f) (x + h) -
      (TauCeti.convolutionLp two_ne_top η volume f) x) =ᵐ[volume]
      fun x ↦ (∫ z, η z • f (x + h - z) ∂volume) - ∫ z, η z • f (x - z) ∂volume := by
    filter_upwards [hae_shift, hae_conv] with x hx1 hx2
    simp only [Function.comp_apply] at hx1
    rw [hx1, hx2]
  rw [← eLpNorm_congr_ae hae, ← Measure.enorm_translateLp_sub h]
  exact enorm_translateLp_convolutionLp_sub_le hη f h

/-- Combined `L²` translation increment estimate via the `k`-th normalized truncated kernel:
splitting `f(· + h) - f` through convolution with `normalizedTruncatedKernel j k` separates the
nonlocal energy tail from the `L¹` translation modulus of the fixed mollifier. -/
theorem eLpNorm_comp_add_sub_le_of_normalizedTruncatedKernel
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hj : AEMeasurable j volume)
    {k : ℕ} (hpos : 0 < truncatedKernelMass j k)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (h : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤
      2 * ((truncatedKernelMass j k)⁻¹ * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) +
        (∫⁻ z, ‖normalizedTruncatedKernel j k (z + h) -
          normalizedTruncatedKernel j k z‖ₑ ∂volume) * eLpNorm f 2 volume := by
  set η := normalizedTruncatedKernel j k
  have hη_int : Integrable η volume := integrable_normalizedTruncatedKernel hj k
  have hη_one : ∫ z, η z ∂volume = 1 := integral_normalizedTruncatedKernel hj hpos
  have hC : (truncatedKernelMass j k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  set T : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.convolutionLp two_ne_top η volume f
  have hdecomp : volume.translateLp 2 h f - f =
      volume.translateLp 2 h (f - T) + ((volume.translateLp 2 h T - T) + (T - f)) := by
    rw [map_sub]
    abel
  have htr_iso : ‖volume.translateLp 2 h (f - T)‖ₑ = ‖f - T‖ₑ := by
    simp only [← ofReal_norm, LinearIsometryEquiv.norm_map]
  have happrox : ‖f - T‖ₑ ≤
      ((truncatedKernelMass j k)⁻¹ * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) :=
    enorm_sub_convolutionLp_le hC (normalizedTruncatedKernel_nonneg j k) hη_int hη_one
      (ofReal_normalizedTruncatedKernel_le j hpos) f
  have hyoung : ‖volume.translateLp 2 h T - T‖ₑ ≤
      (∫⁻ z, ‖η (z + h) - η z‖ₑ ∂volume) * eLpNorm f 2 volume :=
    enorm_translateLp_convolutionLp_sub_le hη_int f h
  rw [← Measure.enorm_translateLp_sub h f, hdecomp]
  calc
    ‖volume.translateLp 2 h (f - T) + ((volume.translateLp 2 h T - T) + (T - f))‖ₑ
        ≤ ‖volume.translateLp 2 h (f - T)‖ₑ +
            (‖volume.translateLp 2 h T - T‖ₑ + ‖T - f‖ₑ) :=
          (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_add_le _ _))
    _ = 2 * ‖f - T‖ₑ + ‖volume.translateLp 2 h T - T‖ₑ := by
          rw [htr_iso, ← neg_sub f T, eNorm_neg, two_mul]
          abel
    _ ≤ 2 * ((truncatedKernelMass j k)⁻¹ * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) +
          (∫⁻ z, ‖η (z + h) - η z‖ₑ ∂volume) * eLpNorm f 2 volume :=
          add_le_add (mul_le_mul_right happrox 2) hyoung

end MollificationBounds

/-! ### Uniform Translation Equicontinuity and `L²`-Compactness -/

section Compactness

variable {n : ℕ}

/-- Uniform `L²`-translation equicontinuity under uniform `L²` and nonlocal-energy bounds for an
a.e. measurable non-integrable kernel `j`: for every `ε > 0` there is `δ > 0` such that
`eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤ ε` for all `f ∈ S` and `‖h‖ < δ`. -/
theorem unifEquicontinuous_translate_of_nonlocalEnergy
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j)
    {S : Set (Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤)
    (hL2 : ∀ f ∈ S, eLpNorm f 2 volume ≤ B)
    (hE : ∀ f ∈ S, nonlocalEnergy Set.univ j f ≤ M) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ < δ →
      eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤ ε := by
  intro ε hε
  set ε₀ : ℝ≥0∞ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_ne_top : ε₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  set η : ℝ≥0∞ := ε₀ / 3
  have hη_pos : 0 < η := ENNReal.div_pos hε₀_pos.ne' (by norm_num)
  have hη_ne_top : η ≠ ⊤ := ENNReal.div_ne_top hε₀_ne_top (by norm_num)
  have hη_sq_pos : 0 < η ^ (2 : ℝ) := ENNReal.rpow_pos hη_pos hη_ne_top
  -- Choose truncation level `k` large enough that `2 * (α_k⁻¹ * M)^(1/2) ≤ 2 * η`.
  set R : ℝ≥0∞ := max 1 (M / η ^ (2 : ℝ))
  have hR_ne_top : R ≠ ⊤ :=
    max_ne_top ENNReal.one_ne_top (ENNReal.div_ne_top hM hη_sq_pos.ne')
  obtain ⟨k, hk⟩ := exists_truncatedKernelMass_gt hj hni hR_ne_top
  have hα_pos : 0 < truncatedKernelMass j k :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hk.le)
  have hα_ne_top : truncatedKernelMass j k ≠ ⊤ := (truncatedKernelMass_lt_top j k).ne
  have hfirst : ((truncatedKernelMass j k)⁻¹ * M) ^ (1 / 2 : ℝ) ≤ η := by
    have hdiv : M / η ^ (2 : ℝ) ≤ truncatedKernelMass j k := (le_max_right _ _).trans hk.le
    have hmul : M ≤ truncatedKernelMass j k * η ^ (2 : ℝ) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hη_sq_pos.ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hη_ne_top))).mp hdiv
    have hinv : (truncatedKernelMass j k)⁻¹ * M ≤ η ^ (2 : ℝ) := by
      calc
        (truncatedKernelMass j k)⁻¹ * M
            ≤ (truncatedKernelMass j k)⁻¹ * (truncatedKernelMass j k * η ^ (2 : ℝ)) :=
              mul_le_mul_right hmul _
        _ = ((truncatedKernelMass j k)⁻¹ * truncatedKernelMass j k) * η ^ (2 : ℝ) := by
              rw [mul_assoc]
        _ = η ^ (2 : ℝ) := by
              rw [ENNReal.inv_mul_cancel hα_pos.ne' hα_ne_top, one_mul]
    calc
      ((truncatedKernelMass j k)⁻¹ * M) ^ (1 / 2 : ℝ)
          ≤ (η ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hinv (by positivity)
      _ = η := by rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
  -- Choose `δ > 0` by `L¹` continuity of translations for `normalizedTruncatedKernel j k`.
  have hηk_int : Integrable (normalizedTruncatedKernel j k) volume :=
    integrable_normalizedTruncatedKernel hj k
  have htend_L1 : Tendsto
      (fun h : EuclideanSpace ℝ (Fin n) ↦
        (∫⁻ z, ‖normalizedTruncatedKernel j k (z + h) -
          normalizedTruncatedKernel j k z‖ₑ ∂volume) * B)
      (𝓝 0) (𝓝 0) := by
    have h1 := (memLp_one_iff_integrable.mpr hηk_int).tendsto_eLpNorm_comp_add_sub
      le_rfl ENNReal.one_ne_top
    have h2 : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
        eLpNorm (fun z ↦ normalizedTruncatedKernel j k (z + h) -
          normalizedTruncatedKernel j k z) 1 volume * B) (𝓝 0) (𝓝 (0 * B)) :=
      ENNReal.Tendsto.mul_const h1 (Or.inr hB)
    rw [zero_mul] at h2
    refine h2.congr fun h ↦ ?_
    congr 1
    exact eLpNorm_one_eq_lintegral_eNorm
      ((hηk_int.comp_add_right h).sub hηk_int).aestronglyMeasurable
  have hev : ∀ᶠ h : EuclideanSpace ℝ (Fin n) in 𝓝 0,
      (∫⁻ z, ‖normalizedTruncatedKernel j k (z + h) -
        normalizedTruncatedKernel j k z‖ₑ ∂volume) * B < η :=
    htend_L1.eventually (Iio_mem_nhds hη_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_bound⟩ := hev
  refine ⟨δ, hδ, fun f hf h hh ↦ ?_⟩
  have hsecond :
      (∫⁻ z, ‖normalizedTruncatedKernel j k (z + h) -
        normalizedTruncatedKernel j k z‖ₑ ∂volume) * eLpNorm f 2 volume ≤ η :=
    (mul_le_mul_right (hL2 f hf) _).trans (hδ_bound (by simpa [dist_zero_right] using hh)).le
  have hfirst_f : ((truncatedKernelMass j k)⁻¹ * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) ≤ η :=
    (ENNReal.rpow_le_rpow (mul_le_mul_right (hE f hf) _) (by positivity)).trans hfirst
  calc
    eLpNorm (fun x ↦ f (x + h) - f x) 2 volume
        ≤ 2 * ((truncatedKernelMass j k)⁻¹ * nonlocalEnergy Set.univ j f) ^ (1 / 2 : ℝ) +
            (∫⁻ z, ‖normalizedTruncatedKernel j k (z + h) -
              normalizedTruncatedKernel j k z‖ₑ ∂volume) * eLpNorm f 2 volume :=
          eLpNorm_comp_add_sub_le_of_normalizedTruncatedKernel hj hα_pos f h
    _ ≤ 2 * η + η := add_le_add (mul_le_mul_right hfirst_f 2) hsecond
    _ = ε₀ := by
          have h3 : (2 : ℝ≥0∞) * η + η = 3 * η := by ring
          rw [h3, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ ε := min_le_left ε 1

/-- Whole-space nonlocal energy `L²`-compactness for uniformly tight families: if `S ⊆ L²(ℝⁿ; F)`
with `FiniteDimensional ℝ F` is uniformly `L²`-bounded, uniformly bounded in `nonlocalEnergy` for
an a.e. measurable non-integrable kernel `j`, and uniformly tight, then `closure S` is compact in
`L²(ℝⁿ; F)`. -/
theorem isCompact_closure_of_nonlocalEnergy_unifTight
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j)
    {S : Set (Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤)
    (hL2 : ∀ f ∈ S, eLpNorm f 2 volume ≤ B)
    (hE : ∀ f ∈ S, nonlocalEnergy Set.univ j f ≤ M)
    (htight : UnifTight (fun i : S ↦ ⇑(i : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      2 volume) :
    IsCompact (closure S) :=
  TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight two_ne_top hB hL2
    (unifEquicontinuous_translate_of_nonlocalEnergy hj hni hB hM hL2 hE) htight

/-- Whole-space nonlocal energy `L²`-compactness for bounded-support families: if `S ⊆ L²(ℝⁿ; F)`
with `FiniteDimensional ℝ F` consists of functions vanishing a.e. outside a fixed bounded set `s`,
with uniformly bounded `L²` norms and uniformly bounded `nonlocalEnergy Set.univ j`, for an a.e.
measurable non-integrable kernel `j`, then `closure S` is compact in `L²(ℝⁿ; F)`. -/
theorem isCompact_closure_of_nonlocalEnergy_bounded_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s)
    {S : Set (Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hsupp : ∀ f ∈ S, ∀ᵐ x ∂volume, x ∉ s → f x = 0)
    {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤)
    (hL2 : ∀ f ∈ S, eLpNorm f 2 volume ≤ B)
    (hE : ∀ f ∈ S, nonlocalEnergy Set.univ j f ≤ M) :
    IsCompact (closure S) :=
  TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl two_ne_top hs hsupp
    hB hL2 (unifEquicontinuous_translate_of_nonlocalEnergy hj hni hB hM hL2 hE)

/-- Sequential `L²` and almost-everywhere compactness for bounded-support sequences with bounded
nonlocal energy: every sequence in `L²(ℝⁿ; F)` (with `FiniteDimensional ℝ F`) supported a.e. in a
fixed bounded set `s` and uniformly bounded in both `L²` and `nonlocalEnergy Set.univ j` (for an
a.e. measurable non-integrable kernel `j`) has a strictly increasing subsequence converging both
in `L²(ℝⁿ; F)` and pointwise almost everywhere. -/
theorem exists_subseq_tendsto_L2_and_ae_of_nonlocalEnergy_bounded_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hni : IsNonIntegrableKernel j)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s)
    {f : ℕ → Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hsupp : ∀ k, ∀ᵐ x ∂volume, x ∉ s → f k x = 0)
    (hL2 : ∃ B ≠ ⊤, ∀ k, eLpNorm (f k) 2 volume ≤ B)
    (hE : ∃ M ≠ ⊤, ∀ k, nonlocalEnergy Set.univ j (f k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      StrictMono φ ∧
      Tendsto (fun k ↦ f (φ k)) atTop (𝓝 g) ∧
      ∀ᵐ x ∂volume, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨B, hB, hL2'⟩ := hL2
  obtain ⟨M, hM, hE'⟩ := hE
  have hcpt : IsCompact (closure (Set.range f)) :=
    isCompact_closure_of_nonlocalEnergy_bounded_support hj hni hs
      (by rintro _ ⟨k, rfl⟩; exact hsupp k) hB hM
      (by rintro _ ⟨k, rfl⟩; exact hL2' k)
      (by rintro _ ⟨k, rfl⟩; exact hE' k)
  obtain ⟨g, -, φ₁, hφ₁, hlim₁⟩ := hcpt.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  obtain ⟨φ₂, hφ₂, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim₁).exists_seq_tendsto_ae
  exact ⟨φ₁ ∘ φ₂, g, hφ₁.comp hφ₂, hlim₁.comp hφ₂.tendsto_atTop, hae⟩

end Compactness

/-! ### Fractional Sobolev Compactness and Non-Degenerate Witness -/

section FractionalCorollary

/-- Borel measurability of `fractionalKernel n s` on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_fractionalKernel (n : ℕ) (s : ℝ) :
    Measurable (fractionalKernel n s) := by
  have heq : fractionalKernel n s =
      fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s)) :=
    funext fun z ↦ fractionalKernel_def n s z
  rw [heq]
  exact (continuous_norm.measurable.pow_const _).ennreal_ofReal

/-- Fractional Sobolev `L²`-compactness for bounded-support families: when `1 ≤ n` and `0 < s`,
any bounded-support family in `L²(ℝⁿ; F)` (with `FiniteDimensional ℝ F`) uniformly bounded in
`L²` and in the `s`-fractional Gagliardo energy `nonlocalEnergy Set.univ (fractionalKernel n s)`
has compact closure in `L²(ℝⁿ; F)`. -/
theorem isCompact_closure_of_fractionalKernel_bounded_support
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω)
    {S : Set (Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hsupp : ∀ f ∈ S, ∀ᵐ x ∂volume, x ∉ Ω → f x = 0)
    {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤)
    (hL2 : ∀ f ∈ S, eLpNorm f 2 volume ≤ B)
    (hE : ∀ f ∈ S, nonlocalEnergy Set.univ (fractionalKernel n s) f ≤ M) :
    IsCompact (closure S) :=
  isCompact_closure_of_nonlocalEnergy_bounded_support (measurable_fractionalKernel n s).aemeasurable
    (isNonIntegrableKernel_fractionalKernel hn hs) hΩ hsupp hB hM hL2 hE

private def radialTent {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - ‖x‖)

private lemma continuous_radialTent (n : ℕ) : Continuous (@radialTent n) :=
  continuous_const.max (continuous_const.sub continuous_norm)

private lemma radialTent_eq_zero_of_notMem_ball {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialTent x = 0 := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
  exact max_eq_left (sub_nonpos.mpr hx)

private lemma norm_radialTent_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖radialTent x - radialTent y‖ ≤ min 1 ‖x - y‖ := by
  rw [Real.norm_eq_abs]
  have hnn : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ radialTent z := fun _ ↦ le_max_left _ _
  have hle1 : ∀ z : EuclideanSpace ℝ (Fin n), radialTent z ≤ 1 :=
    fun z ↦ max_le zero_le_one (sub_le_self 1 (norm_nonneg z))
  refine le_min (abs_le.mpr ⟨by linarith [hnn x, hle1 y], by linarith [hnn y, hle1 x]⟩) ?_
  have h1 : |radialTent x - radialTent y| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
    unfold radialTent
    rcases le_total 0 (1 - ‖x‖) with hx | hx <;> rcases le_total 0 (1 - ‖y‖) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  calc
    |radialTent x - radialTent y| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := h1
    _ = |‖x‖ - ‖y‖| := by rw [show (1 - ‖x‖) - (1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
    _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

private lemma memLp_radialTent (n : ℕ) :
    MemLp (@radialTent n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hball : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := measurableSet_ball
  have hind : MemLp ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ (1 : ℝ)))
      2 volume :=
    memLp_indicator_const 2 hball.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
  have hbound : eLpNorm (@radialTent n) 2 volume ≤
      eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ (1 : ℝ)))
        2 volume := by
    refine eLpNorm_mono_eNorm (continuous_radialTent n).aestronglyMeasurable fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have h0 : 0 ≤ radialTent x := le_max_left _ _
      have h1 : radialTent x ≤ 1 := max_le zero_le_one (sub_le_self 1 (norm_nonneg x))
      rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal h0, eNorm_one]
      exact ENNReal.ofReal_le_one.mpr h1
    · rw [Set.indicator_of_notMem hx, radialTent_eq_zero_of_notMem_ball hx, eNorm_zero]
  exact lt_of_le_of_lt hbound hind.eLpNorm_lt_top

private lemma nonlocalEnergy_radialTent_le {n : ℕ} {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : Measurable j) :
    nonlocalEnergy Set.univ j radialTent ≤
      2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * levyIntegral j) := by
  rw [nonlocalEnergy_def, Measure.restrict_univ]
  set B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  set w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z
  have hw : Measurable w :=
    (measurable_const.inf (continuous_norm.measurable.pow_const 2).ennreal_ofReal).mul hj
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin n),
      j (x - y) * ENNReal.ofReal (‖radialTent x - radialTent y‖ ^ 2) ≤
        B₁.indicator (fun _ ↦ w (x - y)) x + B₁.indicator (fun _ ↦ w (x - y)) y := by
    intro x y
    have hle := norm_radialTent_sub_le x y
    have hsq : ENNReal.ofReal (‖radialTent x - radialTent y‖ ^ 2) ≤
        min 1 (ENNReal.ofReal (‖x - y‖ ^ 2)) :=
      le_min
        (ENNReal.ofReal_le_one.mpr
          (by nlinarith [hle.trans (min_le_left _ _), norm_nonneg (radialTent x - radialTent y)]))
        (ENNReal.ofReal_le_ofReal
          (by nlinarith [hle.trans (min_le_right _ _), norm_nonneg (radialTent x - radialTent y)]))
    by_cases hx : x ∈ B₁
    · rw [Set.indicator_of_mem hx]
      exact ((mul_le_mul_right hsq _).trans_eq (mul_comm _ _)).trans le_self_add
    · by_cases hy : y ∈ B₁
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, zero_add]
        exact (mul_le_mul_right hsq _).trans_eq (mul_comm _ _)
      · rw [radialTent_eq_zero_of_notMem_ball hx, radialTent_eq_zero_of_notMem_ball hy]
        simp
  have hinner1 : ∀ x, (∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) x ∂volume) =
      B₁.indicator (fun _ ↦ levyIntegral j) x := fun x ↦ by
    by_cases hx : x ∈ B₁
    · rw [Set.indicator_of_mem hx, lintegral_congr fun y ↦ Set.indicator_of_mem hx _,
        lintegral_sub_left_eq_self (μ := volume) w x, levyIntegral_def]
    · simp [hx]
  have hterm1 : ∫⁻ x, ∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) x ∂volume ∂volume =
      volume B₁ * levyIntegral j := by
    simp_rw [hinner1]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm]
  have hjoint2 : Measurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        B₁.indicator (fun _ ↦ w (x - y)) y) := by
    have heq : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        B₁.indicator (fun _ ↦ w (x - y)) y) =
        (Set.univ ×ˢ B₁).indicator fun p ↦ w (p.1 - p.2) := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ B₁ <;> simp [hy]
    rw [heq]
    exact (hw.comp (measurable_fst.sub measurable_snd)).indicator
      (MeasurableSet.univ.prod measurableSet_ball)
  have hterm2 : ∫⁻ x, ∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) y ∂volume ∂volume =
      volume B₁ * levyIntegral j := by
    rw [lintegral_lintegral_swap hjoint2.aemeasurable]
    have hinner2 : ∀ y, (∫⁻ x, B₁.indicator (fun _ ↦ w (x - y)) y ∂volume) =
        B₁.indicator (fun _ ↦ levyIntegral j) y := fun y ↦ by
      by_cases hy : y ∈ B₁
      · rw [Set.indicator_of_mem hy, lintegral_congr fun x ↦ Set.indicator_of_mem hy _,
          lintegral_sub_right_eq_self (μ := volume) w y, levyIntegral_def]
      · simp [hy]
    simp_rw [hinner2]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm]
  have hmeas1 : ∀ x, Measurable fun y ↦ B₁.indicator (fun _ ↦ w (x - y)) x := fun x ↦ by
    by_cases hx : x ∈ B₁
    · have heq : (fun y ↦ B₁.indicator (fun _ ↦ w (x - y)) x) = fun y ↦ w (x - y) :=
        funext fun y ↦ Set.indicator_of_mem hx _
      rw [heq]
      exact hw.comp (measurable_const.sub measurable_id)
    · have heq : (fun y ↦ B₁.indicator (fun _ ↦ w (x - y)) x) = fun _ ↦ 0 :=
        funext fun y ↦ Set.indicator_of_notMem hx _
      rw [heq]
      exact measurable_const
  have houter1 : Measurable fun x ↦ ∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) x ∂volume := by
    simp_rw [hinner1]
    exact measurable_const.indicator measurableSet_ball
  calc
    ∫⁻ x, ∫⁻ y, j (x - y) * ENNReal.ofReal (‖radialTent x - radialTent y‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ x, ∫⁻ y, (B₁.indicator (fun _ ↦ w (x - y)) x +
            B₁.indicator (fun _ ↦ w (x - y)) y) ∂volume ∂volume :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x, ((∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) x ∂volume) +
            (∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) y ∂volume)) ∂volume :=
          lintegral_congr fun x ↦ lintegral_add_left (hmeas1 x) _
    _ = (∫⁻ x, ∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) x ∂volume ∂volume) +
          (∫⁻ x, ∫⁻ y, B₁.indicator (fun _ ↦ w (x - y)) y ∂volume ∂volume) :=
          lintegral_add_left houter1 _
    _ = 2 * (volume B₁ * levyIntegral j) := by
          rw [hterm1, hterm2, two_mul]

/-- Non-vacuity witness for `isCompact_closure_of_fractionalKernel_bounded_support`: for every
dimension `n ≥ 1` and fractional exponent `s ∈ (0, 1)`, there is a nontrivial family `S` in
`L²(ℝⁿ; ℝ)` supported in `Metric.ball 0 1`, containing a nonzero element, with finite uniform `L²`
and `s`-fractional energy bounds and compact closure in `L²(ℝⁿ; ℝ)`. -/
theorem exists_nontrivial_compact_family_fractionalKernel {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ (S : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) (B M : ℝ≥0∞),
      (∃ f ∈ S, f ≠ 0) ∧
      (∀ f ∈ S, ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → f x = 0) ∧
      B ≠ ⊤ ∧ M ≠ ⊤ ∧
      (∀ f ∈ S, eLpNorm f 2 volume ≤ B) ∧
      (∀ f ∈ S, nonlocalEnergy Set.univ (fractionalKernel n s) f ≤ M) ∧
      IsCompact (closure S) := by
  let f₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_radialTent n).toLp radialTent
  have hf₀_ae : (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] radialTent :=
    (memLp_radialTent n).coeFn_toLp
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hzero : radialTent =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
      hf₀_ae.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 volume)
    have hpos_meas : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :=
      measure_ball_pos volume 0 (by norm_num)
    have hmem_ae : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
        radialTent x = 0 := by
      filter_upwards [hzero] with x hx _
      exact hx
    have hball_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hmem_ae)
      simp only [Set.mem_ofPred_eq, not_imp]
      refine ⟨hx, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hgt : (0 : ℝ) < radialTent x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact hgt.ne'
    exact hpos_meas.ne' hball_zero
  set j := fractionalKernel n s
  set S : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (fun t : ℝ ↦ t • f₀) '' Set.Icc (0 : ℝ) 1
  set B : ℝ≥0∞ := eLpNorm f₀ 2 volume
  set M : ℝ≥0∞ := 2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * levyIntegral j)
  have hB : B ≠ ⊤ := (Lp.memLp f₀).eLpNorm_lt_top.ne
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top measure_ball_lt_top.ne (isLevyKernel_fractionalKernel hn hs₀ hs₁).ne_top)
  have hsupp : ∀ f ∈ S, ∀ᵐ x ∂volume,
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → f x = 0 := by
    rintro _ ⟨t, _, rfl⟩
    filter_upwards [Lp.coeFn_smul t f₀, hf₀_ae] with x hx1 hx2 hx_out
    rw [hx1, Pi.smul_apply, hx2, radialTent_eq_zero_of_notMem_ball hx_out, smul_zero]
  have hL2 : ∀ f ∈ S, eLpNorm f 2 volume ≤ B := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← MeasureTheory.Lp.eNorm_def, eNorm_smul, Real.eNorm_eq_ofReal ht.1,
      MeasureTheory.Lp.eNorm_def]
    exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr ht.2) _).trans_eq (one_mul _)
  have hE : ∀ f ∈ S, nonlocalEnergy Set.univ j f ≤ M := by
    rintro _ ⟨t, ht, rfl⟩
    have hae_t : ⇑(t • f₀) =ᵐ[volume] fun x ↦ t * radialTent x := by
      filter_upwards [Lp.coeFn_smul t f₀, hf₀_ae] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    rw [nonlocalEnergy_congr_ae (by simpa only [Measure.restrict_univ] using hae_t)]
    have ht_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    calc
      nonlocalEnergy Set.univ j (fun x ↦ t * radialTent x)
          ≤ nonlocalEnergy Set.univ j radialTent := by
            rw [nonlocalEnergy_def, nonlocalEnergy_def]
            refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_right ?_ _
            refine ENNReal.ofReal_le_ofReal ?_
            have hfac : ‖t * radialTent x - t * radialTent y‖ ^ 2 =
                t ^ 2 * ‖radialTent x - radialTent y‖ ^ 2 := by
              rw [← mul_sub, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
            rw [hfac]
            exact mul_le_of_le_one_left (sq_nonneg _) ht_le
      _ ≤ M := nonlocalEnergy_radialTent_le (measurable_fractionalKernel n s)
  refine ⟨S, B, M, ⟨f₀, ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ f₀⟩, hf₀_ne⟩, hsupp, hB, hM,
    hL2, hE, ?_⟩
  exact isCompact_closure_of_fractionalKernel_bounded_support hn hs₀ isBounded_ball hsupp hB hM
    hL2 hE

end FractionalCorollary

end PaperLib.NonlocalEnergy
