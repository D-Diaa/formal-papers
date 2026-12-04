module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Measure.Real

/-!
# Subtractive Dithered Uniform Quantization and Schuchman's Theorem

Mathematical foundations of scalar, multichannel, and discrete-time subtractive dithered uniform
quantization (Schuchman 1964; Gray and Stockham 1993; Widrow and Kollár 2008):

1. **Midrise staircase, subtractive dither, and `b`-bit saturation**: `midriseStaircase`,
   `subtractiveDitherQuantizer`, `ditherQuantError`, `symmetricClamp`,
   `saturatingMidriseQuantizer`, and multichannel extensions on `ι → ℝ`.
2. **Schuchman's condition and Fourier--Haar uniqueness on `AddCircle Δ`**:
   `SatisfiesSchuchmanCondition Δ μ` is equivalent to `μ.map (↑ : ℝ → AddCircle Δ) = haarAddCircle`
   and implies uniform deterministic-input quantization error on `[-Δ / 2, Δ / 2]`.
3. **Schuchman's theorem (scalar, saturating, multichannel, and discrete-time processes)**:
   independence of the error from the input signal, uniform marginal law, zero mean, variance
   `Δ ^ 2 / 12` (`ζ ^ 2 / (3 * 2 ^ (2 * b))` under `b`-bit non-overload), isotropic covariance
   `(Δ ^ 2 / 12) • 1`, and temporal whiteness across arbitrary index sets `T` (including `ℕ`).
4. **Canonical dither laws and sharpness**: uniform and convolved dithers satisfy Schuchman's
   condition, whereas `Measure.dirac 0` fails it and produces biased, input-dependent error.

## Main declarations

* `PaperLib.InformationTheory.midriseStaircase`,
  `PaperLib.InformationTheory.subtractiveDitherQuantizer`,
  `PaperLib.InformationTheory.ditherQuantError`, `PaperLib.InformationTheory.symmetricClamp`,
  `PaperLib.InformationTheory.saturatingMidriseQuantizer`,
  `PaperLib.InformationTheory.vecMidriseStaircase`,
  `PaperLib.InformationTheory.vecSaturatingMidriseQuantizer`,
  `PaperLib.InformationTheory.vecSubtractiveDitherQuantizer`,
  `PaperLib.InformationTheory.vecDitherQuantError`
* `PaperLib.InformationTheory.SatisfiesSchuchmanCondition`,
  `PaperLib.InformationTheory.satisfiesSchuchmanCondition_iff_map_addCircle_eq_haarAddCircle`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.indepFun_ditherQuantError`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.map_ditherQuantError`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.integral_ditherQuantError`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.variance_ditherQuantError`
* `PaperLib.InformationTheory.saturatingQuantError_ae_eq_ditherQuantError`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.indepFun_saturatingMidriseQuantizer`,
  `PaperLib.InformationTheory.SatisfiesSchuchmanCondition.variance_saturatingMidriseQuantizer_error`
* `PaperLib.InformationTheory.indepFun_vecDitherQuantError`,
  `PaperLib.InformationTheory.map_vecDitherQuantError`,
  `PaperLib.InformationTheory.vecMean_vecDitherQuantError`,
  `PaperLib.InformationTheory.vecCov_vecDitherQuantError`,
  `PaperLib.InformationTheory.iIndepFun_process_vecDitherQuantError`,
  `PaperLib.InformationTheory.indepFun_process_vecDitherQuantError`,
  `PaperLib.InformationTheory.isVecUncorrelated_process_vecDitherQuantError`,
  `PaperLib.InformationTheory.ditheredProcessQuantError_white_uniform_indep`
* `PaperLib.InformationTheory.satisfiesSchuchmanCondition_uniformMeasure`,
  `PaperLib.InformationTheory.not_satisfiesSchuchmanCondition_dirac_zero`,
  `PaperLib.InformationTheory.not_indepFun_undithered_quantError_uniformMeasure`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Real Topology

namespace PaperLib.InformationTheory

/-! ### 1. Scalar & Vector Midrise Uniform Quantizers and Saturation Decomposition -/

section MidriseAndSaturation

/-- Scalar midrise uniform staircase quantizer `Q_Δ(z) = (⌊z / Δ⌋ + 1 / 2) * Δ`. -/
def midriseStaircase (Δ z : ℝ) : ℝ := ((⌊z / Δ⌋ : ℝ) + 1 / 2) * Δ

/-- Definitional unfolding of `PaperLib.InformationTheory.midriseStaircase`. -/
theorem midriseStaircase_def (Δ z : ℝ) :
    midriseStaircase Δ z = ((⌊z / Δ⌋ : ℝ) + 1 / 2) * Δ := by unfold midriseStaircase; rfl

@[simp, grind =] theorem midriseStaircase_zero_left (z : ℝ) : midriseStaircase 0 z = 0 := by
  unfold midriseStaircase; ring

@[simp, grind =] theorem midriseStaircase_zero_right (Δ : ℝ) : midriseStaircase Δ 0 = Δ / 2 := by
  unfold midriseStaircase; norm_num; ring

/-- `midriseStaircase Δ` is Borel-measurable for every step size `Δ : ℝ`. -/
@[fun_prop] theorem measurable_midriseStaircase (Δ : ℝ) : Measurable (midriseStaircase Δ) := by
  unfold midriseStaircase
  have hfl : Measurable (fun z : ℝ ↦ (⌊z / Δ⌋ : ℝ)) :=
    measurable_from_top.comp ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const Δ))
  exact (hfl.add_const (1 / 2)).mul_const Δ

/-- On `[k * Δ, (k + 1) * Δ)` (`0 < Δ`), `midriseStaircase Δ` takes value `(k + 1 / 2) * Δ`. -/
theorem midriseStaircase_eq_of_mem_Ico {Δ : ℝ} (hΔ : 0 < Δ) {k : ℤ} {z : ℝ}
    (hz : z ∈ Set.Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)) :
    midriseStaircase Δ z = ((k : ℝ) + 1 / 2) * Δ := by
  have hfl : ⌊z / Δ⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hΔ).mpr hz.1, (div_lt_iff₀ hΔ).mpr hz.2⟩
  rw [midriseStaircase_def, hfl]

/-- Shift equivariance of `midriseStaircase Δ` under integer multiples of `Δ ≠ 0`. -/
theorem midriseStaircase_add_int_mul {Δ : ℝ} (hΔ : Δ ≠ 0) (z : ℝ) (k : ℤ) :
    midriseStaircase Δ (z + (k : ℝ) * Δ) = midriseStaircase Δ z + (k : ℝ) * Δ := by
  have hdiv : (z + (k : ℝ) * Δ) / Δ = z / Δ + (k : ℝ) := by field_simp [hΔ]
  rw [midriseStaircase_def, midriseStaircase_def, hdiv, Int.floor_add_intCast, Int.cast_add]; ring

/-- Shift equivariance `Q_Δ(z + Δ) = Q_Δ(z) + Δ` for `Δ ≠ 0`. -/
theorem midriseStaircase_add_self {Δ : ℝ} (hΔ : Δ ≠ 0) (z : ℝ) :
    midriseStaircase Δ (z + Δ) = midriseStaircase Δ z + Δ := by
  simpa using midriseStaircase_add_int_mul hΔ z 1

/-- The sawtooth error `z ↦ midriseStaircase Δ z - z` has period `Δ` whenever `Δ ≠ 0`. -/
theorem periodic_midriseStaircase_sub_self {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Function.Periodic (fun z : ℝ ↦ midriseStaircase Δ z - z) Δ := fun z ↦ by
  dsimp only; rw [midriseStaircase_add_self hΔ]; ring

/-- Periodicity identity `midriseStaircase Δ (z + Δ) - (z + Δ) = midriseStaircase Δ z - z`. -/
theorem midriseStaircase_sub_self_add_self {Δ : ℝ} (hΔ : Δ ≠ 0) (z : ℝ) :
    midriseStaircase Δ (z + Δ) - (z + Δ) = midriseStaircase Δ z - z :=
  periodic_midriseStaircase_sub_self hΔ z

/-- For `0 < Δ`, `midriseStaircase Δ z - z ∈ Set.Ioc (-Δ / 2) (Δ / 2)` for every `z : ℝ`. -/
theorem midriseStaircase_sub_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) :
    midriseStaircase Δ z - z ∈ Set.Ioc (-Δ / 2) (Δ / 2) := by
  have hlo : (⌊z / Δ⌋ : ℝ) ≤ z / Δ := Int.floor_le (z / Δ)
  have hhi : z / Δ < (⌊z / Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (z / Δ)
  have hz : z = (z / Δ) * Δ := (div_mul_cancel₀ z hΔ.ne').symm
  rw [midriseStaircase_def, Set.mem_Ioc]; constructor <;> nlinarith

/-- Uniform magnitude bound `|midriseStaircase Δ z - z| ≤ Δ / 2` for `0 < Δ`. -/
theorem abs_midriseStaircase_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (z : ℝ) :
    |midriseStaircase Δ z - z| ≤ Δ / 2 :=
  abs_le.mpr ⟨by linarith [(midriseStaircase_sub_mem_Ioc hΔ z).1],
    (midriseStaircase_sub_mem_Ioc hΔ z).2⟩

/-- Scalar subtractive dithered quantizer `Q_Δ(y + d) - d`. -/
def subtractiveDitherQuantizer (Δ y d : ℝ) : ℝ := midriseStaircase Δ (y + d) - d

/-- Definitional unfolding of `PaperLib.InformationTheory.subtractiveDitherQuantizer`. -/
theorem subtractiveDitherQuantizer_def (Δ y d : ℝ) :
    subtractiveDitherQuantizer Δ y d = midriseStaircase Δ (y + d) - d := by
  unfold subtractiveDitherQuantizer; rfl

@[simp, grind =] theorem subtractiveDitherQuantizer_zero_dither (Δ y : ℝ) :
    subtractiveDitherQuantizer Δ y 0 = midriseStaircase Δ y := by
  rw [subtractiveDitherQuantizer_def, add_zero, sub_zero]

/-- Reconstruction error `subtractiveDitherQuantizer Δ y d - y` of subtractive dithered midrise
quantization. -/
def ditherQuantError (Δ y d : ℝ) : ℝ := subtractiveDitherQuantizer Δ y d - y

/-- Definitional unfolding of `PaperLib.InformationTheory.ditherQuantError`. -/
theorem ditherQuantError_def (Δ y d : ℝ) :
    ditherQuantError Δ y d = subtractiveDitherQuantizer Δ y d - y := by
  unfold ditherQuantError; rfl

/-- Fundamental subtractive-dither error identity:
`ditherQuantError Δ y d = midriseStaircase Δ (y + d) - (y + d)`. -/
theorem ditherQuantError_eq (Δ y d : ℝ) :
    ditherQuantError Δ y d = midriseStaircase Δ (y + d) - (y + d) := by
  rw [ditherQuantError_def, subtractiveDitherQuantizer_def]; ring

/-- Additive-noise decomposition `subtractiveDitherQuantizer Δ y d = y + ditherQuantError Δ y d`. -/
theorem subtractiveDitherQuantizer_eq_add_ditherQuantError (Δ y d : ℝ) :
    subtractiveDitherQuantizer Δ y d = y + ditherQuantError Δ y d := by
  rw [ditherQuantError_def]; ring

@[simp, grind =] theorem ditherQuantError_zero_dither (Δ y : ℝ) :
    ditherQuantError Δ y 0 = midriseStaircase Δ y - y := by rw [ditherQuantError_eq, add_zero]

private lemma measurable_comp_ditherQuantError {Ω : Type*} [MeasurableSpace Ω] (Δ : ℝ)
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) :
    Measurable (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) := by
  unfold ditherQuantError subtractiveDitherQuantizer
  exact (((measurable_midriseStaircase Δ).comp (hy.add hd)).sub hd).sub hy

/-- Joint Borel measurability of `(y, d) ↦ subtractiveDitherQuantizer Δ y d`. -/
@[fun_prop] theorem measurable_subtractiveDitherQuantizer (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ subtractiveDitherQuantizer Δ p.1 p.2) := by
  unfold subtractiveDitherQuantizer
  exact ((measurable_midriseStaircase Δ).comp
    (measurable_fst.add measurable_snd)).sub measurable_snd

/-- Joint Borel measurability of `(y, d) ↦ ditherQuantError Δ y d`. -/
@[fun_prop] theorem measurable_ditherQuantError (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ditherQuantError Δ p.1 p.2) :=
  measurable_comp_ditherQuantError Δ measurable_fst measurable_snd

/-- Periodicity of `ditherQuantError Δ y d` with period `Δ` in `d`. -/
theorem ditherQuantError_add_step_right {Δ : ℝ} (hΔ : Δ ≠ 0) (y d : ℝ) :
    ditherQuantError Δ y (d + Δ) = ditherQuantError Δ y d := by
  rw [ditherQuantError_eq, ditherQuantError_eq, ← add_assoc,
    midriseStaircase_sub_self_add_self hΔ (y + d)]

/-- For `0 < Δ`, `ditherQuantError Δ y d ∈ Set.Ioc (-Δ / 2) (Δ / 2)` for all `y, d : ℝ`. -/
theorem ditherQuantError_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) (y d : ℝ) :
    ditherQuantError Δ y d ∈ Set.Ioc (-Δ / 2) (Δ / 2) := by
  rw [ditherQuantError_eq]; exact midriseStaircase_sub_mem_Ioc hΔ (y + d)

/-- For `0 < Δ`, `ditherQuantError Δ y d ∈ Set.Icc (-Δ / 2) (Δ / 2)` for all `y, d : ℝ`. -/
theorem ditherQuantError_mem_Icc {Δ : ℝ} (hΔ : 0 < Δ) (y d : ℝ) :
    ditherQuantError Δ y d ∈ Set.Icc (-Δ / 2) (Δ / 2) :=
  Set.Ioc_subset_Icc_self (ditherQuantError_mem_Ioc hΔ y d)

/-- Uniform magnitude bound `|ditherQuantError Δ y d| ≤ Δ / 2` for `0 < Δ`. -/
theorem abs_ditherQuantError_le {Δ : ℝ} (hΔ : 0 < Δ) (y d : ℝ) :
    |ditherQuantError Δ y d| ≤ Δ / 2 := by
  rw [ditherQuantError_eq]; exact abs_midriseStaircase_sub_le hΔ (y + d)

/-- Symmetric scalar clipping operator `max (-L) (min L x)` onto `[-L, L]`. -/
def symmetricClamp (L x : ℝ) : ℝ := max (-L) (min L x)

/-- Definitional unfolding of `PaperLib.InformationTheory.symmetricClamp`. -/
theorem symmetricClamp_def (L x : ℝ) : symmetricClamp L x = max (-L) (min L x) := by
  unfold symmetricClamp; rfl

@[simp, grind =] theorem symmetricClamp_of_mem_Icc {L x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    symmetricClamp L x = x := by rw [symmetricClamp_def, min_eq_right hx.2, max_eq_right hx.1]

/-- For `0 ≤ L`, `symmetricClamp L x ∈ Set.Icc (-L) L`. -/
theorem symmetricClamp_mem_Icc {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    symmetricClamp L x ∈ Set.Icc (-L) L := by
  rw [symmetricClamp_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `symmetricClamp L` is Borel-measurable. -/
@[fun_prop] theorem measurable_symmetricClamp (L : ℝ) : Measurable (symmetricClamp L) := by
  unfold symmetricClamp; exact measurable_const.max (measurable_const.min measurable_id)

/-- Symmetric `b`-bit saturating midrise quantizer with overload level `ζ` and step
`Δ = 2 * ζ / 2 ^ b`. -/
def saturatingMidriseQuantizer (b : ℕ) (ζ z : ℝ) : ℝ :=
  max (-ζ + ζ / 2 ^ b) (min (ζ - ζ / 2 ^ b) (midriseStaircase (2 * ζ / 2 ^ b) z))

/-- Definitional unfolding of `PaperLib.InformationTheory.saturatingMidriseQuantizer`. -/
theorem saturatingMidriseQuantizer_def (b : ℕ) (ζ z : ℝ) :
    saturatingMidriseQuantizer b ζ z =
      max (-ζ + ζ / 2 ^ b) (min (ζ - ζ / 2 ^ b) (midriseStaircase (2 * ζ / 2 ^ b) z)) := by
  unfold saturatingMidriseQuantizer; rfl

/-- `saturatingMidriseQuantizer b ζ` is Borel-measurable. -/
@[fun_prop] theorem measurable_saturatingMidriseQuantizer (b : ℕ) (ζ : ℝ) :
    Measurable (saturatingMidriseQuantizer b ζ) := by
  unfold saturatingMidriseQuantizer
  exact measurable_const.max (measurable_const.min (measurable_midriseStaircase _))

/-- Exact cascade decomposition of `saturatingMidriseQuantizer b ζ` as `midriseStaircase` followed
by `symmetricClamp (ζ - ζ / 2 ^ b)`. -/
theorem saturatingMidriseQuantizer_eq_clamp_comp (b : ℕ) (ζ : ℝ) :
    saturatingMidriseQuantizer b ζ =
      symmetricClamp (ζ - ζ / 2 ^ b) ∘ midriseStaircase (2 * ζ / 2 ^ b) := by
  ext z; simp only [Function.comp_apply, saturatingMidriseQuantizer_def, symmetricClamp_def]
  congr 1; ring

private lemma pow_two_pred_mul_two {b : ℕ} (hb : 1 ≤ b) :
    (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ b := by
  conv_rhs => rw [← Nat.sub_add_cancel hb, pow_succ]

/-- Output bounds `saturatingMidriseQuantizer b ζ z ∈ [-ζ + ζ / 2 ^ b, ζ - ζ / 2 ^ b]`. -/
theorem saturatingMidriseQuantizer_mem_Icc {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ} (hζ : 0 ≤ ζ) (z : ℝ) :
    saturatingMidriseQuantizer b ζ z ∈ Set.Icc (-ζ + ζ / 2 ^ b) (ζ - ζ / 2 ^ b) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ b :=
    (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hb)
  have hhalf : ζ / 2 ^ b ≤ ζ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hmem := symmetricClamp_mem_Icc (sub_nonneg.mpr hhalf) (midriseStaircase (2 * ζ / 2 ^ b) z)
  rw [saturatingMidriseQuantizer_eq_clamp_comp, Function.comp_apply]
  exact ⟨by linarith [hmem.1], hmem.2⟩

/-- On the non-overload interval `Set.Ico (-ζ) ζ` (`1 ≤ b`, `0 < ζ`), `saturatingMidriseQuantizer`
agrees identically with `midriseStaircase (2 * ζ / 2 ^ b)`. -/
theorem saturatingMidriseQuantizer_eq_midriseStaircase_of_mem_Ico {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    (hζ : 0 < ζ) {z : ℝ} (hz : z ∈ Set.Ico (-ζ) ζ) :
    saturatingMidriseQuantizer b ζ z = midriseStaircase (2 * ζ / 2 ^ b) z := by
  set Δ : ℝ := 2 * ζ / 2 ^ b
  set M : ℤ := (2 : ℤ) ^ (b - 1)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hΔ : 0 < Δ := div_pos (by linarith) hpow
  have hMΔ : (M : ℝ) * Δ = ζ := by
    have hMc : (M : ℝ) = (2 : ℝ) ^ (b - 1) := by dsimp [M]; push_cast; rfl
    rw [hMc]; dsimp [Δ]; field_simp [hpow.ne']; rw [← pow_two_pred_mul_two hb]
  have hk_lo : -M ≤ ⌊z / Δ⌋ := Int.le_floor.mpr (by
    push_cast; rw [le_div_iff₀ hΔ, neg_mul, hMΔ]; exact hz.1)
  have hk_hi : ⌊z / Δ⌋ < M := Int.floor_lt.mpr (by
    rw [div_lt_iff₀ hΔ, hMΔ]; exact hz.2)
  have hk_lo_r : (-M : ℝ) ≤ (⌊z / Δ⌋ : ℝ) := by exact_mod_cast hk_lo
  have hk_hi_r : (⌊z / Δ⌋ : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast (by omega : ⌊z / Δ⌋ ≤ M - 1)
  have hΔ_half : Δ / 2 = ζ / 2 ^ b := by dsimp [Δ]; ring
  have hlo : -(ζ - ζ / 2 ^ b) ≤ midriseStaircase Δ z := by
    rw [midriseStaircase_def, ← hΔ_half, ← hMΔ]; nlinarith
  have hhi : midriseStaircase Δ z ≤ ζ - ζ / 2 ^ b := by
    rw [midriseStaircase_def, ← hΔ_half, ← hMΔ]; nlinarith
  rw [saturatingMidriseQuantizer_eq_clamp_comp, Function.comp_apply,
    symmetricClamp_of_mem_Icc ⟨hlo, hhi⟩]

/-- For `1 ≤ b` and `0 < ζ`, every output of `saturatingMidriseQuantizer b ζ` belongs to the
`2 ^ b`-element reconstruction alphabet `{(k + 1 / 2) * Δ | -2 ^ (b - 1) ≤ k < 2 ^ (b - 1)}`. -/
theorem saturatingMidriseQuantizer_mem_reconstructionLevels {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    (hζ : 0 < ζ) (z : ℝ) :
    ∃ k : ℤ, -((2 : ℤ) ^ (b - 1)) ≤ k ∧ k < (2 : ℤ) ^ (b - 1) ∧
      saturatingMidriseQuantizer b ζ z = ((k : ℝ) + 1 / 2) * (2 * ζ / 2 ^ b) := by
  set Δ : ℝ := 2 * ζ / 2 ^ b
  set M : ℤ := (2 : ℤ) ^ (b - 1)
  have hM_pos : 0 < M := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hΔ : 0 < Δ := div_pos (by linarith) hpow
  have hMΔ : (M : ℝ) * Δ = ζ := by
    have hMc : (M : ℝ) = (2 : ℝ) ^ (b - 1) := by dsimp [M]; push_cast; rfl
    rw [hMc]; dsimp [Δ]; field_simp [hpow.ne']; rw [← pow_two_pred_mul_two hb]
  have hΔ_half : Δ / 2 = ζ / 2 ^ b := by dsimp [Δ]; ring
  have hbot : -ζ + ζ / 2 ^ b = ((-M : ℝ) + 1 / 2) * Δ := by rw [← hΔ_half, ← hMΔ]; ring
  have htop : ζ - ζ / 2 ^ b = (((M - 1 : ℤ) : ℝ) + 1 / 2) * Δ := by
    push_cast; rw [← hΔ_half, ← hMΔ]; ring
  have hbot_le_top : -ζ + ζ / 2 ^ b ≤ ζ - ζ / 2 ^ b := by
    rw [hbot, htop]
    have hle : (-M : ℝ) ≤ ((M - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : -M ≤ M - 1)
    nlinarith
  set k := ⌊z / Δ⌋
  by_cases hk_lt : k < -M
  · refine ⟨-M, le_refl _, by omega, ?_⟩
    have hle : midriseStaircase Δ z ≤ -ζ + ζ / 2 ^ b := by
      rw [midriseStaircase_def, hbot]
      have hkr : (k : ℝ) ≤ (-M : ℝ) := by exact_mod_cast hk_lt.le
      nlinarith
    rw [saturatingMidriseQuantizer_def, min_eq_right (hle.trans hbot_le_top), max_eq_left hle,
      hbot, Int.cast_neg]
  · by_cases hk_ge : M ≤ k
    · refine ⟨M - 1, by omega, by omega, ?_⟩
      have hge : ζ - ζ / 2 ^ b ≤ midriseStaircase Δ z := by
        rw [midriseStaircase_def, htop]
        have hkr : (((M - 1 : ℤ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ k)
        nlinarith
      rw [saturatingMidriseQuantizer_def, min_eq_left hge, max_eq_right hbot_le_top, htop]
    · refine ⟨k, by omega, by omega, ?_⟩
      have hk1 : (-M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk_lt)
      have hk2 : (k : ℝ) ≤ (((M - 1 : ℤ) : ℝ)) := by exact_mod_cast (by omega : k ≤ M - 1)
      have hlo : -ζ + ζ / 2 ^ b ≤ midriseStaircase Δ z := by
        rw [midriseStaircase_def, hbot]; nlinarith
      have hhi : midriseStaircase Δ z ≤ ζ - ζ / 2 ^ b := by
        rw [midriseStaircase_def, htop]; nlinarith
      rw [saturatingMidriseQuantizer_def, min_eq_right hhi, max_eq_right hlo, midriseStaircase_def]

/-- Range inclusion form of `saturatingMidriseQuantizer_mem_reconstructionLevels`. -/
theorem range_saturatingMidriseQuantizer_subset {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ} (hζ : 0 < ζ) :
    Set.range (saturatingMidriseQuantizer b ζ) ⊆
      {w : ℝ | ∃ k : ℤ, -((2 : ℤ) ^ (b - 1)) ≤ k ∧ k < (2 : ℤ) ^ (b - 1) ∧
        w = ((k : ℝ) + 1 / 2) * (2 * ζ / 2 ^ b)} := by
  rintro _ ⟨z, rfl⟩; exact saturatingMidriseQuantizer_mem_reconstructionLevels hb hζ z

/-- Coordinatewise multichannel midrise uniform staircase quantizer on `ι → ℝ`. -/
def vecMidriseStaircase {ι : Type*} (Δ : ℝ) (z : ι → ℝ) : ι → ℝ := fun i ↦ midriseStaircase Δ (z i)

/-- Definitional unfolding of `PaperLib.InformationTheory.vecMidriseStaircase`. -/
theorem vecMidriseStaircase_def {ι : Type*} (Δ : ℝ) (z : ι → ℝ) :
    vecMidriseStaircase Δ z = fun i ↦ midriseStaircase Δ (z i) := by
  unfold vecMidriseStaircase; rfl

@[simp, grind =] theorem vecMidriseStaircase_apply {ι : Type*} (Δ : ℝ) (z : ι → ℝ) (i : ι) :
    vecMidriseStaircase Δ z i = midriseStaircase Δ (z i) := by unfold vecMidriseStaircase; rfl

/-- `vecMidriseStaircase Δ` is product-measurable on `ι → ℝ`. -/
@[fun_prop] theorem measurable_vecMidriseStaircase {ι : Type*} (Δ : ℝ) :
    Measurable (vecMidriseStaircase (ι := ι) Δ) :=
  Measurable.of_eval fun i ↦ (measurable_midriseStaircase Δ).comp (measurable_pi_apply i)

/-- Coordinatewise multichannel `b`-bit saturating midrise quantizer on `ι → ℝ`. -/
def vecSaturatingMidriseQuantizer {ι : Type*} (b : ℕ) (ζ : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ saturatingMidriseQuantizer b ζ (z i)

/-- Definitional unfolding of `PaperLib.InformationTheory.vecSaturatingMidriseQuantizer`. -/
theorem vecSaturatingMidriseQuantizer_def {ι : Type*} (b : ℕ) (ζ : ℝ) (z : ι → ℝ) :
    vecSaturatingMidriseQuantizer b ζ z = fun i ↦ saturatingMidriseQuantizer b ζ (z i) := by
  unfold vecSaturatingMidriseQuantizer; rfl

@[simp, grind =]
theorem vecSaturatingMidriseQuantizer_apply {ι : Type*} (b : ℕ) (ζ : ℝ) (z : ι → ℝ) (i : ι) :
    vecSaturatingMidriseQuantizer b ζ z i = saturatingMidriseQuantizer b ζ (z i) := by
  unfold vecSaturatingMidriseQuantizer; rfl

/-- `vecSaturatingMidriseQuantizer b ζ` is product-measurable on `ι → ℝ`. -/
@[fun_prop] theorem measurable_vecSaturatingMidriseQuantizer {ι : Type*} (b : ℕ) (ζ : ℝ) :
    Measurable (vecSaturatingMidriseQuantizer (ι := ι) b ζ) :=
  Measurable.of_eval fun i ↦
    (measurable_saturatingMidriseQuantizer b ζ).comp (measurable_pi_apply i)

/-- Coordinatewise multichannel subtractive dithered quantizer on `ι → ℝ`. -/
def vecSubtractiveDitherQuantizer {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) : ι → ℝ :=
  fun i ↦ subtractiveDitherQuantizer Δ (y i) (d i)

/-- Definitional unfolding of `PaperLib.InformationTheory.vecSubtractiveDitherQuantizer`. -/
theorem vecSubtractiveDitherQuantizer_def {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) :
    vecSubtractiveDitherQuantizer Δ y d = fun i ↦ subtractiveDitherQuantizer Δ (y i) (d i) := by
  unfold vecSubtractiveDitherQuantizer; rfl

@[simp, grind =]
theorem vecSubtractiveDitherQuantizer_apply {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) (i : ι) :
    vecSubtractiveDitherQuantizer Δ y d i = subtractiveDitherQuantizer Δ (y i) (d i) := by
  unfold vecSubtractiveDitherQuantizer; rfl

/-- Joint product measurability of `(y, d) ↦ vecSubtractiveDitherQuantizer Δ y d`. -/
@[fun_prop] theorem measurable_vecSubtractiveDitherQuantizer {ι : Type*} (Δ : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ vecSubtractiveDitherQuantizer Δ p.1 p.2) :=
  Measurable.of_eval fun i ↦
    (((measurable_midriseStaircase Δ).comp
      (((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd))).sub
      ((measurable_pi_apply i).comp measurable_snd))

/-- Coordinatewise multichannel subtractive dither quantization error on `ι → ℝ`. -/
def vecDitherQuantError {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) : ι → ℝ :=
  fun i ↦ ditherQuantError Δ (y i) (d i)

/-- Definitional unfolding of `PaperLib.InformationTheory.vecDitherQuantError`. -/
theorem vecDitherQuantError_def {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) :
    vecDitherQuantError Δ y d = fun i ↦ ditherQuantError Δ (y i) (d i) := by
  unfold vecDitherQuantError; rfl

@[simp, grind =] theorem vecDitherQuantError_apply {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) (i : ι) :
    vecDitherQuantError Δ y d i = ditherQuantError Δ (y i) (d i) := by
  unfold vecDitherQuantError; rfl

/-- Vector sum identity `vecDitherQuantError Δ y d = vecMidriseStaircase Δ (y + d) - (y + d)`. -/
theorem vecDitherQuantError_eq {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) :
    vecDitherQuantError Δ y d = vecMidriseStaircase Δ (y + d) - (y + d) := by
  ext i; rw [vecDitherQuantError_apply, Pi.sub_apply, vecMidriseStaircase_apply, Pi.add_apply,
    ditherQuantError_eq]

/-- Vector reconstruction identity
`vecSubtractiveDitherQuantizer Δ y d - y = vecDitherQuantError Δ y d`. -/
theorem vecSubtractiveDitherQuantizer_sub_eq {ι : Type*} (Δ : ℝ) (y d : ι → ℝ) :
    vecSubtractiveDitherQuantizer Δ y d - y = vecDitherQuantError Δ y d := by
  ext i; rw [Pi.sub_apply, vecSubtractiveDitherQuantizer_apply, vecDitherQuantError_apply,
    ditherQuantError_def]

private lemma measurable_comp_vecDitherQuantError {Ω ι : Type*} [MeasurableSpace Ω] (Δ : ℝ)
    {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d) :
    Measurable (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) :=
  Measurable.of_eval fun i ↦ measurable_comp_ditherQuantError Δ
    ((measurable_pi_apply i).comp hy) ((measurable_pi_apply i).comp hd)

/-- Joint product measurability of `(y, d) ↦ vecDitherQuantError Δ y d`. -/
@[fun_prop] theorem measurable_vecDitherQuantError {ι : Type*} (Δ : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ vecDitherQuantError Δ p.1 p.2) :=
  measurable_comp_vecDitherQuantError Δ measurable_fst measurable_snd

end MidriseAndSaturation

/-! ### 2. Schuchman's Condition and Fourier--Haar Equivalence on `AddCircle Δ` -/

section SchuchmanFourierHaar

/-- **Schuchman's condition**: `0 < Δ`, `μ` is a probability measure on `ℝ`, and `charFun μ`
vanishes at every nonzero integer multiple `l * (2 * π / Δ)` (`l ≠ 0`). -/
def SatisfiesSchuchmanCondition (Δ : ℝ) (μ : Measure ℝ) : Prop :=
  0 < Δ ∧ IsProbabilityMeasure μ ∧
    ∀ l : ℤ, l ≠ 0 → MeasureTheory.charFun μ ((l : ℝ) * (2 * Real.pi / Δ)) = 0

/-- Definitional unfolding of `PaperLib.InformationTheory.SatisfiesSchuchmanCondition`. -/
theorem satisfiesSchuchmanCondition_def (Δ : ℝ) (μ : Measure ℝ) :
    SatisfiesSchuchmanCondition Δ μ =
      (0 < Δ ∧ IsProbabilityMeasure μ ∧
        ∀ l : ℤ, l ≠ 0 → MeasureTheory.charFun μ ((l : ℝ) * (2 * Real.pi / Δ)) = 0) := by
  unfold SatisfiesSchuchmanCondition; rfl

@[grind =] theorem satisfiesSchuchmanCondition_iff (Δ : ℝ) (μ : Measure ℝ) :
    SatisfiesSchuchmanCondition Δ μ ↔
      0 < Δ ∧ IsProbabilityMeasure μ ∧
        ∀ l : ℤ, l ≠ 0 → MeasureTheory.charFun μ ((l : ℝ) * (2 * Real.pi / Δ)) = 0 := by
  rw [satisfiesSchuchmanCondition_def]

/-- Step-size positivity from `SatisfiesSchuchmanCondition Δ μ`. -/
theorem SatisfiesSchuchmanCondition.pos {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) : 0 < Δ := h.1

/-- Probability-measure witness from `SatisfiesSchuchmanCondition Δ μ`. -/
theorem SatisfiesSchuchmanCondition.isProbabilityMeasure {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) : IsProbabilityMeasure μ := h.2.1

/-- Spectral null property from `SatisfiesSchuchmanCondition Δ μ`. -/
theorem SatisfiesSchuchmanCondition.charFun_eq_zero {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) {l : ℤ} (hl : l ≠ 0) :
    MeasureTheory.charFun μ ((l : ℝ) * (2 * Real.pi / Δ)) = 0 := h.2.2 l hl

private lemma integral_fourier_haarAddCircle_eq {Δ : ℝ} [hΔ : Fact (0 < Δ)] (l : ℤ) :
    ∫ z : AddCircle Δ, _root_.fourier l z ∂(@AddCircle.haarAddCircle Δ hΔ) =
      if l = 0 then 1 else 0 := by
  by_cases hl : l = 0
  · subst hl; simp
  · simp only [hl, ↓reduceIte]
    set ν := @AddCircle.haarAddCircle Δ hΔ
    let c : AddCircle Δ := ↑(Δ / 2 / (l : ℝ))
    have hshift : ∫ z : AddCircle Δ, _root_.fourier l (z + c) ∂ν =
        ∫ z : AddCircle Δ, _root_.fourier l z ∂ν :=
      integral_add_right_eq_self (fun z : AddCircle Δ ↦ _root_.fourier l z) c
    have hfun : (fun z : AddCircle Δ ↦ _root_.fourier l (z + c)) =
        fun z : AddCircle Δ ↦ -(_root_.fourier l z) :=
      funext fun z ↦ _root_.fourier_add_half_inv_index hl hΔ.out z
    exact CharZero.eq_neg_self_iff.mp (hshift.symm.trans (by rw [hfun, integral_neg]))

private lemma integral_fourier_map_mk_eq_charFun {Δ : ℝ} (μ : Measure ℝ) (l : ℤ) :
    ∫ z : AddCircle Δ, _root_.fourier l z ∂(μ.map ((↑) : ℝ → AddCircle Δ)) =
      MeasureTheory.charFun μ ((l : ℝ) * (2 * Real.pi / Δ)) := by
  rw [integral_map AddCircle.measurable_mk'.aemeasurable
    (_root_.fourier l).continuous.aestronglyMeasurable, MeasureTheory.charFun_apply_real]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [_root_.fourier_coe_apply]; congr 1; push_cast; ring

/-- Under `SatisfiesSchuchmanCondition Δ μ` (`[Fact (0 < Δ)]`), every exponential Fourier mode
has the same integral against `μ.map (↑)` as against `AddCircle.haarAddCircle`. -/
theorem SatisfiesSchuchmanCondition.integral_fourier_map_addCircle {Δ : ℝ} [hΔ : Fact (0 < Δ)]
    {μ : Measure ℝ} (h : SatisfiesSchuchmanCondition Δ μ) (l : ℤ) :
    ∫ z : AddCircle Δ, _root_.fourier l z ∂(μ.map ((↑) : ℝ → AddCircle Δ)) =
      ∫ z : AddCircle Δ, _root_.fourier l z ∂(@AddCircle.haarAddCircle Δ hΔ) := by
  have := h.isProbabilityMeasure
  rw [integral_fourier_map_mk_eq_charFun, integral_fourier_haarAddCircle_eq]
  by_cases hl : l = 0
  · subst hl; simp [MeasureTheory.charFun_zero]
  · simp [hl, h.charFun_eq_zero hl]

private lemma ext_probMeasure_addCircle_of_forall_fourier {Δ : ℝ} [hΔ : Fact (0 < Δ)]
    {ν₁ ν₂ : Measure (AddCircle Δ)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hfourier : ∀ l : ℤ, ∫ z : AddCircle Δ, _root_.fourier l z ∂ν₁ =
      ∫ z : AddCircle Δ, _root_.fourier l z ∂ν₂) :
    ν₁ = ν₂ := by
  have hint_cont : ∀ (ν : Measure (AddCircle Δ)) [IsProbabilityMeasure ν] (f : C(AddCircle Δ, ℂ)),
      Integrable (fun z ↦ f z) ν := fun _ _ f ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (@_root_.fourier Δ)),
      ∫ z : AddCircle Δ, g z ∂ν₁ = ∫ z : AddCircle Δ, g z ∂ν₂ := by
    intro g hg; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hg
    · rintro _ ⟨l, rfl⟩; exact hfourier l
    · intro f₁ f₂ _ _ ih₁ ih₂
      change ∫ z, (f₁ z + f₂ z) ∂ν₁ = ∫ z, (f₁ z + f₂ z) ∂ν₂
      rw [integral_add (hint_cont ν₁ f₁) (hint_cont ν₁ f₂),
        integral_add (hint_cont ν₂ f₁) (hint_cont ν₂ f₂), ih₁, ih₂]
    · intro c f _ ih
      change ∫ z, c • f z ∂ν₁ = ∫ z, c • f z ∂ν₂
      rw [integral_smul, integral_smul, ih]
  have hcont_complex : ∀ f : C(AddCircle Δ, ℂ),
      ∫ z : AddCircle Δ, f z ∂ν₁ = ∫ z : AddCircle Δ, f z ∂ν₂ := by
    intro f
    have hdense : Dense (Submodule.span ℂ (Set.range (@_root_.fourier Δ)) :
        Set C(AddCircle Δ, ℂ)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (@_root_.span_fourier_closure_eq_top Δ hΔ)
    apply eq_of_sub_eq_zero; rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hfg
    have hpt : ∀ z : AddCircle Δ, ‖f z - g z‖ ≤ ε / 2 := fun z ↦
      (ContinuousMap.norm_coe_le_norm (f - g) z).trans hfg.le
    have hint_diff : ∀ (ν : Measure (AddCircle Δ)) [IsProbabilityMeasure ν],
        ‖(∫ z, f z ∂ν) - ∫ z, g z ∂ν‖ ≤ ε / 2 := fun ν _ ↦ by
      rw [← integral_sub (hint_cont ν f) (hint_cont ν g)]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono (((hint_cont ν f).sub (hint_cont ν g)).norm) (integrable_const _) hpt).trans
          (by simp))
    calc ‖(∫ z, f z ∂ν₁) - ∫ z, f z ∂ν₂‖
        = ‖((∫ z, f z ∂ν₁) - ∫ z, g z ∂ν₁) + ((∫ z, g z ∂ν₂) - ∫ z, f z ∂ν₂)‖ := by
          rw [hspan g hg_mem]; ring_nf
      _ ≤ ‖(∫ z, f z ∂ν₁) - ∫ z, g z ∂ν₁‖ + ‖(∫ z, f z ∂ν₂) - ∫ z, g z ∂ν₂‖ := by
          simpa [norm_sub_rev (∫ z, g z ∂ν₂)] using
            norm_add_le ((∫ z, f z ∂ν₁) - ∫ z, g z ∂ν₁) ((∫ z, g z ∂ν₂) - ∫ z, f z ∂ν₂)
      _ ≤ ε / 2 + ε / 2 := add_le_add (hint_diff ν₁) (hint_diff ν₂)
      _ = ε := add_halves ε
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ ?_
  have heq := hcont_complex ⟨fun z ↦ (h z : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
  change (∫ z, ((h z : ℝ) : ℂ) ∂ν₁) = ∫ z, ((h z : ℝ) : ℂ) ∂ν₂ at heq
  rw [integral_complex_ofReal, integral_complex_ofReal] at heq
  exact Complex.ofReal_injective heq

/-- **Fourier--Haar theorem on `AddCircle Δ`**: `SatisfiesSchuchmanCondition Δ μ` implies
`μ.map (↑ : ℝ → AddCircle Δ) = AddCircle.haarAddCircle`. -/
theorem SatisfiesSchuchmanCondition.map_addCircle_eq_haarAddCircle {Δ : ℝ} [hΔ : Fact (0 < Δ)]
    {μ : Measure ℝ} (h : SatisfiesSchuchmanCondition Δ μ) :
    μ.map ((↑) : ℝ → AddCircle Δ) = @AddCircle.haarAddCircle Δ hΔ := by
  have := h.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map ((↑) : ℝ → AddCircle Δ)) :=
    (Measure.isProbabilityMeasure_map_iff AddCircle.measurable_mk'.aemeasurable).mpr inferInstance
  exact ext_probMeasure_addCircle_of_forall_fourier h.integral_fourier_map_addCircle

/-- Quotient characterization: for `0 < Δ` (`[Fact (0 < Δ)]`), `SatisfiesSchuchmanCondition Δ μ`
holds iff `μ.map (↑ : ℝ → AddCircle Δ) = AddCircle.haarAddCircle`. -/
theorem satisfiesSchuchmanCondition_iff_map_addCircle_eq_haarAddCircle {Δ : ℝ} [hΔ : Fact (0 < Δ)]
    (μ : Measure ℝ) :
    SatisfiesSchuchmanCondition Δ μ ↔
      μ.map ((↑) : ℝ → AddCircle Δ) = @AddCircle.haarAddCircle Δ hΔ := by
  refine ⟨fun h ↦ h.map_addCircle_eq_haarAddCircle, fun hmap ↦ ?_⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    have huniv : (μ.map ((↑) : ℝ → AddCircle Δ)) Set.univ = 1 := by rw [hmap, measure_univ]
    rwa [Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ, Set.preimage_univ] at huniv⟩
  refine (satisfiesSchuchmanCondition_iff Δ μ).mpr ⟨hΔ.out, hprob, fun l hl ↦ ?_⟩
  rw [← integral_fourier_map_mk_eq_charFun, hmap, integral_fourier_haarAddCircle_eq]; simp [hl]

/-- Schuchman's condition is preserved under deterministic shifts `d ↦ y₀ + d`. -/
theorem SatisfiesSchuchmanCondition.map_const_add {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) (y₀ : ℝ) :
    SatisfiesSchuchmanCondition Δ (μ.map (fun d : ℝ ↦ y₀ + d)) := by
  let hΔ : Fact (0 < Δ) := ⟨h.pos⟩
  rw [satisfiesSchuchmanCondition_iff_map_addCircle_eq_haarAddCircle,
    Measure.map_map AddCircle.measurable_mk' (measurable_const_add y₀)]
  have hcomp : (((↑) : ℝ → AddCircle Δ) ∘ fun d : ℝ ↦ y₀ + d) =
      (fun z : AddCircle Δ ↦ (y₀ : AddCircle Δ) + z) ∘ ((↑) : ℝ → AddCircle Δ) := by
    ext d; simp [QuotientAddGroup.mk_add]
  rw [hcomp, ← Measure.map_map (measurable_const_add _) AddCircle.measurable_mk',
    h.map_addCircle_eq_haarAddCircle]
  exact map_add_left_eq_self (@AddCircle.haarAddCircle Δ hΔ) (y₀ : AddCircle Δ)

/-- Conditioning Lebesgue measure on `[-Δ / 2, Δ / 2]` equals
`TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)`. -/
theorem cond_volume_Icc_eq_uniformMeasure (Δ : ℝ) :
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-Δ / 2) (Δ / 2)) =
      TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- Conditioning Lebesgue measure on `[-Δ / 2, Δ / 2] ^ ι` (`[Fintype ι]`, `0 < Δ`) equals
`Measure.pi (fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))`. -/
theorem cond_volume_pi_Icc_eq_pi_uniformMeasure {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ) :
    ProbabilityTheory.cond (volume : Measure (ι → ℝ))
        (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-Δ / 2) (Δ / 2)) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  have hvol_box : (volume : Measure (ι → ℝ))
      (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-Δ / 2) (Δ / 2)) = ∏ _ : ι, ENNReal.ofReal Δ := by
    rw [MeasureTheory.volume_pi_pi]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.volume_Icc, show Δ / 2 - -Δ / 2 = Δ by ring]
  have hvol_inter : (volume : Measure (ι → ℝ))
      ((Set.pi Set.univ fun _ : ι ↦ Set.Icc (-Δ / 2) (Δ / 2)) ∩ Set.pi Set.univ t) =
      ∏ i : ι, volume (t i ∩ Set.Ioc (-Δ / 2) (Δ / 2)) := by
    rw [← Set.pi_inter_distrib, MeasureTheory.volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Set.inter_comm, ← Measure.restrict_apply (ht i),
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, Measure.restrict_apply (ht i)]
  rw [hvol_box, hvol_inter,
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr ENNReal.ofReal_ne_top),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.uniformMeasure_apply, show Δ / 2 - -Δ / 2 = Δ by ring]

private def circleSawtooth {Δ : ℝ} [Fact (0 < Δ)] (w : AddCircle Δ) : ℝ :=
  Δ / 2 - (AddCircle.equivIco Δ 0 w : ℝ)

private lemma measurable_circleSawtooth {Δ : ℝ} [Fact (0 < Δ)] :
    Measurable (@circleSawtooth Δ _) :=
  measurable_const.sub (measurable_subtype_coe.comp (AddCircle.measurableEquivIco Δ 0).measurable)

private lemma circleSawtooth_coe_eq {Δ : ℝ} [hΔ : Fact (0 < Δ)] (z : ℝ) :
    circleSawtooth (z : AddCircle Δ) = midriseStaircase Δ z - z := by
  let rsub := AddCircle.equivIco Δ 0 (z : AddCircle Δ)
  have hr_mem : (rsub : ℝ) ∈ Set.Ico (0 : ℝ) Δ := by simpa only [zero_add] using rsub.2
  have hcoe : ((rsub : ℝ) : AddCircle Δ) = (z : AddCircle Δ) :=
    (AddCircle.equivIco Δ 0).symm_apply_apply (z : AddCircle Δ)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  have hz_eq : z = (rsub : ℝ) + (k : ℝ) * Δ := by
    have hk' : (k : ℝ) * Δ = -(rsub : ℝ) + z := by simpa [zsmul_eq_mul] using hk
    linarith
  have hr_mid : midriseStaircase Δ (rsub : ℝ) = Δ / 2 := by
    have h := midriseStaircase_eq_of_mem_Ico hΔ.out (k := 0) (z := (rsub : ℝ))
      (by simpa using hr_mem)
    linarith [show ((0 : ℤ) : ℝ) = 0 by simp, h]
  conv_rhs => rw [hz_eq, midriseStaircase_add_int_mul hΔ.out.ne', hr_mid]
  rw [circleSawtooth]; ring

private lemma map_circleSawtooth_haarAddCircle {Δ : ℝ} [hΔ : Fact (0 < Δ)] :
    (@AddCircle.haarAddCircle Δ hΔ).map circleSawtooth =
      TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  have hΔ_pos : 0 < Δ := hΔ.out
  have hmp := AddCircle.measurePreserving_mk Δ 0
  rw [zero_add] at hmp
  have hvol_eq : (volume : Measure (AddCircle Δ)) =
      (volume.restrict (Set.Ico 0 Δ)).map ((↑) : ℝ → AddCircle Δ) := by
    rw [← hmp.map_eq, Measure.restrict_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)]
  have hhaar : (@AddCircle.haarAddCircle Δ hΔ) =
      (ENNReal.ofReal Δ)⁻¹ • (volume : Measure (AddCircle Δ)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hΔ_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hhaar, hvol_eq, Measure.map_smul _ measurable_circleSawtooth.aemeasurable,
    Measure.map_map measurable_circleSawtooth AddCircle.measurable_mk']
  have hcongr :
      (circleSawtooth (Δ := Δ) ∘ ((↑) : ℝ → AddCircle Δ)) =ᵐ[volume.restrict (Set.Ico 0 Δ)]
        fun z : ℝ ↦ Δ / 2 - z := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    simp only [Function.comp_apply, circleSawtooth_coe_eq]
    have hmid := midriseStaircase_eq_of_mem_Ico hΔ_pos (k := 0) (z := z) (by simpa using hz)
    linarith [show ((0 : ℤ) : ℝ) = 0 by simp, hmid]
  rw [Measure.map_congr hcongr]
  have hmeas_sub : Measurable (fun z : ℝ ↦ Δ / 2 - z) := measurable_const.sub measurable_id
  have hpre : (fun z : ℝ ↦ Δ / 2 - z) ⁻¹' Set.Ioc (-Δ / 2) (Δ / 2) = Set.Ico 0 Δ := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrefl : Measure.map (fun z : ℝ ↦ Δ / 2 - z) (volume : Measure ℝ) = volume := by
    have hfn : (fun z : ℝ ↦ Δ / 2 - z) = fun z : ℝ ↦ (-1 : ℝ) * z + Δ / 2 := by ext z; ring
    rw [hfn, TauCeti.map_volume_mul_add (by norm_num : (-1 : ℝ) ≠ 0) (Δ / 2)]
    norm_num
  rw [← hpre, ← Measure.restrict_map hmeas_sub measurableSet_Ioc, hrefl,
    TauCeti.Probability.uniformMeasure_eq_smul, show Δ / 2 - -Δ / 2 = Δ by ring]

/-- **Deterministic-input Schuchman lemma**: if `SatisfiesSchuchmanCondition Δ μ`, then for EVERY
`y₀ : ℝ`, `μ.map (fun d ↦ ditherQuantError Δ y₀ d)` is uniform on `[-Δ / 2, Δ / 2]`. -/
theorem SatisfiesSchuchmanCondition.map_ditherQuantError_const {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) (y₀ : ℝ) :
    μ.map (fun d : ℝ ↦ ditherQuantError Δ y₀ d) =
      TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  let hΔ : Fact (0 < Δ) := ⟨h.pos⟩
  have hmap := congrArg (Measure.map (circleSawtooth (Δ := Δ)))
    (h.map_const_add y₀).map_addCircle_eq_haarAddCircle
  rw [map_circleSawtooth_haarAddCircle,
    Measure.map_map measurable_circleSawtooth AddCircle.measurable_mk',
    Measure.map_map (measurable_circleSawtooth.comp AddCircle.measurable_mk')
      (measurable_const_add y₀)] at hmap
  convert hmap using 2; ext d
  simp only [Function.comp_apply, circleSawtooth_coe_eq, ditherQuantError_eq]

/-- Conditioned-Lebesgue form of `map_ditherQuantError_const` on `Set.Icc (-Δ / 2) (Δ / 2)`. -/
theorem SatisfiesSchuchmanCondition.map_ditherQuantError_const_eq_cond {Δ : ℝ} {μ : Measure ℝ}
    (h : SatisfiesSchuchmanCondition Δ μ) (y₀ : ℝ) :
    μ.map (fun d : ℝ ↦ ditherQuantError Δ y₀ d) =
      ProbabilityTheory.cond volume (Set.Icc (-Δ / 2) (Δ / 2)) := by
  rw [h.map_ditherQuantError_const y₀, cond_volume_Icc_eq_uniformMeasure]

end SchuchmanFourierHaar

/-! ### 3. Full Theorem QTSD: Scalar, Saturating, Multichannel, and Discrete-Time Processes -/

section TheoremQTSD

private lemma map_prod_eq_of_const_kernel_law {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → α} {D : Ω → β} {K : α → β → γ} {ν : Measure γ}
    [IsProbabilityMeasure ν] (hY : Measurable Y) (hD : Measurable D)
    (hK : Measurable (fun p : α × β ↦ K p.1 p.2)) (hind : Y ⟂ᵢ[P] D)
    (hlaw : ∀ y₀ : α, (P.map D).map (K y₀) = ν) :
    P.map (fun ω ↦ (K (Y ω) (D ω), Y ω)) = ν.prod (P.map Y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (Y ω, D ω)) = (P.map Y).prod (P.map D) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hD.aemeasurable).mp hind
  let Ψ : α × β → γ × α := fun p ↦ (K p.1 p.2, p.1)
  have hΨ : Measurable Ψ := hK.prodMk measurable_fst
  have hYD : Measurable (fun ω ↦ (Y ω, D ω)) := hY.prodMk hD
  have hcomp : P.map (fun ω ↦ (K (Y ω) (D ω), Y ω)) = ((P.map Y).prod (P.map D)).map Ψ := by
    rw [← hprod, Measure.map_map hΨ hYD]; rfl
  rw [hcomp]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hΨ (hA.prod hB), Measure.prod_apply (hΨ (hA.prod hB))]
  have hslice : ∀ y₀ : α,
      (P.map D) (Prod.mk y₀ ⁻¹' (Ψ ⁻¹' (A ×ˢ B))) = B.indicator (fun _ ↦ ν A) y₀ := fun y₀ ↦ by
    by_cases hy₀ : y₀ ∈ B
    · have hset : Prod.mk y₀ ⁻¹' (Ψ ⁻¹' (A ×ˢ B)) = K y₀ ⁻¹' A := by ext b; simp [Ψ, hy₀]
      have hKy₀ : Measurable (K y₀) := hK.comp (measurable_const.prodMk measurable_id)
      rw [hset, ← Measure.map_apply hKy₀ hA, hlaw y₀, Set.indicator_of_mem hy₀]
    · have hset : Prod.mk y₀ ⁻¹' (Ψ ⁻¹' (A ×ˢ B)) = ∅ := by ext b; simp [Ψ, hy₀]
      rw [hset, measure_empty, Set.indicator_of_notMem hy₀]
  simp_rw [hslice]
  rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]

private lemma fst_and_indep_of_map_prod_eq {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → γ} {Y : Ω → α}
    {ν : Measure γ} (hX : Measurable X) (hY : Measurable Y)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) = ν.prod (P.map Y)) :
    P.map X = ν ∧ (X ⟂ᵢ[P] Y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hlaw : P.map X = ν := by
    ext s hs
    have hpre : X ⁻¹' s = (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ Set.univ) := by ext ω; simp
    rw [Measure.map_apply hX hs, hpre, ← Measure.map_apply hXY (hs.prod MeasurableSet.univ),
      hjoint, Measure.prod_prod, measure_univ, mul_one]
  exact ⟨hlaw,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mpr (hlaw ▸ hjoint)⟩

/-- If `d₁` satisfies Schuchman's condition for `Δ` and `d₂` is independent of `d₁`, then `d₁ + d₂`
also satisfies Schuchman's condition for `Δ` (covering triangular and higher-order RPDF dithers). -/
theorem SatisfiesSchuchmanCondition.map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {d₁ d₂ : Ω → ℝ}
    (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) (hind : d₁ ⟂ᵢ[P] d₂)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d₁)) :
    SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d₁ ω + d₂ ω)) := by
  let hΔ : Fact (0 < Δ) := ⟨hsch.pos⟩
  have hsum : Measurable (fun ω ↦ d₁ ω + d₂ ω) := hd₁.add hd₂
  have hsum' : Measurable (fun ω ↦ d₂ ω + d₁ ω) := hd₂.add hd₁
  rw [satisfiesSchuchmanCondition_iff_map_addCircle_eq_haarAddCircle,
    Measure.map_map AddCircle.measurable_mk' hsum]
  have hK : Measurable (fun p : ℝ × ℝ ↦ ((p.1 + p.2 : ℝ) : AddCircle Δ)) :=
    AddCircle.measurable_mk'.comp (measurable_fst.add measurable_snd)
  have hjoint := map_prod_eq_of_const_kernel_law (K := fun y₀ z ↦ ((y₀ + z : ℝ) : AddCircle Δ))
    hd₂ hd₁ hK hind.symm fun y₀ ↦ by
      have hshift := (hsch.map_const_add y₀).map_addCircle_eq_haarAddCircle
      rw [Measure.map_map AddCircle.measurable_mk' (measurable_const_add y₀)] at hshift
      exact hshift
  have hfst := (fst_and_indep_of_map_prod_eq
    (AddCircle.measurable_mk'.comp hsum') hd₂ hjoint).1
  have hfun : (((↑) : ℝ → AddCircle Δ) ∘ fun ω ↦ d₁ ω + d₂ ω) =
      fun ω ↦ ((d₂ ω + d₁ ω : ℝ) : AddCircle Δ) := by ext ω; simp [add_comm]
  rw [hfun]; exact hfst

/-- **Schuchman's theorem (part 1 — statistical independence)**: for independent `y, d : Ω → ℝ`
with `SatisfiesSchuchmanCondition Δ (P.map d)`, `ω ↦ ditherQuantError Δ (y ω) (d ω)` is
statistically independent of `y`. -/
theorem SatisfiesSchuchmanCondition.indepFun_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) ⟂ᵢ[P] y := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [hsch.pos])
  exact (fst_and_indep_of_map_prod_eq (measurable_comp_ditherQuantError Δ hy hd) hy
    (map_prod_eq_of_const_kernel_law hy hd (measurable_ditherQuantError Δ) hind
      hsch.map_ditherQuantError_const)).2

/-- **Schuchman's theorem (part 2 — uniform marginal distribution)**: under the hypotheses of
Schuchman's theorem, `ω ↦ ditherQuantError Δ (y ω) (d ω)` has law
`TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)`. -/
theorem SatisfiesSchuchmanCondition.map_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    P.map (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) =
      TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [hsch.pos])
  exact (fst_and_indep_of_map_prod_eq (measurable_comp_ditherQuantError Δ hy hd) hy
    (map_prod_eq_of_const_kernel_law hy hd (measurable_ditherQuantError Δ) hind
      hsch.map_ditherQuantError_const)).1

/-- Conditioned-Lebesgue formulation of `map_ditherQuantError` on `Set.Icc (-Δ / 2) (Δ / 2)`. -/
theorem SatisfiesSchuchmanCondition.map_ditherQuantError_eq_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    P.map (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) =
      ProbabilityTheory.cond volume (Set.Icc (-Δ / 2) (Δ / 2)) := by
  rw [hsch.map_ditherQuantError hy hd hind, cond_volume_Icc_eq_uniformMeasure]

/-- `MeasureTheory.pdf.IsUniform` formulation of `map_ditherQuantError` on
`Set.Icc (-Δ / 2) (Δ / 2)`. -/
theorem SatisfiesSchuchmanCondition.isUniform_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ ditherQuantError Δ (y ω) (d ω))
      (Set.Icc (-Δ / 2) (Δ / 2)) P volume :=
  ⟨(measurable_comp_ditherQuantError Δ hy hd).aemeasurable,
    hsch.map_ditherQuantError_eq_cond hy hd hind⟩

/-- **Schuchman's theorem (part 3a — zero expectation)**:
`∫ ω, ditherQuantError Δ (y ω) (d ω) ∂P = 0`. -/
theorem SatisfiesSchuchmanCondition.integral_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    ∫ ω, ditherQuantError Δ (y ω) (d ω) ∂P = 0 := by
  have hint := integral_map (μ := P) (measurable_comp_ditherQuantError Δ hy hd).aemeasurable
    (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [hsch.map_ditherQuantError hy hd hind,
    TauCeti.Probability.integral_id_uniformMeasure (by linarith [hsch.pos])] at hint
  linarith [hint]

/-- **Schuchman's theorem (part 3b — variance `Δ ^ 2 / 12`)**:
`ProbabilityTheory.variance (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) P = Δ ^ 2 / 12`. -/
theorem SatisfiesSchuchmanCondition.variance_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hsch : SatisfiesSchuchmanCondition Δ (P.map d)) :
    ProbabilityTheory.variance (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) P = Δ ^ 2 / 12 := by
  have hvar := ProbabilityTheory.variance_map (μ := P) (X := id) aemeasurable_id
    (measurable_comp_ditherQuantError Δ hy hd).aemeasurable
  rw [Function.id_comp] at hvar
  rw [← hvar, hsch.map_ditherQuantError hy hd hind,
    TauCeti.Probability.variance_id_uniformMeasure (by linarith [hsch.pos])]
  ring

private lemma measure_add_eq_const_zero_of_indepFun_ac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (c : ℝ) :
    P {ω | y ω + d ω = c} = 0 := by
  have : IsProbabilityMeasure (P.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map d) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (y ω, d ω)) = (P.map y).prod (P.map d) :=
    (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hd.aemeasurable).mp hind
  let S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c}
  have hS : MeasurableSet S := (measurable_fst.add measurable_snd) (measurableSet_singleton c)
  have hpre : {ω | y ω + d ω = c} = (fun ω ↦ (y ω, d ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (hy.prodMk hd) hS, hprod, Measure.prod_apply hS]
  have hslice : ∀ y₀ : ℝ, (P.map d) (Prod.mk y₀ ⁻¹' S) = 0 := fun y₀ ↦ by
    have hset : Prod.mk y₀ ⁻¹' S = {c - y₀} := by
      ext d₀; simp only [S, Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset]; exact hac (@Real.volume_singleton (c - y₀))
  simp [hslice]

/-- **Non-overload almost-everywhere agreement for `b`-bit saturating quantization**: under `1 ≤ b`,
`0 < ζ`, `y ⟂ᵢ[P] d`, `P.map d ≪ volume`, and `∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ`, the `b`-bit
saturating subtractive dither error agrees `P`-a.e. with `ditherQuantError (2 * ζ / 2 ^ b)`. -/
theorem saturatingQuantError_ae_eq_ditherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ} (hζ : 0 < ζ)
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (hno_overload : ∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ) :
    (fun ω ↦ saturatingMidriseQuantizer b ζ (y ω + d ω) - d ω - y ω) =ᵐ[P]
      fun ω ↦ ditherQuantError (2 * ζ / 2 ^ b) (y ω) (d ω) := by
  have hne_top : ∀ᵐ ω ∂P, y ω + d ω ≠ ζ := by
    rw [ae_iff]
    simpa [Classical.not_not] using measure_add_eq_const_zero_of_indepFun_ac hy hd hind hac ζ
  filter_upwards [hno_overload, hne_top] with ω hmem hne
  rw [saturatingMidriseQuantizer_eq_midriseStaircase_of_mem_Ico hb hζ
      ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩,
    ← subtractiveDitherQuantizer_def, ← ditherQuantError_def]

private lemma pos_of_step_pos {b : ℕ} {ζ : ℝ} (h : 0 < 2 * ζ / 2 ^ b) : 0 < ζ := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hmul := mul_pos h hpow
  rw [div_mul_cancel₀ _ hpow.ne'] at hmul; linarith

/-- **Saturating Schuchman theorem (statistical independence)**: under `1 ≤ b`, `P.map d ≪ volume`,
`SatisfiesSchuchmanCondition (2 * ζ / 2 ^ b) (P.map d)`, and a.s. non-overload, the `b`-bit
saturating subtractive dither error is independent of `y`. -/
theorem SatisfiesSchuchmanCondition.indepFun_saturatingMidriseQuantizer {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (hsch : SatisfiesSchuchmanCondition (2 * ζ / 2 ^ b) (P.map d))
    (hno_overload : ∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ) :
    (fun ω ↦ saturatingMidriseQuantizer b ζ (y ω + d ω) - d ω - y ω) ⟂ᵢ[P] y :=
  (hsch.indepFun_ditherQuantError hy hd hind).congr
    (saturatingQuantError_ae_eq_ditherQuantError hb (pos_of_step_pos hsch.pos) hy hd hind hac
      hno_overload).symm (ae_eq_refl y)

/-- **Saturating Schuchman theorem (uniform marginal law)**: under the same hypotheses, the `b`-bit
saturating error has uniform law on `[-ζ / 2 ^ b, ζ / 2 ^ b]`. -/
theorem SatisfiesSchuchmanCondition.map_saturatingMidriseQuantizer_error {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (hsch : SatisfiesSchuchmanCondition (2 * ζ / 2 ^ b) (P.map d))
    (hno_overload : ∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ) :
    P.map (fun ω ↦ saturatingMidriseQuantizer b ζ (y ω + d ω) - d ω - y ω) =
      TauCeti.Probability.uniformMeasure (-(ζ / 2 ^ b)) (ζ / 2 ^ b) := by
  rw [Measure.map_congr (saturatingQuantError_ae_eq_ditherQuantError hb (pos_of_step_pos hsch.pos)
    hy hd hind hac hno_overload), hsch.map_ditherQuantError hy hd hind]
  congr 1 <;> ring

/-- **Saturating Schuchman theorem (zero mean)**: under the same hypotheses, the `b`-bit saturating
subtractive dither error has expectation `0`. -/
theorem SatisfiesSchuchmanCondition.integral_saturatingMidriseQuantizer_error {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (hsch : SatisfiesSchuchmanCondition (2 * ζ / 2 ^ b) (P.map d))
    (hno_overload : ∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ) :
    ∫ ω, (saturatingMidriseQuantizer b ζ (y ω + d ω) - d ω - y ω) ∂P = 0 := by
  rw [integral_congr_ae (saturatingQuantError_ae_eq_ditherQuantError hb (pos_of_step_pos hsch.pos)
    hy hd hind hac hno_overload), hsch.integral_ditherQuantError hy hd hind]

/-- **Saturating Schuchman theorem (variance `ζ ^ 2 / (3 * 2 ^ (2 * b))`)**: under the same
hypotheses, the `b`-bit saturating error has variance `ζ ^ 2 / (3 * 2 ^ (2 * b))`. -/
theorem SatisfiesSchuchmanCondition.variance_saturatingMidriseQuantizer_error {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    {y d : Ω → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hac : P.map d ≪ volume) (hsch : SatisfiesSchuchmanCondition (2 * ζ / 2 ^ b) (P.map d))
    (hno_overload : ∀ᵐ ω ∂P, y ω + d ω ∈ Set.Icc (-ζ) ζ) :
    ProbabilityTheory.variance
        (fun ω ↦ saturatingMidriseQuantizer b ζ (y ω + d ω) - d ω - y ω) P =
      ζ ^ 2 / (3 * (2 : ℝ) ^ (2 * b)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hae := saturatingQuantError_ae_eq_ditherQuantError hb (pos_of_step_pos hsch.pos)
    hy hd hind hac hno_overload
  rw [ProbabilityTheory.variance_congr hae, hsch.variance_ditherQuantError hy hd hind]
  have h2pow : ((2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ (2 * b) := by rw [mul_comm 2 b, pow_mul]
  field_simp [hpow.ne']; rw [h2pow]; ring

private lemma map_prod_vecDitherQuantError_of_fintype {Ω α κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {Y : Ω → α} {f : α → κ → ℝ} {D : Ω → κ → ℝ} (hY : Measurable Y) (hf : Measurable f)
    (hD : Measurable D) (hind : Y ⟂ᵢ[P] D) (hd_indep : iIndepFun (fun k ω ↦ D ω k) P)
    (hsch : ∀ k : κ, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ D ω k))) :
    P.map (fun ω ↦ (vecDitherQuantError Δ (f (Y ω)) (D ω), Y ω)) =
      (Measure.pi fun _ : κ ↦
        TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)).prod (P.map Y) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hD_pi : P.map D = Measure.pi (fun k : κ ↦ P.map (fun ω ↦ D ω k)) :=
    hd_indep.map_fun_eq_pi_map fun k ↦ ((measurable_pi_apply k).comp hD).aemeasurable
  have hK : Measurable (fun p : α × (κ → ℝ) ↦ vecDitherQuantError Δ (f p.1) p.2) :=
    measurable_comp_vecDitherQuantError Δ (hf.comp measurable_fst) measurable_snd
  refine map_prod_eq_of_const_kernel_law (K := fun a b ↦ vecDitherQuantError Δ (f a) b)
    hY hD hK hind fun y₀ ↦ ?_
  rw [hD_pi]
  have hmeas_coord : ∀ k : κ,
      AEMeasurable (fun z : ℝ ↦ ditherQuantError Δ (f y₀ k) z) (P.map (fun ω ↦ D ω k)) :=
    fun k ↦ (measurable_comp_ditherQuantError Δ measurable_const measurable_id).aemeasurable
  refine (Measure.pi_map_pi hmeas_coord).trans (congrArg Measure.pi (funext fun k ↦ ?_))
  exact (hsch k).map_ditherQuantError_const (f y₀ k)

/-- **Multichannel Schuchman theorem (independence from input)**: for `[Finite ι]`, if `y ⟂ᵢ[P] d`
and the dither channels `d · i` are mutually independent with `SatisfiesSchuchmanCondition Δ`,
then `ω ↦ vecDitherQuantError Δ (y ω) (d ω)` is independent of `y`. -/
theorem indepFun_vecDitherQuantError {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hd_indep : iIndepFun (fun i ω ↦ d ω i) P)
    (hsch : ∀ i : ι, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d ω i))) :
    (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) ⟂ᵢ[P] y := by
  cases nonempty_fintype ι
  exact (fst_and_indep_of_map_prod_eq (measurable_comp_vecDitherQuantError Δ hy hd) hy
    (map_prod_vecDitherQuantError_of_fintype (f := fun z ↦ z)
      hΔ hy measurable_id' hd hind hd_indep hsch)).2

/-- **Multichannel Schuchman theorem (product uniform law)**: under `[Fintype ι]`,
`ω ↦ vecDitherQuantError Δ (y ω) (d ω)` has product uniform law on `[-Δ / 2, Δ / 2] ^ ι`. -/
theorem map_vecDitherQuantError {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hd_indep : iIndepFun (fun i ω ↦ d ω i) P)
    (hsch : ∀ i : ι, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d ω i))) :
    P.map (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) :=
  (fst_and_indep_of_map_prod_eq (measurable_comp_vecDitherQuantError Δ hy hd) hy
    (map_prod_vecDitherQuantError_of_fintype (f := fun z ↦ z)
      hΔ hy measurable_id' hd hind hd_indep hsch)).1

/-- Conditioned-Lebesgue formulation of `map_vecDitherQuantError` on `[-Δ / 2, Δ / 2] ^ ι`. -/
theorem map_vecDitherQuantError_eq_cond {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hd_indep : iIndepFun (fun i ω ↦ d ω i) P)
    (hsch : ∀ i : ι, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d ω i))) :
    P.map (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) =
      ProbabilityTheory.cond (volume : Measure (ι → ℝ))
        (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-Δ / 2) (Δ / 2)) := by
  rw [map_vecDitherQuantError hΔ hy hd hind hd_indep hsch,
    cond_volume_pi_Icc_eq_pi_uniformMeasure hΔ]

private lemma memLp_two_ditherQuantError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Δ : ℝ} (hΔ : 0 < Δ) {y d : Ω → ℝ}
    (hy : Measurable y) (hd : Measurable d) :
    MemLp (fun ω ↦ ditherQuantError Δ (y ω) (d ω)) 2 P :=
  MemLp.of_bound (measurable_comp_ditherQuantError Δ hy hd).aestronglyMeasurable (Δ / 2)
    (Filter.Eventually.of_forall fun ω ↦ abs_ditherQuantError_le hΔ (y ω) (d ω))

/-- **Multichannel Schuchman theorem (zero mean vector)**:
`ProbabilityTheory.vecMean P (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) = 0`. -/
theorem vecMean_vecDitherQuantError {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : ℝ} {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d)
    (hind : y ⟂ᵢ[P] d)
    (hsch : ∀ i : ι, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d ω i))) :
    ProbabilityTheory.vecMean P (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) = 0 := by
  ext i; rw [ProbabilityTheory.vecMean_apply, Pi.zero_apply]
  simp_rw [vecDitherQuantError_apply]
  have hyi : Measurable (fun ω ↦ y ω i) := (measurable_pi_apply i).comp hy
  have hdi : Measurable (fun ω ↦ d ω i) := (measurable_pi_apply i).comp hd
  have hindi : (fun ω ↦ y ω i) ⟂ᵢ[P] (fun ω ↦ d ω i) :=
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  exact (hsch i).integral_ditherQuantError hyi hdi hindi

/-- **Multichannel Schuchman theorem (isotropic covariance `(Δ ^ 2 / 12) • 1`)**. -/
theorem vecCov_vecDitherQuantError {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : Ω → ι → ℝ} (hy : Measurable y) (hd : Measurable d) (hind : y ⟂ᵢ[P] d)
    (hd_indep : iIndepFun (fun i ω ↦ d ω i) P)
    (hsch : ∀ i : ι, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d ω i))) :
    ProbabilityTheory.vecCov P (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω)) =
      (Δ ^ 2 / 12) • (1 : Matrix ι ι ℝ) := by
  cases nonempty_fintype ι
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hlaw := map_vecDitherQuantError hΔ hy hd hind hd_indep hsch
  have hyi : ∀ i : ι, Measurable (fun ω ↦ y ω i) := fun i ↦ (measurable_pi_apply i).comp hy
  have hdi : ∀ i : ι, Measurable (fun ω ↦ d ω i) := fun i ↦ (measurable_pi_apply i).comp hd
  have hindi : ∀ i : ι, (fun ω ↦ y ω i) ⟂ᵢ[P] (fun ω ↦ d ω i) := fun i ↦
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hq_meas : ∀ i : ι, AEMeasurable (fun ω ↦ vecDitherQuantError Δ (y ω) (d ω) i) P :=
    fun i ↦ ((measurable_pi_apply i).comp
      (measurable_comp_vecDitherQuantError Δ hy hd)).aemeasurable
  have hq_indep : iIndepFun (fun i ω ↦ vecDitherQuantError Δ (y ω) (d ω) i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hq_meas]
    refine hlaw.trans (congrArg Measure.pi (funext fun i ↦ ?_))
    simpa only [vecDitherQuantError_apply] using
      ((hsch i).map_ditherQuantError (hyi i) (hdi i) (hindi i)).symm
  ext i j
  rw [ProbabilityTheory.vecCov_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, ProbabilityTheory.covariance_self (hq_meas i)]
    simpa only [vecDitherQuantError_apply] using
      (hsch i).variance_ditherQuantError (hyi i) (hdi i) (hindi i)
  · rw [Matrix.one_apply_ne hij, mul_zero]
    simpa only [vecDitherQuantError_apply] using (hq_indep.indepFun hij).covariance_eq_zero
      (memLp_two_ditherQuantError hΔ (hyi i) (hdi i))
      (memLp_two_ditherQuantError hΔ (hyi j) (hdi j))

private lemma map_uncurry_pi_eq {α β X : Type*} [Fintype α] [Fintype β] [MeasurableSpace X]
    (ν : α → β → Measure X) [∀ a b, IsProbabilityMeasure (ν a b)] :
    (Measure.pi fun a : α ↦ Measure.pi fun b : β ↦ ν a b).map
        (fun (z : α → β → X) (p : α × β) ↦ z p.1 p.2) =
      Measure.pi fun p : α × β ↦ ν p.1 p.2 := by
  let g : (α → β → X) → (α × β → X) := fun z p ↦ z p.1 p.2
  have hg : Measurable g := Measurable.of_eval fun p : α × β ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun a : α ↦ Set.pi Set.univ fun b : β ↦ s (a, b) := by
    ext z; simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h a b ↦ h (a, b), fun h ⟨a, b⟩ ↦ h a b⟩
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]; rw [Fintype.prod_prod_type]

private lemma map_curry_pi_eq {α β X : Type*} [Fintype α] [Fintype β] [MeasurableSpace X]
    (ν : α → β → Measure X) [∀ a b, IsProbabilityMeasure (ν a b)] :
    (Measure.pi fun p : α × β ↦ ν p.1 p.2).map (fun (w : α × β → X) (a : α) (b : β) ↦ w (a, b)) =
      Measure.pi fun a : α ↦ Measure.pi fun b : β ↦ ν a b := by
  let f : (α × β → X) → (α → β → X) := fun w a b ↦ w (a, b)
  let g : (α → β → X) → (α × β → X) := fun z p ↦ z p.1 p.2
  have hf : Measurable f :=
    Measurable.of_eval fun a : α ↦ Measurable.of_eval fun b : β ↦ measurable_pi_apply (a, b)
  have hg : Measurable g := Measurable.of_eval fun p : α × β ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [← map_uncurry_pi_eq ν, Measure.map_map hf hg]; exact Measure.map_id

/-- Mutual independence across `t : T` combined with channel independence at each `t : T` implies
joint mutual independence across `T × ι`. -/
theorem iIndepFun_uncurry_of_iIndepFun {T Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {d : T → Ω → ι → ℝ} (hd : ∀ t, Measurable (d t)) (hd_time : iIndepFun d P)
    (hd_chan : ∀ t, iIndepFun (fun i ω ↦ d t ω i) P) :
    iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P := by
  cases nonempty_fintype ι
  have : IsProbabilityMeasure P := hd_time.isProbabilityMeasure
  classical
  rw [iIndepFun_iff_finset]; intro K
  let S : Finset T := K.image Prod.fst
  have hS_law : P.map (fun ω (t : S) ↦ d t.1 ω) = Measure.pi fun t : S ↦ P.map (d t.1) :=
    (hd_time.restrict S).map_fun_eq_pi_map fun t ↦ (hd t.1).aemeasurable
  have hchan_law : ∀ t : S,
      P.map (d t.1) = Measure.pi fun i : ι ↦ P.map (fun ω ↦ d t.1 ω i) := fun t ↦
    (hd_chan t.1).map_fun_eq_pi_map fun i ↦ ((measurable_pi_apply i).comp (hd t.1)).aemeasurable
  have : ∀ (t : S) (i : ι), IsProbabilityMeasure (P.map (fun ω ↦ d t.1 ω i)) := fun t i ↦
    (Measure.isProbabilityMeasure_map_iff
      (((measurable_pi_apply i).comp (hd t.1)).aemeasurable)).mpr inferInstance
  let g : (S → ι → ℝ) → (S × ι → ℝ) := fun z p ↦ z p.1 p.2
  have hg : Measurable g := Measurable.of_eval fun p : S × ι ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hflat_law : P.map (fun ω (p : S × ι) ↦ d p.1.1 ω p.2) =
      Measure.pi fun p : S × ι ↦ P.map (fun ω ↦ d p.1.1 ω p.2) := by
    have hmap := congrArg (Measure.map g) hS_law
    rw [Measure.map_map hg (Measurable.of_eval fun t : S ↦ hd t.1)] at hmap
    simp_rw [hchan_law] at hmap
    exact hmap.trans (map_uncurry_pi_eq fun (t : S) (i : ι) ↦ P.map (fun ω ↦ d t.1 ω i))
  have hSI_indep : iIndepFun (fun p : S × ι ↦ fun ω ↦ d p.1.1 ω p.2) P :=
    (iIndepFun_iff_map_fun_eq_pi_map fun p : S × ι ↦
      (((measurable_pi_apply p.2).comp (hd p.1.1)).aemeasurable)).mpr hflat_law
  exact hSI_indep.precomp (g := fun k : K ↦ (⟨k.1.1, Finset.mem_image_of_mem Prod.fst k.2⟩, k.1.2))
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma finset_process_joint_law {T Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : T → Ω → ι → ℝ} (hy : ∀ t, Measurable (y t)) (hd : ∀ t, Measurable (d t))
    (hind : (fun ω t ↦ y t ω) ⟂ᵢ[P] (fun ω t ↦ d t ω))
    (hd_indep : iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P)
    (hsch : ∀ t i, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d t ω i))) (S : Finset T) :
    P.map (fun ω ↦ (fun t : S ↦ vecDitherQuantError Δ (y t.1 ω) (d t.1 ω), fun t ↦ y t ω)) =
      (Measure.pi fun _ : S ↦
        Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)).prod
        (P.map fun ω t ↦ y t ω) := by
  let νu := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure νu :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let Y : Ω → (T → ι → ℝ) := fun ω t ↦ y t ω
  have hY : Measurable Y := Measurable.of_eval hy
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let projD : (T → ι → ℝ) → (S × ι → ℝ) := fun δ p ↦ δ p.1.1 p.2
  have hprojD : Measurable projD := Measurable.of_eval fun p : S × ι ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1.1)
  let DS : Ω → (S × ι → ℝ) := projD ∘ fun ω t ↦ d t ω
  have hDS : Measurable DS := hprojD.comp (Measurable.of_eval hd)
  have hdS_indep : iIndepFun (fun p : S × ι ↦ fun ω ↦ DS ω p) P :=
    hd_indep.precomp (g := fun p : S × ι ↦ (p.1.1, p.2)) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  have hflat := map_prod_vecDitherQuantError_of_fintype hΔ hY hprojD hDS
    (hind.comp measurable_id hprojD) hdS_indep (fun p ↦ hsch p.1.1 p.2)
  let fCur : (S × ι → ℝ) → (S → ι → ℝ) := fun w t i ↦ w (t, i)
  have hfCur : Measurable fCur :=
    Measurable.of_eval fun t : S ↦ Measurable.of_eval fun i : ι ↦ measurable_pi_apply (t, i)
  have hpair_meas : Measurable (fun ω ↦ (vecDitherQuantError Δ (projD (Y ω)) (DS ω), Y ω)) :=
    (measurable_comp_vecDitherQuantError Δ (hprojD.comp hY) hDS).prodMk hY
  have hmap := congrArg (Measure.map (Prod.map fCur id)) hflat
  rw [Measure.map_map (hfCur.prodMap measurable_id) hpair_meas,
    ← Measure.map_prod_map _ _ hfCur measurable_id, Measure.map_id,
    map_curry_pi_eq fun (_ : S) (_ : ι) ↦ νu] at hmap
  exact hmap

/-- **Process Schuchman theorem (part i — mutual independence across time)**: for any index type
`T` (such as `ℕ`) and `[Finite ι]`, the multichannel quantization error process is mutually
independent across `t : T`. -/
theorem iIndepFun_process_vecDitherQuantError {T Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : T → Ω → ι → ℝ} (hy : ∀ t, Measurable (y t)) (hd : ∀ t, Measurable (d t))
    (hind : (fun ω t ↦ y t ω) ⟂ᵢ[P] (fun ω t ↦ d t ω))
    (hd_indep : iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P)
    (hsch : ∀ t i, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d t ω i))) :
    iIndepFun (fun t ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) P := by
  cases nonempty_fintype ι
  rw [iIndepFun_iff_finset]; intro S
  have hY : Measurable (fun ω t ↦ y t ω) := Measurable.of_eval hy
  have hqS_meas : Measurable (fun ω (t : S) ↦ vecDitherQuantError Δ (y t.1 ω) (d t.1 ω)) :=
    Measurable.of_eval fun t : S ↦ measurable_comp_vecDitherQuantError Δ (hy t.1) (hd t.1)
  have hfst := (fst_and_indep_of_map_prod_eq hqS_meas hY
    (finset_process_joint_law hΔ hy hd hind hd_indep hsch S)).1
  have hcoord_meas : ∀ t : S,
      AEMeasurable (fun ω ↦ vecDitherQuantError Δ (y t.1 ω) (d t.1 ω)) P := fun t ↦
    (measurable_comp_vecDitherQuantError Δ (hy t.1) (hd t.1)).aemeasurable
  change iIndepFun (fun (t : S) ω ↦ vecDitherQuantError Δ (y t.1 ω) (d t.1 ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hcoord_meas]
  refine hfst.trans (congrArg Measure.pi (funext fun t ↦ ?_))
  have hd_t : iIndepFun (fun i ω ↦ d t.1 ω i) P :=
    hd_indep.precomp (g := fun i : ι ↦ (t.1, i)) fun _ _ h ↦ by
      simpa only [Prod.mk.injEq, true_and] using h
  exact (map_vecDitherQuantError hΔ (hy t.1) (hd t.1)
    (hind.comp (measurable_pi_apply t.1) (measurable_pi_apply t.1)) hd_t (hsch t.1)).symm

/-- **Process Schuchman theorem (part ii — full-trajectory independence from input)**: the entire
error trajectory `ω ↦ (fun t ↦ vecDitherQuantError Δ (y t ω) (d t ω))` is statistically independent
of the entire input trajectory `ω ↦ (fun t ↦ y t ω)`. -/
theorem indepFun_process_vecDitherQuantError {T Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : T → Ω → ι → ℝ} (hy : ∀ t, Measurable (y t)) (hd : ∀ t, Measurable (d t))
    (hind : (fun ω t ↦ y t ω) ⟂ᵢ[P] (fun ω t ↦ d t ω))
    (hd_indep : iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P)
    (hsch : ∀ t i, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d t ω i))) :
    (fun ω t ↦ vecDitherQuantError Δ (y t ω) (d t ω)) ⟂ᵢ[P] (fun ω t ↦ y t ω) := by
  cases nonempty_fintype ι
  classical
  let q : T → Ω → ι → ℝ := fun t ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)
  have hq_meas : ∀ t, Measurable (q t) := fun t ↦
    measurable_comp_vecDitherQuantError Δ (hy t) (hd t)
  let Y : Ω → (T → ι → ℝ) := fun ω t ↦ y t ω
  have hY : Measurable Y := Measurable.of_eval hy
  let m : Finset T → MeasurableSpace Ω :=
    fun S ↦ MeasurableSpace.pi.comap (fun ω (t : S) ↦ q t.1 ω)
  have hm_le : ∀ S : Finset T, m S ≤ mΩ := fun S ↦
    (Measurable.of_eval fun t : S ↦ hq_meas t.1).comap_le
  have hm_mono : Monotone m := fun S₁ S₂ hS₁₂ ↦ by
    let res : (S₂ → ι → ℝ) → (S₁ → ι → ℝ) := fun g t ↦ g ⟨t.1, hS₁₂ t.2⟩
    have hres : Measurable res := Measurable.of_eval fun t : S₁ ↦
      measurable_pi_apply (X := fun _ : S₂ ↦ ι → ℝ) ⟨t.1, hS₁₂ t.2⟩
    change MeasurableSpace.pi.comap (res ∘ fun ω (t : S₂) ↦ q t.1 ω) ≤
      MeasurableSpace.pi.comap (fun ω (t : S₂) ↦ q t.1 ω)
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  have hm_indep : ∀ S : Finset T, Indep (m S) (MeasurableSpace.pi.comap Y) P := fun S ↦
    (fst_and_indep_of_map_prod_eq (Measurable.of_eval fun t : S ↦ hq_meas t.1) hY
      (finset_process_joint_law hΔ hy hd hind hd_indep hsch S)).2
  have hiSup : Indep (⨆ S : Finset T, m S) (MeasurableSpace.pi.comap Y) P :=
    indep_iSup_of_monotone hm_indep hm_le hY.comap_le hm_mono
  have hQ_le : MeasurableSpace.pi.comap (fun ω t ↦ q t ω) ≤ ⨆ S : Finset T, m S := by
    change (⨆ t : T, MeasurableSpace.pi.comap (Function.eval t)).comap (fun ω t ↦ q t ω) ≤ _
    rw [MeasurableSpace.comap_iSup]; refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    let eval_t : (({t} : Finset T) → ι → ℝ) → (ι → ℝ) :=
      Function.eval ⟨t, Finset.mem_singleton_self t⟩
    have heval_t : Measurable eval_t :=
      measurable_pi_apply (X := fun _ : ({t} : Finset T) ↦ ι → ℝ) ⟨t, Finset.mem_singleton_self t⟩
    change MeasurableSpace.pi.comap (eval_t ∘ fun ω (s : ({t} : Finset T)) ↦ q s.1 ω) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono heval_t.comap_le).trans (le_iSup m {t})
  exact indep_of_indep_of_le_left hiSup hQ_le

/-- **Process Schuchman theorem (part iii — temporal whiteness)**: for `s ≠ t` in `T`, the
multichannel quantization errors at times `s` and `t` satisfy `IsVecUncorrelated`. -/
theorem isVecUncorrelated_process_vecDitherQuantError {T Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : T → Ω → ι → ℝ} (hy : ∀ t, Measurable (y t)) (hd : ∀ t, Measurable (d t))
    (hind : (fun ω t ↦ y t ω) ⟂ᵢ[P] (fun ω t ↦ d t ω))
    (hd_indep : iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P)
    (hsch : ∀ t i, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d t ω i)))
    {s t : T} (hst : s ≠ t) :
    ProbabilityTheory.IsVecUncorrelated P
      (fun ω ↦ vecDitherQuantError Δ (y s ω) (d s ω))
      (fun ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) := by
  have hi := iIndepFun_process_vecDitherQuantError hΔ hy hd hind hd_indep hsch
  exact (hi.indepFun hst).isVecUncorrelated
    (fun i ↦ memLp_two_ditherQuantError hΔ ((measurable_pi_apply i).comp (hy s))
      ((measurable_pi_apply i).comp (hd s)))
    (fun j ↦ memLp_two_ditherQuantError hΔ ((measurable_pi_apply j).comp (hy t))
      ((measurable_pi_apply j).comp (hd t)))

/-- **Combined Discrete-Time Multichannel Schuchman Theorem**: for `y, d : T → Ω → ι → ℝ` (e.g.
`T = ℕ`), `q t ω := vecDitherQuantError Δ (y t ω) (d t ω)` is mutually independent across `T`,
independent of the entire trajectory `y`, uniformly distributed on `[-Δ / 2, Δ / 2] ^ ι` with zero
mean and covariance `(Δ ^ 2 / 12) • 1`, and temporally uncorrelated (`s ≠ t`). -/
theorem ditheredProcessQuantError_white_uniform_indep {T Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {y d : T → Ω → ι → ℝ} (hy : ∀ t, Measurable (y t)) (hd : ∀ t, Measurable (d t))
    (hind : (fun ω t ↦ y t ω) ⟂ᵢ[P] (fun ω t ↦ d t ω))
    (hd_indep : iIndepFun (fun p : T × ι ↦ fun ω ↦ d p.1 ω p.2) P)
    (hsch : ∀ t i, SatisfiesSchuchmanCondition Δ (P.map (fun ω ↦ d t ω i))) :
    iIndepFun (fun t ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) P ∧
      ((fun ω t ↦ vecDitherQuantError Δ (y t ω) (d t ω)) ⟂ᵢ[P]
        (fun ω t ↦ y t ω)) ∧
      (∀ t : T,
        P.map (fun ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) =
          ProbabilityTheory.cond (volume : Measure (ι → ℝ))
            (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-Δ / 2) (Δ / 2)) ∧
        ProbabilityTheory.vecMean P (fun ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) = 0 ∧
        ProbabilityTheory.vecCov P (fun ω ↦ vecDitherQuantError Δ (y t ω) (d t ω)) =
          (Δ ^ 2 / 12) • (1 : Matrix ι ι ℝ)) ∧
      (∀ s t : T, s ≠ t →
        ProbabilityTheory.IsVecUncorrelated P
          (fun ω ↦ vecDitherQuantError Δ (y s ω) (d s ω))
          (fun ω ↦ vecDitherQuantError Δ (y t ω) (d t ω))) := by
  refine ⟨iIndepFun_process_vecDitherQuantError hΔ hy hd hind hd_indep hsch,
    indepFun_process_vecDitherQuantError hΔ hy hd hind hd_indep hsch, fun t ↦ ?_,
    fun s t hst ↦ isVecUncorrelated_process_vecDitherQuantError hΔ hy hd hind hd_indep hsch hst⟩
  have hind_t : y t ⟂ᵢ[P] d t := hind.comp (measurable_pi_apply t) (measurable_pi_apply t)
  have hd_t : iIndepFun (fun i ω ↦ d t ω i) P :=
    hd_indep.precomp (g := fun i : ι ↦ (t, i)) fun _ _ h ↦ by
      simpa only [Prod.mk.injEq, true_and] using h
  exact ⟨map_vecDitherQuantError_eq_cond hΔ (hy t) (hd t) hind_t hd_t (hsch t),
    vecMean_vecDitherQuantError (hy t) (hd t) hind_t (hsch t),
    vecCov_vecDitherQuantError hΔ (hy t) (hd t) hind_t hd_t (hsch t)⟩

end TheoremQTSD

/-! ### 4. Canonical Dither Distributions and Sharpness Witnesses -/

section CanonicalDitherAndSharpness

/-- **Uniform RPDF dither satisfies Schuchman's condition**: for `0 < Δ`,
`TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)` satisfies `SatisfiesSchuchmanCondition Δ`. -/
theorem satisfiesSchuchmanCondition_uniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    SatisfiesSchuchmanCondition Δ (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) := by
  let hΔf : Fact (0 < Δ) := ⟨hΔ⟩
  rw [satisfiesSchuchmanCondition_iff_map_addCircle_eq_haarAddCircle]
  have hmp := AddCircle.measurePreserving_mk Δ (-Δ / 2)
  rw [show -Δ / 2 + Δ = Δ / 2 by ring] at hmp
  rw [TauCeti.Probability.uniformMeasure_eq_smul, show Δ / 2 - -Δ / 2 = Δ by ring,
    Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable, hmp.map_eq,
    AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hΔ).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Conditioned-Lebesgue formulation of `satisfiesSchuchmanCondition_uniformMeasure` on
`Set.Icc (-Δ / 2) (Δ / 2)`. -/
theorem satisfiesSchuchmanCondition_cond_volume_Icc {Δ : ℝ} (hΔ : 0 < Δ) :
    SatisfiesSchuchmanCondition Δ (ProbabilityTheory.cond volume (Set.Icc (-Δ / 2) (Δ / 2))) := by
  rw [cond_volume_Icc_eq_uniformMeasure]; exact satisfiesSchuchmanCondition_uniformMeasure hΔ

/-- **Sharpness (degenerate zero dither)**: `Measure.dirac 0` fails `SatisfiesSchuchmanCondition Δ`
for every step size `Δ : ℝ` (including `0 < Δ`). -/
theorem not_satisfiesSchuchmanCondition_dirac_zero (Δ : ℝ) :
    ¬ SatisfiesSchuchmanCondition Δ (Measure.dirac 0) := fun h ↦ by
  have h1 := h.charFun_eq_zero (one_ne_zero : (1 : ℤ) ≠ 0)
  rw [MeasureTheory.charFun_apply_real, integral_dirac] at h1; simp at h1

/-- **Sharpness (deterministic bias without dither)**: for `0 < Δ`, undithered quantization at
`y = Δ / 4` has nonzero bias `ditherQuantError Δ (Δ / 4) 0 = Δ / 4 ≠ 0`. -/
theorem ditherQuantError_zero_dither_quarter_ne_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    ditherQuantError Δ (Δ / 4) 0 = Δ / 4 ∧ ditherQuantError Δ (Δ / 4) 0 ≠ 0 := by
  have hmem : Δ / 4 ∈ Set.Ico (((0 : ℤ) : ℝ) * Δ) ((((0 : ℤ) : ℝ) + 1) * Δ) := by
    push_cast; simp only [Set.mem_Ico, zero_mul, zero_add, one_mul]; constructor <;> linarith
  have hmid := midriseStaircase_eq_of_mem_Ico hΔ hmem
  rw [ditherQuantError_zero_dither, hmid]; push_cast; exact ⟨by ring, by linarith⟩

/-- **Sharpness (non-independence of undithered quantization error)**: for `0 < Δ` and input
`y = id` uniformly distributed on `(-Δ / 2, Δ / 2]`, the undithered quantization error
`y ↦ ditherQuantError Δ y 0` is not statistically independent of `y`. -/
theorem not_indepFun_undithered_quantError_uniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ((fun y : ℝ ↦ ditherQuantError Δ y 0) ⟂ᵢ[
        TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)] (id : ℝ → ℝ)) := by
  set P := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  set e : ℝ → ℝ := fun y ↦ ditherQuantError Δ y 0
  intro hind
  have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) measurableSet_Ioi measurableSet_Iio
  have hinter_zero : P (e ⁻¹' Set.Ioi 0 ∩ id ⁻¹' Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hempty : (e ⁻¹' Set.Ioi 0 ∩ id ⁻¹' Set.Iio 0) ∩ Set.Ioc (-Δ / 2) (Δ / 2) = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hey, hy_neg⟩, hy_lo, _⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, id_eq] at hey hy_neg
      have hy_cell : y ∈ Set.Ico (((-1 : ℤ) : ℝ) * Δ) ((((-1 : ℤ) : ℝ) + 1) * Δ) := by
        push_cast; simp only [Set.mem_Ico]; constructor <;> linarith
      have hey_val : e y = -Δ / 2 - y := by
        dsimp [e]; rw [ditherQuantError_zero_dither, midriseStaircase_eq_of_mem_Ico hΔ hy_cell]
        push_cast; ring
      linarith
    rw [hempty, measure_empty, mul_zero]
  have he_pos : P (e ⁻¹' Set.Ioi 0) ≠ 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    refine mul_ne_zero (by rw [show Δ / 2 - -Δ / 2 = Δ by ring]
                           exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hsub : Set.Ioo (0 : ℝ) (Δ / 2) ⊆ e ⁻¹' Set.Ioi 0 ∩ Set.Ioc (-Δ / 2) (Δ / 2) :=
      fun y hy ↦ by
        refine ⟨?_, by linarith [hy.1], hy.2.le⟩
        have hy_cell : y ∈ Set.Ico (((0 : ℤ) : ℝ) * Δ) ((((0 : ℤ) : ℝ) + 1) * Δ) := by
          push_cast; simp only [Set.mem_Ico, zero_mul, zero_add, one_mul]
          exact ⟨hy.1.le, by linarith [hy.2]⟩
        simp only [e, Set.mem_preimage, Set.mem_Ioi, ditherQuantError_zero_dither,
          midriseStaircase_eq_of_mem_Ico hΔ hy_cell]
        push_cast; linarith [hy.2]
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) (Δ / 2)) := by
      rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr (half_pos hΔ)
    exact (hpos.trans_le (measure_mono hsub)).ne'
  have hid_pos : P (id ⁻¹' Set.Iio 0) ≠ 0 := by
    change P (Set.Iio 0) ≠ 0
    rw [TauCeti.Probability.uniformMeasure_Iio (by linarith : -Δ / 2 < Δ / 2)
      (by linarith : (0 : ℝ) ≤ Δ / 2)]
    exact (ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by linarith))).ne'
  exact mul_ne_zero he_pos hid_pos (hmul.symm.trans hinter_zero)

end CanonicalDitherAndSharpness

end PaperLib.InformationTheory
