module

public import PaperLib.MeasureTheory.Measure.BoundedLipschitzMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth Functions, Lipschitz Norm, Convolution, and Measure Fourier Coefficients on `AddCircle T`

This module provides a paper-independent analytic and measure-theoretic API on the additive circle
`AddCircle T` (including the unit circle `UnitAddCircle = AddCircle (1 : ℝ)`):
1. Smooth real-valued functions `AddCircle.IsSmooth`, defined via `C^∞` pullback along the
   quotient map `ℝ → AddCircle T`, together with continuity and algebra/translation closure.
2. The exact Lipschitz seminorm `AddCircle.lipschitzConst` and bounded-Lipschitz norm
   `AddCircle.lipschitzNorm`, translation and reflection invariance, and a direct equivalence
   with `PaperLib.MeasureTheory.blUnitBall (AddCircle T)`.
3. Real-valued convolution `AddCircle.measureConvReal` of a function with a Borel measure on
   `AddCircle T`, including linearity, Dirac evaluation, positivity, uniform extrema bounds,
   and contraction of the max-to-min oscillation ratio.
4. Fourier coefficients `AddCircle.measureFourierCoeff` of a Borel measure on `AddCircle T`,
   including total-mass evaluation at frequency zero, Dirac evaluation, linearity, total-mass
   upper bound, and coincidence with `fourierCoeff` for densities with respect to
   `AddCircle.haarAddCircle`.

## Main declarations

- `AddCircle.IsSmooth`, `AddCircle.isSmooth_def`, `AddCircle.IsSmooth.continuous`,
  `AddCircle.IsSmooth.translate`.
- `AddCircle.lipschitzConst`, `AddCircle.lipschitzNorm`,
  `AddCircle.lipschitzConst_sub_left`, `AddCircle.lipschitzNorm_sub_left`,
  `AddCircle.mem_blUnitBall_iff_lipschitzNorm_le_one`.
- `AddCircle.measureConvReal`, `AddCircle.measureConvReal_pos`,
  `AddCircle.min_mul_mass_le_measureConvReal`, `AddCircle.measureConvReal_le_max_mul_mass`,
  `AddCircle.measureConvReal_ratio_le`.
- `AddCircle.measureFourierCoeff`, `AddCircle.measureFourierCoeff_zero`,
  `AddCircle.norm_measureFourierCoeff_le`, `AddCircle.measureFourierCoeff_haarAddCircle`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AddCircle

/-! ### Part 1: Smooth Real-Valued Functions on `AddCircle T` -/

section Smooth

variable {T : ℝ}

/-- A real-valued function `f : AddCircle T → ℝ` is smooth if its pullback to `ℝ` along the
quotient projection is `C^∞` differentiable. -/
def IsSmooth (f : AddCircle T → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle T))

/-- Definitional characterization of `AddCircle.IsSmooth`. -/
theorem isSmooth_def (f : AddCircle T → ℝ) :
    IsSmooth f ↔ ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle T)) := by rfl

/-- Every smooth function on `AddCircle T` is continuous. -/
theorem IsSmooth.continuous {f : AddCircle T → ℝ} (hf : IsSmooth f) : Continuous f :=
  (isQuotientMap_quotient_mk' : IsQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle T))
    |>.continuous_iff.mpr (ContDiff.continuous hf)

/-- Every constant function on `AddCircle T` is smooth. -/
theorem isSmooth_const (c : ℝ) : IsSmooth (fun _ : AddCircle T ↦ c) := contDiff_const

/-- The sum of two smooth functions on `AddCircle T` is smooth. -/
theorem IsSmooth.add {f g : AddCircle T → ℝ} (hf : IsSmooth f) (hg : IsSmooth g) :
    IsSmooth (fun x ↦ f x + g x) := ContDiff.add hf hg

/-- A scalar multiple of a smooth function on `AddCircle T` is smooth. -/
theorem IsSmooth.const_mul {f : AddCircle T → ℝ} (hf : IsSmooth f) (c : ℝ) :
    IsSmooth (fun x ↦ c * f x) := contDiff_const.mul hf

/-- The negation of a smooth function on `AddCircle T` is smooth. -/
theorem IsSmooth.neg {f : AddCircle T → ℝ} (hf : IsSmooth f) :
    IsSmooth (fun x ↦ -f x) := ContDiff.neg hf

/-- The difference of two smooth functions on `AddCircle T` is smooth. -/
theorem IsSmooth.sub {f g : AddCircle T → ℝ} (hf : IsSmooth f) (hg : IsSmooth g) :
    IsSmooth (fun x ↦ f x - g x) := ContDiff.sub hf hg

/-- The pointwise product of two smooth functions on `AddCircle T` is smooth. -/
theorem IsSmooth.mul {f g : AddCircle T → ℝ} (hf : IsSmooth f) (hg : IsSmooth g) :
    IsSmooth (fun x ↦ f x * g x) := ContDiff.mul hf hg

/-- Right translation `x ↦ f (x - y)` preserves smoothness on `AddCircle T`. -/
theorem IsSmooth.translate {f : AddCircle T → ℝ} (hf : IsSmooth f) (y : AddCircle T) :
    IsSmooth (fun x ↦ f (x - y)) := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hcomp : (fun x : ℝ ↦ f ((x : AddCircle T) - (y₀ : AddCircle T))) =
      (fun t : ℝ ↦ f (t : AddCircle T)) ∘ (fun x : ℝ ↦ x - y₀) := by
    ext x; simp [Function.comp_apply, QuotientAddGroup.mk_sub]
  rw [isSmooth_def, hcomp]
  exact hf.comp (contDiff_id.sub contDiff_const)

/-- Reflection-translation `y ↦ f (x - y)` preserves smoothness on `AddCircle T`. -/
theorem IsSmooth.sub_left {f : AddCircle T → ℝ} (hf : IsSmooth f) (x : AddCircle T) :
    IsSmooth (fun y ↦ f (x - y)) := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcomp : (fun y : ℝ ↦ f ((x₀ : AddCircle T) - (y : AddCircle T))) =
      (fun t : ℝ ↦ f (t : AddCircle T)) ∘ (fun y : ℝ ↦ x₀ - y) := by
    ext y; simp [Function.comp_apply, QuotientAddGroup.mk_sub]
  rw [isSmooth_def, hcomp]
  exact hf.comp (contDiff_const.sub contDiff_id)

end Smooth

/-! ### Part 2: Lipschitz Constant, Bounded-Lipschitz Norm, and `blUnitBall` Bridge -/

section Lipschitz

variable {T : ℝ}

/-- The sharp Lipschitz seminorm of a real-valued function on `AddCircle T`, given by the
supremum of all distinct-point difference quotients. -/
noncomputable def lipschitzConst (f : AddCircle T → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : AddCircle T, x ≠ y ∧ r = |f x - f y| / dist x y}

/-- The bounded-Lipschitz norm of a real-valued function on `AddCircle T`, defined as the sum of
its uniform supremum norm and its Lipschitz seminorm. -/
noncomputable def lipschitzNorm (f : AddCircle T → ℝ) : ℝ :=
  (⨆ x : AddCircle T, |f x|) + lipschitzConst f

/-- Definitional unfolding of `AddCircle.lipschitzConst`. -/
theorem lipschitzConst_def (f : AddCircle T → ℝ) :
    lipschitzConst f =
      sSup {r : ℝ | ∃ x y : AddCircle T, x ≠ y ∧ r = |f x - f y| / dist x y} := by rfl

/-- Definitional unfolding of `AddCircle.lipschitzNorm`. -/
theorem lipschitzNorm_def (f : AddCircle T → ℝ) :
    lipschitzNorm f = (⨆ x : AddCircle T, |f x|) + lipschitzConst f := by rfl

/-- The Lipschitz seminorm on `AddCircle T` is always nonnegative. -/
theorem lipschitzConst_nonneg (f : AddCircle T → ℝ) : 0 ≤ lipschitzConst f := by
  rw [lipschitzConst_def]
  exact Real.sSup_nonneg (by rintro r ⟨x, y, _, rfl⟩; exact div_nonneg (abs_nonneg _) dist_nonneg)

/-- The bounded-Lipschitz norm on `AddCircle T` is always nonnegative. -/
theorem lipschitzNorm_nonneg (f : AddCircle T → ℝ) : 0 ≤ lipschitzNorm f := by
  rw [lipschitzNorm_def]
  exact add_nonneg (Real.iSup_nonneg fun x ↦ abs_nonneg (f x)) (lipschitzConst_nonneg f)

/-- Every constant function on `AddCircle T` has Lipschitz seminorm `0`. -/
@[simp] theorem lipschitzConst_const (c : ℝ) : lipschitzConst (fun _ : AddCircle T ↦ c) = 0 := by
  refine le_antisymm ?_ (lipschitzConst_nonneg _)
  rw [lipschitzConst_def]
  exact Real.sSup_le (by rintro r ⟨_, _, _, rfl⟩; simp) le_rfl

/-- The bounded-Lipschitz norm of a constant function `c` on `AddCircle T` equals `|c|`. -/
@[simp] theorem lipschitzNorm_const (c : ℝ) : lipschitzNorm (fun _ : AddCircle T ↦ c) = |c| := by
  rw [lipschitzNorm_def, lipschitzConst_const, add_zero, ciSup_const]

/-- Reflection-translation `y ↦ f (x - y)` preserves the Lipschitz seminorm. -/
theorem lipschitzConst_sub_left (f : AddCircle T → ℝ) (x : AddCircle T) :
    lipschitzConst (fun y ↦ f (x - y)) = lipschitzConst f := by
  rw [lipschitzConst_def, lipschitzConst_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨x - u, x - v, fun h ↦ huv (sub_right_injective h), ?_⟩
    rw [dist_sub_left]
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨x - u, x - v, fun h ↦ huv (sub_right_injective h), ?_⟩
    rw [sub_sub_cancel, sub_sub_cancel, dist_sub_left]

/-- Reflection-translation `y ↦ f (x - y)` preserves the bounded-Lipschitz norm. -/
theorem lipschitzNorm_sub_left (f : AddCircle T → ℝ) (x : AddCircle T) :
    lipschitzNorm (fun y ↦ f (x - y)) = lipschitzNorm f := by
  rw [lipschitzNorm_def, lipschitzNorm_def, lipschitzConst_sub_left]
  congr 1
  exact Equiv.iSup_comp (g := fun z ↦ |f z|) (Equiv.subLeft x)

/-- Right translation `x ↦ f (x - y)` preserves the Lipschitz seminorm. -/
theorem lipschitzConst_translate (f : AddCircle T → ℝ) (y : AddCircle T) :
    lipschitzConst (fun x ↦ f (x - y)) = lipschitzConst f := by
  rw [lipschitzConst_def, lipschitzConst_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨u - y, v - y, fun h ↦ huv (sub_left_injective h), ?_⟩
    rw [dist_sub_right]
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨u + y, v + y, fun h ↦ huv (add_left_injective y h), ?_⟩
    simp [dist_add_right]

/-- Right translation `x ↦ f (x - y)` preserves the bounded-Lipschitz norm. -/
theorem lipschitzNorm_translate (f : AddCircle T → ℝ) (y : AddCircle T) :
    lipschitzNorm (fun x ↦ f (x - y)) = lipschitzNorm f := by
  rw [lipschitzNorm_def, lipschitzNorm_def, lipschitzConst_translate]
  congr 1
  exact Equiv.iSup_comp (g := fun z ↦ |f z|) (Equiv.subRight y)

private lemma bddAbove_diffQuotients_of_lipschitz {f : AddCircle T → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    BddAbove {r : ℝ | ∃ x y : AddCircle T, x ≠ y ∧ r = |f x - f y| / dist x y} := by
  refine ⟨(K : ℝ), ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  rw [div_le_iff₀ (dist_pos.mpr hxy)]
  simpa [Real.dist_eq] using hf.dist_le_mul x y

private lemma bddAbove_range_abs_of_continuous [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) : BddAbove (Set.range fun y : AddCircle T ↦ |f y|) := by
  rw [← Set.image_univ]
  exact isCompact_univ.bddAbove_image hf.abs.continuousOn

/-- Every Lipschitz function `f : AddCircle T → ℝ` satisfies the sharp increment bound with
constant `lipschitzConst f`. -/
theorem abs_sub_le_lipschitzConst_mul_dist {f : AddCircle T → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x y : AddCircle T) :
    |f x - f y| ≤ lipschitzConst f * dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · rw [← div_le_iff₀ (dist_pos.mpr hxy), lipschitzConst_def]
    exact le_csSup (bddAbove_diffQuotients_of_lipschitz hf) ⟨x, y, hxy, rfl⟩

/-- Every Lipschitz function on the compact circle `AddCircle T` (`0 < T`) is bounded pointwise
by its uniform supremum norm. -/
theorem abs_le_sup_of_lipschitz [Fact (0 < T)] {f : AddCircle T → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : AddCircle T) :
    |f x| ≤ ⨆ y : AddCircle T, |f y| :=
  le_ciSup (bddAbove_range_abs_of_continuous hf.continuous) x

/-- A Lipschitz function on `AddCircle T` (`0 < T`) with `lipschitzNorm f ≤ 1` lies in the
unit bounded-Lipschitz ball `PaperLib.MeasureTheory.blUnitBall (AddCircle T)`. -/
theorem mem_blUnitBall_of_lipschitzNorm_le_one [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hnorm : lipschitzNorm f ≤ 1) :
    f ∈ PaperLib.MeasureTheory.blUnitBall (AddCircle T) := by
  rcases hf with ⟨K, hK⟩
  rw [PaperLib.MeasureTheory.mem_blUnitBall_iff_sSup_add_sSup_le_one]
  refine ⟨?_, bddAbove_diffQuotients_of_lipschitz hK, ?_⟩
  · rw [Set.image_univ]
    exact bddAbove_range_abs_of_continuous hK.continuous
  · simpa [Set.image_univ, iSup, lipschitzNorm_def, lipschitzConst_def] using hnorm

/-- Every function in `PaperLib.MeasureTheory.blUnitBall (AddCircle T)` satisfies
`lipschitzNorm f ≤ 1`. -/
theorem lipschitzNorm_le_one_of_mem_blUnitBall {f : AddCircle T → ℝ}
    (hf : f ∈ PaperLib.MeasureTheory.blUnitBall (AddCircle T)) :
    lipschitzNorm f ≤ 1 := by
  have h := (PaperLib.MeasureTheory.mem_blUnitBall_iff_sSup_add_sSup_le_one.mp hf).2.2
  simpa [Set.image_univ, iSup, lipschitzNorm_def, lipschitzConst_def] using h

/-- Characterization of `PaperLib.MeasureTheory.blUnitBall (AddCircle T)` via
`AddCircle.lipschitzNorm` for Lipschitz functions on `AddCircle T` (`0 < T`). -/
theorem mem_blUnitBall_iff_lipschitzNorm_le_one [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    f ∈ PaperLib.MeasureTheory.blUnitBall (AddCircle T) ↔ lipschitzNorm f ≤ 1 :=
  ⟨lipschitzNorm_le_one_of_mem_blUnitBall, mem_blUnitBall_of_lipschitzNorm_le_one hf⟩

end Lipschitz

/-! ### Part 3: Real-Valued Function-Measure Convolution on `AddCircle T` -/

section Convolution

variable {T : ℝ}

/-- Real-valued convolution `(f * μ)(x) = ∫ y, f (x - y) ∂μ` of a function `f : AddCircle T → ℝ`
with a Borel measure `μ` on `AddCircle T`. -/
noncomputable def measureConvReal (f : AddCircle T → ℝ) (μ : Measure (AddCircle T))
    (x : AddCircle T) : ℝ :=
  ∫ y, f (x - y) ∂μ

/-- Definitional unfolding of `AddCircle.measureConvReal`. -/
theorem measureConvReal_def (f : AddCircle T → ℝ) (μ : Measure (AddCircle T)) :
    measureConvReal f μ = fun x ↦ ∫ y, f (x - y) ∂μ := by rfl

/-- Pointwise evaluation of `AddCircle.measureConvReal`. -/
@[simp] theorem measureConvReal_apply (f : AddCircle T → ℝ) (μ : Measure (AddCircle T))
    (x : AddCircle T) : measureConvReal f μ x = ∫ y, f (x - y) ∂μ := by rfl

/-- Convolving the zero function with any measure yields `0`. -/
theorem measureConvReal_zero_fun (μ : Measure (AddCircle T)) (x : AddCircle T) :
    measureConvReal (0 : AddCircle T → ℝ) μ x = 0 := by
  simp

/-- Convolving any function with the zero measure yields `0`. -/
theorem measureConvReal_zero_measure (f : AddCircle T → ℝ) (x : AddCircle T) :
    measureConvReal f 0 x = 0 := by
  simp

/-- Convolving a constant function `c` with `μ` scales `c` by the total mass `μ.real univ`. -/
theorem measureConvReal_const (c : ℝ) (μ : Measure (AddCircle T)) (x : AddCircle T) :
    measureConvReal (fun _ ↦ c) μ x = c * μ.real Set.univ := by
  rw [measureConvReal_apply, integral_const, smul_eq_mul, mul_comm]

/-- Convolution commutes with scalar multiplication of the function. -/
theorem measureConvReal_const_mul (c : ℝ) (f : AddCircle T → ℝ) (μ : Measure (AddCircle T))
    (x : AddCircle T) : measureConvReal (fun y ↦ c * f y) μ x = c * measureConvReal f μ x := by
  rw [measureConvReal_apply, measureConvReal_apply, integral_const_mul]

/-- Convolution is additive in the function argument when both translates are integrable. -/
theorem measureConvReal_add {f g : AddCircle T → ℝ} {μ : Measure (AddCircle T)}
    {x : AddCircle T} (hf : Integrable (fun y ↦ f (x - y)) μ)
    (hg : Integrable (fun y ↦ g (x - y)) μ) :
    measureConvReal (fun y ↦ f y + g y) μ x =
      measureConvReal f μ x + measureConvReal g μ x := by
  rw [measureConvReal_apply, measureConvReal_apply, measureConvReal_apply, integral_add hf hg]

/-- Convolving a function `f` with a Dirac measure `Measure.dirac a` evaluates `f (x - a)`. -/
theorem measureConvReal_dirac (f : AddCircle T → ℝ) (a x : AddCircle T) :
    measureConvReal f (Measure.dirac a) x = f (x - a) := by
  rw [measureConvReal_apply, integral_dirac]

/-- Convolution of a nonnegative function with any measure is nonnegative. -/
theorem measureConvReal_nonneg {f : AddCircle T → ℝ} (hf : ∀ y, 0 ≤ f y)
    (μ : Measure (AddCircle T)) (x : AddCircle T) : 0 ≤ measureConvReal f μ x := by
  rw [measureConvReal_apply]
  exact integral_nonneg fun y ↦ hf (x - y)

private lemma integrable_sub_left_of_continuous [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] (x : AddCircle T) :
    Integrable (fun y ↦ f (x - y)) μ :=
  (hf.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- If `f` is bounded above by `M` and `y ↦ f (x - y)` is integrable against a finite measure `μ`,
then `(f * μ)(x) ≤ M * μ.real univ`. -/
theorem measureConvReal_le_mul_mass {f : AddCircle T → ℝ} {M : ℝ} (hM : ∀ y, f y ≤ M)
    {μ : Measure (AddCircle T)} [IsFiniteMeasure μ] {x : AddCircle T}
    (hf : Integrable (fun y ↦ f (x - y)) μ) :
    measureConvReal f μ x ≤ M * μ.real Set.univ := by
  calc
    measureConvReal f μ x = ∫ y, f (x - y) ∂μ := rfl
    _ ≤ ∫ _y, M ∂μ := integral_mono hf (integrable_const M) fun y ↦ hM (x - y)
    _ = M * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- For a continuous function `f` on `AddCircle T` (`0 < T`) and a finite measure `μ`, the
convolution is bounded below by `(⨅ y, f y) * μ.real univ`. -/
theorem min_mul_mass_le_measureConvReal [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] (x : AddCircle T) :
    (⨅ y : AddCircle T, f y) * μ.real Set.univ ≤ measureConvReal f μ x := by
  have hbdd : BddBelow (Set.range f) := by
    rw [← Set.image_univ]
    exact isCompact_univ.bddBelow_image hf.continuousOn
  calc
    (⨅ y : AddCircle T, f y) * μ.real Set.univ = ∫ _y, (⨅ z : AddCircle T, f z) ∂μ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y, f (x - y) ∂μ :=
      integral_mono (integrable_const _) (integrable_sub_left_of_continuous hf μ x) fun y ↦
        ciInf_le hbdd (x - y)
    _ = measureConvReal f μ x := rfl

/-- For a continuous function `f` on `AddCircle T` (`0 < T`) and a finite measure `μ`, the
convolution is bounded above by `(⨆ y, f y) * μ.real univ`. -/
theorem measureConvReal_le_max_mul_mass [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] (x : AddCircle T) :
    measureConvReal f μ x ≤ (⨆ y : AddCircle T, f y) * μ.real Set.univ := by
  have hbdd : BddAbove (Set.range f) := by
    rw [← Set.image_univ]
    exact isCompact_univ.bddAbove_image hf.continuousOn
  exact measureConvReal_le_mul_mass (fun y ↦ le_ciSup hbdd y)
    (integrable_sub_left_of_continuous hf μ x)

private lemma iInf_pos_of_continuous_pos [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) (hpos : ∀ y, 0 < f y) :
    0 < ⨅ y : AddCircle T, f y := by
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hle : f y₀ ≤ ⨅ y : AddCircle T, f y := le_ciInf fun y ↦ hy₀ (Set.mem_univ y)
  exact lt_of_lt_of_le (hpos y₀) hle

private lemma measureReal_univ_pos_of_ne_zero {μ : Measure (AddCircle T)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) : 0 < μ.real Set.univ := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hμ) (measure_ne_top μ Set.univ)

/-- Convolution of a strictly positive continuous function on `AddCircle T` (`0 < T`) with a
nonzero finite Borel measure is strictly positive everywhere. -/
theorem measureConvReal_pos [Fact (0 < T)] {f : AddCircle T → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 < f y) {μ : Measure (AddCircle T)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (x : AddCircle T) :
    0 < measureConvReal f μ x := by
  have hm : 0 < ⨅ y : AddCircle T, f y := iInf_pos_of_continuous_pos hf hpos
  have hmass : 0 < μ.real Set.univ := measureReal_univ_pos_of_ne_zero hμ
  exact lt_of_lt_of_le (mul_pos hm hmass) (min_mul_mass_le_measureConvReal hf μ x)

/-- Convolution with a nonzero finite measure contracts the max-to-min oscillation ratio of any
strictly positive continuous function on `AddCircle T` (`0 < T`). -/
theorem measureConvReal_ratio_le [Fact (0 < T)] {f : AddCircle T → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 < f y) {μ : Measure (AddCircle T)} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    (⨆ x : AddCircle T, measureConvReal f μ x) / (⨅ x : AddCircle T, measureConvReal f μ x) ≤
      (⨆ y : AddCircle T, f y) / (⨅ y : AddCircle T, f y) := by
  set m : ℝ := ⨅ y : AddCircle T, f y
  set M : ℝ := ⨆ y : AddCircle T, f y
  set mass : ℝ := μ.real Set.univ
  have hm : 0 < m := iInf_pos_of_continuous_pos hf hpos
  have hmass : 0 < mass := measureReal_univ_pos_of_ne_zero hμ
  have hM_nonneg : 0 ≤ M := by
    have hbdd : BddAbove (Set.range f) := by
      rw [← Set.image_univ]
      exact isCompact_univ.bddAbove_image hf.continuousOn
    exact le_trans (hpos 0).le (le_ciSup hbdd 0)
  have hsup_le : (⨆ x : AddCircle T, measureConvReal f μ x) ≤ M * mass :=
    ciSup_le fun x ↦ measureConvReal_le_max_mul_mass hf μ x
  have hle_inf : m * mass ≤ ⨅ x : AddCircle T, measureConvReal f μ x :=
    le_ciInf fun x ↦ min_mul_mass_le_measureConvReal hf μ x
  have hinf_pos : 0 < ⨅ x : AddCircle T, measureConvReal f μ x :=
    lt_of_lt_of_le (mul_pos hm hmass) hle_inf
  calc
    (⨆ x : AddCircle T, measureConvReal f μ x) / (⨅ x : AddCircle T, measureConvReal f μ x)
      ≤ (M * mass) / (⨅ x : AddCircle T, measureConvReal f μ x) :=
        div_le_div_of_nonneg_right hsup_le hinf_pos.le
    _ ≤ (M * mass) / (m * mass) :=
        div_le_div_of_nonneg_left (mul_nonneg hM_nonneg hmass.le) (mul_pos hm hmass) hle_inf
    _ = M / m := mul_div_mul_right M m hmass.ne'

end Convolution

/-! ### Part 4: Fourier Coefficients of a Borel Measure on `AddCircle T` -/

section MeasureFourier

variable {T : ℝ}

/-- The `r`-th Fourier coefficient of a Borel measure `μ` on `AddCircle T`, defined by
`∫ x, fourier (-r) x ∂μ`. -/
noncomputable def measureFourierCoeff (μ : Measure (AddCircle T)) (r : ℤ) : ℂ :=
  ∫ x, fourier (-r) x ∂μ

/-- Definitional unfolding of `AddCircle.measureFourierCoeff`. -/
theorem measureFourierCoeff_def (μ : Measure (AddCircle T)) (r : ℤ) :
    measureFourierCoeff μ r = ∫ x, fourier (-r) x ∂μ := by rfl

/-- The zeroth Fourier coefficient of a measure `μ` on `AddCircle T` is its total mass
`(μ.real univ : ℂ)`. -/
@[simp] theorem measureFourierCoeff_zero (μ : Measure (AddCircle T)) :
    measureFourierCoeff μ 0 = (μ.real Set.univ : ℂ) := by
  rw [measureFourierCoeff_def]
  simp [integral_const, Complex.real_smul]

/-- The `r`-th Fourier coefficient of a Dirac mass `Measure.dirac a` is `fourier (-r) a`. -/
@[simp] theorem measureFourierCoeff_dirac (a : AddCircle T) (r : ℤ) :
    measureFourierCoeff (Measure.dirac a) r = fourier (-r) a := by
  rw [measureFourierCoeff_def, integral_dirac]

/-- Scaling a measure by `c : ℝ≥0∞` scales its Fourier coefficients by `(c.toReal : ℂ)`. -/
theorem measureFourierCoeff_smul (c : ℝ≥0∞) (μ : Measure (AddCircle T)) (r : ℤ) :
    measureFourierCoeff (c • μ) r = (c.toReal : ℂ) * measureFourierCoeff μ r := by
  rw [measureFourierCoeff_def, measureFourierCoeff_def, integral_smul_measure, Complex.real_smul]

private lemma integrable_fourier_of_isFiniteMeasure (μ : Measure (AddCircle T))
    [IsFiniteMeasure μ] (r : ℤ) : Integrable (fun x : AddCircle T ↦ fourier r x) μ := by
  refine Integrable.of_bound (map_continuous (fourier r)).aestronglyMeasurable 1 ?_
  filter_upwards with x
  simp [fourier_apply]

/-- Fourier coefficients are additive on finite Borel measures on `AddCircle T`. -/
theorem measureFourierCoeff_add (μ ν : Measure (AddCircle T)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (r : ℤ) :
    measureFourierCoeff (μ + ν) r = measureFourierCoeff μ r + measureFourierCoeff ν r := by
  rw [measureFourierCoeff_def, measureFourierCoeff_def, measureFourierCoeff_def]
  exact integral_add_measure
    (integrable_fourier_of_isFiniteMeasure μ (-r))
    (integrable_fourier_of_isFiniteMeasure ν (-r))

/-- Every Fourier coefficient of a finite Borel measure `μ` on `AddCircle T` has norm at most
the total mass `μ.real univ`. -/
theorem norm_measureFourierCoeff_le (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] (r : ℤ) :
    ‖measureFourierCoeff μ r‖ ≤ μ.real Set.univ := by
  rw [measureFourierCoeff_def]
  calc
    ‖∫ x, fourier (-r) x ∂μ‖ ≤ 1 * μ.real Set.univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards with x
      simp [fourier_apply]
    _ = μ.real Set.univ := one_mul _

/-- For an `ℝ≥0∞`-valued density `f` that is a.e. finite with respect to `AddCircle.haarAddCircle`,
the measure Fourier coefficients of `haarAddCircle.withDensity f` coincide with `fourierCoeff` of
`x ↦ ((f x).toReal : ℂ)`. -/
theorem measureFourierCoeff_haarAddCircle [Fact (0 < T)] {f : AddCircle T → ℝ≥0∞}
    (hf : AEMeasurable f haarAddCircle) (hf_lt : ∀ᵐ x ∂haarAddCircle, f x < ⊤) (r : ℤ) :
    measureFourierCoeff (haarAddCircle.withDensity f) r =
      fourierCoeff (fun x : AddCircle T ↦ ((f x).toReal : ℂ)) r := by
  rw [measureFourierCoeff_def, integral_withDensity_eq_integral_toReal_smul₀ hf hf_lt, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [Complex.real_smul, smul_eq_mul, mul_comm]

/-- For a nonnegative real-valued measurable density `f : AddCircle T → ℝ`, the measure Fourier
coefficients of `haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (f x))` equal
`fourierCoeff (fun x ↦ (f x : ℂ))`. -/
theorem measureFourierCoeff_haarAddCircle_ofReal [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : AEMeasurable f haarAddCircle) (hnonneg : ∀ x, 0 ≤ f x) (r : ℤ) :
    measureFourierCoeff (haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (f x))) r =
      fourierCoeff (fun x : AddCircle T ↦ (f x : ℂ)) r := by
  rw [measureFourierCoeff_haarAddCircle hf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; ext x; rw [ENNReal.toReal_ofReal (hnonneg x)]

end MeasureFourier

end AddCircle
