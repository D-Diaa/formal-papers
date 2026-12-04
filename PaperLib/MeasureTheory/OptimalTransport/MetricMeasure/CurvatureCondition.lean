/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Function.CheegerEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthetic Riemannian Curvature-Dimension Conditions

Infinitesimal Hilbertianity and synthetic Riemannian curvature-dimension conditions
`RCD(K, ∞)`, `RCD(K, N)`, and finite-dimensional `RCD(K, ∞)` on complete separable Borel
metric-measure spaces `(X, d, m)` (`TauCeti.MetricMeasureSpace`), built on `TauCeti.cheegerEnergy`,
`TauCeti.MetricMeasureSpace.CurvatureDimensionInfinity`, and
`TauCeti.MetricMeasureSpace.CurvatureDimension`.

All definitions and theorems are proved under standard Lean axioms. Note that
`TauCeti.MetricMeasureSpace.CurvatureDimension` (and hence `IsRCD`) constrains only
`M.reference`-absolutely continuous probability measures and does not enforce `M.support = Set.univ`
(for example, `(ℝ, |·|, δ₀)` satisfies `IsRCD M 0 1` with `M.support = {0} ≠ Set.univ`), whereas
`IsRCDInfinity` and `IsFiniteDimRCD` enforce full topological support `M.support = Set.univ` and
nonvanishing reference measure when `X` is nonempty.

## Main definitions

- `PaperLib.MeasureTheory.OptimalTransport.IsInfinitesimallyHilbertian`: infinitesimal Hilbertianity
  (parallelogram identity for `TauCeti.cheegerEnergy` on `TauCeti.cheegerEnergyDomain`).
- `PaperLib.MeasureTheory.OptimalTransport.IsRCDInfinity`: the infinite-dimensional Riemannian
  curvature-dimension condition `RCD(K, ∞)`.
- `PaperLib.MeasureTheory.OptimalTransport.IsRCD`: the finite-dimensional Riemannian
  curvature-dimension condition `RCD(K, N)`.
- `PaperLib.MeasureTheory.OptimalTransport.IsFiniteDimRCD`: finite-dimensional `RCD(K, ∞)` spaces
  (`RCD(K, ∞)` together with `RCD(K', N)` for some `K' : ℝ` and `1 ≤ N`).
- `PaperLib.MeasureTheory.OptimalTransport.pairDiracMetricMeasure`: the two-point Dirac
  metric-measure space `(ℝ, |·|, δ₀ + δ₁)`.

## Main results

- `PaperLib.MeasureTheory.OptimalTransport.isInfinitesimallyHilbertian_def`,
  `PaperLib.MeasureTheory.OptimalTransport.isRCDInfinity_def`,
  `PaperLib.MeasureTheory.OptimalTransport.isRCD_def`,
  `PaperLib.MeasureTheory.OptimalTransport.isFiniteDimRCD_def`: definitional characterizations.
- `PaperLib.MeasureTheory.OptimalTransport.cheegerEnergy_eq_zero_of_subsingleton`,
  `PaperLib.MeasureTheory.OptimalTransport.isInfinitesimallyHilbertian_of_subsingleton`: vanishing
  Cheeger energy and infinitesimal Hilbertianity on subsingleton spaces.
- `PaperLib.MeasureTheory.OptimalTransport.IsRCDInfinity.mono`,
  `PaperLib.MeasureTheory.OptimalTransport.IsRCDInfinity.support_eq_univ`,
  `PaperLib.MeasureTheory.OptimalTransport.IsRCDInfinity.reference_ne_zero`: monotonicity, full
  support, and nonvanishing reference measure under `RCD(K, ∞)`.
- `PaperLib.MeasureTheory.OptimalTransport.IsRCD.mono`,
  `PaperLib.MeasureTheory.OptimalTransport.IsRCD.mono_dimension`: curvature and dimension
  monotonicity of `RCD(K, N)`.
- `PaperLib.MeasureTheory.OptimalTransport.IsFiniteDimRCD.mono`,
  `PaperLib.MeasureTheory.OptimalTransport.IsFiniteDimRCD.support_eq_univ`,
  `PaperLib.MeasureTheory.OptimalTransport.IsFiniteDimRCD.reference_ne_zero`: monotonicity, full
  support, and nonvanishing reference measure under finite-dimensional `RCD(K, ∞)`.
- `PaperLib.MeasureTheory.OptimalTransport.isRCDInfinity_dirac_punit`,
  `PaperLib.MeasureTheory.OptimalTransport.isRCDInfinity_dirac_unit`: one-point Dirac spaces
  satisfy `RCD(K, ∞)` for every `K : ℝ`.
- `PaperLib.MeasureTheory.OptimalTransport.pairDiracMetricMeasure_reference_def`,
  `PaperLib.MeasureTheory.OptimalTransport.reference_pairDiracMetricMeasure`,
  `PaperLib.MeasureTheory.OptimalTransport.pairDiracMetricMeasure_isInfinitesimallyHilbertian`,
  `PaperLib.MeasureTheory.OptimalTransport.pairDiracMetricMeasure_not_isRCDInfinity`,
  `PaperLib.MeasureTheory.OptimalTransport.pairDiracMetricMeasure_not_isFiniteDimRCD`: separation
  between infinitesimal Hilbertianity and `RCD(K, ∞)` on `ℝ`.

## References

* L. Ambrosio, N. Gigli, and G. Savaré, *Metric measure spaces with Riemannian Ricci curvature
  bounded from below*, Duke Math. J. **163** (2014), 1405–1490, doi:10.1215/00127094-2681605.
* M. Erbar, K. Kuwada, and K.-T. Sturm, *On the equivalence of the entropic curvature-dimension
  condition and Bochner's inequality on metric measure spaces*, Invent. Math. **201** (2015),
  993–1071, doi:10.1007/s00222-014-0563-7.
* K.-T. Sturm, *On the geometry of metric measure spaces*, Acta Math. **196** (2006), 65–131,
  doi:10.1007/s11511-006-0002-8.
* J. Lott and C. Villani, *Ricci curvature for metric-measure spaces via optimal transport*,
  Ann. of Math. **169** (2009), 903–991, doi:10.4007/annals.2009.169.903.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.OptimalTransport

universe u

/-! ### Infinitesimal Hilbertianity and Subsingletons -/

section InfinitesimalHilbertianity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- A metric-measure space is **infinitesimally Hilbertian** when its Cheeger energy satisfies the
parallelogram identity on `TauCeti.cheegerEnergyDomain M.reference`. -/
def IsInfinitesimallyHilbertian (M : TauCeti.MetricMeasureSpace X) : Prop :=
  ∀ f ∈ TauCeti.cheegerEnergyDomain M.reference,
    ∀ g ∈ TauCeti.cheegerEnergyDomain M.reference,
      TauCeti.cheegerEnergy M.reference (f + g) +
          TauCeti.cheegerEnergy M.reference (f - g) =
        2 * (TauCeti.cheegerEnergy M.reference f +
          TauCeti.cheegerEnergy M.reference g)

/-- Definitional characterization of `IsInfinitesimallyHilbertian`. -/
theorem isInfinitesimallyHilbertian_def (M : TauCeti.MetricMeasureSpace X) :
    IsInfinitesimallyHilbertian M ↔
      ∀ f ∈ TauCeti.cheegerEnergyDomain M.reference,
        ∀ g ∈ TauCeti.cheegerEnergyDomain M.reference,
          TauCeti.cheegerEnergy M.reference (f + g) +
              TauCeti.cheegerEnergy M.reference (f - g) =
            2 * (TauCeti.cheegerEnergy M.reference f +
              TauCeti.cheegerEnergy M.reference g) :=
  Iff.rfl

/-- On any subsingleton extended pseudometric measurable space, the Cheeger energy vanishes
identically on `L²`. -/
theorem cheegerEnergy_eq_zero_of_subsingleton {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [Subsingleton Y] (m : Measure Y) (f : Lp ℝ 2 m) :
    TauCeti.cheegerEnergy m f = 0 := by
  have hu_lip : LipschitzWith 0 (f : Y → ℝ) := fun x y ↦ by
    rw [Subsingleton.elim x y]; simp
  have hu_mem : MemLp (f : Y → ℝ) 2 m := Lp.memLp f
  have htoLp : hu_mem.toLp (f : Y → ℝ) = f := Lp.toLp_coeFn f hu_mem
  have hle := TauCeti.cheegerEnergy_le_lintegral hu_lip hu_mem
  rw [htoLp] at hle
  have hloc : ∀ x : Y, TauCeti.localLipschitzConstant (f : Y → ℝ) x = 0 := fun x ↦
    nonpos_iff_eq_zero.1 <| TauCeti.localLipschitzConstant_le_of_eventually_le <|
      Eventually.of_forall fun y ↦ by rw [Subsingleton.elim y x]; simp
  simp only [hloc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_zero, ENNReal.zero_div] at hle
  exact nonpos_iff_eq_zero.1 hle

/-- Every subsingleton complete separable Borel metric-measure space is infinitesimally
Hilbertian. -/
theorem isInfinitesimallyHilbertian_of_subsingleton [Subsingleton X]
    (M : TauCeti.MetricMeasureSpace X) : IsInfinitesimallyHilbertian M := by
  intro f _ g _
  simp only [cheegerEnergy_eq_zero_of_subsingleton, add_zero, mul_zero]

end InfinitesimalHilbertianity

/-! ### Synthetic RCD Conditions -/

section RCD

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- The infinite-dimensional **Riemannian curvature-dimension condition** `RCD(K, ∞)`:
`CD(K, ∞)` together with infinitesimal Hilbertianity. -/
def IsRCDInfinity (M : TauCeti.MetricMeasureSpace X) (K : ℝ) : Prop :=
  M.CurvatureDimensionInfinity K ∧ IsInfinitesimallyHilbertian M

/-- Definitional characterization of `IsRCDInfinity`. -/
theorem isRCDInfinity_def (M : TauCeti.MetricMeasureSpace X) (K : ℝ) :
    IsRCDInfinity M K ↔
      M.CurvatureDimensionInfinity K ∧ IsInfinitesimallyHilbertian M :=
  Iff.rfl

/-- Monotonicity of `RCD(K, ∞)` in the curvature lower bound `K`. -/
@[gcongr]
theorem IsRCDInfinity.mono {M : TauCeti.MetricMeasureSpace X} {K K' : ℝ}
    (h : IsRCDInfinity M K) (hK : K' ≤ K) : IsRCDInfinity M K' :=
  ⟨h.left.mono hK, h.right⟩

/-- Every `RCD(K, ∞)` space has full topological support `M.support = Set.univ`. -/
theorem IsRCDInfinity.support_eq_univ {M : TauCeti.MetricMeasureSpace X} {K : ℝ}
    (h : IsRCDInfinity M K) : M.support = Set.univ :=
  h.left.support_eq_univ

/-- On a nonempty underlying space, any `RCD(K, ∞)` space has nonvanishing reference measure. -/
theorem IsRCDInfinity.reference_ne_zero [Nonempty X] {M : TauCeti.MetricMeasureSpace X}
    {K : ℝ} (h : IsRCDInfinity M K) : M.reference ≠ 0 := by
  intro hzero
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ M.support := h.support_eq_univ ▸ Set.mem_univ x
  rw [TauCeti.MetricMeasureSpace.mem_support_iff, hzero] at hx
  simpa using hx Set.univ Filter.univ_mem

/-- The finite-dimensional **Riemannian curvature-dimension condition** `RCD(K, N)`:
`CD(K, N)` together with infinitesimal Hilbertianity. Note that
`TauCeti.MetricMeasureSpace.CurvatureDimension` does not enforce `M.support = Set.univ`. -/
def IsRCD (M : TauCeti.MetricMeasureSpace X) (K N : ℝ) : Prop :=
  M.CurvatureDimension K N ∧ IsInfinitesimallyHilbertian M

/-- Definitional characterization of `IsRCD`. -/
theorem isRCD_def (M : TauCeti.MetricMeasureSpace X) (K N : ℝ) :
    IsRCD M K N ↔ M.CurvatureDimension K N ∧ IsInfinitesimallyHilbertian M :=
  Iff.rfl

/-- Monotonicity of `RCD(K, N)` in the curvature lower bound `K`. -/
@[gcongr]
theorem IsRCD.mono {M : TauCeti.MetricMeasureSpace X} {K K' N : ℝ}
    (h : IsRCD M K N) (hK : K' ≤ K) : IsRCD M K' N :=
  ⟨h.left.mono hK, h.right⟩

/-- Monotonicity of `RCD(K, N)` in the dimension upper bound `N`. -/
@[gcongr]
theorem IsRCD.mono_dimension {M : TauCeti.MetricMeasureSpace X} {K N N' : ℝ}
    (h : IsRCD M K N) (hN : N ≤ N') : IsRCD M K N' :=
  ⟨h.left.mono_dimension hN, h.right⟩

/-- A **finite-dimensional `RCD(K, ∞)` space**: `RCD(K, ∞)` together with `RCD(K', N)` for some
`K' : ℝ` and `1 ≤ N`. -/
def IsFiniteDimRCD (M : TauCeti.MetricMeasureSpace X) (K : ℝ) : Prop :=
  IsRCDInfinity M K ∧ ∃ (K' N : ℝ), 1 ≤ N ∧ IsRCD M K' N

/-- Definitional characterization of `IsFiniteDimRCD`. -/
theorem isFiniteDimRCD_def (M : TauCeti.MetricMeasureSpace X) (K : ℝ) :
    IsFiniteDimRCD M K ↔
      IsRCDInfinity M K ∧ ∃ (K' N : ℝ), 1 ≤ N ∧ IsRCD M K' N :=
  Iff.rfl

/-- Monotonicity of `IsFiniteDimRCD` in the curvature lower bound `K`. -/
@[gcongr]
theorem IsFiniteDimRCD.mono {M : TauCeti.MetricMeasureSpace X} {K K' : ℝ}
    (h : IsFiniteDimRCD M K) (hK : K' ≤ K) : IsFiniteDimRCD M K' :=
  ⟨h.left.mono hK, h.right⟩

/-- Every finite-dimensional `RCD(K, ∞)` space has full topological support
`M.support = Set.univ`. -/
theorem IsFiniteDimRCD.support_eq_univ {M : TauCeti.MetricMeasureSpace X} {K : ℝ}
    (h : IsFiniteDimRCD M K) : M.support = Set.univ :=
  h.left.support_eq_univ

/-- On a nonempty underlying space, any finite-dimensional `RCD(K, ∞)` space has nonvanishing
reference measure. -/
theorem IsFiniteDimRCD.reference_ne_zero [Nonempty X] {M : TauCeti.MetricMeasureSpace X}
    {K : ℝ} (h : IsFiniteDimRCD M K) : M.reference ≠ 0 :=
  h.left.reference_ne_zero

end RCD

/-! ### One-Point Dirac Spaces and Separating Two-Point Witness -/

section Witnesses

/-- The universe-polymorphic one-point Dirac space `(PUnit.{u + 1}, d, δ_⋆)` satisfies `RCD(K, ∞)`
for every `K : ℝ`. -/
theorem isRCDInfinity_dirac_punit (K : ℝ) :
    IsRCDInfinity (TauCeti.MetricMeasureSpace.ofFinite
      (Measure.dirac (PUnit.unit : PUnit.{u + 1}))) K := by
  refine ⟨⟨?_, ?_⟩, isInfinitesimallyHilbertian_of_subsingleton _⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    rw [TauCeti.MetricMeasureSpace.mem_support_iff,
      TauCeti.MetricMeasureSpace.reference_ofFinite]
    intro U hU
    rw [Measure.dirac_apply_of_mem]
    · exact zero_lt_one
    · rw [Subsingleton.elim PUnit.unit x]; exact mem_of_mem_nhds hU
  · intro μ₀ μ₁ _ _
    have hμ : ∀ μ : TauCeti.WassersteinSpace 2 PUnit.{u + 1},
        (μ : Measure PUnit.{u + 1}) = Measure.dirac PUnit.unit := fun μ ↦ by
      apply Measure.ext
      intro s _
      by_cases h : PUnit.unit ∈ s
      · rw [Measure.dirac_apply_of_mem h]
        have hs : s = Set.univ := by ext y; simp [Subsingleton.elim y PUnit.unit, h]
        rw [hs, measure_univ]
      · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem h]
        have hs : s = ∅ := by ext y; simp [Subsingleton.elim y PUnit.unit, h]
        rw [hs, measure_empty]
    have h01 : μ₀ = μ₁ :=
      TauCeti.WassersteinSpace.ext (Subtype.ext ((hμ μ₀).trans (hμ μ₁).symm))
    subst h01
    refine ⟨fun _ ↦ μ₀, ⟨rfl, rfl, fun s _ t _ ↦ by simp⟩, ?_⟩
    rw [TauCeti.convexAlong_def]
    intro t _
    have hm : (μ₀ : Measure PUnit.{u + 1}) = Measure.dirac PUnit.unit := hμ μ₀
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hm, TauCeti.boltzmannEntropy_self]
    simp

/-- The one-point Dirac space `(Unit, d, δ_())` satisfies `RCD(K, ∞)` for every `K : ℝ`. -/
theorem isRCDInfinity_dirac_unit (K : ℝ) :
    IsRCDInfinity (TauCeti.MetricMeasureSpace.ofFinite (Measure.dirac ())) K :=
  isRCDInfinity_dirac_punit.{0} K

/-- The two-point Dirac metric-measure space on `ℝ` with reference measure `δ₀ + δ₁`. -/
def pairDiracMetricMeasure : TauCeti.MetricMeasureSpace ℝ :=
  TauCeti.MetricMeasureSpace.ofFinite (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))

/-- Definitional reference measure of `pairDiracMetricMeasure`. -/
theorem pairDiracMetricMeasure_reference_def :
    pairDiracMetricMeasure.reference = Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) :=
  TauCeti.MetricMeasureSpace.reference_ofFinite _

/-- The reference measure of `pairDiracMetricMeasure` is `Measure.dirac 0 + Measure.dirac 1`. -/
@[simp]
theorem reference_pairDiracMetricMeasure :
    pairDiracMetricMeasure.reference = Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) :=
  pairDiracMetricMeasure_reference_def

private theorem cheegerEnergy_pairDirac_eq_zero
    (f : Lp ℝ 2 (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) :
    TauCeti.cheegerEnergy (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) f = 0 := by
  let a : ℝ := (f : ℝ → ℝ) 0
  let b : ℝ := (f : ℝ → ℝ) 1
  let g : ℝ → ℝ := fun x ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (2 * x - 1 / 2)
  let u : ℝ → ℝ := fun x ↦ a + (b - a) * g x
  have hg_lip : LipschitzWith 2 g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (Set.abs_projIcc_sub_projIcc zero_le_one).trans <| by
      simp only [Real.dist_eq, NNReal.coe_ofNat]
      rw [show (2 * x - 1 / 2) - (2 * y - 1 / 2) = 2 * (x - y) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hu_lip : LipschitzWith (‖b - a‖₊ * 2) u :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [u, Real.dist_eq, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
      rw [show a + (b - a) * g x - (a + (b - a) * g y) = (b - a) * (g x - g y) by ring,
        abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hg_lip.dist_le_mul x y)
        (abs_nonneg _)
  have hu_mem : MemLp u 2 (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) :=
    MemLp.of_bound hu_lip.continuous.aestronglyMeasurable (|a| + |b - a|)
      (Eventually.of_forall fun x ↦ by
        have hm := (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * x - 1 / 2)).property
        have hg01 : |g x| ≤ 1 := abs_le.2 ⟨by linarith [hm.left], hm.right⟩
        simpa only [u, Real.norm_eq_abs] using (abs_add_le _ _).trans <| by
          rw [abs_mul]; exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hg01) _)
  have hu0 : ∀ y ∈ Metric.ball (0 : ℝ) (1 / 4), u y = a := fun y hy ↦ by
    have hy' : 2 * y - 1 / 2 ≤ 0 := by
      have := abs_lt.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hy : |y| < 1 / 4)
      linarith
    dsimp only [u, g]
    rw [Set.projIcc_of_le_left zero_le_one hy']
    simp
  have hu1 : ∀ y ∈ Metric.ball (1 : ℝ) (1 / 4), u y = b := fun y hy ↦ by
    have hy' : 1 ≤ 2 * y - 1 / 2 := by
      have := abs_lt.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hy : |y - 1| < 1 / 4)
      linarith
    dsimp only [u, g]
    rw [Set.projIcc_of_right_le zero_le_one hy']
    simp
  have hloc (c : ℝ) (v : ℝ) (hc : ∀ y ∈ Metric.ball c (1 / 4), u y = v) :
      TauCeti.localLipschitzConstant u c = 0 := nonpos_iff_eq_zero.1 <|
    TauCeti.localLipschitzConstant_le_of_eventually_le <| by
      filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds c (by norm_num : (0 : ℝ) < 1 / 4))] with y hy
      rw [hc y hy, hc c (Metric.mem_ball_self (by norm_num))]
      simp
  have htoLp : hu_mem.toLp u = f := Lp.ext_iff.2 <| (hu_mem.coeFn_toLp).trans <| by
    change ∀ᵐ x ∂(Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)), u x = (f : ℝ → ℝ) x
    rw [ae_add_measure_iff]
    exact ⟨by simp [a, hu0 0 (Metric.mem_ball_self (by norm_num))],
      by simp [b, hu1 1 (Metric.mem_ball_self (by norm_num))]⟩
  have hle := TauCeti.cheegerEnergy_le_lintegral hu_lip hu_mem
  rw [htoLp, lintegral_add_measure,
    lintegral_dirac' _ (hu_lip.continuous.measurable_localLipschitzConstant.pow_const 2),
    lintegral_dirac' _ (hu_lip.continuous.measurable_localLipschitzConstant.pow_const 2),
    hloc 0 a hu0, hloc 1 b hu1] at hle
  exact nonpos_iff_eq_zero.1 (by simpa using hle)

/-- `pairDiracMetricMeasure` is infinitesimally Hilbertian (its Cheeger energy vanishes identically
on `L²`). This provides a nontrivial positive witness for `IsInfinitesimallyHilbertian`. -/
theorem pairDiracMetricMeasure_isInfinitesimallyHilbertian :
    IsInfinitesimallyHilbertian pairDiracMetricMeasure := by
  have hzero : ∀ (m : Measure ℝ), m = Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) →
      ∀ f : Lp ℝ 2 m, TauCeti.cheegerEnergy m f = 0 := by
    rintro _ rfl f
    exact cheegerEnergy_pairDirac_eq_zero f
  intro f _ g _
  simp [hzero _ pairDiracMetricMeasure_reference_def]

/-- `pairDiracMetricMeasure` has support `{0, 1}` and therefore satisfies `RCD(K, ∞)` for no
`K : ℝ`. -/
theorem pairDiracMetricMeasure_not_isRCDInfinity (K : ℝ) :
    ¬ IsRCDInfinity pairDiracMetricMeasure K := by
  intro h
  have hsupp : pairDiracMetricMeasure.support = {(0 : ℝ), 1} := by
    rw [TauCeti.MetricMeasureSpace.support_def, pairDiracMetricMeasure_reference_def]
    ext x
    simp only [Measure.mem_support_iff_forall, FunLike.coe_add, Pi.add_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ by
      by_contra hne
      push Not at hne
      have hpos := hx (({(0 : ℝ)} ∪ {(1 : ℝ)})ᶜ)
        ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
          (by simp [hne.left, hne.right]))
      simp [Measure.dirac_apply'] at hpos, fun hU ↦ ?_⟩
    rcases hU with rfl | rfl <;> intro U hU
    · exact lt_of_lt_of_le
        (by rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one) le_self_add
    · exact lt_of_lt_of_le
        (by rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one) le_add_self
  exact TauCeti.MetricMeasureSpace.not_curvatureDimensionInfinity_of_support_eq_pair
    (zero_ne_one : (0 : ℝ) ≠ 1) hsupp K h.left

/-- `pairDiracMetricMeasure` fails `IsFiniteDimRCD` for every `K : ℝ`. -/
theorem pairDiracMetricMeasure_not_isFiniteDimRCD (K : ℝ) :
    ¬ IsFiniteDimRCD pairDiracMetricMeasure K :=
  fun h ↦ pairDiracMetricMeasure_not_isRCDInfinity K h.left

-- Sharpness check: `IsRCD` alone does not enforce `M.support = Set.univ`.
example : let M : TauCeti.MetricMeasureSpace ℝ :=
    TauCeti.MetricMeasureSpace.ofFinite (Measure.dirac (0 : ℝ))
    IsRCD M 0 1 ∧ M.reference ≠ 0 ∧ M.support ≠ Set.univ := by
  intro M
  have hMref : M.reference = Measure.dirac (0 : ℝ) :=
    TauCeti.MetricMeasureSpace.reference_ofFinite _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
    intro μ₀ μ₁ hμ₀ hμ₁ hb₀ _
    have hm_eq : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        (μ : Measure ℝ) ≪ M.reference → (μ : Measure ℝ) = Measure.dirac 0 := by
      intro μ hμ
      rw [hMref] at hμ
      apply Measure.ext
      intro s hs
      have hc : (μ : Measure ℝ) ({(0 : ℝ)}ᶜ) = 0 := hμ (by simp)
      by_cases h0s : (0 : ℝ) ∈ s
      · rw [Measure.dirac_apply_of_mem h0s]
        have hsub : sᶜ ⊆ {(0 : ℝ)}ᶜ := fun x hx h0 ↦
          hx (by simp only [Set.mem_singleton_iff] at h0; rwa [h0])
        have hsc : (μ : Measure ℝ) sᶜ = 0 := measure_mono_null hsub hc
        have h1 := measure_add_measure_compl hs (μ := (μ : Measure ℝ))
        rw [hsc, add_zero, measure_univ] at h1
        exact h1
      · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s]
        have hsub : s ⊆ {(0 : ℝ)}ᶜ := fun x hx h0 ↦
          h0s (by rw [Set.mem_singleton_iff.1 h0] at hx; exact hx)
        exact measure_mono_null hsub hc
    have h0 := hm_eq μ₀ hμ₀
    have h1 := hm_eq μ₁ hμ₁
    have heq : μ₀ = μ₁ := TauCeti.WassersteinSpace.ext (Subtype.ext (h0.trans h1.symm))
    subst heq
    refine ⟨Measure.dirac ((0 : ℝ), (0 : ℝ)), ?_, fun _ ↦ μ₀, ?_, fun t ht ↦ ?_⟩
    · rw [TauCeti.isOptimalCoupling_iff]
      refine ⟨⟨?_, ?_⟩, fun q' _ ↦ ?_⟩
      · rw [Measure.fst, Measure.map_dirac' measurable_fst, h0]
      · rw [Measure.snd, Measure.map_dirac' measurable_snd, h0]
      · simp [lintegral_dirac]
    · exact ⟨rfl, rfl, fun s _ t _ ↦ by simp⟩
    · refine ⟨hμ₀, hb₀, fun N' _ ↦ ?_⟩
      rw [TauCeti.renyiEntropy_def, TauCeti.internalEnergy_def]
      have hsing : (↑↑μ₀ : Measure ℝ).singularPart M.reference = 0 :=
        (Measure.singularPart_eq_zero (μ := (↑↑μ₀ : Measure ℝ)) (ν := M.reference)).2 hμ₀
      have hrn : (↑↑μ₀ : Measure ℝ).rnDeriv M.reference =ᵐ[M.reference] 1 := by
        rw [h0, hMref]
        exact Measure.rnDeriv_self _
      have hrn0 : (↑↑μ₀ : Measure ℝ).rnDeriv M.reference 0 = 1 := by
        have h := ae_iff.1 hrn
        by_contra hne
        have hmem : (0 : ℝ) ∈ {a | ¬ (↑↑μ₀ : Measure ℝ).rnDeriv M.reference a = 1} := hne
        have hnull := measure_mono_null (Set.singleton_subset_iff.mpr hmem) h
        rw [hMref] at hnull
        simp at hnull
      rw [hsing, FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero]
      have hl1 : ∫⁻ x, ENNReal.ofReal (-(((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal *
          ((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal ^ (-N'⁻¹))) ∂M.reference = 0 := by
        have hcon : (fun x ↦ ENNReal.ofReal (-(((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal *
            ((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal ^ (-N'⁻¹)))) =ᵐ[M.reference]
            fun _ ↦ 0 := by
          filter_upwards [hrn] with x hx
          simp [hx]
        rw [lintegral_congr_ae hcon, lintegral_zero]
      have hl2 : ∫⁻ x, ENNReal.ofReal (- -(((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal *
          ((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal ^ (-N'⁻¹))) ∂M.reference = 1 := by
        have hcon : (fun x ↦ ENNReal.ofReal (- -(((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal *
            ((↑↑μ₀ : Measure ℝ).rnDeriv M.reference x).toReal ^ (-N'⁻¹)))) =ᵐ[M.reference]
            fun _ ↦ 1 := by
          filter_upwards [hrn] with x hx
          simp [hx]
        rw [lintegral_congr_ae hcon, lintegral_const, hMref]
        simp
      rw [hl1, hl2]
      have hlint : ∫⁻ (z : ℝ × ℝ),
            TauCeti.distortionTau 0 N' (1 - t) (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.fst ^ (-N'⁻¹) +
            TauCeti.distortionTau 0 N' t (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.snd ^ (-N'⁻¹) ∂Measure.dirac (0, 0) = 1 := by
        have hcon : (fun z : ℝ × ℝ ↦
            TauCeti.distortionTau 0 N' (1 - t) (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.fst ^ (-N'⁻¹) +
            TauCeti.distortionTau 0 N' t (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.snd ^ (-N'⁻¹)) =ᵐ[Measure.dirac ((0 : ℝ), 0)]
            fun _ ↦ 1 := by
          rw [EventuallyEq, ae_iff]
          have hsub : {z : ℝ × ℝ | ¬ (TauCeti.distortionTau 0 N' (1 - t) (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.fst ^ (-N'⁻¹) +
              TauCeti.distortionTau 0 N' t (dist z.fst z.snd) *
              (↑↑μ₀ : Measure ℝ).rnDeriv M.reference z.snd ^ (-N'⁻¹) = 1)} ⊆
              {((0 : ℝ), (0 : ℝ))}ᶜ := by
            intro z hz h0z
            rw [Set.mem_singleton_iff.1 h0z] at hz
            apply hz
            simp only [dist_self, TauCeti.distortionTau_zero_right, hrn0, ENNReal.one_rpow,
              mul_one]
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.right) ht.left]
            norm_num
          exact measure_mono_null hsub (by simp)
        rw [lintegral_congr_ae hcon, lintegral_const, measure_univ, mul_one]
      rw [hlint]
      norm_num
  · intro f _ g _
    have hzero : ∀ (m : Measure ℝ), m = Measure.dirac 0 →
        ∀ h : Lp ℝ 2 m, TauCeti.cheegerEnergy m h = 0 := by
      rintro _ rfl h
      let a : ℝ := (h : ℝ → ℝ) 0
      let u : ℝ → ℝ := fun _ ↦ a
      have hu_lip : LipschitzWith 0 u := LipschitzWith.const' a
      have hu_mem : MemLp u 2 (Measure.dirac 0) :=
        MemLp.of_bound (continuous_const.aestronglyMeasurable) |a|
          (Eventually.of_forall fun _ ↦ by simp [u])
      have htoLp : hu_mem.toLp u = h := Lp.ext_iff.2 <| (hu_mem.coeFn_toLp).trans <| by
        change ∀ᵐ x ∂Measure.dirac 0, u x = (h : ℝ → ℝ) x
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ u x = (h : ℝ → ℝ) x} ⊆ {(0 : ℝ)}ᶜ := fun x hx h0 ↦ hx (by
          have hx0 : x = 0 := Set.mem_singleton_iff.1 h0
          subst hx0; rfl)
        exact measure_mono_null hsub (by simp)
      have hle := TauCeti.cheegerEnergy_le_lintegral hu_lip hu_mem
      rw [htoLp, lintegral_dirac' _
        (hu_lip.continuous.measurable_localLipschitzConstant.pow_const 2)] at hle
      have hloc : TauCeti.localLipschitzConstant u 0 = 0 := nonpos_iff_eq_zero.1 <|
        TauCeti.localLipschitzConstant_le_of_eventually_le <| Eventually.of_forall fun y ↦ by
          simp [u]
      rw [hloc] at hle
      exact nonpos_iff_eq_zero.1 (by simpa using hle)
    simp [hzero _ hMref]
  · intro h0
    have hset : M.reference Set.univ = 0 := by rw [h0]; rfl
    rw [hMref] at hset
    simp at hset
  · intro h
    have h1 : (1 : ℝ) ∈ M.support := h ▸ Set.mem_univ 1
    rw [TauCeti.MetricMeasureSpace.mem_support_iff] at h1
    have hpos := h1 {0}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds (by norm_num))
    rw [hMref] at hpos
    simp at hpos

end Witnesses

end PaperLib.MeasureTheory.OptimalTransport
