module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Upper Half-Space Carleson Boxes, Cone–Lattice Theory, Dyadic Equivalence, and Tent-Space Embedding

This module develops the half-open Carleson box formulation `Q(B(c, r)) = B(c, r) × (0, r]` on
pseudometric measure spaces `(X, μ)` and establishes its interoperability with the open Carleson
tent theory (`PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure`), doubling metric measure
spaces (`PaperLib.Analysis.MetricMeasure.DoublingMeasure`), and Euclidean dyadic cubes
(`TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube`).

## Main declarations

* `Analysis.CarlesonHardyInterop.CarlesonBox`: half-open upper-half-space Carleson box
  `Metric.ball c r ×ˢ Set.Ioc 0 r`, with `_def`, `mem_carlesonBox_iff`, measurability, emptiness,
  nonemptiness, monotonicity, and bidirectional inclusions with `MeasureTheory.carlesonTent`.
* `Analysis.CarlesonHardyInterop.IsCarlesonMeasureWith`,
  `Analysis.CarlesonHardyInterop.IsCarlesonMeasure`,
  `Analysis.CarlesonHardyInterop.carlesonConstant`: Carleson box measures and their sharp Carleson
  constant, together with full API (`_def`, `_iff`, attainment, monotonicity in both measures,
  subadditivity, positive homogeneity).
* `Analysis.CarlesonHardyInterop.isCarlesonMeasure_add_smul_cone`,
  `Analysis.CarlesonHardyInterop.isCarlesonMeasure_of_le`,
  `Analysis.CarlesonHardyInterop.isCarlesonMeasure_sup`,
  `Analysis.CarlesonHardyInterop.isCarlesonMeasure_inf`: convex-cone and lattice stability of
  Carleson measures.
* `Analysis.CarlesonHardyInterop.isCarlesonMeasure_iff_tent`,
  `Analysis.CarlesonHardyInterop.carlesonConstant_le_mul_carlesonConst`: quantitative bidirectional
  equivalence between box and open-tent Carleson measures on doubling spaces.
* `Analysis.CarlesonHardyInterop.IsDyadicScaleCarlesonWith`,
  `Analysis.CarlesonHardyInterop.isCarlesonMeasure_iff_dyadicScale`: dyadic-scale equivalence on
  general doubling metric measure spaces.
* `Analysis.CarlesonHardyInterop.DyadicCarlesonBox`,
  `Analysis.CarlesonHardyInterop.IsDyadicCubeCarlesonWith`,
  `Analysis.CarlesonHardyInterop.isCarlesonMeasure_iff_dyadicCube`: dyadic-cube-to-continuous
  Carleson box equivalence on `ι → ℝ`.
* `Analysis.CarlesonHardyInterop.tentSpaceInfENorm`,
  `Analysis.CarlesonHardyInterop.carleson_nontangentialMaximal_embedding`,
  `Analysis.CarlesonHardyInterop.eLpNorm_le_carlesonConstant_mul_tentSpaceInfENorm`: tent-space
  `T^p_∞` extended norm and Carleson's `L^p` nontangential maximal embedding theorem via Vitali
  covering.
* Non-vacuity and sharpness witnesses on `(ℝ, volume)` and `(Fin 1 → ℝ, volume)`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Analysis.CarlesonHardyInterop

private lemma exists_zpow_two_bounds {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, (2 : ℝ) ^ (k - 1) < r ∧ r ≤ (2 : ℝ) ^ k := by
  refine ⟨⌈Real.log r / Real.log 2⌉, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlt : ((⌈Real.log r / Real.log 2⌉ - 1 : ℤ) : ℝ) < Real.log r / Real.log 2 := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log r / Real.log 2)]
    have hmul : ((⌈Real.log r / Real.log 2⌉ - 1 : ℤ) : ℝ) * Real.log 2 < Real.log r :=
      (lt_div_iff₀ hlog2).mp hlt
    rw [← Real.exp_log hr, ← Real.rpow_intCast (2 : ℝ),
      Real.rpow_def_of_pos two_pos, mul_comm]
    exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hmul)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle : Real.log r / Real.log 2 ≤ (⌈Real.log r / Real.log 2⌉ : ℝ) :=
      Int.le_ceil _
    have hmul : Real.log r ≤ (⌈Real.log r / Real.log 2⌉ : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp hle
    rw [← Real.exp_log hr, ← Real.rpow_intCast (2 : ℝ),
      Real.rpow_def_of_pos two_pos, mul_comm]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hmul)

private lemma zpow_two_lt_two_mul_of_pred_lt {r : ℝ} {k : ℤ} (h : (2 : ℝ) ^ (k - 1) < r) :
    (2 : ℝ) ^ k < 2 * r := by
  have hk : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← zpow_one_add₀ two_ne_zero, add_sub_cancel]
  linarith

private lemma volume_ball_pi {ι : Type*} [Fintype ι] (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ι → ℝ)) (Metric.ball c r) = ENNReal.ofReal ((2 * r) ^ Fintype.card ι) := by
  have hball : Metric.ball c r = Set.univ.pi fun i ↦ Set.Ioo (c i - r) (c i + r) := by
    ext x
    simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq, Set.mem_univ_pi, Set.mem_Ioo,
      abs_sub_lt_iff]
    constructor <;> intro h i <;> constructor <;> linarith [h i]
  rw [hball, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ioo, add_sub_sub_cancel, ← two_mul, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-! ### 1. Upper-Half-Space Carleson Boxes and Tent–Box Geometry -/

section CarlesonBox

variable {X : Type*} [PseudoMetricSpace X]

/-- The half-open upper-half-space Carleson box `Q(B(c, r)) = B(c, r) × (0, r]` over the open
ball `Metric.ball c r`. -/
@[expose] def CarlesonBox (c : X) (r : ℝ) : Set (X × ℝ) :=
  Metric.ball c r ×ˢ Set.Ioc 0 r

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.CarlesonBox`. -/
theorem carlesonBox_def (c : X) (r : ℝ) :
    CarlesonBox c r = Metric.ball c r ×ˢ Set.Ioc 0 r :=
  rfl

/-- Membership characterization for `CarlesonBox`. -/
@[simp, grind =]
theorem mem_carlesonBox_iff {c : X} {r : ℝ} {p : X × ℝ} :
    p ∈ CarlesonBox c r ↔ dist p.1 c < r ∧ 0 < p.2 ∧ p.2 ≤ r := by
  simp [carlesonBox_def]

/-- Every Carleson box is measurable when open sets in `X` are measurable. -/
theorem measurableSet_carlesonBox [MeasurableSpace X] [OpensMeasurableSpace X] (c : X) (r : ℝ) :
    MeasurableSet (CarlesonBox c r) :=
  isOpen_ball.measurableSet.prod measurableSet_Ioc

/-- For nonpositive radius `r ≤ 0`, `CarlesonBox c r` is empty. -/
theorem carlesonBox_eq_empty_of_nonpos (c : X) {r : ℝ} (hr : r ≤ 0) :
    CarlesonBox c r = ∅ := by
  rw [carlesonBox_def, Ioc_eq_empty (not_lt_of_ge hr), prod_empty]

/-- A Carleson box `CarlesonBox c r` is nonempty if and only if `0 < r`. -/
@[simp]
theorem carlesonBox_nonempty_iff {c : X} {r : ℝ} :
    (CarlesonBox c r).Nonempty ↔ 0 < r := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((mem_carlesonBox_iff.mp hp).2.1).trans_le (mem_carlesonBox_iff.mp hp).2.2
  · intro hr
    exact ⟨(c, r), mem_carlesonBox_iff.mpr ⟨by simpa using hr, hr, le_rfl⟩⟩

/-- Monotonicity of `CarlesonBox` in the radius (`r₁ ≤ r₂`). -/
theorem carlesonBox_mono (c : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    CarlesonBox c r₁ ⊆ CarlesonBox c r₂ :=
  prod_mono (ball_subset_ball hr) (Ioc_subset_Ioc_right hr)

/-- Functorial monotonicity of `CarlesonBox` under ball inclusion and radius monotonicity. -/
theorem carlesonBox_subset_of_ball_subset {c₁ c₂ : X} {r₁ r₂ : ℝ}
    (hball : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂) (hr : r₁ ≤ r₂) :
    CarlesonBox c₁ r₁ ⊆ CarlesonBox c₂ r₂ :=
  prod_mono hball (Ioc_subset_Ioc_right hr)

/-- Every open Carleson tent `MeasureTheory.carlesonTent c r` is contained in `CarlesonBox c r`. -/
theorem carlesonTent_subset_carlesonBox (c : X) (r : ℝ) :
    MeasureTheory.carlesonTent c r ⊆ CarlesonBox c r :=
  prod_mono Subset.rfl Ioo_subset_Ioc_self

/-- Every Carleson box of radius `r` is contained in the open Carleson tent of any strictly larger
radius `R > r`. -/
theorem carlesonBox_subset_carlesonTent_of_lt (c : X) {r R : ℝ} (h : r < R) :
    CarlesonBox c r ⊆ MeasureTheory.carlesonTent c R :=
  prod_mono (ball_subset_ball h.le) fun _ ⟨h0, hle⟩ ↦ ⟨h0, hle.trans_lt h⟩

/-- Every positive-radius Carleson box `CarlesonBox c r` is contained in the doubled open tent
`MeasureTheory.carlesonTent c (2 * r)`. -/
theorem carlesonBox_subset_carlesonTent_two_mul (c : X) {r : ℝ} (hr : 0 < r) :
    CarlesonBox c r ⊆ MeasureTheory.carlesonTent c (2 * r) :=
  carlesonBox_subset_carlesonTent_of_lt c (by linarith)

/-- Exhaustion of the open Carleson tent `MeasureTheory.carlesonTent c r` by an increasing sequence
of half-open Carleson boxes `CarlesonBox c (r * n / (n + 1))`. -/
theorem carlesonTent_eq_iUnion_carlesonBox (c : X) (r : ℝ) :
    MeasureTheory.carlesonTent c r =
      ⋃ n : ℕ, CarlesonBox c (r * (n : ℝ) / ((n : ℝ) + 1)) := by
  ext p
  simp only [MeasureTheory.mem_carlesonTent_iff, mem_iUnion, mem_carlesonBox_iff]
  constructor
  · rintro ⟨hd, h0, hlt⟩
    have hr : 0 < r := h0.trans hlt
    let m : ℝ := max (dist p.1 c) p.2
    have hmr : m < r := max_lt hd hlt
    have hdiff : 0 < r - m := sub_pos.mpr hmr
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - m))
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfrac : m < r * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hn1]
      have hrm : r < (n : ℝ) * (r - m) := (div_lt_iff₀ hdiff).mp hn
      nlinarith
    exact ⟨n, (le_max_left _ _).trans_lt hfrac, h0, (le_max_right _ _).trans hfrac.le⟩
  · rintro ⟨n, hd, h0, hle⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < r * (n : ℝ) / ((n : ℝ) + 1) := h0.trans_le hle
    have hr : 0 < r := by
      by_contra h
      push Not at h
      have : r * (n : ℝ) / ((n : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg n))
          hn1.le
      linarith
    have hlt_r : r * (n : ℝ) / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hn1]
      nlinarith
    exact ⟨hd.trans hlt_r, h0, hle.trans_lt hlt_r⟩

end CarlesonBox

/-! ### 2. Carleson Measures, `carlesonConstant`, Cone–Lattice Laws, and Tent Interop -/

section CarlesonMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {C C₁ C₂ D : ℝ≥0} {μ μ₁ μ₂ : Measure X} {ν ν₁ ν₂ : Measure (X × ℝ)}

/-- A measure `ν` on `X × ℝ` is a *Carleson measure with constant `C`* (`C : ℝ≥0`) relative to `μ`
(in the half-open Carleson box formulation) if `ν` vanishes on `Set.univ ×ˢ Set.Iic 0` and
`ν (CarlesonBox c r) ≤ C * μ (Metric.ball c r)` for every `c : X` and `0 < r`. -/
@[expose] def IsCarlesonMeasureWith (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) : Prop :=
  ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
    ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ C * μ (Metric.ball c r)

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsCarlesonMeasureWith`. -/
theorem isCarlesonMeasureWith_def (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) :
    IsCarlesonMeasureWith C μ ν =
      (ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ C * μ (Metric.ball c r)) :=
  rfl

/-- Characterization of `IsCarlesonMeasureWith`. -/
@[simp, grind =]
theorem isCarlesonMeasureWith_iff :
    IsCarlesonMeasureWith C μ ν ↔
      ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ C * μ (Metric.ball c r) :=
  Iff.rfl

/-- Monotonicity of `IsCarlesonMeasureWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsCarlesonMeasureWith.mono (h : IsCarlesonMeasureWith C₁ μ ν) (hC : C₁ ≤ C₂) :
    IsCarlesonMeasureWith C₂ μ ν :=
  ⟨h.1, fun c _ hr ↦ (h.2 c hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)⟩

/-- The zero measure on `X × ℝ` is a Carleson measure with any constant `C : ℝ≥0`. -/
theorem isCarlesonMeasureWith_zero (C : ℝ≥0) (μ : Measure X) :
    IsCarlesonMeasureWith C μ (0 : Measure (X × ℝ)) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩

/-- Scaling `ν` by `a : ℝ≥0` scales the Carleson box constant by `a`. -/
theorem IsCarlesonMeasureWith.smul (h : IsCarlesonMeasureWith C μ ν) (a : ℝ≥0) :
    IsCarlesonMeasureWith (a * C) μ (a • ν) := by
  refine ⟨by simp [h.1], fun c r hr ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h.2 c hr) (a : ℝ≥0∞)

/-- The sum of two Carleson measures with constants `C₁` and `C₂` is a Carleson measure with
constant `C₁ + C₂`. -/
theorem IsCarlesonMeasureWith.add (h₁ : IsCarlesonMeasureWith C₁ μ ν₁)
    (h₂ : IsCarlesonMeasureWith C₂ μ ν₂) :
    IsCarlesonMeasureWith (C₁ + C₂) μ (ν₁ + ν₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun c r hr ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (h₁.2 c hr) (h₂.2 c hr)

/-- Domination monotonicity: if `ν₁ ≤ ν₂` and `ν₂` is Carleson with constant `C`, so is `ν₁`. -/
theorem IsCarlesonMeasureWith.of_le (h₂ : IsCarlesonMeasureWith C μ ν₂) (hle : ν₁ ≤ ν₂) :
    IsCarlesonMeasureWith C μ ν₁ :=
  ⟨le_antisymm ((hle _).trans h₂.1.le) zero_le,
    fun c _ hr ↦ (hle _).trans (h₂.2 c hr)⟩

/-- Base-measure monotonicity: increasing the base measure `μ₁ ≤ μ₂` preserves
`IsCarlesonMeasureWith C`. -/
theorem IsCarlesonMeasureWith.mono_base (h : IsCarlesonMeasureWith C μ₁ ν) (hle : μ₁ ≤ μ₂) :
    IsCarlesonMeasureWith C μ₂ ν :=
  ⟨h.1, fun c _ hr ↦ (h.2 c hr).trans (mul_le_mul_right (hle _) _)⟩

/-- A measure `ν` on `X × ℝ` is a *Carleson measure* relative to `μ` if it satisfies
`IsCarlesonMeasureWith C μ ν` for some finite constant `C : ℝ≥0`. -/
@[expose] def IsCarlesonMeasure (μ : Measure X) (ν : Measure (X × ℝ)) : Prop :=
  ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_def (μ : Measure X) (ν : Measure (X × ℝ)) :
    IsCarlesonMeasure μ ν = ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν :=
  rfl

/-- Characterization of `IsCarlesonMeasure`. -/
@[simp, grind =]
theorem isCarlesonMeasure_iff :
    IsCarlesonMeasure μ ν ↔ ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν :=
  Iff.rfl

/-- Every measure satisfying `IsCarlesonMeasureWith C μ ν` satisfies `IsCarlesonMeasure μ ν`. -/
theorem IsCarlesonMeasureWith.isCarlesonMeasure (h : IsCarlesonMeasureWith C μ ν) :
    IsCarlesonMeasure μ ν :=
  ⟨C, h⟩

/-- The zero measure on `X × ℝ` is a Carleson measure relative to any base measure `μ`. -/
theorem isCarlesonMeasure_zero (μ : Measure X) :
    IsCarlesonMeasure μ (0 : Measure (X × ℝ)) :=
  ⟨0, isCarlesonMeasureWith_zero 0 μ⟩

/-- The sharp *Carleson constant* `‖ν‖_Car` in `ℝ≥0∞`, defined as the infimum of all `K : ℝ≥0∞`
satisfying `ν (CarlesonBox c r) ≤ K * μ (Metric.ball c r)` for every `c : X` and `0 < r`. -/
@[expose] noncomputable def carlesonConstant (μ : Measure X) (ν : Measure (X × ℝ)) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ K * μ (Metric.ball c r)}

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.carlesonConstant`. -/
theorem carlesonConstant_def (μ : Measure X) (ν : Measure (X × ℝ)) :
    carlesonConstant μ ν =
      sInf {K : ℝ≥0∞ | ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ K * μ (Metric.ball c r)} :=
  rfl

/-- The Carleson constant of the zero measure is `0`. -/
@[simp]
theorem carlesonConstant_zero (μ : Measure X) :
    carlesonConstant μ (0 : Measure (X × ℝ)) = 0 :=
  le_antisymm (sInf_le fun _ _ _ ↦ by simp) zero_le

/-- If `IsCarlesonMeasureWith C μ ν`, then `carlesonConstant μ ν ≤ C`. -/
theorem IsCarlesonMeasureWith.carlesonConstant_le (h : IsCarlesonMeasureWith C μ ν) :
    carlesonConstant μ ν ≤ C :=
  sInf_le h.2

/-- Domination monotonicity of `carlesonConstant` in `ν` (`ν₁ ≤ ν₂`). -/
theorem carlesonConstant_mono_measure (μ : Measure X) {ν₁ ν₂ : Measure (X × ℝ)} (hle : ν₁ ≤ ν₂) :
    carlesonConstant μ ν₁ ≤ carlesonConstant μ ν₂ :=
  sInf_le_sInf fun _ hK c _ hr ↦ (hle _).trans (hK c hr)

/-- Antitonicity of `carlesonConstant` in the base measure (`μ₁ ≤ μ₂`). -/
theorem carlesonConstant_anti_base {μ₁ μ₂ : Measure X} (hle : μ₁ ≤ μ₂) (ν : Measure (X × ℝ)) :
    carlesonConstant μ₂ ν ≤ carlesonConstant μ₁ ν :=
  sInf_le_sInf fun _ hK c _ hr ↦ (hK c hr).trans (mul_le_mul_right (hle _) _)

/-- Sharp attainment of `carlesonConstant` on balls of finite `μ`-measure. -/
theorem measure_carlesonBox_le_carlesonConstant_mul (hν : IsCarlesonMeasure μ ν)
    (c : X) {r : ℝ} (hr : 0 < r) (hμ : μ (Metric.ball c r) ≠ ∞) :
    ν (CarlesonBox c r) ≤ carlesonConstant μ ν * μ (Metric.ball c r) := by
  let S : Set ℝ≥0∞ :=
    {K : ℝ≥0∞ | ∀ (x : X) {s : ℝ}, 0 < s → ν (CarlesonBox x s) ≤ K * μ (Metric.ball x s)}
  obtain ⟨C, _, hC⟩ := hν
  have hCS : (C : ℝ≥0∞) ∈ S := hC
  rcases eq_or_ne (μ (Metric.ball c r)) 0 with h0 | hpos
  · simpa [h0] using hCS c hr
  · have hdiv : ν (CarlesonBox c r) / μ (Metric.ball c r) ≤ sInf S :=
      le_sInf fun K hK ↦ (ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hμ)).mpr (hK c hr)
    exact (ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hμ)).mp hdiv

/-- Exact characterization of `carlesonConstant μ ν ≤ K` when all positive-radius balls have finite
`μ`-measure. -/
theorem carlesonConstant_le_iff (hν : IsCarlesonMeasure μ ν)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) ≠ ∞) {K : ℝ≥0∞} :
    carlesonConstant μ ν ≤ K ↔
      ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ K * μ (Metric.ball c r) :=
  ⟨fun hK c _ hr ↦
      (measure_carlesonBox_le_carlesonConstant_mul hν c hr (hfin c hr)).trans
        (mul_le_mul_left hK _),
    fun h ↦ sInf_le h⟩

/-- Attainment of the Carleson constant as an `IsCarlesonMeasureWith` witness when all balls have
finite `μ`-measure. -/
theorem isCarlesonMeasureWith_toNNReal_carlesonConst (hν : IsCarlesonMeasure μ ν)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) ≠ ∞) :
    IsCarlesonMeasureWith (carlesonConstant μ ν).toNNReal μ ν := by
  obtain ⟨C, hC⟩ := hν
  have hlt : carlesonConstant μ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hC.carlesonConstant_le
  refine ⟨hC.1, fun c r hr ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hlt]
  exact measure_carlesonBox_le_carlesonConstant_mul hC.isCarlesonMeasure c hr (hfin c hr)

/-- Characterization of `IsCarlesonMeasure` by finiteness of `carlesonConstant` for measures
supported on the open upper half-space. -/
theorem isCarlesonMeasure_iff_carlesonConstant_lt_top (hsupp : ν (Set.univ ×ˢ Set.Iic 0) = 0) :
    IsCarlesonMeasure μ ν ↔ carlesonConstant μ ν < ∞ := by
  constructor
  · rintro ⟨C, hC⟩
    exact lt_of_le_of_lt hC.carlesonConstant_le ENNReal.coe_lt_top
  · intro hlt
    obtain ⟨K, hK, hKlt⟩ := sInf_lt_iff.mp hlt
    exact ⟨K.toNNReal, hsupp, fun c _ hr ↦ by
      simpa [ENNReal.coe_toNNReal hKlt.ne] using hK c hr⟩

/-- Subadditivity of `carlesonConstant` under measure addition. -/
theorem carlesonConstant_add_le (μ : Measure X) (ν₁ ν₂ : Measure (X × ℝ)) :
    carlesonConstant μ (ν₁ + ν₂) ≤ carlesonConstant μ ν₁ + carlesonConstant μ ν₂ := by
  let S₁ : Set ℝ≥0∞ :=
    {K | ∀ (c : X) {r : ℝ}, 0 < r → ν₁ (CarlesonBox c r) ≤ K * μ (Metric.ball c r)}
  let S₂ : Set ℝ≥0∞ :=
    {K | ∀ (c : X) {r : ℝ}, 0 < r → ν₂ (CarlesonBox c r) ≤ K * μ (Metric.ball c r)}
  have hbound : ∀ K₁ ∈ S₁, ∀ K₂ ∈ S₂, carlesonConstant μ (ν₁ + ν₂) ≤ K₁ + K₂ := by
    intro K₁ hK₁ K₂ hK₂
    refine sInf_le fun c r hr ↦ ?_
    simp only [FunLike.coe_add, Pi.add_apply, add_mul]
    exact add_le_add (hK₁ c hr) (hK₂ c hr)
  have h1 : ∀ K₂ ∈ S₂, carlesonConstant μ (ν₁ + ν₂) ≤ sInf S₁ + K₂ := by
    intro K₂ hK₂
    rw [ENNReal.sInf_add]
    exact le_iInf fun K₁ ↦ le_iInf fun hK₁ ↦ hbound K₁ hK₁ K₂ hK₂
  rw [carlesonConstant_def μ ν₁, carlesonConstant_def μ ν₂, ENNReal.add_sInf]
  exact le_iInf fun K₂ ↦ le_iInf fun hK₂ ↦ h1 K₂ hK₂

/-- Positive homogeneity of `carlesonConstant` under `ℝ≥0` scalar multiplication. -/
theorem carlesonConstant_smul (μ : Measure X) (a : ℝ≥0) (ν : Measure (X × ℝ)) :
    carlesonConstant μ (a • ν) = (a : ℝ≥0∞) * carlesonConstant μ ν := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha
  have hatop : (a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  let S : Set ℝ≥0∞ :=
    {K | ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) ≤ K * μ (Metric.ball c r)}
  apply le_antisymm
  · have hdiv : (carlesonConstant μ (a • ν)) / (a : ℝ≥0∞) ≤ sInf S := by
      refine le_sInf fun K hK ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop), mul_comm, carlesonConstant_def]
      refine sInf_le fun c r hr ↦ ?_
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]
      exact mul_le_mul_right (hK c hr) (a : ℝ≥0∞)
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop)).mp hdiv
    simpa only [carlesonConstant_def, mul_comm] using hmul
  · rw [carlesonConstant_def μ (a • ν)]
    refine le_sInf fun K hK ↦ ?_
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hatop)]
    have hKdiv : K / (a : ℝ≥0∞) ∈ S := fun c r hr ↦ by
      have h' := hK c hr
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm (a : ℝ≥0∞)] at h'
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hatop)).mpr h'
    exact sInf_le hKdiv

/-- **Convex-cone theorem for Carleson measures**: Carleson measures relative to `μ` form a convex
cone under nonnegative linear combinations `a • ν₁ + b • ν₂`, and the Carleson constant is
sublinear on this cone. -/
theorem isCarlesonMeasure_add_smul_cone (h₁ : IsCarlesonMeasure μ ν₁)
    (h₂ : IsCarlesonMeasure μ ν₂) (a b : ℝ≥0) :
    IsCarlesonMeasure μ (a • ν₁ + b • ν₂) ∧
      carlesonConstant μ (a • ν₁ + b • ν₂) ≤
        (a : ℝ≥0∞) * carlesonConstant μ ν₁ + (b : ℝ≥0∞) * carlesonConstant μ ν₂ := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨((hC₁.smul a).add (hC₂.smul b)).isCarlesonMeasure, ?_⟩
  calc carlesonConstant μ (a • ν₁ + b • ν₂)
    _ ≤ carlesonConstant μ (a • ν₁) + carlesonConstant μ (b • ν₂) :=
      carlesonConstant_add_le μ _ _
    _ = (a : ℝ≥0∞) * carlesonConstant μ ν₁ + (b : ℝ≥0∞) * carlesonConstant μ ν₂ := by
      rw [carlesonConstant_smul, carlesonConstant_smul]

/-- Order-ideal stability of Carleson measures (`ν₁ ≤ ν₂`). -/
theorem isCarlesonMeasure_of_le (h₂ : IsCarlesonMeasure μ ν₂) (hle : ν₁ ≤ ν₂) :
    IsCarlesonMeasure μ ν₁ :=
  let ⟨C, hC⟩ := h₂; ⟨C, hC.of_le hle⟩

/-- Lattice join stability of Carleson measures (`ν₁ ⊔ ν₂`) with Carleson constant bounded by the
sum of the Carleson constants. -/
theorem isCarlesonMeasure_sup (h₁ : IsCarlesonMeasure μ ν₁) (h₂ : IsCarlesonMeasure μ ν₂) :
    IsCarlesonMeasure μ (ν₁ ⊔ ν₂) ∧
      carlesonConstant μ (ν₁ ⊔ ν₂) ≤ carlesonConstant μ ν₁ + carlesonConstant μ ν₂ := by
  have hle : ν₁ ⊔ ν₂ ≤ ν₁ + ν₂ := sup_le (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  exact ⟨isCarlesonMeasure_of_le (hC₁.add hC₂).isCarlesonMeasure hle,
    (carlesonConstant_mono_measure μ hle).trans (carlesonConstant_add_le μ ν₁ ν₂)⟩

/-- Lattice meet stability of Carleson measures (`ν₁ ⊓ ν₂`): if `ν₁` is a Carleson measure
relative to `μ`, then for any measure `ν₂`, `ν₁ ⊓ ν₂` is a Carleson measure with Carleson constant
bounded by `min (carlesonConstant μ ν₁) (carlesonConstant μ ν₂)`. -/
theorem isCarlesonMeasure_inf (h₁ : IsCarlesonMeasure μ ν₁) (ν₂ : Measure (X × ℝ)) :
    IsCarlesonMeasure μ (ν₁ ⊓ ν₂) ∧
      carlesonConstant μ (ν₁ ⊓ ν₂) ≤ min (carlesonConstant μ ν₁) (carlesonConstant μ ν₂) :=
  ⟨isCarlesonMeasure_of_le h₁ inf_le_left,
    le_min (carlesonConstant_mono_measure μ inf_le_left)
      (carlesonConstant_mono_measure μ inf_le_right)⟩

/-- Every box Carleson measure with constant `C` is an open-tent Carleson measure with the same
constant `C`. -/
theorem IsCarlesonMeasureWith.toTent (h : IsCarlesonMeasureWith C μ ν) :
    MeasureTheory.IsCarlesonMeasureWith C μ ν :=
  ⟨h.1, fun c _ hr ↦ (measure_mono (carlesonTent_subset_carlesonBox c _)).trans (h.2 c hr)⟩

/-- The open-tent Carleson constant never exceeds the half-open box Carleson constant. -/
theorem carlesonConst_le_carlesonConstant (μ : Measure X) (ν : Measure (X × ℝ)) :
    MeasureTheory.carlesonConst μ ν ≤ carlesonConstant μ ν :=
  sInf_le_sInf fun _ hK c _ hr ↦
    (measure_mono (carlesonTent_subset_carlesonBox c _)).trans (hK c hr)

/-- On a doubling metric measure space with closed-ball doubling constant `D`, every open-tent
Carleson measure with constant `C` is a box Carleson measure with constant `C * D ^ 2`. -/
theorem isCarlesonMeasureWith_of_tent (hD : MeasureTheory.IsDoublingMeasureWith D μ)
    (h : MeasureTheory.IsCarlesonMeasureWith C μ ν) :
    IsCarlesonMeasureWith (C * D ^ 2) μ ν := by
  refine ⟨h.1, fun c r hr ↦ ?_⟩
  calc ν (CarlesonBox c r)
    _ ≤ ν (MeasureTheory.carlesonTent c (2 * r)) :=
      measure_mono (carlesonBox_subset_carlesonTent_two_mul c hr)
    _ ≤ C * μ (Metric.ball c (2 * r)) := h.2 c (by positivity)
    _ ≤ C * ((D : ℝ≥0∞) ^ 2 * μ (Metric.ball c r)) :=
      mul_le_mul_right (hD.measure_ball_two_mul_le c hr) _
    _ = ((C * D ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball c r) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]

/-- Quantitative comparability of `carlesonConstant` and `MeasureTheory.carlesonConst` for any
positive doubling constant `0 < D`: `carlesonConstant μ ν ≤ D ^ 2 * carlesonConst μ ν`. -/
theorem carlesonConstant_le_mul_carlesonConst_of_pos (μ : Measure X)
    (hD : MeasureTheory.IsDoublingMeasureWith D μ) (hD0 : 0 < D) (ν : Measure (X × ℝ)) :
    carlesonConstant μ ν ≤ (D : ℝ≥0∞) ^ 2 * MeasureTheory.carlesonConst μ ν := by
  have hD2 : ((D : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hD0.ne')
  have hD2_top : ((D : ℝ≥0∞) ^ 2) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hdiv : carlesonConstant μ ν / (D : ℝ≥0∞) ^ 2 ≤ MeasureTheory.carlesonConst μ ν := by
    refine le_sInf fun K hK ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hD2) (Or.inl hD2_top), mul_comm]
    refine sInf_le fun c r hr ↦ ?_
    calc ν (CarlesonBox c r)
      _ ≤ ν (MeasureTheory.carlesonTent c (2 * r)) :=
        measure_mono (carlesonBox_subset_carlesonTent_two_mul c hr)
      _ ≤ K * μ (Metric.ball c (2 * r)) := hK c (by positivity)
      _ ≤ K * ((D : ℝ≥0∞) ^ 2 * μ (Metric.ball c r)) :=
        mul_le_mul_right (hD.measure_ball_two_mul_le c hr) _
      _ = ((D : ℝ≥0∞) ^ 2 * K) * μ (Metric.ball c r) := by ring
  simpa only [mul_comm] using (ENNReal.div_le_iff_le_mul (Or.inl hD2) (Or.inl hD2_top)).mp hdiv

/-- Quantitative comparability of `carlesonConstant` and `MeasureTheory.carlesonConst` for any
open-tent Carleson measure `ν` on a doubling space (including `D = 0`):
`carlesonConstant μ ν ≤ D ^ 2 * carlesonConst μ ν`. -/
theorem carlesonConstant_le_mul_carlesonConst (μ : Measure X) (ν : Measure (X × ℝ))
    (hD : MeasureTheory.IsDoublingMeasureWith D μ)
    (hν : MeasureTheory.IsCarlesonMeasure μ ν) :
    carlesonConstant μ ν ≤ (D : ℝ≥0∞) ^ 2 * MeasureTheory.carlesonConst μ ν := by
  rcases eq_or_ne D 0 with rfl | hD0
  · obtain ⟨C, hC⟩ := hν
    have hμ0 : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) = 0 := fun c r hr ↦ by
      have h1 := hD.measure_ball_two_mul_le c (half_pos hr)
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h1
    have hν0 : ∀ (c : X) {r : ℝ}, 0 < r → ν (CarlesonBox c r) = 0 := fun c r hr ↦ by
      have h1 : ν (CarlesonBox c r) ≤ C * μ (Metric.ball c (2 * r)) :=
        (measure_mono (carlesonBox_subset_carlesonTent_two_mul c hr)).trans
          (hC.2 c (by positivity))
      have hμ2r : μ (Metric.ball c (2 * r)) = 0 := hμ0 c (by positivity)
      simpa [hμ2r] using h1
    have hcar0 : carlesonConstant μ ν = 0 :=
      le_antisymm (sInf_le fun c r hr ↦ by simp [hν0 c hr]) zero_le
    simp [hcar0]
  · exact carlesonConstant_le_mul_carlesonConst_of_pos μ hD (pos_iff_ne_zero.mpr hD0) ν

/-- **Bidirectional box–tent equivalence**: on any doubling metric measure space `(X, μ)`, a
measure `ν` on `X × ℝ` is a box Carleson measure if and only if it is an open-tent Carleson measure
in the sense of `MeasureTheory.IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_iff_tent (hD : MeasureTheory.IsDoublingMeasureWith D μ) :
    IsCarlesonMeasure μ ν ↔ MeasureTheory.IsCarlesonMeasure μ ν :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.toTent⟩,
    fun ⟨C, hC⟩ ↦ ⟨C * D ^ 2, isCarlesonMeasureWith_of_tent hD hC⟩⟩

end CarlesonMeasure

/-! ### 3. Dyadic-Scale and Dyadic-Cube to Continuous Carleson Box Equivalences -/

section DyadicScale

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {C D : ℝ≥0} {μ : Measure X} {ν : Measure (X × ℝ)}

/-- A measure `ν` on `X × ℝ` satisfies the *dyadic-scale Carleson condition* with constant `C`
relative to `μ` if `ν` vanishes on `Set.univ ×ˢ Set.Iic 0` and
`ν (CarlesonBox c (2 ^ k)) ≤ C * μ (Metric.ball c (2 ^ k))` for all `c : X` and `k : ℤ`. -/
@[expose] def IsDyadicScaleCarlesonWith (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) : Prop :=
  ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
    ∀ (c : X) (k : ℤ), ν (CarlesonBox c ((2 : ℝ) ^ k)) ≤ C * μ (Metric.ball c ((2 : ℝ) ^ k))

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsDyadicScaleCarlesonWith`. -/
theorem isDyadicScaleCarlesonWith_def (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) :
    IsDyadicScaleCarlesonWith C μ ν =
      (ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (c : X) (k : ℤ),
          ν (CarlesonBox c ((2 : ℝ) ^ k)) ≤ C * μ (Metric.ball c ((2 : ℝ) ^ k))) :=
  rfl

/-- Characterization of `IsDyadicScaleCarlesonWith`. -/
@[simp, grind =]
theorem isDyadicScaleCarlesonWith_iff :
    IsDyadicScaleCarlesonWith C μ ν ↔
      ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (c : X) (k : ℤ),
          ν (CarlesonBox c ((2 : ℝ) ^ k)) ≤ C * μ (Metric.ball c ((2 : ℝ) ^ k)) :=
  Iff.rfl

/-- Every continuous Carleson measure with constant `C` satisfies the dyadic-scale Carleson
condition with the same constant `C`. -/
theorem IsCarlesonMeasureWith.toDyadicScale (h : IsCarlesonMeasureWith C μ ν) :
    IsDyadicScaleCarlesonWith C μ ν :=
  ⟨h.1, fun c k ↦ h.2 c (zpow_pos two_pos k)⟩

/-- On a doubling metric measure space with closed-ball doubling constant `D`, the dyadic-scale
Carleson condition with constant `C` implies the continuous Carleson condition with constant
`C * D ^ 2`. -/
theorem isCarlesonMeasureWith_of_dyadicScale (hD : MeasureTheory.IsDoublingMeasureWith D μ)
    (h : IsDyadicScaleCarlesonWith C μ ν) :
    IsCarlesonMeasureWith (C * D ^ 2) μ ν := by
  refine ⟨h.1, fun c r hr ↦ ?_⟩
  obtain ⟨k, hlt, hle⟩ := exists_zpow_two_bounds hr
  have h2r : (2 : ℝ) ^ k ≤ 2 * r := (zpow_two_lt_two_mul_of_pred_lt hlt).le
  calc ν (CarlesonBox c r)
    _ ≤ ν (CarlesonBox c ((2 : ℝ) ^ k)) := measure_mono (carlesonBox_mono c hle)
    _ ≤ C * μ (Metric.ball c ((2 : ℝ) ^ k)) := h.2 c k
    _ ≤ C * μ (Metric.ball c (2 * r)) := mul_le_mul_right (measure_mono (ball_subset_ball h2r)) _
    _ ≤ C * ((D : ℝ≥0∞) ^ 2 * μ (Metric.ball c r)) :=
      mul_le_mul_right (hD.measure_ball_two_mul_le c hr) _
    _ = ((C * D ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball c r) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]

/-- **Dyadic-scale to continuous Carleson equivalence** on any doubling metric measure space. -/
theorem isCarlesonMeasure_iff_dyadicScale (hD : MeasureTheory.IsDoublingMeasureWith D μ) :
    IsCarlesonMeasure μ ν ↔ ∃ C : ℝ≥0, IsDyadicScaleCarlesonWith C μ ν :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.toDyadicScale⟩,
    fun ⟨C, hC⟩ ↦ ⟨C * D ^ 2, isCarlesonMeasureWith_of_dyadicScale hD hC⟩⟩

end DyadicScale

section DyadicCube

variable {ι : Type*}

/-- The center of the dyadic cube `TauCeti.dyadicCube k m` in `ι → ℝ`. -/
@[expose] noncomputable def dyadicCubeCenter (k : ℤ) (m : ι → ℤ) : ι → ℝ :=
  fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k

/-- Definitional unfolding of `dyadicCubeCenter`. -/
theorem dyadicCubeCenter_def (k : ℤ) (m : ι → ℤ) :
    dyadicCubeCenter k m = fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k :=
  rfl

/-- Evaluation of `dyadicCubeCenter` at coordinate `i`. -/
@[simp, grind =]
theorem dyadicCubeCenter_apply (k : ℤ) (m : ι → ℤ) (i : ι) :
    dyadicCubeCenter k m i = ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k :=
  rfl

/-- The dyadic Carleson box `Q(k, m) = dyadicCube k m × (0, 2^k]` in `(ι → ℝ) × ℝ`. -/
@[expose] noncomputable def DyadicCarlesonBox (k : ℤ) (m : ι → ℤ) : Set ((ι → ℝ) × ℝ) :=
  TauCeti.dyadicCube k m ×ˢ Set.Ioc 0 ((2 : ℝ) ^ k)

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.DyadicCarlesonBox`. -/
theorem dyadicCarlesonBox_def (k : ℤ) (m : ι → ℤ) :
    DyadicCarlesonBox k m = TauCeti.dyadicCube k m ×ˢ Set.Ioc 0 ((2 : ℝ) ^ k) :=
  rfl

/-- Membership characterization for `DyadicCarlesonBox`. -/
@[simp, grind =]
theorem mem_dyadicCarlesonBox_iff {k : ℤ} {m : ι → ℤ} {p : (ι → ℝ) × ℝ} :
    p ∈ DyadicCarlesonBox k m ↔
      p.1 ∈ TauCeti.dyadicCube k m ∧ 0 < p.2 ∧ p.2 ≤ (2 : ℝ) ^ k := by
  simp [dyadicCarlesonBox_def]

/-- Every dyadic Carleson box is measurable for countable `ι`. -/
theorem measurableSet_dyadicCarlesonBox [Countable ι] (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (DyadicCarlesonBox k m) :=
  (TauCeti.measurableSet_dyadicCube k m).prod measurableSet_Ioc

/-- Every dyadic Carleson box `DyadicCarlesonBox k m` is contained in the continuous Carleson box
centered at `dyadicCubeCenter k m` of radius `2 ^ k`. -/
theorem dyadicCarlesonBox_subset_carlesonBox [Fintype ι] (k : ℤ) (m : ι → ℤ) :
    DyadicCarlesonBox k m ⊆ CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k) := by
  refine prod_mono ?_ Subset.rfl
  exact (TauCeti.dyadicCube_subset_closedBall k m).trans
    (closedBall_subset_ball (half_lt_self (zpow_pos two_pos k)))

/-- A measure `ν` on `(ι → ℝ) × ℝ` satisfies the *dyadic-cube Carleson condition* with constant `C`
if `ν` vanishes on `Set.univ ×ˢ Set.Iic 0` and
`ν (DyadicCarlesonBox k m) ≤ C * volume (TauCeti.dyadicCube k m)` for all `k : ℤ` and `m : ι → ℤ`.
-/
@[expose] def IsDyadicCubeCarlesonWith [Fintype ι] (C : ℝ≥0)
    (ν : Measure ((ι → ℝ) × ℝ)) : Prop :=
  ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
    ∀ (k : ℤ) (m : ι → ℤ),
      ν (DyadicCarlesonBox k m) ≤ C * (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m)

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsDyadicCubeCarlesonWith`. -/
theorem isDyadicCubeCarlesonWith_def [Fintype ι] (C : ℝ≥0) (ν : Measure ((ι → ℝ) × ℝ)) :
    IsDyadicCubeCarlesonWith C ν =
      (ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (k : ℤ) (m : ι → ℤ),
          ν (DyadicCarlesonBox k m) ≤ C * (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m)) :=
  rfl

/-- Characterization of `IsDyadicCubeCarlesonWith`. -/
@[simp, grind =]
theorem isDyadicCubeCarlesonWith_iff [Fintype ι] {C : ℝ≥0} {ν : Measure ((ι → ℝ) × ℝ)} :
    IsDyadicCubeCarlesonWith C ν ↔
      ν (Set.univ ×ˢ Set.Iic 0) = 0 ∧
        ∀ (k : ℤ) (m : ι → ℤ),
          ν (DyadicCarlesonBox k m) ≤ C * (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m) :=
  Iff.rfl

/-- Continuous Carleson box control implies dyadic-cube Carleson control with dimensional factor
`2 ^ Fintype.card ι`. -/
theorem IsCarlesonMeasureWith.toDyadicCube [Fintype ι] {C : ℝ≥0} {ν : Measure ((ι → ℝ) × ℝ)}
    (h : IsCarlesonMeasureWith C (volume : Measure (ι → ℝ)) ν) :
    IsDyadicCubeCarlesonWith (C * 2 ^ Fintype.card ι) ν := by
  refine ⟨h.1, fun k m ↦ ?_⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  calc ν (DyadicCarlesonBox k m)
    _ ≤ ν (CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k)) :=
      measure_mono (dyadicCarlesonBox_subset_carlesonBox k m)
    _ ≤ C * (volume : Measure (ι → ℝ)) (Metric.ball (dyadicCubeCenter k m) ((2 : ℝ) ^ k)) :=
      h.2 _ h2k
    _ = C * ENNReal.ofReal ((2 * (2 : ℝ) ^ k) ^ Fintype.card ι) := by
      rw [volume_ball_pi _ h2k]
    _ = ((C * 2 ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) *
          (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m) := by
      rw [TauCeti.volume_dyadicCube, mul_pow, ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

/-- Dyadic-cube Carleson control with constant `C` implies continuous Carleson box control with
dimensional factor `3 ^ Fintype.card ι`. -/
theorem isCarlesonMeasureWith_of_dyadicCube [Fintype ι] {C : ℝ≥0} {ν : Measure ((ι → ℝ) × ℝ)}
    (h : IsDyadicCubeCarlesonWith C ν) :
    IsCarlesonMeasureWith (3 ^ Fintype.card ι * C) (volume : Measure (ι → ℝ)) ν := by
  classical
  refine ⟨h.1, fun c r hr ↦ ?_⟩
  obtain ⟨k, hlt, hle⟩ := exists_zpow_two_bounds hr
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * r := (zpow_two_lt_two_mul_of_pred_lt hlt).le
  let S : Finset (ι → ℤ) := Fintype.piFinset fun i ↦
    ({⌊c i / (2 : ℝ) ^ k⌋ - 1, ⌊c i / (2 : ℝ) ^ k⌋, ⌊c i / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ)
  have hS_card : S.card ≤ 3 ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    calc ∏ i : ι, ({⌊c i / (2 : ℝ) ^ k⌋ - 1, ⌊c i / (2 : ℝ) ^ k⌋,
            ⌊c i / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ).card
      _ ≤ ∏ _i : ι, 3 := by
        gcongr with i _
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 := Finset.card_insert_le (⌊c i / (2 : ℝ) ^ k⌋)
          ({⌊c i / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ)
        simp only [Finset.card_singleton] at h2
        omega
      _ = 3 ^ Fintype.card ι := by simp
  have hcov : CarlesonBox c r ⊆ ⋃ m ∈ S, DyadicCarlesonBox k m := by
    intro p hp
    rw [mem_carlesonBox_iff] at hp
    refine mem_iUnion₂.mpr ⟨TauCeti.dyadicIndex k p.1, ?_,
      mem_dyadicCarlesonBox_iff.mpr ⟨TauCeti.mem_dyadicCube_dyadicIndex k p.1, hp.2.1,
        hp.2.2.trans hle⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [TauCeti.dyadicIndex_apply]
    have hdist : |p.1 i - c i| < r := by
      have := (dist_pi_lt_iff hr).mp hp.1 i
      simpa [Real.dist_eq] using this
    have hdiv : |p.1 i / (2 : ℝ) ^ k - c i / (2 : ℝ) ^ k| < 1 := by
      rw [← sub_div, abs_div, abs_of_pos h2k_pos, div_lt_one h2k_pos]
      exact hdist.trans_le hle
    have hlow : (⌊c i / (2 : ℝ) ^ k⌋ - 1 : ℤ) ≤ ⌊p.1 i / (2 : ℝ) ^ k⌋ := by
      rw [Int.le_floor]
      have h1 : (⌊c i / (2 : ℝ) ^ k⌋ : ℝ) ≤ c i / (2 : ℝ) ^ k := Int.floor_le _
      have h2 := (abs_lt.mp hdiv).1
      push_cast
      linarith
    have hhigh : ⌊p.1 i / (2 : ℝ) ^ k⌋ ≤ ⌊c i / (2 : ℝ) ^ k⌋ + 1 := by
      have h1 : c i / (2 : ℝ) ^ k < (⌊c i / (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (abs_lt.mp hdiv).2
      have hlt2 : p.1 i / (2 : ℝ) ^ k < ((⌊c i / (2 : ℝ) ^ k⌋ + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      have hlt3 : ⌊p.1 i / (2 : ℝ) ^ k⌋ < ⌊c i / (2 : ℝ) ^ k⌋ + 2 :=
        Int.floor_lt.mpr hlt2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hvol : ∀ m : ι → ℤ,
      (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m) ≤
        (volume : Measure (ι → ℝ)) (Metric.ball c r) := fun m ↦ by
    rw [TauCeti.volume_dyadicCube, volume_ball_pi c hr]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h2k_pos.le h2k_le _)
  calc ν (CarlesonBox c r)
    _ ≤ ν (⋃ m ∈ S, DyadicCarlesonBox k m) := measure_mono hcov
    _ ≤ ∑ m ∈ S, ν (DyadicCarlesonBox k m) := measure_biUnion_finset_le S _
    _ ≤ ∑ m ∈ S, (C : ℝ≥0∞) * (volume : Measure (ι → ℝ)) (Metric.ball c r) :=
      Finset.sum_le_sum fun m _ ↦ (h.2 k m).trans (mul_le_mul_right (hvol m) _)
    _ = (S.card : ℝ≥0∞) * ((C : ℝ≥0∞) * (volume : Measure (ι → ℝ)) (Metric.ball c r)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) *
          ((C : ℝ≥0∞) * (volume : Measure (ι → ℝ)) (Metric.ball c r)) := by
      exact mul_le_mul_left (Nat.cast_le.mpr hS_card) _
    _ = ((3 ^ Fintype.card ι * C : ℝ≥0) : ℝ≥0∞) *
          (volume : Measure (ι → ℝ)) (Metric.ball c r) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, Nat.cast_pow,
        Nat.cast_ofNat, mul_assoc]

/-- **Dyadic-cube to continuous Carleson equivalence** on Euclidean space `ι → ℝ`: a measure `ν` on
`(ι → ℝ) × ℝ` is a continuous Carleson box measure relative to Lebesgue measure if and only if it
satisfies the dyadic-cube Carleson condition. -/
theorem isCarlesonMeasure_iff_dyadicCube [Fintype ι] (ν : Measure ((ι → ℝ) × ℝ)) :
    IsCarlesonMeasure (volume : Measure (ι → ℝ)) ν ↔ ∃ C : ℝ≥0, IsDyadicCubeCarlesonWith C ν :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C * 2 ^ Fintype.card ι, hC.toDyadicCube⟩,
    fun ⟨C, hC⟩ ↦ ⟨3 ^ Fintype.card ι * C, isCarlesonMeasureWith_of_dyadicCube hC⟩⟩

end DyadicCube

/-! ### 4. Tent-Space `T^p_∞` Extended Norm and Carleson's `L^p` Embedding Theorem -/

section TentSpaceEmbedding

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The tent-space `T^p_∞(X, μ)` extended quasinorm of a function `F : X × ℝ → E` at aperture `β`,
defined as the `L^p(μ)` extended norm of its nontangential maximal function
`MeasureTheory.nontangentialMaximalFunction β F`. -/
@[expose] noncomputable def tentSpaceInfENorm [ENorm E] (μ : Measure X) (β : ℝ) (p : ℝ≥0∞)
    (F : X × ℝ → E) : ℝ≥0∞ :=
  eLpNorm (MeasureTheory.nontangentialMaximalFunction β F) p μ

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.tentSpaceInfENorm`. -/
theorem tentSpaceInfENorm_def [ENorm E] (μ : Measure X) (β : ℝ) (p : ℝ≥0∞) (F : X × ℝ → E) :
    tentSpaceInfENorm μ β p F = eLpNorm (MeasureTheory.nontangentialMaximalFunction β F) p μ :=
  rfl

/-- The tent-space `T^p_∞` norm of the zero function is `0`. -/
@[simp]
theorem tentSpaceInfENorm_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (μ : Measure X) (β : ℝ) (p : ℝ≥0∞) :
    tentSpaceInfENorm μ β p (0 : X × ℝ → G) = 0 := by
  have h : MeasureTheory.nontangentialMaximalFunction β (0 : X × ℝ → G) = 0 := by
    ext x; exact MeasureTheory.nontangentialMaximalFunction_zero β x
  simp [tentSpaceInfENorm_def, h]

/-- Aperture monotonicity of `tentSpaceInfENorm` (`β₁ ≤ β₂`). -/
theorem tentSpaceInfENorm_mono_aperture [OpensMeasurableSpace X] [ENorm E]
    (μ : Measure X) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (p : ℝ≥0∞) (F : X × ℝ → E) :
    tentSpaceInfENorm μ β₁ p F ≤ tentSpaceInfENorm μ β₂ p F := by
  refine eLpNorm_mono_eNorm
    (MeasureTheory.measurable_nontangentialMaximalFunction β₁ F).aestronglyMeasurable
    fun x ↦ ?_
  simpa only [eNorm_eq_self] using
    MeasureTheory.nontangentialMaximalFunction_mono_aperture hβ F x

/-- Positive homogeneity of `tentSpaceInfENorm` under scalar multiplication. -/
theorem tentSpaceInfENorm_const_smul [OpensMeasurableSpace X] {𝕜 : Type*} [NNNorm 𝕜] [ENorm E]
    [SMul 𝕜 E] [ENormSMulClass 𝕜 E] (μ : Measure X) (β : ℝ) (p : ℝ≥0∞) (c : 𝕜)
    (F : X × ℝ → E) :
    tentSpaceInfENorm μ β p (c • F) = ‖c‖ₑ * tentSpaceInfENorm μ β p F := by
  rw [tentSpaceInfENorm_def, tentSpaceInfENorm_def]
  have h : MeasureTheory.nontangentialMaximalFunction β (c • F) =
      fun x ↦ ‖c‖ₑ * MeasureTheory.nontangentialMaximalFunction β F x := by
    ext x; exact MeasureTheory.nontangentialMaximalFunction_const_smul β c F x
  rw [h]
  exact eLpNorm_const_mul_ennreal
    (MeasureTheory.measurable_nontangentialMaximalFunction β F).aestronglyMeasurable

/-- **Carleson's `L^p` nontangential maximal embedding theorem** (with sharp `carlesonConstant`):
on a separable doubling metric measure space `(X, μ)` with finite-measure balls, every Carleson
measure `ν` relative to `μ`, aperture `β > 0`, exponent `p > 0`, and `ν`-a.e. measurable `‖F ·‖ₑ`
satisfy
`∫⁻ q, ‖F q‖ₑ ^ p ∂ν ≤ carlesonConstant μ ν * carlesonApertureFactor D β * ∫⁻ x, N_β F x ^ p ∂μ`.
-/
theorem carleson_nontangentialMaximal_embedding [TopologicalSpace.SeparableSpace X]
    [OpensMeasurableSpace X] [ENorm E] {D : ℝ≥0} {μ : Measure X} {ν : Measure (X × ℝ)}
    (hD : MeasureTheory.IsDoublingMeasureWith D μ)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) ≠ ∞)
    (hν : IsCarlesonMeasure μ ν) {β : ℝ} (hβ : 0 < β) {F : X × ℝ → E}
    (hF : AEMeasurable (fun q ↦ ‖F q‖ₑ) ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ q, ‖F q‖ₑ ^ p ∂ν ≤
      carlesonConstant μ ν * (MeasureTheory.carlesonApertureFactor D β : ℝ≥0∞) *
        ∫⁻ x, MeasureTheory.nontangentialMaximalFunction β F x ^ p ∂μ := by
  have hcarW := isCarlesonMeasureWith_toNNReal_carlesonConst hν hfin
  obtain ⟨C, hC⟩ := hν
  have hne : carlesonConstant μ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hC.carlesonConstant_le
  have h := MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction
    hD hcarW.toTent hβ hF hp
  rwa [ENNReal.coe_toNNReal hne] at h

/-- **Tent-space `T^p_∞ → L^p(ν)` embedding**: reformulation of Carleson's embedding theorem in
terms of `eLpNorm F p ν` and `tentSpaceInfENorm μ β p F` for `0 < p < ∞`. -/
theorem eLpNorm_le_carlesonConstant_mul_tentSpaceInfENorm [TopologicalSpace.SeparableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace E] [ContinuousENorm E] {D : ℝ≥0} {μ : Measure X}
    {ν : Measure (X × ℝ)} (hD : MeasureTheory.IsDoublingMeasureWith D μ)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) ≠ ∞)
    (hν : IsCarlesonMeasure μ ν) {β : ℝ} (hβ : 0 < β) {F : X × ℝ → E}
    (hF : AEStronglyMeasurable F ν) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm F p ν ≤
      (carlesonConstant μ ν * (MeasureTheory.carlesonApertureFactor D β : ℝ≥0∞)) ^
        (1 / p.toReal) * tentSpaceInfENorm μ β p F := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hF, tentSpaceInfENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (MeasureTheory.measurable_nontangentialMaximalFunction β F).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ q, ‖F q‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal)
    _ ≤ (carlesonConstant μ ν * (MeasureTheory.carlesonApertureFactor D β : ℝ≥0∞) *
          ∫⁻ x, MeasureTheory.nontangentialMaximalFunction β F x ^ p.toReal ∂μ) ^
            (1 / p.toReal) :=
      ENNReal.rpow_le_rpow
        (carleson_nontangentialMaximal_embedding hD hfin hν hβ hF.eNorm hp_pos)
        (by positivity)
    _ = (carlesonConstant μ ν * (MeasureTheory.carlesonApertureFactor D β : ℝ≥0∞)) ^
          (1 / p.toReal) *
          (∫⁻ x, MeasureTheory.nontangentialMaximalFunction β F x ^ p.toReal ∂μ) ^
            (1 / p.toReal) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

end TentSpaceEmbedding

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every positive-height horizontal slice measure `MeasureTheory.horizontalSliceMeasure h`
(`0 < h`) is a Carleson box measure with sharp constant `1` relative to Lebesgue measure on `ℝ`. -/
theorem isCarlesonMeasureWith_horizontalSliceMeasure {h : ℝ} (hh : 0 < h) :
    IsCarlesonMeasureWith 1 (volume : Measure ℝ) (MeasureTheory.horizontalSliceMeasure h) := by
  have hmeas : Measurable (fun x : ℝ ↦ (x, h)) := measurable_id.prodMk measurable_const
  refine ⟨(MeasureTheory.isCarlesonMeasureWith_horizontalSliceMeasure hh).1, fun c r hr ↦ ?_⟩
  rw [MeasureTheory.horizontalSliceMeasure_def,
    Measure.map_apply hmeas (measurableSet_carlesonBox c r)]
  by_cases hhr : h ≤ r
  · have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' CarlesonBox c r = Metric.ball c r := by
      ext x; simp [mem_carlesonBox_iff, hh, hhr]
    simp [hpre]
  · have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' CarlesonBox c r = ∅ := by
      ext x; simp only [mem_preimage, mem_carlesonBox_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ _; exact hhr
    simp [hpre]

/-- Exact Carleson box constant of `horizontalSliceMeasure h` (`0 < h`): equals `1`, attained
already at radius `r = h`. -/
theorem carlesonConstant_horizontalSliceMeasure {h : ℝ} (hh : 0 < h) :
    carlesonConstant (volume : Measure ℝ) (MeasureTheory.horizontalSliceMeasure h) = 1 := by
  apply le_antisymm
  · exact (isCarlesonMeasureWith_horizontalSliceMeasure hh).carlesonConstant_le
  · refine le_sInf fun K hK ↦ ?_
    have hmeas : Measurable (fun x : ℝ ↦ (x, h)) := measurable_id.prodMk measurable_const
    have hbox := hK (0 : ℝ) hh
    rw [MeasureTheory.horizontalSliceMeasure_def,
      Measure.map_apply hmeas (measurableSet_carlesonBox 0 h)] at hbox
    have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' CarlesonBox (0 : ℝ) h = Metric.ball 0 h := by
      ext x; simp [mem_carlesonBox_iff, hh]
    rw [hpre, Real.volume_ball] at hbox
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * h) := ENNReal.ofReal_pos.mpr (by positivity)
    have htop : ENNReal.ofReal (2 * h) ≠ ∞ := ENNReal.ofReal_ne_top
    have h1 : (1 : ℝ≥0∞) * ENNReal.ofReal (2 * h) ≤ K * ENNReal.ofReal (2 * h) := by
      simpa using hbox
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' htop).mp h1

/-- Concrete non-vacuity witness: there exists a nonzero Carleson box measure on `ℝ × ℝ` with
sharp Carleson constant `1`. -/
theorem exists_nontrivial_carlesonBoxMeasure_real :
    ∃ ν : Measure (ℝ × ℝ), ν ≠ 0 ∧ IsCarlesonMeasure (volume : Measure ℝ) ν ∧
      carlesonConstant (volume : Measure ℝ) ν = 1 :=
  ⟨MeasureTheory.horizontalSliceMeasure 1, MeasureTheory.horizontalSliceMeasure_ne_zero 1,
    (isCarlesonMeasureWith_horizontalSliceMeasure one_pos).isCarlesonMeasure,
    carlesonConstant_horizontalSliceMeasure one_pos⟩

/-- Sharpness counterexample: the upper-half-plane Lebesgue measure is NOT a Carleson box measure
relative to Lebesgue measure on `ℝ`. -/
theorem not_isCarlesonMeasure_upperHalfPlane :
    ¬ IsCarlesonMeasure (volume : Measure ℝ)
        ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := fun h ↦
  MeasureTheory.not_isCarlesonMeasure_upperHalfPlane
    ((isCarlesonMeasure_iff_tent MeasureTheory.isDoublingMeasureWith_two_volume_real).mp h)

/-- Sharpness counterexample: the height-zero horizontal slice measure `horizontalSliceMeasure 0`
fails the upper-half-space support condition and is therefore NOT a Carleson measure. -/
theorem not_isCarlesonMeasure_horizontalSliceMeasure_zero :
    ¬ IsCarlesonMeasure (volume : Measure ℝ) (MeasureTheory.horizontalSliceMeasure 0) := by
  have hmeas : Measurable (fun x : ℝ ↦ (x, (0 : ℝ))) := measurable_id.prodMk measurable_const
  rintro ⟨_, hsupp, _⟩
  rw [MeasureTheory.horizontalSliceMeasure_def,
    Measure.map_apply hmeas (MeasurableSet.univ.prod measurableSet_Iic)] at hsupp
  have hpre : (fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹' (Set.univ ×ˢ Set.Iic (0 : ℝ)) = Set.univ := by
    ext x; simp
  rw [hpre] at hsupp
  exact absurd hsupp (by simp)

/-- Degenerate-base sharpness witness (`D = 0`): for `μ = 0` (`IsDoublingMeasureWith 0 0`) and
`ν = horizontalSliceMeasure 1`, `carlesonConstant 0 ν = ∞` while
`0 ^ 2 * MeasureTheory.carlesonConst 0 ν = 0`, showing that `IsCarlesonMeasure` (or `0 < D`) is
necessary for `carlesonConstant μ ν ≤ D ^ 2 * carlesonConst μ ν`. -/
theorem not_carlesonConstant_le_zero_mul_carlesonConst :
    ¬ (carlesonConstant (0 : Measure ℝ) (MeasureTheory.horizontalSliceMeasure 1) ≤
        ((0 : ℝ≥0) : ℝ≥0∞) ^ 2 *
          MeasureTheory.carlesonConst (0 : Measure ℝ)
            (MeasureTheory.horizontalSliceMeasure 1)) := by
  have hS :
      {K : ℝ≥0∞ | ∀ (c : ℝ) {r : ℝ}, 0 < r →
        MeasureTheory.horizontalSliceMeasure 1 (CarlesonBox c r) ≤
          K * (0 : Measure ℝ) (Metric.ball c r)} = ∅ := by
    ext K
    simp only [mem_ofPred_eq, FunLike.coe_zero, Pi.zero_apply, mul_zero,
      nonpos_iff_eq_zero, mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, 1, one_pos, ?_⟩
    have hmeas : Measurable (fun x : ℝ ↦ (x, (1 : ℝ))) := measurable_id.prodMk measurable_const
    rw [MeasureTheory.horizontalSliceMeasure_def,
      Measure.map_apply hmeas (measurableSet_carlesonBox 0 1)]
    have hpre : (fun x : ℝ ↦ (x, (1 : ℝ))) ⁻¹' CarlesonBox (0 : ℝ) 1 = Metric.ball 0 1 := by
      ext x; simp [mem_carlesonBox_iff]
    rw [hpre, Real.volume_ball]
    simp
  rw [carlesonConstant_def, hS, sInf_empty]
  simp

/-- Concrete positive witness for `IsDyadicCubeCarlesonWith`: the horizontal slice measure at height
`1` on `(Fin 1 → ℝ) × ℝ` satisfies the dyadic-cube Carleson condition with constant `1`. -/
theorem isDyadicCubeCarlesonWith_horizontalSlice_fin1 :
    IsDyadicCubeCarlesonWith (ι := Fin 1) 1
      ((volume : Measure (Fin 1 → ℝ)).map fun x : Fin 1 → ℝ ↦ (x, (1 : ℝ))) := by
  have hmeas : Measurable (fun x : Fin 1 → ℝ ↦ (x, (1 : ℝ))) :=
    measurable_id.prodMk measurable_const
  refine ⟨?_, fun k m ↦ ?_⟩
  · rw [Measure.map_apply hmeas (MeasurableSet.univ.prod measurableSet_Iic)]
    have hpre : (fun x : Fin 1 → ℝ ↦ (x, (1 : ℝ))) ⁻¹' (Set.univ ×ˢ Set.Iic (0 : ℝ)) = ∅ := by
      ext x; simp
    simp [hpre]
  · rw [Measure.map_apply hmeas (measurableSet_dyadicCarlesonBox k m)]
    by_cases hk : (1 : ℝ) ≤ (2 : ℝ) ^ k
    · have hpre : (fun x : Fin 1 → ℝ ↦ (x, (1 : ℝ))) ⁻¹' DyadicCarlesonBox k m =
          TauCeti.dyadicCube k m := by
        ext x; simp [mem_dyadicCarlesonBox_iff, hk]
      simp [hpre]
    · have hpre : (fun x : Fin 1 → ℝ ↦ (x, (1 : ℝ))) ⁻¹' DyadicCarlesonBox k m = ∅ := by
        ext x
        simp only [mem_preimage, mem_dyadicCarlesonBox_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ _; exact hk
      simp [hpre]

end Witnesses

end Analysis.CarlesonHardyInterop
