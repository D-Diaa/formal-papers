module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure

/-!
# Quasi-Metric Spaces, Aoki–Rolewicz Power Metrization, and Spaces of Homogeneous Type

General theory of $\kappa$-quasi-metrics, open quasi-balls, topology-compatible metrics,
distance-Lipschitz maps, quasi-metric doubling measures and their minimal doubling constant,
Coifman–Weiss spaces of homogeneous type, the unconditional Aoki–Rolewicz–Macías–Segovia
power-metrization theorem (abstract, topology-compatible, and left-invariant group forms),
power-equivalence and bi-Lipschitz transfer, and nontrivial witnesses on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.QuasiMetric.IsQuasiMetric`, `MeasureTheory.QuasiMetric.qball`,
  `MeasureTheory.QuasiMetric.qballFamily`, `MeasureTheory.QuasiMetric.qball_mulLeft`,
  `MeasureTheory.QuasiMetric.qball_addLeft`, `Metric.IsCompatibleMetric`,
  `MeasureTheory.QuasiMetric.IsDistLipschitzWith`: quasi-metrics, quasi-balls, compatible metrics,
  and distance-Lipschitz maps.
* `MeasureTheory.QuasiMetric.IsDoublingMeasure`, `MeasureTheory.QuasiMetric.doublingOrder`,
  `MeasureTheory.QuasiMetric.minDoublingConst`,
  `MeasureTheory.QuasiMetric.isDoublingMeasure_minDoublingConst`,
  `MeasureTheory.QuasiMetric.IsDoublingMeasure.measure_qball_mul_le_of_one_le`,
  `MeasureTheory.QuasiMetric.IsHomogeneousSpace`,
  `MeasureTheory.QuasiMetric.separableSpace_of_isHomogeneousSpace`: quasi-metric doubling
  measures, scaling formula $(D)$, spaces of homogeneous type, separability, and two-way bridge to
  `MeasureTheory.IsDoublingMeasureWith`.
* `MeasureTheory.QuasiMetric.exists_rpow_equiv_metric_of_isQuasiMetric`,
  `MeasureTheory.QuasiMetric.exists_rpow_equiv_isCompatibleMetric_of_isQuasiMetric`,
  `MeasureTheory.QuasiMetric.exists_rpow_equiv_mulLeft_isCompatibleMetric_of_isQuasiMetric`,
  `MeasureTheory.QuasiMetric.isDoublingMeasure_of_rpow_equiv`,
  `MeasureTheory.QuasiMetric.isHomogeneousSpace_of_rpow_equiv`,
  `MeasureTheory.QuasiMetric.exists_rpow_equiv_isHomogeneousSpace`,
  `MeasureTheory.QuasiMetric.exists_rpow_equiv_mulLeft_isHomogeneousSpace`,
  `MeasureTheory.QuasiMetric.isDoublingMeasure_of_biLipschitz`,
  `MeasureTheory.QuasiMetric.isHomogeneousSpace_of_biLipschitz`: Aoki–Rolewicz power metrization
  and power-equivalence / bi-Lipschitz transfer.
* `MeasureTheory.QuasiMetric.isDoublingMeasure_real`,
  `MeasureTheory.QuasiMetric.minDoublingConst_real`,
  `MeasureTheory.QuasiMetric.isHomogeneousSpace_real`,
  `MeasureTheory.QuasiMetric.not_exists_isDoublingMeasure_of_bdd_of_measure_univ_eq_top`,
  `MeasureTheory.QuasiMetric.not_exists_isDoublingMeasure_min_abs_sub_one_real`: positive and
  negative witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Quasi-Metrics, Quasi-Balls, Compatible Metrics, and Lipschitz Maps
(`def:mm-quasi-metric`) -/

namespace MeasureTheory.QuasiMetric

section QuasiMetricDefs

variable {X : Type*} {ρ : X → X → ℝ} {κ : ℝ}

/-- A symmetric nonnegative function `ρ : X → X → ℝ` is a *`κ`-quasi-metric* (`1 ≤ κ`) if it
separates points (`ρ x y = 0 ↔ x = y`) and satisfies `ρ x z ≤ κ * (ρ x y + ρ y z)`. -/
def IsQuasiMetric (ρ : X → X → ℝ) (κ : ℝ) : Prop :=
  1 ≤ κ ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
    (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ κ * (ρ x y + ρ y z))

theorem isQuasiMetric_def (ρ : X → X → ℝ) (κ : ℝ) :
    IsQuasiMetric ρ κ =
      (1 ≤ κ ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
        (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ κ * (ρ x y + ρ y z))) := rfl

@[simp, grind =]
theorem isQuasiMetric_iff :
    IsQuasiMetric ρ κ ↔
      1 ≤ κ ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
        (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ κ * (ρ x y + ρ y z)) := Iff.rfl

theorem IsQuasiMetric.one_le (h : IsQuasiMetric ρ κ) : 1 ≤ κ := h.1

theorem IsQuasiMetric.nonneg (h : IsQuasiMetric ρ κ) (x y : X) : 0 ≤ ρ x y := h.2.1 x y

theorem IsQuasiMetric.eq_zero_iff (h : IsQuasiMetric ρ κ) {x y : X} : ρ x y = 0 ↔ x = y :=
  h.2.2.1 x y

theorem IsQuasiMetric.self (h : IsQuasiMetric ρ κ) (x : X) : ρ x x = 0 := h.eq_zero_iff.mpr rfl

theorem IsQuasiMetric.symm (h : IsQuasiMetric ρ κ) (x y : X) : ρ x y = ρ y x := h.2.2.2.1 x y

theorem IsQuasiMetric.triangle (h : IsQuasiMetric ρ κ) (x y z : X) :
    ρ x z ≤ κ * (ρ x y + ρ y z) := h.2.2.2.2 x y z

theorem IsQuasiMetric.pos_of_ne (h : IsQuasiMetric ρ κ) {x y : X} (hxy : x ≠ y) : 0 < ρ x y :=
  lt_of_le_of_ne (h.nonneg x y) (Ne.symm (mt h.eq_zero_iff.mp hxy))

/-- Monotonicity of `IsQuasiMetric` in the quasi-triangle constant (`κ ≤ κ'`). -/
theorem IsQuasiMetric.mono_const (h : IsQuasiMetric ρ κ) {κ' : ℝ} (hκ : κ ≤ κ') :
    IsQuasiMetric ρ κ' :=
  ⟨h.one_le.trans hκ, h.nonneg, fun x y ↦ h.eq_zero_iff (x := x) (y := y), h.symm, fun x y z ↦
    (h.triangle x y z).trans
      (mul_le_mul_of_nonneg_right hκ (add_nonneg (h.nonneg x y) (h.nonneg y z)))⟩

/-- Every metric space distance `dist` is a `1`-quasi-metric. -/
theorem isQuasiMetric_dist {Y : Type*} [MetricSpace Y] : IsQuasiMetric (dist : Y → Y → ℝ) 1 :=
  ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ by
    rw [one_mul]; exact dist_triangle x y z⟩

/-- The open quasi-ball `{y | ρ x y < r}` of center `x` and radius `r`. -/
def qball (ρ : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | ρ x y < r}

theorem qball_def (ρ : X → X → ℝ) (x : X) (r : ℝ) : qball ρ x r = {y | ρ x y < r} := rfl

@[simp, grind =]
theorem mem_qball {x y : X} {r : ℝ} : y ∈ qball ρ x r ↔ ρ x y < r := Iff.rfl

/-- The family of all open quasi-balls of positive radius associated to `ρ`. -/
def qballFamily (ρ : X → X → ℝ) : Set (Set X) := {B | ∃ x r, 0 < r ∧ B = qball ρ x r}

theorem qballFamily_def (ρ : X → X → ℝ) :
    qballFamily ρ = {B | ∃ x r, 0 < r ∧ B = qball ρ x r} := rfl

@[simp, grind =]
theorem mem_qballFamily {B : Set X} : B ∈ qballFamily ρ ↔ ∃ x r, 0 < r ∧ B = qball ρ x r := Iff.rfl

/-- On a pseudometric space, `qball dist x r` coincides with `Metric.ball x r`. -/
theorem qball_dist_eq_ball {Y : Type*} [PseudoMetricSpace Y] (x : Y) (r : ℝ) :
    qball (dist : Y → Y → ℝ) x r = Metric.ball x r := by
  ext y; simp [Metric.mem_ball, dist_comm]

theorem IsQuasiMetric.mem_qball_self (h : IsQuasiMetric ρ κ) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ qball ρ x r := by simpa [h.self x] using hr

/-- Monotonicity of `qball` in the radius. -/
theorem qball_mono {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : qball ρ x r₁ ⊆ qball ρ x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr

/-- Left translation invariance of quasi-balls for a left-invariant distance on a group. -/
@[to_additive
/-- Left translation invariance of quasi-balls for a left-invariant distance on an additive group.
-/]
theorem qball_mulLeft {G : Type*} [Group G] {ρG : G → G → ℝ}
    (hinv : ∀ g x y, ρG (g * x) (g * y) = ρG x y) (g x : G) (r : ℝ) :
    qball ρG (g * x) r = (g * ·) '' qball ρG x r := by
  ext y
  simp only [mem_qball, Set.mem_image]
  refine ⟨fun hy ↦ ⟨g⁻¹ * y, ?_, by simp⟩, fun ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ by rwa [hinv]⟩
  have h := hinv g x (g⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  rwa [← h]

end QuasiMetricDefs

section DistLipschitz

variable {X Y Z : Type*} {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {ρZ : Z → Z → ℝ}

/-- A map `f : X → Y` is *`L`-Lipschitz* for `(ρX, ρY)` if `0 ≤ L` and
`ρY (f x) (f y) ≤ L * ρX x y` for all `x y : X`. -/
def IsDistLipschitzWith (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (L : ℝ) (f : X → Y) : Prop :=
  0 ≤ L ∧ ∀ x y, ρY (f x) (f y) ≤ L * ρX x y

theorem isDistLipschitzWith_def (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (L : ℝ) (f : X → Y) :
    IsDistLipschitzWith ρX ρY L f = (0 ≤ L ∧ ∀ x y, ρY (f x) (f y) ≤ L * ρX x y) := rfl

@[simp, grind =]
theorem isDistLipschitzWith_iff {L : ℝ} {f : X → Y} :
    IsDistLipschitzWith ρX ρY L f ↔ 0 ≤ L ∧ ∀ x y, ρY (f x) (f y) ≤ L * ρX x y := Iff.rfl

theorem IsDistLipschitzWith.nonneg {L : ℝ} {f : X → Y} (h : IsDistLipschitzWith ρX ρY L f) :
    0 ≤ L := h.1

theorem IsDistLipschitzWith.dist_le_mul {L : ℝ} {f : X → Y} (h : IsDistLipschitzWith ρX ρY L f)
    (x y : X) : ρY (f x) (f y) ≤ L * ρX x y := h.2 x y

/-- The identity map is `1`-Lipschitz for any distance function `ρX`. -/
theorem IsDistLipschitzWith.id (ρX : X → X → ℝ) : IsDistLipschitzWith ρX ρX 1 id :=
  ⟨zero_le_one, fun _ _ ↦ by simp⟩

/-- Composition of distance-Lipschitz maps multiplies Lipschitz constants. -/
theorem IsDistLipschitzWith.comp {L₁ L₂ : ℝ} {f : X → Y} {g : Y → Z}
    (hg : IsDistLipschitzWith ρY ρZ L₂ g) (hf : IsDistLipschitzWith ρX ρY L₁ f) :
    IsDistLipschitzWith ρX ρZ (L₂ * L₁) (g ∘ f) :=
  ⟨mul_nonneg hg.nonneg hf.nonneg, fun x y ↦
    (hg.dist_le_mul (f x) (f y)).trans <|
      (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) hg.nonneg).trans_eq (mul_assoc _ _ _).symm⟩

/-- Monotonicity of `IsDistLipschitzWith` in the Lipschitz constant for nonnegative `ρX`. -/
theorem IsDistLipschitzWith.mono {L₁ L₂ : ℝ} {f : X → Y} (h : IsDistLipschitzWith ρX ρY L₁ f)
    (hL : L₁ ≤ L₂) (hρ : ∀ x y, 0 ≤ ρX x y) : IsDistLipschitzWith ρX ρY L₂ f :=
  ⟨h.nonneg.trans hL, fun x y ↦
    (h.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL (hρ x y))⟩

/-- If `e : X ≃ Y` has `L`-Lipschitz inverse `e.symm` (`0 < L`), then
`e ⁻¹' qball ρY (e x) r ⊆ qball ρX x (L * r)`. -/
theorem IsDistLipschitzWith.preimage_qball_subset_of_symm_lipschitz {L : ℝ} {e : X ≃ Y}
    (h : IsDistLipschitzWith ρY ρX L e.symm) (hL : 0 < L) (x : X) (r : ℝ) :
    e ⁻¹' qball ρY (e x) r ⊆ qball ρX x (L * r) := by
  intro y hy
  rw [Set.mem_preimage, mem_qball] at hy
  rw [mem_qball]
  calc ρX x y = ρX (e.symm (e x)) (e.symm (e y)) := by simp
    _ ≤ L * ρY (e x) (e y) := h.dist_le_mul (e x) (e y)
    _ < L * r := mul_lt_mul_of_pos_left hy hL

/-- On pseudometric spaces, `IsDistLipschitzWith dist dist K f` coincides with `LipschitzWith K f`.
-/
theorem isDistLipschitzWith_dist_iff_lipschitzWith [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} :
    IsDistLipschitzWith (dist : X → X → ℝ) (dist : Y → Y → ℝ) K f ↔ LipschitzWith K f := by
  rw [isDistLipschitzWith_iff, lipschitzWith_iff_dist_le_mul]
  exact and_iff_right K.coe_nonneg

/-- The minimal distance-Lipschitz constant of `f : X → Y` with respect to `ρX` and `ρY`:
`sInf {L : ℝ | IsDistLipschitzWith ρX ρY L f}` (equals `0` when the set is empty). -/
noncomputable def minDistLipschitzConst (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (f : X → Y) : ℝ :=
  sInf {L : ℝ | IsDistLipschitzWith ρX ρY L f}

theorem minDistLipschitzConst_def (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (f : X → Y) :
    minDistLipschitzConst ρX ρY f = sInf {L : ℝ | IsDistLipschitzWith ρX ρY L f} := rfl

/-- The set of distance-Lipschitz constants is bounded below by `0`. -/
theorem bddBelow_isDistLipschitzWith (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (f : X → Y) :
    BddBelow {L : ℝ | IsDistLipschitzWith ρX ρY L f} :=
  ⟨0, fun _ hL ↦ hL.nonneg⟩

/-- The minimal distance-Lipschitz constant is always nonnegative. -/
theorem minDistLipschitzConst_nonneg (ρX : X → X → ℝ) (ρY : Y → Y → ℝ) (f : X → Y) :
    0 ≤ minDistLipschitzConst ρX ρY f := by
  by_cases hne : {L : ℝ | IsDistLipschitzWith ρX ρY L f}.Nonempty
  · exact le_csInf hne fun _ hL ↦ hL.nonneg
  · rw [minDistLipschitzConst_def, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-- Every distance-Lipschitz constant bounds `minDistLipschitzConst` from above. -/
theorem minDistLipschitzConst_le {L : ℝ} {f : X → Y} (h : IsDistLipschitzWith ρX ρY L f) :
    minDistLipschitzConst ρX ρY f ≤ L :=
  csInf_le (bddBelow_isDistLipschitzWith ρX ρY f) h

/-- Attainment: whenever `f` admits a finite distance-Lipschitz constant, it is
`minDistLipschitzConst ρX ρY f`-Lipschitz. -/
theorem isDistLipschitzWith_minDistLipschitzConst {f : X → Y}
    (h : ∃ L : ℝ, IsDistLipschitzWith ρX ρY L f) (hρX : ∀ x y, 0 ≤ ρX x y) :
    IsDistLipschitzWith ρX ρY (minDistLipschitzConst ρX ρY f) f := by
  refine ⟨minDistLipschitzConst_nonneg ρX ρY f, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (hρX x y) with h0 | hpos
  · obtain ⟨L, hL⟩ := h
    have hle := hL.dist_le_mul x y
    rw [← h0, mul_zero] at hle
    simpa [← h0] using hle
  · rw [← div_le_iff₀ hpos]
    exact le_csInf h fun L hL ↦ (div_le_iff₀ hpos).2 (hL.dist_le_mul x y)

end DistLipschitz

end MeasureTheory.QuasiMetric

namespace Metric

section CompatibleMetric

variable {X : Type*} [TopologicalSpace X] {ρ : X → X → ℝ}

/-- A metric `ρ : X → X → ℝ` (`IsQuasiMetric ρ 1`) is *compatible with the topology* of `X` if
the open quasi-balls `qball ρ x r` (`0 < r`) form a neighborhood basis of `𝓝 x` for every `x`. -/
def IsCompatibleMetric (ρ : X → X → ℝ) : Prop :=
  MeasureTheory.QuasiMetric.IsQuasiMetric ρ 1 ∧
    ∀ x : X, (𝓝 x).HasBasis (0 < ·) (MeasureTheory.QuasiMetric.qball ρ x)

theorem isCompatibleMetric_def (ρ : X → X → ℝ) :
    IsCompatibleMetric ρ =
      (MeasureTheory.QuasiMetric.IsQuasiMetric ρ 1 ∧
        ∀ x : X, (𝓝 x).HasBasis (0 < ·) (MeasureTheory.QuasiMetric.qball ρ x)) := rfl

@[simp, grind =]
theorem isCompatibleMetric_iff :
    IsCompatibleMetric ρ ↔
      MeasureTheory.QuasiMetric.IsQuasiMetric ρ 1 ∧
        ∀ x : X, (𝓝 x).HasBasis (0 < ·) (MeasureTheory.QuasiMetric.qball ρ x) := Iff.rfl

/-- Construct `IsCompatibleMetric` from a `1`-quasi-metric and a neighborhood basis of balls. -/
theorem IsCompatibleMetric.of_isQuasiMetric_hasBasis_qball
    (hρ : MeasureTheory.QuasiMetric.IsQuasiMetric ρ 1)
    (hbasis : ∀ x : X, (𝓝 x).HasBasis (0 < ·) (MeasureTheory.QuasiMetric.qball ρ x)) :
    IsCompatibleMetric ρ := ⟨hρ, hbasis⟩

theorem IsCompatibleMetric.isQuasiMetric (h : IsCompatibleMetric ρ) :
    MeasureTheory.QuasiMetric.IsQuasiMetric ρ 1 := h.1

theorem IsCompatibleMetric.hasBasis_qball (h : IsCompatibleMetric ρ) (x : X) :
    (𝓝 x).HasBasis (0 < ·) (MeasureTheory.QuasiMetric.qball ρ x) := h.2 x

theorem IsCompatibleMetric.nonneg (h : IsCompatibleMetric ρ) (x y : X) : 0 ≤ ρ x y :=
  h.isQuasiMetric.nonneg x y

theorem IsCompatibleMetric.symm (h : IsCompatibleMetric ρ) (x y : X) : ρ x y = ρ y x :=
  h.isQuasiMetric.symm x y

theorem IsCompatibleMetric.triangle (h : IsCompatibleMetric ρ) (x y z : X) :
    ρ x z ≤ ρ x y + ρ y z := by simpa using h.isQuasiMetric.triangle x y z

theorem IsCompatibleMetric.mem_nhds_iff (h : IsCompatibleMetric ρ) {x : X} {s : Set X} :
    s ∈ 𝓝 x ↔ ∃ r > 0, MeasureTheory.QuasiMetric.qball ρ x r ⊆ s := (h.hasBasis_qball x).mem_iff

/-- Every open quasi-ball of a compatible metric is open in `X`. -/
theorem IsCompatibleMetric.isOpen_qball (h : IsCompatibleMetric ρ) (x : X) (r : ℝ) :
    IsOpen (MeasureTheory.QuasiMetric.qball ρ x r) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [h.mem_nhds_iff]
  refine ⟨r - ρ x y, sub_pos.mpr hy, fun z hz ↦ ?_⟩
  rw [MeasureTheory.QuasiMetric.mem_qball] at hz ⊢
  linarith [h.triangle x y z]

/-- Pulling back a compatible metric along a homeomorphism yields a compatible metric. -/
theorem IsCompatibleMetric.comp_homeomorph {Y : Type*} [TopologicalSpace Y]
    (h : IsCompatibleMetric ρ) (e : Y ≃ₜ X) :
    IsCompatibleMetric (fun y₁ y₂ ↦ ρ (e y₁) (e y₂)) := by
  refine ⟨⟨le_rfl, fun y₁ y₂ ↦ h.nonneg (e y₁) (e y₂),
    fun y₁ y₂ ↦ h.isQuasiMetric.eq_zero_iff.trans e.injective.eq_iff,
    fun y₁ y₂ ↦ h.symm (e y₁) (e y₂),
    fun y₁ y₂ y₃ ↦ by rw [one_mul]; exact h.triangle (e y₁) (e y₂) (e y₃)⟩, fun y ↦ ?_⟩
  have hcomap := (h.hasBasis_qball (e y)).comap e
  rwa [← e.isInducing.nhds_eq_comap] at hcomap

/-- The distance `dist` of any metric space is a compatible metric. -/
theorem isCompatibleMetric_dist {Y : Type*} [MetricSpace Y] :
    IsCompatibleMetric (dist : Y → Y → ℝ) := by
  refine ⟨MeasureTheory.QuasiMetric.isQuasiMetric_dist, fun x ↦ ?_⟩
  have heq : MeasureTheory.QuasiMetric.qball (dist : Y → Y → ℝ) x = Metric.ball x :=
    funext (MeasureTheory.QuasiMetric.qball_dist_eq_ball x)
  rw [heq]
  exact Metric.nhds_basis_ball

/-- The standard Euclidean distance on `ℝ` is a compatible metric. -/
theorem isCompatibleMetric_dist_real : IsCompatibleMetric (dist : ℝ → ℝ → ℝ) :=
  isCompatibleMetric_dist

end CompatibleMetric

end Metric

/-! ### 2. Quasi-Metric Doubling Measures, Minimal Doubling Constant, Formula $(D)$, and Spaces of
Homogeneous Type (`def:mm-homogeneous-space`, `prop:mm-quasi-doubling`) -/

namespace MeasureTheory.QuasiMetric

section DoublingAndHomogeneous

variable {X : Type*} [MeasurableSpace X] {ρ : X → X → ℝ} {μ : Measure X} {C : ℝ}

/-- A measure `μ` is *doubling with constant `C`* (`1 ≤ C`) for `ρ` if every open quasi-ball of
positive radius has positive finite measure and
`μ (qball ρ x (2 * r)) ≤ ENNReal.ofReal C * μ (qball ρ x r)`. -/
def IsDoublingMeasure (ρ : X → X → ℝ) (μ : Measure X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ x : X, ∀ {r : ℝ}, 0 < r →
    0 < μ (qball ρ x r) ∧ μ (qball ρ x r) < ⊤ ∧
      μ (qball ρ x (2 * r)) ≤ ENNReal.ofReal C * μ (qball ρ x r)

theorem isDoublingMeasure_def (ρ : X → X → ℝ) (μ : Measure X) (C : ℝ) :
    IsDoublingMeasure ρ μ C =
      (1 ≤ C ∧ ∀ x : X, ∀ {r : ℝ}, 0 < r →
        0 < μ (qball ρ x r) ∧ μ (qball ρ x r) < ⊤ ∧
          μ (qball ρ x (2 * r)) ≤ ENNReal.ofReal C * μ (qball ρ x r)) := rfl

@[simp, grind =]
theorem isDoublingMeasure_iff :
    IsDoublingMeasure ρ μ C ↔
      1 ≤ C ∧ ∀ x : X, ∀ {r : ℝ}, 0 < r →
        0 < μ (qball ρ x r) ∧ μ (qball ρ x r) < ⊤ ∧
          μ (qball ρ x (2 * r)) ≤ ENNReal.ofReal C * μ (qball ρ x r) := Iff.rfl

theorem IsDoublingMeasure.one_le (h : IsDoublingMeasure ρ μ C) : 1 ≤ C := h.1

theorem IsDoublingMeasure.measure_qball_pos (h : IsDoublingMeasure ρ μ C) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (qball ρ x r) := (h.2 x hr).1

theorem IsDoublingMeasure.measure_qball_lt_top (h : IsDoublingMeasure ρ μ C) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (qball ρ x r) < ⊤ := (h.2 x hr).2.1

theorem IsDoublingMeasure.measure_qball_two_mul_le (h : IsDoublingMeasure ρ μ C) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (qball ρ x (2 * r)) ≤ ENNReal.ofReal C * μ (qball ρ x r) := (h.2 x hr).2.2

/-- Monotonicity of `IsDoublingMeasure` in the doubling constant (`C ≤ C'`). -/
theorem IsDoublingMeasure.mono (h : IsDoublingMeasure ρ μ C) {C' : ℝ} (hC : C ≤ C') :
    IsDoublingMeasure ρ μ C' :=
  ⟨h.one_le.trans hC, fun x _ hr ↦
    ⟨h.measure_qball_pos x hr, h.measure_qball_lt_top x hr,
      (h.measure_qball_two_mul_le x hr).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)⟩⟩

/-- Dyadic iteration: `μ (qball ρ x (2 ^ k * r)) ≤ ENNReal.ofReal (C ^ k) * μ (qball ρ x r)`. -/
theorem IsDoublingMeasure.measure_qball_two_pow_mul_le (h : IsDoublingMeasure ρ μ C)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (qball ρ x ((2 : ℝ) ^ k * r)) ≤ ENNReal.ofReal (C ^ k) * μ (qball ρ x r) := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.one_le
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (qball ρ x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (qball ρ x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ ENNReal.ofReal C * μ (qball ρ x ((2 : ℝ) ^ k * r)) :=
        h.measure_qball_two_mul_le x (by positivity)
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ k) * μ (qball ρ x r)) :=
        mul_le_mul_right ih _
      _ = ENNReal.ofReal (C ^ (k + 1)) * μ (qball ρ x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC0, pow_succ']

/-- The logarithmic doubling order `Real.log C / Real.log 2`. -/
noncomputable def doublingOrder (C : ℝ) : ℝ := Real.log C / Real.log 2

theorem doublingOrder_def (C : ℝ) : doublingOrder C = Real.log C / Real.log 2 := rfl

/-- For `1 ≤ C`, `doublingOrder C` is nonnegative. -/
theorem doublingOrder_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ doublingOrder C :=
  div_nonneg (Real.log_nonneg hC) (Real.log_nonneg one_le_two)

/-- Identity `2 ^ doublingOrder C = C` for all `0 < C`. -/
theorem two_rpow_doublingOrder {C : ℝ} (hC : 0 < C) : (2 : ℝ) ^ doublingOrder C = C := by
  rw [doublingOrder_def, Real.rpow_def_of_pos zero_lt_two,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hC]

/-- The minimal doubling constant `sInf {C : ℝ | IsDoublingMeasure ρ μ C}` of `(ρ, μ)`. -/
noncomputable def minDoublingConst (ρ : X → X → ℝ) (μ : Measure X) : ℝ :=
  sInf {C : ℝ | IsDoublingMeasure ρ μ C}

theorem minDoublingConst_def (ρ : X → X → ℝ) (μ : Measure X) :
    minDoublingConst ρ μ = sInf {C : ℝ | IsDoublingMeasure ρ μ C} := rfl

/-- Whenever a doubling constant exists, `1 ≤ minDoublingConst ρ μ`. -/
theorem one_le_minDoublingConst (h : ∃ C, IsDoublingMeasure ρ μ C) :
    1 ≤ minDoublingConst ρ μ := le_csInf h fun _ hC ↦ hC.one_le

/-- Every admissible doubling constant bounds `minDoublingConst ρ μ` from above. -/
theorem minDoublingConst_le (h : IsDoublingMeasure ρ μ C) : minDoublingConst ρ μ ≤ C :=
  csInf_le ⟨1, fun _ hC ↦ hC.one_le⟩ h

/-- Lower bound characterization of `minDoublingConst ρ μ`. -/
theorem le_minDoublingConst (h : ∃ C, IsDoublingMeasure ρ μ C) {c : ℝ}
    (hc : ∀ C, IsDoublingMeasure ρ μ C → c ≤ C) : c ≤ minDoublingConst ρ μ := le_csInf h hc

/-- Closedness of the doubling condition under `sInf`: whenever a doubling constant exists,
`minDoublingConst ρ μ` is itself an admissible doubling constant. -/
theorem isDoublingMeasure_minDoublingConst (h : ∃ C, IsDoublingMeasure ρ μ C) :
    IsDoublingMeasure ρ μ (minDoublingConst ρ μ) := by
  rcases h with ⟨C₀, hC₀⟩
  refine ⟨one_le_minDoublingConst ⟨C₀, hC₀⟩, fun x r hr ↦ ?_⟩
  have hpos : 0 < μ (qball ρ x r) := hC₀.measure_qball_pos x hr
  have hfin : μ (qball ρ x r) < ⊤ := hC₀.measure_qball_lt_top x hr
  have hfin2 : μ (qball ρ x (2 * r)) < ⊤ := hC₀.measure_qball_lt_top x (by positivity)
  refine ⟨hpos, hfin, ?_⟩
  have hdiv_ne_top : μ (qball ρ x (2 * r)) / μ (qball ρ x r) ≠ ⊤ :=
    ENNReal.div_ne_top hfin2.ne hpos.ne'
  have hq_le : (μ (qball ρ x (2 * r)) / μ (qball ρ x r)).toReal ≤ minDoublingConst ρ μ := by
    refine le_minDoublingConst ⟨C₀, hC₀⟩ fun C hC ↦ ?_
    have hdiv_le : μ (qball ρ x (2 * r)) / μ (qball ρ x r) ≤ ENNReal.ofReal C :=
      ENNReal.div_le_of_le_mul (hC.measure_qball_two_mul_le x hr)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_le
    rwa [ENNReal.toReal_ofReal (zero_le_one.trans hC.one_le)] at htoReal
  have hdiv_le_min :
      μ (qball ρ x (2 * r)) / μ (qball ρ x r) ≤ ENNReal.ofReal (minDoublingConst ρ μ) := by
    rw [← ENNReal.ofReal_toReal hdiv_ne_top]
    exact ENNReal.ofReal_le_ofReal hq_le
  calc μ (qball ρ x (2 * r))
    _ = (μ (qball ρ x (2 * r)) / μ (qball ρ x r)) * μ (qball ρ x r) :=
      (ENNReal.div_mul_cancel hpos.ne' hfin.ne).symm
    _ ≤ ENNReal.ofReal (minDoublingConst ρ μ) * μ (qball ρ x r) :=
      mul_le_mul_left hdiv_le_min _

/-- Quantitative scaling inequality $(D)$: for `0 < r` and `1 ≤ t`,
`μ (qball ρ x (t * r)) ≤ ENNReal.ofReal (C * t ^ doublingOrder C) * μ (qball ρ x r)`. -/
theorem IsDoublingMeasure.measure_qball_mul_le_of_one_le (h : IsDoublingMeasure ρ μ C)
    (x : X) {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    μ (qball ρ x (t * r)) ≤ ENNReal.ofReal (C * t ^ doublingOrder C) * μ (qball ρ x r) := by
  let n : ℕ := ⌊t⌋₊
  have hn_ne : n ≠ 0 := (Nat.floor_pos.mpr ht).ne'
  let m : ℕ := Nat.log 2 n
  have ht_lt : t < (2 : ℝ) ^ (m + 1) :=
    (Nat.lt_floor_add_one t).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have h2m_le : (2 : ℝ) ^ m ≤ t :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hn_ne : (2 : ℝ) ^ m ≤ n).trans
      (Nat.floor_le (zero_le_one.trans ht))
  have hs : 0 ≤ doublingOrder C := doublingOrder_nonneg h.one_le
  have hCm : C ^ m ≤ t ^ doublingOrder C := calc
    C ^ m = ((2 : ℝ) ^ doublingOrder C) ^ m := by
      rw [two_rpow_doublingOrder (zero_lt_one.trans_le h.one_le)]
    _ = ((2 : ℝ) ^ m) ^ doublingOrder C := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ doublingOrder C) m, ← Real.rpow_mul zero_le_two,
        mul_comm (doublingOrder C) (m : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ t ^ doublingOrder C := Real.rpow_le_rpow (by positivity) h2m_le hs
  have hCpow : C ^ (m + 1) ≤ C * t ^ doublingOrder C := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hCm (zero_le_one.trans h.one_le)
  calc μ (qball ρ x (t * r))
    _ ≤ μ (qball ρ x ((2 : ℝ) ^ (m + 1) * r)) :=
      measure_mono (qball_mono (mul_le_mul_of_nonneg_right ht_lt.le hr.le))
    _ ≤ ENNReal.ofReal (C ^ (m + 1)) * μ (qball ρ x r) :=
      h.measure_qball_two_pow_mul_le (m + 1) x hr
    _ ≤ ENNReal.ofReal (C * t ^ doublingOrder C) * μ (qball ρ x r) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hCpow) _

/-- Formula $(D)$ evaluated at the minimal doubling constant `minDoublingConst ρ μ`. -/
theorem measure_qball_mul_le_minDoublingConst (h : ∃ C, IsDoublingMeasure ρ μ C)
    (x : X) {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    μ (qball ρ x (t * r)) ≤
      ENNReal.ofReal (minDoublingConst ρ μ * t ^ doublingOrder (minDoublingConst ρ μ)) *
        μ (qball ρ x r) :=
  (isDoublingMeasure_minDoublingConst h).measure_qball_mul_le_of_one_le x hr ht

/-- A triple `(X, ρ, μ)` is a *Coifman–Weiss space of homogeneous type* with parameters `(κ, C)`
if `ρ` is a `κ`-quasi-metric, `μ` is doubling with constant `C`, and every open quasi-ball is
measurable. -/
def IsHomogeneousSpace (ρ : X → X → ℝ) (μ : Measure X) (κ C : ℝ) : Prop :=
  IsQuasiMetric ρ κ ∧ IsDoublingMeasure ρ μ C ∧ ∀ x r, MeasurableSet (qball ρ x r)

theorem isHomogeneousSpace_def (ρ : X → X → ℝ) (μ : Measure X) (κ C : ℝ) :
    IsHomogeneousSpace ρ μ κ C =
      (IsQuasiMetric ρ κ ∧ IsDoublingMeasure ρ μ C ∧ ∀ x r, MeasurableSet (qball ρ x r)) := rfl

@[simp, grind =]
theorem isHomogeneousSpace_iff {κ : ℝ} :
    IsHomogeneousSpace ρ μ κ C ↔
      IsQuasiMetric ρ κ ∧ IsDoublingMeasure ρ μ C ∧ ∀ x r, MeasurableSet (qball ρ x r) := Iff.rfl

theorem IsHomogeneousSpace.isQuasiMetric {κ : ℝ} (h : IsHomogeneousSpace ρ μ κ C) :
    IsQuasiMetric ρ κ := h.1

theorem IsHomogeneousSpace.isDoublingMeasure {κ : ℝ} (h : IsHomogeneousSpace ρ μ κ C) :
    IsDoublingMeasure ρ μ C := h.2.1

theorem IsHomogeneousSpace.measurableSet_qball {κ : ℝ} (h : IsHomogeneousSpace ρ μ κ C)
    (x : X) (r : ℝ) : MeasurableSet (qball ρ x r) := h.2.2 x r

/-- Any finite `ε`-separated subset inside `qball ρ x₀ R` of a compatible-metric homogeneous space
has uniformly bounded cardinality. -/
private lemma finset_card_le_of_separated {κ : ℝ} (hcompat : IsQuasiMetric ρ 1)
    (hhom : IsHomogeneousSpace ρ μ κ C) (x₀ : X) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {F : Finset X} (hF_sub : ∀ y ∈ F, y ∈ qball ρ x₀ R)
    (hF_sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε ≤ ρ x y) :
    (F.card : ℝ≥0∞) ≤
      ENNReal.ofReal (C * ((2 * R + ε / 2) / (ε / 2)) ^ doublingOrder C) := by
  let r₀ : ℝ := ε / 2
  have hr₀ : 0 < r₀ := half_pos hε
  let t : ℝ := (2 * R + r₀) / r₀
  have ht : 1 ≤ t := (one_le_div hr₀).mpr (by linarith)
  let K : ℝ≥0∞ := ENNReal.ofReal (C * t ^ doublingOrder C)
  have hdisj : (F : Set X).PairwiseDisjoint (fun y ↦ qball ρ y r₀) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr fun w hwy hwz ↦ ?_
    rw [mem_qball] at hwy hwz
    have htri := hcompat.triangle y w z
    rw [one_mul, hcompat.symm w z] at htri
    have hr₀_eq : r₀ = ε / 2 := rfl
    linarith [hF_sep y hy z hz hyz]
  have hsub_big : (⋃ y ∈ F, qball ρ y r₀) ⊆ qball ρ x₀ (R + r₀) :=
    Set.iUnion₂_subset fun y hy w hw ↦ by
      rw [mem_qball] at hw ⊢
      have hy₀ : ρ x₀ y < R := hF_sub y hy
      have htri := hcompat.triangle x₀ y w
      rw [one_mul] at htri
      linarith
  have hvol_each : ∀ y ∈ F, μ (qball ρ x₀ (R + r₀)) ≤ K * μ (qball ρ y r₀) := by
    intro y hy
    have hsub_y : qball ρ x₀ (R + r₀) ⊆ qball ρ y (t * r₀) := fun z hz ↦ by
      rw [mem_qball] at hz ⊢
      have hy₀ : ρ x₀ y < R := hF_sub y hy
      have htri := hcompat.triangle y x₀ z
      rw [one_mul, hcompat.symm y x₀] at htri
      have htr : t * r₀ = 2 * R + r₀ := div_mul_cancel₀ _ hr₀.ne'
      linarith
    exact (measure_mono hsub_y).trans
      (hhom.isDoublingMeasure.measure_qball_mul_le_of_one_le y hr₀ ht)
  have hM_pos : 0 < μ (qball ρ x₀ (R + r₀)) :=
    hhom.isDoublingMeasure.measure_qball_pos x₀ (by positivity)
  have hM_lt : μ (qball ρ x₀ (R + r₀)) < ⊤ :=
    hhom.isDoublingMeasure.measure_qball_lt_top x₀ (by positivity)
  have hmul : (F.card : ℝ≥0∞) * μ (qball ρ x₀ (R + r₀)) ≤ K * μ (qball ρ x₀ (R + r₀)) := calc
    (F.card : ℝ≥0∞) * μ (qball ρ x₀ (R + r₀))
      = ∑ _y ∈ F, μ (qball ρ x₀ (R + r₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ F, K * μ (qball ρ y r₀) := Finset.sum_le_sum hvol_each
    _ = K * μ (⋃ y ∈ F, qball ρ y r₀) := by
      rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun y _ ↦ hhom.measurableSet_qball y r₀]
    _ ≤ K * μ (qball ρ x₀ (R + r₀)) := mul_le_mul_right (measure_mono hsub_big) _
  exact (ENNReal.mul_le_mul_iff_left hM_pos.ne' hM_lt.ne).mp hmul

/-- Every space of homogeneous type whose distance is a compatible metric is separable. -/
theorem separableSpace_of_isHomogeneousSpace [TopologicalSpace X] {κ : ℝ}
    (hcompat : Metric.IsCompatibleMetric ρ) (hhom : IsHomogeneousSpace ρ μ κ C) :
    TopologicalSpace.SeparableSpace X := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨∅, Set.countable_empty, fun x ↦ hE.elim x⟩
  obtain ⟨x₀⟩ := hNE
  have hnet : ∀ (n m : ℕ), ∃ F : Finset X,
      ∀ z ∈ qball ρ x₀ ((n : ℝ) + 1), ∃ y ∈ F, ρ z y < 1 / ((m : ℝ) + 1) := by
    intro n m
    let R : ℝ := (n : ℝ) + 1
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hR : 0 < R := by positivity
    have hε : 0 < ε := by positivity
    let B : ℝ := C * ((2 * R + ε / 2) / (ε / 2)) ^ doublingOrder C
    let N : ℕ := ⌊B⌋₊
    let P : ℕ → Prop := fun k ↦ ∃ F : Finset X,
      (∀ y ∈ F, y ∈ qball ρ x₀ R) ∧ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε ≤ ρ x y) ∧ F.card = k
    have hP_le : ∀ k, P k → k ≤ N := by
      rintro k ⟨F, hsub, hsep, rfl⟩
      have hcard := finset_card_le_of_separated hcompat.isQuasiMetric hhom x₀ hR hε hsub hsep
      have hB0 : 0 ≤ B :=
        mul_nonneg (zero_le_one.trans hhom.isDoublingMeasure.one_le) (by positivity)
      have hreal : (F.card : ℝ) ≤ B := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard
        simpa [B, ENNReal.toReal_ofReal hB0] using this
      exact Nat.le_floor hreal
    let S : Finset ℕ := (Finset.range (N + 1)).filter P
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos N), ∅, fun _ h ↦ by simp at h,
        fun _ h ↦ by simp at h, rfl⟩⟩
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := S.exists_max_image id hS_ne
    obtain ⟨F, hsub, hsep, hcard⟩ := (Finset.mem_filter.mp hkmax_mem).2
    refine ⟨F, fun z hz ↦ ?_⟩
    by_contra! hfar
    have hz_not : z ∉ F := fun hzF ↦ by
      have hle : ε ≤ ρ z z := hfar z hzF
      rw [hcompat.isQuasiMetric.self z] at hle
      exact not_le_of_gt hε hle
    have hP_succ : P (kmax + 1) := by
      refine ⟨insert z F, ?_, ?_, by rw [Finset.card_insert_of_notMem hz_not, hcard]⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyF
        · exact hz
        · exact hsub y hyF
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxF <;>
          rcases Finset.mem_insert.mp hy with rfl | hyF
        · exact (hxy rfl).elim
        · exact hfar y hyF
        · rw [hcompat.symm]; exact hfar x hxF
        · exact hsep x hxF y hyF hxy
    have hmem_succ : kmax + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_le _ hP_succ)), hP_succ⟩
    exact Nat.not_succ_le_self kmax (hkmax_ge _ hmem_succ)
  choose F hF using hnet
  refine ⟨⋃ p : ℕ × ℕ, (F p.1 p.2 : Set X),
    Set.countable_iUnion fun p ↦ (F p.1 p.2).countable_toSet, ?_⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  obtain ⟨r, hr, hball⟩ := (hcompat.mem_nhds_iff).mp (hU.mem_nhds hz)
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ x₀ z)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  have hm_lt : 1 / ((m : ℝ) + 1) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm
    nlinarith
  obtain ⟨y, hyF, hzy⟩ := hF n m z (show ρ x₀ z < (n : ℝ) + 1 by linarith)
  exact ⟨y, hball (lt_trans hzy hm_lt), Set.mem_iUnion.mpr ⟨(n, m), hyF⟩⟩

/-- Bridge from quasi-metric doubling for `dist` to `MeasureTheory.IsDoublingMeasureWith` on a
pseudometric space. -/
theorem IsDoublingMeasure.isDoublingMeasureWith_dist {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {ν : Measure Y} (h : IsDoublingMeasure (dist : Y → Y → ℝ) ν C) :
    MeasureTheory.IsDoublingMeasureWith ((Real.toNNReal C) ^ 2) ν := by
  refine MeasureTheory.isDoublingMeasureWith_of_ball_two_mul_le fun x r hr ↦ ?_
  have hstep := h.measure_qball_two_mul_le x hr
  rw [qball_dist_eq_ball, qball_dist_eq_ball] at hstep
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C (zero_le_one.trans h.one_le)]

/-- Converse bridge: a `MeasureTheory.IsDoublingMeasureWith` measure with `1 ≤ K` and positive
finite open balls is quasi-metric doubling for `dist` with constant `(K : ℝ) ^ 2`. -/
theorem isDoublingMeasure_dist_of_isDoublingMeasureWith {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {K : ℝ≥0} {ν : Measure Y} (h : MeasureTheory.IsDoublingMeasureWith K ν)
    (hK : 1 ≤ K) (hpos : ∀ x : Y, ∀ {r : ℝ}, 0 < r → 0 < ν (Metric.ball x r))
    (hfin : ∀ x : Y, ∀ {r : ℝ}, 0 < r → ν (Metric.ball x r) < ⊤) :
    IsDoublingMeasure (dist : Y → Y → ℝ) ν ((K : ℝ) ^ 2) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨by nlinarith, fun x _ hr ↦ ?_⟩
  rw [qball_dist_eq_ball, qball_dist_eq_ball]
  refine ⟨hpos x hr, hfin x hr, ?_⟩
  have hball := h.measure_ball_two_mul_le x hr
  have hcoe : ((K : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((K : ℝ) ^ 2) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
  rwa [hcoe] at hball

/-- Bridge from `IsHomogeneousSpace` for `dist` to `MeasureTheory.IsDoublingMeasureWith`. -/
theorem IsHomogeneousSpace.isDoublingMeasureWith_dist {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {ν : Measure Y} {κ : ℝ}
    (h : IsHomogeneousSpace (dist : Y → Y → ℝ) ν κ C) :
    MeasureTheory.IsDoublingMeasureWith ((Real.toNNReal C) ^ 2) ν :=
  h.isDoublingMeasure.isDoublingMeasureWith_dist

/-- Converse bridge from `MeasureTheory.IsDoublingMeasureWith` on an opens-measurable metric space
to `IsHomogeneousSpace` with `κ = 1`. -/
theorem isHomogeneousSpace_dist_of_isDoublingMeasureWith {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {K : ℝ≥0} {ν : Measure Y}
    (h : MeasureTheory.IsDoublingMeasureWith K ν) (hK : 1 ≤ K)
    (hpos : ∀ x : Y, ∀ {r : ℝ}, 0 < r → 0 < ν (Metric.ball x r))
    (hfin : ∀ x : Y, ∀ {r : ℝ}, 0 < r → ν (Metric.ball x r) < ⊤) :
    IsHomogeneousSpace (dist : Y → Y → ℝ) ν 1 ((K : ℝ) ^ 2) :=
  ⟨isQuasiMetric_dist, isDoublingMeasure_dist_of_isDoublingMeasureWith h hK hpos hfin,
    fun x r ↦ by rw [qball_dist_eq_ball]; exact measurableSet_ball⟩

end DoublingAndHomogeneous

/-! ### 3. Aoki–Rolewicz–Macías–Segovia Power Metrization & Doubling Transfer
(`thm:mm-aoki-rolewicz`, `prop:mm-rpow-bilipschitz-transfer`) -/

section AokiRolewicz

private def frinkWeight (n i : ℕ) : ℝ := if i = 0 ∨ i + 1 = n then 1 else 2

private def frinkSum {X : Type*} (f : X → X → ℝ) (n : ℕ) (c : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.range n, frinkWeight n i * f (c i) (c (i + 1))

private def chainSum {X : Type*} (f : X → X → ℝ) (n : ℕ) (c : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.range n, f (c i) (c (i + 1))

private lemma frinkWeight_nonneg (n i : ℕ) : 0 ≤ frinkWeight n i := by
  unfold frinkWeight; split_ifs <;> norm_num

private lemma frinkWeight_le_two (n i : ℕ) : frinkWeight n i ≤ 2 := by
  unfold frinkWeight; split_ifs <;> norm_num

private lemma frinkSum_le_two_mul_chainSum {X : Type*} {f : X → X → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (n : ℕ) (c : ℕ → X) :
    frinkSum f n c ≤ 2 * chainSum f n c := by
  rw [frinkSum, chainSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (frinkWeight_le_two n i) (hf0 _ _)

private lemma frinkSum_one_add_shift_le {X : Type*} {f : X → X → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → X) :
    f (c 0) (c 1) + frinkSum f (n - 1) (fun i ↦ c (1 + i)) ≤ frinkSum f n c := by
  have hn' : n = (n - 1) + 1 := by omega
  rw [frinkSum, frinkSum]
  conv_rhs => rw [hn', Finset.sum_range_succ']
  have hw0 : frinkWeight (n - 1 + 1) 0 = 1 := by simp [frinkWeight]
  rw [hw0, one_mul, add_comm (f (c 0) (c 1))]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) le_rfl
  have hi' : i < n - 1 := Finset.mem_range.mp hi
  have harg : c (1 + i) = c (i + 1) ∧ c (1 + (i + 1)) = c (i + 1 + 1) := by
    constructor <;> exact congrArg c (by omega)
  rw [harg.1, harg.2]
  refine mul_le_mul_of_nonneg_right ?_ (hf0 _ _)
  unfold frinkWeight
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · exact (h1 (Or.inr (Nat.succ.inj (h3.resolve_left id)))).elim
  · norm_num

/-- Exact Frink splitting identity for `1 ≤ m ≤ n - 2`. -/
private lemma frinkSum_split_eq {X : Type*} (f : X → X → ℝ) {n m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) (c : ℕ → X) :
    frinkSum f (m + 1) c + frinkSum f (n - m) (fun i ↦ c (m + i)) = frinkSum f n c := by
  let g : ℕ → ℝ := fun i ↦ f (c i) (c (i + 1))
  have h1 : frinkSum f (m + 1) c =
      (∑ i ∈ Finset.range m, frinkWeight (m + 1) i * g i) + frinkWeight (m + 1) m * g m :=
    Finset.sum_range_succ _ m
  have h2 : frinkSum f (n - m) (fun i ↦ c (m + i)) =
      frinkWeight (n - m) 0 * g m +
        ∑ j ∈ Finset.range (n - m - 1), frinkWeight (n - m) (j + 1) * g (m + 1 + j) := by
    have hpos : n - m = (n - m - 1) + 1 := by omega
    rw [frinkSum]
    conv_lhs => rw [hpos, Finset.sum_range_succ']
    rw [add_comm (frinkWeight (n - m) 0 * g m)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · have hw : frinkWeight (n - m - 1 + 1) (j + 1) = frinkWeight (n - m) (j + 1) := by rw [← hpos]
      have ha1 : m + (j + 1) = m + 1 + j := by omega
      have ha2 : m + (j + 1 + 1) = m + 1 + j + 1 := by omega
      simp only [g, hw, ha1, ha2]
    · simp only [g, add_zero, ← hpos]
  have h3 : frinkSum f n c =
      (∑ i ∈ Finset.range m, frinkWeight n i * g i) + frinkWeight n m * g m +
        ∑ j ∈ Finset.range (n - m - 1), frinkWeight n (m + 1 + j) * g (m + 1 + j) := by
    have hn_eq : n = (m + 1) + (n - m - 1) := by omega
    rw [frinkSum]
    conv_lhs => rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ]
    simp only [← hn_eq, g]
  have hleft : ∑ i ∈ Finset.range m, frinkWeight (m + 1) i * g i =
      ∑ i ∈ Finset.range m, frinkWeight n i * g i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i < m := Finset.mem_range.mp hi
      have hiff : (i = 0 ∨ i + 1 = m + 1) ↔ (i = 0 ∨ i + 1 = n) := by omega
      simp only [frinkWeight, hiff]
  have hright : ∑ j ∈ Finset.range (n - m - 1), frinkWeight (n - m) (j + 1) * g (m + 1 + j) =
      ∑ j ∈ Finset.range (n - m - 1), frinkWeight n (m + 1 + j) * g (m + 1 + j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < n - m - 1 := Finset.mem_range.mp hj
      have hiff : (j + 1 = 0 ∨ j + 1 + 1 = n - m) ↔ (m + 1 + j = 0 ∨ m + 1 + j + 1 = n) := by omega
      simp only [frinkWeight, hiff]
  have hw_mid : frinkWeight (m + 1) m + frinkWeight (n - m) 0 = frinkWeight n m := by
    have w1 : frinkWeight (m + 1) m = 1 := by simp [frinkWeight]
    have w2 : frinkWeight (n - m) 0 = 1 := by simp [frinkWeight]
    have w3 : frinkWeight n m = 2 := by unfold frinkWeight; split_ifs <;> first | rfl | omega
    linarith
  rw [h1, h2, h3, hleft, hright]
  have hmul :
      frinkWeight (m + 1) m * g m + frinkWeight (n - m) 0 * g m = frinkWeight n m * g m := by
    rw [← add_mul, hw_mid]
  linarith

/-- Frink's dyadic chain inequality: if `f ≥ 0` satisfies `f x z ≤ 2 * max (f x y) (f y z)`, then
`f (c 0) (c n) ≤ 2 * frinkSum f n c` for every `n ≥ 1`. -/
private lemma frink_le_two_mul_frinkSum {X : Type*} {f : X → X → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hmax : ∀ x y z, f x z ≤ 2 * max (f x y) (f y z)) :
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℕ → X, f (c 0) (c n) ≤ 2 * frinkSum f n c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn c
    by_cases hn1 : n = 1
    · subst hn1
      simp only [frinkSum, Finset.sum_range_one, frinkWeight, true_or, ↓reduceIte, one_mul]
      linarith [hf0 (c 0) (c 1)]
    by_cases hn2 : n = 2
    · subst hn2
      have hfs : frinkSum f 2 c = f (c 0) (c 1) + f (c 1) (c 2) := by
        simp [frinkSum, Finset.sum_range_succ, frinkWeight]
      rw [hfs]
      have h2 : max (f (c 0) (c 1)) (f (c 1) (c 2)) ≤ f (c 0) (c 1) + f (c 1) (c 2) :=
        max_le (le_add_of_nonneg_right (hf0 _ _)) (le_add_of_nonneg_left (hf0 _ _))
      linarith [hmax (c 0) (c 1) (c 2)]
    have hn3 : 3 ≤ n := by omega
    let A : ℝ := frinkSum f n c
    have hL1_le_A : f (c 0) (c 1) ≤ A := by
      have hsplit := frinkSum_one_add_shift_le hf0 (by omega : 2 ≤ n) c
      have hs0 : 0 ≤ frinkSum f (n - 1) (fun i ↦ c (1 + i)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (frinkWeight_nonneg _ _) (hf0 _ _)
      linarith
    have hRn1_le_A : f (c (n - 1)) (c n) ≤ A := by
      have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i ↦ frinkWeight n i * f (c i) (c (i + 1)))
        (fun i _ ↦ mul_nonneg (frinkWeight_nonneg _ _) (hf0 _ _)) hmem
      have hw : frinkWeight n (n - 1) = 1 := by
        unfold frinkWeight; split_ifs <;> first | rfl | omega
      have hidx : n - 1 + 1 = n := by omega
      rwa [hw, one_mul, hidx] at hle
    by_cases hcase1 : A / 2 < f (c 0) (c 1)
    · have hR1 : frinkSum f (n - 1) (fun i ↦ c (1 + i)) ≤ A / 2 := by
        linarith [frinkSum_one_add_shift_le hf0 (by omega : 2 ≤ n) c]
      have hIH := ih (n - 1) (by omega) (by omega) (fun i ↦ c (1 + i))
      have h1n : 1 + (n - 1) = n := by omega
      simp only [add_zero, h1n] at hIH
      have hmx : max (f (c 0) (c 1)) (f (c 1) (c n)) ≤ A := max_le hL1_le_A (by linarith)
      linarith [hmax (c 0) (c 1) (c n)]
    by_cases hcase2 : frinkSum f (n - 1) c ≤ A / 2
    · have hIH := ih (n - 1) (by omega) (by omega) c
      have hmx : max (f (c 0) (c (n - 1))) (f (c (n - 1)) (c n)) ≤ A :=
        max_le (by linarith) hRn1_le_A
      linarith [hmax (c 0) (c (n - 1)) (c n)]
    push Not at hcase1 hcase2
    classical
    have hQ_ex : ∃ j, A / 2 < frinkSum f j c := ⟨n - 1, hcase2⟩
    let j₀ : ℕ := Nat.find hQ_ex
    have hj₀_gt : A / 2 < frinkSum f j₀ c := Nat.find_spec hQ_ex
    have hj₀_le : j₀ ≤ n - 1 := Nat.find_min' hQ_ex hcase2
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra hlt
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with hj0 | hj1
      · rw [hj0] at hj₀_gt
        have hA0 : 0 ≤ A :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (frinkWeight_nonneg _ _) (hf0 _ _)
        simp only [frinkSum, Finset.range_zero, Finset.sum_empty] at hj₀_gt
        linarith
      · rw [hj1] at hj₀_gt
        simp only [frinkSum, Finset.sum_range_one, frinkWeight, true_or, ↓reduceIte,
          one_mul] at hj₀_gt
        linarith
    let m : ℕ := j₀ - 1
    have hm1 : 1 ≤ m := by omega
    have hm2 : m + 2 ≤ n := by omega
    have hLm : frinkSum f m c ≤ A / 2 := not_lt.mp (Nat.find_min hQ_ex (by omega : m < j₀))
    have hLm1 : A / 2 < frinkSum f (m + 1) c := by
      have heq : m + 1 = j₀ := by omega
      rwa [heq]
    have hRm : frinkSum f (n - m) (fun i ↦ c (m + i)) < A / 2 := by
      linarith [frinkSum_split_eq f hm1 hm2 c]
    have hIH_L := ih m (by omega) hm1 c
    have hIH_R := ih (n - m) (by omega) (by omega) (fun i ↦ c (m + i))
    have hmn : m + (n - m) = n := by omega
    simp only [add_zero, hmn] at hIH_R
    have hmx : max (f (c 0) (c m)) (f (c m) (c n)) ≤ A :=
      max_le (by linarith) (by linarith)
    linarith [hmax (c 0) (c m) (c n)]

/-- Chain infimum metric constructed from a symmetric nonnegative edge weight `f : X → X → ℝ`. -/
private noncomputable def chainInf {X : Type*} (f : X → X → ℝ) (x y : X) : ℝ :=
  sInf {s : ℝ | ∃ (n : ℕ) (c : ℕ → X), c 0 = x ∧ c n = y ∧ s = chainSum f n c}

private lemma chainSum_le_of_chain {X : Type*} {f : X → X → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hfself : ∀ x, f x x = 0)
    (hmax : ∀ x y z, f x z ≤ 2 * max (f x y) (f y z)) (n : ℕ) (c : ℕ → X) :
    (1 / 4 : ℝ) * f (c 0) (c n) ≤ chainSum f n c := by
  cases n with
  | zero => simp [chainSum, hfself]
  | succ n =>
    have h1 := frink_le_two_mul_frinkSum hf0 hmax (n + 1) (Nat.succ_pos n) c
    have h2 := frinkSum_le_two_mul_chainSum hf0 (n + 1) c
    linarith

private lemma chainInf_bounds_and_metric {X : Type*} {f : X → X → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hfzero : ∀ x y, f x y = 0 ↔ x = y)
    (hfsymm : ∀ x y, f x y = f y x) (hmax : ∀ x y z, f x z ≤ 2 * max (f x y) (f y z)) :
    IsQuasiMetric (chainInf f) 1 ∧
      ∀ x y, (1 / 4 : ℝ) * f x y ≤ chainInf f x y ∧ chainInf f x y ≤ f x y := by
  have hfself : ∀ x, f x x = 0 := fun x ↦ (hfzero x x).mpr rfl
  let S : X → X → Set ℝ := fun x y ↦
    {s : ℝ | ∃ (n : ℕ) (c : ℕ → X), c 0 = x ∧ c n = y ∧ s = chainSum f n c}
  have hS_ne : ∀ x y, (S x y).Nonempty := fun x y ↦
    ⟨f x y, 1, fun i ↦ if i = 0 then x else y, by simp, by simp, by simp [chainSum]⟩
  have hS_bdd : ∀ x y, BddBelow (S x y) := fun x y ↦
    ⟨(1 / 4 : ℝ) * f x y, by
      rintro s ⟨n, c, rfl, rfl, rfl⟩; exact chainSum_le_of_chain hf0 hfself hmax n c⟩
  have hlow : ∀ x y, (1 / 4 : ℝ) * f x y ≤ chainInf f x y := fun x y ↦
    le_csInf (hS_ne x y) (by
      rintro s ⟨n, c, rfl, rfl, rfl⟩; exact chainSum_le_of_chain hf0 hfself hmax n c)
  have hupp : ∀ x y, chainInf f x y ≤ f x y := fun x y ↦
    csInf_le (hS_bdd x y) ⟨1, fun i ↦ if i = 0 then x else y, by simp, by simp, by simp [chainSum]⟩
  have hsymm : ∀ x y, chainInf f x y = chainInf f y x := by
    have hsub : ∀ x y, S x y ⊆ S y x := by
      rintro x y s ⟨n, c, h0, hl, rfl⟩
      refine ⟨n, fun i ↦ c (n - i), by simpa using hl, by simpa using h0, ?_⟩
      rw [chainSum, chainSum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 : n - 1 - i = n - (i + 1) := by omega
      have h2 : n - (i + 1) + 1 = n - i := by omega
      rw [h1, h2, hfsymm]
    intro x y
    exact congrArg sInf (Set.Subset.antisymm (hsub x y) (hsub y x))
  have htri : ∀ x y z, chainInf f x z ≤ chainInf f x y + chainInf f y z := by
    intro x y z
    have hcat : ∀ s₁ ∈ S x y, ∀ s₂ ∈ S y z, chainInf f x z ≤ s₁ + s₂ := by
      rintro s₁ ⟨n₁, c₁, hc₁0, hc₁l, rfl⟩ s₂ ⟨n₂, c₂, hc₂0, hc₂l, rfl⟩
      let c : ℕ → X := fun i ↦ if i ≤ n₁ then c₁ i else c₂ (i - n₁)
      have hc0 : c 0 = x := by simp [c, hc₁0]
      have hcl : c (n₁ + n₂) = z := by
        by_cases hn₂ : n₂ = 0
        · subst hn₂; have : y = z := hc₂0.symm.trans hc₂l; simpa [c, this] using hc₁l
        · have hnot : ¬ (n₁ + n₂ ≤ n₁) := by omega
          simpa [c, hnot] using hc₂l
      have hsum : chainSum f (n₁ + n₂) c = chainSum f n₁ c₁ + chainSum f n₂ c₂ := by
        rw [chainSum, chainSum, chainSum, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i < n₁ := Finset.mem_range.mp hi
          simp [c, hi'.le, Nat.succ_le_of_lt hi']
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h2 : ¬ (n₁ + j + 1 ≤ n₁) := by omega
          by_cases hj0 : j = 0
          · subst hj0
            simp only [c, add_zero, le_refl, ↓reduceIte, h2, Nat.add_sub_cancel_left, hc₁l, ← hc₂0]
          · have h1 : ¬ (n₁ + j ≤ n₁) := by omega
            have hsub1 : n₁ + j - n₁ = j := by omega
            have hsub2 : n₁ + j + 1 - n₁ = j + 1 := by omega
            simp only [c, h1, h2, ↓reduceIte, hsub1, hsub2]
      exact (csInf_le (hS_bdd x z) ⟨n₁ + n₂, c, hc0, hcl, rfl⟩).trans_eq hsum
    have hstep1 : ∀ s₁ ∈ S x y, chainInf f x z - chainInf f y z ≤ s₁ := fun s₁ hs₁ ↦ by
      have : chainInf f x z - s₁ ≤ chainInf f y z :=
        le_csInf (hS_ne y z) fun s₂ hs₂ ↦ sub_le_iff_le_add'.mpr (hcat s₁ hs₁ s₂ hs₂)
      linarith
    have hstep2 : chainInf f x z - chainInf f y z ≤ chainInf f x y := le_csInf (hS_ne x y) hstep1
    linarith
  refine ⟨⟨le_rfl, fun x y ↦ le_trans (mul_nonneg (by norm_num) (hf0 x y)) (hlow x y),
    fun x y ↦ ⟨fun h0 ↦ (hfzero x y).mp (le_antisymm (by linarith [hlow x y]) (hf0 x y)),
      fun hxy ↦ hxy ▸ le_antisymm ((hupp x x).trans_eq (hfself x))
        (le_trans (mul_nonneg (by norm_num) (hf0 x x)) (hlow x x))⟩,
    hsymm, fun x y z ↦ by rw [one_mul]; exact htri x y z⟩,
    fun x y ↦ ⟨hlow x y, hupp x y⟩⟩

/-- Left-invariance of `chainInf f` when `f` is left-invariant on a group. -/
@[to_additive]
private lemma chainInf_mulLeft {G : Type*} [Group G] {f : G → G → ℝ}
    (hinv : ∀ g x y, f (g * x) (g * y) = f x y) (g x y : G) :
    chainInf f (g * x) (g * y) = chainInf f x y := by
  unfold chainInf; congr 1; ext s; constructor
  · rintro ⟨n, c, h0, hl, rfl⟩
    refine ⟨n, fun i ↦ g⁻¹ * c i, by simp [h0], by simp [hl],
      Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [← hinv g (g⁻¹ * c i) (g⁻¹ * c (i + 1))]; simp
  · rintro ⟨n, c, h0, hl, rfl⟩
    exact ⟨n, fun i ↦ g * c i, by simp [h0], by simp [hl],
      Finset.sum_congr rfl fun i _ ↦ (hinv g _ _).symm⟩

/-- Core Aoki–Rolewicz construction producing `d = chainInf (ρ ^ p)` for
`p = Real.log 2 / Real.log (2 * κ)`. -/
private lemma aoki_rolewicz_core {X : Type*} {ρ : X → X → ℝ} {κ : ℝ} (hρ : IsQuasiMetric ρ κ) :
    let p : ℝ := Real.log 2 / Real.log (2 * κ)
    let f : X → X → ℝ := fun x y ↦ ρ x y ^ p
    0 < p ∧ IsQuasiMetric (chainInf f) 1 ∧
      ∀ x y, (1 : ℝ) * chainInf f x y ^ (1 / p) ≤ ρ x y ∧
        ρ x y ≤ (4 : ℝ) ^ (1 / p) * chainInf f x y ^ (1 / p) := by
  intro p f
  have h2κ_ge : (2 : ℝ) ≤ 2 * κ := by linarith [hρ.one_le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2κ_pos : 0 < Real.log (2 * κ) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two h2κ_ge)
  have hp_pos : 0 < p := div_pos hlog2_pos hlog2κ_pos
  have h2κ_rpow : (2 * κ) ^ p = 2 := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2 * κ),
      mul_div_cancel₀ _ hlog2κ_pos.ne', Real.exp_log zero_lt_two]
  have hf0 : ∀ x y, 0 ≤ f x y := fun x y ↦ Real.rpow_nonneg (hρ.nonneg x y) p
  have hfzero : ∀ x y, f x y = 0 ↔ x = y := fun x y ↦ by
    rw [← hρ.eq_zero_iff]; exact Real.rpow_eq_zero (hρ.nonneg x y) hp_pos.ne'
  have hfsymm : ∀ x y, f x y = f y x := fun x y ↦ by simp [f, hρ.symm x y]
  have hmax : ∀ x y z, f x z ≤ 2 * max (f x y) (f y z) := fun x y z ↦ by
    have htri : ρ x z ≤ (2 * κ) * max (ρ x y) (ρ y z) := by
      have hsum : ρ x y + ρ y z ≤ 2 * max (ρ x y) (ρ y z) := by
        linarith [le_max_left (ρ x y) (ρ y z), le_max_right (ρ x y) (ρ y z)]
      calc ρ x z ≤ κ * (ρ x y + ρ y z) := hρ.triangle x y z
        _ ≤ κ * (2 * max (ρ x y) (ρ y z)) :=
          mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hρ.one_le)
        _ = (2 * κ) * max (ρ x y) (ρ y z) := by ring
    have hmx_nonneg : 0 ≤ max (ρ x y) (ρ y z) := le_trans (hρ.nonneg x y) (le_max_left _ _)
    calc f x z = ρ x z ^ p := rfl
      _ ≤ ((2 * κ) * max (ρ x y) (ρ y z)) ^ p :=
        Real.rpow_le_rpow (hρ.nonneg x z) htri hp_pos.le
      _ = (2 * κ) ^ p * max (ρ x y) (ρ y z) ^ p := Real.mul_rpow (by linarith) hmx_nonneg
      _ = 2 * max (f x y) (f y z) := by
        rw [h2κ_rpow]; congr 1
        rcases le_total (ρ x y) (ρ y z) with hle | hle
        · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (hρ.nonneg x y) hle hp_pos.le)]
        · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (hρ.nonneg y z) hle hp_pos.le)]
  obtain ⟨hmet, hbounds⟩ := chainInf_bounds_and_metric hf0 hfzero hfsymm hmax
  refine ⟨hp_pos, hmet, fun x y ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := hbounds x y
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hpow_cancel : (ρ x y ^ p) ^ (1 / p) = ρ x y := by
    rw [← Real.rpow_mul (hρ.nonneg x y), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [one_mul, ← hpow_cancel]
    exact Real.rpow_le_rpow (hmet.nonneg x y) hupp hinv_pos.le
  calc ρ x y = (ρ x y ^ p) ^ (1 / p) := hpow_cancel.symm
    _ ≤ (4 * chainInf f x y) ^ (1 / p) :=
      Real.rpow_le_rpow (hf0 x y) (by linarith) hinv_pos.le
    _ = (4 : ℝ) ^ (1 / p) * chainInf f x y ^ (1 / p) :=
      Real.mul_rpow (by norm_num) (hmet.nonneg x y)

/-- **Aoki–Rolewicz–Macías–Segovia Power Metrization Theorem**: every `κ`-quasi-metric `ρ` is
power-equivalent to a genuine metric `d` (`IsQuasiMetric d 1`). -/
theorem exists_rpow_equiv_metric_of_isQuasiMetric {X : Type*} {ρ : X → X → ℝ} {κ : ℝ}
    (hρ : IsQuasiMetric ρ κ) :
    ∃ (d : X → X → ℝ) (a b β : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧ IsQuasiMetric d 1 ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨hp, hmet, hbounds⟩ := aoki_rolewicz_core hρ
  exact ⟨_, 1, (4 : ℝ) ^ (1 / (Real.log 2 / Real.log (2 * κ))),
    Real.log 2 / Real.log (2 * κ), zero_lt_one, Real.rpow_pos_of_pos (by norm_num) _, hp,
    hmet, hbounds⟩

/-- Power-equivalence ball inclusion: `qball d x r ⊆ qball ρ x (b * r ^ (1 / β))`. -/
theorem qball_subset_qball_mul_rpow {X : Type*} {ρ d : X → X → ℝ} {b β : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hb : 0 < b) (hβ : 0 < β)
    (hle : ∀ x y, ρ x y ≤ b * d x y ^ (1 / β)) (x : X) (r : ℝ) :
    qball d x r ⊆ qball ρ x (b * r ^ (1 / β)) := fun y hy ↦
  (hle x y).trans_lt <|
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hd x y) hy (one_div_pos.mpr hβ)) hb

/-- Power-equivalence ball inclusion: `qball ρ x (c * r ^ (1 / β)) ⊆ qball d x ((c / a) ^ β * r)`.
-/
theorem qball_mul_rpow_subset_qball_div_rpow {X : Type*} {ρ d : X → X → ℝ} {a c β : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < a) (hc : 0 < c) (hβ : 0 < β)
    (hle : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y) (x : X) {r : ℝ} (hr : 0 < r) :
    qball ρ x (c * r ^ (1 / β)) ⊆ qball d x ((c / a) ^ β * r) := by
  intro y hy
  rw [mem_qball] at hy ⊢
  have h1 : d x y ^ (1 / β) < (c / a) * r ^ (1 / β) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha]; linarith [hle x y]
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (hd x y) _) h1 hβ
  rwa [← Real.rpow_mul (hd x y), one_div_mul_cancel hβ.ne', Real.rpow_one,
    Real.mul_rpow (div_pos hc ha).le (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h2

/-- Specialization `qball ρ x (a * r ^ (1 / β)) ⊆ qball d x r`. -/
theorem qball_mul_rpow_subset_qball {X : Type*} {ρ d : X → X → ℝ} {a β : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < a) (hβ : 0 < β)
    (hle : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y) (x : X) {r : ℝ} (hr : 0 < r) :
    qball ρ x (a * r ^ (1 / β)) ⊆ qball d x r := by
  simpa [div_self ha.ne'] using qball_mul_rpow_subset_qball_div_rpow hd ha ha hβ hle x hr

private lemma hasBasis_qball_of_rpow_equiv {X : Type*} [TopologicalSpace X] {ρ d : X → X → ℝ}
    {a b β : ℝ} (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (heq : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β))
    (hbasis : ∀ x : X, (𝓝 x).HasBasis (0 < ·) (qball ρ x)) (x : X) :
    (𝓝 x).HasBasis (0 < ·) (qball d x) := by
  refine (hbasis x).to_hasBasis ?_ ?_
  · intro r hr
    refine ⟨(r / b) ^ β, Real.rpow_pos_of_pos (div_pos hr hb) β, ?_⟩
    have hsub := qball_subset_qball_mul_rpow hd hb hβ (fun u v ↦ (heq u v).2) x ((r / b) ^ β)
    rwa [← Real.rpow_mul (div_pos hr hb).le, mul_one_div_cancel hβ.ne', Real.rpow_one,
      mul_div_cancel₀ _ hb.ne'] at hsub
  · intro r hr
    exact ⟨a * r ^ (1 / β), mul_pos ha (Real.rpow_pos_of_pos hr _),
      qball_mul_rpow_subset_qball hd ha hβ (fun u v ↦ (heq u v).1) x hr⟩

/-- Topology-compatible Aoki–Rolewicz power metrization. -/
theorem exists_rpow_equiv_isCompatibleMetric_of_isQuasiMetric {X : Type*} [TopologicalSpace X]
    {ρ : X → X → ℝ} {κ : ℝ} (hρ : IsQuasiMetric ρ κ)
    (hbasis : ∀ x : X, (𝓝 x).HasBasis (0 < ·) (qball ρ x)) :
    ∃ (d : X → X → ℝ) (a b β : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧ Metric.IsCompatibleMetric d ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨d, a, b, β, ha, hb, hβ, hd_met, heq⟩ := exists_rpow_equiv_metric_of_isQuasiMetric hρ
  exact ⟨d, a, b, β, ha, hb, hβ,
    Metric.IsCompatibleMetric.of_isQuasiMetric_hasBasis_qball hd_met
      (hasBasis_qball_of_rpow_equiv hd_met.nonneg ha hb hβ heq hbasis), heq⟩

/-- Left-invariant group Aoki–Rolewicz power metrization. -/
@[to_additive
/-- Left-invariant additive-group Aoki–Rolewicz power metrization. -/]
theorem exists_rpow_equiv_mulLeft_isCompatibleMetric_of_isQuasiMetric {G : Type*} [Group G]
    [TopologicalSpace G] {ρ : G → G → ℝ} {κ : ℝ} (hρ : IsQuasiMetric ρ κ)
    (hinv : ∀ g x y, ρ (g * x) (g * y) = ρ x y)
    (hbasis : ∀ x : G, (𝓝 x).HasBasis (0 < ·) (qball ρ x)) :
    ∃ (d : G → G → ℝ) (a b β : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧ Metric.IsCompatibleMetric d ∧
      (∀ g x y, d (g * x) (g * y) = d x y) ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨hp, hmet, hbounds⟩ := aoki_rolewicz_core hρ
  let p : ℝ := Real.log 2 / Real.log (2 * κ)
  let d : G → G → ℝ := chainInf (fun x y ↦ ρ x y ^ p)
  have hd_inv : ∀ g x y, d (g * x) (g * y) = d x y :=
    chainInf_mulLeft (fun g x y ↦ by rw [hinv])
  have hb_pos : 0 < (4 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨d, 1, (4 : ℝ) ^ (1 / p), p, zero_lt_one, hb_pos, hp,
    Metric.IsCompatibleMetric.of_isQuasiMetric_hasBasis_qball hmet
      (hasBasis_qball_of_rpow_equiv hmet.nonneg zero_lt_one hb_pos hp hbounds hbasis),
    hd_inv, hbounds⟩

/-- Quantitative doubling inequality transferred along a power equivalence of distances. -/
theorem measure_qball_two_mul_le_of_rpow_equiv {X : Type*} [MeasurableSpace X]
    {ρ d : X → X → ℝ} {μ : Measure X} {C a b β : ℝ}
    (hμ : IsDoublingMeasure ρ μ C) (hd : ∀ x y, 0 ≤ d x y)
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (heq : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β))
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (qball d x (2 * r)) ≤
      ENNReal.ofReal (C * (max 1 ((b / a) * (2 : ℝ) ^ (1 / β))) ^ doublingOrder C) *
        μ (qball d x r) := by
  let t : ℝ := max 1 ((b / a) * (2 : ℝ) ^ (1 / β))
  have ht : 1 ≤ t := le_max_left _ _
  have hr₁ : 0 < a * r ^ (1 / β) := mul_pos ha (Real.rpow_pos_of_pos hr _)
  have hsub1 : qball d x (2 * r) ⊆ qball ρ x (t * (a * r ^ (1 / β))) := by
    refine (qball_subset_qball_mul_rpow hd hb hβ (fun u v ↦ (heq u v).2) x (2 * r)).trans
      (qball_mono ?_)
    have hmul : b * (2 * r) ^ (1 / β) = ((b / a) * (2 : ℝ) ^ (1 / β)) * (a * r ^ (1 / β)) := by
      rw [Real.mul_rpow zero_le_two hr.le]; field_simp [ha.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr₁.le
  calc μ (qball d x (2 * r))
    _ ≤ μ (qball ρ x (t * (a * r ^ (1 / β)))) := measure_mono hsub1
    _ ≤ ENNReal.ofReal (C * t ^ doublingOrder C) * μ (qball ρ x (a * r ^ (1 / β))) :=
      hμ.measure_qball_mul_le_of_one_le x hr₁ ht
    _ ≤ ENNReal.ofReal (C * t ^ doublingOrder C) * μ (qball d x r) :=
      mul_le_mul_right (measure_mono
        (qball_mul_rpow_subset_qball hd ha hβ (fun u v ↦ (heq u v).1) x hr)) _

/-- Transfer of `IsDoublingMeasure` along a power equivalence of distances. -/
theorem isDoublingMeasure_of_rpow_equiv {X : Type*} [MeasurableSpace X]
    {ρ d : X → X → ℝ} {μ : Measure X} {C a b β : ℝ}
    (hμ : IsDoublingMeasure ρ μ C) (hd : ∀ x y, 0 ≤ d x y)
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (heq : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β)) :
    IsDoublingMeasure d μ (C * (max 1 ((b / a) * (2 : ℝ) ^ (1 / β))) ^ doublingOrder C) := by
  have h1le : 1 ≤ C * (max 1 ((b / a) * (2 : ℝ) ^ (1 / β))) ^ doublingOrder C := by
    have hpow : 1 ≤ (max 1 ((b / a) * (2 : ℝ) ^ (1 / β))) ^ doublingOrder C :=
      Real.one_le_rpow (le_max_left _ _) (doublingOrder_nonneg hμ.one_le)
    nlinarith [hμ.one_le]
  refine ⟨h1le, fun x r hr ↦ ?_⟩
  have hr₁ : 0 < a * r ^ (1 / β) := mul_pos ha (Real.rpow_pos_of_pos hr _)
  have hr₂ : 0 < b * r ^ (1 / β) := mul_pos hb (Real.rpow_pos_of_pos hr _)
  refine ⟨lt_of_lt_of_le (hμ.measure_qball_pos x hr₁)
      (measure_mono (qball_mul_rpow_subset_qball hd ha hβ (fun u v ↦ (heq u v).1) x hr)),
    lt_of_le_of_lt (measure_mono
      (qball_subset_qball_mul_rpow hd hb hβ (fun u v ↦ (heq u v).2) x r))
      (hμ.measure_qball_lt_top x hr₂),
    measure_qball_two_mul_le_of_rpow_equiv hμ hd ha hb hβ heq x hr⟩

/-- Transfer of `IsHomogeneousSpace` along a power equivalence of quasi-metrics. -/
theorem isHomogeneousSpace_of_rpow_equiv {X : Type*} [MeasurableSpace X]
    {ρ d : X → X → ℝ} {μ : Measure X} {κ κ' C a b β : ℝ}
    (hhom : IsHomogeneousSpace ρ μ κ C) (hd : IsQuasiMetric d κ')
    (hmeas : ∀ x r, MeasurableSet (qball d x r))
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (heq : ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β)) :
    IsHomogeneousSpace d μ κ' (C * (max 1 ((b / a) * (2 : ℝ) ^ (1 / β))) ^ doublingOrder C) :=
  ⟨hd, isDoublingMeasure_of_rpow_equiv hhom.isDoublingMeasure hd.nonneg ha hb hβ heq, hmeas⟩

/-- Every quasi-metric doubling measure admits a power-equivalent metric for which it is doubling.
-/
theorem exists_rpow_equiv_isDoublingMeasure {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ} {μ : Measure X} {κ C : ℝ}
    (hρ : IsQuasiMetric ρ κ) (hμ : IsDoublingMeasure ρ μ C) :
    ∃ (d : X → X → ℝ) (a b β C' : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧
      IsQuasiMetric d 1 ∧ IsDoublingMeasure d μ C' ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨d, a, b, β, ha, hb, hβ, hd, heq⟩ := exists_rpow_equiv_metric_of_isQuasiMetric hρ
  exact ⟨d, a, b, β, _, ha, hb, hβ, hd,
    isDoublingMeasure_of_rpow_equiv hμ hd.nonneg ha hb hβ heq, heq⟩

/-- Every opens-measurable space of homogeneous type whose quasi-balls generate the topology admits
a power-equivalent compatible metric making `(X, d, μ)` a metric space of homogeneous type. -/
theorem exists_rpow_equiv_isHomogeneousSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ρ : X → X → ℝ} {μ : Measure X} {κ C : ℝ}
    (hhom : IsHomogeneousSpace ρ μ κ C)
    (hbasis : ∀ x : X, (𝓝 x).HasBasis (0 < ·) (qball ρ x)) :
    ∃ (d : X → X → ℝ) (a b β C' : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧
      Metric.IsCompatibleMetric d ∧ IsHomogeneousSpace d μ 1 C' ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨d, a, b, β, ha, hb, hβ, hd_compat, heq⟩ :=
    exists_rpow_equiv_isCompatibleMetric_of_isQuasiMetric hhom.isQuasiMetric hbasis
  exact ⟨d, a, b, β, _, ha, hb, hβ, hd_compat,
    isHomogeneousSpace_of_rpow_equiv hhom hd_compat.isQuasiMetric
      (fun x r ↦ (hd_compat.isOpen_qball x r).measurableSet) ha hb hβ heq, heq⟩

/-- Left-invariant group version of `exists_rpow_equiv_isHomogeneousSpace`. -/
@[to_additive
/-- Left-invariant additive-group version of `exists_rpow_equiv_isHomogeneousSpace`. -/]
theorem exists_rpow_equiv_mulLeft_isHomogeneousSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {ρ : G → G → ℝ} {μ : Measure G} {κ C : ℝ}
    (hhom : IsHomogeneousSpace ρ μ κ C) (hinv : ∀ g x y, ρ (g * x) (g * y) = ρ x y)
    (hbasis : ∀ x : G, (𝓝 x).HasBasis (0 < ·) (qball ρ x)) :
    ∃ (d : G → G → ℝ) (a b β C' : ℝ), 0 < a ∧ 0 < b ∧ 0 < β ∧
      Metric.IsCompatibleMetric d ∧ (∀ g x y, d (g * x) (g * y) = d x y) ∧
      IsHomogeneousSpace d μ 1 C' ∧
      ∀ x y, a * d x y ^ (1 / β) ≤ ρ x y ∧ ρ x y ≤ b * d x y ^ (1 / β) := by
  obtain ⟨d, a, b, β, ha, hb, hβ, hd_compat, hd_inv, heq⟩ :=
    exists_rpow_equiv_mulLeft_isCompatibleMetric_of_isQuasiMetric hhom.isQuasiMetric hinv hbasis
  exact ⟨d, a, b, β, _, ha, hb, hβ, hd_compat, hd_inv,
    isHomogeneousSpace_of_rpow_equiv hhom hd_compat.isQuasiMetric
      (fun x r ↦ (hd_compat.isOpen_qball x r).measurableSet) ha hb hβ heq, heq⟩

/-- Transfer of `IsDoublingMeasure` between bi-Lipschitz equivalent distances on the same space. -/
theorem isDoublingMeasure_of_biLipschitz {X : Type*} [MeasurableSpace X]
    {ρ d : X → X → ℝ} {μ : Measure X} {C a b : ℝ}
    (hμ : IsDoublingMeasure ρ μ C) (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < a) (hb : 0 < b)
    (heq : ∀ x y, a * d x y ≤ ρ x y ∧ ρ x y ≤ b * d x y) :
    IsDoublingMeasure d μ (C * (max 1 ((b / a) * 2)) ^ doublingOrder C) := by
  simpa using isDoublingMeasure_of_rpow_equiv (β := 1) hμ hd ha hb zero_lt_one (by simpa using heq)

/-- Transfer of `IsHomogeneousSpace` between bi-Lipschitz equivalent quasi-metrics on `X`. -/
theorem isHomogeneousSpace_of_biLipschitz {X : Type*} [MeasurableSpace X]
    {ρ d : X → X → ℝ} {μ : Measure X} {κ κ' C a b : ℝ}
    (hhom : IsHomogeneousSpace ρ μ κ C) (hd : IsQuasiMetric d κ')
    (hmeas : ∀ x r, MeasurableSet (qball d x r)) (ha : 0 < a) (hb : 0 < b)
    (heq : ∀ x y, a * d x y ≤ ρ x y ∧ ρ x y ≤ b * d x y) :
    IsHomogeneousSpace d μ κ' (C * (max 1 ((b / a) * 2)) ^ doublingOrder C) :=
  ⟨hd, isDoublingMeasure_of_biLipschitz hhom.isDoublingMeasure hd.nonneg ha hb heq, hmeas⟩

/-- Pushforward transfer of `IsDoublingMeasure` along a bi-Lipschitz measurable equivalence. -/
theorem isDoublingMeasure_map_of_biLipschitz {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {μ : Measure X} {C L₁ L₂ : ℝ} {e : X ≃ᵐ Y}
    (hμ : IsDoublingMeasure ρX μ C) (hρY : ∀ y₁ y₂, 0 ≤ ρY y₁ y₂)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : IsDistLipschitzWith ρX ρY L₁ e) (hg : IsDistLipschitzWith ρY ρX L₂ e.symm) :
    IsDoublingMeasure ρY (μ.map e) (C * (max 1 ((L₁ * L₂) * 2)) ^ doublingOrder C) := by
  let d : X → X → ℝ := fun x₁ x₂ ↦ ρY (e x₁) (e x₂)
  have hbi : ∀ x₁ x₂, (1 / L₁) * d x₁ x₂ ≤ ρX x₁ x₂ ∧ ρX x₁ x₂ ≤ L₂ * d x₁ x₂ := fun x₁ x₂ ↦
    ⟨by rw [one_div_mul_eq_div, div_le_iff₀ hL₁, mul_comm]; exact hf.dist_le_mul x₁ x₂,
      by simpa [d] using hg.dist_le_mul (e x₁) (e x₂)⟩
  have hd_doub := isDoublingMeasure_of_biLipschitz hμ (fun x₁ x₂ ↦ hρY (e x₁) (e x₂))
    (one_div_pos.mpr hL₁) hL₂ hbi
  have hconst : L₂ / (1 / L₁) * 2 = L₁ * L₂ * 2 := by field_simp [hL₁.ne']
  rw [hconst] at hd_doub
  refine ⟨hd_doub.one_le, fun y r hr ↦ ?_⟩
  have hpre : ∀ s : ℝ, e ⁻¹' qball ρY y s = qball d (e.symm y) s := fun s ↦ by ext x; simp [d]
  rw [e.map_apply, e.map_apply, hpre r, hpre (2 * r)]
  exact ⟨hd_doub.measure_qball_pos (e.symm y) hr, hd_doub.measure_qball_lt_top (e.symm y) hr,
    hd_doub.measure_qball_two_mul_le (e.symm y) hr⟩

/-- Pushforward transfer of `IsHomogeneousSpace` along a bi-Lipschitz measurable equivalence. -/
theorem isHomogeneousSpace_map_of_biLipschitz {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {μ : Measure X} {κ κ' C L₁ L₂ : ℝ} {e : X ≃ᵐ Y}
    (hhom : IsHomogeneousSpace ρX μ κ C) (hρY : IsQuasiMetric ρY κ')
    (hmeas : ∀ y r, MeasurableSet (qball ρY y r))
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : IsDistLipschitzWith ρX ρY L₁ e) (hg : IsDistLipschitzWith ρY ρX L₂ e.symm) :
    IsHomogeneousSpace ρY (μ.map e) κ' (C * (max 1 ((L₁ * L₂) * 2)) ^ doublingOrder C) :=
  ⟨hρY, isDoublingMeasure_map_of_biLipschitz hhom.isDoublingMeasure hρY.nonneg hL₁ hL₂ hf hg, hmeas⟩

end AokiRolewicz

/-! ### 4. Nontrivial Positive and Negative Witnesses (`ex:mm-quasi-metric-witnesses`) -/

section Witnesses

/-- One-dimensional Lebesgue measure on `(ℝ, dist)` is quasi-metric doubling with constant `2`. -/
theorem isDoublingMeasure_real : IsDoublingMeasure (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 2 := by
  refine ⟨one_le_two, fun x _ hr ↦ ?_⟩
  rw [qball_dist_eq_ball, qball_dist_eq_ball, Real.volume_ball, Real.volume_ball]
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top, ?_⟩
  rw [← ENNReal.ofReal_mul zero_le_two]

/-- The minimal doubling constant of one-dimensional Lebesgue measure on `(ℝ, dist)` is `2`. -/
theorem minDoublingConst_real :
    minDoublingConst (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) = 2 := by
  refine le_antisymm (minDoublingConst_le isDoublingMeasure_real) ?_
  refine le_minDoublingConst ⟨2, isDoublingMeasure_real⟩ fun C hC ↦ ?_
  have hstep := hC.measure_qball_two_mul_le (0 : ℝ) zero_lt_one
  rw [qball_dist_eq_ball, qball_dist_eq_ball, Real.volume_ball, Real.volume_ball,
    ← ENNReal.ofReal_mul (zero_le_one.trans hC.one_le)] at hstep
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by nlinarith [hC.one_le])).mp hstep
  linarith

/-- `(ℝ, dist, volume)` is a Coifman–Weiss space of homogeneous type with parameters `(1, 2)`. -/
theorem isHomogeneousSpace_real :
    IsHomogeneousSpace (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 1 2 :=
  ⟨isQuasiMetric_dist, isDoublingMeasure_real,
    fun x r ↦ by rw [qball_dist_eq_ball]; exact measurableSet_ball⟩

/-- Obstruction to global doubling: on any nonempty space with infinite total measure, no bounded
distance admits a quasi-metric doubling measure. -/
theorem not_exists_isDoublingMeasure_of_bdd_of_measure_univ_eq_top {X : Type*} [Nonempty X]
    [MeasurableSpace X] {ρ : X → X → ℝ} {μ : Measure X}
    (hbdd : ∃ M : ℝ, ∀ x y : X, ρ x y ≤ M) (huniv : μ Set.univ = ⊤) :
    ¬ ∃ C : ℝ, IsDoublingMeasure ρ μ C := by
  rintro ⟨C, hC⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨M, hM⟩ := hbdd
  let r : ℝ := max M 0 + 1
  have hr : 0 < r := by positivity
  have hball_univ : qball ρ x₀ r = Set.univ := by
    ext y; simp only [mem_qball, Set.mem_univ, iff_true]; linarith [hM x₀ y, le_max_left M 0]
  have hlt := hC.measure_qball_lt_top x₀ hr
  rw [hball_univ, huniv] at hlt
  exact lt_irrefl ⊤ hlt

/-- The truncated Euclidean metric `min |x - y| 1` on `ℝ` is a genuine `1`-quasi-metric. -/
theorem isQuasiMetric_min_abs_sub_one : IsQuasiMetric (fun x y : ℝ ↦ min |x - y| 1) 1 := by
  refine ⟨le_rfl, fun x y ↦ le_min (abs_nonneg _) zero_le_one, fun x y ↦ ?_,
    fun x y ↦ by dsimp only; rw [abs_sub_comm], fun x y z ↦ ?_⟩
  · constructor
    · intro h; dsimp only at h
      have habs : |x - y| = 0 := by rcases min_cases |x - y| 1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · rintro rfl; simp
  · dsimp only; rw [one_mul]
    rcases le_or_gt |x - y| 1 with h1 | h1 <;> rcases le_or_gt |y - z| 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans (abs_sub_le x y z)
    · rw [min_eq_right h2.le]
      exact (min_le_right _ _).trans (by linarith [le_min (abs_nonneg (x - y)) zero_le_one])
    · rw [min_eq_right h1.le]
      exact (min_le_right _ _).trans (by linarith [le_min (abs_nonneg (y - z)) zero_le_one])
    · rw [min_eq_right h1.le, min_eq_right h2.le]; exact (min_le_right _ _).trans (by norm_num)

/-- Nontrivial negative witness: Lebesgue measure on `ℝ` is not doubling for `min |x - y| 1`. -/
theorem not_exists_isDoublingMeasure_min_abs_sub_one_real :
    ¬ ∃ C : ℝ, IsDoublingMeasure (fun x y : ℝ ↦ min |x - y| 1) (volume : Measure ℝ) C :=
  not_exists_isDoublingMeasure_of_bdd_of_measure_univ_eq_top
    ⟨1, fun _ _ ↦ min_le_right _ _⟩ Real.volume_univ

/-- Nontrivial negative witness: `(ℝ, min |x - y| 1, volume)` is not a homogeneous space. -/
theorem not_exists_isHomogeneousSpace_min_abs_sub_one_real :
    ¬ ∃ κ C : ℝ, IsHomogeneousSpace (fun x y : ℝ ↦ min |x - y| 1) (volume : Measure ℝ) κ C := by
  rintro ⟨_, C, h⟩
  exact not_exists_isDoublingMeasure_min_abs_sub_one_real ⟨C, h.isDoublingMeasure⟩

/-- Nontrivial negative witness: the zero function on `ℝ` is not a `κ`-quasi-metric. -/
theorem not_isQuasiMetric_zero_real (κ : ℝ) : ¬ IsQuasiMetric (fun _ _ : ℝ ↦ (0 : ℝ)) κ :=
  fun h ↦ zero_ne_one (h.eq_zero_iff.mp rfl)

/-- Nontrivial negative witness: the zero function on `ℝ` is not a compatible metric on `ℝ`. -/
theorem not_isCompatibleMetric_zero_real :
    ¬ Metric.IsCompatibleMetric (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ not_isQuasiMetric_zero_real 1 h.isQuasiMetric

/-- Nontrivial negative witness: `x ↦ x ^ 2` on `(ℝ, dist)` is not globally distance-Lipschitz. -/
theorem not_exists_isDistLipschitzWith_sq_real :
    ¬ ∃ L : ℝ, IsDistLipschitzWith (dist : ℝ → ℝ → ℝ) (dist : ℝ → ℝ → ℝ) L (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨L, hL⟩
  have h := hL.dist_le_mul (max L 0 + 1) 0
  simp only [Real.dist_eq, sub_zero, zero_pow two_ne_zero] at h
  rw [abs_of_pos (by positivity : 0 < (max L 0 + 1) ^ 2),
    abs_of_pos (by positivity : 0 < max L 0 + 1)] at h
  nlinarith [le_max_left L 0, le_max_right L 0]

end Witnesses

end MeasureTheory.QuasiMetric

end
