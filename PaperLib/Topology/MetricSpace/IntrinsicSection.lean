module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Intrinsically Lipschitz Sections of Open Quotient Maps

This module develops the metric-topological theory of fiber sections of open quotient maps and
intrinsically Lipschitz sections on pseudometric and metric spaces.

Given a surjective map $\pi : X \to Y$ and a right-inverse section $\varphi : Y \to X$
($\pi(\varphi(y)) = y$ for all $y \in Y$), $\varphi$ is *intrinsically $L$-Lipschitz* ($L \ge 1$) if
for all $y_1, y_2 \in Y$,
$$
  d_X\bigl(\varphi(y_1), \varphi(y_2)\bigr) \le L\, d_X\bigl(\varphi(y_1), \pi^{-1}(\{y_2\})\bigr).
$$
Remarkably, no metric is needed on the base space $Y$: when $\pi$ is an open quotient map
(`_root_.IsOpenQuotientMap`), intrinsic Lipschitzness already implies continuity of $\varphi$, and
fiberwise distance convergence $\mathrm{infDist}(\varphi(y), \pi^{-1}(\{seq(n)\})) \to 0$ captures
convergence in $Y$ even for general topological quotient targets. We further introduce the global
intrinsic Lipschitz constant `PaperLib.Metric.intrinsicLipschitzConst`, the pointwise intrinsic
slope `PaperLib.Metric.intrinsicSlope`, and the asymptotic intrinsic slope
`PaperLib.Metric.asymptoticIntrinsicSlope`, establish the slope-to-constant hierarchy and
characterization via closed fibers, and construct concrete Euclidean witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Metric.IsOpenQuotientMap.preimage_nonempty`,
  `PaperLib.Metric.IsOpenQuotientMap.isClosed_preimage_singleton`:
  fiber nonemptiness and closedness (over $T_1$ targets) for open quotient maps.
- `PaperLib.Metric.IsFiberSection`, `PaperLib.Metric.isFiberSection_def`,
  `PaperLib.Metric.isFiberSection_iff`, `PaperLib.Metric.IsFiberSection.apply`,
  `PaperLib.Metric.IsFiberSection.injective`, `PaperLib.Metric.IsFiberSection.mem_preimage`,
  `PaperLib.Metric.IsFiberSection.surjective`,
  `PaperLib.Metric.IsFiberSection.infDist_preimage_self`,
  `PaperLib.Metric.IsFiberSection.infEdist_preimage_self`,
  `PaperLib.Metric.IsFiberSection.infDist_preimage_le_dist`,
  `PaperLib.Metric.IsFiberSection.infEdist_preimage_le_edist`: right-inverse fiber sections and
  their basic fiber-distance bounds.
- `PaperLib.Metric.IsFiberSection.infDist_preimage_sub_le_dist`,
  `PaperLib.Metric.IsFiberSection.abs_infDist_preimage_sub_le_dist`,
  `PaperLib.Metric.IsFiberSection.continuous_infDist_preimage`: triangle inequalities and
  continuity of fiber distances along a continuous section.
- `PaperLib.Metric.IsOpenQuotientMap.tendsto_infDist_preimage_zero`,
  `PaperLib.Metric.IsFiberSection.tendsto_of_tendsto_infDist_preimage`,
  `PaperLib.Metric.IsOpenQuotientMap.mem_preimage_of_tendsto_subseq`: fiber convergence and upper
  Kuratowski limit theorems for open quotient maps and continuous projections.
- `PaperLib.Metric.IsIntrinsicallyLipschitzWith`,
  `PaperLib.Metric.isIntrinsicallyLipschitzWith_def`,
  `PaperLib.Metric.isIntrinsicallyLipschitzWith_iff`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.isFiberSection`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.one_le`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.pos`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.dist_le`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.edist_le`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.mono`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.continuous_of_isOpenQuotientMap`: intrinsically
  $L$-Lipschitz sections and automatic continuity over open quotient maps.
- `PaperLib.Metric.intrinsicLipschitzConst`, `PaperLib.Metric.intrinsicLipschitzConst_def`,
  `PaperLib.Metric.intrinsicSlope`, `PaperLib.Metric.intrinsicSlope_def`,
  `PaperLib.Metric.asymptoticIntrinsicSlope`, `PaperLib.Metric.asymptoticIntrinsicSlope_def`,
  `PaperLib.Metric.intrinsicSlope_eq_zero_of_not_accPt`,
  `PaperLib.Metric.asymptoticIntrinsicSlope_eq_zero_of_not_accPt`,
  `PaperLib.Metric.one_le_intrinsicSlope_of_accPt`,
  `PaperLib.Metric.intrinsicSlope_le_asymptoticIntrinsicSlope`,
  `PaperLib.Metric.asymptoticIntrinsicSlope_le_intrinsicLipschitzConst`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.intrinsicLipschitzConst_le`,
  `PaperLib.Metric.isIntrinsicallyLipschitzWith_of_intrinsicLipschitzConst_le`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.intrinsicSlope_le`,
  `PaperLib.Metric.IsIntrinsicallyLipschitzWith.asymptoticIntrinsicSlope_le`: intrinsic Lipschitz
  constant, pointwise and asymptotic slopes, isolated-point vanishing, unit lower bound at
  accumulation points, and equivalence with `PaperLib.Metric.IsIntrinsicallyLipschitzWith`.
- `PaperLib.Metric.sinIccQuotient`, `PaperLib.Metric.isOpenQuotientMap_sinIccQuotient`,
  `PaperLib.Metric.arcsinIccSection`, `PaperLib.Metric.isFiberSection_arcsinIccSection`,
  `PaperLib.Metric.continuous_arcsinIccSection`,
  `PaperLib.Metric.isIntrinsicallyLipschitzWith_arcsinIccSection`,
  `PaperLib.Metric.intrinsicLipschitzConst_arcsinIccSection`,
  `PaperLib.Metric.intrinsicSlope_arcsinIccSection_zero`,
  `PaperLib.Metric.cuspIccSection`, `PaperLib.Metric.isFiberSection_cuspIccSection`,
  `PaperLib.Metric.continuous_cuspIccSection`, `PaperLib.Metric.isBounded_range_cuspIccSection`,
  `PaperLib.Metric.intrinsicSlope_cuspIccSection_zero`,
  `PaperLib.Metric.not_exists_isIntrinsicallyLipschitzWith_cuspIccSection`,
  `PaperLib.Metric.divergentQuotient`, `PaperLib.Metric.divergentSection`,
  `PaperLib.Metric.isOpenQuotientMap_divergentQuotient`,
  `PaperLib.Metric.isFiberSection_divergentSection`,
  `PaperLib.Metric.continuous_divergentSection`,
  `PaperLib.Metric.exists_dist_lt_infDist_sub_infDist_divergentSection`: nontrivial Euclidean
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Metric

/-! ### Open Quotient Map Helpers and Fiber Sections -/

section OpenQuotientAndSection

/-- Every singleton fiber of an open quotient map is nonempty. -/
theorem IsOpenQuotientMap.preimage_nonempty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {π : X → Y} (hπ : _root_.IsOpenQuotientMap π) (y : Y) :
    (π ⁻¹' {y}).Nonempty :=
  let ⟨x, hx⟩ := hπ.surjective y
  ⟨x, hx⟩

/-- Every singleton fiber of a continuous map (in particular, an open quotient map) into a `T1`
space is closed. -/
theorem IsOpenQuotientMap.isClosed_preimage_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {π : X → Y} (hπ : _root_.IsOpenQuotientMap π) (y : Y) :
    IsClosed (π ⁻¹' {y}) :=
  isClosed_singleton.preimage hπ.continuous

/-- A map `φ : Y → X` is a *fiber section* of `π : X → Y` if `π (φ y) = y` for all `y : Y`. -/
@[expose] def IsFiberSection {X Y : Type*} (π : X → Y) (φ : Y → X) : Prop :=
  ∀ y : Y, π (φ y) = y

/-- Definitional unfolding of `PaperLib.Metric.IsFiberSection`. -/
theorem isFiberSection_def {X Y : Type*} (π : X → Y) (φ : Y → X) :
    IsFiberSection π φ = ∀ y : Y, π (φ y) = y :=
  rfl

/-- Characterization of `PaperLib.Metric.IsFiberSection`. -/
@[grind =]
theorem isFiberSection_iff {X Y : Type*} {π : X → Y} {φ : Y → X} :
    IsFiberSection π φ ↔ ∀ y : Y, π (φ y) = y :=
  Iff.rfl

/-- Pointwise evaluation of a fiber section: `π (φ y) = y`. -/
theorem IsFiberSection.apply {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsFiberSection π φ) (y : Y) : π (φ y) = y :=
  hφ y

/-- Every fiber section is injective. -/
theorem IsFiberSection.injective {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsFiberSection π φ) : Function.Injective φ :=
  Function.LeftInverse.injective hφ

/-- Each point `φ y` lies in the fiber `π ⁻¹' {y}`. -/
theorem IsFiberSection.mem_preimage {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsFiberSection π φ) (y : Y) : φ y ∈ π ⁻¹' {y} :=
  hφ y

/-- The projection `π` admitting a fiber section is surjective. -/
theorem IsFiberSection.surjective {X Y : Type*} {π : X → Y} {φ : Y → X}
    (hφ : IsFiberSection π φ) : Function.Surjective π :=
  fun y ↦ ⟨φ y, hφ y⟩

/-- The distance from `φ y` to its own fiber `π ⁻¹' {y}` is zero. -/
theorem IsFiberSection.infDist_preimage_self {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : IsFiberSection π φ) (y : Y) :
    Metric.infDist (φ y) (π ⁻¹' {y}) = 0 :=
  Metric.infDist_zero_of_mem (hφ.mem_preimage y)

/-- The extended distance from `φ y` to its own fiber `π ⁻¹' {y}` is zero. -/
theorem IsFiberSection.infEdist_preimage_self {X Y : Type*} [PseudoEMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : IsFiberSection π φ) (y : Y) :
    Metric.infEDist (φ y) (π ⁻¹' {y}) = 0 :=
  Metric.infEDist_zero_of_mem (hφ.mem_preimage y)

/-- The distance from any point `x : X` to the fiber `π ⁻¹' {y}` is at most `dist x (φ y)`. -/
theorem IsFiberSection.infDist_preimage_le_dist {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : IsFiberSection π φ) (x : X) (y : Y) :
    Metric.infDist x (π ⁻¹' {y}) ≤ dist x (φ y) :=
  Metric.infDist_le_dist_of_mem (hφ.mem_preimage y)

/-- The extended distance from any point `x : X` to `π ⁻¹' {y}` is at most `edist x (φ y)`. -/
theorem IsFiberSection.infEdist_preimage_le_edist {X Y : Type*} [PseudoEMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : IsFiberSection π φ) (x : X) (y : Y) :
    Metric.infEDist x (π ⁻¹' {y}) ≤ edist x (φ y) :=
  Metric.infEDist_le_edist_of_mem (hφ.mem_preimage y)

end OpenQuotientAndSection

/-! ### Fiber-Distance Triangle Inequalities and Continuity -/

section FiberDistance

/-- Fiber-distance difference bound along a section:
`Metric.infDist (φ y) (π ⁻¹' {x}) - Metric.infDist (φ z) (π ⁻¹' {x}) ≤ dist (φ y) (φ z)`. -/
theorem IsFiberSection.infDist_preimage_sub_le_dist {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : IsFiberSection π φ) (x y z : Y) :
    Metric.infDist (φ y) (π ⁻¹' {x}) - Metric.infDist (φ z) (π ⁻¹' {x}) ≤ dist (φ y) (φ z) := by
  have hle : Metric.infEDist (φ y) (π ⁻¹' {x}) ≤
      edist (φ y) (φ z) + Metric.infEDist (φ z) (π ⁻¹' {x}) :=
    Metric.infEDist_le_edist_add_infEDist
  have hne : Metric.infEDist (φ z) (π ⁻¹' {x}) ≠ ⊤ :=
    Metric.infEDist_ne_top ⟨φ x, hφ.mem_preimage x⟩
  have hr : Metric.infDist (φ y) (π ⁻¹' {x}) ≤
      dist (φ y) (φ z) + Metric.infDist (φ z) (π ⁻¹' {x}) := by
    simpa only [Metric.infDist, dist_edist] using
      ENNReal.toReal_le_add hle (edist_ne_top _ _) hne
  linarith

/-- Symmetric absolute-difference Lipschitz bound for fiber distances along a section. -/
theorem IsFiberSection.abs_infDist_preimage_sub_le_dist {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {φ : Y → X} (hφ : IsFiberSection π φ) (x y z : Y) :
    |Metric.infDist (φ y) (π ⁻¹' {x}) - Metric.infDist (φ z) (π ⁻¹' {x})| ≤ dist (φ y) (φ z) := by
  rw [abs_sub_le_iff]
  refine ⟨hφ.infDist_preimage_sub_le_dist x y z, ?_⟩
  rw [dist_comm]
  exact hφ.infDist_preimage_sub_le_dist x z y

/-- For a continuous fiber section `φ`, the distance `y ↦ Metric.infDist (φ y) (π ⁻¹' {x})` to any
fixed fiber `π ⁻¹' {x}` is continuous. -/
theorem IsFiberSection.continuous_infDist_preimage {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} (hφ : IsFiberSection π φ)
    (hφ_cont : Continuous φ) (x : Y) :
    Continuous fun y ↦ Metric.infDist (φ y) (π ⁻¹' {x}) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hφ_cont.continuousAt ε hε] with z hz
  rw [Real.dist_eq]
  exact (hφ.abs_infDist_preimage_sub_le_dist x z y).trans_lt hz

end FiberDistance

/-! ### Fiber Convergence and Upper Kuratowski Limits -/

section FiberConvergence

/-- For an open quotient map `π : X → Y` from a pseudometric space, if `seq` converges to `y` along
a filter `F` and `p ∈ π ⁻¹' {y}`, then `Metric.infDist p (π ⁻¹' {seq n})` converges to `0` along
`F`. -/
theorem IsOpenQuotientMap.tendsto_infDist_preimage_zero {X Y ι : Type*}
    [PseudoMetricSpace X] [TopologicalSpace Y] {π : X → Y} (hπ : _root_.IsOpenQuotientMap π)
    {seq : ι → Y} {F : Filter ι} {y : Y} (hseq : Tendsto seq F (𝓝 y)) {p : X}
    (hp : p ∈ π ⁻¹' {y}) :
    Tendsto (fun n ↦ Metric.infDist p (π ⁻¹' {seq n})) F (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hV_open : IsOpen (π '' Metric.ball p ε) := hπ.isOpenMap _ Metric.isOpen_ball
  have hy_mem : y ∈ π '' Metric.ball p ε :=
    ⟨p, Metric.mem_ball_self hε, hp⟩
  filter_upwards [hseq (hV_open.mem_nhds hy_mem)] with n hn
  obtain ⟨q, hq_ball, hq_eq⟩ := hn
  have hq_mem : q ∈ π ⁻¹' {seq n} := hq_eq
  have hdist_lt : Metric.infDist p (π ⁻¹' {seq n}) < ε := by
    refine (Metric.infDist_le_dist_of_mem hq_mem).trans_lt ?_
    rwa [Metric.mem_ball, dist_comm] at hq_ball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hdist_lt

/-- Conversely, for a continuous map `π` with a fiber section `φ`, if
`Metric.infDist (φ y) (π ⁻¹' {seq n})` tends to `0` along `F`, then `seq` converges to `y` along
`F`. -/
theorem IsFiberSection.tendsto_of_tendsto_infDist_preimage {X Y ι : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} (hφ : IsFiberSection π φ)
    (hπ : Continuous π) {seq : ι → Y} {F : Filter ι} {y : Y}
    (hdist : Tendsto (fun n ↦ Metric.infDist (φ y) (π ⁻¹' {seq n})) F (𝓝 0)) :
    Tendsto seq F (𝓝 y) := by
  refine _root_.tendsto_nhds.mpr fun V hV_open hyV ↦ ?_
  have hy_pre : φ y ∈ π ⁻¹' V := by simpa [hφ.apply y] using hyV
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.isOpen_iff.mp (hV_open.preimage hπ) (φ y) hy_pre
  have hev : ∀ᶠ n in F, Metric.infDist (φ y) (π ⁻¹' {seq n}) < ε := by
    filter_upwards [Metric.tendsto_nhds.mp hdist ε hε_pos] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hn
    exact hn
  filter_upwards [hev] with n hn
  obtain ⟨x, hx_mem, hx_dist⟩ :=
    (Metric.infDist_lt_iff ⟨φ (seq n), hφ.mem_preimage (seq n)⟩).mp hn
  have hx_ball : x ∈ Metric.ball (φ y) ε := by
    rw [Metric.mem_ball, dist_comm]
    exact hx_dist
  have hx_V : π x ∈ V := hε_sub hx_ball
  change seq n ∈ V
  rwa [← mem_singleton_iff.mp hx_mem]

/-- Upper Kuratowski limit for fibers of a continuous map into a Hausdorff space: if `seq` tends
to `y` along `F`, `a n ∈ π ⁻¹' {seq n}`, and a sub-indexed family `a ∘ σ` tends to `p` along a
nontrivial filter `G` mapping to `F`, then `p ∈ π ⁻¹' {y}`. -/
theorem IsOpenQuotientMap.mem_preimage_of_tendsto_subseq {X Y ι κ : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπ : Continuous π)
    {seq : ι → Y} {F : Filter ι} {y : Y} (hseq : Tendsto seq F (𝓝 y)) {a : ι → X}
    (ha : ∀ n, a n ∈ π ⁻¹' {seq n}) {σ : κ → ι} {G : Filter κ} [G.NeBot]
    (hσ : Tendsto σ G F) {p : X} (hp : Tendsto (a ∘ σ) G (𝓝 p)) :
    p ∈ π ⁻¹' {y} := by
  have h1 : Tendsto (fun k ↦ π (a (σ k))) G (𝓝 (π p)) :=
    (hπ.continuousAt.tendsto).comp hp
  have h2 : Tendsto (fun k ↦ π (a (σ k))) G (𝓝 y) := by
    have heq : (fun k ↦ π (a (σ k))) = seq ∘ σ := by
      ext k
      exact ha (σ k)
    rw [heq]
    exact hseq.comp hσ
  exact tendsto_nhds_unique h1 h2

end FiberConvergence

/-! ### Intrinsically Lipschitz Sections and Slopes -/

section IntrinsicallyLipschitz

/-- A map `φ : Y → X` is an *intrinsically `L`-Lipschitz section* of `π : X → Y` (`L : ℝ≥0`) if
`φ` is a fiber section of `π`, `1 ≤ L`, and `dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂})`
for all `y₁, y₂ : Y`. -/
@[expose] def IsIntrinsicallyLipschitzWith {X Y : Type*} [PseudoMetricSpace X] (π : X → Y) (L : ℝ≥0)
    (φ : Y → X) : Prop :=
  IsFiberSection π φ ∧ 1 ≤ L ∧
    ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ (L : ℝ) * Metric.infDist (φ y₁) (π ⁻¹' {y₂})

/-- Definitional unfolding of `PaperLib.Metric.IsIntrinsicallyLipschitzWith`. -/
theorem isIntrinsicallyLipschitzWith_def {X Y : Type*} [PseudoMetricSpace X] (π : X → Y)
    (L : ℝ≥0) (φ : Y → X) :
    IsIntrinsicallyLipschitzWith π L φ =
      (IsFiberSection π φ ∧ 1 ≤ L ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ (L : ℝ) * Metric.infDist (φ y₁) (π ⁻¹' {y₂})) :=
  rfl

/-- Characterization of `PaperLib.Metric.IsIntrinsicallyLipschitzWith`. -/
@[grind =]
theorem isIntrinsicallyLipschitzWith_iff {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {L : ℝ≥0} {φ : Y → X} :
    IsIntrinsicallyLipschitzWith π L φ ↔
      IsFiberSection π φ ∧ 1 ≤ L ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ (L : ℝ) * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) :=
  Iff.rfl

section IntrinsicallyLipschitzAPI

variable {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {L L' : ℝ≥0} {φ : Y → X}

/-- Extracts `IsFiberSection π φ` from `IsIntrinsicallyLipschitzWith π L φ`. -/
theorem IsIntrinsicallyLipschitzWith.isFiberSection (hφ : IsIntrinsicallyLipschitzWith π L φ) :
    IsFiberSection π φ :=
  hφ.1

/-- Extracts `1 ≤ L` from `IsIntrinsicallyLipschitzWith π L φ`. -/
theorem IsIntrinsicallyLipschitzWith.one_le (hφ : IsIntrinsicallyLipschitzWith π L φ) : 1 ≤ L :=
  hφ.2.1

/-- Positivity of the intrinsic Lipschitz constant `L`. -/
theorem IsIntrinsicallyLipschitzWith.pos (hφ : IsIntrinsicallyLipschitzWith π L φ) : 0 < L :=
  zero_lt_one.trans_le hφ.one_le

/-- Extracts the pointwise fiber-distance bound for `IsIntrinsicallyLipschitzWith π L φ`. -/
theorem IsIntrinsicallyLipschitzWith.dist_le (hφ : IsIntrinsicallyLipschitzWith π L φ)
    (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤ (L : ℝ) * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) :=
  hφ.2.2 y₁ y₂

/-- Extended-distance form of the intrinsic Lipschitz inequality. -/
theorem IsIntrinsicallyLipschitzWith.edist_le (hφ : IsIntrinsicallyLipschitzWith π L φ)
    (y₁ y₂ : Y) :
    edist (φ y₁) (φ y₂) ≤ (L : ℝ≥0∞) * Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) := by
  have hne : Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) ≠ ⊤ :=
    Metric.infEDist_ne_top ⟨φ y₂, hφ.isFiberSection.mem_preimage y₂⟩
  have hr := hφ.dist_le y₁ y₂
  rw [dist_edist, Metric.infDist, ← ENNReal.coe_toReal (r := L),
    ← ENNReal.toReal_mul] at hr
  exact (ENNReal.toReal_le_toReal (edist_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hne)).mp hr

/-- Constant monotonicity of `PaperLib.Metric.IsIntrinsicallyLipschitzWith`. -/
theorem IsIntrinsicallyLipschitzWith.mono (hφ : IsIntrinsicallyLipschitzWith π L φ)
    (hL : L ≤ L') : IsIntrinsicallyLipschitzWith π L' φ := by
  refine ⟨hφ.isFiberSection, hφ.one_le.trans hL, fun y₁ y₂ ↦ ?_⟩
  exact (hφ.dist_le y₁ y₂).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hL) Metric.infDist_nonneg)

end IntrinsicallyLipschitzAPI

/-- Every intrinsically `L`-Lipschitz section of an open quotient map `π : X → Y` is continuous
(without requiring any metric structure on `Y`). -/
protected theorem IsIntrinsicallyLipschitzWith.continuous_of_isOpenQuotientMap
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] {π : X → Y} {L : ℝ≥0} {φ : Y → X}
    (hφ : IsIntrinsicallyLipschitzWith π L φ) (hπ : _root_.IsOpenQuotientMap π) :
    Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hφ.pos
  let δ : ℝ := ε / (L : ℝ)
  have hδ_pos : 0 < δ := div_pos hε hL_pos
  have hV_open : IsOpen (π '' Metric.ball (φ y₀) δ) := hπ.isOpenMap _ Metric.isOpen_ball
  have hy₀_mem : y₀ ∈ π '' Metric.ball (φ y₀) δ :=
    ⟨φ y₀, Metric.mem_ball_self hδ_pos, hφ.isFiberSection.apply y₀⟩
  filter_upwards [hV_open.mem_nhds hy₀_mem] with y hy
  obtain ⟨x, hx_ball, hx_eq⟩ := hy
  have hx_mem : x ∈ π ⁻¹' {y} := hx_eq
  have hinf_lt : Metric.infDist (φ y₀) (π ⁻¹' {y}) < δ := by
    refine (Metric.infDist_le_dist_of_mem hx_mem).trans_lt ?_
    rwa [Metric.mem_ball, dist_comm] at hx_ball
  rw [dist_comm]
  calc
    dist (φ y₀) (φ y) ≤ (L : ℝ) * Metric.infDist (φ y₀) (π ⁻¹' {y}) := hφ.dist_le y₀ y
    _ < (L : ℝ) * δ := mul_lt_mul_of_pos_left hinf_lt hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Optimal extended intrinsic Lipschitz constant of `φ : Y → X` relative to `π : X → Y`. -/
@[expose] noncomputable def intrinsicLipschitzConst {X Y : Type*} [PseudoEMetricSpace X]
    (π : X → Y) (φ : Y → X) : ℝ≥0∞ :=
  ⨆ (y₁ : Y) (y₂ : Y) (_ : y₁ ≠ y₂), edist (φ y₁) (φ y₂) / Metric.infEDist (φ y₁) (π ⁻¹' {y₂})

/-- Definitional unfolding of `PaperLib.Metric.intrinsicLipschitzConst`. -/
theorem intrinsicLipschitzConst_def {X Y : Type*} [PseudoEMetricSpace X] (π : X → Y)
    (φ : Y → X) :
    intrinsicLipschitzConst π φ =
      ⨆ (y₁ : Y) (y₂ : Y) (_ : y₁ ≠ y₂),
        edist (φ y₁) (φ y₂) / Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) :=
  rfl

/-- Pointwise intrinsic slope of `φ : Y → X` relative to `π : X → Y` at `z : Y`. -/
@[expose] noncomputable def intrinsicSlope {X Y : Type*} [PseudoEMetricSpace X] [TopologicalSpace Y]
    (π : X → Y) (φ : Y → X) (z : Y) : ℝ≥0∞ :=
  Filter.limsup (fun y ↦ edist (φ y) (φ z) / Metric.infEDist (φ y) (π ⁻¹' {z})) (𝓝[≠] z)

/-- Definitional unfolding of `PaperLib.Metric.intrinsicSlope`. -/
theorem intrinsicSlope_def {X Y : Type*} [PseudoEMetricSpace X] [TopologicalSpace Y]
    (π : X → Y) (φ : Y → X) (z : Y) :
    intrinsicSlope π φ z =
      Filter.limsup (fun y ↦ edist (φ y) (φ z) / Metric.infEDist (φ y) (π ⁻¹' {z})) (𝓝[≠] z) :=
  rfl

/-- Asymptotic intrinsic slope of `φ : Y → X` relative to `π : X → Y` at `z : Y`. -/
@[expose] noncomputable def asymptoticIntrinsicSlope {X Y : Type*} [PseudoEMetricSpace X]
    [TopologicalSpace Y] (π : X → Y) (φ : Y → X) (z : Y) : ℝ≥0∞ :=
  Filter.limsup
    (fun p : Y × Y ↦ edist (φ p.1) (φ p.2) / Metric.infEDist (φ p.1) (π ⁻¹' {p.2}))
    ((𝓝 z ×ˢ 𝓝 z) ⊓ Filter.principal {p : Y × Y | p.1 ≠ p.2})

/-- Definitional unfolding of `PaperLib.Metric.asymptoticIntrinsicSlope`. -/
theorem asymptoticIntrinsicSlope_def {X Y : Type*} [PseudoEMetricSpace X] [TopologicalSpace Y]
    (π : X → Y) (φ : Y → X) (z : Y) :
    asymptoticIntrinsicSlope π φ z =
      Filter.limsup
        (fun p : Y × Y ↦ edist (φ p.1) (φ p.2) / Metric.infEDist (φ p.1) (π ⁻¹' {p.2}))
        ((𝓝 z ×ˢ 𝓝 z) ⊓ Filter.principal {p : Y × Y | p.1 ≠ p.2}) :=
  rfl

section SlopesAndBounds

/-- At an isolated point (`𝓝[≠] z = ⊥`), the pointwise intrinsic slope vanishes. -/
theorem intrinsicSlope_eq_zero_of_not_accPt {X Y : Type*} [PseudoEMetricSpace X]
    [TopologicalSpace Y] (π : X → Y) (φ : Y → X) {z : Y} (hz : 𝓝[≠] z = ⊥) :
    intrinsicSlope π φ z = 0 := by
  rw [intrinsicSlope_def, hz, Filter.limsup_bot, bot_eq_zero]

/-- At an isolated point (`𝓝[≠] z = ⊥`), the asymptotic intrinsic slope vanishes. -/
theorem asymptoticIntrinsicSlope_eq_zero_of_not_accPt {X Y : Type*} [PseudoEMetricSpace X]
    [TopologicalSpace Y] (π : X → Y) (φ : Y → X) {z : Y} (hz : 𝓝[≠] z = ⊥) :
    asymptoticIntrinsicSlope π φ z = 0 := by
  have hz_mem : {z} ∈ 𝓝 z := by
    have hnot : z ∉ closure ({z}ᶜ : Set Y) := notMem_closure_iff_nhdsWithin_eq_bot.mpr hz
    have hmem : (closure ({z}ᶜ : Set Y))ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hnot
    exact mem_of_superset hmem fun y hy ↦ by
      by_contra hne
      exact hy (subset_closure hne)
  have hprod : ({z} : Set Y) ×ˢ ({z} : Set Y) ∈ 𝓝 z ×ˢ 𝓝 z := prod_mem_prod hz_mem hz_mem
  have hdisj : Disjoint (𝓝 z ×ˢ 𝓝 z) (Filter.principal {p : Y × Y | p.1 ≠ p.2}) := by
    refine Filter.disjoint_iff.mpr ⟨{z} ×ˢ {z}, hprod, {p : Y × Y | p.1 ≠ p.2},
      Filter.mem_principal_self _, Set.disjoint_left.mpr fun ⟨a, b⟩ hab hne ↦ ?_⟩
    simp only [mem_prod, mem_singleton_iff] at hab
    exact hne (hab.1.trans hab.2.symm)
  rw [asymptoticIntrinsicSlope_def, hdisj.eq_bot, Filter.limsup_bot, bot_eq_zero]

/-- At any accumulation point `z` of a `T1` target `Y` under a continuous projection `π`, any
fiber section `φ` has pointwise intrinsic slope at least `1` at `z`. -/
theorem one_le_intrinsicSlope_of_accPt {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    [T1Space Y] {π : X → Y} (hπ : Continuous π) {φ : Y → X} (hφ : IsFiberSection π φ) (z : Y)
    [NeBot (𝓝[≠] z)] :
    1 ≤ intrinsicSlope π φ z := by
  rw [intrinsicSlope_def]
  have hclosed : IsClosed (π ⁻¹' {z}) := isClosed_singleton.preimage hπ
  have hev : ∀ᶠ y in 𝓝[≠] z,
      1 ≤ edist (φ y) (φ z) / Metric.infEDist (φ y) (π ⁻¹' {z}) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ z)
    have hne_zero : Metric.infEDist (φ y) (π ⁻¹' {z}) ≠ 0 := by
      intro h0
      have hmem : φ y ∈ π ⁻¹' {z} := (Metric.mem_iff_infEDist_zero_of_closed hclosed).mpr h0
      exact hy (hφ.apply y ▸ hmem)
    have hle : Metric.infEDist (φ y) (π ⁻¹' {z}) ≤ edist (φ y) (φ z) :=
      hφ.infEdist_preimage_le_edist (φ y) z
    have hne_top : Metric.infEDist (φ y) (π ⁻¹' {z}) ≠ ⊤ :=
      lt_top_iff_ne_top.mp (hle.trans_lt (edist_lt_top _ _))
    exact (ENNReal.le_div_iff_mul_le (Or.inl hne_zero) (Or.inl hne_top)).mpr
      (by simpa only [one_mul] using hle)
  exact le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- The pointwise intrinsic slope is bounded above by the asymptotic intrinsic slope. -/
theorem intrinsicSlope_le_asymptoticIntrinsicSlope {X Y : Type*} [PseudoEMetricSpace X]
    [TopologicalSpace Y] (π : X → Y) (φ : Y → X) (z : Y) :
    intrinsicSlope π φ z ≤ asymptoticIntrinsicSlope π φ z := by
  rw [intrinsicSlope_def, asymptoticIntrinsicSlope_def]
  have h_tendsto :
      Tendsto (fun y : Y ↦ (y, z)) (𝓝[≠] z)
        ((𝓝 z ×ˢ 𝓝 z) ⊓ Filter.principal {p : Y × Y | p.1 ≠ p.2}) := by
    refine le_inf ?_ ?_
    · rw [← nhds_prod_eq]
      exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · rw [le_principal_iff]
      exact self_mem_nhdsWithin
  exact h_tendsto.limsup_comp_le_limsup
    (u := fun p : Y × Y ↦ edist (φ p.1) (φ p.2) / Metric.infEDist (φ p.1) (π ⁻¹' {p.2}))

/-- The asymptotic intrinsic slope at any point is bounded above by the global intrinsic Lipschitz
constant. -/
theorem asymptoticIntrinsicSlope_le_intrinsicLipschitzConst {X Y : Type*} [PseudoEMetricSpace X]
    [TopologicalSpace Y] (π : X → Y) (φ : Y → X) (z : Y) :
    asymptoticIntrinsicSlope π φ z ≤ intrinsicLipschitzConst π φ := by
  rw [asymptoticIntrinsicSlope_def, intrinsicLipschitzConst_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with p (hp : p.1 ≠ p.2)
  exact le_iSup₂_of_le p.1 p.2 (le_iSup (fun _ : p.1 ≠ p.2 ↦
    edist (φ p.1) (φ p.2) / Metric.infEDist (φ p.1) (π ⁻¹' {p.2})) hp)

/-- An intrinsically `L`-Lipschitz section has `intrinsicLipschitzConst π φ ≤ L`. -/
theorem IsIntrinsicallyLipschitzWith.intrinsicLipschitzConst_le {X Y : Type*}
    [PseudoMetricSpace X] {π : X → Y} {L : ℝ≥0} {φ : Y → X}
    (hφ : IsIntrinsicallyLipschitzWith π L φ) :
    intrinsicLipschitzConst π φ ≤ L := by
  rw [intrinsicLipschitzConst_def]
  exact iSup₂_le fun y₁ y₂ ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul (hφ.edist_le y₁ y₂)

/-- Conversely, for a continuous map `π` into a `T1` space and a fiber section `φ` with `1 ≤ L`,
if `intrinsicLipschitzConst π φ ≤ L` then `φ` is intrinsically `L`-Lipschitz. -/
theorem isIntrinsicallyLipschitzWith_of_intrinsicLipschitzConst_le {X Y : Type*}
    [PseudoMetricSpace X] [TopologicalSpace Y] [T1Space Y] {π : X → Y} (hπ : Continuous π)
    {φ : Y → X} (hφ : IsFiberSection π φ) {L : ℝ≥0} (hL : 1 ≤ L)
    (hc : intrinsicLipschitzConst π φ ≤ L) :
    IsIntrinsicallyLipschitzWith π L φ := by
  refine ⟨hφ, hL, fun y₁ y₂ ↦ ?_⟩
  by_cases hy : y₁ = y₂
  · subst hy
    simp [Metric.infDist_nonneg, mul_nonneg L.coe_nonneg]
  · have hclosed : IsClosed (π ⁻¹' {y₂}) := isClosed_singleton.preimage hπ
    have hne_zero : Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) ≠ 0 := by
      intro h0
      have hmem : φ y₁ ∈ π ⁻¹' {y₂} := (Metric.mem_iff_infEDist_zero_of_closed hclosed).mpr h0
      exact hy (hφ.apply y₁ ▸ hmem)
    have hne_top : Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) ≠ ⊤ :=
      Metric.infEDist_ne_top ⟨φ y₂, hφ.mem_preimage y₂⟩
    have hratio : edist (φ y₁) (φ y₂) / Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) ≤ L := by
      calc
        edist (φ y₁) (φ y₂) / Metric.infEDist (φ y₁) (π ⁻¹' {y₂})
          ≤ intrinsicLipschitzConst π φ :=
            le_iSup₂_of_le y₁ y₂ (le_iSup (fun _ : y₁ ≠ y₂ ↦
              edist (φ y₁) (φ y₂) / Metric.infEDist (φ y₁) (π ⁻¹' {y₂})) hy)
        _ ≤ L := hc
    have hed : edist (φ y₁) (φ y₂) ≤ (L : ℝ≥0∞) * Metric.infEDist (φ y₁) (π ⁻¹' {y₂}) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hne_zero) (Or.inl hne_top)).mp hratio
    have hr := (ENNReal.toReal_le_toReal (edist_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hne_top)).mpr hed
    rw [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
    simpa only [Metric.infDist] using hr

/-- An intrinsically `L`-Lipschitz section has asymptotic intrinsic slope at most `L` at every
point. -/
theorem IsIntrinsicallyLipschitzWith.asymptoticIntrinsicSlope_le {X Y : Type*}
    [PseudoMetricSpace X] [TopologicalSpace Y] {π : X → Y} {L : ℝ≥0} {φ : Y → X}
    (hφ : IsIntrinsicallyLipschitzWith π L φ) (z : Y) :
    asymptoticIntrinsicSlope π φ z ≤ L :=
  (asymptoticIntrinsicSlope_le_intrinsicLipschitzConst π φ z).trans hφ.intrinsicLipschitzConst_le

/-- An intrinsically `L`-Lipschitz section has pointwise intrinsic slope at most `L` at every
point. -/
theorem IsIntrinsicallyLipschitzWith.intrinsicSlope_le {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {L : ℝ≥0} {φ : Y → X}
    (hφ : IsIntrinsicallyLipschitzWith π L φ) (z : Y) :
    intrinsicSlope π φ z ≤ L :=
  (intrinsicSlope_le_asymptoticIntrinsicSlope π φ z).trans (hφ.asymptoticIntrinsicSlope_le z)

end SlopesAndBounds

end IntrinsicallyLipschitz

/-! ### Nontrivial Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma eucl2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma eucl2_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma eucl2_abs_first_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  rw [eucl2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma eucl2_abs_second_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 1 - q 1| ≤ dist p q := by
  rw [eucl2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma continuous_eucl2_pair {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f z, g z] := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

private lemma sin_sub_sin_eq (a b : ℝ) :
    Real.sin (a + b) - Real.sin (a - b) = 2 * Real.cos a * Real.sin b := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- The planar sine projection `x ↦ sin (x 0)` from `EuclideanSpace ℝ (Fin 2)` onto `[-1, 1]`. -/
@[expose] def sinIccQuotient (x : EuclideanSpace ℝ (Fin 2)) : Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.sin (x 0), Real.sin_mem_Icc _⟩

/-- The planar sine projection onto `[-1, 1]` is an open quotient map. -/
theorem isOpenQuotientMap_sinIccQuotient : _root_.IsOpenQuotientMap sinIccQuotient := by
  have hcont : Continuous sinIccQuotient := by
    refine Continuous.subtype_mk ?_ _
    exact Real.continuous_sin.comp
      ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
  have hsurj : Function.Surjective sinIccQuotient := by
    intro y
    refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.arcsin y.1, 0], ?_⟩
    ext
    exact Real.sin_arcsin y.2.1 y.2.2
  have hopen : IsOpenMap sinIccQuotient := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
    have h_sin_img : ∀ t ∈ Ioo (x 0 - r) (x 0 + r),
        (⟨Real.sin t, Real.sin_mem_Icc t⟩ : Set.Icc (-1 : ℝ) 1) ∈ sinIccQuotient '' U := by
      intro t ht
      let x' : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, x 1]
      have hx'_mem : x' ∈ Metric.ball x r := by
        rw [Metric.mem_ball, eucl2_dist_eq]
        have h0 : x' 0 - x 0 = t - x 0 := by simp [x']
        have h1 : x' 1 - x 1 = 0 := by simp [x']
        rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_sub_lt_iff]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨x', hr_sub hx'_mem, ?_⟩
      ext
      simp [sinIccQuotient, x']
    by_cases h_one : Real.sin (x 0) = 1
    · let t₀ : ℝ := min (r / 2) (Real.pi / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) Real.pi_div_two_pos
      have ht₀_le_pi : t₀ ≤ Real.pi / 2 := min_le_right _ _
      have ht₀_lt_r : t₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hcos_lt : Real.cos t₀ < 1 := by
        have hpos_sin : 0 < Real.sin t₀ :=
          Real.sin_pos_of_pos_of_lt_pi ht₀_pos (ht₀_le_pi.trans_lt (by linarith [Real.pi_pos]))
        nlinarith [Real.sin_sq_add_cos_sq t₀, Real.cos_le_one t₀]
      have hcos_0 : Real.cos (x 0) = 0 := by
        have := Real.sin_sq_add_cos_sq (x 0)
        rw [h_one, one_pow] at this
        nlinarith [sq_nonneg (Real.cos (x 0))]
      refine Filter.mem_of_superset
        (((isOpen_Ioi (a := Real.cos t₀)).preimage continuous_subtype_val).mem_nhds ?_) ?_
      · change Real.cos t₀ < Real.sin (x 0)
        rwa [h_one]
      · intro z (hz : Real.cos t₀ < z.1)
        have hz_mem : z.1 ∈ Icc (Real.cos t₀) 1 := ⟨hz.le, z.2.2⟩
        obtain ⟨t, ht_mem, ht_cos⟩ := intermediate_value_Icc' ht₀_pos.le
          Real.continuous_cos.continuousOn (by simpa [Real.cos_zero] using hz_mem)
        have h_xt : x 0 + t ∈ Ioo (x 0 - r) (x 0 + r) :=
          ⟨by linarith [ht_mem.1], by linarith [ht_mem.2, ht₀_lt_r]⟩
        have h_sin_xt : Real.sin (x 0 + t) = z.1 := by
          rw [Real.sin_add, h_one, hcos_0, one_mul, zero_mul, add_zero, ht_cos]
        have hz_eq : (⟨Real.sin (x 0 + t), Real.sin_mem_Icc _⟩ : Set.Icc (-1 : ℝ) 1) = z :=
          Subtype.ext h_sin_xt
        exact hz_eq ▸ h_sin_img (x 0 + t) h_xt
    · by_cases h_neg : Real.sin (x 0) = -1
      · let t₀ : ℝ := min (r / 2) (Real.pi / 2)
        have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) Real.pi_div_two_pos
        have ht₀_le_pi : t₀ ≤ Real.pi / 2 := min_le_right _ _
        have ht₀_lt_r : t₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have hcos_lt : Real.cos t₀ < 1 := by
          have hpos_sin : 0 < Real.sin t₀ :=
            Real.sin_pos_of_pos_of_lt_pi ht₀_pos (ht₀_le_pi.trans_lt (by linarith [Real.pi_pos]))
          nlinarith [Real.sin_sq_add_cos_sq t₀, Real.cos_le_one t₀]
        have hcos_0 : Real.cos (x 0) = 0 := by
          have := Real.sin_sq_add_cos_sq (x 0)
          rw [h_neg] at this
          nlinarith [sq_nonneg (Real.cos (x 0))]
        refine Filter.mem_of_superset
          (((isOpen_Iio (a := -Real.cos t₀)).preimage continuous_subtype_val).mem_nhds ?_) ?_
        · change Real.sin (x 0) < -Real.cos t₀
          rw [h_neg]
          linarith
        · intro z (hz : z.1 < -Real.cos t₀)
          have hz_mem : -z.1 ∈ Icc (Real.cos t₀) 1 := ⟨by linarith, by linarith [z.2.1]⟩
          obtain ⟨t, ht_mem, ht_cos⟩ := intermediate_value_Icc' ht₀_pos.le
            Real.continuous_cos.continuousOn (by simpa [Real.cos_zero] using hz_mem)
          have h_xt : x 0 + t ∈ Ioo (x 0 - r) (x 0 + r) :=
            ⟨by linarith [ht_mem.1], by linarith [ht_mem.2, ht₀_lt_r]⟩
          have h_sin_xt : Real.sin (x 0 + t) = z.1 := by
            rw [Real.sin_add, h_neg, hcos_0, zero_mul, add_zero]
            linarith [ht_cos]
          have hz_eq : (⟨Real.sin (x 0 + t), Real.sin_mem_Icc _⟩ : Set.Icc (-1 : ℝ) 1) = z :=
            Subtype.ext h_sin_xt
          exact hz_eq ▸ h_sin_img (x 0 + t) h_xt
      · have hcos_ne : Real.cos (x 0) ≠ 0 := by
          intro h0
          have hsq := Real.sin_sq_add_cos_sq (x 0)
          rw [h0, zero_pow two_ne_zero, add_zero] at hsq
          rcases sq_eq_one_iff.mp hsq with h1 | h1
          · exact h_one h1
          · exact h_neg h1
        rcases lt_or_gt_of_ne hcos_ne with hcos_neg | hcos_pos
        · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
            (isOpen_Iio.preimage Real.continuous_cos) (x 0) hcos_neg
          let δ' : ℝ := min (r / 2) (min (δ / 2) (Real.pi / 2))
          have hδ'_pos : 0 < δ' := lt_min (half_pos hr_pos) (lt_min (half_pos hδ_pos)
            Real.pi_div_two_pos)
          have hδ'_lt_r : δ' < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          have hδ'_lt_δ : δ' < δ :=
            ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
          have hδ'_le_pi : δ' ≤ Real.pi / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hsin_pos : 0 < Real.sin (δ' / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ'_pos)
            (by linarith [Real.pi_pos])
          have hcos1 : Real.cos (x 0 - δ' / 2) < 0 := hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith⟩)
          have hcos2 : Real.cos (x 0 + δ' / 2) < 0 := hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith⟩)
          have h_lt1 : Real.sin (x 0) < Real.sin (x 0 - δ') := by
            have hid := sin_sub_sin_eq (x 0 - δ' / 2) (δ' / 2)
            rw [show (x 0 - δ' / 2) + δ' / 2 = x 0 by ring,
              show (x 0 - δ' / 2) - δ' / 2 = x 0 - δ' by ring] at hid
            nlinarith
          have h_lt2 : Real.sin (x 0 + δ') < Real.sin (x 0) := by
            have hid := sin_sub_sin_eq (x 0 + δ' / 2) (δ' / 2)
            rw [show (x 0 + δ' / 2) + δ' / 2 = x 0 + δ' by ring,
              show (x 0 + δ' / 2) - δ' / 2 = x 0 by ring] at hid
            nlinarith
          refine Filter.mem_of_superset
            ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨h_lt2, h_lt1⟩) ?_
          intro z (hz : z.1 ∈ Ioo (Real.sin (x 0 + δ')) (Real.sin (x 0 - δ')))
          obtain ⟨t, ht_mem, ht_sin⟩ := intermediate_value_Icc' (by linarith : x 0 - δ' ≤ x 0 + δ')
            Real.continuous_sin.continuousOn ⟨hz.1.le, hz.2.le⟩
          have h_t_Ioo : t ∈ Ioo (x 0 - r) (x 0 + r) :=
            ⟨by linarith [ht_mem.1, hδ'_lt_r], by linarith [ht_mem.2, hδ'_lt_r]⟩
          have hz_eq : (⟨Real.sin t, Real.sin_mem_Icc _⟩ : Set.Icc (-1 : ℝ) 1) = z :=
            Subtype.ext ht_sin
          exact hz_eq ▸ h_sin_img t h_t_Ioo
        · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
            (isOpen_Ioi.preimage Real.continuous_cos) (x 0) hcos_pos
          let δ' : ℝ := min (r / 2) (min (δ / 2) (Real.pi / 2))
          have hδ'_pos : 0 < δ' := lt_min (half_pos hr_pos) (lt_min (half_pos hδ_pos)
            Real.pi_div_two_pos)
          have hδ'_lt_r : δ' < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          have hδ'_lt_δ : δ' < δ :=
            ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
          have hδ'_le_pi : δ' ≤ Real.pi / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hsin_pos : 0 < Real.sin (δ' / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ'_pos)
            (by linarith [Real.pi_pos])
          have hcos1 : 0 < Real.cos (x 0 - δ' / 2) := hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith⟩)
          have hcos2 : 0 < Real.cos (x 0 + δ' / 2) := hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith⟩)
          have h_lt1 : Real.sin (x 0 - δ') < Real.sin (x 0) := by
            have hid := sin_sub_sin_eq (x 0 - δ' / 2) (δ' / 2)
            rw [show (x 0 - δ' / 2) + δ' / 2 = x 0 by ring,
              show (x 0 - δ' / 2) - δ' / 2 = x 0 - δ' by ring] at hid
            nlinarith
          have h_lt2 : Real.sin (x 0) < Real.sin (x 0 + δ') := by
            have hid := sin_sub_sin_eq (x 0 + δ' / 2) (δ' / 2)
            rw [show (x 0 + δ' / 2) + δ' / 2 = x 0 + δ' by ring,
              show (x 0 + δ' / 2) - δ' / 2 = x 0 by ring] at hid
            nlinarith
          refine Filter.mem_of_superset
            ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨h_lt1, h_lt2⟩) ?_
          intro z (hz : z.1 ∈ Ioo (Real.sin (x 0 - δ')) (Real.sin (x 0 + δ')))
          obtain ⟨t, ht_mem, ht_sin⟩ := intermediate_value_Icc (by linarith : x 0 - δ' ≤ x 0 + δ')
            Real.continuous_sin.continuousOn ⟨hz.1.le, hz.2.le⟩
          have h_t_Ioo : t ∈ Ioo (x 0 - r) (x 0 + r) :=
            ⟨by linarith [ht_mem.1, hδ'_lt_r], by linarith [ht_mem.2, hδ'_lt_r]⟩
          have hz_eq : (⟨Real.sin t, Real.sin_mem_Icc _⟩ : Set.Icc (-1 : ℝ) 1) = z :=
            Subtype.ext ht_sin
          exact hz_eq ▸ h_sin_img t h_t_Ioo
  exact ⟨hsurj, hcont, hopen⟩

/-- The canonical arcsine section `y ↦ (arcsin y, 0)` of `PaperLib.Metric.sinIccQuotient`. -/
@[expose] def arcsinIccSection (y : Set.Icc (-1 : ℝ) 1) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.arcsin y.1, 0]

/-- `PaperLib.Metric.arcsinIccSection` is a fiber section of `PaperLib.Metric.sinIccQuotient`. -/
theorem isFiberSection_arcsinIccSection : IsFiberSection sinIccQuotient arcsinIccSection := by
  intro y
  ext
  simp [sinIccQuotient, arcsinIccSection, Real.sin_arcsin y.2.1 y.2.2]

/-- `PaperLib.Metric.arcsinIccSection` is continuous on `Set.Icc (-1 : ℝ) 1`. -/
theorem continuous_arcsinIccSection : Continuous arcsinIccSection :=
  continuous_eucl2_pair (Real.continuous_arcsin.comp continuous_subtype_val) continuous_const

private lemma abs_arcsin_sub_le_abs_sub_of_sin_eq {y₁ y₂ : Set.Icc (-1 : ℝ) 1} {θ : ℝ}
    (hθ : Real.sin θ = y₂.1) :
    |Real.arcsin y₁.1 - Real.arcsin y₂.1| ≤ |Real.arcsin y₁.1 - θ| := by
  set α₁ : ℝ := Real.arcsin y₁.1
  set α₂ : ℝ := Real.arcsin y₂.1
  have hα₁ : α₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc _
  have hα₂ : α₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc _
  by_cases hbig : Real.pi ≤ |α₁ - θ|
  · have hα_diff : |α₁ - α₂| ≤ Real.pi := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
    exact hα_diff.trans hbig
  · have hlt : |α₁ - θ| < Real.pi := lt_of_not_ge hbig
    rw [abs_sub_lt_iff] at hlt
    have hθ_lt : θ < 3 * Real.pi / 2 := by linarith [hlt.2, hα₁.2]
    have hθ_gt : -(3 * Real.pi / 2) < θ := by linarith [hlt.1, hα₁.1]
    by_cases h1 : θ ≤ Real.pi / 2
    · by_cases h2 : -(Real.pi / 2) ≤ θ
      · have hθ_eq : θ = α₂ := by
          rw [show α₂ = Real.arcsin (Real.sin θ) by rw [hθ]]
          exact (Real.arcsin_sin h2 h1).symm
        rw [hθ_eq]
      · have hlt_neg : θ < -(Real.pi / 2) := lt_of_not_ge h2
        have hmem : -Real.pi - θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith, by linarith⟩
        have hsin_eq : Real.sin (-Real.pi - θ) = y₂.1 := by
          rw [show -Real.pi - θ = -(θ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg,
            hθ]
        have hθ_eq : -Real.pi - θ = α₂ := by
          rw [show α₂ = Real.arcsin (Real.sin (-Real.pi - θ)) by rw [hsin_eq]]
          exact (Real.arcsin_sin' hmem).symm
        have hsub : α₁ - θ = α₁ + α₂ + Real.pi := by linarith
        have h_abs_θ : |α₁ - θ| = α₁ + α₂ + Real.pi := by
          rw [hsub, abs_of_nonneg (by linarith [hα₁.1, hα₂.1])]
        rw [h_abs_θ, abs_sub_le_iff]
        constructor <;> linarith [hα₁.1, hα₂.1]
    · have hgt_pos : Real.pi / 2 < θ := lt_of_not_ge h1
      have hmem : Real.pi - θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      have hsin_eq : Real.sin (Real.pi - θ) = y₂.1 := by
        rw [Real.sin_pi_sub, hθ]
      have hθ_eq : Real.pi - θ = α₂ := by
        rw [show α₂ = Real.arcsin (Real.sin (Real.pi - θ)) by rw [hsin_eq]]
        exact (Real.arcsin_sin' hmem).symm
      have hsub : α₁ - θ = -(Real.pi - α₂ - α₁) := by linarith
      have h_abs_θ : |α₁ - θ| = Real.pi - α₂ - α₁ := by
        rw [hsub, abs_neg, abs_of_nonneg (by linarith [hα₁.2, hα₂.2])]
      rw [h_abs_θ, abs_sub_le_iff]
      constructor <;> linarith [hα₁.2, hα₂.2]

/-- `PaperLib.Metric.arcsinIccSection` is intrinsically `1`-Lipschitz with respect to
`PaperLib.Metric.sinIccQuotient`, even though `Real.arcsin` fails to be globally Lipschitz on
`[-1, 1]`. -/
theorem isIntrinsicallyLipschitzWith_arcsinIccSection :
    IsIntrinsicallyLipschitzWith sinIccQuotient 1 arcsinIccSection := by
  refine ⟨isFiberSection_arcsinIccSection, le_rfl, fun y₁ y₂ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul]
  refine (Metric.le_infDist
    ⟨arcsinIccSection y₂, isFiberSection_arcsinIccSection.mem_preimage y₂⟩).mpr fun p hp ↦ ?_
  have hp_sin : Real.sin (p 0) = y₂.1 := by
    have := congrArg Subtype.val hp
    simpa [sinIccQuotient] using this
  have h1 : dist (arcsinIccSection y₁) (arcsinIccSection y₂) =
      |Real.arcsin y₁.1 - Real.arcsin y₂.1| := by
    rw [eucl2_dist_eq]
    have h0 : (arcsinIccSection y₁ 0 - arcsinIccSection y₂ 0) =
        Real.arcsin y₁.1 - Real.arcsin y₂.1 := by
      simp [arcsinIccSection]
    have h2 : (arcsinIccSection y₁ 1 - arcsinIccSection y₂ 1) = 0 := by
      simp [arcsinIccSection]
    rw [h0, h2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have h2 : |Real.arcsin y₁.1 - p 0| ≤ dist (arcsinIccSection y₁) p := by
    simpa [arcsinIccSection] using eucl2_abs_first_sub_le_dist (arcsinIccSection y₁) p
  exact h1.le.trans ((abs_arcsin_sub_le_abs_sub_of_sin_eq hp_sin).trans h2)

private lemma accPt_zero_Icc :
    (𝓝[≠] (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)).NeBot := by
  let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let seq : ℕ → Set.Icc (-1 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by
      constructor
      · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have h_tend : Tendsto seq atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [tendsto_subtype_rng]
      change Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ))
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · filter_upwards with n h_eq
      have h0 : (1 : ℝ) / ((n : ℝ) + 2) = 0 := congrArg Subtype.val h_eq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  exact h_tend.neBot

/-- The optimal intrinsic Lipschitz constant of `PaperLib.Metric.arcsinIccSection` equals `1`. -/
theorem intrinsicLipschitzConst_arcsinIccSection :
    intrinsicLipschitzConst sinIccQuotient arcsinIccSection = 1 := by
  let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have : NeBot (𝓝[≠] z₀) := accPt_zero_Icc
  refine le_antisymm ?_ ?_
  · simpa only [ENNReal.coe_one] using
      isIntrinsicallyLipschitzWith_arcsinIccSection.intrinsicLipschitzConst_le
  · calc
      (1 : ℝ≥0∞) ≤ intrinsicSlope sinIccQuotient arcsinIccSection z₀ :=
        one_le_intrinsicSlope_of_accPt isOpenQuotientMap_sinIccQuotient.continuous
          isFiberSection_arcsinIccSection z₀
      _ ≤ asymptoticIntrinsicSlope sinIccQuotient arcsinIccSection z₀ :=
        intrinsicSlope_le_asymptoticIntrinsicSlope _ _ _
      _ ≤ intrinsicLipschitzConst sinIccQuotient arcsinIccSection :=
        asymptoticIntrinsicSlope_le_intrinsicLipschitzConst _ _ _

/-- The pointwise intrinsic slope of `PaperLib.Metric.arcsinIccSection` at `0` equals `1`. -/
theorem intrinsicSlope_arcsinIccSection_zero :
    intrinsicSlope sinIccQuotient arcsinIccSection ⟨0, by norm_num⟩ = 1 := by
  let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have : NeBot (𝓝[≠] z₀) := accPt_zero_Icc
  refine le_antisymm ?_ ?_
  · simpa only [ENNReal.coe_one] using
      isIntrinsicallyLipschitzWith_arcsinIccSection.intrinsicSlope_le z₀
  · exact one_le_intrinsicSlope_of_accPt isOpenQuotientMap_sinIccQuotient.continuous
      isFiberSection_arcsinIccSection z₀

/-- The square-root cusp section `y ↦ (arcsin y, sqrt |y|)` of
`PaperLib.Metric.sinIccQuotient`. -/
@[expose] def cuspIccSection (y : Set.Icc (-1 : ℝ) 1) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.arcsin y.1, Real.sqrt |y.1|]

/-- `PaperLib.Metric.cuspIccSection` is a fiber section of `PaperLib.Metric.sinIccQuotient`. -/
theorem isFiberSection_cuspIccSection : IsFiberSection sinIccQuotient cuspIccSection := by
  intro y
  ext
  simp [sinIccQuotient, cuspIccSection, Real.sin_arcsin y.2.1 y.2.2]

/-- `PaperLib.Metric.cuspIccSection` is continuous on `Set.Icc (-1 : ℝ) 1`. -/
theorem continuous_cuspIccSection : Continuous cuspIccSection :=
  continuous_eucl2_pair (Real.continuous_arcsin.comp continuous_subtype_val)
    ((continuous_abs.comp continuous_subtype_val).sqrt)

/-- The image of `PaperLib.Metric.cuspIccSection` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_range_cuspIccSection : Bornology.IsBounded (Set.range cuspIccSection) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨Real.pi / 2 + 1, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : |Real.arcsin y.1| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have h1 : Real.sqrt |y.1| ≤ 1 := by
    refine Real.sqrt_le_one.mpr (abs_le.mpr ⟨y.2.1, y.2.2⟩)
  have hnorm : ‖cuspIccSection y‖ ≤ √((Real.pi / 2) ^ 2 + 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · simp only [cuspIccSection, WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
    · simp only [cuspIccSection, WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg |y.1|]) h1
  have hsqrt_le : √((Real.pi / 2) ^ 2 + 1 ^ 2) ≤ Real.pi / 2 + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.pi_pos]
  exact hnorm.trans hsqrt_le

/-- The pointwise intrinsic slope of `PaperLib.Metric.cuspIccSection` at `0` equals `⊤`. -/
theorem intrinsicSlope_cuspIccSection_zero :
    intrinsicSlope sinIccQuotient cuspIccSection ⟨0, by norm_num⟩ = ⊤ := by
  let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have : NeBot (𝓝[≠] z₀) := accPt_zero_Icc
  have hclosed : IsClosed (sinIccQuotient ⁻¹' {z₀}) :=
    IsOpenQuotientMap.isClosed_preimage_singleton isOpenQuotientMap_sinIccQuotient z₀
  have hz₀_val : cuspIccSection z₀ = 0 := by
    ext i
    fin_cases i <;> simp [cuspIccSection, z₀]
  have hlower : ∀ y : Set.Icc (-1 : ℝ) 1, y ≠ z₀ →
      ENNReal.ofReal ((2 / Real.pi) / Real.sqrt |y.1|) ≤
        edist (cuspIccSection y) (cuspIccSection z₀) /
          Metric.infEDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) := by
    intro y hy
    have hy_ne : y.1 ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
    have hy_abs_pos : 0 < |y.1| := abs_pos.mpr hy_ne
    have hsqrt_pos : 0 < Real.sqrt |y.1| := Real.sqrt_pos.mpr hy_abs_pos
    have harcsin_abs_le : |Real.arcsin y.1| ≤ Real.pi / 2 * |y.1| := by
      have hmem : |Real.arcsin y.1| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hmul := Real.mul_le_sin (abs_nonneg (Real.arcsin y.1)) hmem
      have hsin_abs : Real.sin |Real.arcsin y.1| = |y.1| := by
        rcases le_total 0 (Real.arcsin y.1) with hpos | hneg
        · rw [abs_of_nonneg hpos, Real.sin_arcsin y.2.1 y.2.2]
          have h0_le : 0 ≤ y.1 := by
            by_contra hlt
            have : Real.arcsin y.1 < 0 := by
              rw [← Real.arcsin_zero]
              exact Real.arcsin_lt_arcsin y.2.1 (lt_of_not_ge hlt) (by norm_num)
            linarith
          exact (abs_of_nonneg h0_le).symm
        · rw [abs_of_nonpos hneg, Real.sin_neg, Real.sin_arcsin y.2.1 y.2.2]
          have hy_le_0 : y.1 ≤ 0 := by
            by_contra hgt
            have : 0 < Real.arcsin y.1 := by
              rw [← Real.arcsin_zero]
              exact Real.arcsin_lt_arcsin (by norm_num) (lt_of_not_ge hgt) y.2.2
            linarith
          exact (abs_of_nonpos hy_le_0).symm
      rw [hsin_abs] at hmul
      calc
        |Real.arcsin y.1| = Real.pi / 2 * (2 / Real.pi * |Real.arcsin y.1|) := by
          field_simp [Real.pi_ne_zero]
        _ ≤ Real.pi / 2 * |y.1| :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    have h_arcsin_pos : 0 < |Real.arcsin y.1| := abs_pos.mpr fun h0 ↦ hy_ne (by
      have := congrArg Real.sin h0
      rw [Real.sin_arcsin y.2.1 y.2.2, Real.sin_zero] at this
      exact this)
    have h_num : Real.sqrt |y.1| ≤ dist (cuspIccSection y) (cuspIccSection z₀) := by
      rw [hz₀_val, dist_zero_right]
      have h_abs := eucl2_abs_second_sub_le_dist (cuspIccSection y) 0
      simpa [cuspIccSection, abs_of_nonneg (Real.sqrt_nonneg |y.1|)] using h_abs
    have h_den : Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) ≤
        |Real.arcsin y.1| := by
      let p : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.sqrt |y.1|]
      have hp_mem : p ∈ sinIccQuotient ⁻¹' {z₀} := by
        ext
        simp [sinIccQuotient, p, z₀]
      have hdist_p : dist (cuspIccSection y) p = |Real.arcsin y.1| := by
        rw [eucl2_dist_eq]
        simp [cuspIccSection, p, Real.sqrt_sq_eq_abs]
      exact (Metric.infDist_le_dist_of_mem hp_mem).trans_eq hdist_p
    have hden_ne_zero : Metric.infEDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) ≠ 0 := by
      intro h0
      have hmem : cuspIccSection y ∈ sinIccQuotient ⁻¹' {z₀} :=
        (Metric.mem_iff_infEDist_zero_of_closed hclosed).mpr h0
      exact hy ((isFiberSection_cuspIccSection.apply y) ▸ hmem)
    have hden_ne_top : Metric.infEDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) ≠ ⊤ :=
      Metric.infEDist_ne_top ⟨cuspIccSection z₀, isFiberSection_cuspIccSection.mem_preimage z₀⟩
    have hratio_real : (2 / Real.pi) / Real.sqrt |y.1| ≤
        dist (cuspIccSection y) (cuspIccSection z₀) /
          Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) := by
      have hinf_pos : 0 < Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) := by
        rw [Metric.infDist, ENNReal.toReal_pos_iff]
        exact ⟨pos_iff_ne_zero.mpr hden_ne_zero, lt_top_iff_ne_top.mpr hden_ne_top⟩
      have h1 : (2 / Real.pi) / Real.sqrt |y.1| ≤ Real.sqrt |y.1| / |Real.arcsin y.1| := by
        rw [div_le_div_iff₀ hsqrt_pos h_arcsin_pos]
        calc
          2 / Real.pi * |Real.arcsin y.1|
            ≤ 2 / Real.pi * (Real.pi / 2 * |y.1|) :=
              mul_le_mul_of_nonneg_left harcsin_abs_le (by positivity)
          _ = |y.1| := by field_simp [Real.pi_ne_zero]
          _ = Real.sqrt |y.1| * Real.sqrt |y.1| := (Real.mul_self_sqrt hy_abs_pos.le).symm
      have h2 : Real.sqrt |y.1| / |Real.arcsin y.1| ≤
          dist (cuspIccSection y) (cuspIccSection z₀) /
            Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) :=
        div_le_div₀ dist_nonneg h_num hinf_pos h_den
      exact h1.trans h2
    have h_edist_mul : ENNReal.ofReal ((2 / Real.pi) / Real.sqrt |y.1|) *
        Metric.infEDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) ≤
        edist (cuspIccSection y) (cuspIccSection z₀) := by
      have hmul_real : (2 / Real.pi) / Real.sqrt |y.1| *
          Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) ≤
          dist (cuspIccSection y) (cuspIccSection z₀) := by
        have hinf_pos : 0 < Metric.infDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) := by
          rw [Metric.infDist, ENNReal.toReal_pos_iff]
          exact ⟨pos_iff_ne_zero.mpr hden_ne_zero, lt_top_iff_ne_top.mpr hden_ne_top⟩
        exact (le_div_iff₀ hinf_pos).mp hratio_real
      have h_ofReal := ENNReal.ofReal_le_ofReal hmul_real
      rw [ENNReal.ofReal_mul (by positivity), Metric.infDist,
        ENNReal.ofReal_toReal hden_ne_top, ← edist_dist] at h_ofReal
      exact h_ofReal
    exact (ENNReal.le_div_iff_mul_le (Or.inl hden_ne_zero) (Or.inl hden_ne_top)).mpr h_edist_mul
  change intrinsicSlope sinIccQuotient cuspIccSection z₀ = ⊤
  rw [intrinsicSlope_def, eq_top_iff]
  refine le_of_forall_lt fun C hC ↦ ?_
  obtain ⟨M, hM_pos, hMC⟩ : ∃ M : ℝ, 0 < M ∧ C < ENNReal.ofReal M := by
    obtain ⟨M, -, hMC⟩ := ENNReal.lt_iff_exists_real_btwn.mp hC
    exact ⟨max M 1, by positivity, hMC.1.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  let δ : ℝ := ((2 / Real.pi) / M) ^ 2
  have hδ_pos : 0 < δ := pow_pos (div_pos (by positivity) hM_pos) 2
  have hev : ∀ᶠ y in 𝓝[≠] z₀, ENNReal.ofReal M ≤
      edist (cuspIccSection y) (cuspIccSection z₀) /
        Metric.infEDist (cuspIccSection y) (sinIccQuotient ⁻¹' {z₀}) := by
    have hball : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ_pos
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy_ball hy_ne
    have hy_abs : |y.1| < δ := by
      simpa [z₀, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy_ball
    have hy_abs_pos : 0 < |y.1| := abs_pos.mpr fun h0 ↦ hy_ne (Subtype.ext h0)
    have hsqrt_lt : Real.sqrt |y.1| < (2 / Real.pi) / M := by
      have hsqrt_lt' : Real.sqrt |y.1| < Real.sqrt δ := Real.sqrt_lt_sqrt hy_abs_pos.le hy_abs
      rwa [Real.sqrt_sq (by positivity)] at hsqrt_lt'
    have hM_le : M ≤ (2 / Real.pi) / Real.sqrt |y.1| := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hy_abs_pos)]
      calc
        M * Real.sqrt |y.1| ≤ M * ((2 / Real.pi) / M) :=
          mul_le_mul_of_nonneg_left hsqrt_lt.le hM_pos.le
        _ = 2 / Real.pi := mul_div_cancel₀ _ hM_pos.ne'
    exact (ENNReal.ofReal_le_ofReal hM_le).trans (hlower y hy_ne)
  exact hMC.trans_le (le_limsup_of_frequently_le hev.frequently (by isBoundedDefault))

/-- `PaperLib.Metric.cuspIccSection` is continuous and bounded, yet fails to be intrinsically
`L`-Lipschitz for every `L : ℝ≥0`. -/
theorem not_exists_isIntrinsicallyLipschitzWith_cuspIccSection :
    ¬ ∃ L : ℝ≥0, IsIntrinsicallyLipschitzWith sinIccQuotient L cuspIccSection := by
  rintro ⟨L, hL⟩
  have hle : intrinsicSlope sinIccQuotient cuspIccSection ⟨0, by norm_num⟩ ≤ L :=
    hL.intrinsicSlope_le ⟨0, by norm_num⟩
  rw [intrinsicSlope_cuspIccSection_zero] at hle
  exact ENNReal.coe_ne_top (top_le_iff.mp hle)

/-- The parabolic-fiber open quotient map `(x₀, x₁) ↦ x₀ / (1 + x₁ ^ 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def divergentQuotient (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 / (1 + x 1 ^ 2)

/-- The flat horizontal section `y ↦ (y, 0)` of `PaperLib.Metric.divergentQuotient`. -/
@[expose] def divergentSection (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![y, 0]

/-- `PaperLib.Metric.divergentSection` is a fiber section of
`PaperLib.Metric.divergentQuotient`. -/
theorem isFiberSection_divergentSection : IsFiberSection divergentQuotient divergentSection := by
  intro y
  simp [divergentQuotient, divergentSection]

/-- `PaperLib.Metric.divergentSection` is continuous on `ℝ`. -/
theorem continuous_divergentSection : Continuous divergentSection :=
  continuous_eucl2_pair continuous_id continuous_const

/-- `PaperLib.Metric.divergentQuotient` is an open quotient map onto `ℝ`. -/
theorem isOpenQuotientMap_divergentQuotient : _root_.IsOpenQuotientMap divergentQuotient := by
  have hcont : Continuous divergentQuotient := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + x 1 ^ 2 :=
      continuous_const.add
        (((continuous_apply (1 : Fin 2)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).pow 2)
    exact h0.div h1 fun x ↦ by positivity
  have hsurj : Function.Surjective divergentQuotient :=
    isFiberSection_divergentSection.surjective
  have hopen : IsOpenMap divergentQuotient := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
    have hden_pos : 0 < 1 + x 1 ^ 2 := by positivity
    let a : ℝ := (x 0 - r) / (1 + x 1 ^ 2)
    let b : ℝ := (x 0 + r) / (1 + x 1 ^ 2)
    refine Filter.mem_of_superset ((isOpen_Ioo (a := a) (b := b)).mem_nhds ⟨?_, ?_⟩) ?_
    · exact div_lt_div_of_pos_right (by linarith) hden_pos
    · exact div_lt_div_of_pos_right (by linarith) hden_pos
    · intro z hz
      let t : ℝ := z * (1 + x 1 ^ 2)
      let x' : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, x 1]
      have hx'_mem : x' ∈ Metric.ball x r := by
        rw [Metric.mem_ball, eucl2_dist_eq]
        have h0 : x' 0 - x 0 = t - x 0 := by simp [x']
        have h1 : x' 1 - x 1 = 0 := by simp [x']
        rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_sub_lt_iff]
        have ht1 : x 0 - r < t := by
          have := (div_lt_iff₀ hden_pos).mp hz.1
          simpa [t] using this
        have ht2 : t < x 0 + r := by
          have := (lt_div_iff₀ hden_pos).mp hz.2
          simpa [t] using this
        exact ⟨by linarith, by linarith⟩
      refine ⟨x', hr_sub hx'_mem, ?_⟩
      simp only [divergentQuotient, x', WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [t]
      exact mul_div_cancel_right₀ z hden_pos.ne'
  exact ⟨hsurj, hcont, hopen⟩

/-- Non-symmetry witness: fixing the basepoint `divergentSection x` and varying target fibers
`divergentQuotient ⁻¹' {y}` and `divergentQuotient ⁻¹' {z}` can violate the triangle-difference
bound `infDist (φ x) (π⁻¹(y)) - infDist (φ x) (π⁻¹(z)) ≤ dist (φ y) (φ z)`. -/
theorem exists_dist_lt_infDist_sub_infDist_divergentSection :
    ∃ x y z : ℝ,
      dist (divergentSection y) (divergentSection z) <
        Metric.infDist (divergentSection x) (divergentQuotient ⁻¹' {y}) -
          Metric.infDist (divergentSection x) (divergentQuotient ⁻¹' {z}) := by
  refine ⟨10, 0, 1, ?_⟩
  have h_sec : dist (divergentSection 0) (divergentSection 1) = 1 := by
    rw [eucl2_dist_eq]
    simp [divergentSection]
  have h_inf0 : 10 ≤ Metric.infDist (divergentSection 10) (divergentQuotient ⁻¹' {0}) := by
    refine (Metric.le_infDist
      ⟨divergentSection 0, isFiberSection_divergentSection.mem_preimage 0⟩).mpr fun p hp ↦ ?_
    have hp0 : p 0 = 0 := by
      have hp_eq : p 0 / (1 + p 1 ^ 2) = 0 := hp
      have hden : 1 + p 1 ^ 2 ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hp_eq).resolve_right hden
    have hle : |divergentSection 10 0 - p 0| ≤ dist (divergentSection 10) p :=
      eucl2_abs_first_sub_le_dist (divergentSection 10) p
    simpa [divergentSection, hp0] using hle
  have h_inf1 : Metric.infDist (divergentSection 10) (divergentQuotient ⁻¹' {1}) ≤ 3 := by
    let p : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![10, 3]
    have hp_mem : p ∈ divergentQuotient ⁻¹' {1} := by
      change divergentQuotient p = 1
      simp only [divergentQuotient, p, WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hp_dist : dist (divergentSection 10) p = 3 := by
      rw [eucl2_dist_eq]
      simp [divergentSection, p]
    exact (Metric.infDist_le_dist_of_mem hp_mem).trans_eq hp_dist
  linarith

end Witnesses

end PaperLib.Metric

end
