module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Probability.Distributions.MultivariateT.Basic

import Mathlib.Analysis.Convex.Radon
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# Tukey Halfspace Depth, Central Regions, and Rado's Measure-Theoretic Centerpoint Theorem

This module develops Tukey's halfspace (location) depth and its associated central regions for Borel
measures on finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Closed halfspaces and hyperplane-atomless laws**: `MeasureTheory.Measure.IsClosedHalfspace`
   (closedness, Borel measurability, convexity) and `MeasureTheory.Measure.IsHyperplaneAtomless`
   (singleton atomlessness, atomlessness of nondegenerate linear projections, invariance under
   translations and continuous linear equivalences, sufficient condition from absolute continuity
   with respect to Lebesgue `volume`, and instantiations on standard Gaussian, nondegenerate
   multivariate Gaussian, and nondegenerate multivariate Student-$t$ distributions).
2. **Tukey halfspace depth and central regions**: `MeasureTheory.Measure.halfspaceDepth` and
   `MeasureTheory.Measure.halfspaceCentralRegion`, unit-sphere representation
   `halfspaceDepth_eq_sInf_sphere`, directional upper bounds, range bounds `[0, 1]` and `[0, 1/2]`
   under hyperplane atomlessness, affine invariance under invertible continuous linear maps and
   translations, the Tukey–Liu intersection identity `halfspaceCentralRegion_eq_sInter_gt`,
   convexity and closedness of central regions, quasi-concavity, ray monotonicity from global depth
   maximizers, upper semicontinuity, and vanishing at infinity (`Bornology.cobounded` and rays).
3. **Continuity, minimizing directions, boundary, and central symmetry**: under hyperplane
   atomlessness on probability measures, attainment of a minimizing unit normal on the sphere,
   continuity of `halfspaceDepth`, strict positivity and exact level-set boundary identification
   `frontier (μ.halfspaceCentralRegion α) = {x | μ.halfspaceDepth x = α}` under full support, and
   exact median depth `1 / 2` under reflection symmetry `μ.map (fun y ↦ 2 • m - y) = μ`.
4. **Global median existence and Rado's centerpoint theorem**: attainment of a global depth
   maximizer for every probability measure on a nonempty Euclidean space and Rado's sharp universal
   lower bound `1 / (Fintype.card ι + 1)` via Helly's theorem for compact convex sets.
5. **Planar Gaussian benchmarks**: exact depth `1 / 2` at the origin and strict sub-median decay on
   `EuclideanSpace ℝ (Fin 2)` under `ProbabilityTheory.stdGaussian`.

## Main declarations

* `MeasureTheory.Measure.IsClosedHalfspace`, `MeasureTheory.Measure.isClosedHalfspace_def`,
  `MeasureTheory.Measure.isClosedHalfspace_iff`, `MeasureTheory.Measure.IsClosedHalfspace.isClosed`,
  `MeasureTheory.Measure.IsClosedHalfspace.measurableSet`,
  `MeasureTheory.Measure.IsClosedHalfspace.convex`.
* `MeasureTheory.Measure.IsHyperplaneAtomless`, `MeasureTheory.Measure.isHyperplaneAtomless_def`,
  `MeasureTheory.Measure.isHyperplaneAtomless_iff`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.noAtoms`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.noAtoms_map_inner`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.map_add_right`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.map_continuousLinearEquiv`,
  `MeasureTheory.Measure.isHyperplaneAtomless_of_absolutelyContinuous_volume`,
  `MeasureTheory.Measure.isHyperplaneAtomless_stdGaussian`,
  `MeasureTheory.Measure.isHyperplaneAtomless_multivariateGaussian_of_posDef`,
  `MeasureTheory.Measure.isHyperplaneAtomless_multivariateTMeasure_of_posDef`.
* `MeasureTheory.Measure.halfspaceDepth`, `MeasureTheory.Measure.halfspaceDepth_def`,
  `MeasureTheory.Measure.halfspaceCentralRegion`,
  `MeasureTheory.Measure.halfspaceCentralRegion_def`,
  `MeasureTheory.Measure.mem_halfspaceCentralRegion_iff`,
  `MeasureTheory.Measure.halfspaceCentralRegion_antitone`,
  `MeasureTheory.Measure.halfspaceDepth_eq_sInf_sphere`,
  `MeasureTheory.Measure.halfspaceDepth_le_measureReal_halfspace`,
  `MeasureTheory.Measure.halfspaceDepth_le_measureReal_halfspace_of_norm_eq_one`,
  `MeasureTheory.Measure.le_measureReal_halfspace_of_mem_halfspaceCentralRegion`,
  `MeasureTheory.Measure.halfspaceDepth_nonneg`, `MeasureTheory.Measure.halfspaceDepth_le_one`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.halfspaceDepth_le_half`,
  `MeasureTheory.Measure.halfspaceDepth_map_affine`,
  `MeasureTheory.Measure.halfspaceDepth_map_add_right`,
  `MeasureTheory.Measure.halfspaceCentralRegion_map_affine`,
  `MeasureTheory.Measure.halfspaceCentralRegion_map_add_right`,
  `MeasureTheory.Measure.halfspaceCentralRegion_eq_sInter_gt`,
  `MeasureTheory.Measure.convex_halfspaceCentralRegion`,
  `MeasureTheory.Measure.isClosed_halfspaceCentralRegion`,
  `MeasureTheory.Measure.min_halfspaceDepth_le`,
  `MeasureTheory.Measure.halfspaceDepth_antitone_ray`,
  `MeasureTheory.Measure.upperSemicontinuous_halfspaceDepth`,
  `MeasureTheory.Measure.tendsto_halfspaceDepth_cobounded`,
  `MeasureTheory.Measure.tendsto_halfspaceDepth_smul_atTop`.
* `MeasureTheory.Measure.IsHyperplaneAtomless.exists_sphere_halfspaceDepth_eq`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.continuous_halfspaceDepth`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.halfspaceDepth_pos`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.frontier_halfspaceCentralRegion_eq`,
  `MeasureTheory.Measure.IsHyperplaneAtomless.halfspaceDepth_eq_half_of_map_reflect`.
* `MeasureTheory.Measure.exists_isMaxOn_halfspaceDepth`,
  `MeasureTheory.Measure.IsMaxOn.halfspaceDepth_ge_inv_card_add_one`,
  `MeasureTheory.Measure.exists_halfspaceDepth_ge_inv_card_add_one`.
* `MeasureTheory.Measure.halfspaceDepth_stdGaussian_zero`,
  `MeasureTheory.Measure.halfspaceDepth_stdGaussian_fin_two_zero`,
  `MeasureTheory.Measure.exists_halfspaceDepth_stdGaussian_lt_half`,
  `MeasureTheory.Measure.exists_halfspaceDepth_stdGaussian_fin_two_pos_and_lt_half`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory.Measure

/-! ### 1. Closed Halfspaces and Hyperplane-Atomless Laws -/

section ClosedHalfspace

variable {ι : Type*} [Fintype ι]

/-- A subset `H` of `EuclideanSpace ℝ ι` is a closed affine halfspace if there exist a nonzero
normal vector `u ≠ 0` and a threshold `c : ℝ` such that `H = {y | c ≤ ⟪u, y⟫_ℝ}`. -/
def IsClosedHalfspace (H : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ u : EuclideanSpace ℝ ι, u ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ ⟪u, y⟫_ℝ}

/-- Definitional unfolding of `IsClosedHalfspace`. -/
theorem isClosedHalfspace_def (H : Set (EuclideanSpace ℝ ι)) :
    IsClosedHalfspace H = (∃ u : EuclideanSpace ℝ ι, u ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ ⟪u, y⟫_ℝ}) := by
  rfl

/-- Characterization of `IsClosedHalfspace` by a nonzero normal vector and real threshold. -/
@[simp, grind =]
theorem isClosedHalfspace_iff {H : Set (EuclideanSpace ℝ ι)} :
    IsClosedHalfspace H ↔ ∃ u : EuclideanSpace ℝ ι, u ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ ⟪u, y⟫_ℝ} := by
  rfl

/-- Every closed halfspace in `EuclideanSpace ℝ ι` is topologically closed. -/
theorem IsClosedHalfspace.isClosed {H : Set (EuclideanSpace ℝ ι)} (hH : IsClosedHalfspace H) :
    IsClosed H := by
  obtain ⟨u, _, c, rfl⟩ := hH
  exact isClosed_le continuous_const (by fun_prop)

/-- Every closed halfspace in `EuclideanSpace ℝ ι` is Borel measurable. -/
theorem IsClosedHalfspace.measurableSet {H : Set (EuclideanSpace ℝ ι)} (hH : IsClosedHalfspace H) :
    MeasurableSet H :=
  hH.isClosed.measurableSet

/-- Every closed halfspace in `EuclideanSpace ℝ ι` is convex over `ℝ`. -/
theorem IsClosedHalfspace.convex {H : Set (EuclideanSpace ℝ ι)} (hH : IsClosedHalfspace H) :
    Convex ℝ H := by
  obtain ⟨u, _, c, rfl⟩ := hH
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := add_mul a b c
    _ ≤ a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma adjoint_ne_zero_of_ne_zero (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint u ≠ 0 := by
  intro hadj
  have h1 : ⟪(L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint u, L.symm u⟫_ℝ =
      ⟪u, u⟫_ℝ := by
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj, inner_zero_left] at h1
  exact hu (inner_self_eq_zero.mp h1.symm)

private lemma isClosedHalfspace_preimage_affine {H : Set (EuclideanSpace ℝ ι)}
    (hH : IsClosedHalfspace H) (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) :
    IsClosedHalfspace ((fun y ↦ L y + b) ⁻¹' H) := by
  obtain ⟨u, hu, c, rfl⟩ := hH
  refine ⟨(L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint u,
    adjoint_ne_zero_of_ne_zero L hu, c - ⟪u, b⟫_ℝ, ?_⟩
  ext y
  simp only [mem_preimage, Set.mem_ofPred_eq, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, sub_le_iff_le_add]

end ClosedHalfspace

section IsHyperplaneAtomless

variable {ι : Type*} [Fintype ι]

/-- A Borel measure `μ` on `EuclideanSpace ℝ ι` is hyperplane-atomless if every affine hyperplane
`{x | ⟪u, x⟫_ℝ = t}` (`u ≠ 0`) has `μ`-measure zero. -/
def IsHyperplaneAtomless (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → ∀ t : ℝ, μ {x | ⟪u, x⟫_ℝ = t} = 0

/-- Definitional unfolding of `IsHyperplaneAtomless`. -/
theorem isHyperplaneAtomless_def (μ : Measure (EuclideanSpace ℝ ι)) :
    μ.IsHyperplaneAtomless =
      (∀ u : EuclideanSpace ℝ ι, u ≠ 0 → ∀ t : ℝ, μ {x | ⟪u, x⟫_ℝ = t} = 0) := by
  rfl

/-- Characterization of `IsHyperplaneAtomless` via vanishing mass on every affine hyperplane. -/
@[simp, grind =]
theorem isHyperplaneAtomless_iff {μ : Measure (EuclideanSpace ℝ ι)} :
    μ.IsHyperplaneAtomless ↔
      ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → ∀ t : ℝ, μ {x | ⟪u, x⟫_ℝ = t} = 0 := by
  rfl

private lemma nonempty_subtype_sphere_one [Nonempty ι] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i 1, by simp⟩⟩

private lemma coe_sphere_ne_zero (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    (u : EuclideanSpace ℝ ι) ≠ 0 := by
  have hnorm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
  intro h0
  simp [h0] at hnorm

/-- Every hyperplane-atomless measure on a nonempty Euclidean space has no singleton atoms. -/
theorem IsHyperplaneAtomless.noAtoms [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ.IsHyperplaneAtomless) : NullSingletonClass μ := by
  obtain ⟨u⟩ := nonempty_subtype_sphere_one (ι := ι)
  refine ⟨fun x ↦ measure_mono_null (fun y hy ↦ ?_)
    (hμ u (coe_sphere_ne_zero u) ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)⟩
  rw [mem_singleton_iff.mp hy]
  rfl

/-- Under a hyperplane-atomless measure, the pushforward along any nonzero inner-product linear
functional `x ↦ ⟪u, x⟫_ℝ` has no singleton atoms on `ℝ`. -/
theorem IsHyperplaneAtomless.noAtoms_map_inner {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ.IsHyperplaneAtomless) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    NullSingletonClass (μ.map (fun x ↦ ⟪u, x⟫_ℝ)) := by
  refine ⟨fun t ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  exact hμ u hu t

/-- Hyperplane atomlessness is preserved under right translation `x ↦ x + b`. -/
theorem IsHyperplaneAtomless.map_add_right {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ.IsHyperplaneAtomless) (b : EuclideanSpace ℝ ι) :
    (μ.map (fun x ↦ x + b)).IsHyperplaneAtomless := by
  intro u hu t
  have hm : MeasurableSet {y : EuclideanSpace ℝ ι | ⟪u, y⟫_ℝ = t} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.map_apply (by fun_prop) hm]
  have hpre : (fun x : EuclideanSpace ℝ ι ↦ x + b) ⁻¹' {y | ⟪u, y⟫_ℝ = t} =
      {x | ⟪u, x⟫_ℝ = t - ⟪u, b⟫_ℝ} := by
    ext x
    simp [inner_add_right, eq_sub_iff_add_eq]
  rw [hpre]
  exact hμ u hu (t - ⟪u, b⟫_ℝ)

/-- Hyperplane atomlessness is preserved under any continuous linear equivalence. -/
theorem IsHyperplaneAtomless.map_continuousLinearEquiv {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ.IsHyperplaneAtomless) (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    (μ.map L).IsHyperplaneAtomless := by
  intro u hu t
  have hm : MeasurableSet {y : EuclideanSpace ℝ ι | ⟪u, y⟫_ℝ = t} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.map_apply L.continuous.measurable hm]
  have hpre : L ⁻¹' {y : EuclideanSpace ℝ ι | ⟪u, y⟫_ℝ = t} =
      {x | ⟪(L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint u, x⟫_ℝ = t} := by
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hpre]
  exact hμ _ (adjoint_ne_zero_of_ne_zero L hu) t

/-- Every measure absolutely continuous with respect to Lebesgue `volume` on `EuclideanSpace ℝ ι`
is hyperplane-atomless. -/
theorem isHyperplaneAtomless_of_absolutelyContinuous_volume {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ ≪ (volume : Measure (EuclideanSpace ℝ ι))) : μ.IsHyperplaneAtomless := by
  intro u hu t
  apply hμ
  let x₀ : EuclideanSpace ℝ ι := (t / ‖u‖ ^ 2) • u
  let p : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (innerSL ℝ u).toLinearMap
  let A : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' x₀ p
  have hx₀ : ⟪u, x₀⟫_ℝ = t := by
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    simp [x₀, real_inner_smul_right, div_mul_cancel₀ t hnorm]
  have hset : {x : EuclideanSpace ℝ ι | ⟪u, x⟫_ℝ = t} = (A : Set (EuclideanSpace ℝ ι)) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right, hx₀,
      sub_eq_zero, A, p]
  have hAtop : A ≠ ⊤ := by
    intro htop
    have hmem : x₀ + u ∈ A := htop ▸ AffineSubspace.mem_top ℝ _ (x₀ + u)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left] at hmem
    have hu0 : ⟪u, u⟫_ℝ = 0 := by simpa [p] using hmem
    exact hu (inner_self_eq_zero.mp hu0)
  rw [hset]
  exact Measure.addHaar_affineSubspace volume A hAtop

/-- The standard Gaussian measure `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)` is
hyperplane-atomless. -/
theorem isHyperplaneAtomless_stdGaussian :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).IsHyperplaneAtomless := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact isHyperplaneAtomless_of_absolutelyContinuous_volume (withDensity_absolutelyContinuous _ _)

/-- Every multivariate Gaussian measure `ProbabilityTheory.multivariateGaussian m S` with
positive-definite covariance `S` is hyperplane-atomless. -/
theorem isHyperplaneAtomless_multivariateGaussian_of_posDef [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (ProbabilityTheory.multivariateGaussian m S).IsHyperplaneAtomless := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  exact isHyperplaneAtomless_of_absolutelyContinuous_volume (withDensity_absolutelyContinuous _ _)

/-- Every multivariate Student-$t$ measure `TauCeti.Probability.multivariateTMeasure m S ν` with
positive degrees of freedom `0 < ν` and positive-definite scale matrix `S` is
hyperplane-atomless. -/
theorem isHyperplaneAtomless_multivariateTMeasure_of_posDef [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {ν : ℝ} (hν : 0 < ν) (hS : S.PosDef) :
    (TauCeti.Probability.multivariateTMeasure m S ν).IsHyperplaneAtomless := by
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity m hν hS]
  exact isHyperplaneAtomless_of_absolutelyContinuous_volume (withDensity_absolutelyContinuous _ _)

end IsHyperplaneAtomless

/-! ### 2. Tukey Halfspace Depth, Central Regions, Affine Invariance, and Convexity -/

section BasicDepth

variable {ι : Type*} [Fintype ι]

/-- Tukey's halfspace depth of `x : EuclideanSpace ℝ ι` with respect to a measure `μ`, defined as
the infimum of `μ.real H` over all closed affine halfspaces `H` containing `x`. -/
noncomputable def halfspaceDepth (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  sInf ((fun H ↦ μ.real H) '' {H | IsClosedHalfspace H ∧ x ∈ H})

/-- Definitional unfolding of `MeasureTheory.Measure.halfspaceDepth`. -/
theorem halfspaceDepth_def (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x = sInf ((fun H ↦ μ.real H) '' {H | IsClosedHalfspace H ∧ x ∈ H}) := by
  rfl

/-- The `α`-central (trimmed depth) region `{x | α ≤ μ.halfspaceDepth x}` of a measure `μ`. -/
def halfspaceCentralRegion (μ : Measure (EuclideanSpace ℝ ι)) (α : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | α ≤ μ.halfspaceDepth x}

/-- Definitional unfolding of `MeasureTheory.Measure.halfspaceCentralRegion`. -/
theorem halfspaceCentralRegion_def (μ : Measure (EuclideanSpace ℝ ι)) (α : ℝ) :
    μ.halfspaceCentralRegion α = {x | α ≤ μ.halfspaceDepth x} := by
  rfl

/-- Membership in `μ.halfspaceCentralRegion α` holds iff `α ≤ μ.halfspaceDepth x`. -/
@[simp, grind =]
theorem mem_halfspaceCentralRegion_iff {μ : Measure (EuclideanSpace ℝ ι)} {α : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ μ.halfspaceCentralRegion α ↔ α ≤ μ.halfspaceDepth x := by
  rfl

/-- Halfspace central regions are nested antitonic in the depth level `α`. -/
theorem halfspaceCentralRegion_antitone (μ : Measure (EuclideanSpace ℝ ι)) :
    Antitone μ.halfspaceCentralRegion :=
  fun _ _ hαβ _ hx ↦ hαβ.trans (mem_halfspaceCentralRegion_iff.mp hx)

private lemma bddBelow_halfspaceDepth_image (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    BddBelow ((fun H ↦ μ.real H) '' {H | IsClosedHalfspace H ∧ x ∈ H}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩

private lemma isClosedHalfspace_sub_nonneg {u : EuclideanSpace ℝ ι} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    IsClosedHalfspace {y | 0 ≤ ⟪u, y - x⟫_ℝ} ∧ x ∈ {y | 0 ≤ ⟪u, y - x⟫_ℝ} := by
  refine ⟨⟨u, hu, ⟪u, x⟫_ℝ, ?_⟩, by simp⟩
  ext y
  simp [inner_sub_right]

/-- Tukey halfspace depth is bounded above by the real mass of any closed halfspace through `x`
with nonzero normal `u`. -/
theorem halfspaceDepth_le_measureReal_halfspace (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    μ.halfspaceDepth x ≤ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
  csInf_le (bddBelow_halfspaceDepth_image μ x)
    ⟨{y | 0 ≤ ⟪u, y - x⟫_ℝ}, isClosedHalfspace_sub_nonneg hu x, rfl⟩

/-- Tukey halfspace depth is bounded above by the real mass of any closed halfspace through `x`
with unit normal `‖u‖ = 1`. -/
theorem halfspaceDepth_le_measureReal_halfspace_of_norm_eq_one (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    μ.halfspaceDepth x ≤ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
  μ.halfspaceDepth_le_measureReal_halfspace x (by intro h0; simp [h0] at hu)

/-- Every point `x` in the `α`-central region satisfies `α ≤ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ}` for
every nonzero direction `u`. -/
theorem le_measureReal_halfspace_of_mem_halfspaceCentralRegion {μ : Measure (EuclideanSpace ℝ ι)}
    {α : ℝ} {x u : EuclideanSpace ℝ ι} (hx : x ∈ μ.halfspaceCentralRegion α) (hu : u ≠ 0) :
    α ≤ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
  (mem_halfspaceCentralRegion_iff.mp hx).trans (μ.halfspaceDepth_le_measureReal_halfspace x hu)

/-- Tukey halfspace depth is everywhere nonnegative. -/
theorem halfspaceDepth_nonneg (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    0 ≤ μ.halfspaceDepth x :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg)

/-- **Affine invariance of Tukey halfspace depth**: pushing `μ` forward by an invertible affine map
`y ↦ L y + b` preserves halfspace depth at `L x + b`. -/
theorem halfspaceDepth_map_affine (μ : Measure (EuclideanSpace ℝ ι))
    (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b x : EuclideanSpace ℝ ι) :
    (μ.map (fun y ↦ L y + b)).halfspaceDepth (L x + b) = μ.halfspaceDepth x := by
  rw [halfspaceDepth_def, halfspaceDepth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨H, ⟨hH, hxH⟩, rfl⟩
    refine ⟨(fun y ↦ L y + b) ⁻¹' H, ⟨isClosedHalfspace_preimage_affine hH L b, hxH⟩, ?_⟩
    dsimp only
    simp_rw [measureReal_def]
    rw [Measure.map_apply (by fun_prop) hH.measurableSet]
  · rintro ⟨H', ⟨hH', hxH'⟩, rfl⟩
    let H : Set (EuclideanSpace ℝ ι) := (fun z ↦ L.symm z + -L.symm b) ⁻¹' H'
    have hH : IsClosedHalfspace H := isClosedHalfspace_preimage_affine hH' L.symm (-L.symm b)
    have hpre : (fun y ↦ L y + b) ⁻¹' H = H' := by
      ext y
      simp [H]
    have hxH : L x + b ∈ H := by
      change x ∈ (fun y ↦ L y + b) ⁻¹' H
      rwa [hpre]
    refine ⟨H, ⟨hH, hxH⟩, ?_⟩
    dsimp only
    simp_rw [measureReal_def]
    rw [Measure.map_apply (by fun_prop) hH.measurableSet, hpre]

/-- Translation invariance of Tukey halfspace depth under `y ↦ y + b`. -/
theorem halfspaceDepth_map_add_right (μ : Measure (EuclideanSpace ℝ ι))
    (b x : EuclideanSpace ℝ ι) :
    (μ.map (fun y ↦ y + b)).halfspaceDepth (x + b) = μ.halfspaceDepth x :=
  halfspaceDepth_map_affine μ (ContinuousLinearEquiv.refl ℝ _) b x

/-- **Affine equivariance of halfspace central regions**: pushing `μ` forward by `y ↦ L y + b`
maps the `α`-central region to `(fun x ↦ L x + b) '' μ.halfspaceCentralRegion α`. -/
theorem halfspaceCentralRegion_map_affine (μ : Measure (EuclideanSpace ℝ ι))
    (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) (α : ℝ) :
    (μ.map (fun y ↦ L y + b)).halfspaceCentralRegion α =
      (fun x ↦ L x + b) '' μ.halfspaceCentralRegion α := by
  ext z
  constructor
  · intro hz
    refine ⟨L.symm (z - b), ?_, by simp⟩
    rw [mem_halfspaceCentralRegion_iff, ← halfspaceDepth_map_affine μ L b (L.symm (z - b))]
    simpa using hz
  · rintro ⟨x, hx, rfl⟩
    simpa [halfspaceDepth_map_affine] using hx

/-- Translation equivariance of halfspace central regions under `y ↦ y + b`. -/
theorem halfspaceCentralRegion_map_add_right (μ : Measure (EuclideanSpace ℝ ι))
    (b : EuclideanSpace ℝ ι) (α : ℝ) :
    (μ.map (fun y ↦ y + b)).halfspaceCentralRegion α =
      (fun x ↦ x + b) '' μ.halfspaceCentralRegion α :=
  halfspaceCentralRegion_map_affine μ (ContinuousLinearEquiv.refl ℝ _) b α

private lemma measureReal_halfspace_add_neg_eq_one {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} + μ.real {y | 0 ≤ ⟪-u, y - x⟫_ℝ} = 1 := by
  let Hpos : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪u, y - x⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪-u, y - x⟫_ℝ}
  have hHneg_meas : MeasurableSet Hneg :=
    (isClosedHalfspace_sub_nonneg (neg_ne_zero.mpr hu) x).1.measurableSet
  have hunion : Hpos ∪ Hneg = Set.univ := by
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true, Hpos, Hneg, inner_neg_left,
      Left.nonneg_neg_iff]
    exact le_total 0 ⟪u, y - x⟫_ℝ
  have hinter : μ.real (Hpos ∩ Hneg) = 0 := by
    have h_eq : Hpos ∩ Hneg = {y | ⟪u, y⟫_ℝ = ⟪u, x⟫_ℝ} := by
      ext y
      simp only [mem_inter_iff, Set.mem_ofPred_eq, Hpos, Hneg, inner_neg_left, inner_sub_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [measureReal_def, h_eq, hμ u hu ⟪u, x⟫_ℝ, ENNReal.toReal_zero]
  have hsum := measureReal_union_add_inter (μ := μ) (s := Hpos) hHneg_meas
  rw [hunion, probReal_univ, hinter, add_zero] at hsum
  exact hsum.symm

end BasicDepth

section NonemptyDepth

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Unit-sphere representation of Tukey halfspace depth**: on a nonempty Euclidean space,
`μ.halfspaceDepth x` equals the infimum of `μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ}` as `u` ranges over the
unit sphere `Metric.sphere 0 1`. -/
theorem halfspaceDepth_eq_sInf_sphere (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x =
      sInf ((fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        μ.real {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ}) '' Set.univ) := by
  let S := (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
    μ.real {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ}) '' Set.univ
  obtain ⟨u₀⟩ := nonempty_subtype_sphere_one (ι := ι)
  have hS_ne : S.Nonempty := ⟨_, ⟨u₀, mem_univ u₀, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
  apply le_antisymm
  · refine le_csInf hS_ne ?_
    rintro _ ⟨u, _, rfl⟩
    exact μ.halfspaceDepth_le_measureReal_halfspace x (coe_sphere_ne_zero u)
  · by_cases hfin : μ Set.univ < ⊤
    · have hfin_inst : IsFiniteMeasure μ := ⟨hfin⟩
      have hH_ne : ((fun H ↦ μ.real H) '' {H | IsClosedHalfspace H ∧ x ∈ H}).Nonempty :=
        ⟨_, ⟨{y | 0 ≤ ⟪(u₀ : EuclideanSpace ℝ ι), y - x⟫_ℝ},
          isClosedHalfspace_sub_nonneg (coe_sphere_ne_zero u₀) x, rfl⟩⟩
      refine le_csInf hH_ne ?_
      rintro _ ⟨H, ⟨⟨u, hu, c, rfl⟩, hxH⟩, rfl⟩
      simp only [Set.mem_ofPred_eq] at hxH
      have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
        ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hv_mem : μ.real {y | 0 ≤ ⟪(v : EuclideanSpace ℝ ι), y - x⟫_ℝ} ∈ S :=
        ⟨v, mem_univ v, rfl⟩
      refine (csInf_le hS_bdd hv_mem).trans (measureReal_mono fun y hy ↦ ?_)
      simp only [Set.mem_ofPred_eq, v, real_inner_smul_left] at hy ⊢
      have hux : 0 ≤ ⟪u, y - x⟫_ℝ := nonneg_of_mul_nonneg_right hy (inv_pos.mpr hnorm_pos)
      rw [inner_sub_right] at hux
      linarith
    · have huniv_top : μ Set.univ = ⊤ := top_unique (not_lt.mp hfin)
      let u₁ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨-(u₀ : EuclideanSpace ℝ ι), by simp⟩
      have hcov : (Set.univ : Set (EuclideanSpace ℝ ι)) ⊆
          {y | 0 ≤ ⟪(u₀ : EuclideanSpace ℝ ι), y - x⟫_ℝ} ∪
            {y | 0 ≤ ⟪(u₁ : EuclideanSpace ℝ ι), y - x⟫_ℝ} := by
        intro y _
        rcases le_total 0 ⟪(u₀ : EuclideanSpace ℝ ι), y - x⟫_ℝ with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [u₁, inner_neg_left] using h)
      have htop_sum :
          μ {y | 0 ≤ ⟪(u₀ : EuclideanSpace ℝ ι), y - x⟫_ℝ} +
            μ {y | 0 ≤ ⟪(u₁ : EuclideanSpace ℝ ι), y - x⟫_ℝ} = ⊤ :=
        top_unique <| huniv_top ▸ (measure_mono hcov).trans (measure_union_le _ _)
      rcases ENNReal.add_eq_top.mp htop_sum with h0 | h1
      · have hmem0 : (0 : ℝ) ∈ S := ⟨u₀, mem_univ u₀, by simp [measureReal_def, h0]⟩
        exact (csInf_le hS_bdd hmem0).trans (μ.halfspaceDepth_nonneg x)
      · have hmem1 : (0 : ℝ) ∈ S := ⟨u₁, mem_univ u₁, by simp [measureReal_def, h1]⟩
        exact (csInf_le hS_bdd hmem1).trans (μ.halfspaceDepth_nonneg x)

/-- Under a probability measure on a nonempty Euclidean space, halfspace depth is at most `1`. -/
theorem halfspaceDepth_le_one (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x ≤ 1 := by
  obtain ⟨u⟩ := nonempty_subtype_sphere_one (ι := ι)
  exact (μ.halfspaceDepth_le_measureReal_halfspace x (coe_sphere_ne_zero u)).trans
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

/-- Under a hyperplane-atomless probability measure on a nonempty Euclidean space, halfspace depth
never exceeds `1 / 2`. -/
theorem IsHyperplaneAtomless.halfspaceDepth_le_half {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x ≤ 1 / 2 := by
  obtain ⟨u⟩ := nonempty_subtype_sphere_one (ι := ι)
  have hu : (u : EuclideanSpace ℝ ι) ≠ 0 := coe_sphere_ne_zero u
  have h1 := μ.halfspaceDepth_le_measureReal_halfspace x hu
  have h2 := μ.halfspaceDepth_le_measureReal_halfspace x (neg_ne_zero.mpr hu)
  have hsum := measureReal_halfspace_add_neg_eq_one hμ hu x
  linarith

/-- **Tukey–Liu halfspace intersection representation**: for any probability measure `μ` on a
nonempty Euclidean space and any `α : ℝ`, the `α`-central region equals the intersection of all
closed halfspaces `H` of mass strictly greater than `1 - α`. -/
theorem halfspaceCentralRegion_eq_sInter_gt (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) :
    μ.halfspaceCentralRegion α = ⋂₀ {H | IsClosedHalfspace H ∧ 1 - α < μ.real H} := by
  ext x
  simp only [mem_halfspaceCentralRegion_iff, mem_sInter, Set.mem_ofPred_eq]
  constructor
  · rintro hα H ⟨⟨u, hu, c, rfl⟩, hmass⟩
    simp only [Set.mem_ofPred_eq]
    by_contra hx
    have hlt : ⟪u, x⟫_ℝ < c := not_le.mp hx
    let H' : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪-u, y - x⟫_ℝ}
    have hα' : α ≤ μ.real H' :=
      hα.trans (μ.halfspaceDepth_le_measureReal_halfspace x (neg_ne_zero.mpr hu))
    have hdisj : Disjoint {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ} H' := by
      rw [Set.disjoint_left]
      intro y hyc hy'
      simp only [Set.mem_ofPred_eq, inner_neg_left, inner_sub_right, H'] at hyc hy'
      linarith
    have hH'_meas : MeasurableSet H' :=
      (isClosedHalfspace_sub_nonneg (neg_ne_zero.mpr hu) x).1.measurableSet
    have hunion : μ.real {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ} + μ.real H' ≤ 1 := by
      rw [← measureReal_union hdisj hH'_meas]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    linarith
  · intro hmem
    obtain ⟨u₀⟩ := nonempty_subtype_sphere_one (ι := ι)
    have hne : ((fun H ↦ μ.real H) '' {H | IsClosedHalfspace H ∧ x ∈ H}).Nonempty :=
      ⟨_, ⟨{y | 0 ≤ ⟪(u₀ : EuclideanSpace ℝ ι), y - x⟫_ℝ},
        isClosedHalfspace_sub_nonneg (coe_sphere_ne_zero u₀) x, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨H', ⟨hH', hxH'⟩, rfl⟩
    obtain ⟨u, hu, c, rfl⟩ := hH'
    simp only [Set.mem_ofPred_eq] at hxH'
    let G : ℕ → Set (EuclideanSpace ℝ ι) := fun n ↦
      {y | -(c - 1 / ((n : ℝ) + 1)) ≤ ⟪-u, y⟫_ℝ}
    have hG_half : ∀ n, IsClosedHalfspace (G n) := fun n ↦
      ⟨-u, neg_ne_zero.mpr hu, -(c - 1 / ((n : ℝ) + 1)), rfl⟩
    have hxG : ∀ n, x ∉ G n := by
      intro n hxn
      simp only [Set.mem_ofPred_eq, inner_neg_left, neg_le_neg_iff, G] at hxn
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hG_le : ∀ n, μ.real (G n) ≤ 1 - α := fun n ↦ by
      by_contra hgt
      exact hxG n (hmem (G n) ⟨hG_half n, not_le.mp hgt⟩)
    have hG_mono : Monotone G := by
      intro m n hmn y hy
      simp only [Set.mem_ofPred_eq, inner_neg_left, neg_le_neg_iff, G] at hy ⊢
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hG_union : (⋃ n, G n) = {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ}ᶜ := by
      ext y
      simp only [mem_iUnion, Set.mem_ofPred_eq, inner_neg_left, neg_le_neg_iff, mem_compl_iff,
        not_le, G]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨n, by linarith⟩
    have htend_enn : Tendsto (fun n ↦ μ (G n)) atTop
        (𝓝 (μ {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ}ᶜ)) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hG_mono
      rwa [hG_union] at h
    have htend_real : Tendsto (fun n ↦ μ.real (G n)) atTop
        (𝓝 (μ.real {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ}ᶜ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend_enn
    have hcompl_le : μ.real {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ}ᶜ ≤ 1 - α :=
      le_of_tendsto' htend_real hG_le
    have hH'_meas : MeasurableSet {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    rw [probReal_compl_eq_one_sub hH'_meas] at hcompl_le
    linarith

/-- Every halfspace central region of a probability measure on a nonempty Euclidean space is
convex. -/
theorem convex_halfspaceCentralRegion (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (α : ℝ) :
    Convex ℝ (μ.halfspaceCentralRegion α) := by
  rw [halfspaceCentralRegion_eq_sInter_gt]
  exact convex_sInter fun _ hH ↦ hH.1.convex

/-- Every halfspace central region of a probability measure on a nonempty Euclidean space is
topologically closed. -/
theorem isClosed_halfspaceCentralRegion (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (α : ℝ) :
    IsClosed (μ.halfspaceCentralRegion α) := by
  rw [halfspaceCentralRegion_eq_sInter_gt]
  exact isClosed_sInter fun _ hH ↦ hH.1.isClosed

/-- **Quasi-concavity of Tukey halfspace depth**: along any convex combination
`(1 - t) • x + t • z` (`0 ≤ t ≤ 1`), depth is at least
`min (μ.halfspaceDepth x) (μ.halfspaceDepth z)`. -/
theorem min_halfspaceDepth_le (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (x z : EuclideanSpace ℝ ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (μ.halfspaceDepth x) (μ.halfspaceDepth z) ≤ μ.halfspaceDepth ((1 - t) • x + t • z) :=
  mem_halfspaceCentralRegion_iff.mp <|
    convex_halfspaceCentralRegion μ (min (μ.halfspaceDepth x) (μ.halfspaceDepth z))
      (mem_halfspaceCentralRegion_iff.mpr (min_le_left _ _))
      (mem_halfspaceCentralRegion_iff.mpr (min_le_right _ _))
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- **Ray monotonicity of Tukey halfspace depth**: from any global depth maximizer `θ`, halfspace
depth is nonincreasing along every ray `t ↦ θ + t • v` for `t ∈ Set.Ici 0`. -/
theorem halfspaceDepth_antitone_ray {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {θ : EuclideanSpace ℝ ι} (hθ : IsMaxOn μ.halfspaceDepth Set.univ θ)
    (v : EuclideanSpace ℝ ι) :
    AntitoneOn (fun t : ℝ ↦ μ.halfspaceDepth (θ + t • v)) (Set.Ici 0) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [le_antisymm hst hs]
  · have hcomb : (1 - s / t) • θ + (s / t) • (θ + t • v) = θ + s • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ s ht_pos.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    have hq := μ.min_halfspaceDepth_le θ (θ + t • v) (div_nonneg hs ht_pos.le)
      (div_le_one_of_le₀ hst ht_pos.le)
    rw [hcomb, min_eq_right (hθ (mem_univ _))] at hq
    exact hq

/-- Tukey halfspace depth is upper semicontinuous for every probability measure on a nonempty
Euclidean space. -/
theorem upperSemicontinuous_halfspaceDepth (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    UpperSemicontinuous μ.halfspaceDepth := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro α
  have heq : μ.halfspaceDepth ⁻¹' Set.Ici α = μ.halfspaceCentralRegion α := by
    ext x
    simp
  rw [heq]
  exact μ.isClosed_halfspaceCentralRegion α

end NonemptyDepth

section VanishingAtInfinity

variable {ι : Type*} [Fintype ι]

private lemma tendsto_measureReal_compl_closedBall_nat (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) n)ᶜ) atTop (𝓝 0) := by
  have hball_mono : Monotone fun n : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ ι) n :=
    fun m n hmn ↦ Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
  have hball_union : (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ ι) n) = Set.univ := by
    ext y
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact ⟨⌈‖y‖⌉₊, Nat.le_ceil ‖y‖⟩
  have henn : Tendsto (fun n : ℕ ↦ μ (Metric.closedBall (0 : EuclideanSpace ℝ ι) n))
      atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hball_mono
    rwa [hball_union, measure_univ] at h
  have htend_ball : Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) n))
      atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp henn
  have heq : (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) n)ᶜ) =
      fun n : ℕ ↦ 1 - μ.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) n) := by
    ext n
    exact probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet
  rw [heq, show (0 : ℝ) = 1 - 1 by ring]
  exact tendsto_const_nhds.sub htend_ball

/-- For every probability measure on `EuclideanSpace ℝ ι`, Tukey halfspace depth vanishes at
infinity along the cobounded filter `Bornology.cobounded`. -/
theorem tendsto_halfspaceDepth_cobounded (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    Tendsto μ.halfspaceDepth (Bornology.cobounded (EuclideanSpace ℝ ι)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    ((tendsto_measureReal_compl_closedBall_nat μ).eventually (gt_mem_nhds hε)).exists
  change Bornology.IsCobounded {x : EuclideanSpace ℝ ι | dist (μ.halfspaceDepth x) 0 < ε}
  rw [← Bornology.isBounded_compl_iff]
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι)) (r := N)).subset ?_
  intro x hx
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnorm
  have hlt : (N : ℝ) < ‖x‖ := not_le.mp hnorm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    exact (Nat.cast_nonneg N).not_gt hlt
  have hsub : {y : EuclideanSpace ℝ ι | 0 ≤ ⟪x, y - x⟫_ℝ} ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) N)ᶜ := by
    intro y hy
    simp only [Set.mem_ofPred_eq, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at hy
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hcs : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖y‖ := by
      calc
        ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
        _ ≤ ⟪x, y⟫_ℝ := hy
        _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    exact hlt.trans_le (le_of_mul_le_mul_left hcs (norm_pos_iff.mpr hx0))
  have hdepth_le : μ.halfspaceDepth x ≤ μ.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) N)ᶜ :=
    (μ.halfspaceDepth_le_measureReal_halfspace x hx0).trans (measureReal_mono hsub)
  have hdist : dist (μ.halfspaceDepth x) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (μ.halfspaceDepth_nonneg x)]
    exact hdepth_le.trans_lt hN
  exact hx.not_gt hdist

/-- Along any nonzero ray `t ↦ t • x` (`x ≠ 0`), Tukey halfspace depth converges to `0` as
`t → +∞`. -/
theorem tendsto_halfspaceDepth_smul_atTop (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    Tendsto (fun t : ℝ ↦ μ.halfspaceDepth (t • x)) atTop (𝓝 0) := by
  refine (μ.tendsto_halfspaceDepth_cobounded).comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : ∀ᶠ t : ℝ in atTop, ‖t • x‖ = t * ‖x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_smul, Real.norm_of_nonneg ht]
  exact (tendsto_id.atTop_mul_const hpos).congr' (heq.mono fun _ h ↦ h.symm)

end VanishingAtInfinity

/-! ### 3. Continuity, Minimizing Directions, Boundary, and Central Symmetry -/

section HalfspaceSeqTendsto

variable {ι : Type*} [Fintype ι]

private lemma tendsto_measureReal_halfspace_of_tendsto {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless)
    {u_seq x_seq : ℕ → EuclideanSpace ℝ ι} {u x : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hu_seq : ∀ n, u_seq n ≠ 0)
    (hu_tend : Tendsto u_seq atTop (𝓝 u)) (hx_tend : Tendsto x_seq atTop (𝓝 x)) :
    Tendsto (fun n ↦ μ.real {y | 0 ≤ ⟪u_seq n, y - x_seq n⟫_ℝ}) atTop
      (𝓝 (μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ})) := by
  let A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Set (EuclideanSpace ℝ ι) :=
    fun v z ↦ {y | 0 ≤ ⟪v, y - z⟫_ℝ}
  have hA_meas : ∀ n, MeasurableSet (A (u_seq n) (x_seq n)) := fun n ↦
    (isClosedHalfspace_sub_nonneg (hu_seq n) (x_seq n)).1.measurableSet
  have hAp_meas : MeasurableSet (A u x) :=
    (isClosedHalfspace_sub_nonneg hu x).1.measurableSet
  have hfun : (fun n ↦ μ.real {y | 0 ≤ ⟪u_seq n, y - x_seq n⟫_ℝ}) =
      fun n ↦ ∫ y, (A (u_seq n) (x_seq n)).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    ext n
    exact (integral_indicator_one (hA_meas n)).symm
  rw [hfun, ← integral_indicator_one hAp_meas]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator (hA_meas n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun y ↦
      (norm_indicator_le_norm_self (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) y).trans (by norm_num)) ?_
  have hnull : μ {y : EuclideanSpace ℝ ι | ⟪u, y⟫_ℝ = ⟪u, x⟫_ℝ} = 0 := hμ u hu ⟪u, x⟫_ℝ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  simp only [mem_compl_iff, Set.mem_ofPred_eq] at hy
  have hinner_tend : Tendsto (fun n ↦ ⟪u_seq n, y - x_seq n⟫_ℝ) atTop (𝓝 ⟪u, y - x⟫_ℝ) :=
    Filter.Tendsto.inner hu_tend (tendsto_const_nhds.sub hx_tend)
  have hne : ⟪u, y - x⟫_ℝ ≠ 0 := by
    rw [inner_sub_right]
    exact sub_ne_zero.mpr hy
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ n in atTop, y ∉ A (u_seq n) (x_seq n) := by
      filter_upwards [hinner_tend.eventually (gt_mem_nhds hneg)] with n hn hmem
      exact not_le_of_gt hn hmem
    have hyp : y ∉ A u x := not_le_of_gt hneg
    rw [indicator_of_notMem hyp]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_notMem hn _).symm)
  · have hev : ∀ᶠ n in atTop, y ∈ A (u_seq n) (x_seq n) := by
      filter_upwards [hinner_tend.eventually (lt_mem_nhds hpos)] with n hn
      exact hn.le
    have hyp : y ∈ A u x := hpos.le
    rw [indicator_of_mem hyp]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)

end HalfspaceSeqTendsto

section ContinuityAndBoundary

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Attainment of a minimizing halfspace direction**: for a hyperplane-atomless probability
measure `μ`, at every `x` there exists a unit vector `u` on `Metric.sphere 0 1` attaining
`μ.halfspaceDepth x = μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ}`. -/
theorem IsHyperplaneAtomless.exists_sphere_halfspaceDepth_eq {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) (x : EuclideanSpace ℝ ι) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      μ.halfspaceDepth x = μ.real {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} := by
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  let f : EuclideanSpace ℝ ι → ℝ := fun u ↦ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ}
  have hf_cont : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq u hseq
    exact tendsto_measureReal_halfspace_of_tendsto hμ (coe_sphere_ne_zero u)
      (fun n ↦ coe_sphere_ne_zero (seq n))
      (continuous_subtype_val.continuousAt.tendsto.comp hseq) tendsto_const_nhds
  obtain ⟨u₀⟩ := nonempty_subtype_sphere_one (ι := ι)
  have hSne : S.Nonempty := ⟨u₀, u₀.2⟩
  obtain ⟨u, huS, hu_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn hSne hf_cont
  refine ⟨⟨u, huS⟩, ?_⟩
  rw [μ.halfspaceDepth_eq_sInf_sphere x]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
      ⟨⟨u, huS⟩, mem_univ _, rfl⟩
  · refine le_csInf ⟨f u, ⟨⟨u, huS⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    exact isMinOn_iff.mp hu_min v v.2

/-- **Continuity of Tukey halfspace depth**: for every hyperplane-atomless probability measure `μ`
on a nonempty Euclidean space, `μ.halfspaceDepth` is continuous. -/
theorem IsHyperplaneAtomless.continuous_halfspaceDepth {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) :
    Continuous μ.halfspaceDepth := by
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_,
    μ.upperSemicontinuous_halfspaceDepth⟩
  rw [← isSeqClosed_iff_isClosed]
  intro x_seq x hx_mem hx_tend
  choose u_seq hu_eq using fun n ↦ hμ.exists_sphere_halfspaceDepth_eq (x_seq n)
  obtain ⟨u, huS, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq
      (x := fun n ↦ (u_seq n : EuclideanSpace ℝ ι)) (fun n ↦ (u_seq n).2)
  have hu_ne : u ≠ 0 := coe_sphere_ne_zero ⟨u, huS⟩
  have hlim := tendsto_measureReal_halfspace_of_tendsto hμ hu_ne
    (fun k ↦ coe_sphere_ne_zero (u_seq (φ k))) hu_tend (hx_tend.comp hφ_mono.tendsto_atTop)
  have hle_seq : ∀ k,
      μ.real {y | 0 ≤ ⟪(u_seq (φ k) : EuclideanSpace ℝ ι), y - x_seq (φ k)⟫_ℝ} ≤ α :=
    fun k ↦ (hu_eq (φ k)).symm.trans_le (hx_mem (φ k))
  have hlim_le : μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} ≤ α := le_of_tendsto' hlim hle_seq
  exact (μ.halfspaceDepth_le_measureReal_halfspace x hu_ne).trans hlim_le

/-- Under a hyperplane-atomless probability measure with full topological support
`μ.support = Set.univ`, Tukey halfspace depth is strictly positive at every point. -/
theorem IsHyperplaneAtomless.halfspaceDepth_pos {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) (hsupp : μ.support = Set.univ)
    (x : EuclideanSpace ℝ ι) :
    0 < μ.halfspaceDepth x := by
  obtain ⟨u, hu_eq⟩ := hμ.exists_sphere_halfspaceDepth_eq x
  rw [hu_eq]
  have hinner_cont : Continuous (fun y : EuclideanSpace ℝ ι ↦
      ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ) := by fun_prop
  have hU_open : IsOpen {y : EuclideanSpace ℝ ι | 0 < ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} :=
    isOpen_lt continuous_const hinner_cont
  have hxU : x + (u : EuclideanSpace ℝ ι) ∈
      {y : EuclideanSpace ℝ ι | 0 < ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} := by
    have hnorm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
    simp [hnorm]
  have hmem_supp : x + (u : EuclideanSpace ℝ ι) ∈ μ.support := hsupp ▸ mem_univ _
  have hU_pos : 0 < μ {y : EuclideanSpace ℝ ι | 0 < ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} :=
    (Measure.mem_support_iff_forall _).mp hmem_supp _ (hU_open.mem_nhds hxU)
  have hle : μ {y : EuclideanSpace ℝ ι | 0 < ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} ≤
      μ {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} :=
    measure_mono fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      exact le_of_lt hy
  exact ENNReal.toReal_pos (hU_pos.trans_le hle).ne' (measure_ne_top μ _)

/-- **Exact level-set boundary of central regions**: for a hyperplane-atomless probability measure
`μ` with full support `μ.support = Set.univ`, the topological frontier of
`μ.halfspaceCentralRegion α` equals `{x | μ.halfspaceDepth x = α}` for every `α : ℝ`. -/
theorem IsHyperplaneAtomless.frontier_halfspaceCentralRegion_eq {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless) (hsupp : μ.support = Set.univ)
    (α : ℝ) :
    frontier (μ.halfspaceCentralRegion α) = {x | μ.halfspaceDepth x = α} := by
  ext x
  rw [frontier, Set.mem_sdiff, (μ.isClosed_halfspaceCentralRegion α).closure_eq,
    mem_halfspaceCentralRegion_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hge, hnot_int⟩
    have hopen : IsOpen {z : EuclideanSpace ℝ ι | α < μ.halfspaceDepth z} :=
      isOpen_lt continuous_const hμ.continuous_halfspaceDepth
    have hsub : {z : EuclideanSpace ℝ ι | α < μ.halfspaceDepth z} ⊆ μ.halfspaceCentralRegion α :=
      fun _ hz ↦ mem_halfspaceCentralRegion_iff.mpr (le_of_lt hz)
    have hle : μ.halfspaceDepth x ≤ α := by
      by_contra hgt
      exact hnot_int (interior_maximal hsub hopen (not_le.mp hgt))
    exact le_antisymm hle hge
  · intro heq
    refine ⟨heq.ge, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨u, hu_eq⟩ := hμ.exists_sphere_halfspaceDepth_eq x
    have hu_norm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
    let z : EuclideanSpace ℝ ι := x + (ε / 2) • (u : EuclideanSpace ℝ ι)
    have hz_ball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hz_ge : α ≤ μ.halfspaceDepth z := mem_halfspaceCentralRegion_iff.mp (hball hz_ball)
    let Hz : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - z⟫_ℝ}
    let Hx : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ}
    let S : Set (EuclideanSpace ℝ ι) :=
      {y | 0 < ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ ∧ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ < ε / 2}
    have hinner_cont : Continuous (fun y : EuclideanSpace ℝ ι ↦
        ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ) := by fun_prop
    have hS_open : IsOpen S :=
      (isOpen_lt continuous_const hinner_cont).inter (isOpen_lt hinner_cont continuous_const)
    have hS_pt : x + (ε / 4) • (u : EuclideanSpace ℝ ι) ∈ S := by
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, S]
      constructor <;> linarith
    have hS_pos : 0 < μ.real S := by
      have hm := (Measure.mem_support_iff_forall _).mp (hsupp ▸ mem_univ _) S
        (hS_open.mem_nhds hS_pt)
      exact ENNReal.toReal_pos hm.ne' (measure_ne_top μ S)
    have hHz_eq : Hz = {y | ε / 2 ≤ ⟪(u : EuclideanSpace ℝ ι), y - x⟫_ℝ} := by
      ext y
      simp only [Set.mem_ofPred_eq, Hz, z, inner_sub_right, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hdisj : Disjoint Hz S := by
      rw [hHz_eq, Set.disjoint_left]
      intro y hyz hyS
      exact not_lt_of_ge hyz hyS.2
    have hunion_sub : Hz ∪ S ⊆ Hx := by
      rintro y (hyz | hyS)
      · rw [hHz_eq] at hyz
        exact (by positivity : (0 : ℝ) ≤ ε / 2).trans hyz
      · exact hyS.1.le
    have hsum_le : μ.real Hz + μ.real S ≤ μ.real Hx := by
      rw [← measureReal_union hdisj hS_open.measurableSet]
      exact measureReal_mono hunion_sub
    have hz_le : μ.halfspaceDepth z ≤ μ.real Hz :=
      μ.halfspaceDepth_le_measureReal_halfspace z (coe_sphere_ne_zero u)
    rw [← hu_eq, heq] at hsum_le
    linarith

/-- **Central symmetry yields median halfspace depth `1 / 2`**: if `μ` is a hyperplane-atomless
probability measure invariant under reflection `y ↦ 2 • m - y` about `m`, then
`μ.halfspaceDepth m = 1 / 2`. -/
theorem IsHyperplaneAtomless.halfspaceDepth_eq_half_of_map_reflect
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : μ.IsHyperplaneAtomless)
    {m : EuclideanSpace ℝ ι} (hrefl : μ.map (fun y ↦ 2 • m - y) = μ) :
    μ.halfspaceDepth m = 1 / 2 := by
  obtain ⟨u, hu_eq⟩ := hμ.exists_sphere_halfspaceDepth_eq m
  have hu : (u : EuclideanSpace ℝ ι) ≠ 0 := coe_sphere_ne_zero u
  let Hpos : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪(u : EuclideanSpace ℝ ι), y - m⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪-(u : EuclideanSpace ℝ ι), y - m⟫_ℝ}
  have hHneg_meas : MeasurableSet Hneg :=
    (isClosedHalfspace_sub_nonneg (neg_ne_zero.mpr hu) m).1.measurableSet
  have hpre : (fun y : EuclideanSpace ℝ ι ↦ 2 • m - y) ⁻¹' Hneg = Hpos := by
    ext y
    simp only [mem_preimage, Set.mem_ofPred_eq, Hpos, Hneg, two_smul, inner_neg_left,
      inner_sub_right, inner_add_right]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq_mass : μ.real Hneg = μ.real Hpos := by
    have hmap : (μ.map (fun y ↦ 2 • m - y)).real Hneg = μ.real Hpos := by
      simp_rw [measureReal_def]
      rw [Measure.map_apply (by fun_prop) hHneg_meas, hpre]
    rwa [hrefl] at hmap
  have hsum := measureReal_halfspace_add_neg_eq_one hμ hu m
  change μ.real Hpos + μ.real Hneg = 1 at hsum
  rw [heq_mass] at hsum
  rw [hu_eq]
  change μ.real Hpos = 1 / 2
  linarith

end ContinuityAndBoundary

/-! ### 4. Global Median Existence and Rado's Measure-Theoretic Centerpoint Theorem -/

section RadoCenterpoint

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Existence of a global Tukey halfspace median**: for every probability measure `μ` on a
nonempty Euclidean space, `μ.halfspaceDepth` attains its global maximum on `Set.univ`. -/
theorem exists_isMaxOn_halfspaceDepth (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    ∃ θ : EuclideanSpace ℝ ι, IsMaxOn μ.halfspaceDepth Set.univ θ := by
  by_cases hpos : ∃ x₀ : EuclideanSpace ℝ ι, 0 < μ.halfspaceDepth x₀
  · obtain ⟨x₀, hx₀⟩ := hpos
    set δ := μ.halfspaceDepth x₀
    let K := μ.halfspaceCentralRegion δ
    have hK_ne : K.Nonempty := ⟨x₀, mem_halfspaceCentralRegion_iff.mpr le_rfl⟩
    have hK_closed : IsClosed K := μ.isClosed_halfspaceCentralRegion δ
    have hK_bdd : Bornology.IsBounded K := by
      have hcob : Bornology.IsCobounded
          {x : EuclideanSpace ℝ ι | μ.halfspaceDepth x < δ} :=
        μ.tendsto_halfspaceDepth_cobounded.eventually (Iio_mem_nhds hx₀)
      rw [← Bornology.isBounded_compl_iff] at hcob
      refine hcob.subset fun x hx hlt ↦ not_lt_of_ge (mem_halfspaceCentralRegion_iff.mp hx) hlt
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    obtain ⟨θ, hθK, hθ_max⟩ :=
      (μ.upperSemicontinuous_halfspaceDepth.upperSemicontinuousOn K).exists_isMaxOn hK_ne hK_comp
    refine ⟨θ, isMaxOn_iff.mpr fun y _ ↦ ?_⟩
    by_cases hyK : y ∈ K
    · exact isMaxOn_iff.mp hθ_max y hyK
    · have hlt : μ.halfspaceDepth y < δ := not_le.mp (hyK ∘ mem_halfspaceCentralRegion_iff.mpr)
      exact hlt.le.trans (mem_halfspaceCentralRegion_iff.mp hθK)
  · push Not at hpos
    refine ⟨0, isMaxOn_iff.mpr fun y _ ↦ ?_⟩
    exact (hpos y).trans (μ.halfspaceDepth_nonneg 0)

private lemma nonempty_halfspaceCentralRegion_of_lt (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α' : ℝ} (hα'0 : 0 < α')
    (hα' : α' < 1 / ((Fintype.card ι : ℝ) + 1)) :
    (μ.halfspaceCentralRegion α').Nonempty := by
  classical
  set d : ℕ := Fintype.card ι
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hgap : 0 < 1 - ((d : ℝ) + 1) * α' := by
    have hmul : ((d : ℝ) + 1) * α' < 1 := (lt_div_iff₀' hd_pos).mp hα'
    linarith
  obtain ⟨N, hN⟩ :=
    ((tendsto_measureReal_compl_closedBall_nat μ).eventually (gt_mem_nhds hgap)).exists
  let B : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 N
  let ℋ : Set (Set (EuclideanSpace ℝ ι)) := {H | IsClosedHalfspace H ∧ 1 - α' < μ.real H}
  let F : Set (Set (EuclideanSpace ℝ ι)) := {B} ∪ ((fun H ↦ H ∩ B) '' ℋ)
  have hF_conv : ∀ X ∈ F, Convex ℝ X := by
    rintro X (rfl | ⟨H, hH, rfl⟩)
    · exact convex_closedBall 0 N
    · exact hH.1.convex.inter (convex_closedBall 0 N)
  have hF_comp : ∀ X ∈ F, IsCompact X := by
    rintro X (rfl | ⟨H, hH, rfl⟩)
    · exact isCompact_closedBall 0 N
    · exact (isCompact_closedBall 0 N).of_isClosed_subset
        (hH.1.isClosed.inter Metric.isClosed_closedBall) inter_subset_right
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = d := finrank_euclideanSpace
  have h_inter : ∀ G : Finset (Set (EuclideanSpace ℝ ι)),
      (G : Set (Set (EuclideanSpace ℝ ι))) ⊆ F →
      G.card ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) + 1 →
      (⋂₀ (G : Set (Set (EuclideanSpace ℝ ι)))).Nonempty := by
    intro G hGF hGcard
    rw [hfinrank] at hGcard
    let liftH : Set (EuclideanSpace ℝ ι) → Set (EuclideanSpace ℝ ι) := fun X ↦
      if h : ∃ H ∈ ℋ, H ∩ B = X then Classical.choose h else Set.univ
    have hlift_sub : ∀ X ∈ G, liftH X ∩ B ⊆ X := by
      intro X hXG
      rcases hGF hXG with rfl | hX
      · simp only [liftH]
        split_ifs with h
        · rw [(Classical.choose_spec h).2]
        · exact inter_subset_right
      · have hex : ∃ H ∈ ℋ, H ∩ B = X := hX
        simp only [liftH, dite_eq_left hex, (Classical.choose_spec hex).2, Subset.rfl]
    have hlift_meas : ∀ X ∈ G, MeasurableSet (liftH X) := by
      intro X _
      simp only [liftH]
      split_ifs with h
      · exact (Classical.choose_spec h).1.1.measurableSet
      · exact MeasurableSet.univ
    have hlift_compl : ∀ X ∈ G, μ.real (liftH X)ᶜ ≤ α' := by
      intro X _
      simp only [liftH]
      split_ifs with h
      · have hgt : 1 - α' < μ.real (Classical.choose h) := (Classical.choose_spec h).1.2
        rw [probReal_compl_eq_one_sub (Classical.choose_spec h).1.1.measurableSet]
        linarith
      · simp [hα'0.le]
    let S : Set (EuclideanSpace ℝ ι) := (⋂ X ∈ G, liftH X) ∩ B
    have hS_sub : S ⊆ ⋂₀ (G : Set (Set (EuclideanSpace ℝ ι))) := by
      intro y hy
      rw [mem_sInter]
      intro X hXG
      exact hlift_sub X hXG ⟨Set.mem_iInter₂.mp hy.1 X hXG, hy.2⟩
    have hS_meas : MeasurableSet S :=
      (Finset.measurableSet_biInter G hlift_meas).inter Metric.isClosed_closedBall.measurableSet
    have hSc_eq : Sᶜ = (⋃ X ∈ G, (liftH X)ᶜ) ∪ Bᶜ := by
      simp [S, compl_iInter]
    have hSc_lt : μ.real Sᶜ < 1 := by
      calc
        μ.real Sᶜ ≤ μ.real (⋃ X ∈ G, (liftH X)ᶜ) + μ.real Bᶜ := by
          rw [hSc_eq]
          exact measureReal_union_le _ _
        _ ≤ (∑ X ∈ G, μ.real (liftH X)ᶜ) + μ.real Bᶜ :=
          add_le_add_left (measureReal_biUnion_finset_le G _) _
        _ ≤ (∑ _X ∈ G, α') + μ.real Bᶜ :=
          add_le_add_left (Finset.sum_le_sum hlift_compl) _
        _ = (G.card : ℝ) * α' + μ.real Bᶜ := by simp
        _ ≤ ((d : ℝ) + 1) * α' + μ.real Bᶜ := by
          have hcard_le : (G.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hGcard
          exact add_le_add_left (mul_le_mul_of_nonneg_right hcard_le hα'0.le) _
        _ < ((d : ℝ) + 1) * α' + (1 - ((d : ℝ) + 1) * α') := add_lt_add_right hN _
        _ = 1 := by ring
    have hS_pos : 0 < μ.real S := by
      have h1 := probReal_compl_eq_one_sub hS_meas (μ := μ)
      linarith
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hS_pos
      exact lt_irrefl 0 hS_pos
    exact hS_ne.mono hS_sub
  obtain ⟨x, hx⟩ := Convex.helly_theorem_set_compact' hF_conv hF_comp h_inter
  refine ⟨x, ?_⟩
  rw [halfspaceCentralRegion_eq_sInter_gt, mem_sInter]
  intro H hH
  exact (mem_sInter.mp hx (H ∩ B) (Or.inr ⟨H, hH, rfl⟩)).1

/-- **Rado's centerpoint bound for global depth maximizers**: every global maximizer `θ` of
`μ.halfspaceDepth` for a probability measure `μ` on `EuclideanSpace ℝ ι` satisfies
`1 / (Fintype.card ι + 1) ≤ μ.halfspaceDepth θ`. -/
theorem IsMaxOn.halfspaceDepth_ge_inv_card_add_one {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {θ : EuclideanSpace ℝ ι}
    (hθ : IsMaxOn μ.halfspaceDepth Set.univ θ) :
    (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ μ.halfspaceDepth θ := by
  set c : ℝ := (1 : ℝ) / ((Fintype.card ι : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  by_contra hlt
  have hlt' : μ.halfspaceDepth θ < c := not_le.mp hlt
  let α' : ℝ := max (c / 2) ((μ.halfspaceDepth θ + c) / 2)
  have hα'0 : 0 < α' := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
  have hα'c : α' < c := max_lt (half_lt_self hc_pos) (by linarith)
  have hθα' : μ.halfspaceDepth θ < α' :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨x, hx⟩ := nonempty_halfspaceCentralRegion_of_lt μ hα'0 hα'c
  exact hθα'.not_ge
    ((mem_halfspaceCentralRegion_iff.mp hx).trans (isMaxOn_iff.mp hθ x (mem_univ x)))

/-- **Rado's measure-theoretic centerpoint theorem**: for every probability measure `μ` on a
nonempty Euclidean space `EuclideanSpace ℝ ι`, there exists a point `θ` of Tukey halfspace depth at
least `1 / (Fintype.card ι + 1)`. -/
theorem exists_halfspaceDepth_ge_inv_card_add_one (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    ∃ θ : EuclideanSpace ℝ ι, (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ μ.halfspaceDepth θ := by
  obtain ⟨θ, hθ⟩ := μ.exists_isMaxOn_halfspaceDepth
  exact ⟨θ, IsMaxOn.halfspaceDepth_ge_inv_card_add_one hθ⟩

end RadoCenterpoint

/-! ### 5. Non-Vacuity and Planar Standard Gaussian Benchmarks -/

section GaussianBenchmarks

/-- On any nonempty Euclidean space, the standard Gaussian measure has Tukey halfspace depth
exactly `1 / 2` at the origin. -/
theorem halfspaceDepth_stdGaussian_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).halfspaceDepth 0 = 1 / 2 := by
  refine isHyperplaneAtomless_stdGaussian.halfspaceDepth_eq_half_of_map_reflect ?_
  have hrefl : (fun y : EuclideanSpace ℝ ι ↦ 2 • (0 : EuclideanSpace ℝ ι) - y) = fun y ↦ -y := by
    ext y
    simp
  rw [hrefl]
  exact ProbabilityTheory.IsGaussian.map_neg_eq_self _ ProbabilityTheory.integral_id_stdGaussian

/-- On `EuclideanSpace ℝ (Fin 2)`, the standard Gaussian measure has Tukey halfspace depth `1 / 2`
at the origin. -/
theorem halfspaceDepth_stdGaussian_fin_two_zero :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).halfspaceDepth 0 = 1 / 2 :=
  halfspaceDepth_stdGaussian_zero

/-- On `EuclideanSpace ℝ (Fin 2)`, there exists a point whose standard Gaussian halfspace depth is
strictly less than `1 / 2`. -/
theorem exists_halfspaceDepth_stdGaussian_lt_half :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).halfspaceDepth x < 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    simp [h0] at hnorm
  have htend :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).tendsto_halfspaceDepth_smul_atTop he₀
  obtain ⟨t, ht⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨t • e₀, ht⟩

/-- Joint intended-domain benchmark on `EuclideanSpace ℝ (Fin 2)`: there exists a point with
strictly positive and strictly sub-median standard Gaussian halfspace depth (`0 < depth x < 1 / 2`),
while the origin achieves `depth 0 = 1 / 2`. -/
theorem exists_halfspaceDepth_stdGaussian_fin_two_pos_and_lt_half :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).halfspaceDepth 0 = 1 / 2 ∧
      ∃ x : EuclideanSpace ℝ (Fin 2),
        0 < (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).halfspaceDepth x ∧
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).halfspaceDepth x < 1 / 2 := by
  refine ⟨halfspaceDepth_stdGaussian_fin_two_zero, ?_⟩
  obtain ⟨x, hx⟩ := exists_halfspaceDepth_stdGaussian_lt_half
  exact ⟨x, isHyperplaneAtomless_stdGaussian.halfspaceDepth_pos
    (TauCeti.Probability.support_stdGaussian _) x, hx⟩

end GaussianBenchmarks

end MeasureTheory.Measure
