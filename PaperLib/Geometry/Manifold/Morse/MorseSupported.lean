module

public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Morse-Supported Functions on Compact Manifolds with Boundary

This module formalizes Morse-supported functions on compact `C^k` (`2 ≤ k`) real manifolds with
boundary modeled on `EuclideanHalfSpace n` (`n ≥ 1`):

1. **Interior critical points**: `Manifold.interiorCriticalPoints` and
   `Manifold.HasNondegenerateInteriorCrit`, together with API relating them to
   `TauCeti.criticalPoints`, the open submanifold `Manifold.interiorOpens`, coordinate derivatives,
   negation, Morse indices, and maximal-atlas chart independence.
2. **Morse-supported functions (`Manifold.IsMorseSupported`)**: requires `2 ≤ k`, `CompactSpace M`,
   `ContMDiff (𝓡∂ n) 𝓘(ℝ) k f`, `f ≥ 0`, `f ⁻¹' {0} = (𝓡∂ n).boundary M`, **(M1)**
   nondegenerate interior critical points, **(M2)** finiteness of `interiorCriticalPoints n f`,
   and **(M3)** strong deformation retraction of `f ⁻¹' Set.Icc 0 t` onto `f ⁻¹' {0}` for
   `t ∈ [0, a]` (`a > 0`).
3. **Boundary-isolation finiteness (`Manifold.finite_interiorCriticalPoints_of_nhds_boundary`)**:
   if `f` is `C^k` (`2 ≤ k`), satisfies **(M1)**, and admits a boundary neighborhood disjoint from
   `interiorCriticalPoints n f`, then `interiorCriticalPoints n f` is discrete, closed, and finite.
4. **Concrete examples**: `IsMorseSupported` functions on `[0, 1]` via `x ↦ x * (1 - x)` and on
   the `n`-dimensional closed unit ball via `x ↦ 1 - ‖x‖ ^ 2`, together with the degenerate
   quartic `x ↦ 1 / 16 - (x - 1 / 2) ^ 4` failing `(M1)` and `IsMorseSupported`.

## Main declarations

- `Manifold.interiorCriticalPoints`, `Manifold.interiorCriticalPoints_def`,
  `Manifold.mem_interiorCriticalPoints_iff`,
  `Manifold.interiorCriticalPoints_eq_criticalPoints_inter_interior`,
  `Manifold.interiorCriticalPoints_eq_criticalPoints_sdiff_boundary`,
  `Manifold.interiorCriticalPoints_neg`,
  `Manifold.mem_interiorCriticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero`,
  `Manifold.interiorOpens`, `Manifold.criticalPoints_comp_subtypeVal_interiorOpens`.
- `Manifold.HasNondegenerateInteriorCrit`, `Manifold.hasNondegenerateInteriorCrit_def`,
  `Manifold.hasNondegenerateInteriorCrit_iff`,
  `Manifold.HasNondegenerateInteriorCrit.isManifoldNondegenerateCriticalPoint`,
  `Manifold.hasNondegenerateInteriorCrit_neg_iff`,
  `Manifold.HasNondegenerateInteriorCrit.congr_of_eqOn_interior`,
  `Manifold.isManifoldNondegenerateCriticalPoint_interior_iff_of_chart`.
- `Manifold.IsMorseSupported`, `Manifold.isMorseSupported_iff`,
  `Manifold.IsMorseSupported.pos_of_mem_interior`,
  `Manifold.IsMorseSupported.mem_boundary_iff`,
  `Manifold.IsMorseSupported.mem_interior_iff_pos`,
  `Manifold.IsMorseSupported.nonempty_homotopyEquiv_sublevel`,
  `Manifold.IsMorseSupported.interiorCriticalPoints_nonempty_of_interior_nonempty`,
  `Manifold.IsMorseSupported.of_le`, `Manifold.IsMorseSupported.of_nhds_boundary`.
- `Manifold.isDiscrete_interiorCriticalPoints`,
  `Manifold.isClosed_interiorCriticalPoints_of_isOpen_boundary_disjoint`,
  `Manifold.finite_interiorCriticalPoints_of_isOpen_boundary_disjoint`,
  `Manifold.finite_interiorCriticalPoints_of_nhds_boundary`,
  `Manifold.finite_interiorCriticalPoints_of_nhds_boundary_mfderiv_ne_zero`.
- `Manifold.unitIntervalMorseFn`, `Manifold.isMorseSupported_unitIntervalMorseFn`,
  `Manifold.closedBallMorseFn`, `Manifold.isMorseSupported_closedBallMorseFn`,
  `Manifold.unitIntervalDegenerateFn`, `Manifold.not_isMorseSupported_unitIntervalDegenerateFn`.
-/

public section

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff ContinuousMap Manifold Topology

namespace Manifold

/-! ### 1. Interior Critical Points and Interior Nondegeneracy -/

/-- The set of **interior critical points** of `f : M → ℝ` on a manifold with boundary modeled on
`EuclideanHalfSpace n`: points `x ∈ (𝓡∂ n).interior M` where `mfderiv (𝓡∂ n) 𝓘(ℝ) f x = 0`. -/
@[expose] def interiorCriticalPoints (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (f : M → ℝ) : Set M :=
  {x ∈ (𝓡∂ n).interior M | mfderiv (𝓡∂ n) 𝓘(ℝ) f x = 0}

/-- The open interior `(𝓡∂ n).interior M` packaged as an open submanifold `Opens M` when
`k ≠ 0`. -/
@[expose] def interiorOpens (n : ℕ) [NeZero n] {k : WithTop ℕ∞} (hk : k ≠ 0) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) k M] :
    TopologicalSpace.Opens M :=
  ⟨(𝓡∂ n).interior M, (𝓡∂ n).isOpen_interior hk⟩

/-- Predicate asserting that every interior critical point of `f` is nondegenerate in the sense of
`TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x`. -/
@[expose] def HasNondegenerateInteriorCrit (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (f : M → ℝ) : Prop :=
  ∀ x ∈ interiorCriticalPoints n f, TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x

section InteriorCrit

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- Definitional characterization of `Manifold.interiorCriticalPoints`. -/
theorem interiorCriticalPoints_def (f : M → ℝ) :
    interiorCriticalPoints n f = {x ∈ (𝓡∂ n).interior M | mfderiv (𝓡∂ n) 𝓘(ℝ) f x = 0} := by
  rw [interiorCriticalPoints]

/-- Membership characterization of `Manifold.interiorCriticalPoints`. -/
@[simp, grind =]
theorem mem_interiorCriticalPoints_iff {f : M → ℝ} {x : M} :
    x ∈ interiorCriticalPoints n f ↔
      x ∈ (𝓡∂ n).interior M ∧ mfderiv (𝓡∂ n) 𝓘(ℝ) f x = 0 := by
  rw [interiorCriticalPoints_def]
  rfl

/-- Every interior critical point lies in the manifold interior. -/
theorem interiorCriticalPoints_subset_interior (f : M → ℝ) :
    interiorCriticalPoints n f ⊆ (𝓡∂ n).interior M :=
  fun _ hx ↦ (mem_interiorCriticalPoints_iff.1 hx).1

/-- Every interior critical point belongs to `TauCeti.criticalPoints (𝓡∂ n) f`. -/
theorem interiorCriticalPoints_subset_criticalPoints (f : M → ℝ) :
    interiorCriticalPoints n f ⊆ TauCeti.criticalPoints (𝓡∂ n) f :=
  fun _ hx ↦ TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.2
    (mem_interiorCriticalPoints_iff.1 hx).2

/-- The interior critical points are the intersection of `TauCeti.criticalPoints (𝓡∂ n) f` with
the manifold interior. -/
theorem interiorCriticalPoints_eq_criticalPoints_inter_interior (f : M → ℝ) :
    interiorCriticalPoints n f = TauCeti.criticalPoints (𝓡∂ n) f ∩ (𝓡∂ n).interior M := by
  ext x
  simp only [mem_interiorCriticalPoints_iff, mem_inter_iff,
    TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero, and_comm]

/-- The interior critical points are the critical points outside the manifold boundary. -/
theorem interiorCriticalPoints_eq_criticalPoints_sdiff_boundary (f : M → ℝ) :
    interiorCriticalPoints n f = TauCeti.criticalPoints (𝓡∂ n) f \ (𝓡∂ n).boundary M := by
  ext x
  simp only [interiorCriticalPoints_eq_criticalPoints_inter_interior, mem_inter_iff, Set.mem_sdiff,
    ← (𝓡∂ n).compl_boundary, mem_compl_iff]

/-- Negating `f` preserves its interior critical points. -/
@[simp]
theorem interiorCriticalPoints_neg (f : M → ℝ) :
    interiorCriticalPoints n (-f) = interiorCriticalPoints n f := by
  simp only [interiorCriticalPoints_eq_criticalPoints_inter_interior, TauCeti.criticalPoints_neg]

/-- On a boundaryless manifold, `interiorCriticalPoints n f` coincides with
`TauCeti.criticalPoints (𝓡∂ n) f`. -/
theorem interiorCriticalPoints_eq_criticalPoints_of_boundaryless
    [BoundarylessManifold (𝓡∂ n) M] (f : M → ℝ) :
    interiorCriticalPoints n f = TauCeti.criticalPoints (𝓡∂ n) f := by
  rw [interiorCriticalPoints_eq_criticalPoints_inter_interior,
    ModelWithCorners.interior_eq_univ, inter_univ]

/-- At an interior point, vanishing of `mfderiv (𝓡∂ n) 𝓘(ℝ) f x` coincides with vanishing of the
unrestricted coordinate Fréchet derivative `fderiv ℝ (f ∘ (extChartAt (𝓡∂ n) x).symm)` at
`extChartAt (𝓡∂ n) x x`. -/
theorem mem_interiorCriticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero {f : M → ℝ} {x : M} :
    x ∈ interiorCriticalPoints n f ↔
      x ∈ (𝓡∂ n).interior M ∧
        fderiv ℝ (f ∘ (extChartAt (𝓡∂ n) x).symm) (extChartAt (𝓡∂ n) x x) = 0 := by
  constructor
  · intro hx
    obtain ⟨hx_int, hmf⟩ := mem_interiorCriticalPoints_iff.1 hx
    exact ⟨hx_int, TauCeti.fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints
      (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.2 hmf)⟩
  · rintro ⟨hx, hf⟩
    refine mem_interiorCriticalPoints_iff.2 ⟨hx, ?_⟩
    have hnhds : range (𝓡∂ n) ∈ 𝓝 (extChartAt (𝓡∂ n) x x) :=
      range_mem_nhds_isInteriorPoint hx
    by_cases hd : DifferentiableAt ℝ (f ∘ (extChartAt (𝓡∂ n) x).symm) (extChartAt (𝓡∂ n) x x)
    · exact TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1
        ((TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_differentiableAt
          hd).2 hf)
    · have hmd : ¬ MDifferentiableAt (𝓡∂ n) 𝓘(ℝ) f x := by
        intro hmf
        have hdw : DifferentiableWithinAt ℝ (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ) x f)
            (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) :=
          ((mdifferentiableAt_iff f x).1 hmf).2
        rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp] at hdw
        exact hd (hdw.differentiableAt hnhds)
      exact mfderiv_zero_of_not_mdifferentiableAt hmd

/-- The underlying set of `Manifold.interiorOpens` is `(𝓡∂ n).interior M`. -/
@[simp, grind =]
theorem coe_interiorOpens (k : WithTop ℕ∞) (hk : k ≠ 0) [IsManifold (𝓡∂ n) k M] :
    ((interiorOpens n (k := k) hk (M := M) : TopologicalSpace.Opens M) : Set M) =
      (𝓡∂ n).interior M := by
  rw [interiorOpens]
  rfl

/-- The open submanifold `Manifold.interiorOpens` is a boundaryless manifold. -/
theorem boundarylessManifold_interiorOpens (k : WithTop ℕ∞) (hk : k ≠ 0)
    [IsManifold (𝓡∂ n) k M] :
    BoundarylessManifold (𝓡∂ n) (interiorOpens n (k := k) hk (M := M)) := by
  refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
  rw [ModelWithCorners.boundary_open]
  ext x
  simp only [mem_preimage, mem_empty_iff_false, iff_false]
  have hx : (x : M) ∈ (𝓡∂ n).interior M := by
    rw [← coe_interiorOpens k hk]
    exact x.2
  exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx

/-- Restricting `f` to `Manifold.interiorOpens` preserves critical points. -/
theorem criticalPoints_comp_subtypeVal_interiorOpens (k : WithTop ℕ∞) (hk : k ≠ 0)
    [IsManifold (𝓡∂ n) k M] (f : M → ℝ) :
    TauCeti.criticalPoints (𝓡∂ n)
        (f ∘ Subtype.val : interiorOpens n (k := k) hk (M := M) → ℝ) =
      Subtype.val ⁻¹' interiorCriticalPoints n f := by
  rw [TauCeti.criticalPoints_comp_subtypeVal]
  ext x
  have hx : (x : M) ∈ (𝓡∂ n).interior M := by
    rw [← coe_interiorOpens k hk]
    exact x.2
  simp [interiorCriticalPoints_eq_criticalPoints_inter_interior, hx]

/-- The image of the critical set of `f ∘ Subtype.val` on `Manifold.interiorOpens` equals
`Manifold.interiorCriticalPoints n f`. -/
theorem image_criticalPoints_comp_subtypeVal_interiorOpens (k : WithTop ℕ∞) (hk : k ≠ 0)
    [IsManifold (𝓡∂ n) k M] (f : M → ℝ) :
    Subtype.val ''
        TauCeti.criticalPoints (𝓡∂ n)
          (f ∘ Subtype.val : interiorOpens n (k := k) hk (M := M) → ℝ) =
      interiorCriticalPoints n f := by
  rw [criticalPoints_comp_subtypeVal_interiorOpens]
  ext x
  simp only [mem_image, mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨y, -, hyc, rfl⟩
    exact hyc
  · intro hxc
    exact ⟨x, interiorCriticalPoints_subset_interior f hxc, hxc, rfl⟩

/-- Definitional characterization of `Manifold.HasNondegenerateInteriorCrit`. -/
theorem hasNondegenerateInteriorCrit_def (f : M → ℝ) :
    HasNondegenerateInteriorCrit n f ↔
      ∀ x ∈ interiorCriticalPoints n f, TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x :=
  by rw [HasNondegenerateInteriorCrit]

/-- Characterization of `Manifold.HasNondegenerateInteriorCrit` in terms of interior points and
vanishing manifold derivative. -/
theorem hasNondegenerateInteriorCrit_iff {f : M → ℝ} :
    HasNondegenerateInteriorCrit n f ↔
      ∀ x ∈ (𝓡∂ n).interior M,
        mfderiv (𝓡∂ n) 𝓘(ℝ) f x = 0 → TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x := by
  rw [hasNondegenerateInteriorCrit_def]
  exact ⟨fun h x hx hmf ↦ h x (mem_interiorCriticalPoints_iff.2 ⟨hx, hmf⟩),
    fun h x hx ↦ h x (mem_interiorCriticalPoints_iff.1 hx).1
      (mem_interiorCriticalPoints_iff.1 hx).2⟩

/-- Extract nondegeneracy at a specific interior critical point. -/
theorem HasNondegenerateInteriorCrit.isManifoldNondegenerateCriticalPoint {f : M → ℝ}
    (hf : HasNondegenerateInteriorCrit n f) {x : M} (hx : x ∈ interiorCriticalPoints n f) :
    TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x :=
  (hasNondegenerateInteriorCrit_def f).1 hf x hx

/-- A function with nondegenerate interior critical points is `C²` at each interior critical
point. -/
theorem HasNondegenerateInteriorCrit.contMDiffAt_of_mem_interiorCriticalPoints {f : M → ℝ}
    (hf : HasNondegenerateInteriorCrit n f) {x : M} (hx : x ∈ interiorCriticalPoints n f) :
    ContMDiffAt (𝓡∂ n) 𝓘(ℝ) 2 f x :=
  (hf.isManifoldNondegenerateCriticalPoint hx).contMDiffAt

/-- Negating `f` preserves `Manifold.HasNondegenerateInteriorCrit`. -/
theorem HasNondegenerateInteriorCrit.neg {f : M → ℝ} (hf : HasNondegenerateInteriorCrit n f) :
    HasNondegenerateInteriorCrit n (-f) := by
  rw [hasNondegenerateInteriorCrit_def]
  intro x hx
  rw [interiorCriticalPoints_neg] at hx
  exact (hf.isManifoldNondegenerateCriticalPoint hx).neg

/-- `Manifold.HasNondegenerateInteriorCrit` is invariant under negation. -/
theorem hasNondegenerateInteriorCrit_neg_iff {f : M → ℝ} :
    HasNondegenerateInteriorCrit n (-f) ↔ HasNondegenerateInteriorCrit n f :=
  ⟨fun h ↦ by simpa using h.neg, HasNondegenerateInteriorCrit.neg⟩

/-- Agreement on the open manifold interior preserves `Manifold.HasNondegenerateInteriorCrit`. -/
theorem HasNondegenerateInteriorCrit.congr_of_eqOn_interior {k : WithTop ℕ∞} (hk : k ≠ 0)
    [IsManifold (𝓡∂ n) k M] {f g : M → ℝ} (hf : HasNondegenerateInteriorCrit n f)
    (hfg : Set.EqOn f g ((𝓡∂ n).interior M)) :
    HasNondegenerateInteriorCrit n g := by
  rw [hasNondegenerateInteriorCrit_def]
  intro x hx
  obtain ⟨hx_int, hmf⟩ := mem_interiorCriticalPoints_iff.1 hx
  have hev : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (((𝓡∂ n).isOpen_interior hk).mem_nhds hx_int) hfg
  have hfx : x ∈ interiorCriticalPoints n f := by
    refine mem_interiorCriticalPoints_iff.2 ⟨hx_int, ?_⟩
    rw [hev.mfderiv_eq]
    exact hmf
  exact (hf.isManifoldNondegenerateCriticalPoint hfx).congr_of_eventuallyEq hev

/-- The Morse index of any interior critical point is at most `n`. -/
theorem manifoldMorseIndex_le (f : M → ℝ) (x : M) :
    TauCeti.manifoldMorseIndex (𝓡∂ n) f x ≤ n := by
  simpa only [finrank_euclideanSpace_fin] using
    TauCeti.manifoldMorseIndex_le_finrank (I := 𝓡∂ n) (f := f) (x := x)

/-- At a nondegenerate interior critical point, the Morse indices of `-f` and `f` sum to `n`. -/
theorem HasNondegenerateInteriorCrit.manifoldMorseIndex_neg_add_eq {f : M → ℝ}
    (hf : HasNondegenerateInteriorCrit n f) {x : M} (hx : x ∈ interiorCriticalPoints n f) :
    TauCeti.manifoldMorseIndex (𝓡∂ n) (-f) x + TauCeti.manifoldMorseIndex (𝓡∂ n) f x = n := by
  simpa only [finrank_euclideanSpace_fin] using
    (hf.isManifoldNondegenerateCriticalPoint
      hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank

/-- **Chart independence of nondegeneracy at interior points.** On a `C^k` (`2 ≤ k`) manifold with
boundary, nondegeneracy of `f` at an interior point `x` may be checked in any `C^2` maximal-atlas
chart `e` around `x`. -/
theorem isManifoldNondegenerateCriticalPoint_interior_iff_of_chart {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k) [IsManifold (𝓡∂ n) k M] {f : M → ℝ} {x : M}
    (hx : x ∈ (𝓡∂ n).interior M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ n) 2 M) (hxe : x ∈ e.source) :
    TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡∂ n) f x ↔
      TauCeti.IsNondegenerateCriticalPoint (f ∘ (e.extend (𝓡∂ n)).symm) (e.extend (𝓡∂ n) x) := by
  have : IsManifold (𝓡∂ n) 2 M := IsManifold.of_le hk
  let c₀ : OpenPartialHomeomorph M (EuclideanHalfSpace n) := chartAt (EuclideanHalfSpace n) x
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas (𝓡∂ n) 2 M := IsManifold.chart_mem_maximalAtlas x
  let φ : PartialEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (𝓡∂ n).extendCoordChange e c₀
  have hx₀ : x ∈ c₀.source := mem_chart_source (EuclideanHalfSpace n) x
  have h1 : e.extend (𝓡∂ n) x ∈ interior (e.extend (𝓡∂ n)).target :=
    TauCeti.ModelWithCorners.mem_interior_extend_target_of_mem_maximalAtlas
      two_ne_zero (IsManifold.chart_mem_maximalAtlas x) he hx₀ hxe
      (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have h2 : c₀.extend (𝓡∂ n) x ∈ interior (c₀.extend (𝓡∂ n)).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hx
  have hφ_src : φ.source ∈ 𝓝 (e.extend (𝓡∂ n) x) := by
    simp_rw [φ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 h1, true_and,
      OpenPartialHomeomorph.extend_source]
    exact e.extend_preimage_mem_nhds hxe (c₀.open_source.mem_nhds hx₀)
  have hφ_cd : ContDiffOn ℝ (2 : ℕ∞ω) φ φ.source :=
    ModelWithCorners.contDiffOn_extendCoordChange he hc₀
  have hφ_at : ContDiffAt ℝ 2 φ (e.extend (𝓡∂ n) x) := hφ_cd.contDiffAt hφ_src
  have hφ_inv : (fderiv ℝ φ (e.extend (𝓡∂ n) x)).IsInvertible := by
    have hinvW := ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (I := 𝓡∂ n)
      two_ne_zero he hc₀ (mem_of_mem_nhds hφ_src)
    rwa [fderivWithin_of_mem_nhds hφ_src] at hinvW
  have hφ_val : φ (e.extend (𝓡∂ n) x) = extChartAt (𝓡∂ n) x x := by
    simp only [φ, extChartAt, c₀, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
    exact ModelWithCorners.extendCoordChange_apply hxe
  have hcomp_eq : (f ∘ (extChartAt (𝓡∂ n) x).symm) ∘ φ =ᶠ[𝓝 (e.extend (𝓡∂ n) x)]
      f ∘ (e.extend (𝓡∂ n)).symm := by
    filter_upwards [hφ_src] with y hy
    have hy' : (e.extend (𝓡∂ n)).symm y ∈ (c₀.extend (𝓡∂ n)).source := by
      simpa [φ, ModelWithCorners.extendCoordChange] using hy.2
    change f ((c₀.extend (𝓡∂ n)).symm ((c₀.extend (𝓡∂ n)) ((e.extend (𝓡∂ n)).symm y))) =
      f ((e.extend (𝓡∂ n)).symm y)
    rw [(c₀.extend (𝓡∂ n)).left_inv hy']
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  constructor
  · intro hnd
    have hnd' : TauCeti.IsNondegenerateCriticalPoint (f ∘ (extChartAt (𝓡∂ n) x).symm)
        (φ (e.extend (𝓡∂ n) x)) := by
      rwa [hφ_val]
    exact (hnd'.comp hφ_at hφ_inv).congr_of_eventuallyEq hcomp_eq
  · intro hnd
    have hcomp : TauCeti.IsNondegenerateCriticalPoint
        ((f ∘ (extChartAt (𝓡∂ n) x).symm) ∘ φ) (e.extend (𝓡∂ n) x) :=
      hnd.congr_of_eventuallyEq hcomp_eq.symm
    have hψ_src : φ.target ∈ 𝓝 (extChartAt (𝓡∂ n) x x) := by
      simp_rw [φ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_target,
        PartialEquiv.symm_target, Filter.inter_mem_iff]
      exact ⟨by simpa [extChartAt, c₀] using mem_interior_iff_mem_nhds.1 h2,
        by simpa [OpenPartialHomeomorph.extend_source, extChartAt, c₀] using
          c₀.extend_preimage_mem_nhds (I := 𝓡∂ n) hx₀ (e.open_source.mem_nhds hxe)⟩
    have hcd_loc : ContDiffAt ℝ 2 (f ∘ (extChartAt (𝓡∂ n) x).symm)
        (φ (e.extend (𝓡∂ n) x)) := by
      have hsub : (f ∘ (e.extend (𝓡∂ n)).symm) ∘ φ.symm =ᶠ[𝓝 (extChartAt (𝓡∂ n) x x)]
          f ∘ (extChartAt (𝓡∂ n) x).symm := by
        filter_upwards [hψ_src] with w hw
        have hwe : (c₀.extend (𝓡∂ n)).symm w ∈ (e.extend (𝓡∂ n)).source := by
          simpa [φ, ModelWithCorners.extendCoordChange, extChartAt, c₀] using hw.2
        change f ((e.extend (𝓡∂ n)).symm ((e.extend (𝓡∂ n)) ((c₀.extend (𝓡∂ n)).symm w))) =
          f ((c₀.extend (𝓡∂ n)).symm w)
        rw [(e.extend (𝓡∂ n)).left_inv hwe]
      have hψ_cd : ContDiffOn ℝ (2 : ℕ∞ω) φ.symm φ.target := by
        simpa [φ, ModelWithCorners.extendCoordChange_symm] using
          ModelWithCorners.contDiffOn_extendCoordChange (I := 𝓡∂ n) hc₀ he
      have hψ_val : φ.symm (extChartAt (𝓡∂ n) x x) = e.extend (𝓡∂ n) x := by
        simp only [φ, extChartAt, c₀, ModelWithCorners.extendCoordChange_symm,
          OpenPartialHomeomorph.extend_coe, Function.comp_apply]
        exact ModelWithCorners.extendCoordChange_apply hx₀
      have hnd_at : ContDiffAt ℝ 2 (f ∘ (e.extend (𝓡∂ n)).symm)
          (φ.symm (extChartAt (𝓡∂ n) x x)) := by
        rw [hψ_val]
        exact hnd.contDiffAt
      rw [hφ_val]
      exact (hnd_at.comp (extChartAt (𝓡∂ n) x x) (hψ_cd.contDiffAt hψ_src)).congr_of_eventuallyEq
        hsub.symm
    have hmain := (TauCeti.isNondegenerateCriticalPoint_comp_iff hcd_loc hφ_at hφ_inv).1 hcomp
    rwa [hφ_val] at hmain

end InteriorCrit

/-! ### 2. Morse-Supported Functions (`Manifold.IsMorseSupported`) -/

/-- A function `f : M → ℝ` on a compact `C^k` (`2 ≤ k`) manifold with boundary modeled on
`EuclideanHalfSpace n` (`n ≥ 1`) is **Morse-supported** (`Manifold.IsMorseSupported n k f`) if
`f` is `C^k`, nonnegative, vanishes precisely on `(𝓡∂ n).boundary M`, and satisfies:
- **(M1)** every interior critical point is nondegenerate (`HasNondegenerateInteriorCrit n f`);
- **(M2)** `interiorCriticalPoints n f` is finite;
- **(M3)** for some `a > 0` and every `t ∈ [0, a]`, `f ⁻¹' Set.Icc 0 t` strongly deformation
  retracts onto `f ⁻¹' {0}`. -/
structure IsMorseSupported (n : ℕ) [NeZero n] (k : WithTop ℕ∞) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) k M] (f : M → ℝ) : Prop where
  /-- Smoothness order is at least `C²`. -/
  two_le : (2 : WithTop ℕ∞) ≤ k
  /-- The ambient manifold with boundary is compact. -/
  compactSpace : CompactSpace M
  /-- `f` is `C^k`-smooth on `M`. -/
  contMDiff : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f
  /-- `f` is nonnegative everywhere. -/
  nonneg : ∀ x : M, 0 ≤ f x
  /-- The zero locus of `f` equals the manifold boundary. -/
  zero_locus : f ⁻¹' {0} = (𝓡∂ n).boundary M
  /-- (M1) Every interior critical point of `f` is nondegenerate. -/
  interior_morse : HasNondegenerateInteriorCrit n f
  /-- (M2) The set of interior critical points is finite. -/
  finite_crit : (interiorCriticalPoints n f).Finite
  /-- (M3) Near `0`, every sublevel `f ⁻¹' Set.Icc 0 t` strongly deformation retracts onto
  `f ⁻¹' {0}`. -/
  boundary_deformation_retract :
    ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) a,
      TauCeti.IsStrongDeformationRetract {p : ↥(f ⁻¹' Set.Icc 0 t) | (p : M) ∈ f ⁻¹' {0}}

section MorseSupportedDef

/-- Characterization of `Manifold.IsMorseSupported` in terms of its defining fields. -/
theorem isMorseSupported_iff (n : ℕ) [NeZero n] (k : WithTop ℕ∞) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) k M]
    (f : M → ℝ) :
    IsMorseSupported n k f ↔
      (2 : WithTop ℕ∞) ≤ k ∧ CompactSpace M ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ) k f ∧
        (∀ x : M, 0 ≤ f x) ∧ f ⁻¹' {0} = (𝓡∂ n).boundary M ∧
        HasNondegenerateInteriorCrit n f ∧ (interiorCriticalPoints n f).Finite ∧
        ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) a,
          TauCeti.IsStrongDeformationRetract {p : ↥(f ⁻¹' Set.Icc 0 t) | (p : M) ∈ f ⁻¹' {0}} :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {n : ℕ} [NeZero n] {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) k M] {f : M → ℝ}

/-- A Morse-supported function lives on a manifold of regularity at least `C¹`. -/
theorem IsMorseSupported.one_le (hf : IsMorseSupported n k f) : (1 : WithTop ℕ∞) ≤ k :=
  le_trans (by norm_num) hf.two_le

/-- The smoothness order of a Morse-supported function is nonzero. -/
theorem IsMorseSupported.ne_zero (hf : IsMorseSupported n k f) : k ≠ 0 :=
  (zero_lt_one.trans_le hf.one_le).ne'

/-- Every Morse-supported function is continuous. -/
theorem IsMorseSupported.continuous (hf : IsMorseSupported n k f) : Continuous f :=
  hf.contMDiff.continuous

/-- The manifold boundary equals the zero locus `f ⁻¹' {0}`. -/
theorem IsMorseSupported.boundary_eq_zeroLocus (hf : IsMorseSupported n k f) :
    (𝓡∂ n).boundary M = f ⁻¹' {0} :=
  hf.zero_locus.symm

/-- A point belongs to the manifold boundary iff `f` vanishes there. -/
theorem IsMorseSupported.mem_boundary_iff (hf : IsMorseSupported n k f) {x : M} :
    x ∈ (𝓡∂ n).boundary M ↔ f x = 0 := by
  rw [hf.boundary_eq_zeroLocus]
  rfl

/-- A Morse-supported function is strictly positive at every interior point. -/
theorem IsMorseSupported.pos_of_mem_interior (hf : IsMorseSupported n k f) {x : M}
    (hx : x ∈ (𝓡∂ n).interior M) : 0 < f x := by
  refine lt_of_le_of_ne (hf.nonneg x) ?_
  intro h0
  have hmem : x ∈ (𝓡∂ n).boundary M := hf.mem_boundary_iff.2 h0.symm
  exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx hmem

/-- A point lies in the manifold interior iff `f` is strictly positive there. -/
theorem IsMorseSupported.mem_interior_iff_pos (hf : IsMorseSupported n k f) {x : M} :
    x ∈ (𝓡∂ n).interior M ↔ 0 < f x := by
  refine ⟨hf.pos_of_mem_interior, fun hpos ↦ ?_⟩
  rw [← (𝓡∂ n).compl_boundary, mem_compl_iff, hf.mem_boundary_iff]
  exact hpos.ne'

/-- The manifold boundary is closed when `M` supports a Morse-supported function. -/
theorem IsMorseSupported.isClosed_boundary (hf : IsMorseSupported n k f) :
    IsClosed ((𝓡∂ n).boundary M) :=
  (𝓡∂ n).isClosed_boundary hf.ne_zero

/-- The manifold boundary is compact when `M` supports a Morse-supported function. -/
theorem IsMorseSupported.isCompact_boundary (hf : IsMorseSupported n k f) :
    IsCompact ((𝓡∂ n).boundary M) := by
  have : CompactSpace M := hf.compactSpace
  exact hf.isClosed_boundary.isCompact

/-- The manifold interior is open when `M` supports a Morse-supported function. -/
theorem IsMorseSupported.isOpen_interior (hf : IsMorseSupported n k f) :
    IsOpen ((𝓡∂ n).interior M) :=
  (𝓡∂ n).isOpen_interior hf.ne_zero

/-- By `(M3)`, for every `t ∈ [0, a]`, the zero-locus subset `{p | (p : M) ∈ f ⁻¹' {0}}` is
homotopy equivalent to the sublevel set `f ⁻¹' Set.Icc 0 t`. -/
theorem IsMorseSupported.nonempty_homotopyEquiv_sublevel (hf : IsMorseSupported n k f) :
    ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) a,
      Nonempty ({p : ↥(f ⁻¹' Set.Icc 0 t) | (p : M) ∈ f ⁻¹' {0}} ≃ₕ
        ↥(f ⁻¹' Set.Icc 0 t)) := by
  obtain ⟨a, ha, hretract⟩ := hf.boundary_deformation_retract
  exact ⟨a, ha, fun t ht ↦ (hretract t ht).nonempty_homotopyEquiv⟩

/-- Consequently, for every `t ∈ [0, a]`, the manifold boundary `↥((𝓡∂ n).boundary M)` is
homotopy equivalent to the sublevel set `↥(f ⁻¹' Set.Icc 0 t)`. -/
theorem IsMorseSupported.nonempty_homotopyEquiv_boundary_sublevel (hf : IsMorseSupported n k f) :
    ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) a,
      Nonempty (↥((𝓡∂ n).boundary M) ≃ₕ ↥(f ⁻¹' Set.Icc 0 t)) := by
  obtain ⟨a, ha, hheq⟩ := hf.nonempty_homotopyEquiv_sublevel
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  obtain ⟨e⟩ := hheq t ht
  have hsub : ↥((𝓡∂ n).boundary M) ≃ₜ {p : ↥(f ⁻¹' Set.Icc 0 t) | (p : M) ∈ f ⁻¹' {0}} :=
    { toFun := fun x ↦ ⟨⟨x.1, by
          have hx0 : f x.1 = 0 := hf.mem_boundary_iff.1 x.2
          simp [hx0, ht.1]⟩,
        by
          change x.1 ∈ f ⁻¹' {0}
          rw [hf.zero_locus]
          exact x.2⟩
      invFun := fun p ↦ ⟨p.1.1, by
        rw [← hf.zero_locus]
        exact p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hsub.toHomotopyEquiv.trans e⟩

/-- If `M` has nonempty interior, then any Morse-supported function on `M` attains a global
maximum, which must lie in `Manifold.interiorCriticalPoints n f`. -/
theorem IsMorseSupported.interiorCriticalPoints_nonempty_of_interior_nonempty
    (hf : IsMorseSupported n k f) (hne : ((𝓡∂ n).interior M).Nonempty) :
    (interiorCriticalPoints n f).Nonempty := by
  have : CompactSpace M := hf.compactSpace
  obtain ⟨x₀, hx₀⟩ := hne
  have huniv : (Set.univ : Set M).Nonempty := ⟨x₀, mem_univ x₀⟩
  obtain ⟨x, -, hx_max⟩ := isCompact_univ.exists_isMaxOn huniv hf.continuous.continuousOn
  have hx_pos : 0 < f x := (hf.pos_of_mem_interior hx₀).trans_le (hx_max (mem_univ x₀))
  have hx_int : x ∈ (𝓡∂ n).interior M := hf.mem_interior_iff_pos.2 hx_pos
  have hlmax : IsLocalMax f x := hx_max.isLocalMax univ_mem
  have hlmax_chart : IsLocalMax (f ∘ (extChartAt (𝓡∂ n) x).symm) (extChartAt (𝓡∂ n) x x) :=
    (by rwa [extChartAt_to_inv] :
      IsLocalMax f ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x))).comp_of_tendsto
      (continuousAt_extChartAt_symm x).tendsto
  refine ⟨x, mem_interiorCriticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.2
    ⟨hx_int, IsLocalMax.fderiv_eq_zero hlmax_chart⟩⟩

/-- Downward monotonicity of `Manifold.IsMorseSupported` in the smoothness exponent `m ≤ k`
(for `2 ≤ m`). -/
theorem IsMorseSupported.of_le {m : WithTop ℕ∞} (hm : (2 : WithTop ℕ∞) ≤ m) (hmk : m ≤ k)
    [IsManifold (𝓡∂ n) m M] (hf : IsMorseSupported n k f) :
    IsMorseSupported n m f where
  two_le := hm
  compactSpace := hf.compactSpace
  contMDiff := hf.contMDiff.of_le hmk
  nonneg := hf.nonneg
  zero_locus := hf.zero_locus
  interior_morse := hf.interior_morse
  finite_crit := hf.finite_crit
  boundary_deformation_retract := hf.boundary_deformation_retract

end MorseSupportedDef

/-! ### 3. Boundary-Isolation Finiteness Theorem -/

section BoundaryIsolation

variable {n : ℕ} [NeZero n] {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- Whenever every interior critical point is nondegenerate (`HasNondegenerateInteriorCrit n f`),
the set `Manifold.interiorCriticalPoints n f` has the discrete subtype topology. -/
theorem isDiscrete_interiorCriticalPoints [IsManifold (𝓡∂ n) k M] (hk : (1 : WithTop ℕ∞) ≤ k)
    {f : M → ℝ} (hnd : HasNondegenerateInteriorCrit n f) :
    IsDiscrete (interiorCriticalPoints n f) := by
  have : IsManifold (𝓡∂ n) 1 M := IsManifold.of_le hk
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [inf_principal_eq_bot]
  filter_upwards [(hnd.isManifoldNondegenerateCriticalPoint hx).eventually_notMem_criticalPoints]
    with y hy
  exact fun hyi ↦ hy (interiorCriticalPoints_subset_criticalPoints f hyi)

/-- If `V` contains the boundary `(𝓡∂ n).boundary M` and is disjoint from
`Manifold.interiorCriticalPoints n f`, then `interiorCriticalPoints n f` equals
`TauCeti.criticalPoints (𝓡∂ n) f ∩ Vᶜ`. -/
theorem interiorCriticalPoints_eq_criticalPoints_inter_compl_of_disjoint {f : M → ℝ} {V : Set M}
    (hBV : (𝓡∂ n).boundary M ⊆ V) (hV_disj : Disjoint V (interiorCriticalPoints n f)) :
    interiorCriticalPoints n f = TauCeti.criticalPoints (𝓡∂ n) f ∩ Vᶜ := by
  ext x
  constructor
  · intro hx
    exact ⟨interiorCriticalPoints_subset_criticalPoints f hx, hV_disj.notMem_of_mem_right hx⟩
  · rintro ⟨hx_crit, hx_notV⟩
    have hx_notB : x ∉ (𝓡∂ n).boundary M := fun hB ↦ hx_notV (hBV hB)
    have hx_int : x ∈ (𝓡∂ n).interior M := by
      rwa [← (𝓡∂ n).compl_boundary, mem_compl_iff]
    exact mem_interiorCriticalPoints_iff.2
      ⟨hx_int, TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1 hx_crit⟩

/-- If `f` is `C^k` (`1 ≤ k`) and `V` is an open neighborhood of `(𝓡∂ n).boundary M` disjoint from
`Manifold.interiorCriticalPoints n f`, then `interiorCriticalPoints n f` is closed in `M`. -/
theorem isClosed_interiorCriticalPoints_of_isOpen_boundary_disjoint [IsManifold (𝓡∂ n) k M]
    (hk : (1 : WithTop ℕ∞) ≤ k) {f : M → ℝ} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f) {V : Set M}
    (hV : IsOpen V) (hBV : (𝓡∂ n).boundary M ⊆ V)
    (hV_disj : Disjoint V (interiorCriticalPoints n f)) :
    IsClosed (interiorCriticalPoints n f) := by
  have : IsManifold (𝓡∂ n) 1 M := IsManifold.of_le hk
  rw [interiorCriticalPoints_eq_criticalPoints_inter_compl_of_disjoint hBV hV_disj]
  exact (TauCeti.isClosed_criticalPoints (hf.of_le hk)).inter hV.isClosed_compl

/-- **Boundary-isolation finiteness (open neighborhood version).** On a compact `C^k` (`2 ≤ k`)
manifold with boundary, if `f` is `C^k`, satisfies `HasNondegenerateInteriorCrit n f`, and has no
interior critical points in an open neighborhood `V` of `(𝓡∂ n).boundary M`, then
`interiorCriticalPoints n f` is finite. -/
theorem finite_interiorCriticalPoints_of_isOpen_boundary_disjoint [CompactSpace M]
    [IsManifold (𝓡∂ n) k M] (hk : (2 : WithTop ℕ∞) ≤ k) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f) (hnd : HasNondegenerateInteriorCrit n f)
    {V : Set M} (hV : IsOpen V) (hBV : (𝓡∂ n).boundary M ⊆ V)
    (hV_disj : Disjoint V (interiorCriticalPoints n f)) :
    (interiorCriticalPoints n f).Finite := by
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hclosed := isClosed_interiorCriticalPoints_of_isOpen_boundary_disjoint hk1 hf hV hBV hV_disj
  exact hclosed.isCompact.finite (isDiscrete_interiorCriticalPoints hk1 hnd)

/-- **Boundary-isolation finiteness (`𝓝ˢ` neighborhood version).** On a compact `C^k` (`2 ≤ k`)
manifold with boundary, if `f` is `C^k`, satisfies `HasNondegenerateInteriorCrit n f`, and admits
a neighborhood `V ∈ 𝓝ˢ ((𝓡∂ n).boundary M)` disjoint from `interiorCriticalPoints n f`, then
`interiorCriticalPoints n f` is finite. -/
theorem finite_interiorCriticalPoints_of_nhds_boundary [CompactSpace M] [IsManifold (𝓡∂ n) k M]
    (hk : (2 : WithTop ℕ∞) ≤ k) {f : M → ℝ} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f)
    (hnd : HasNondegenerateInteriorCrit n f) {V : Set M}
    (hV : V ∈ 𝓝ˢ ((𝓡∂ n).boundary M)) (hV_disj : Disjoint V (interiorCriticalPoints n f)) :
    (interiorCriticalPoints n f).Finite := by
  obtain ⟨U, hU_open, hBU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
  exact finite_interiorCriticalPoints_of_isOpen_boundary_disjoint hk hf hnd hU_open hBU
    (hV_disj.mono_left hUV)

/-- Corollary of `Manifold.finite_interiorCriticalPoints_of_nhds_boundary` stated directly in
terms of nonvanishing `mfderiv` on a boundary neighborhood `V ∈ 𝓝ˢ ((𝓡∂ n).boundary M)`. -/
theorem finite_interiorCriticalPoints_of_nhds_boundary_mfderiv_ne_zero [CompactSpace M]
    [IsManifold (𝓡∂ n) k M] (hk : (2 : WithTop ℕ∞) ≤ k) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f) (hnd : HasNondegenerateInteriorCrit n f) {V : Set M}
    (hV : V ∈ 𝓝ˢ ((𝓡∂ n).boundary M))
    (hreg : ∀ x ∈ V, mfderiv (𝓡∂ n) 𝓘(ℝ) f x ≠ 0) :
    (interiorCriticalPoints n f).Finite := by
  refine finite_interiorCriticalPoints_of_nhds_boundary hk hf hnd hV ?_
  rw [Set.disjoint_left]
  intro x hxV hx_crit
  exact hreg x hxV (mem_interiorCriticalPoints_iff.1 hx_crit).2

/-- Construct `Manifold.IsMorseSupported` from `(M1)`, `(M3)`, and a boundary neighborhood
disjoint from interior critical points; finiteness `(M2)` is deduced automatically from
`Manifold.finite_interiorCriticalPoints_of_nhds_boundary`. -/
theorem IsMorseSupported.of_nhds_boundary [CompactSpace M] [IsManifold (𝓡∂ n) k M]
    (hk : (2 : WithTop ℕ∞) ≤ k) {f : M → ℝ} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) k f)
    (hnonneg : ∀ x : M, 0 ≤ f x) (hzero : f ⁻¹' {0} = (𝓡∂ n).boundary M)
    (hnd : HasNondegenerateInteriorCrit n f) {V : Set M}
    (hV : V ∈ 𝓝ˢ ((𝓡∂ n).boundary M)) (hV_disj : Disjoint V (interiorCriticalPoints n f))
    (hretract : ∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) a,
      TauCeti.IsStrongDeformationRetract {p : ↥(f ⁻¹' Set.Icc 0 t) | (p : M) ∈ f ⁻¹' {0}}) :
    IsMorseSupported n k f where
  two_le := hk
  compactSpace := inferInstance
  contMDiff := hf
  nonneg := hnonneg
  zero_locus := hzero
  interior_morse := hnd
  finite_crit := finite_interiorCriticalPoints_of_nhds_boundary hk hf hnd hV hV_disj
  boundary_deformation_retract := hretract

end BoundaryIsolation

/-! ### 4. Concrete Examples -/

section Witnesses

open scoped unitInterval

private theorem isStrongDeformationRetract_of_exists_homotopy {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} (H : C(I × Y, Y)) (h0 : ∀ y : Y, H (0, y) = y) (h1 : ∀ y : Y, H (1, y) ∈ A)
    (hfix : ∀ (t : I), ∀ y ∈ A, H (t, y) = y) :
    TauCeti.IsStrongDeformationRetract A :=
  (TauCeti.isStrongDeformationRetract_iff_exists_homotopy A).2 ⟨H, h0, h1, hfix⟩

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 ∘L
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private theorem coordZeroCLM_apply (u : EuclideanSpace ℝ (Fin 1)) :
    coordZeroCLM u = u 0 :=
  rfl

private theorem extChartAt_unitInterval_interior_coord {x : Set.Icc (0 : ℝ) 1}
    (hx1 : x.1 < 1) :
    extChartAt (𝓡∂ 1) x x 0 = x.1 := by
  rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx1]
  simpa using iccLeftChart_extend_zero (x := 0) (y := 1) (p := x)

private theorem subtypeVal_extChartAt_unitInterval_interior_eventuallyEq {x : Set.Icc (0 : ℝ) 1}
    (hx0 : 0 < x.1) (hx1 : x.1 < 1) :
    (fun w : EuclideanSpace ℝ (Fin 1) ↦ (((extChartAt (𝓡∂ 1) x).symm w :
        Set.Icc (0 : ℝ) 1) : ℝ)) =ᶠ[𝓝 (extChartAt (𝓡∂ 1) x x)] fun w ↦ w 0 := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | 0 < w 0 ∧ w 0 < 1} :=
    (isOpen_Ioi.inter isOpen_Iio).preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hmem : extChartAt (𝓡∂ 1) x x ∈ {w : EuclideanSpace ℝ (Fin 1) | 0 < w 0 ∧ w 0 < 1} := by
    change 0 < extChartAt (𝓡∂ 1) x x 0 ∧ extChartAt (𝓡∂ 1) x x 0 < 1
    rw [extChartAt_unitInterval_interior_coord hx1]
    exact ⟨hx0, hx1⟩
  filter_upwards [hopen.mem_nhds hmem] with w hw
  simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx1,
    OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply]
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hw.1.le,
    IccLeftChart_symm_apply_of_le (by linarith [hw.2])]
  simp

private theorem mem_interior_unitInterval_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1) ↔ 0 < x.1 ∧ x.1 < 1 := by
  constructor
  · intro hx
    have hx_notB : x ∉ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) :=
      ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left hx
    rw [boundary_Icc] at hx_notB
    exact ⟨lt_of_le_of_ne x.2.1 (fun h ↦ hx_notB (Or.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne x.2.2 (fun h ↦ hx_notB (Or.inr (Subtype.ext h)))⟩
  · intro hx
    exact Icc_isInteriorPoint_interior (x := 0) (y := 1) hx

/-! #### Example 1: `f(x) = x * (1 - x)` on `[0, 1]` -/

/-- Standard Morse-supported function on the compact `1`-manifold with boundary
`Set.Icc (0 : ℝ) 1`: `x ↦ x * (1 - x)`. -/
def unitIntervalMorseFn (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  x.1 * (1 - x.1)

/-- Definitional formula for `Manifold.unitIntervalMorseFn`. -/
theorem unitIntervalMorseFn_def :
    unitIntervalMorseFn = fun x : Set.Icc (0 : ℝ) 1 ↦ x.1 * (1 - x.1) := by
  funext x
  rw [unitIntervalMorseFn]

/-- Evaluation formula for `Manifold.unitIntervalMorseFn`. -/
@[simp, grind =]
theorem unitIntervalMorseFn_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalMorseFn x = x.1 * (1 - x.1) := by
  rw [unitIntervalMorseFn]

private theorem contMDiff_subtypeVal_unitInterval {k : WithTop ℕ∞} :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) k (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
  intro z
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | w 0 < 1} :=
    isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  by_cases hz : z.1 < 1
  · have hlt : extChartAt (𝓡∂ 1) z z 0 < 1 := by
      rwa [extChartAt_unitInterval_interior_coord hz]
    have hev : (Subtype.val ∘ (extChartAt (𝓡∂ 1) z).symm) =ᶠ[𝓝[range (𝓡∂ 1)]
        extChartAt (𝓡∂ 1) z z] fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 := by
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hopen.mem_nhds hlt] with w hw hwr
      rw [range_modelWithCornersEuclideanHalfSpace] at hwr
      have hwr0 : 0 ≤ w 0 := hwr
      simp only [Function.comp_apply, extChartAt, Icc_chartedSpaceChartAt_of_le_top hz,
        OpenPartialHomeomorph.extend_coe_symm]
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hwr0,
        IccLeftChart_symm_apply_of_le (by linarith [hw])]
      simp
    have hproj : ContDiff ℝ k (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
      coordZeroCLM.contDiff.of_le le_top
    have hval : (Subtype.val ∘ (extChartAt (𝓡∂ 1) z).symm) (extChartAt (𝓡∂ 1) z z) =
        extChartAt (𝓡∂ 1) z z 0 := by
      simp only [Function.comp_apply, (extChartAt (𝓡∂ 1) z).left_inv (mem_extChartAt_source z),
        extChartAt_unitInterval_interior_coord hz]
    exact hproj.contDiffWithinAt.congr_of_eventuallyEq hev hval
  · have hz1 : (1 : ℝ) ≤ z.1 := le_of_not_gt hz
    have hzeq : z.1 = 1 := le_antisymm z.2.2 hz1
    have hztop : z = ⊤ := Subtype.ext hzeq
    have hchart : chartAt (EuclideanHalfSpace 1) z = IccRightChart 0 1 :=
      Icc_chartedSpaceChartAt_of_top_le hz1
    have hz_coord : extChartAt (𝓡∂ 1) z z 0 = 0 := by
      rw [extChartAt, hchart, hztop, IccRightChart_extend_top]
      simp
    have hev : (Subtype.val ∘ (extChartAt (𝓡∂ 1) z).symm) =ᶠ[𝓝[range (𝓡∂ 1)]
        extChartAt (𝓡∂ 1) z z] fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - w 0 := by
      refine eventually_nhdsWithin_iff.2 ?_
      have hlt1 : extChartAt (𝓡∂ 1) z z ∈ {w : EuclideanSpace ℝ (Fin 1) | w 0 < 1} := by
        change extChartAt (𝓡∂ 1) z z 0 < 1
        rw [hz_coord]
        norm_num
      filter_upwards [hopen.mem_nhds hlt1] with w hw hwr
      rw [range_modelWithCornersEuclideanHalfSpace] at hwr
      have hwr0 : 0 ≤ w 0 := hwr
      simp only [Function.comp_apply, extChartAt, hchart, OpenPartialHomeomorph.extend_coe_symm]
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hwr0,
        IccRightChart_symm_apply_of_le (by linarith [hw])]
    have hproj : ContDiff ℝ k (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - w 0) :=
      (contDiff_const.sub coordZeroCLM.contDiff).of_le le_top
    have hval : (Subtype.val ∘ (extChartAt (𝓡∂ 1) z).symm) (extChartAt (𝓡∂ 1) z z) =
        1 - extChartAt (𝓡∂ 1) z z 0 := by
      simp only [Function.comp_apply, (extChartAt (𝓡∂ 1) z).left_inv (mem_extChartAt_source z),
        hz_coord, hzeq, sub_zero]
    exact hproj.contDiffWithinAt.congr_of_eventuallyEq hev hval

/-- `Manifold.unitIntervalMorseFn` is `C^k`-smooth for every smoothness exponent
`k : WithTop ℕ∞`. -/
theorem contMDiff_unitIntervalMorseFn {k : WithTop ℕ∞} :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) k unitIntervalMorseFn := by
  have hg : ContDiff ℝ k (fun t : ℝ ↦ t * (1 - t)) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).of_le le_top
  change ContMDiff (𝓡∂ 1) 𝓘(ℝ) k ((fun t : ℝ ↦ t * (1 - t)) ∘ Subtype.val)
  exact hg.contMDiff.comp contMDiff_subtypeVal_unitInterval

private def unitIntervalModelFn (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  u 0 * (1 - u 0)

private theorem fderiv_unitIntervalModelFn (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ unitIntervalModelFn u = (1 - 2 * u 0) • coordZeroCLM := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - coordZeroCLM w)
      (-coordZeroCLM) u :=
    coordZeroCLM.hasFDerivAt.const_sub (1 : ℝ)
  have hf : HasFDerivAt unitIntervalModelFn
      (u 0 • (-coordZeroCLM) + (1 - u 0) • coordZeroCLM) u :=
    coordZeroCLM.hasFDerivAt.fun_mul h1
  rw [hf.fderiv]
  ext v
  simp [coordZeroCLM_apply]
  ring

private theorem unitIntervalMorseFn_comp_extChartAt_eventuallyEq {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1)) :
    unitIntervalMorseFn ∘ (extChartAt (𝓡∂ 1) x).symm =ᶠ[𝓝 (extChartAt (𝓡∂ 1) x x)]
      unitIntervalModelFn := by
  obtain ⟨hx0, hx1⟩ := mem_interior_unitInterval_iff.1 hx
  filter_upwards [subtypeVal_extChartAt_unitInterval_interior_eventuallyEq hx0 hx1] with w hw
  dsimp only [Function.comp_apply, unitIntervalMorseFn_apply, unitIntervalModelFn]
  rw [unitIntervalMorseFn_apply, hw]

/-- The sole interior critical point of `Manifold.unitIntervalMorseFn` is `1 / 2`. -/
theorem interiorCriticalPoints_unitIntervalMorseFn :
    interiorCriticalPoints 1 unitIntervalMorseFn = {⟨1 / 2, by norm_num⟩} := by
  ext x
  rw [mem_interiorCriticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
  constructor
  · rintro ⟨hx, hf⟩
    obtain ⟨_, hx1⟩ := mem_interior_unitInterval_iff.1 hx
    rw [(unitIntervalMorseFn_comp_extChartAt_eventuallyEq hx).fderiv_eq,
      fderiv_unitIntervalModelFn] at hf
    have hval := DFunLike.congr_fun hf (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    simp only [smul_apply, coordZeroCLM_apply, smul_eq_mul, zero_apply, mul_one,
      extChartAt_unitInterval_interior_coord hx1] at hval
    exact Set.mem_singleton_iff.2 (Subtype.ext (by linarith))
  · intro hx
    obtain rfl : x = ⟨1 / 2, by norm_num⟩ := Set.mem_singleton_iff.1 hx
    have hx_int : (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
        (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1) :=
      mem_interior_unitInterval_iff.2 ⟨by norm_num, by norm_num⟩
    refine ⟨hx_int, ?_⟩
    rw [(unitIntervalMorseFn_comp_extChartAt_eventuallyEq hx_int).fderiv_eq,
      fderiv_unitIntervalModelFn,
      extChartAt_unitInterval_interior_coord (x := ⟨1 / 2, by norm_num⟩) (by norm_num)]
    norm_num

/-- Every interior critical point of `Manifold.unitIntervalMorseFn` is nondegenerate. -/
theorem hasNondegenerateInteriorCrit_unitIntervalMorseFn :
    HasNondegenerateInteriorCrit 1 unitIntervalMorseFn := by
  intro x hx
  rw [interiorCriticalPoints_unitIntervalMorseFn, Set.mem_singleton_iff] at hx
  subst hx
  set p₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hp₀_int : p₀ ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1) :=
    mem_interior_unitInterval_iff.2 ⟨by norm_num, by norm_num⟩
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  refine TauCeti.IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_
    (unitIntervalMorseFn_comp_extChartAt_eventuallyEq hp₀_int).symm
  have hcd : ContDiff ℝ 2 unitIntervalModelFn :=
    coordZeroCLM.contDiff.mul (contDiff_const.sub coordZeroCLM.contDiff)
  have hf_eq : fderiv ℝ unitIntervalModelFn =
      fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 - 2 * u 0) • coordZeroCLM :=
    funext fderiv_unitIntervalModelFn
  have hsecond : fderiv ℝ (fderiv ℝ unitIntervalModelFn) (extChartAt (𝓡∂ 1) p₀ p₀) =
      (-2 : ℝ) • (coordZeroCLM.smulRight coordZeroCLM) := by
    rw [hf_eq]
    have hsc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ 1 - 2 * coordZeroCLM u)
        ((-2 : ℝ) • coordZeroCLM) (extChartAt (𝓡∂ 1) p₀ p₀) := by
      convert (coordZeroCLM.hasFDerivAt.const_mul (2 : ℝ)).const_sub (1 : ℝ) using 1
      ext v; simp
    have hsm : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 - 2 * u 0) • coordZeroCLM)
        (extChartAt (𝓡∂ 1) p₀ p₀) =
        ((-2 : ℝ) • coordZeroCLM).smulRight coordZeroCLM :=
      (hsc.smul_const coordZeroCLM).fderiv
    rw [hsm]
    ext v w
    simp [coordZeroCLM_apply]
    ring
  have hinv : (fderiv ℝ (fderiv ℝ unitIntervalModelFn) (extChartAt (𝓡∂ 1) p₀ p₀)).IsInvertible := by
    rw [hsecond]
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    let invMap : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun φ ↦ (-(1 / 2 : ℝ) * φ e₁) • e₁
        map_add' := fun φ ψ ↦ by simp only [add_apply, mul_add, add_smul]
        map_smul' := fun c φ ↦ by
          simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [smul_smul]; ring_nf
        cont := (((ContinuousLinearMap.apply ℝ ℝ e₁).continuous.const_mul
          (-(1 / 2 : ℝ))).smul continuous_const) }
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := invMap) ?_ ?_
    · ext φ v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        coordZeroCLM_apply, smul_eq_mul, ContinuousLinearMap.id_apply, invMap]
      have hv : v = (v 0) • e₁ := by ext i; rw [Subsingleton.elim i 0]; simp [e₁]
      conv_rhs => rw [hv]
      simp only [map_smul, smul_eq_mul, e₁]
      change (-2 * (-(1 / 2) * φ (WithLp.toLp 2 fun _ ↦ 1) * 1 * v 0)) =
        v 0 * φ (WithLp.toLp 2 fun _ ↦ 1)
      ring
    · ext v i
      rw [Subsingleton.elim i 0]
      simp [invMap, coordZeroCLM_apply, e₁]; ring
  have hp₀_coord : extChartAt (𝓡∂ 1) p₀ p₀ 0 = 1 / 2 :=
    extChartAt_unitInterval_interior_coord (x := p₀) (by norm_num)
  refine ⟨hcd.contDiffAt, ?_, hinv⟩
  rw [fderiv_unitIntervalModelFn, hp₀_coord]; norm_num

/-- For every `k : WithTop ℕ∞` with `2 ≤ k`, `x ↦ x * (1 - x)` is Morse-supported on
`Set.Icc (0 : ℝ) 1`. -/
theorem isMorseSupported_unitIntervalMorseFn {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k) :
    IsMorseSupported 1 k unitIntervalMorseFn where
  two_le := hk
  compactSpace := inferInstance
  contMDiff := contMDiff_unitIntervalMorseFn
  nonneg x := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  zero_locus := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, unitIntervalMorseFn_apply, mul_eq_zero,
      sub_eq_zero, boundary_Icc, mem_insert_iff]
    constructor
    · rintro (hx0 | hx1)
      · exact Or.inl (Subtype.ext hx0)
      · exact Or.inr (Subtype.ext hx1.symm)
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
  interior_morse := hasNondegenerateInteriorCrit_unitIntervalMorseFn
  finite_crit := by
    rw [interiorCriticalPoints_unitIntervalMorseFn]
    exact finite_singleton _
  boundary_deformation_retract := by
    refine ⟨1 / 8, by norm_num, fun t ht ↦ ?_⟩
    let Y := ↥(unitIntervalMorseFn ⁻¹' Set.Icc (0 : ℝ) t)
    have hnot_half : ∀ p : Y, p.1.1 ≠ 1 / 2 := by
      intro p hp
      have hpt : unitIntervalMorseFn p.1 ≤ t := p.2.2
      rw [unitIntervalMorseFn_apply, hp] at hpt
      linarith [ht.2]
    have hstep : ∀ (s : I) (p : Y),
        (if p.1.1 < 1 / 2 then (1 - (s : ℝ)) * p.1.1 else (1 - (s : ℝ)) * p.1.1 + (s : ℝ)) ∈
          Set.Icc (0 : ℝ) 1 := by
      intro s p
      have hs0 : (0 : ℝ) ≤ s := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      split_ifs
      · exact ⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.1, p.1.2.2]⟩
      · exact ⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩
    have hc : Continuous (fun q : I × Y ↦ (q.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hs : Continuous (fun q : I × Y ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    let S : Set (I × Y) := {q | q.2.1.1 < 1 / 2}
    have hS_eq : S = {q : I × Y | q.2.1.1 ≤ 1 / 2} := by
      ext q
      simp only [S, Set.mem_ofPred_eq]
      exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hnot_half q.2)⟩
    have hclopen : IsClopen S :=
      ⟨by rw [hS_eq]; exact isClosed_Iic.preimage hc, isOpen_Iio.preimage hc⟩
    have hfr : frontier S = ∅ := hclopen.frontier_eq
    have hcont_raw : Continuous (fun q : I × Y ↦
        if q.2.1.1 < 1 / 2 then (1 - (q.1 : ℝ)) * q.2.1.1
        else (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ)) :=
      Continuous.if (fun _ ha ↦ False.elim (by
          change _ ∈ frontier S at ha; rw [hfr] at ha; exact ha))
        ((continuous_const.sub hs).mul hc) (((continuous_const.sub hs).mul hc).add hs)
    have hsublevel : ∀ q : I × Y,
        ⟨if q.2.1.1 < 1 / 2 then (1 - (q.1 : ℝ)) * q.2.1.1
          else (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ), hstep q.1 q.2⟩ ∈
          unitIntervalMorseFn ⁻¹' Set.Icc (0 : ℝ) t := by
      intro q
      refine ⟨mul_nonneg (hstep q.1 q.2).1 (sub_nonneg.mpr (hstep q.1 q.2).2), ?_⟩
      have hs0 : (0 : ℝ) ≤ q.1 := q.1.2.1
      have hs1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have hpt : q.2.1.1 * (1 - q.2.1.1) ≤ t := q.2.2.2
      change (if q.2.1.1 < 1 / 2 then (1 - (q.1 : ℝ)) * q.2.1.1
        else (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ)) *
        (1 - if q.2.1.1 < 1 / 2 then (1 - (q.1 : ℝ)) * q.2.1.1
          else (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ)) ≤ t
      split_ifs with hlt
      · have hdiff : q.2.1.1 * (1 - q.2.1.1) -
            ((1 - (q.1 : ℝ)) * q.2.1.1) * (1 - (1 - (q.1 : ℝ)) * q.2.1.1) =
            ((q.1 : ℝ) * q.2.1.1) * (1 - (2 - (q.1 : ℝ)) * q.2.1.1) := by ring
        have h1 : 0 ≤ (q.1 : ℝ) * q.2.1.1 := mul_nonneg hs0 q.2.1.2.1
        have h2 : (2 - (q.1 : ℝ)) * q.2.1.1 ≤ 1 := by nlinarith [q.2.1.2.1]
        linarith [mul_nonneg h1 (sub_nonneg.mpr h2)]
      · have hgt : 1 / 2 ≤ q.2.1.1 := le_of_not_gt hlt
        have hdiff : q.2.1.1 * (1 - q.2.1.1) -
            ((1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ)) *
              (1 - ((1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ))) =
            ((q.1 : ℝ) * (1 - q.2.1.1)) * (1 - (2 - (q.1 : ℝ)) * (1 - q.2.1.1)) := by ring
        have h1 : 0 ≤ (q.1 : ℝ) * (1 - q.2.1.1) := mul_nonneg hs0 (sub_nonneg.mpr q.2.1.2.2)
        have h2 : (2 - (q.1 : ℝ)) * (1 - q.2.1.1) ≤ 1 := by nlinarith [q.2.1.2.2]
        linarith [mul_nonneg h1 (sub_nonneg.mpr h2)]
    let Hfun : I × Y → Y := fun q ↦
      ⟨⟨if q.2.1.1 < 1 / 2 then (1 - (q.1 : ℝ)) * q.2.1.1
        else (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ), hstep q.1 q.2⟩, hsublevel q⟩
    let H : C(I × Y, Y) := ⟨Hfun, (hcont_raw.subtype_mk _).subtype_mk _⟩
    refine isStrongDeformationRetract_of_exists_homotopy H ?_ ?_ ?_
    · intro p; ext1; ext1; dsimp [H, Hfun]; split_ifs <;> simp
    · intro p
      change (H (1, p)).1 ∈ unitIntervalMorseFn ⁻¹' {0}
      dsimp [H, Hfun]
      simp only [mem_preimage, mem_singleton_iff, unitIntervalMorseFn_apply]
      split_ifs <;> simp
    · intro s p hp
      change p.1 ∈ unitIntervalMorseFn ⁻¹' {0} at hp
      simp only [mem_preimage, mem_singleton_iff, unitIntervalMorseFn_apply, mul_eq_zero,
        sub_eq_zero] at hp
      ext1; ext1; dsimp [H, Hfun]
      rcases hp with hp0 | hp1
      · split_ifs with hlt
        · rw [hp0]; ring
        · exfalso; apply hlt; linarith
      · split_ifs with hlt
        · exfalso; linarith
        · rw [← hp1]; ring


/-! #### Witness 2: `f(x) = 1 - ‖x‖ ^ 2` on the `n`-dimensional closed unit ball (`n ≥ 1`) -/

/-- Canonical positive `IsMorseSupported` witness on the compact `n`-dimensional closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`: `x ↦ 1 - ‖x‖ ^ 2`. -/
def closedBallMorseFn (n : ℕ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2

/-- Definitional formula for `Manifold.closedBallMorseFn`. -/
theorem closedBallMorseFn_def (n : ℕ) :
    closedBallMorseFn n =
      fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  funext x
  rw [closedBallMorseFn]

/-- Evaluation formula for `Manifold.closedBallMorseFn`. -/
@[simp, grind =]
theorem closedBallMorseFn_apply {n : ℕ}
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBallMorseFn n x = 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [closedBallMorseFn]

/-- `Manifold.closedBallMorseFn n` is `C^k`-smooth for every smoothness exponent
`k : WithTop ℕ∞`. -/
theorem contMDiff_closedBallMorseFn (n : ℕ) [NeZero n] {k : WithTop ℕ∞} :
    ContMDiff (𝓡∂ n) 𝓘(ℝ) k (closedBallMorseFn n) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hg : ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).of_le le_top
  exact hg.contMDiff.comp TauCeti.contMDiff_subtypeVal_closedBall

private theorem fderiv_one_sub_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) :
    fderiv ℝ (fun z : E ↦ 1 - ‖z‖ ^ 2) y = (-2 : ℝ) • innerSL ℝ y := by
  have hd : HasFDerivAt (fun z : E ↦ 1 - ‖z‖ ^ 2)
      (-(2 • innerSL ℝ y ∘L ContinuousLinearMap.id ℝ E)) y :=
    ((hasFDerivAt_id y).norm_sq).const_sub (1 : ℝ)
  rw [hd.fderiv]
  ext v
  simp

private theorem innerSL_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) :
    innerSL ℝ y = 0 ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy
    have h1 := DFunLike.congr_fun h y
    simp only [zero_apply] at h1
    change inner ℝ y y = 0 at h1
    rw [real_inner_self_eq_norm_sq] at h1
    exact hy (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  · rintro rfl
    simp

/-- The sole interior critical point of `Manifold.closedBallMorseFn n` is the origin `0`. -/
theorem interiorCriticalPoints_closedBallMorseFn (n : ℕ) [NeZero n] :
    interiorCriticalPoints n (closedBallMorseFn n) =
      {⟨0, Metric.mem_closedBall_self zero_le_one⟩} := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  ext x
  have hdiff_val : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) x :=
    (TauCeti.contMDiff_subtypeVal_closedBall (n := n) (k := 1)).mdifferentiable one_ne_zero x
  have hg_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).of_le le_top
  have hdiff_g : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) x.1 :=
    (hg_cd.contDiffAt.differentiableAt two_ne_zero).mdifferentiableAt
  have hmf : mfderiv (𝓡∂ n) 𝓘(ℝ) (closedBallMorseFn n) x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) x.1).comp
          (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
              EuclideanSpace ℝ (Fin n)) x) :=
    mfderiv_comp x hdiff_g hdiff_val
  let e : TangentSpace (𝓡∂ n) x ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    TauCeti.subtypeValClosedBallTangentEquiv (n := n) x
  have he := TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n) x
  have hsurj : Function.Surjective (fun w : TangentSpace (𝓡∂ n) x ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Subtype.val x w)) := by
    intro v
    obtain ⟨w, hw⟩ := e.surjective v
    refine ⟨w, ?_⟩
    have hew := DFunLike.congr_fun he w
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hew
    exact hew.symm.trans hw
  simp only [mem_interiorCriticalPoints_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h0⟩
    rw [hmf] at h0
    have hg0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) x.1 = 0 := by
      ext v
      obtain ⟨w, rfl⟩ := hsurj v
      have h0w := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 - ‖x.1‖ ^ 2))
        (DFunLike.congr_fun h0 w)
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 - ‖x.1‖ ^ 2))
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
          (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) x.1)
          ((mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Subtype.val x) w)) = 0 at h0w
      simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, map_zero,
        zero_apply] using h0w
    rw [fderiv_one_sub_norm_sq, smul_eq_zero] at hg0
    rcases hg0 with hneg | hnorm
    · norm_num at hneg
    · exact Subtype.ext ((innerSL_eq_zero_iff x.1).1 hnorm)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · change (𝓡∂ n).IsInteriorPoint (⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      rw [TauCeti.isInteriorPoint_closedBall_iff]; simp
    · rw [hmf]
      ext w
      change ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
          (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) 0)
          ((mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Subtype.val
            ⟨0, Metric.mem_closedBall_self zero_le_one⟩) w)) = 0
      simp [mfderiv_eq_fderiv, fderiv_one_sub_norm_sq]

/-- Every interior critical point of `Manifold.closedBallMorseFn n` is nondegenerate. -/
theorem hasNondegenerateInteriorCrit_closedBallMorseFn (n : ℕ) [NeZero n] :
    HasNondegenerateInteriorCrit n (closedBallMorseFn n) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro x hx
  rw [interiorCriticalPoints_closedBallMorseFn, Set.mem_singleton_iff] at hx
  subst hx
  set p₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  obtain ⟨φ, -, hchart⟩ := TauCeti.exists_chartAt_closedBall_eq (n := n) p₀
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let c : EuclideanSpace ℝ (Fin n) := -e₀
  let z₀ : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) p₀ p₀
  have hp₀_int : (𝓡∂ n).IsInteriorPoint p₀ := by
    rw [TauCeti.isInteriorPoint_closedBall_iff]; simp [p₀]
  have hz0_pos : 0 < z₀ 0 := by
    simpa [z₀, ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
      using hp₀_int
  have hzc : z₀ ≠ c := by
    intro heq
    have h0 := congrArg (· (0 : Fin n)) heq
    have hc0 : c 0 = -1 := by simp [c, e₀]
    linarith
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ φ.symm (EuclideanGeometry.inversion c √2 y)
  have hψ_cd : ContDiffAt ℝ 2 ψ z₀ :=
    (φ.symm.contDiff.contDiffAt.comp _ (EuclideanGeometry.contDiffAt_inversion hzc)).of_le le_top
  have hψ_inv : (fderiv ℝ ψ z₀).IsInvertible := by
    let L := (EuclideanGeometry.inversionFDerivEquiv c z₀ √2 (by positivity) hzc).trans
      φ.symm.toContinuousLinearEquiv
    have hd : HasFDerivAt ψ L.toContinuousLinearMap z₀ :=
      φ.symm.toContinuousLinearEquiv.hasFDerivAt.comp z₀
        (EuclideanGeometry.hasFDerivAt_inversionFDerivEquiv c z₀ √2 (by positivity) hzc)
    rw [hd.fderiv]
    exact ⟨L, rfl⟩
  have hev : (closedBallMorseFn n ∘ (extChartAt (𝓡∂ n) p₀).symm) =ᶠ[𝓝 z₀]
      (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) ∘ ψ := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y 0} :=
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0)
    filter_upwards [hopen.mem_nhds hz0_pos] with y hy
    simp only [Function.comp_apply, closedBallMorseFn_apply, extChartAt, hchart,
      OpenPartialHomeomorph.extend_coe_symm, ψ]
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy.le,
      TauCeti.closedBallChart_symm_apply_coe]
  have hψz₀ : ψ z₀ = 0 := by
    have hval : ((extChartAt (𝓡∂ n) p₀).symm z₀ : EuclideanSpace ℝ (Fin n)) = 0 :=
      congrArg Subtype.val ((extChartAt (𝓡∂ n) p₀).left_inv (mem_extChartAt_source p₀))
    simp only [extChartAt, hchart, OpenPartialHomeomorph.extend_coe_symm,
      Function.comp_apply] at hval
    rwa [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0_pos.le,
      TauCeti.closedBallChart_symm_apply_coe] at hval
  refine TauCeti.IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ hev.symm
  have hg_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).of_le le_top
  have hg_nd : TauCeti.IsNondegenerateCriticalPoint
      (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) 0 := by
    refine ⟨hg_cd.contDiffAt, by simp [fderiv_one_sub_norm_sq], ?_⟩
    have hf2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2)) 0 =
        (-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
      have heq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) =
          fun y ↦ (-2 : ℝ) • (innerSL ℝ y) :=
        funext fderiv_one_sub_norm_sq
      rw [heq]
      exact ((-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))).fderiv
    rw [hf2]
    let dEquiv := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    let invL : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun φ ↦ (-(1 / 2 : ℝ)) • dEquiv.symm φ
        map_add' := fun φ ψ ↦ by simp [map_add, smul_add]
        map_smul' := fun c φ ↦ by simp [smul_smul]; ring_nf
        cont := (continuous_const (y := (-(1 / 2 : ℝ)))).smul dEquiv.symm.continuous }
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := invL) ?_ ?_
    · ext φ v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        invL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      change (-2 : ℝ) * inner ℝ ((-(1 / 2 : ℝ)) • dEquiv.symm φ) v = φ v
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]; ring
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        invL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      have hsymm : (-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) v = (-2 : ℝ) • dEquiv v := rfl
      rw [hsymm, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; norm_num
  rw [← hψz₀] at hg_nd
  exact hg_nd.comp hψ_cd hψ_inv

/-- **Positive non-vacuity witness (all dimensions `n ≥ 1`).** For every `[NeZero n]` and every
`k : WithTop ℕ∞` with `2 ≤ k`, `x ↦ 1 - ‖x‖ ^ 2` is Morse-supported on the closed unit ball of
`EuclideanSpace ℝ (Fin n)`. -/
theorem isMorseSupported_closedBallMorseFn (n : ℕ) [NeZero n] {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k) :
    IsMorseSupported n k (closedBallMorseFn n) where
  two_le := hk
  compactSpace := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  contMDiff := contMDiff_closedBallMorseFn n
  nonneg x := by
    rw [closedBallMorseFn_apply, sub_nonneg]
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
  zero_locus := by
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [TauCeti.boundary_closedBall]
    ext x
    simp only [mem_preimage, mem_singleton_iff, closedBallMorseFn_apply, sub_eq_zero,
      mem_sphere_zero_iff_norm]
    have hnn : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; norm_num⟩
  interior_morse := hasNondegenerateInteriorCrit_closedBallMorseFn n
  finite_crit := by rw [interiorCriticalPoints_closedBallMorseFn]; exact finite_singleton _
  boundary_deformation_retract := by
    refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    let Y := ↥(closedBallMorseFn n ⁻¹' Set.Icc (0 : ℝ) t)
    have hnorm_pos : ∀ p : Y, 0 < ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ := by
      intro p
      have hp_le : 1 - ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ t := p.2.2
      have hsq : 1 / 2 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by linarith [ht.2]
      by_contra hle
      have h0 : ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 0 :=
        le_antisymm (le_of_not_gt hle) (norm_nonneg _)
      rw [h0] at hsq; norm_num at hsq
    let scale : I × Y → ℝ := fun q ↦
      (1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖
    have hscale_nonneg : ∀ q : I × Y, 0 ≤ scale q := by
      intro q
      have hs0 : (0 : ℝ) ≤ q.1 := q.1.2.1
      have hs1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have hnp : 0 < ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ := hnorm_pos q.2
      dsimp [scale]; positivity
    have hnorm_formula : ∀ q : I × Y,
        ‖scale q • (q.2.1 : EuclideanSpace ℝ (Fin n))‖ =
          (1 - (q.1 : ℝ)) * ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ + (q.1 : ℝ) := by
      intro q
      rw [norm_smul, Real.norm_of_nonneg (hscale_nonneg q)]
      have hne : ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := (hnorm_pos q.2).ne'
      dsimp [scale]; field_simp
    have hnorm_bounds : ∀ q : I × Y,
        ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ ≤ ‖scale q • (q.2.1 : EuclideanSpace ℝ (Fin n))‖ ∧
          ‖scale q • (q.2.1 : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
      intro q
      rw [hnorm_formula q]
      have hs0 : (0 : ℝ) ≤ q.1 := q.1.2.1
      have hs1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have hn1 : ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.1.2
      exact ⟨by nlinarith, by nlinarith⟩
    let Hfun : I × Y → Y := fun q ↦
      ⟨⟨scale q • (q.2.1 : EuclideanSpace ℝ (Fin n)),
          mem_closedBall_zero_iff.2 (hnorm_bounds q).2⟩, by
        refine ⟨?_, ?_⟩
        · simp only [closedBallMorseFn_apply, sub_nonneg]
          nlinarith [(hnorm_bounds q).2, norm_nonneg (scale q • (q.2.1 : EuclideanSpace ℝ (Fin n)))]
        · have hbd := (hnorm_bounds q).1
          have hn0 : 0 ≤ ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
          have hsq : ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
              ‖scale q • (q.2.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by nlinarith
          have hp_le : 1 - ‖(q.2.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ t := q.2.2.2
          change 1 - ‖scale q • (q.2.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ t
          linarith⟩
    have hcont_scale : Continuous scale := by
      refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop)
        (continuous_norm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_snd))) (fun q ↦ (hnorm_pos q.2).ne'))
    let H : C(I × Y, Y) :=
      ⟨Hfun, ((hcont_scale.smul (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_snd))).subtype_mk _).subtype_mk _⟩
    refine isStrongDeformationRetract_of_exists_homotopy H ?_ ?_ ?_
    · intro p; ext1; ext1; simp [H, Hfun, scale]
    · intro p
      change (H (1, p)).1 ∈ closedBallMorseFn n ⁻¹' {0}
      simp only [H, Hfun, ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff,
        closedBallMorseFn_apply, sub_eq_zero]
      have h1 : ‖scale ((1 : I), p) • (p.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        simpa using hnorm_formula ((1 : I), p)
      rw [h1]; norm_num
    · intro s p hp
      change p.1 ∈ closedBallMorseFn n ⁻¹' {0} at hp
      simp only [mem_preimage, mem_singleton_iff, closedBallMorseFn_apply, sub_eq_zero] at hp
      have hn1 : ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        have hnn := norm_nonneg (p.1 : EuclideanSpace ℝ (Fin n))
        nlinarith
      ext1; ext1; simp [H, Hfun, scale, hn1]

/-! #### Witness 3: Sharpness counterexample failing `(M1)` on `[0, 1]` -/

/-- Degenerate quartic function `x ↦ 1 / 16 - (x - 1 / 2) ^ 4` on `Set.Icc (0 : ℝ) 1`. It is `C^∞`,
nonnegative, vanishes precisely on `∂[0, 1]`, yet fails `(M1)` and `IsMorseSupported` because the
interior critical point `1 / 2` has vanishing second derivative. -/
def unitIntervalDegenerateFn (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 / 16 - (x.1 - 1 / 2) ^ 4

/-- Definitional formula for `Manifold.unitIntervalDegenerateFn`. -/
theorem unitIntervalDegenerateFn_def :
    unitIntervalDegenerateFn = fun x : Set.Icc (0 : ℝ) 1 ↦ 1 / 16 - (x.1 - 1 / 2) ^ 4 := by
  funext x
  rw [unitIntervalDegenerateFn]

/-- Evaluation formula for `Manifold.unitIntervalDegenerateFn`. -/
@[simp, grind =]
theorem unitIntervalDegenerateFn_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalDegenerateFn x = 1 / 16 - (x.1 - 1 / 2) ^ 4 := by
  rw [unitIntervalDegenerateFn]

/-- `Manifold.unitIntervalDegenerateFn` fails `Manifold.HasNondegenerateInteriorCrit 1`. -/
theorem not_hasNondegenerateInteriorCrit_unitIntervalDegenerateFn :
    ¬ HasNondegenerateInteriorCrit 1 unitIntervalDegenerateFn := by
  intro hnd
  set p₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hp₀_int : p₀ ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1) :=
    mem_interior_unitInterval_iff.2 ⟨by norm_num, by norm_num⟩
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 1 / 16 - (w 0 - 1 / 2) ^ 4
  have hev : (unitIntervalDegenerateFn ∘ (extChartAt (𝓡∂ 1) p₀).symm) =ᶠ[𝓝 (extChartAt (𝓡∂ 1)
      p₀ p₀)] g := by
    filter_upwards [subtypeVal_extChartAt_unitInterval_interior_eventuallyEq (x := p₀)
      (by norm_num) (by norm_num)] with w hw
    dsimp only [Function.comp_apply, unitIntervalDegenerateFn_apply, g]
    rw [unitIntervalDegenerateFn_apply, hw]
  have hg_fderiv : ∀ w : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ g w = (-4 * (w 0 - 1 / 2) ^ 3) • coordZeroCLM := by
    intro w
    have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ coordZeroCLM u - 1 / 2)
        coordZeroCLM w := by
      simpa using coordZeroCLM.hasFDerivAt.fun_sub (hasFDerivAt_const (1 / 2 : ℝ) w)
    have hd : HasFDerivAt g (-((4 • (coordZeroCLM w - 1 / 2) ^ (4 - 1)) • coordZeroCLM)) w :=
      (h0.pow 4).const_sub (1 / 16 : ℝ)
    rw [hd.fderiv]
    ext v; simp [coordZeroCLM_apply]
  have hp₀_coord : extChartAt (𝓡∂ 1) p₀ p₀ 0 = 1 / 2 :=
    extChartAt_unitInterval_interior_coord (x := p₀) (by norm_num)
  have hp₀_crit : p₀ ∈ interiorCriticalPoints 1 unitIntervalDegenerateFn := by
    rw [mem_interiorCriticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
    refine ⟨hp₀_int, ?_⟩
    rw [hev.fderiv_eq, hg_fderiv, hp₀_coord]; norm_num
  have hnd_g : TauCeti.IsNondegenerateCriticalPoint g (extChartAt (𝓡∂ 1) p₀ p₀) :=
    ((TauCeti.isManifoldNondegenerateCriticalPoint_iff (𝓡∂ 1)).1
      (hnd.isManifoldNondegenerateCriticalPoint hp₀_crit)).congr_of_eventuallyEq hev
  have hf2 : fderiv ℝ (fderiv ℝ g) (extChartAt (𝓡∂ 1) p₀ p₀) = 0 := by
    have hg_eq : fderiv ℝ g = fun w ↦ (-4 * (w 0 - 1 / 2) ^ 3) • coordZeroCLM :=
      funext hg_fderiv
    rw [hg_eq]
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -4 * (w 0 - 1 / 2) ^ 3)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (extChartAt (𝓡∂ 1) p₀ p₀) := by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ coordZeroCLM w - 1 / 2)
          coordZeroCLM (extChartAt (𝓡∂ 1) p₀ p₀) := by
        simpa using coordZeroCLM.hasFDerivAt.fun_sub (hasFDerivAt_const (1 / 2 : ℝ) _)
      convert (hsub.pow 3).const_mul (-4 : ℝ) using 1
      · ext u; rfl
      · rw [coordZeroCLM_apply, hp₀_coord]; norm_num
    rw [(h0.smul_const coordZeroCLM).fderiv]
    simp
  have hinj := hnd_g.isInvertible.injective
  rw [hf2] at hinj
  have h1 : (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := hinj (by simp)
  have h0 := congrArg (· (0 : Fin 1)) h1
  norm_num at h0

/-- **Negative sharpness witness.** `Manifold.unitIntervalDegenerateFn` fails
`Manifold.IsMorseSupported 1 k` for every smoothness exponent `k : WithTop ℕ∞`, even though it is
`C^∞`, nonnegative, and vanishes precisely on the boundary `∂[0, 1]`. -/
theorem not_isMorseSupported_unitIntervalDegenerateFn (k : WithTop ℕ∞) :
    ¬ IsMorseSupported 1 k unitIntervalDegenerateFn :=
  fun h ↦ not_hasNondegenerateInteriorCrit_unitIntervalDegenerateFn h.interior_morse

end Witnesses

end Manifold

end
