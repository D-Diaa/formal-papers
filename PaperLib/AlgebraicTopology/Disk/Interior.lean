module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import TauCeti.AlgebraicTopology.Disk

/-!
# Interior Balls, Radial Charts, and Punctured Euclidean Disks

For every dimension `n : ℕ` (including `n = 0`), this module develops the point-set and homotopy
properties of the open Euclidean unit ball `TopCat.ball n`, its canonical inclusion
`TopCat.ballInclusion n : 𝔹 n ⟶ 𝔻 n` into the closed unit disk `TopCat.disk n`, its coordinate
reindexing homeomorphisms onto Euclidean unit balls and spheres over arbitrary finite index types
`I` via bijections `Fin n ≃ I`, its radial homeomorphism onto `EuclideanSpace ℝ (ULift (Fin n))`
together with explicit forward and inverse formulas, the interior-boundary partition of
`TopCat.disk n`, and the strong deformation retraction of the punctured closed disk
`({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))` onto its boundary sphere `TopCat.diskBoundary n`.

## Main declarations

- `TauCeti.ballCenter`, `TauCeti.ballCenter_def`, `TauCeti.coe_ballCenter_down`,
  `TauCeti.ballInclusion_ballCenter`, `TauCeti.nonempty_ball`, `TauCeti.nonempty_disk`,
  `TauCeti.nontrivial_disk_succ`, `TauCeti.nontrivial_ball_succ`: canonical center `0` of `𝔹 n`,
  compatibility with `TauCeti.diskCenter`, nonemptiness in all dimensions, and nontriviality in
  positive dimensions.
- `TauCeti.TopCat.contractibleSpace_ball`, `TauCeti.TopCat.pathConnectedSpace_ball`,
  `TauCeti.TopCat.t3Space_ball`, `TauCeti.TopCat.locallyCompactSpace_ball`,
  `TauCeti.TopCat.pathConnectedSpace_disk`, `TauCeti.TopCat.locallyCompactSpace_disk`: topological
  contractibility, path-connectedness, regularity (`T₃`), and local compactness of `𝔹 n` and `𝔻 n`.
- `TauCeti.diskReindexHomeomorph`, `TauCeti.ballReindexHomeomorph`,
  `TauCeti.diskBoundaryReindexHomeomorph`, `TauCeti.diskHomeomorph`, `TauCeti.ballHomeomorph`,
  `TauCeti.ballHomeomorphEuclideanSpace`, `TauCeti.ballHomeomorphEuclideanSpace_apply`,
  `TauCeti.ballHomeomorph_ballHomeomorphEuclideanSpace_symm_apply`,
  `TauCeti.ballHomeomorphEuclideanSpace_symm_apply_down`,
  `TauCeti.coe_ballHomeomorphEuclideanSpace_symm_apply_down`,
  `TauCeti.isOpenEmbedding_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm`,
  `TauCeti.range_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm`: coordinate-reindexing
  homeomorphisms onto Euclidean closed balls, open balls, and unit spheres over any finite index
  type `I` via `σ : Fin n ≃ I` (specializing to `ULift (Fin n)`), the radial homeomorphism
  `𝔹 n ≃ₜ EuclideanSpace ℝ (ULift (Fin n))` with forward formula `(√(1 - ‖x‖ ^ 2))⁻¹ • x` and
  inverse formula `(√(1 + ‖v‖ ^ 2))⁻¹ • v`, and the open radial chart embedding into `𝔻 n`.
- `TauCeti.TopCat.coe_ballInclusion_apply_down`, `TauCeti.TopCat.norm_ballInclusion_lt_one`,
  `TauCeti.mem_range_ballInclusion_iff`, `TauCeti.diskCenter_mem_range_ballInclusion`,
  `TauCeti.range_ballInclusion_eq_compl_range_diskBoundaryInclusion`,
  `TauCeti.range_diskBoundaryInclusion_eq_compl_range_ballInclusion`,
  `TauCeti.disjoint_range_ballInclusion_range_diskBoundaryInclusion`,
  `TauCeti.range_ballInclusion_union_range_diskBoundaryInclusion`,
  `TauCeti.TopCat.isOpen_range_ballInclusion`, `TauCeti.TopCat.isOpenEmbedding_ballInclusion`,
  `TauCeti.TopCat.denseRange_ballInclusion`, `TauCeti.closure_range_ballInclusion`,
  `TauCeti.interior_range_diskBoundaryInclusion`, `TauCeti.frontier_range_ballInclusion`,
  `TauCeti.exists_mem_range_ballInclusion_one`, `TauCeti.exists_notMem_range_ballInclusion_one`:
  open-embedding structure of `TopCat.ballInclusion n`, disjoint union decomposition
  `𝔻 n = Set.range (TopCat.ballInclusion n) ∪ Set.range (TopCat.diskBoundaryInclusion n)`, density,
  empty interior of `∂𝔻 n`, frontier identity, and nontrivial positive/negative witnesses on `𝔻 1`.
- `TauCeti.puncturedDiskRetraction`, `TauCeti.puncturedDiskInclusion`,
  `TauCeti.puncturedDiskDeformationHomotopyRel`, `TauCeti.puncturedDiskHomotopyEquiv`,
  `TauCeti.puncturedDiskRetraction_disk_one_witness`: radial projection `w ↦ ‖w‖⁻¹ • w` from
  `({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))` onto `∂𝔻 n`, boundary inclusion into the
  punctured disk, straight-line strong deformation retraction fixing the boundary sphere pointwise,
  the resulting homotopy equivalence, and a nontrivial witness on `𝔻 1`.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology
open scoped ContinuousMap

universe u

namespace TauCeti.TopCat

/-- The inclusion `𝔹 n ⟶ 𝔻 n` of the open unit ball into the closed unit disk keeps the underlying
vector in `EuclideanSpace ℝ (Fin n)`. -/
@[grind =]
theorem coe_ballInclusion_apply_down (n : ℕ) (x : _root_.TopCat.ball.{u} n) :
    ((_root_.TopCat.ballInclusion.{u} n x :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      ((x : ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) :=
  (rfl)

/-- Every point in the image of `TopCat.ballInclusion n` has norm strictly less than `1`. -/
@[simp]
theorem norm_ballInclusion_lt_one {n : ℕ} (x : _root_.TopCat.ball.{u} n) :
    ‖(_root_.TopCat.ballInclusion.{u} n x).down.1‖ < 1 :=
  mem_ball_zero_iff.1 x.down.2

/-- The `n`-dimensional open Euclidean ball `TopCat.ball n` is contractible. -/
instance contractibleSpace_ball (n : ℕ) : ContractibleSpace (_root_.TopCat.ball.{u} n) := by
  change ContractibleSpace (ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  let hX : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.contractibleSpace_ball (x := 0) (r := 1) one_pos
  exact Homeomorph.ulift.contractibleSpace_iff.mpr hX

/-- The `n`-dimensional open Euclidean ball `TopCat.ball n` is path-connected. -/
scoped instance pathConnectedSpace_ball (n : ℕ) : PathConnectedSpace (_root_.TopCat.ball.{u} n) :=
  inferInstance

/-- The `n`-dimensional open Euclidean ball `TopCat.ball n` is a `T₃` space, being homeomorphic to
an open ball in Euclidean space. -/
instance t3Space_ball (n : ℕ) : T3Space (_root_.TopCat.ball.{u} n) :=
  inferInstanceAs (T3Space (ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The `n`-dimensional open Euclidean ball `TopCat.ball n` is locally compact, being homeomorphic
to an open subset of a finite-dimensional Euclidean space. -/
instance locallyCompactSpace_ball (n : ℕ) : LocallyCompactSpace (_root_.TopCat.ball.{u} n) := by
  change LocallyCompactSpace (ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hB : LocallyCompactSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isOpen_ball.locallyCompactSpace
  exact Homeomorph.ulift.locallyCompactSpace_iff.mpr hB

/-- The `n`-dimensional closed Euclidean disk `TopCat.disk n` is path-connected, as a contractible
space. -/
theorem pathConnectedSpace_disk (n : ℕ) : PathConnectedSpace (_root_.TopCat.disk.{u} n) :=
  inferInstance

/-- The `n`-dimensional closed Euclidean disk `TopCat.disk n` is locally compact, being compact and
Hausdorff (`T₃`). -/
theorem locallyCompactSpace_disk (n : ℕ) : LocallyCompactSpace (_root_.TopCat.disk.{u} n) :=
  inferInstance

end TauCeti.TopCat

namespace TauCeti

/-- The center `0` of the open Euclidean unit ball `TopCat.ball n`. -/
def ballCenter (n : ℕ) : _root_.TopCat.ball.{u} n :=
  (ULift.up ⟨0, Metric.mem_ball_self one_pos⟩ :
    ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Explicit `ULift` definition of `TauCeti.ballCenter`. -/
theorem ballCenter_def (n : ℕ) :
    ballCenter.{u} n =
      (ULift.up ⟨0, Metric.mem_ball_self one_pos⟩ :
        ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  (rfl)

/-- The underlying Euclidean vector of `TauCeti.ballCenter n` is `0`. -/
@[simp, grind =]
theorem coe_ballCenter_down (n : ℕ) :
    (((ballCenter.{u} n : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) = 0 :=
  (rfl)

/-- The open Euclidean unit ball `TopCat.ball n` is nonempty in every dimension `n : ℕ`. -/
scoped instance nonempty_ball (n : ℕ) : Nonempty (_root_.TopCat.ball.{u} n) :=
  ⟨ballCenter n⟩

/-- The closed Euclidean unit disk `TopCat.disk n` is nonempty in every dimension `n : ℕ`. -/
scoped instance nonempty_disk (n : ℕ) : Nonempty (_root_.TopCat.disk.{u} n) :=
  ⟨diskCenter n⟩

/-- The inclusion `TopCat.ballInclusion n` sends the center of `TopCat.ball n` to
`TauCeti.diskCenter n`. -/
@[simp, grind =]
theorem ballInclusion_ballCenter (n : ℕ) :
    _root_.TopCat.ballInclusion.{u} n (ballCenter n) = diskCenter n := by
  refine ULift.ext (Subtype.ext ?_)
  rw [TopCat.coe_ballInclusion_apply_down, coe_ballCenter_down, coe_diskCenter_down]

/-- In positive dimension `n + 1`, the closed Euclidean disk `TopCat.disk (n + 1)` is nontrivial. -/
instance nontrivial_disk_succ (n : ℕ) : Nontrivial (_root_.TopCat.disk.{u} (n + 1)) := by
  let p : _root_.TopCat.disk.{u} (n + 1) :=
    (ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩ :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  refine ⟨diskCenter (n + 1), p, ?_⟩
  intro h
  have hvec : (diskCenter.{u} (n + 1)).down.1 = p.down.1 :=
    congrArg (fun z : _root_.TopCat.disk.{u} (n + 1) ↦ z.down.1) h
  rw [coe_diskCenter_down] at hvec
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) hvec
  simp at h0

/-- In positive dimension `n + 1`, the open Euclidean ball `TopCat.ball (n + 1)` is nontrivial. -/
instance nontrivial_ball_succ (n : ℕ) : Nontrivial (_root_.TopCat.ball.{u} (n + 1)) := by
  have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 / 2 : ℝ) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_ball_zero_iff, PiLp.norm_single]
    norm_num
  let p : _root_.TopCat.ball.{u} (n + 1) := ULift.up ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), hmem⟩
  refine ⟨ballCenter (n + 1), p, ?_⟩
  intro h
  have hvec : (ballCenter.{u} (n + 1)).down.1 = p.down.1 :=
    congrArg (fun z : _root_.TopCat.ball.{u} (n + 1) ↦ z.down.1) h
  rw [coe_ballCenter_down] at hvec
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 / 2 : ℝ)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) hvec
  norm_num at h0

section Reindex

variable {n : ℕ} {I : Type*} [Fintype I]

/-- Coordinate-reindexing homeomorphism from `TopCat.disk n` onto the closed unit ball of
`EuclideanSpace ℝ I` induced by a bijection `σ : Fin n ≃ I`. -/
def diskReindexHomeomorph (σ : Fin n ≃ I) :
    _root_.TopCat.disk.{u} n ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ I) 1 :=
  Homeomorph.ulift.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp

/-- Explicit definition of `TauCeti.diskReindexHomeomorph`. -/
theorem diskReindexHomeomorph_def (σ : Fin n ≃ I) :
    diskReindexHomeomorph.{u} σ =
      (Homeomorph.ulift.trans <|
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp) :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.diskReindexHomeomorph σ z` in `EuclideanSpace ℝ I`. -/
@[simp, grind =]
theorem coe_diskReindexHomeomorph_apply (σ : Fin n ≃ I) (z : _root_.TopCat.disk.{u} n) :
    (diskReindexHomeomorph.{u} σ z : EuclideanSpace ℝ I) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ z.down.1 :=
  (rfl)

/-- Coordinate of `TauCeti.diskReindexHomeomorph σ z` at an index `j : I`. -/
theorem coe_diskReindexHomeomorph_apply_apply (σ : Fin n ≃ I) (z : _root_.TopCat.disk.{u} n)
    (j : I) :
    (diskReindexHomeomorph.{u} σ z : EuclideanSpace ℝ I) j = z.down.1 (σ.symm j) :=
  (rfl)

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of
`(TauCeti.diskReindexHomeomorph σ).symm v`. -/
@[simp, grind =]
theorem coe_diskReindexHomeomorph_symm_apply_down (σ : Fin n ≃ I)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ I) 1) :
    ((((diskReindexHomeomorph.{u} σ).symm v : _root_.TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm (v : EuclideanSpace ℝ I) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).injective
  rw [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.apply_symm_apply,
    ← coe_diskReindexHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Coordinates of the inverse of `TauCeti.diskReindexHomeomorph` at an index `i : Fin n`. -/
theorem diskReindexHomeomorph_symm_apply_down_apply (σ : Fin n ≃ I)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ I) 1) (i : Fin n) :
    ((((diskReindexHomeomorph.{u} σ).symm v : _root_.TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ I) (σ i) := by
  rw [coe_diskReindexHomeomorph_symm_apply_down]
  simp

/-- `TauCeti.diskReindexHomeomorph σ` sends `TauCeti.diskCenter n` to `0`. -/
@[simp, grind =]
theorem diskReindexHomeomorph_diskCenter (σ : Fin n ≃ I) :
    diskReindexHomeomorph.{u} σ (diskCenter n) = 0 := by
  ext j
  simp

/-- The inverse homeomorphism `(TauCeti.diskReindexHomeomorph σ).symm` sends `0` to
`TauCeti.diskCenter n`. -/
@[simp, grind =]
theorem diskReindexHomeomorph_symm_zero (σ : Fin n ≃ I) :
    (diskReindexHomeomorph.{u} σ).symm 0 = diskCenter.{u} n :=
  (diskReindexHomeomorph.{u} σ).symm_apply_eq.mpr (diskReindexHomeomorph_diskCenter.{u} σ).symm

/-- Coordinate-reindexing homeomorphism from `TopCat.ball n` onto the open unit ball of
`EuclideanSpace ℝ I` induced by a bijection `σ : Fin n ≃ I`. -/
def ballReindexHomeomorph (σ : Fin n ≃ I) :
    _root_.TopCat.ball.{u} n ≃ₜ Metric.ball (0 : EuclideanSpace ℝ I) 1 :=
  Homeomorph.ulift.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp

/-- Explicit definition of `TauCeti.ballReindexHomeomorph`. -/
theorem ballReindexHomeomorph_def (σ : Fin n ≃ I) :
    ballReindexHomeomorph.{u} σ =
      (Homeomorph.ulift.trans <|
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp) :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.ballReindexHomeomorph σ x` in `EuclideanSpace ℝ I`. -/
@[simp, grind =]
theorem coe_ballReindexHomeomorph_apply (σ : Fin n ≃ I) (x : _root_.TopCat.ball.{u} n) :
    (ballReindexHomeomorph.{u} σ x : EuclideanSpace ℝ I) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x.down.1 :=
  (rfl)

/-- Coordinate of `TauCeti.ballReindexHomeomorph σ x` at an index `j : I`. -/
theorem coe_ballReindexHomeomorph_apply_apply (σ : Fin n ≃ I) (x : _root_.TopCat.ball.{u} n)
    (j : I) :
    (ballReindexHomeomorph.{u} σ x : EuclideanSpace ℝ I) j = x.down.1 (σ.symm j) :=
  (rfl)

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of
`(TauCeti.ballReindexHomeomorph σ).symm v`. -/
@[simp, grind =]
theorem coe_ballReindexHomeomorph_symm_apply_down (σ : Fin n ≃ I)
    (v : Metric.ball (0 : EuclideanSpace ℝ I) 1) :
    ((((ballReindexHomeomorph.{u} σ).symm v : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm (v : EuclideanSpace ℝ I) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).injective
  rw [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.apply_symm_apply,
    ← coe_ballReindexHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Coordinates of the inverse of `TauCeti.ballReindexHomeomorph` at an index `i : Fin n`. -/
theorem ballReindexHomeomorph_symm_apply_down_apply (σ : Fin n ≃ I)
    (v : Metric.ball (0 : EuclideanSpace ℝ I) 1) (i : Fin n) :
    ((((ballReindexHomeomorph.{u} σ).symm v : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ I) (σ i) := by
  rw [coe_ballReindexHomeomorph_symm_apply_down]
  simp

/-- `TauCeti.ballReindexHomeomorph σ` sends `TauCeti.ballCenter n` to `0`. -/
@[simp, grind =]
theorem ballReindexHomeomorph_ballCenter (σ : Fin n ≃ I) :
    ballReindexHomeomorph.{u} σ (ballCenter n) = 0 := by
  ext j
  simp

/-- The inverse homeomorphism `(TauCeti.ballReindexHomeomorph σ).symm` sends `0` to
`TauCeti.ballCenter n`. -/
@[simp, grind =]
theorem ballReindexHomeomorph_symm_zero (σ : Fin n ≃ I) :
    (ballReindexHomeomorph.{u} σ).symm 0 = ballCenter.{u} n :=
  (ballReindexHomeomorph.{u} σ).symm_apply_eq.mpr (ballReindexHomeomorph_ballCenter.{u} σ).symm

/-- Coordinate-reindexing homeomorphism from `TopCat.diskBoundary n` onto the unit sphere of
`EuclideanSpace ℝ I` induced by a bijection `σ : Fin n ≃ I`. -/
def diskBoundaryReindexHomeomorph (σ : Fin n ≃ I) :
    _root_.TopCat.diskBoundary.{u} n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
  Homeomorph.ulift.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp

/-- Explicit definition of `TauCeti.diskBoundaryReindexHomeomorph`. -/
theorem diskBoundaryReindexHomeomorph_def (σ : Fin n ≃ I) :
    diskBoundaryReindexHomeomorph.{u} σ =
      (Homeomorph.ulift.trans <|
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.subtype fun x ↦ by simp) :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.diskBoundaryReindexHomeomorph σ s` in
`EuclideanSpace ℝ I`. -/
@[simp, grind =]
theorem coe_diskBoundaryReindexHomeomorph_apply (σ : Fin n ≃ I)
    (s : _root_.TopCat.diskBoundary.{u} n) :
    (diskBoundaryReindexHomeomorph.{u} σ s : EuclideanSpace ℝ I) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ s.down.1 :=
  (rfl)

/-- Coordinate of `TauCeti.diskBoundaryReindexHomeomorph σ s` at an index `j : I`. -/
theorem coe_diskBoundaryReindexHomeomorph_apply_apply (σ : Fin n ≃ I)
    (s : _root_.TopCat.diskBoundary.{u} n) (j : I) :
    (diskBoundaryReindexHomeomorph.{u} σ s : EuclideanSpace ℝ I) j = s.down.1 (σ.symm j) :=
  (rfl)

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of
`(TauCeti.diskBoundaryReindexHomeomorph σ).symm v`. -/
@[simp, grind =]
theorem coe_diskBoundaryReindexHomeomorph_symm_apply_down (σ : Fin n ≃ I)
    (v : Metric.sphere (0 : EuclideanSpace ℝ I) 1) :
    ((((diskBoundaryReindexHomeomorph.{u} σ).symm v : _root_.TopCat.diskBoundary.{u} n) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm (v : EuclideanSpace ℝ I) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).injective
  rw [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.apply_symm_apply,
    ← coe_diskBoundaryReindexHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Coordinates of the inverse of `TauCeti.diskBoundaryReindexHomeomorph` at an index
`i : Fin n`. -/
theorem diskBoundaryReindexHomeomorph_symm_apply_down_apply (σ : Fin n ≃ I)
    (v : Metric.sphere (0 : EuclideanSpace ℝ I) 1) (i : Fin n) :
    ((((diskBoundaryReindexHomeomorph.{u} σ).symm v : _root_.TopCat.diskBoundary.{u} n) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ I) (σ i) := by
  rw [coe_diskBoundaryReindexHomeomorph_symm_apply_down]
  simp

end Reindex

/-- Coordinate-reindexing homeomorphism from `TopCat.disk n` onto the closed unit ball of
`EuclideanSpace ℝ (ULift (Fin n))` in universe `u`, companion to
`TauCeti.diskBoundaryHomeomorph`. -/
def diskHomeomorph (n : ℕ) :
    _root_.TopCat.disk.{u} n ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
  diskReindexHomeomorph (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))

/-- `TauCeti.diskHomeomorph` is `TauCeti.diskReindexHomeomorph` specialized to
`Equiv.ulift.symm : Fin n ≃ ULift (Fin n)`. -/
theorem diskHomeomorph_eq_diskReindexHomeomorph (n : ℕ) :
    diskHomeomorph.{u} n =
      diskReindexHomeomorph (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)) :=
  (rfl)

/-- Explicit definition of `TauCeti.diskHomeomorph`. -/
theorem diskHomeomorph_def (n : ℕ) :
    diskHomeomorph.{u} n =
      (Homeomorph.ulift.trans <|
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)))
          |>.toHomeomorph.subtype fun x ↦ by simp) :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.diskHomeomorph n x` in
`EuclideanSpace ℝ (ULift (Fin n))`. -/
@[simp, grind =]
theorem coe_diskHomeomorph_apply {n : ℕ} (x : _root_.TopCat.disk.{u} n) :
    (diskHomeomorph.{u} n x : EuclideanSpace ℝ (ULift.{u} (Fin n))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
        x.down.1 :=
  (rfl)

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of
`(TauCeti.diskHomeomorph n).symm v`. -/
@[simp, grind =]
theorem coe_diskHomeomorph_symm_apply_down {n : ℕ}
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) :
    ((((diskHomeomorph.{u} n).symm v : _root_.TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)
        (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) :=
  coe_diskReindexHomeomorph_symm_apply_down.{u, u}
    (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)) v

/-- Coordinates of the inverse of `TauCeti.diskHomeomorph` at an index `i : Fin n`. -/
theorem diskHomeomorph_symm_apply_down_apply {n : ℕ}
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) (i : Fin n) :
    ((((diskHomeomorph.{u} n).symm v : _root_.TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) (ULift.up i) := by
  rw [diskHomeomorph_def]
  rfl

/-- `TauCeti.diskHomeomorph n` sends `TauCeti.diskCenter n` to `0`. -/
@[simp, grind =]
theorem diskHomeomorph_diskCenter (n : ℕ) :
    diskHomeomorph.{u} n (diskCenter n) = 0 :=
  diskReindexHomeomorph_diskCenter.{u, u} (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))

/-- The inverse homeomorphism `(TauCeti.diskHomeomorph n).symm` sends `0` to
`TauCeti.diskCenter n`. -/
@[simp, grind =]
theorem diskHomeomorph_symm_zero (n : ℕ) :
    (diskHomeomorph.{u} n).symm 0 = diskCenter.{u} n :=
  (diskHomeomorph.{u} n).symm_apply_eq.mpr (diskHomeomorph_diskCenter.{u} n).symm

/-- Coordinate-reindexing homeomorphism from `TopCat.ball n` onto the open unit ball of
`EuclideanSpace ℝ (ULift (Fin n))` in universe `u`. -/
def ballHomeomorph (n : ℕ) :
    _root_.TopCat.ball.{u} n ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
  ballReindexHomeomorph (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))

/-- `TauCeti.ballHomeomorph` is `TauCeti.ballReindexHomeomorph` specialized to
`Equiv.ulift.symm : Fin n ≃ ULift (Fin n)`. -/
theorem ballHomeomorph_eq_ballReindexHomeomorph (n : ℕ) :
    ballHomeomorph.{u} n =
      ballReindexHomeomorph (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)) :=
  (rfl)

/-- Explicit definition of `TauCeti.ballHomeomorph`. -/
theorem ballHomeomorph_def (n : ℕ) :
    ballHomeomorph.{u} n =
      (Homeomorph.ulift.trans <|
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)))
          |>.toHomeomorph.subtype fun x ↦ by simp) :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.ballHomeomorph n x` in
`EuclideanSpace ℝ (ULift (Fin n))`. -/
@[simp, grind =]
theorem coe_ballHomeomorph_apply {n : ℕ} (x : _root_.TopCat.ball.{u} n) :
    (ballHomeomorph.{u} n x : EuclideanSpace ℝ (ULift.{u} (Fin n))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
        x.down.1 :=
  (rfl)

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of
`(TauCeti.ballHomeomorph n).symm v`. -/
@[simp, grind =]
theorem coe_ballHomeomorph_symm_apply_down {n : ℕ}
    (v : Metric.ball (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) :
    ((((ballHomeomorph.{u} n).symm v : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)
        (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) :=
  coe_ballReindexHomeomorph_symm_apply_down.{u, u}
    (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)) v

/-- Coordinates of the inverse of `TauCeti.ballHomeomorph` at an index `i : Fin n`. -/
theorem ballHomeomorph_symm_apply_down_apply {n : ℕ}
    (v : Metric.ball (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) (i : Fin n) :
    ((((ballHomeomorph.{u} n).symm v : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) (ULift.up i) := by
  rw [ballHomeomorph_def]
  rfl

/-- `TauCeti.ballHomeomorph n` sends `TauCeti.ballCenter n` to `0`. -/
@[simp, grind =]
theorem ballHomeomorph_ballCenter (n : ℕ) :
    ballHomeomorph.{u} n (ballCenter n) = 0 :=
  ballReindexHomeomorph_ballCenter.{u, u} (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))

/-- The inverse homeomorphism `(TauCeti.ballHomeomorph n).symm` sends `0` to
`TauCeti.ballCenter n`. -/
@[simp, grind =]
theorem ballHomeomorph_symm_zero (n : ℕ) :
    (ballHomeomorph.{u} n).symm 0 = ballCenter.{u} n :=
  (ballHomeomorph.{u} n).symm_apply_eq.mpr (ballHomeomorph_ballCenter.{u} n).symm

/-- `TauCeti.diskBoundaryHomeomorph` agrees with `TauCeti.diskBoundaryReindexHomeomorph`
specialized to `Equiv.ulift.symm : Fin n ≃ ULift (Fin n)`. -/
theorem diskBoundaryHomeomorph_eq_diskBoundaryReindexHomeomorph (n : ℕ) :
    diskBoundaryHomeomorph.{u} n =
      diskBoundaryReindexHomeomorph (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)) := by
  ext s j
  rw [coe_diskBoundaryHomeomorph_apply, coe_diskBoundaryReindexHomeomorph_apply]

/-- Radial homeomorphism from the open Euclidean ball `TopCat.ball n` onto
`EuclideanSpace ℝ (ULift (Fin n))`, sending `x` to `(√(1 - ‖x‖ ^ 2))⁻¹ • x` in reindexed
coordinates and having inverse `v ↦ (√(1 + ‖v‖ ^ 2))⁻¹ • v`. -/
def ballHomeomorphEuclideanSpace (n : ℕ) :
    _root_.TopCat.ball.{u} n ≃ₜ EuclideanSpace ℝ (ULift.{u} (Fin n)) :=
  (ballHomeomorph.{u} n).trans Homeomorph.unitBall.symm

/-- Explicit definition of `TauCeti.ballHomeomorphEuclideanSpace` as `ballHomeomorph` followed by
`Homeomorph.unitBall.symm`. -/
theorem ballHomeomorphEuclideanSpace_def (n : ℕ) :
    ballHomeomorphEuclideanSpace.{u} n =
      (ballHomeomorph.{u} n).trans Homeomorph.unitBall.symm :=
  (rfl)

/-- Explicit radial coordinate formula for `TauCeti.ballHomeomorphEuclideanSpace`. -/
theorem ballHomeomorphEuclideanSpace_apply {n : ℕ} (x : _root_.TopCat.ball.{u} n) :
    ballHomeomorphEuclideanSpace.{u} n x =
      (Real.sqrt (1 - ‖(ballHomeomorph.{u} n x : EuclideanSpace ℝ (ULift.{u} (Fin n)))‖ ^ 2))⁻¹ •
        (ballHomeomorph.{u} n x : EuclideanSpace ℝ (ULift.{u} (Fin n))) :=
  Homeomorph.unitBall_symm_apply_coe (ballHomeomorph.{u} n x)

/-- Coordinatewise radial formula for `TauCeti.ballHomeomorphEuclideanSpace` at an index
`j : ULift (Fin n)`. -/
theorem ballHomeomorphEuclideanSpace_apply_apply {n : ℕ} (x : _root_.TopCat.ball.{u} n)
    (j : ULift.{u} (Fin n)) :
    ballHomeomorphEuclideanSpace.{u} n x j =
      (Real.sqrt (1 - ‖x.down.1‖ ^ 2))⁻¹ * x.down.1 j.down := by
  rw [ballHomeomorphEuclideanSpace_apply, coe_ballHomeomorph_apply,
    LinearIsometryEquiv.norm_map]
  rfl

/-- Explicit inverse radial formula `(√(1 + ‖v‖ ^ 2))⁻¹ • v` for
`TauCeti.ballHomeomorphEuclideanSpace` in reindexed Euclidean coordinates. -/
theorem ballHomeomorph_ballHomeomorphEuclideanSpace_symm_apply {n : ℕ}
    (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) :
    (ballHomeomorph.{u} n ((ballHomeomorphEuclideanSpace.{u} n).symm v) :
      EuclideanSpace ℝ (ULift.{u} (Fin n))) =
      (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v := by
  have hv :
      (ballHomeomorphEuclideanSpace.{u} n).symm v =
        (ballHomeomorph.{u} n).symm (Homeomorph.unitBall v) := by
    rw [ballHomeomorphEuclideanSpace_def]
    rfl
  rw [hv, Homeomorph.apply_symm_apply]
  exact Homeomorph.unitBall_apply_coe v

/-- Underlying Euclidean vector in `EuclideanSpace ℝ (Fin n)` of the inverse radial chart
`(TauCeti.ballHomeomorphEuclideanSpace n).symm`. -/
theorem ballHomeomorphEuclideanSpace_symm_apply_down {n : ℕ}
    (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) :
    ((((ballHomeomorphEuclideanSpace.{u} n).symm v : _root_.TopCat.ball.{u} n) :
      ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ •
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n) v := by
  have hv :
      (ballHomeomorphEuclideanSpace.{u} n).symm v =
        (ballHomeomorph.{u} n).symm (Homeomorph.unitBall v) := by
    rw [ballHomeomorphEuclideanSpace_def]
    rfl
  rw [hv, ballHomeomorph_eq_ballReindexHomeomorph, coe_ballReindexHomeomorph_symm_apply_down,
    Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, map_smul]
  rfl

/-- Coordinatewise formula for the inverse radial chart
`(TauCeti.ballHomeomorphEuclideanSpace n).symm` at an index `i : Fin n`. -/
theorem coe_ballHomeomorphEuclideanSpace_symm_apply_down {n : ℕ}
    (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) (i : Fin n) :
    (((ballHomeomorphEuclideanSpace.{u} n).symm v).down : EuclideanSpace ℝ (Fin n)) i =
      (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ * v (ULift.up i) := by
  rw [ballHomeomorphEuclideanSpace_symm_apply_down]
  simp

/-- The radial homeomorphism `TauCeti.ballHomeomorphEuclideanSpace n` maps `ballCenter n` to `0`.
-/
@[simp, grind =]
theorem ballHomeomorphEuclideanSpace_ballCenter (n : ℕ) :
    ballHomeomorphEuclideanSpace.{u} n (ballCenter n) = 0 := by
  rw [ballHomeomorphEuclideanSpace_apply, ballHomeomorph_ballCenter]
  simp

/-- The inverse radial homeomorphism `(TauCeti.ballHomeomorphEuclideanSpace n).symm` maps `0` to
`TauCeti.ballCenter n`. -/
@[simp, grind =]
theorem ballHomeomorphEuclideanSpace_symm_zero (n : ℕ) :
    (ballHomeomorphEuclideanSpace.{u} n).symm 0 = ballCenter n :=
  (ballHomeomorphEuclideanSpace.{u} n).symm_apply_eq.mpr
    (ballHomeomorphEuclideanSpace_ballCenter n).symm

/-- A point of `TopCat.disk n` lies in the range of `TopCat.ballInclusion n` if and only if its
Euclidean norm is strictly less than `1`. -/
@[grind =]
theorem mem_range_ballInclusion_iff {n : ℕ} (z : _root_.TopCat.disk.{u} n) :
    z ∈ Set.range (_root_.TopCat.ballInclusion.{u} n) ↔
      ‖((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n))‖ < 1 := by
  refine ⟨?_, fun h ↦ ⟨ULift.up ⟨z.down.1, mem_ball_zero_iff.2 h⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact TopCat.norm_ballInclusion_lt_one x

/-- The origin center `TauCeti.diskCenter n` lies in the range of `TopCat.ballInclusion n`. -/
theorem diskCenter_mem_range_ballInclusion (n : ℕ) :
    diskCenter.{u} n ∈ Set.range (_root_.TopCat.ballInclusion.{u} n) :=
  ⟨ballCenter n, ballInclusion_ballCenter n⟩

/-- In `TopCat.disk n`, the image of the open unit ball is the complement of the boundary sphere. -/
theorem range_ballInclusion_eq_compl_range_diskBoundaryInclusion (n : ℕ) :
    Set.range (_root_.TopCat.ballInclusion.{u} n) =
      (Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n))ᶜ := by
  ext z
  rw [mem_range_ballInclusion_iff, Set.mem_compl_iff, mem_range_diskBoundaryInclusion_iff]
  have hz : ‖((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
      EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 z.down.2
  exact lt_iff_le_and_ne.trans (and_iff_right hz)

/-- In `TopCat.disk n`, the boundary sphere is the complement of the image of the open unit ball. -/
theorem range_diskBoundaryInclusion_eq_compl_range_ballInclusion (n : ℕ) :
    Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n) =
      (Set.range (_root_.TopCat.ballInclusion.{u} n))ᶜ := by
  rw [range_ballInclusion_eq_compl_range_diskBoundaryInclusion, compl_compl]

/-- The images of `TopCat.ballInclusion n` and `TopCat.diskBoundaryInclusion n` in `TopCat.disk n`
are disjoint. -/
theorem disjoint_range_ballInclusion_range_diskBoundaryInclusion (n : ℕ) :
    Disjoint (Set.range (_root_.TopCat.ballInclusion.{u} n))
      (Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n)) := by
  rw [range_ballInclusion_eq_compl_range_diskBoundaryInclusion]
  exact disjoint_compl_left

/-- The closed disk `TopCat.disk n` is the union of its open interior ball and its boundary sphere
for every `n : ℕ` (including `n = 0`). -/
theorem range_ballInclusion_union_range_diskBoundaryInclusion (n : ℕ) :
    Set.range (_root_.TopCat.ballInclusion.{u} n) ∪
      Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n) = Set.univ := by
  rw [range_ballInclusion_eq_compl_range_diskBoundaryInclusion, compl_union_self]

namespace TopCat

/-- The image of `TopCat.ballInclusion n` is an open subset of `TopCat.disk n`. -/
theorem isOpen_range_ballInclusion (n : ℕ) :
    IsOpen (Set.range (_root_.TopCat.ballInclusion.{u} n)) := by
  rw [range_ballInclusion_eq_compl_range_diskBoundaryInclusion]
  exact (isClosedEmbedding_diskBoundaryInclusion n).isClosed_range.isOpen_compl

/-- The inclusion `TopCat.ballInclusion n : 𝔹 n ⟶ 𝔻 n` of the open unit ball into the closed unit
disk is an open embedding in every dimension `n : ℕ`. -/
theorem isOpenEmbedding_ballInclusion (n : ℕ) :
    IsOpenEmbedding (_root_.TopCat.ballInclusion.{u} n) := by
  have proj : Continuous fun z : _root_.TopCat.disk.{u} n ↦
      (z.down.1 : EuclideanSpace ℝ (Fin n)) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hcomp :
      (fun z : _root_.TopCat.disk.{u} n ↦ (z.down.1 : EuclideanSpace ℝ (Fin n))) ∘
        (_root_.TopCat.ballInclusion.{u} n) =
      Subtype.val ∘
        ⇑(Homeomorph.ulift :
          ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ _) := by
    funext x
    exact coe_ballInclusion_apply_down n x
  have hemb : IsEmbedding (_root_.TopCat.ballInclusion.{u} n) := by
    refine .of_comp (_root_.TopCat.ballInclusion.{u} n).hom.continuous proj ?_
    rw [hcomp]
    exact IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding
  exact ⟨hemb, isOpen_range_ballInclusion n⟩

/-- The open unit ball `TopCat.ball n` has dense range inside `TopCat.disk n` for every `n : ℕ`
(including `n = 0`). -/
theorem denseRange_ballInclusion (n : ℕ) :
    DenseRange (_root_.TopCat.ballInclusion.{u} n) := by
  intro z
  rw [mem_closure_iff_nhds]
  intro U hU
  let ray : ℝ → _root_.TopCat.disk.{u} n := fun t ↦
    ULift.up ⟨(max 0 (min 1 t)) • z.down.1, by
      have ht₀ : 0 ≤ max 0 (min 1 t) := le_max_left _ _
      have ht₁ : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hz₁ : ‖z.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.down.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht₀]
      exact (mul_le_of_le_one_right ht₀ hz₁).trans ht₁⟩
  have hcont : Continuous ray :=
    continuous_uliftUp.comp <| Continuous.subtype_mk
      ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const) _
  have h1 : ray 1 = z := by
    refine ULift.ext (Subtype.ext ?_)
    simp [ray]
  have hpre : ray ⁻¹' U ∈ 𝓝 (1 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (h1.symm ▸ hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r : ℝ := max 0 (1 - δ / 2)
  have hr₀ : 0 ≤ r := le_max_left _ _
  have hr₁ : r < 1 := max_lt zero_lt_one (by linarith)
  have hr_dist : r ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr₁)]
    have hle : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith
  have hrU : ray r ∈ U := hball hr_dist
  have hrmax : max 0 (min 1 r) = r := by
    rw [min_eq_right hr₁.le, max_eq_right hr₀]
  have hrz : ‖r • z.down.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr₀]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr₀ (mem_closedBall_zero_iff.1 z.down.2)) hr₁
  let x : _root_.TopCat.ball.{u} n := ULift.up ⟨r • z.down.1, mem_ball_zero_iff.2 hrz⟩
  refine ⟨_root_.TopCat.ballInclusion.{u} n x, ?_, ⟨x, rfl⟩⟩
  have hx_eq : _root_.TopCat.ballInclusion.{u} n x = ray r := by
    refine ULift.ext (Subtype.ext ?_)
    rw [coe_ballInclusion_apply_down]
    change r • z.down.1 = (max 0 (min 1 r)) • z.down.1
    rw [hrmax]
  rwa [hx_eq]

end TopCat

/-- The inverse radial chart `(ballHomeomorphEuclideanSpace n).symm` followed by
`TopCat.ballInclusion n` is an open embedding of `EuclideanSpace ℝ (ULift (Fin n))` into
`TopCat.disk n`. -/
theorem isOpenEmbedding_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm (n : ℕ) :
    IsOpenEmbedding
      (_root_.TopCat.ballInclusion.{u} n ∘ (ballHomeomorphEuclideanSpace.{u} n).symm) :=
  (TopCat.isOpenEmbedding_ballInclusion n).comp
    (ballHomeomorphEuclideanSpace.{u} n).symm.isOpenEmbedding

/-- The range of the open radial chart
`TopCat.ballInclusion n ∘ (ballHomeomorphEuclideanSpace n).symm` equals
`Set.range (TopCat.ballInclusion n)`. -/
theorem range_ballInclusion_comp_ballHomeomorphEuclideanSpace_symm (n : ℕ) :
    Set.range (_root_.TopCat.ballInclusion.{u} n ∘ (ballHomeomorphEuclideanSpace.{u} n).symm) =
      Set.range (_root_.TopCat.ballInclusion.{u} n) :=
  (ballHomeomorphEuclideanSpace.{u} n).symm.surjective.range_comp _

/-- The closure of `Set.range (TopCat.ballInclusion n)` in `TopCat.disk n` is the entire disk. -/
@[simp]
theorem closure_range_ballInclusion (n : ℕ) :
    closure (Set.range (_root_.TopCat.ballInclusion.{u} n)) = Set.univ :=
  (TopCat.denseRange_ballInclusion n).closure_eq

/-- In the subspace topology of `TopCat.disk n`, the boundary sphere has empty interior in every
dimension `n : ℕ`. -/
@[simp]
theorem interior_range_diskBoundaryInclusion (n : ℕ) :
    interior (Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n)) = ∅ := by
  rw [range_diskBoundaryInclusion_eq_compl_range_ballInclusion, interior_compl,
    closure_range_ballInclusion, compl_univ]

/-- In the subspace topology of `TopCat.disk n`, the topological frontier of the open unit ball is
the boundary sphere in every dimension `n : ℕ` (including `n = 0`, where both are empty). -/
@[simp]
theorem frontier_range_ballInclusion (n : ℕ) :
    frontier (Set.range (_root_.TopCat.ballInclusion.{u} n)) =
      Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n) := by
  rw [frontier, closure_range_ballInclusion,
    (TopCat.isOpen_range_ballInclusion n).interior_eq, ← compl_eq_univ_sdiff,
    ← range_diskBoundaryInclusion_eq_compl_range_ballInclusion]

/-- Non-vacuity witness on the nontrivial carrier `TopCat.disk 1`: there exists an interior point
lying in `Set.range (TopCat.ballInclusion 1)`. -/
theorem exists_mem_range_ballInclusion_one :
    ∃ z : _root_.TopCat.disk.{u} 1, z ∈ Set.range (_root_.TopCat.ballInclusion.{u} 1) :=
  ⟨diskCenter 1, diskCenter_mem_range_ballInclusion 1⟩

/-- Non-tautology witness on the nontrivial carrier `TopCat.disk 1`: there exists a boundary point
outside `Set.range (TopCat.ballInclusion 1)`. -/
theorem exists_notMem_range_ballInclusion_one :
    ∃ z : _root_.TopCat.disk.{u} 1, z ∉ Set.range (_root_.TopCat.ballInclusion.{u} 1) := by
  let z : _root_.TopCat.disk.{u} 1 :=
    (ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩ :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
  refine ⟨z, ?_⟩
  rw [mem_range_ballInclusion_iff]
  change ¬ ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ < 1
  simp

section PuncturedDisk

open scoped unitInterval

private lemma puncturedDisk_vec_ne_zero {n : ℕ}
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    w.1.down.1 ≠ 0 := by
  intro h0
  apply w.2
  rw [Set.mem_singleton_iff]
  exact ULift.ext (Subtype.ext (h0.trans (coe_diskCenter_down n).symm))

private lemma puncturedDisk_norm_pos {n : ℕ}
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    0 < ‖w.1.down.1‖ :=
  norm_pos_iff.mpr (puncturedDisk_vec_ne_zero w)

/-- Radial projection `w ↦ ‖w‖⁻¹ • w` from the punctured closed disk
`({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))` onto the boundary sphere `TopCat.diskBoundary n`,
well-defined with positive denominator `0 < ‖w‖` for every `n : ℕ`. -/
def puncturedDiskRetraction (n : ℕ) :
    C(↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n)), _root_.TopCat.diskBoundary.{u} n)
    where
  toFun w := ULift.up ⟨‖w.1.down.1‖⁻¹ • w.1.down.1, by
    have hpos : 0 < ‖w.1.down.1‖ := puncturedDisk_norm_pos w
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne']⟩
  continuous_toFun := by
    have hv : Continuous fun w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n)) ↦
        w.1.down.1 :=
      continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    exact ((hv.norm.inv₀ fun w ↦ (puncturedDisk_norm_pos w).ne').smul hv)

/-- Explicit definition of `TauCeti.puncturedDiskRetraction`. -/
theorem puncturedDiskRetraction_def (n : ℕ)
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    puncturedDiskRetraction.{u} n w =
      ULift.up ⟨‖w.1.down.1‖⁻¹ • w.1.down.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (puncturedDisk_norm_pos w).ne']⟩ :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.puncturedDiskRetraction n w` in
`EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem coe_puncturedDiskRetraction_apply_down {n : ℕ}
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    ((puncturedDiskRetraction.{u} n w).down : EuclideanSpace ℝ (Fin n)) =
      ‖w.1.down.1‖⁻¹ • w.1.down.1 :=
  (rfl)

/-- Canonical inclusion of the boundary sphere `TopCat.diskBoundary n` into the punctured closed
disk `({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))`. -/
def puncturedDiskInclusion (n : ℕ) :
    C(_root_.TopCat.diskBoundary.{u} n,
      ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) where
  toFun s := ⟨_root_.TopCat.diskBoundaryInclusion.{u} n s, fun hs ↦
    diskCenter_notMem_range_diskBoundaryInclusion n (Set.mem_singleton_iff.mp hs ▸ ⟨s, rfl⟩)⟩
  continuous_toFun := (_root_.TopCat.diskBoundaryInclusion.{u} n).hom.continuous.subtype_mk _

/-- Explicit definition of `TauCeti.puncturedDiskInclusion`. -/
theorem puncturedDiskInclusion_def (n : ℕ) (s : _root_.TopCat.diskBoundary.{u} n) :
    puncturedDiskInclusion.{u} n s =
      ⟨_root_.TopCat.diskBoundaryInclusion.{u} n s, fun hs ↦
        diskCenter_notMem_range_diskBoundaryInclusion n (Set.mem_singleton_iff.mp hs ▸ ⟨s, rfl⟩)⟩ :=
  (rfl)

/-- Coercion of `TauCeti.puncturedDiskInclusion n s` to `TopCat.disk n` equals
`TopCat.diskBoundaryInclusion n s`. -/
@[simp]
theorem coe_puncturedDiskInclusion_apply {n : ℕ} (s : _root_.TopCat.diskBoundary.{u} n) :
    (puncturedDiskInclusion.{u} n s : _root_.TopCat.disk.{u} n) =
      _root_.TopCat.diskBoundaryInclusion.{u} n s :=
  (rfl)

/-- Underlying Euclidean vector of `TauCeti.puncturedDiskInclusion n s`. -/
theorem coe_puncturedDiskInclusion_apply_down {n : ℕ} (s : _root_.TopCat.diskBoundary.{u} n) :
    ((puncturedDiskInclusion.{u} n s : _root_.TopCat.disk.{u} n).down :
      EuclideanSpace ℝ (Fin n)) = s.down.1 := by
  rw [coe_puncturedDiskInclusion_apply, TopCat.coe_diskBoundaryInclusion_apply_down]

/-- Radial projection retracts the punctured disk onto the boundary sphere. -/
@[simp]
theorem puncturedDiskRetraction_diskBoundaryInclusion {n : ℕ}
    (s : _root_.TopCat.diskBoundary.{u} n)
    (hs : _root_.TopCat.diskBoundaryInclusion.{u} n s ∈
      ({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    puncturedDiskRetraction.{u} n ⟨_root_.TopCat.diskBoundaryInclusion.{u} n s, hs⟩ = s := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_puncturedDiskRetraction_apply_down, TopCat.norm_diskBoundaryInclusion, inv_one, one_smul]
  exact TopCat.coe_diskBoundaryInclusion_apply_down n s

/-- `TauCeti.puncturedDiskRetraction n` is a left inverse to `TauCeti.puncturedDiskInclusion n`
pointwise on `TopCat.diskBoundary n`. -/
@[simp]
theorem puncturedDiskRetraction_puncturedDiskInclusion {n : ℕ}
    (s : _root_.TopCat.diskBoundary.{u} n) :
    puncturedDiskRetraction.{u} n (puncturedDiskInclusion.{u} n s) = s :=
  puncturedDiskRetraction_diskBoundaryInclusion s (puncturedDiskInclusion.{u} n s).2

/-- Composing `TauCeti.puncturedDiskRetraction n` with `TauCeti.puncturedDiskInclusion n` yields
the identity map on `TopCat.diskBoundary n`. -/
@[simp]
theorem puncturedDiskRetraction_comp_puncturedDiskInclusion (n : ℕ) :
    (puncturedDiskRetraction.{u} n).comp (puncturedDiskInclusion.{u} n) =
      ContinuousMap.id (_root_.TopCat.diskBoundary.{u} n) := by
  ext s
  exact puncturedDiskRetraction_puncturedDiskInclusion s

/-- Straight-line strong deformation retraction of the punctured closed disk
`({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))` from the identity to
`(puncturedDiskInclusion n).comp (puncturedDiskRetraction n)`, fixing every boundary point
`{w | w.1 ∈ Set.range (TopCat.diskBoundaryInclusion n)}` pointwise throughout `[0, 1]`. -/
def puncturedDiskDeformationHomotopyRel (n : ℕ) :
    (ContinuousMap.id ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))).HomotopyRel
      ((puncturedDiskInclusion.{u} n).comp (puncturedDiskRetraction.{u} n))
      {w | w.1 ∈ Set.range (_root_.TopCat.diskBoundaryInclusion.{u} n)} where
  toFun p := ⟨ULift.up ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1.down.1‖⁻¹) • p.2.1.down.1, by
      have ht₀ : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht₁ : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hpos : 0 < ‖p.2.1.down.1‖ := puncturedDisk_norm_pos p.2
      have hle : ‖p.2.1.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.1.down.2
      have hc_nonneg : 0 ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1.down.1‖⁻¹ :=
        add_nonneg (sub_nonneg.2 ht₁) (mul_nonneg ht₀ (inv_nonneg.2 hpos.le))
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_nonneg, add_mul, mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
      nlinarith⟩, by
    intro hmem
    have ht₀ : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht₁ : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hpos : 0 < ‖p.2.1.down.1‖ := puncturedDisk_norm_pos p.2
    have hle : ‖p.2.1.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.1.down.2
    have hinv : 1 ≤ ‖p.2.1.down.1‖⁻¹ := one_le_inv₀ hpos |>.2 hle
    have hc_pos : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1.down.1‖⁻¹ := by nlinarith
    have h0' :
        ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1.down.1‖⁻¹) • p.2.1.down.1 =
          (diskCenter.{u} n).down.1 :=
      congrArg (fun z : _root_.TopCat.disk.{u} n ↦ z.down.1) (Set.mem_singleton_iff.mp hmem)
    rw [coe_diskCenter_down] at h0'
    exact puncturedDisk_vec_ne_zero p.2 ((smul_eq_zero.mp h0').resolve_left hc_pos.ne')⟩
  continuous_toFun := by
    let P := ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))
    have ht : Continuous fun p : I × P ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hw : Continuous fun p : I × P ↦ (p.2 : _root_.TopCat.disk.{u} n) :=
      continuous_subtype_val.comp continuous_snd
    have hv : Continuous fun p : I × P ↦ p.2.1.down.1 :=
      continuous_subtype_val.comp (continuous_uliftDown.comp hw)
    refine Continuous.subtype_mk (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)) _
    exact (((continuous_const.sub ht).add
      (ht.mul (hv.norm.inv₀ fun p ↦ (puncturedDisk_norm_pos p.2).ne'))).smul hv)
  map_zero_left w := by
    ext : 1
    refine ULift.ext (Subtype.ext ?_)
    simp
  map_one_left w := by
    ext : 1
    refine ULift.ext (Subtype.ext ?_)
    change ((1 - (1 : ℝ)) + (1 : ℝ) * ‖w.1.down.1‖⁻¹) • w.1.down.1 =
      ((puncturedDiskInclusion.{u} n (puncturedDiskRetraction.{u} n w) :
        _root_.TopCat.disk.{u} n).down : EuclideanSpace ℝ (Fin n))
    rw [coe_puncturedDiskInclusion_apply_down, coe_puncturedDiskRetraction_apply_down]
    simp
  prop' t w hw := by
    have hnorm : ‖w.1.down.1‖ = 1 := (mem_range_diskBoundaryInclusion_iff w.1).mp hw
    ext : 1
    refine ULift.ext (Subtype.ext ?_)
    change ((1 - (t : ℝ)) + (t : ℝ) * ‖w.1.down.1‖⁻¹) • w.1.down.1 = w.1.down.1
    rw [hnorm, inv_one, mul_one, sub_add_cancel, one_smul]

/-- Straight-line Euclidean vector formula for `TauCeti.puncturedDiskDeformationHomotopyRel n` at
time `t` and punctured point `w`. -/
@[simp]
theorem coe_puncturedDiskDeformationHomotopyRel_apply_down {n : ℕ} (t : I)
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    (((puncturedDiskDeformationHomotopyRel.{u} n (t, w) :
      ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
        _root_.TopCat.disk.{u} n).down : EuclideanSpace ℝ (Fin n)) =
      (1 - (t : ℝ)) • w.1.down.1 + (t : ℝ) • (‖w.1.down.1‖⁻¹ • w.1.down.1) := by
  have h :
      (((puncturedDiskDeformationHomotopyRel.{u} n (t, w) :
        ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
          _root_.TopCat.disk.{u} n).down : EuclideanSpace ℝ (Fin n)) =
        ((1 - (t : ℝ)) + (t : ℝ) * ‖w.1.down.1‖⁻¹) • w.1.down.1 :=
    rfl
  rw [h, add_smul, mul_smul]

/-- Homotopy equivalence between the punctured closed disk
`({TauCeti.diskCenter n}ᶜ : Set (TopCat.disk n))` and its boundary sphere `TopCat.diskBoundary n`
in every dimension `n : ℕ` (including `n = 0`), with forward map `puncturedDiskRetraction n` and
inverse `puncturedDiskInclusion n`. -/
def puncturedDiskHomotopyEquiv (n : ℕ) :
    ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n)) ≃ₕ _root_.TopCat.diskBoundary.{u} n
    where
  toFun := puncturedDiskRetraction.{u} n
  invFun := puncturedDiskInclusion.{u} n
  left_inv := ⟨(puncturedDiskDeformationHomotopyRel.{u} n).toHomotopy.symm⟩
  right_inv := by
    rw [puncturedDiskRetraction_comp_puncturedDiskInclusion]

/-- Explicit forward continuous map of `TauCeti.puncturedDiskHomotopyEquiv`. -/
theorem puncturedDiskHomotopyEquiv_toFun (n : ℕ) :
    (puncturedDiskHomotopyEquiv.{u} n).toFun = puncturedDiskRetraction.{u} n :=
  (rfl)

/-- Explicit inverse continuous map of `TauCeti.puncturedDiskHomotopyEquiv`. -/
theorem puncturedDiskHomotopyEquiv_invFun (n : ℕ) :
    (puncturedDiskHomotopyEquiv.{u} n).invFun = puncturedDiskInclusion.{u} n :=
  (rfl)

/-- Applying `TauCeti.puncturedDiskHomotopyEquiv n` evaluates to
`TauCeti.puncturedDiskRetraction n`. -/
@[simp]
theorem puncturedDiskHomotopyEquiv_apply {n : ℕ}
    (w : ↥({diskCenter.{u} n}ᶜ : Set (_root_.TopCat.disk.{u} n))) :
    puncturedDiskHomotopyEquiv.{u} n w = puncturedDiskRetraction.{u} n w :=
  (rfl)

/-- Applying the inverse `(TauCeti.puncturedDiskHomotopyEquiv n).symm` evaluates to
`TauCeti.puncturedDiskInclusion n`. -/
@[simp]
theorem puncturedDiskHomotopyEquiv_symm_apply {n : ℕ}
    (s : _root_.TopCat.diskBoundary.{u} n) :
    (puncturedDiskHomotopyEquiv.{u} n).symm s = puncturedDiskInclusion.{u} n s :=
  (rfl)

/-- Non-tautology witness for the punctured-disk radial retraction on the nontrivial 1-disk
`TopCat.disk 1`: there exists an interior punctured point `w` of norm `1 / 2` (outside the
boundary sphere) whose radial retraction `TauCeti.puncturedDiskRetraction 1 w` has norm `1` and
strictly moves `w`. -/
theorem puncturedDiskRetraction_disk_one_witness :
    Nontrivial (_root_.TopCat.disk.{u} 1) ∧
      ∃ w : ↥({diskCenter.{u} 1}ᶜ : Set (_root_.TopCat.disk.{u} 1)),
        ‖w.1.down.1‖ = 1 / 2 ∧
          w.1 ∉ Set.range (_root_.TopCat.diskBoundaryInclusion.{u} 1) ∧
          ‖(puncturedDiskRetraction.{u} 1 w).down.1‖ = 1 ∧
          w ≠ puncturedDiskInclusion.{u} 1 (puncturedDiskRetraction.{u} 1 w) := by
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hv_norm : ‖v‖ = 1 / 2 := by
    rw [PiLp.norm_single]
    norm_num
  let z : _root_.TopCat.disk.{u} 1 :=
    ULift.up ⟨v, by rw [mem_closedBall_zero_iff, hv_norm]; norm_num⟩
  have hz_mem : z ∈ ({diskCenter.{u} 1}ᶜ : Set (_root_.TopCat.disk.{u} 1)) := by
    intro h
    have h0 : ‖v‖ = 0 := by
      have hvec : z.down.1 = (diskCenter.{u} 1).down.1 :=
        congrArg (fun x : _root_.TopCat.disk.{u} 1 ↦ x.down.1) (Set.mem_singleton_iff.mp h)
      simpa [z] using congrArg norm hvec
    linarith
  let w : ↥({diskCenter.{u} 1}ᶜ : Set (_root_.TopCat.disk.{u} 1)) := ⟨z, hz_mem⟩
  have hw_notMem : w.1 ∉ Set.range (_root_.TopCat.diskBoundaryInclusion.{u} 1) := by
    rw [mem_range_diskBoundaryInclusion_iff]
    change ‖v‖ ≠ 1
    linarith
  refine ⟨nontrivial_disk_succ 0, w, hv_norm, hw_notMem,
    mem_sphere_zero_iff_norm.1 (puncturedDiskRetraction.{u} 1 w).down.2, fun h ↦
      hw_notMem ⟨puncturedDiskRetraction.{u} 1 w, (congrArg Subtype.val h).symm⟩⟩

end PuncturedDisk

end TauCeti

end
