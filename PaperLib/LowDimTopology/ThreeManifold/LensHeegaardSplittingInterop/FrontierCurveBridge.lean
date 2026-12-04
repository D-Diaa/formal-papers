module

public import PaperLib.LowDimTopology.Heegaard.Splitting
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.Geometry.Manifold.Instances.LensSpace
import TauCeti.LowDimTopology.Handlebody.Basic
import TauCeti.LowDimTopology.Heegaard.Clifford
import TauCeti.LowDimTopology.Heegaard.LensSpace.Embedding
import TauCeti.LowDimTopology.Heegaard.LensSpace.Splitting
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Circle.MatrixAction

/-!
# Lens Space Heegaard Frontier Identifications, Order-One Sphere Gluing, and Curve Homology Bridge

This module establishes the interoperability bridge between the three-dimensional lens-space
genus-one Heegaard splitting `TauCeti.LensSpace.heegaardSplitting`, the solid-torus cover and
quotient parametrizations `TauCeti.LensSpace.leftCover`, `TauCeti.LensSpace.rightCover`,
`TauCeti.LensSpace.leftEmbedding`, `TauCeti.LensSpace.rightEmbedding`, the general 3-manifold
handlebody-frontier homeomorphisms `TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierLeft` and
`TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierRight`, the order-one sphere identification
`TauCeti.LensSpace.homeomorphSphereOne`, the singular first homology of `TauCeti.LensSpace`, and
the combinatorial curve homology of the genus-one Heegaard diagram
`TauCeti.HeegaardRegionSystem.lensSpace`.

All results are proved under standard Lean axioms.

## Main definitions

* `LowDimTopology.LensHeegaardSplittingInterop.leftFrontierSurfaceHomeomorph` and
  `LowDimTopology.LensHeegaardSplittingInterop.rightFrontierSurfaceHomeomorph`:
  homeomorphisms `Circle × Circle ≃ₜ (TauCeti.LensSpace.heegaardSplitting m ℓ).surface` induced by
  the left and right solid-torus boundary inclusions.
* `LowDimTopology.LensHeegaardSplittingInterop.coverGluingMatrix` and
  `LowDimTopology.LensHeegaardSplittingInterop.lensGluingMatrix`:
  determinant-`-1` matrices in `GL (Fin 2) ℤ` governing the boundary transition between the left
  and right solid-torus parametrizations on `S³` and on `L(m; ℓ₀, ℓ₁)`.
* `LowDimTopology.LensHeegaardSplittingInterop.leftPieceHomeomorphHandlebody` and
  `LowDimTopology.LensHeegaardSplittingInterop.rightPieceHomeomorphHandlebody`:
  handlebody identifications of the left and right pieces of `heegaardSplitting m ℓ` induced by a
  solid-torus model `eH : SolidTorus ≃ₜ handlebody 1`.
* `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceFirstHomologyAddEquiv` and
  `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceFirstHomologyLinearEquiv`:
  canonical basepoint-independent identifications of the singular first homology of
  `TauCeti.LensSpace p ℓ` with `ZMod p`.
* `LowDimTopology.LensHeegaardSplittingInterop.lensCurveHomologyFirstHomologyEquiv`,
  `LowDimTopology.LensHeegaardSplittingInterop.lensCurveHomology_firstHomology_zmodP`:
  canonical additive equivalence between the curve homology of
  `TauCeti.HeegaardRegionSystem.lensSpace p q r` and the singular first homology of
  `TauCeti.LensSpace p ℓ`, together with its full bridge characterization theorem.

## Main results

* `LowDimTopology.LensHeegaardSplittingInterop.lensSpace_heegaardSurface_eq`,
  `LowDimTopology.LensHeegaardSplittingInterop.range_leftEmbedding_boundaryInclusion`,
  `LowDimTopology.LensHeegaardSplittingInterop.range_rightEmbedding_boundaryInclusion`:
  identification of the Heegaard surface of `LensSpace m ℓ` with the image of the Clifford torus
  and with the boundary ranges of both solid-torus embeddings.
* `LowDimTopology.LensHeegaardSplittingInterop.rightCover_coverGluingMatrix_boundaryInclusion`,
  `LowDimTopology.LensHeegaardSplittingInterop.rightEmbedding_lensGluingMatrix_boundaryInclusion`,
  `LowDimTopology.LensHeegaardSplittingInterop.lensCover_frontierHomeomorph_compat`:
  exact gluing compatibility of cover embeddings, quotient embeddings, and 3-manifold handlebody
  frontier homeomorphisms.
* `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceOne_sphereGluing_simp`:
  order-one (`m = 1`) reduction of the lens-space splitting and solid-torus embeddings to the
  Clifford Heegaard splitting on `S³`.
* `LowDimTopology.LensHeegaardSplittingInterop.lensSpaceFirstHomologyAddEquivOfLift_eq`,
  `LowDimTopology.LensHeegaardSplittingInterop.leftCoreLoop_homologyClass`,
  `LowDimTopology.LensHeegaardSplittingInterop.rightCoreLoop_homologyClass`,
  `addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ`:
  basepoint/lift independence of the `ZMod p` homology presentation, core-circle homology classes
  `(ℓ 1)⁻¹` and `(ℓ 0)⁻¹`, order-`p` generator classes, and concrete `p = 3`, `p = 2`, and `p = 1`
  witnesses.
-/

public section

noncomputable section

open Metric Set Topology Function TauCeti

namespace LowDimTopology.LensHeegaardSplittingInterop

/-! ### 1. Heegaard Surface and Solid-Torus Frontier Identifications -/

section FrontierAndGluing

/-- The Heegaard surface of `TauCeti.LensSpace.heegaardSplitting m ℓ` is the image under the
quotient projection of the Clifford torus `{x ∈ S³ | ‖x 0‖ = ‖x 1‖}`. -/
theorem lensSpace_heegaardSurface_eq (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ) :
    (LensSpace.heegaardSplitting m ℓ).surface =
      LensSpace.mk m ℓ '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  ext y
  rw [HeegaardSplitting.mem_surface_iff, LensSpace.heegaardSplitting_left,
    LensSpace.heegaardSplitting_right]
  constructor
  · rintro ⟨⟨x, hxL, rfl⟩, ⟨x', hxR, hxx'⟩⟩
    obtain ⟨a, ha⟩ := (LensSpace.mk_eq_mk_iff m ℓ x' x).1 hxx'
    have h0 : ‖(x' : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      rw [← ha, norm_lensRotation_apply]
    have h1 : ‖(x' : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [← ha, norm_lensRotation_apply]
    refine ⟨x, le_antisymm hxL ?_, rfl⟩
    rw [← h0, ← h1]
    exact hxR
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, le_of_eq hx, rfl⟩, ⟨x, le_of_eq hx.symm, rfl⟩⟩

/-- The boundary torus of `TauCeti.LensSpace.leftCover e` is the Clifford torus
`{x ∈ S³ | ‖x 0‖ = ‖x 1‖}`. -/
theorem range_leftCover_boundaryInclusion (e : ℤ) :
    range (LensSpace.leftCover e ∘ SolidTorus.boundaryInclusion) =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    simp [LensSpace.coe_leftCover_apply_zero, LensSpace.coe_leftCover_apply_one,
      SolidTorus.coe_boundaryInclusion_fst]
  · intro hx
    have hx_mem : x ∈ range (LensSpace.leftCover e) := by
      rw [LensSpace.range_leftCover]
      exact le_of_eq hx
    obtain ⟨p, rfl⟩ := hx_mem
    have hnorm : ‖(p.1 : ℂ)‖ = 1 := by
      have hpos : (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
      simp only [mem_ofPred_eq, LensSpace.coe_leftCover_apply_zero,
        LensSpace.coe_leftCover_apply_one, norm_smul, norm_mul, Circle.norm_coe, mul_one,
        norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
      exact (mul_eq_left₀ hpos).1 hx
    have hp : p ∈ range SolidTorus.boundaryInclusion := by
      rw [SolidTorus.range_boundaryInclusion]
      exact hnorm
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q, rfl⟩

/-- The boundary torus of `TauCeti.LensSpace.rightCover e` is the Clifford torus
`{x ∈ S³ | ‖x 0‖ = ‖x 1‖}`. -/
theorem range_rightCover_boundaryInclusion (e : ℤ) :
    range (LensSpace.rightCover e ∘ SolidTorus.boundaryInclusion) =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    simp [LensSpace.coe_rightCover_apply_zero, LensSpace.coe_rightCover_apply_one,
      SolidTorus.coe_boundaryInclusion_fst]
  · intro hx
    have hx_mem : x ∈ range (LensSpace.rightCover e) := by
      rw [LensSpace.range_rightCover]
      exact le_of_eq hx.symm
    obtain ⟨p, rfl⟩ := hx_mem
    have hnorm : ‖(p.1 : ℂ)‖ = 1 := by
      have hpos : (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
      simp only [mem_ofPred_eq, LensSpace.coe_rightCover_apply_zero,
        LensSpace.coe_rightCover_apply_one, norm_smul, norm_mul, Circle.norm_coe, mul_one,
        norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
      exact (mul_eq_left₀ hpos).1 hx.symm
    have hp : p ∈ range SolidTorus.boundaryInclusion := by
      rw [SolidTorus.range_boundaryInclusion]
      exact hnorm
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q, rfl⟩

/-- Helper relating `SolidTorus.boundaryInclusion (u, w ^ n)` to `(p.1, w ^ n)`. -/
private theorem boundaryInclusion_pow (u w : Circle) (n : ℕ) :
    SolidTorus.boundaryInclusion (u, w ^ n) =
      ((SolidTorus.boundaryInclusion (u, w)).1, w ^ n) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [SolidTorus.coe_boundaryInclusion_fst]
  · simp [SolidTorus.boundaryInclusion_snd]

/-- Helper eta-expansion for `SolidTorus.boundaryInclusion`. -/
private theorem boundaryInclusion_eta (q : Circle × Circle) :
    ((SolidTorus.boundaryInclusion q).1, q.2) = SolidTorus.boundaryInclusion q :=
  Prod.ext rfl (SolidTorus.boundaryInclusion_snd q).symm

variable {m : ℕ} [NeZero m] {ℓ : Fin 2 → (ZMod m)ˣ}

/-- The image of the boundary torus under `TauCeti.LensSpace.leftEmbedding he` equals the
Heegaard surface of `TauCeti.LensSpace.heegaardSplitting m ℓ`. -/
theorem range_leftEmbedding_boundaryInclusion {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0) :
    range (LensSpace.leftEmbedding he ∘ SolidTorus.boundaryInclusion) =
      (LensSpace.heegaardSplitting m ℓ).surface := by
  rw [lensSpace_heegaardSurface_eq, ← range_leftCover_boundaryInclusion e]
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Circle, w ^ m = q.2 :=
      (Circle.isQuotientCoveringMap_npow m).surjective q.2
    refine ⟨LensSpace.leftCover e (SolidTorus.boundaryInclusion (q.1, w)), ⟨(q.1, w), rfl⟩, ?_⟩
    have hq : SolidTorus.boundaryInclusion q =
        ((SolidTorus.boundaryInclusion (q.1, w)).1, w ^ m) := by
      rw [← boundaryInclusion_pow q.1 w m, hw]
    rw [Function.comp_apply, hq, LensSpace.leftEmbedding_apply, boundaryInclusion_eta (q.1, w)]
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨(q.1, q.2 ^ m), ?_⟩
    rw [Function.comp_apply, boundaryInclusion_pow, LensSpace.leftEmbedding_apply,
      boundaryInclusion_eta (q.1, q.2)]
    rfl

/-- The image of the boundary torus under `TauCeti.LensSpace.rightEmbedding he'` equals the
Heegaard surface of `TauCeti.LensSpace.heegaardSplitting m ℓ`. -/
theorem range_rightEmbedding_boundaryInclusion {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) :
    range (LensSpace.rightEmbedding he' ∘ SolidTorus.boundaryInclusion) =
      (LensSpace.heegaardSplitting m ℓ).surface := by
  rw [lensSpace_heegaardSurface_eq, ← range_rightCover_boundaryInclusion e']
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Circle, w ^ m = q.2 :=
      (Circle.isQuotientCoveringMap_npow m).surjective q.2
    refine ⟨LensSpace.rightCover e' (SolidTorus.boundaryInclusion (q.1, w)), ⟨(q.1, w), rfl⟩, ?_⟩
    have hq : SolidTorus.boundaryInclusion q =
        ((SolidTorus.boundaryInclusion (q.1, w)).1, w ^ m) := by
      rw [← boundaryInclusion_pow q.1 w m, hw]
    rw [Function.comp_apply, hq, LensSpace.rightEmbedding_apply, boundaryInclusion_eta (q.1, w)]
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨(q.1, q.2 ^ m), ?_⟩
    rw [Function.comp_apply, boundaryInclusion_pow, LensSpace.rightEmbedding_apply,
      boundaryInclusion_eta (q.1, q.2)]
    rfl

/-- Homeomorphism `SolidTorus ≃ₜ (heegaardSplitting m ℓ).left` induced by
`TauCeti.LensSpace.leftEmbedding he`. -/
def leftPieceHomeomorphSolidTorus {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0) :
    SolidTorus ≃ₜ (LensSpace.heegaardSplitting m ℓ).left :=
  ((LensSpace.isClosedEmbedding_leftEmbedding he).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr ((LensSpace.range_leftEmbedding he).trans
      (LensSpace.heegaardSplitting_left m ℓ).symm))

/-- Definitional formula for `leftPieceHomeomorphSolidTorus`. -/
theorem leftPieceHomeomorphSolidTorus_def {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0) :
    leftPieceHomeomorphSolidTorus he =
      ((LensSpace.isClosedEmbedding_leftEmbedding he).isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr ((LensSpace.range_leftEmbedding he).trans
          (LensSpace.heegaardSplitting_left m ℓ).symm)) := by rfl

/-- Underlying lens-space point of `leftPieceHomeomorphSolidTorus he p`. -/
@[simp]
theorem coe_leftPieceHomeomorphSolidTorus_apply {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (p : SolidTorus) :
    (leftPieceHomeomorphSolidTorus he p : LensSpace m ℓ) = LensSpace.leftEmbedding he p := by rfl

/-- Homeomorphism `SolidTorus ≃ₜ (heegaardSplitting m ℓ).right` induced by
`TauCeti.LensSpace.rightEmbedding he'`. -/
def rightPieceHomeomorphSolidTorus {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) :
    SolidTorus ≃ₜ (LensSpace.heegaardSplitting m ℓ).right :=
  ((LensSpace.isClosedEmbedding_rightEmbedding he').isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr ((LensSpace.range_rightEmbedding he').trans
      (LensSpace.heegaardSplitting_right m ℓ).symm))

/-- Definitional formula for `rightPieceHomeomorphSolidTorus`. -/
theorem rightPieceHomeomorphSolidTorus_def {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) :
    rightPieceHomeomorphSolidTorus he' =
      ((LensSpace.isClosedEmbedding_rightEmbedding he').isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr ((LensSpace.range_rightEmbedding he').trans
          (LensSpace.heegaardSplitting_right m ℓ).symm)) := by rfl

/-- Underlying lens-space point of `rightPieceHomeomorphSolidTorus he' p`. -/
@[simp]
theorem coe_rightPieceHomeomorphSolidTorus_apply {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (p : SolidTorus) :
    (rightPieceHomeomorphSolidTorus he' p : LensSpace m ℓ) = LensSpace.rightEmbedding he' p := by
  rfl

/-- Homeomorphism `Circle × Circle ≃ₜ (heegaardSplitting m ℓ).surface` induced by restricting
`TauCeti.LensSpace.leftEmbedding he` to the solid-torus boundary. -/
def leftFrontierSurfaceHomeomorph {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0) :
    Circle × Circle ≃ₜ (LensSpace.heegaardSplitting m ℓ).surface :=
  (((LensSpace.isClosedEmbedding_leftEmbedding he).isEmbedding.comp
      SolidTorus.isEmbedding_boundaryInclusion).toHomeomorph).trans
    (Homeomorph.setCongr (range_leftEmbedding_boundaryInclusion he))

/-- Definitional formula for `leftFrontierSurfaceHomeomorph`. -/
theorem leftFrontierSurfaceHomeomorph_def {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0) :
    leftFrontierSurfaceHomeomorph he =
      (((LensSpace.isClosedEmbedding_leftEmbedding he).isEmbedding.comp
          SolidTorus.isEmbedding_boundaryInclusion).toHomeomorph).trans
        (Homeomorph.setCongr (range_leftEmbedding_boundaryInclusion he)) := by rfl

/-- Underlying lens-space point of `leftFrontierSurfaceHomeomorph he q`. -/
@[simp]
theorem coe_leftFrontierSurfaceHomeomorph_apply {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (q : Circle × Circle) :
    (leftFrontierSurfaceHomeomorph he q : LensSpace m ℓ) =
      LensSpace.leftEmbedding he (SolidTorus.boundaryInclusion q) := by rfl

/-- Homeomorphism `Circle × Circle ≃ₜ (heegaardSplitting m ℓ).surface` induced by restricting
`TauCeti.LensSpace.rightEmbedding he'` to the solid-torus boundary. -/
def rightFrontierSurfaceHomeomorph {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) :
    Circle × Circle ≃ₜ (LensSpace.heegaardSplitting m ℓ).surface :=
  (((LensSpace.isClosedEmbedding_rightEmbedding he').isEmbedding.comp
      SolidTorus.isEmbedding_boundaryInclusion).toHomeomorph).trans
    (Homeomorph.setCongr (range_rightEmbedding_boundaryInclusion he'))

/-- Definitional formula for `rightFrontierSurfaceHomeomorph`. -/
theorem rightFrontierSurfaceHomeomorph_def {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) :
    rightFrontierSurfaceHomeomorph he' =
      (((LensSpace.isClosedEmbedding_rightEmbedding he').isEmbedding.comp
          SolidTorus.isEmbedding_boundaryInclusion).toHomeomorph).trans
        (Homeomorph.setCongr (range_rightEmbedding_boundaryInclusion he')) := by rfl

/-- Underlying lens-space point of `rightFrontierSurfaceHomeomorph he' q`. -/
@[simp]
theorem coe_rightFrontierSurfaceHomeomorph_apply {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (q : Circle × Circle) :
    (rightFrontierSurfaceHomeomorph he' q : LensSpace m ℓ) =
      LensSpace.rightEmbedding he' (SolidTorus.boundaryInclusion q) := by rfl

/-- The determinant-`-1` gluing matrix `!![-e', k; (m : ℤ), e] ∈ GL (Fin 2) ℤ` associated to a
Bézout relation `e * e' + k * m = 1`, expressing the boundary transition from `leftEmbedding` to
`rightEmbedding` on `L(m; ℓ₀, ℓ₁)`. -/
def lensGluingMatrix (m : ℕ) (e e' k : ℤ) (h : e * e' + k * (m : ℤ) = 1) : GL (Fin 2) ℤ where
  val := !![-e', k; (m : ℤ), e]
  inv := !![-e, k; (m : ℤ), e']
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h

/-- The underlying `2 × 2` integer matrix of `lensGluingMatrix`. -/
@[simp]
theorem coe_lensGluingMatrix (m : ℕ) (e e' k : ℤ) (h : e * e' + k * (m : ℤ) = 1) :
    (lensGluingMatrix m e e' k h : Matrix (Fin 2) (Fin 2) ℤ) = !![-e', k; (m : ℤ), e] := by rfl

/-- The inverse matrix of `lensGluingMatrix`. -/
theorem coe_lensGluingMatrix_inv (m : ℕ) (e e' k : ℤ) (h : e * e' + k * (m : ℤ) = 1) :
    (((lensGluingMatrix m e e' k h)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-e, k; (m : ℤ), e'] := by rfl

/-- The gluing matrix `lensGluingMatrix m e e' k h` has determinant `-1`. -/
theorem det_lensGluingMatrix (m : ℕ) (e e' k : ℤ) (h : e * e' + k * (m : ℤ) = 1) :
    (lensGluingMatrix m e e' k h : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  rw [coe_lensGluingMatrix, Matrix.det_fin_two_of]
  linear_combination -h

/-- Explicit torus action of `lensGluingMatrix m e e' k h`. -/
theorem lensGluingMatrix_torusHomeomorph_apply (m : ℕ) (e e' k : ℤ)
    (h : e * e' + k * (m : ℤ) = 1) (q : Circle × Circle) :
    (lensGluingMatrix m e e' k h).torusHomeomorph q =
      (q.1 ^ (-e') * q.2 ^ k, q.1 ^ (m : ℤ) * q.2 ^ e) := by
  simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply]

/-- The determinant-`-1` cover gluing matrix `!![-e', 1 - e * e'; 1, e] ∈ GL (Fin 2) ℤ`,
expressing the boundary transition from `leftCover e` to `rightCover e'` on `S³`. -/
def coverGluingMatrix (e e' : ℤ) : GL (Fin 2) ℤ :=
  lensGluingMatrix 1 e e' (1 - e * e') (by ring)

/-- Definitional relation between `coverGluingMatrix` and `lensGluingMatrix` at `m = 1`. -/
theorem coverGluingMatrix_def (e e' : ℤ) :
    coverGluingMatrix e e' = lensGluingMatrix 1 e e' (1 - e * e') (by ring) := by rfl

/-- The underlying `2 × 2` integer matrix of `coverGluingMatrix`. -/
@[simp]
theorem coe_coverGluingMatrix (e e' : ℤ) :
    (coverGluingMatrix e e' : Matrix (Fin 2) (Fin 2) ℤ) = !![-e', 1 - e * e'; 1, e] := by
  simp [coverGluingMatrix]

/-- The inverse matrix of `coverGluingMatrix`. -/
theorem coe_coverGluingMatrix_inv (e e' : ℤ) :
    (((coverGluingMatrix e e')⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-e, 1 - e * e'; 1, e'] := by
  rw [coverGluingMatrix_def, coe_lensGluingMatrix_inv]
  norm_num

/-- The cover gluing matrix `coverGluingMatrix e e'` has determinant `-1`. -/
theorem det_coverGluingMatrix (e e' : ℤ) :
    (coverGluingMatrix e e' : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
  det_lensGluingMatrix 1 e e' (1 - e * e') (by ring)

/-- Explicit torus action of `coverGluingMatrix e e'`. -/
theorem coverGluingMatrix_torusHomeomorph_apply (e e' : ℤ) (q : Circle × Circle) :
    (coverGluingMatrix e e').torusHomeomorph q =
      (q.1 ^ (-e') * q.2 ^ (1 - e * e'), q.1 * q.2 ^ e) := by
  simp [coverGluingMatrix]

omit [NeZero m] in
/-- Any pair of compatible twist integers `e` and `e'` for `ℓ` satisfies a Bézout identity
`e * e' + k * m = 1` for some `k : ℤ`. -/
theorem exists_lensGluing_bezout {e e' : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (he' : (e' : ZMod m) * ℓ 0 = ℓ 1) : ∃ k : ℤ, e * e' + k * (m : ℤ) = 1 := by
  have hmul : ((e * e' - 1 : ℤ) : ZMod m) = 0 := by
    have h1 : ((e * e' : ℤ) : ZMod m) * (ℓ 1 : ZMod m) = 1 * (ℓ 1 : ZMod m) := by
      push_cast
      rw [mul_comm (e : ZMod m), mul_assoc, he, he', one_mul]
    have h2 : ((e * e' : ℤ) : ZMod m) = 1 := (ℓ 1).mul_left_inj.1 h1
    push_cast
    rw [← Int.cast_mul, h2, sub_self]
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (e * e' - 1) m).1 hmul
  exact ⟨-r, by linear_combination hr⟩

/-- **Boundary gluing on `S³`**: `rightCover e'` composed with
`(coverGluingMatrix e e').torusHomeomorph` equals `leftCover e` on the solid-torus boundary. -/
theorem rightCover_coverGluingMatrix_boundaryInclusion (e e' : ℤ) (q : Circle × Circle) :
    LensSpace.rightCover e'
        (SolidTorus.boundaryInclusion ((coverGluingMatrix e e').torusHomeomorph q)) =
      LensSpace.leftCover e (SolidTorus.boundaryInclusion q) := by
  refine Subtype.ext ?_
  ext k
  fin_cases k
  · simp [LensSpace.coe_rightCover_apply_zero, LensSpace.coe_leftCover_apply_zero,
      SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd]
  · simp only [Fin.mk_one, LensSpace.coe_rightCover_apply_one, LensSpace.coe_leftCover_apply_one,
      SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd, Circle.norm_coe,
      coverGluingMatrix_torusHomeomorph_apply]
    rw [← Circle.coe_mul]
    congr 2
    calc
      q.1 ^ (-e') * q.2 ^ (1 - e * e') * (q.1 * q.2 ^ e) ^ e'
          = q.1 ^ (-e') * q.2 ^ (1 - e * e') * (q.1 ^ e' * q.2 ^ (e * e')) := by
            rw [mul_zpow, zpow_mul]
      _ = (q.1 ^ (-e') * q.1 ^ e') * (q.2 ^ (1 - e * e') * q.2 ^ (e * e')) := by
            rw [mul_mul_mul_comm]
      _ = q.1 ^ (-e' + e') * q.2 ^ (1 - e * e' + e * e') := by
            rw [zpow_add, zpow_add]
      _ = q.2 := by simp

/-- **Boundary gluing on `L(m; ℓ₀, ℓ₁)`**: `rightEmbedding he'` composed with
`(lensGluingMatrix m e e' k h).torusHomeomorph` equals `leftEmbedding he` on the solid-torus
boundary. -/
theorem rightEmbedding_lensGluingMatrix_boundaryInclusion {e e' k : ℤ}
    (he : (e : ZMod m) * ℓ 1 = ℓ 0) (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (h : e * e' + k * (m : ℤ) = 1) (q : Circle × Circle) :
    LensSpace.rightEmbedding he'
        (SolidTorus.boundaryInclusion ((lensGluingMatrix m e e' k h).torusHomeomorph q)) =
      LensSpace.leftEmbedding he (SolidTorus.boundaryInclusion q) := by
  obtain ⟨w, hw⟩ : ∃ w : Circle, w ^ m = q.2 :=
    (Circle.isQuotientCoveringMap_npow m).surjective q.2
  have h1 : (1 - e * e' : ℤ) = k * (m : ℤ) := by linear_combination -h
  have hcover_fst :
      q.1 ^ (-e') * q.2 ^ k = ((coverGluingMatrix e e').torusHomeomorph (q.1, w)).1 := by
    simp only [coverGluingMatrix_torusHomeomorph_apply, ← hw, ← zpow_natCast, ← zpow_mul, h1,
      mul_comm (m : ℤ) k]
  have hcover_snd :
      q.1 ^ (m : ℤ) * q.2 ^ e = (((coverGluingMatrix e e').torusHomeomorph (q.1, w)).2) ^ m := by
    simp only [coverGluingMatrix_torusHomeomorph_apply, ← hw, ← zpow_natCast, mul_zpow,
      ← zpow_mul, mul_comm e (m : ℤ)]
  have hR : SolidTorus.boundaryInclusion ((lensGluingMatrix m e e' k h).torusHomeomorph q) =
      ((SolidTorus.boundaryInclusion ((coverGluingMatrix e e').torusHomeomorph (q.1, w))).1,
        (((coverGluingMatrix e e').torusHomeomorph (q.1, w)).2) ^ m) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [SolidTorus.coe_boundaryInclusion_fst, lensGluingMatrix_torusHomeomorph_apply,
        hcover_fst]
    · simp only [SolidTorus.boundaryInclusion_snd, lensGluingMatrix_torusHomeomorph_apply,
        hcover_snd]
  have hL : SolidTorus.boundaryInclusion q =
      ((SolidTorus.boundaryInclusion (q.1, w)).1, w ^ m) := by
    rw [← boundaryInclusion_pow q.1 w m, hw]
  rw [hR, hL, LensSpace.rightEmbedding_apply, LensSpace.leftEmbedding_apply,
    boundaryInclusion_eta ((coverGluingMatrix e e').torusHomeomorph (q.1, w)),
    boundaryInclusion_eta (q.1, w)]
  exact congrArg (LensSpace.mk m ℓ) (rightCover_coverGluingMatrix_boundaryInclusion e e' (q.1, w))

/-- Compatibility of `leftFrontierSurfaceHomeomorph` and `rightFrontierSurfaceHomeomorph` via
`lensGluingMatrix`. -/
theorem rightFrontierSurfaceHomeomorph_lensGluingMatrix {e e' k : ℤ}
    (he : (e : ZMod m) * ℓ 1 = ℓ 0) (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (h : e * e' + k * (m : ℤ) = 1) (q : Circle × Circle) :
    rightFrontierSurfaceHomeomorph he' ((lensGluingMatrix m e e' k h).torusHomeomorph q) =
      leftFrontierSurfaceHomeomorph he q :=
  Subtype.ext (rightEmbedding_lensGluingMatrix_boundaryInclusion he he' h q)

/-- The transition homeomorphism `(leftFrontierSurfaceHomeomorph he).trans
(rightFrontierSurfaceHomeomorph he').symm` on `Circle × Circle` equals
`(lensGluingMatrix m e e' k h).torusHomeomorph`. -/
theorem leftFrontierSurfaceHomeomorph_trans_right_symm {e e' k : ℤ}
    (he : (e : ZMod m) * ℓ 1 = ℓ 0) (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (h : e * e' + k * (m : ℤ) = 1) :
    (leftFrontierSurfaceHomeomorph he).trans (rightFrontierSurfaceHomeomorph he').symm =
      (lensGluingMatrix m e e' k h).torusHomeomorph := by
  refine Homeomorph.ext fun q ↦ ?_
  simp only [Homeomorph.trans_apply]
  exact ((rightFrontierSurfaceHomeomorph he').symm_apply_eq).2
    (rightFrontierSurfaceHomeomorph_lensGluingMatrix he he' h q).symm

/-- Transport of `eH : SolidTorus ≃ₜ handlebody 1` to the left piece of
`TauCeti.LensSpace.heegaardSplitting m ℓ`. -/
def leftPieceHomeomorphHandlebody {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (eH : SolidTorus ≃ₜ handlebody 1) :
    (LensSpace.heegaardSplitting m ℓ).left ≃ₜ
      handlebody (LensSpace.heegaardSplitting m ℓ).genus :=
  (leftPieceHomeomorphSolidTorus he).symm.trans
    (eH.trans (Homeomorph.setCongr
      (congrArg handlebody (LensSpace.heegaardSplitting_genus m ℓ).symm)))

/-- Definitional formula for `leftPieceHomeomorphHandlebody`. -/
theorem leftPieceHomeomorphHandlebody_def {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (eH : SolidTorus ≃ₜ handlebody 1) :
    leftPieceHomeomorphHandlebody he eH =
      (leftPieceHomeomorphSolidTorus he).symm.trans
        (eH.trans (Homeomorph.setCongr
          (congrArg handlebody (LensSpace.heegaardSplitting_genus m ℓ).symm))) := by rfl

/-- Evaluation of `leftPieceHomeomorphHandlebody` on a point in the image of `leftEmbedding`. -/
@[simp]
theorem coe_leftPieceHomeomorphHandlebody_apply {e : ℤ} (he : (e : ZMod m) * ℓ 1 = ℓ 0)
    (eH : SolidTorus ≃ₜ handlebody 1) (p : SolidTorus) :
    (leftPieceHomeomorphHandlebody he eH (leftPieceHomeomorphSolidTorus he p) : ℂ × ℝ) =
      (eH p : ℂ × ℝ) := by
  simp [leftPieceHomeomorphHandlebody]
  rfl

/-- Transport of `eH : SolidTorus ≃ₜ handlebody 1` to the right piece of
`TauCeti.LensSpace.heegaardSplitting m ℓ`. -/
def rightPieceHomeomorphHandlebody {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (eH : SolidTorus ≃ₜ handlebody 1) :
    (LensSpace.heegaardSplitting m ℓ).right ≃ₜ
      handlebody (LensSpace.heegaardSplitting m ℓ).genus :=
  (rightPieceHomeomorphSolidTorus he').symm.trans
    (eH.trans (Homeomorph.setCongr
      (congrArg handlebody (LensSpace.heegaardSplitting_genus m ℓ).symm)))

/-- Definitional formula for `rightPieceHomeomorphHandlebody`. -/
theorem rightPieceHomeomorphHandlebody_def {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (eH : SolidTorus ≃ₜ handlebody 1) :
    rightPieceHomeomorphHandlebody he' eH =
      (rightPieceHomeomorphSolidTorus he').symm.trans
        (eH.trans (Homeomorph.setCongr
          (congrArg handlebody (LensSpace.heegaardSplitting_genus m ℓ).symm))) := by rfl

/-- Evaluation of `rightPieceHomeomorphHandlebody` on a point in the image of `rightEmbedding`. -/
@[simp]
theorem coe_rightPieceHomeomorphHandlebody_apply {e' : ℤ} (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (eH : SolidTorus ≃ₜ handlebody 1) (p : SolidTorus) :
    (rightPieceHomeomorphHandlebody he' eH (rightPieceHomeomorphSolidTorus he' p) : ℂ × ℝ) =
      (eH p : ℂ × ℝ) := by
  simp [rightPieceHomeomorphHandlebody]
  rfl

/-- **Unified cover/embedding/frontier compatibility for lens-space Heegaard splittings**:
given a solid-torus handlebody model `eH : SolidTorus ≃ₜ handlebody 1`, compatible twist integers
`e, e'` with Bézout relation `e * e' + k * m = 1`, a torus point `q : Circle × Circle`, and an
`m`-th root `w` of `q.2`, the induced handlebody identifications `eL` and `eR` make
`HeegaardSplitting.surfaceHomeomorphFrontierLeft` and
`HeegaardSplitting.surfaceHomeomorphFrontierRight` agree in `ℂ × ℝ` and on `frontier (handlebody 1)`
with `lensGluingMatrix` on `L(m; ℓ₀, ℓ₁)` and with `coverGluingMatrix` lifted to `leftCover` and
`rightCover` on `S³`. -/
theorem lensCover_frontierHomeomorph_compat {e e' k : ℤ}
    (he : (e : ZMod m) * ℓ 1 = ℓ 0) (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (h : e * e' + k * (m : ℤ) = 1) (eH : SolidTorus ≃ₜ handlebody 1)
    (q : Circle × Circle) {w : Circle} (hw : w ^ m = q.2) :
    let s := LensSpace.heegaardSplitting m ℓ
    let hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    let eL := leftPieceHomeomorphHandlebody he eH
    let eR := rightPieceHomeomorphHandlebody he' eH
    let x := leftFrontierSurfaceHomeomorph he q
    let yL := s.surfaceHomeomorphFrontierLeft hE eL x
    let yR := s.surfaceHomeomorphFrontierRight hE eR x
    (yL : ℂ × ℝ) = (eH (SolidTorus.boundaryInclusion q) : ℂ × ℝ) ∧
    (yR : ℂ × ℝ) =
      (eH (SolidTorus.boundaryInclusion
        ((lensGluingMatrix m e e' k h).torusHomeomorph q)) : ℂ × ℝ) ∧
    (((s.surfaceHomeomorphFrontierLeft hE eL).symm.trans
        (s.surfaceHomeomorphFrontierRight hE eR) yL : frontier (handlebody s.genus)) : ℂ × ℝ) =
      (eH (SolidTorus.boundaryInclusion
        ((lensGluingMatrix m e e' k h).torusHomeomorph q)) : ℂ × ℝ) ∧
    (x : LensSpace m ℓ) =
      LensSpace.mk m ℓ (LensSpace.leftCover e (SolidTorus.boundaryInclusion (q.1, w))) ∧
    (x : LensSpace m ℓ) =
      LensSpace.mk m ℓ
        (LensSpace.rightCover e'
          (SolidTorus.boundaryInclusion ((coverGluingMatrix e e').torusHomeomorph (q.1, w)))) := by
  intro s hE eL eR x yL yR
  have hxL : (⟨x.1, x.2.1⟩ : s.left) =
      leftPieceHomeomorphSolidTorus he (SolidTorus.boundaryInclusion q) :=
    Subtype.ext rfl
  have hxR : (⟨x.1, x.2.2⟩ : s.right) =
      rightPieceHomeomorphSolidTorus he'
        (SolidTorus.boundaryInclusion ((lensGluingMatrix m e e' k h).torusHomeomorph q)) :=
    Subtype.ext (rightEmbedding_lensGluingMatrix_boundaryInclusion he he' h q).symm
  have hyL : (yL : ℂ × ℝ) = (eH (SolidTorus.boundaryInclusion q) : ℂ × ℝ) := by
    change (s.surfaceHomeomorphFrontierLeft hE eL x : ℂ × ℝ) = _
    rw [HeegaardSplitting.coe_surfaceHomeomorphFrontierLeft_apply, hxL]
    exact coe_leftPieceHomeomorphHandlebody_apply he eH (SolidTorus.boundaryInclusion q)
  have hyR : (yR : ℂ × ℝ) =
      (eH (SolidTorus.boundaryInclusion
        ((lensGluingMatrix m e e' k h).torusHomeomorph q)) : ℂ × ℝ) := by
    change (s.surfaceHomeomorphFrontierRight hE eR x : ℂ × ℝ) = _
    rw [HeegaardSplitting.coe_surfaceHomeomorphFrontierRight_apply, hxR]
    exact coe_rightPieceHomeomorphHandlebody_apply he' eH
      (SolidTorus.boundaryInclusion ((lensGluingMatrix m e e' k h).torusHomeomorph q))
  have htrans :
      (((s.surfaceHomeomorphFrontierLeft hE eL).symm.trans
          (s.surfaceHomeomorphFrontierRight hE eR) yL : frontier (handlebody s.genus)) : ℂ × ℝ) =
        (eH (SolidTorus.boundaryInclusion
          ((lensGluingMatrix m e e' k h).torusHomeomorph q)) : ℂ × ℝ) := by
    simp only [Homeomorph.trans_apply, yL, Homeomorph.symm_apply_apply]
    exact hyR
  have hliftL : (x : LensSpace m ℓ) =
      LensSpace.mk m ℓ (LensSpace.leftCover e (SolidTorus.boundaryInclusion (q.1, w))) := by
    have hq : SolidTorus.boundaryInclusion q =
        ((SolidTorus.boundaryInclusion (q.1, w)).1, w ^ m) := by
      rw [← boundaryInclusion_pow q.1 w m, hw]
    change LensSpace.leftEmbedding he (SolidTorus.boundaryInclusion q) = _
    rw [hq, LensSpace.leftEmbedding_apply, boundaryInclusion_eta (q.1, w)]
  have hliftR : (x : LensSpace m ℓ) =
      LensSpace.mk m ℓ
        (LensSpace.rightCover e'
          (SolidTorus.boundaryInclusion ((coverGluingMatrix e e').torusHomeomorph (q.1, w)))) := by
    rw [hliftL, rightCover_coverGluingMatrix_boundaryInclusion]
  exact ⟨hyL, hyR, htrans, hliftL, hliftR⟩

/-- Existential form of `lensCover_frontierHomeomorph_compat`, instantiating the handlebody model
from `TauCeti.nonempty_homeomorph_handlebody_one`. -/
theorem exists_lensCover_frontierHomeomorph_compat {e e' k : ℤ}
    (he : (e : ZMod m) * ℓ 1 = ℓ 0) (he' : (e' : ZMod m) * ℓ 0 = ℓ 1)
    (h : e * e' + k * (m : ℤ) = 1) :
    ∃ eH : SolidTorus ≃ₜ handlebody 1,
      let s := LensSpace.heegaardSplitting m ℓ
      let hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
      let eL := leftPieceHomeomorphHandlebody he eH
      let eR := rightPieceHomeomorphHandlebody he' eH
      ∀ q : Circle × Circle,
        (((s.surfaceHomeomorphFrontierLeft hE eL).symm.trans
            (s.surfaceHomeomorphFrontierRight hE eR)
            (s.surfaceHomeomorphFrontierLeft hE eL (leftFrontierSurfaceHomeomorph he q)) :
            frontier (handlebody s.genus)) : ℂ × ℝ) =
          (eH (SolidTorus.boundaryInclusion
            ((lensGluingMatrix m e e' k h).torusHomeomorph q)) : ℂ × ℝ) := by
  obtain ⟨eH'⟩ := nonempty_homeomorph_handlebody_one
  refine ⟨eH'.symm, fun q ↦ ?_⟩
  obtain ⟨w, hw⟩ := (Circle.isQuotientCoveringMap_npow m).surjective q.2
  exact (lensCover_frontierHomeomorph_compat he he' h eH'.symm q hw).2.2.1

end FrontierAndGluing

/-! ### 2. Order-One Sphere Gluing (`L(1, ℓ) ≃ₜ S³`) -/

section OrderOneSphereGluing

/-- For `m = 1`, `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm` sends `leftEmbedding he` to
`leftCover e`. -/
theorem homeomorphSphereOne_symm_leftEmbedding (ℓ : Fin 2 → (ZMod 1)ˣ) {e : ℤ}
    (he : (e : ZMod 1) * ℓ 1 = ℓ 0) (p : SolidTorus) :
    (LensSpace.homeomorphSphereOne ℓ).symm (LensSpace.leftEmbedding he p) =
      LensSpace.leftCover e p := by
  have hp : p = (p.1, p.2 ^ 1) := by simp
  conv_lhs => rw [hp]
  rw [LensSpace.leftEmbedding_apply, LensSpace.homeomorphSphereOne_symm_mk]

/-- For `m = 1`, `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm` sends `rightEmbedding he'` to
`rightCover e'`. -/
theorem homeomorphSphereOne_symm_rightEmbedding (ℓ : Fin 2 → (ZMod 1)ˣ) {e' : ℤ}
    (he' : (e' : ZMod 1) * ℓ 0 = ℓ 1) (p : SolidTorus) :
    (LensSpace.homeomorphSphereOne ℓ).symm (LensSpace.rightEmbedding he' p) =
      LensSpace.rightCover e' p := by
  have hp : p = (p.1, p.2 ^ 1) := by simp
  conv_lhs => rw [hp]
  rw [LensSpace.rightEmbedding_apply, LensSpace.homeomorphSphereOne_symm_mk]

/-- For `m = 1`, `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm` maps the left piece of
`heegaardSplitting 1 ℓ` to `{x ∈ S³ | ‖x 0‖ ≤ ‖x 1‖}`. -/
theorem homeomorphSphereOne_symm_left (ℓ : Fin 2 → (ZMod 1)ˣ) :
    ⇑(LensSpace.homeomorphSphereOne ℓ).symm '' (LensSpace.heegaardSplitting 1 ℓ).left =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  rw [LensSpace.heegaardSplitting_left]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨LensSpace.mk 1 ℓ x, ⟨x, hx, rfl⟩, LensSpace.homeomorphSphereOne_symm_mk ℓ x⟩

/-- For `m = 1`, `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm` maps the right piece of
`heegaardSplitting 1 ℓ` to `{x ∈ S³ | ‖x 1‖ ≤ ‖x 0‖}`. -/
theorem homeomorphSphereOne_symm_right (ℓ : Fin 2 → (ZMod 1)ˣ) :
    ⇑(LensSpace.homeomorphSphereOne ℓ).symm '' (LensSpace.heegaardSplitting 1 ℓ).right =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
  rw [LensSpace.heegaardSplitting_right]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨LensSpace.mk 1 ℓ x, ⟨x, hx, rfl⟩, LensSpace.homeomorphSphereOne_symm_mk ℓ x⟩

/-- For `m = 1`, `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm` maps the Heegaard surface of
`heegaardSplitting 1 ℓ` to the Clifford torus `{x ∈ S³ | ‖x 0‖ = ‖x 1‖}`. -/
theorem homeomorphSphereOne_symm_surface (ℓ : Fin 2 → (ZMod 1)ˣ) :
    ⇑(LensSpace.homeomorphSphereOne ℓ).symm '' (LensSpace.heegaardSplitting 1 ℓ).surface =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  rw [lensSpace_heegaardSurface_eq]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨LensSpace.mk 1 ℓ x, ⟨x, hx, rfl⟩, LensSpace.homeomorphSphereOne_symm_mk ℓ x⟩

/-- At zero twist on `S³`, `rightCover 0` on the swapped boundary torus agrees with `leftCover 0`.
-/
theorem rightCover_zero_boundaryInclusion_swap (q : Circle × Circle) :
    LensSpace.rightCover 0 (SolidTorus.boundaryInclusion q.swap) =
      LensSpace.leftCover 0 (SolidTorus.boundaryInclusion q) := by
  have h := rightCover_coverGluingMatrix_boundaryInclusion 0 0 q
  simpa [coverGluingMatrix_torusHomeomorph_apply, Prod.swap] using h

/-- **Order-one sphere gluing summary**: under `(TauCeti.LensSpace.homeomorphSphereOne ℓ).symm`,
`leftEmbedding` and `rightEmbedding` reduce to `leftCover` and `rightCover`, the splitting
`heegaardSplitting 1 ℓ` transports to the Clifford splitting on `S³ ⊆ EuclideanSpace ℂ (Fin 2)`,
and on the boundary `leftCover 0 (boundaryInclusion q) = rightCover 0 (boundaryInclusion q.swap)`.
-/
theorem lensSpaceOne_sphereGluing_simp (ℓ : Fin 2 → (ZMod 1)ˣ) {e e' : ℤ}
    (he : (e : ZMod 1) * ℓ 1 = ℓ 0) (he' : (e' : ZMod 1) * ℓ 0 = ℓ 1)
    (p : SolidTorus) (q : Circle × Circle) :
    let sClifford :=
      cliffordHeegaardSplitting.transHomeomorph
        (EuclideanSpace.finTwoEquivProd ℂ).unitSphereIsometryEquiv.toHomeomorph.symm
    let sOne :=
      (LensSpace.heegaardSplitting 1 ℓ).transHomeomorph (LensSpace.homeomorphSphereOne ℓ).symm
    (LensSpace.homeomorphSphereOne ℓ).symm (LensSpace.leftEmbedding he p) =
      LensSpace.leftCover e p ∧
    (LensSpace.homeomorphSphereOne ℓ).symm (LensSpace.rightEmbedding he' p) =
      LensSpace.rightCover e' p ∧
    sOne.genus = sClifford.genus ∧
    sOne.left = sClifford.left ∧
    sOne.right = sClifford.right ∧
    sOne.surface = sClifford.surface ∧
    LensSpace.leftCover 0 (SolidTorus.boundaryInclusion q) =
      LensSpace.rightCover 0 (SolidTorus.boundaryInclusion q.swap) := by
  intro sClifford sOne
  have hL : sOne.left = sClifford.left := by
    rw [HeegaardSplitting.transHomeomorph_left, homeomorphSphereOne_symm_left,
      HeegaardSplitting.transHomeomorph_left, Homeomorph.image_symm]
    ext x
    simp
  have hR : sOne.right = sClifford.right := by
    rw [HeegaardSplitting.transHomeomorph_right, homeomorphSphereOne_symm_right,
      HeegaardSplitting.transHomeomorph_right, Homeomorph.image_symm]
    ext x
    simp
  have hS : sOne.surface = sClifford.surface := by
    rw [HeegaardSplitting.surface_def, HeegaardSplitting.surface_def, hL, hR]
  refine ⟨homeomorphSphereOne_symm_leftEmbedding ℓ he p,
    homeomorphSphereOne_symm_rightEmbedding ℓ he' p, ?_, hL, hR, hS,
    (rightCover_zero_boundaryInclusion_swap q).symm⟩
  simp [sOne, sClifford]

end OrderOneSphereGluing

/-! ### 3. Canonical `ℤ/pℤ` First-Homology Presentation and Curve Homology Bridge -/

section FirstHomologyAndCurveBridge

/-- Canonical additive equivalence `Additive (Multiplicative A) ≃+ A`. -/
private def additiveMultiplicativeAddEquiv (A : Type*) [Add A] :
    Additive (Multiplicative A) ≃+ A where
  toFun a := a.toMul.toAdd
  invFun a := Additive.ofMul (Multiplicative.ofAdd a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The canonical basepoint `(0, 1)` on the unit 3-sphere of `ℂ²`. -/
def sphereBasepoint : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 1 (1 : ℂ), by simp⟩

/-- Coordinate `0` of `sphereBasepoint` is `0`. -/
@[simp]
theorem coe_sphereBasepoint_zero :
    (sphereBasepoint : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
  simp [sphereBasepoint]

/-- Coordinate `1` of `sphereBasepoint` is `1`. -/
@[simp]
theorem coe_sphereBasepoint_one :
    (sphereBasepoint : EuclideanSpace ℂ (Fin 2)) 1 = 1 := by
  simp [sphereBasepoint]

/-- `leftCover e (0, 1)` equals `sphereBasepoint` for every twist `e : ℤ`. -/
theorem leftCover_zero_one (e : ℤ) : LensSpace.leftCover e (0, 1) = sphereBasepoint := by
  refine Subtype.ext ?_
  ext k
  fin_cases k <;> simp [LensSpace.coe_leftCover_apply_zero, LensSpace.coe_leftCover_apply_one]

/-- The secondary basepoint `(1, 0)` on the unit 3-sphere of `ℂ²`. -/
def sphereRightBasepoint : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 (1 : ℂ), by simp⟩

/-- Coordinate `0` of `sphereRightBasepoint` is `1`. -/
@[simp]
theorem coe_sphereRightBasepoint_zero :
    (sphereRightBasepoint : EuclideanSpace ℂ (Fin 2)) 0 = 1 := by
  simp [sphereRightBasepoint]

/-- Coordinate `1` of `sphereRightBasepoint` is `0`. -/
@[simp]
theorem coe_sphereRightBasepoint_one :
    (sphereRightBasepoint : EuclideanSpace ℂ (Fin 2)) 1 = 0 := by
  simp [sphereRightBasepoint]

/-- `rightCover e' (0, 1)` equals `sphereRightBasepoint` for every twist `e' : ℤ`. -/
theorem rightCover_zero_one (e' : ℤ) : LensSpace.rightCover e' (0, 1) = sphereRightBasepoint := by
  refine Subtype.ext ?_
  ext k
  fin_cases k <;> simp [LensSpace.coe_rightCover_apply_zero, LensSpace.coe_rightCover_apply_one]

/-- The canonical basepoint `mk p ℓ (0, 1)` of `TauCeti.LensSpace p ℓ`. -/
def lensBasepoint (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) : LensSpace p ℓ :=
  LensSpace.mk p ℓ sphereBasepoint

/-- Definitional formula for `lensBasepoint`. -/
theorem lensBasepoint_def (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    lensBasepoint p ℓ = LensSpace.mk p ℓ sphereBasepoint := by rfl

/-- `leftEmbedding he (0, 1)` equals `lensBasepoint p ℓ`. -/
theorem leftEmbedding_zero_one {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e : ℤ}
    (he : (e : ZMod p) * ℓ 1 = ℓ 0) :
    LensSpace.leftEmbedding he (0, 1) = lensBasepoint p ℓ := by
  have h1 : ((0 : closedBall (0 : ℂ) 1), (1 : Circle)) = (0, (1 : Circle) ^ p) := by simp
  rw [h1, LensSpace.leftEmbedding_apply, leftCover_zero_one, lensBasepoint_def]

/-- `rightEmbedding he' (0, 1)` equals `LensSpace.mk p ℓ sphereRightBasepoint`. -/
theorem rightEmbedding_zero_one {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e' : ℤ}
    (he' : (e' : ZMod p) * ℓ 0 = ℓ 1) :
    LensSpace.rightEmbedding he' (0, 1) = LensSpace.mk p ℓ sphereRightBasepoint := by
  have h1 : ((0 : closedBall (0 : ℂ) 1), (1 : Circle)) = (0, (1 : Circle) ^ p) := by simp
  rw [h1, LensSpace.rightEmbedding_apply, rightCover_zero_one]

/-- Presentation of the singular first homology of `TauCeti.LensSpace p ℓ` as `ZMod p`, constructed
at an arbitrary basepoint `x` and chosen lift `e : mk p ℓ ⁻¹' {x}` via Hurewicz, abelianization,
and `TauCeti.LensSpace.fundamentalGroupMulEquiv`. -/
def lensSpaceFirstHomologyAddEquivOfLift (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {x : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x}) :
    ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 ≃+ ZMod p :=
  ((HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (LensSpace p ℓ)) x).symm.trans
    (MulEquiv.toAdditive
      ((LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e).abelianizationCongr.trans
        Group.Abelianization.equivOfComm.symm))).trans
    (additiveMultiplicativeAddEquiv (ZMod p))

/-- Evaluation of `lensSpaceFirstHomologyAddEquivOfLift` on a Hurewicz image of an element of
`π₁(LensSpace p ℓ, x)`. -/
private theorem lensSpaceFirstHomologyAddEquivOfLift_hurewicz (p : ℕ) [NeZero p]
    (ℓ : Fin 2 → (ZMod p)ˣ) {x : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x})
    (g : FundamentalGroup (LensSpace p ℓ) x) :
    lensSpaceFirstHomologyAddEquivOfLift p ℓ e
        (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (LensSpace p ℓ)) x
          (Additive.ofMul (Group.Abelianization.of g))) =
      (LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e g).toAdd := by
  unfold lensSpaceFirstHomologyAddEquivOfLift
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  change Multiplicative.toAdd (Group.Abelianization.equivOfComm.symm
      ((LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e).abelianizationCongr
        (Group.Abelianization.of g))) = _
  rw [Group.abelianizationCongr_of]
  exact congrArg Multiplicative.toAdd
    (Group.Abelianization.equivOfComm.symm_apply_apply
      (LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e g))

/-- Evaluation of `lensSpaceFirstHomologyAddEquivOfLift` on the homology class of a loop based at
`x`. -/
theorem lensSpaceFirstHomologyAddEquivOfLift_loopClass (p : ℕ) [NeZero p]
    (ℓ : Fin 2 → (ZMod p)ˣ) {x : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x})
    (γ : Path x x) :
    lensSpaceFirstHomologyAddEquivOfLift p ℓ e
        (HurewiczOne.H₁AddEquivHomology (TopCat.of (LensSpace p ℓ))
          (HurewiczOne.loopClass (X := TopCat.of (LensSpace p ℓ)) γ)) =
      (LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  rw [← HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of (LensSpace p ℓ)) γ]
  exact lensSpaceFirstHomologyAddEquivOfLift_hurewicz p ℓ e
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

/-- Basepoint-change invariance of `LensSpace.fundamentalGroupMulEquiv` along the projection of a
path in the universal cover `S³`. -/
private theorem fundamentalGroupMulEquiv_basepointChange (p : ℕ) [NeZero p]
    (ℓ : Fin 2 → (ZMod p)ˣ) {x x' : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x})
    (e' : LensSpace.mk p ℓ ⁻¹' {x'}) (σ : Path e.1 e'.1) (g : FundamentalGroup (LensSpace p ℓ) x) :
    LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e'
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          ((σ.map (LensSpace.continuous_mk p ℓ)).cast
            (Set.mem_singleton_iff.1 e.2).symm (Set.mem_singleton_iff.1 e'.2).symm) g) =
      LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e g := by
  have he : LensSpace.mk p ℓ e.1 = x := Set.mem_singleton_iff.1 e.2
  have he' : LensSpace.mk p ℓ e'.1 = x' := Set.mem_singleton_iff.1 e'.2
  set α : Path x x' := (σ.map (LensSpace.continuous_mk p ℓ)).cast he.symm he'.symm
  set a : Multiplicative (ZMod p) := LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e g
  rw [LensSpace.fundamentalGroupMulEquiv_apply_eq_iff]
  have hcov := LensSpace.isCoveringMap_mk p ℓ
  have hstep1 : hcov.monodromy (Path.Homotopic.Quotient.mk α).symm e' = e := by
    have hsymm : (Path.Homotopic.Quotient.mk α).symm = Path.Homotopic.Quotient.mk α.symm := rfl
    rw [hsymm]
    refine Subtype.ext ?_
    have hm := hcov.monodromy_eq_apply_one (γ := α.symm) (e := e') (Γ := σ.symm.toContinuousMap)
      (by funext t; rfl) (by simp)
    simpa using hm
  have hstep2 :
      (hcov.monodromy g.asHom e : EuclideanSpace ℂ (Fin 2)) =
        lensRotation p ℓ a (e : EuclideanSpace ℂ (Fin 2)) :=
    ((LensSpace.fundamentalGroupMulEquiv_apply_eq_iff p ℓ le_rfl e g a).1 rfl).symm
  let e_rot : LensSpace.mk p ℓ ⁻¹' {x} :=
    ⟨lensRotation p ℓ a • e.1, by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, LensSpace.mk_lensRotation_smul]
      exact he⟩
  have hstep2' : hcov.monodromy g.asHom e = e_rot := by
    refine Subtype.ext (Subtype.ext ?_)
    simpa [e_rot, LinearIsometryEquiv.coe_smul_unitSphere] using hstep2
  let Γ₃ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t ↦ lensRotation p ℓ a • σ t, (continuous_const_smul _).comp σ.continuous⟩
  have hstep3 :
      (hcov.monodromy (Path.Homotopic.Quotient.mk α) e_rot : EuclideanSpace ℂ (Fin 2)) =
        lensRotation p ℓ a (e' : EuclideanSpace ℂ (Fin 2)) := by
    have hm := hcov.monodromy_eq_apply_one (γ := α) (e := e_rot) (Γ := Γ₃)
      (by
        funext t
        change LensSpace.mk p ℓ (lensRotation p ℓ a • σ t) = LensSpace.mk p ℓ (σ t)
        exact LensSpace.mk_lensRotation_smul p ℓ a (σ t))
      (by simp [Γ₃, e_rot])
    simpa [Γ₃, LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hm
  have hαg :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath α g).asHom =
        (Path.Homotopic.Quotient.mk α).symm.trans
          (g.asHom.trans (Path.Homotopic.Quotient.mk α)) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  rw [hαg, hcov.monodromy_trans_apply, hstep1, hcov.monodromy_trans_apply, hstep2', hstep3]

/-- **Basepoint and lift independence**: the `ZMod p` presentation
`lensSpaceFirstHomologyAddEquivOfLift p ℓ e` of `H₁(LensSpace p ℓ; ℤ)` does not depend on the
choice of basepoint `x` or sphere lift `e : mk p ℓ ⁻¹' {x}`. -/
theorem lensSpaceFirstHomologyAddEquivOfLift_eq (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {x x' : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x}) (e' : LensSpace.mk p ℓ ⁻¹' {x'}) :
    lensSpaceFirstHomologyAddEquivOfLift p ℓ e = lensSpaceFirstHomologyAddEquivOfLift p ℓ e' := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace_complex (k := 1) le_rfl
  let σ : Path e.1 e'.1 := PathConnectedSpace.somePath e.1 e'.1
  let α : Path x x' :=
    (σ.map (LensSpace.continuous_mk p ℓ)).cast
      (Set.mem_singleton_iff.1 e.2).symm (Set.mem_singleton_iff.1 e'.2).symm
  ext z
  obtain ⟨a, rfl⟩ :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (LensSpace p ℓ)) x).surjective z
  obtain ⟨b, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨g, rfl⟩ : ∃ g : FundamentalGroup (LensSpace p ℓ) x, Group.Abelianization.of g = b :=
    Quot.inductionOn b fun g ↦ ⟨g, (Group.Abelianization.mk_eq_of g).symm⟩
  rw [lensSpaceFirstHomologyAddEquivOfLift_hurewicz p ℓ e g,
    ← HurewiczOne.hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
      (X := TopCat.of (LensSpace p ℓ)) α g,
    lensSpaceFirstHomologyAddEquivOfLift_hurewicz p ℓ e',
    fundamentalGroupMulEquiv_basepointChange p ℓ e e' σ g]

/-- **Canonical `ℤ/pℤ` first-homology presentation of `L(p; ℓ₀, ℓ₁)`** as an additive equivalence
`H₁(L(p; ℓ₀, ℓ₁); ℤ) ≃+ ZMod p`, defined at the canonical basepoint `(0, 1)` and independent of
basepoint and lift (`lensSpaceFirstHomologyAddEquiv_eq_ofLift`). -/
def lensSpaceFirstHomologyAddEquiv (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 ≃+ ZMod p :=
  lensSpaceFirstHomologyAddEquivOfLift p ℓ ⟨sphereBasepoint, rfl⟩

/-- Definitional formula for `lensSpaceFirstHomologyAddEquiv`. -/
theorem lensSpaceFirstHomologyAddEquiv_def (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    lensSpaceFirstHomologyAddEquiv p ℓ =
      lensSpaceFirstHomologyAddEquivOfLift p ℓ ⟨sphereBasepoint, rfl⟩ := by rfl

/-- `lensSpaceFirstHomologyAddEquiv` agrees with `lensSpaceFirstHomologyAddEquivOfLift` for every
basepoint `x` and lift `e`. -/
theorem lensSpaceFirstHomologyAddEquiv_eq_ofLift (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {x : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x}) :
    lensSpaceFirstHomologyAddEquiv p ℓ = lensSpaceFirstHomologyAddEquivOfLift p ℓ e :=
  lensSpaceFirstHomologyAddEquivOfLift_eq p ℓ ⟨sphereBasepoint, rfl⟩ e

/-- Evaluation of `lensSpaceFirstHomologyAddEquiv` on the homology class of any loop `γ` at any
basepoint `x` with lift `e`. -/
theorem lensSpaceFirstHomologyAddEquiv_loopClass (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    {x : LensSpace p ℓ} (e : LensSpace.mk p ℓ ⁻¹' {x}) (γ : Path x x) :
    lensSpaceFirstHomologyAddEquiv p ℓ
        (HurewiczOne.H₁AddEquivHomology (TopCat.of (LensSpace p ℓ))
          (HurewiczOne.loopClass (X := TopCat.of (LensSpace p ℓ)) γ)) =
      (LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  rw [lensSpaceFirstHomologyAddEquiv_eq_ofLift p ℓ e]
  exact lensSpaceFirstHomologyAddEquivOfLift_loopClass p ℓ e γ

/-- **Canonical `ℤ`-linear presentation** of the singular first homology of `L(p; ℓ₀, ℓ₁)` as
`ZMod p`. -/
def lensSpaceFirstHomologyLinearEquiv (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 ≃ₗ[ℤ] ZMod p :=
  (lensSpaceFirstHomologyAddEquiv p ℓ).toIntLinearEquiv

/-- Definitional formula for `lensSpaceFirstHomologyLinearEquiv`. -/
theorem lensSpaceFirstHomologyLinearEquiv_def (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    lensSpaceFirstHomologyLinearEquiv p ℓ =
      (lensSpaceFirstHomologyAddEquiv p ℓ).toIntLinearEquiv := by rfl

/-- Evaluation of `lensSpaceFirstHomologyLinearEquiv` agrees with `lensSpaceFirstHomologyAddEquiv`.
-/
@[simp]
theorem lensSpaceFirstHomologyLinearEquiv_apply (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ)
    (z : ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) :
    lensSpaceFirstHomologyLinearEquiv p ℓ z = lensSpaceFirstHomologyAddEquiv p ℓ z := by rfl

/-- The cardinality of `H₁(L(p; ℓ₀, ℓ₁); ℤ)` equals `p`. -/
theorem card_lensSpace_firstHomology (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) = p := by
  rw [Nat.card_congr (lensSpaceFirstHomologyAddEquiv p ℓ).toEquiv, Nat.card_zmod]

/-- The core circle loop of `SolidTorus`, `t ↦ (0, exp (2π i t))`. -/
def solidTorusCoreLoop : Path ((0 : closedBall (0 : ℂ) 1), (1 : Circle)) (0, 1) where
  toFun t := (0, unitToCircle t)
  continuous_toFun := continuous_const.prodMk unitToCircle.continuous
  source' := by simp [unitToCircle_zero]
  target' := by simp [unitToCircle_one]

/-- Evaluation of `solidTorusCoreLoop`. -/
@[simp]
theorem solidTorusCoreLoop_apply (t : unitInterval) :
    solidTorusCoreLoop t = (0, unitToCircle t) := by rfl

/-- The core loop of the left solid torus `leftEmbedding he` in `LensSpace p ℓ`. -/
def leftCoreLoop {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e : ℤ}
    (he : (e : ZMod p) * ℓ 1 = ℓ 0) :
    Path (LensSpace.leftEmbedding he (0, 1)) (LensSpace.leftEmbedding he (0, 1)) :=
  solidTorusCoreLoop.map (LensSpace.leftEmbedding he).continuous

/-- Evaluation of `leftCoreLoop`. -/
@[simp]
theorem leftCoreLoop_apply {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e : ℤ}
    (he : (e : ZMod p) * ℓ 1 = ℓ 0) (t : unitInterval) :
    leftCoreLoop he t = LensSpace.leftEmbedding he (0, unitToCircle t) := by rfl

/-- The core loop of the right solid torus `rightEmbedding he'` in `LensSpace p ℓ`. -/
def rightCoreLoop {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e' : ℤ}
    (he' : (e' : ZMod p) * ℓ 0 = ℓ 1) :
    Path (LensSpace.rightEmbedding he' (0, 1)) (LensSpace.rightEmbedding he' (0, 1)) :=
  solidTorusCoreLoop.map (LensSpace.rightEmbedding he').continuous

/-- Evaluation of `rightCoreLoop`. -/
@[simp]
theorem rightCoreLoop_apply {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e' : ℤ}
    (he' : (e' : ZMod p) * ℓ 0 = ℓ 1) (t : unitInterval) :
    rightCoreLoop he' t = LensSpace.rightEmbedding he' (0, unitToCircle t) := by rfl

/-- Helper identity `Circle.exp (2 * π * t / p) ^ p = unitToCircle t` for `p ≠ 0`. -/
private theorem circle_exp_div_pow (p : ℕ) [NeZero p] (t : unitInterval) :
    Circle.exp (2 * Real.pi * (t : ℝ) / p) ^ p = unitToCircle t := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [unitToCircle_apply, ← Circle.exp_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

/-- Helper identity `Circle.exp (2 * π / p) = ZMod.toCircle (1 : ZMod p)`. -/
private theorem circle_exp_two_pi_div_eq_toCircle_one (p : ℕ) [NeZero p] :
    Circle.exp (2 * Real.pi / p) = ZMod.toCircle (1 : ZMod p) := by
  apply Subtype.ext
  have h := ZMod.toCircle_natCast (N := p) 1
  simp only [Nat.cast_one] at h
  rw [h, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- **Core circle homology class of the left solid torus**: under
`lensSpaceFirstHomologyAddEquiv p ℓ`, the core circle of `leftEmbedding he` represents
`((ℓ 1)⁻¹ : (ZMod p)ˣ)` in `ZMod p`. -/
theorem leftCoreLoop_homologyClass {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e : ℤ}
    (he : (e : ZMod p) * ℓ 1 = ℓ 0) :
    lensSpaceFirstHomologyAddEquiv p ℓ
        (HurewiczOne.H₁AddEquivHomology (TopCat.of (LensSpace p ℓ))
          (HurewiczOne.loopClass (X := TopCat.of (LensSpace p ℓ)) (leftCoreLoop he))) =
      ((ℓ 1)⁻¹ : (ZMod p)ˣ) := by
  let eL : LensSpace.mk p ℓ ⁻¹' {LensSpace.leftEmbedding he (0, 1)} :=
    ⟨sphereBasepoint, (leftEmbedding_zero_one he).symm⟩
  rw [lensSpaceFirstHomologyAddEquiv_loopClass p ℓ eL (leftCoreLoop he)]
  suffices h :
      LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl eL
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (leftCoreLoop he))) =
        Multiplicative.ofAdd (((ℓ 1)⁻¹ : (ZMod p)ˣ) : ZMod p) by
    rw [h, toAdd_ofAdd]
  rw [LensSpace.fundamentalGroupMulEquiv_apply_eq_iff]
  let Γ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t ↦ LensSpace.leftCover e (0, Circle.exp (2 * Real.pi * (t : ℝ) / p)), by fun_prop⟩
  have hlift : LensSpace.mk p ℓ ∘ Γ = leftCoreLoop he := by
    funext t
    change LensSpace.mk p ℓ (LensSpace.leftCover e (0, Circle.exp (2 * Real.pi * (t : ℝ) / p))) =
      LensSpace.leftEmbedding he (0, unitToCircle t)
    rw [← circle_exp_div_pow p t, LensSpace.leftEmbedding_apply]
  have h0 : Γ 0 = eL.1 := by
    change LensSpace.leftCover e (0, Circle.exp (2 * Real.pi * (0 : ℝ) / p)) = sphereBasepoint
    simp [Circle.exp_zero, leftCover_zero_one]
  have hmono := (LensSpace.isCoveringMap_mk p ℓ).monodromy_eq_apply_one hlift h0
  have hval :
      ((LensSpace.isCoveringMap_mk p ℓ).monodromy
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (leftCoreLoop he))).asHom eL :
        EuclideanSpace ℂ (Fin 2)) = (Γ 1 : EuclideanSpace ℂ (Fin 2)) :=
    congrArg Subtype.val hmono
  rw [hval]
  ext k
  fin_cases k
  · simp [Γ, eL, LensSpace.coe_leftCover_apply_zero]
  · simp [Γ, eL, LensSpace.coe_leftCover_apply_one, circle_exp_two_pi_div_eq_toCircle_one]

/-- **Core circle homology class of the right solid torus**: under
`lensSpaceFirstHomologyAddEquiv p ℓ`, the core circle of `rightEmbedding he'` represents
`((ℓ 0)⁻¹ : (ZMod p)ˣ)` in `ZMod p`. -/
theorem rightCoreLoop_homologyClass {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {e' : ℤ}
    (he' : (e' : ZMod p) * ℓ 0 = ℓ 1) :
    lensSpaceFirstHomologyAddEquiv p ℓ
        (HurewiczOne.H₁AddEquivHomology (TopCat.of (LensSpace p ℓ))
          (HurewiczOne.loopClass (X := TopCat.of (LensSpace p ℓ)) (rightCoreLoop he'))) =
      ((ℓ 0)⁻¹ : (ZMod p)ˣ) := by
  let eR : LensSpace.mk p ℓ ⁻¹' {LensSpace.rightEmbedding he' (0, 1)} :=
    ⟨sphereRightBasepoint, (rightEmbedding_zero_one he').symm⟩
  rw [lensSpaceFirstHomologyAddEquiv_loopClass p ℓ eR (rightCoreLoop he')]
  suffices h :
      LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl eR
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (rightCoreLoop he'))) =
        Multiplicative.ofAdd (((ℓ 0)⁻¹ : (ZMod p)ˣ) : ZMod p) by
    rw [h, toAdd_ofAdd]
  rw [LensSpace.fundamentalGroupMulEquiv_apply_eq_iff]
  let Γ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t ↦ LensSpace.rightCover e' (0, Circle.exp (2 * Real.pi * (t : ℝ) / p)), by fun_prop⟩
  have hlift : LensSpace.mk p ℓ ∘ Γ = rightCoreLoop he' := by
    funext t
    change LensSpace.mk p ℓ (LensSpace.rightCover e' (0, Circle.exp (2 * Real.pi * (t : ℝ) / p))) =
      LensSpace.rightEmbedding he' (0, unitToCircle t)
    rw [← circle_exp_div_pow p t, LensSpace.rightEmbedding_apply]
  have h0 : Γ 0 = eR.1 := by
    change LensSpace.rightCover e' (0, Circle.exp (2 * Real.pi * (0 : ℝ) / p)) =
      sphereRightBasepoint
    simp [Circle.exp_zero, rightCover_zero_one]
  have hmono := (LensSpace.isCoveringMap_mk p ℓ).monodromy_eq_apply_one hlift h0
  have hval :
      ((LensSpace.isCoveringMap_mk p ℓ).monodromy
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (rightCoreLoop he'))).asHom eR :
        EuclideanSpace ℂ (Fin 2)) = (Γ 1 : EuclideanSpace ℂ (Fin 2)) :=
    congrArg Subtype.val hmono
  rw [hval]
  ext k
  fin_cases k
  · simp [Γ, eR, LensSpace.coe_rightCover_apply_zero, circle_exp_two_pi_div_eq_toCircle_one]
  · simp [Γ, eR, LensSpace.coe_rightCover_apply_one]

/-- **Canonical bridge equivalence between Heegaard-diagram curve homology and singular first
homology of a lens space**: the additive equivalence
`(HeegaardRegionSystem.lensSpace p q r).CurveHomology ≃+ H₁(LensSpace p ℓ; ℤ)` intertwining
`lensSpaceCurveHomologyEquiv` and `lensSpaceFirstHomologyAddEquiv`. -/
def lensCurveHomologyFirstHomologyEquiv (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ) :
    (HeegaardRegionSystem.lensSpace p q r).CurveHomology ≃+
      ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 :=
  (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r).trans
    (lensSpaceFirstHomologyAddEquiv p ℓ).symm

/-- Definitional formula for `lensCurveHomologyFirstHomologyEquiv`. -/
theorem lensCurveHomologyFirstHomologyEquiv_def (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ) :
    lensCurveHomologyFirstHomologyEquiv p q r ℓ =
      (HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r).trans
        (lensSpaceFirstHomologyAddEquiv p ℓ).symm := by rfl

/-- Intertwining property of `lensCurveHomologyFirstHomologyEquiv` with
`lensSpaceFirstHomologyAddEquiv` and `lensSpaceCurveHomologyEquiv`. -/
@[simp]
theorem lensSpaceFirstHomologyAddEquiv_lensCurveHomologyFirstHomologyEquiv
    (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ)
    (c : (HeegaardRegionSystem.lensSpace p q r).CurveHomology) :
    lensSpaceFirstHomologyAddEquiv p ℓ (lensCurveHomologyFirstHomologyEquiv p q r ℓ c) =
      HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r c := by
  simp [lensCurveHomologyFirstHomologyEquiv]

/-- Inverse intertwining property of `lensCurveHomologyFirstHomologyEquiv`. -/
@[simp]
theorem lensSpaceCurveHomologyEquiv_lensCurveHomologyFirstHomologyEquiv_symm
    (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ)
    (z : ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1) :
    HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r
        ((lensCurveHomologyFirstHomologyEquiv p q r ℓ).symm z) =
      lensSpaceFirstHomologyAddEquiv p ℓ z := by
  simp [lensCurveHomologyFirstHomologyEquiv]

/-- Evaluation of `lensCurveHomologyFirstHomologyEquiv` on the difference class `ε(x_a, x_b)` of
two lens-space diagram generators. -/
@[simp]
theorem lensCurveHomologyFirstHomologyEquiv_apply_epsilon (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ) (a b : ZMod p) :
    lensCurveHomologyFirstHomologyEquiv p q r ℓ
        ((HeegaardRegionSystem.lensSpace p q r).epsilon
          (HeegaardRegionSystem.lensSpaceGenerator p q r a)
          (HeegaardRegionSystem.lensSpaceGenerator p q r b)) =
      (lensSpaceFirstHomologyAddEquiv p ℓ).symm (b - a) := by
  rw [lensCurveHomologyFirstHomologyEquiv_def, AddEquiv.trans_apply,
    HeegaardRegionSystem.lensSpaceCurveHomologyEquiv_epsilon]
  simp

/-- The additive order of the image of `ε(x_a, x_{a+1})` in `H₁(L(p; ℓ₀, ℓ₁); ℤ)` equals `p`. -/
theorem addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ
    (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ) (a : ZMod p) :
    addOrderOf
        (lensCurveHomologyFirstHomologyEquiv p q r ℓ
          ((HeegaardRegionSystem.lensSpace p q r).epsilon
            (HeegaardRegionSystem.lensSpaceGenerator p q r a)
            (HeegaardRegionSystem.lensSpaceGenerator p q r (a + 1)))) =
      p := by
  rw [AddEquiv.addOrderOf_eq, HeegaardRegionSystem.addOrderOf_epsilon_lensSpace]

/-- **Canonical bridge between Heegaard-diagram curve homology and singular first homology of a
lens space**: `lensCurveHomologyFirstHomologyEquiv` intertwines `lensSpaceCurveHomologyEquiv` and
`lensSpaceFirstHomologyAddEquiv`, sends `ε(x_a, x_b)` to `(b - a)`, and sends consecutive
differences `ε(x_a, x_{a+1})` to elements of exact additive order `p`. -/
theorem lensCurveHomology_firstHomology_zmodP (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (ℓ : Fin 2 → (ZMod p)ˣ) :
    (∀ c : (HeegaardRegionSystem.lensSpace p q r).CurveHomology,
      lensSpaceFirstHomologyAddEquiv p ℓ (lensCurveHomologyFirstHomologyEquiv p q r ℓ c) =
        HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r c) ∧
    (∀ z : ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1,
      HeegaardRegionSystem.lensSpaceCurveHomologyEquiv p q r
          ((lensCurveHomologyFirstHomologyEquiv p q r ℓ).symm z) =
        lensSpaceFirstHomologyAddEquiv p ℓ z) ∧
    (∀ a b : ZMod p,
      lensCurveHomologyFirstHomologyEquiv p q r ℓ
          ((HeegaardRegionSystem.lensSpace p q r).epsilon
            (HeegaardRegionSystem.lensSpaceGenerator p q r a)
            (HeegaardRegionSystem.lensSpaceGenerator p q r b)) =
        (lensSpaceFirstHomologyAddEquiv p ℓ).symm (b - a)) ∧
    (∀ a : ZMod p,
      addOrderOf
          (lensCurveHomologyFirstHomologyEquiv p q r ℓ
            ((HeegaardRegionSystem.lensSpace p q r).epsilon
              (HeegaardRegionSystem.lensSpaceGenerator p q r a)
              (HeegaardRegionSystem.lensSpaceGenerator p q r (a + 1)))) =
        p) :=
  ⟨lensSpaceFirstHomologyAddEquiv_lensCurveHomologyFirstHomologyEquiv p q r ℓ,
    lensSpaceCurveHomologyEquiv_lensCurveHomologyFirstHomologyEquiv_symm p q r ℓ,
    lensCurveHomologyFirstHomologyEquiv_apply_epsilon p q r ℓ,
    addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ p q r ℓ⟩

/-! ### 4. Concrete Positive and Trivial Non-Degeneracy Witnesses -/

/-- Non-degenerate witness for `p = 3` (`L(3, 2)`): the bridged consecutive-generator class has
exact additive order `3` and is nonzero in `H₁(L(3; 1, 2); ℤ)`. -/
theorem lensCurveHomology_firstHomology_zmodP_witness_three :
    let q : (ZMod 3)ˣ := Units.mkOfMulEqOne (2 : ZMod 3) 2 (by decide)
    let ℓ : Fin 2 → (ZMod 3)ˣ := ![1, q]
    let z :=
      lensCurveHomologyFirstHomologyEquiv 3 q 0 ℓ
        ((HeegaardRegionSystem.lensSpace 3 q 0).epsilon
          (HeegaardRegionSystem.lensSpaceGenerator 3 q 0 0)
          (HeegaardRegionSystem.lensSpaceGenerator 3 q 0 1))
    addOrderOf z = 3 ∧ z ≠ 0 ∧ lensSpaceFirstHomologyAddEquiv 3 ℓ z = 1 := by
  intro q ℓ z
  have hord : addOrderOf z = 3 :=
    addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ 3 q 0 ℓ 0
  have heval : lensSpaceFirstHomologyAddEquiv 3 ℓ z = 1 := by
    simp [z]
  have hne : z ≠ 0 := by
    intro hz
    have h0 : (1 : ZMod 3) = 0 := by
      rw [← heval, hz, map_zero]
    exact one_ne_zero h0
  exact ⟨hord, hne, heval⟩

/-- Non-degenerate witness for `p = 2` (`ℝP³ ≃ L(2; 1, 1)`): the bridged consecutive-generator class
has exact additive order `2`, is nonzero, and satisfies `2 • z = 0`. -/
theorem lensCurveHomology_firstHomology_zmodP_witness_two :
    let ℓ : Fin 2 → (ZMod 2)ˣ := ![1, 1]
    let z :=
      lensCurveHomologyFirstHomologyEquiv 2 1 0 ℓ
        ((HeegaardRegionSystem.lensSpace 2 1 0).epsilon
          (HeegaardRegionSystem.lensSpaceGenerator 2 1 0 0)
          (HeegaardRegionSystem.lensSpaceGenerator 2 1 0 1))
    addOrderOf z = 2 ∧ z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  intro ℓ z
  have hord : addOrderOf z = 2 :=
    addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ 2 1 0 ℓ 0
  have heval : lensSpaceFirstHomologyAddEquiv 2 ℓ z = 1 := by
    simp [z]
  have hne : z ≠ 0 := by
    intro hz
    have h0 : (1 : ZMod 2) = 0 := by
      rw [← heval, hz, map_zero]
    exact one_ne_zero h0
  have htwo : (2 : ℕ) • z = 0 := by
    have h0 := addOrderOf_nsmul_eq_zero z
    rwa [hord] at h0
  exact ⟨hord, hne, htwo⟩

/-- Trivial witness for `p = 1` (`S³ ≃ L(1; 1, 1)`): the bridged class vanishes, has additive order
`1`, and `H₁(L(1; 1, 1); ℤ)` is a subsingleton. -/
theorem lensCurveHomology_firstHomology_zmodP_witness_one :
    let ℓ : Fin 2 → (ZMod 1)ˣ := ![1, 1]
    let z :=
      lensCurveHomologyFirstHomologyEquiv 1 1 0 ℓ
        ((HeegaardRegionSystem.lensSpace 1 1 0).epsilon
          (HeegaardRegionSystem.lensSpaceGenerator 1 1 0 0)
          (HeegaardRegionSystem.lensSpaceGenerator 1 1 0 1))
    addOrderOf z = 1 ∧ z = 0 ∧
      Subsingleton (((singularChains ℤ).obj (TopCat.of (LensSpace 1 ℓ))).homology 1) := by
  intro ℓ z
  have hsub : Subsingleton (((singularChains ℤ).obj (TopCat.of (LensSpace 1 ℓ))).homology 1) :=
    (lensSpaceFirstHomologyAddEquiv 1 ℓ).toEquiv.subsingleton
  have hord : addOrderOf z = 1 :=
    addOrderOf_lensCurveHomologyFirstHomologyEquiv_epsilon_succ 1 1 0 ℓ 0
  exact ⟨hord, Subsingleton.elim z 0, hsub⟩

end FirstHomologyAndCurveBridge

end LowDimTopology.LensHeegaardSplittingInterop
