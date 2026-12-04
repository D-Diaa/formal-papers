/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DiscreteDifferential.DeRhamHodgeCochainInterop.ChainHodgePairing
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import TauCeti.Geometry.Convex.ConvexSpace.Cube

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Cube-to-Simplex Parameterizations, Affine Smooth Simplices, and Chain Integrals

Interoperability bridge linking `Convexity.StdSimplex.ofCube` and `Cube.boundary`
(`TauCeti.Geometry.Convex.ConvexSpace.Cube`, `TauCeti.Topology.Homotopy.Cube.Basic`) with
`TauCeti.fullSimplex` (`TauCeti.Geometry.Convex.FullSimplex`), smooth singular affine simplices and
chains (`TauCeti.Geometry.Manifold.SmoothSingular.{Basic,Integral,Chains}`), and the
2-dimensional Euclidean Hodge--de Rham pairing
(`PaperLib.Geometry.DiscreteDifferential.DeRhamHodgeCochainInterop.ChainHodgePairing`).
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.cubeToFullSimplex`: continuous surjection
  `(Fin n → unitInterval) → fullSimplex n` factoring through `Convexity.StdSimplex.ofCube`.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.barycentricLinearMap`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.barycentricAffineMap`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.affineSmoothSimplex`: affine smooth `p`-simplices in
  any normed real vector space `E : Type u` determined by `p + 1` vertices.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.unitSquareLowerSimplex`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.unitSquareUpperSimplex`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.unitCubeTwoChain`: triangulation of the unit square
  `[0, 1]²` into two oriented affine `2`-simplices.

## Main results

* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.cubeToFullSimplex_mem_interior_iff`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.stdSimplex_ofCube_boundaryWeights_iff`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.injOn_cubeToFullSimplex`: interior characterization,
  boundary-weight equivalence, and off-boundary injectivity for `cubeToFullSimplex`.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.δ_affineSmoothSimplex`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.smoothSingularSubcomplexMap_app_affineSmoothSimplex`:
  commutation of affine smooth simplices with simplicial face operators `δ` and continuous affine
  pushforwards.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.chainIntegral_linearComb_ofCube_simp`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.integral_affineSmoothSimplex_one`: explicit
  evaluation of `TauCeti.chainIntegral` on `ofCube`-weighted linear combinations and affine
  `p`-simplices.
* `PaperLib.Geometry.DeRhamSimplexHodgeInterop.volume_real_fullSimplex_two`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.integral_affineSmoothSimplex_euclideanTwo_areaForm`,
  `PaperLib.Geometry.DeRhamSimplexHodgeInterop.unitSquare_diagonal_face_eq`: exact area of
  `fullSimplex 2`, determinant formula for affine `2`-simplex area integrals, and diagonal face
  cancellation on `[0, 1]²`.

## References

* Michael Spivak, *Calculus on Manifolds*, CRC Press, 2018, doi:10.1201/9780429501906.
* Raoul Bott and Loring W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics, vol. 82, Springer, 1982, doi:10.1007/978-1-4757-3951-0.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.
-/

public section

noncomputable section

open CategoryTheory Convexity ExteriorCalculus MeasureTheory TauCeti
open scoped ContDiff EuclideanSpace Manifold Simplicial

namespace PaperLib.Geometry.DeRhamSimplexHodgeInterop

universe u v

section CubeParameterization

/-- Canonical continuous surjection from the unit `n`-cube `Fin n → unitInterval` onto
`TauCeti.fullSimplex n`, transporting `Convexity.StdSimplex.ofCube n` through
`TauCeti.fullSimplexEquivStdSimplex n`. -/
def cubeToFullSimplex (n : ℕ) (t : Fin n → unitInterval) : fullSimplex n :=
  (fullSimplexEquivStdSimplex n).symm (Convexity.StdSimplex.ofCube n t)

/-- Definitional unfolding of `cubeToFullSimplex`. -/
theorem cubeToFullSimplex_def (n : ℕ) (t : Fin n → unitInterval) :
    cubeToFullSimplex n t =
      (fullSimplexEquivStdSimplex n).symm (Convexity.StdSimplex.ofCube n t) := by
  rfl

@[simp]
theorem fullSimplexEquivStdSimplex_cubeToFullSimplex (n : ℕ) (t : Fin n → unitInterval) :
    fullSimplexEquivStdSimplex n (cubeToFullSimplex n t) = Convexity.StdSimplex.ofCube n t := by
  simp [cubeToFullSimplex]

/-- Coordinate formula for `cubeToFullSimplex` in terms of `Convexity.StdSimplex.ofCube` weights. -/
theorem cubeToFullSimplex_apply_coord {n : ℕ} (t : Fin n → unitInterval) (i : Fin n) :
    (cubeToFullSimplex n t).1 i = (Convexity.StdSimplex.ofCube n t).weights i.succ := by
  exact fullSimplexEquivStdSimplex_symm_apply (Convexity.StdSimplex.ofCube n t) i

/-- In dimension `0`, `cubeToFullSimplex 0 t` vanishes identically. -/
theorem cubeToFullSimplex_zero_apply (t : Fin 0 → unitInterval) :
    (cubeToFullSimplex 0 t).1 = 0 := by
  ext i
  exact i.elim0

@[simp]
theorem cubeToFullSimplex_one_apply (t : Fin 1 → unitInterval) :
    (cubeToFullSimplex 1 t).1 0 = (t 0 : ℝ) := by
  rw [cubeToFullSimplex_apply_coord]
  exact Convexity.StdSimplex.ofCube_one_weights_one t

/-- Explicit coordinates of `cubeToFullSimplex 2 t` on `[0, 1]²`. -/
theorem cubeToFullSimplex_two_apply (t : Fin 2 → unitInterval) :
    (cubeToFullSimplex 2 t).1 0 = (t 0 : ℝ) * (1 - (t 1 : ℝ)) ∧
      (cubeToFullSimplex 2 t).1 1 = (t 0 : ℝ) * (t 1 : ℝ) := by
  constructor
  · rw [cubeToFullSimplex_apply_coord, ← Fin.succ_zero_eq_one',
      Convexity.StdSimplex.ofCube_weights_succ, Convexity.StdSimplex.ofCube_weights_zero]
    rfl
  · rw [cubeToFullSimplex_apply_coord,
      Convexity.StdSimplex.ofCube_weights_succ, Convexity.StdSimplex.ofCube_one_weights_one]
    rfl

/-- `cubeToFullSimplex n` is continuous for every `n`. -/
@[fun_prop]
theorem continuous_cubeToFullSimplex (n : ℕ) : Continuous (cubeToFullSimplex n) :=
  (fullSimplexEquivStdSimplex n).symm.continuous.comp (Convexity.StdSimplex.continuous_ofCube n)

/-- `cubeToFullSimplex n` surjects onto `TauCeti.fullSimplex n`. -/
theorem surjective_cubeToFullSimplex (n : ℕ) : Function.Surjective (cubeToFullSimplex n) :=
  (fullSimplexEquivStdSimplex n).symm.surjective.comp (Convexity.StdSimplex.surjective_ofCube n)

/-- `cubeToFullSimplex n` is injective away from the cube boundary `Cube.boundary (Fin n)`. -/
theorem injOn_cubeToFullSimplex (n : ℕ) :
    Set.InjOn (cubeToFullSimplex n) (Cube.boundary (Fin n))ᶜ := by
  intro t₁ ht₁ t₂ ht₂ h
  apply Convexity.StdSimplex.injOn_ofCube n ht₁ ht₂
  exact (fullSimplexEquivStdSimplex n).symm.injective h

/-- A cube point `t : Fin n → unitInterval` lies in `Cube.boundary (Fin n)` if and only if at
least one barycentric weight of `Convexity.StdSimplex.ofCube n t` vanishes. -/
theorem stdSimplex_ofCube_boundaryWeights_iff {n : ℕ} (t : Fin n → unitInterval) :
    t ∈ Cube.boundary (Fin n) ↔
      ∃ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n t).weights k = 0 :=
  (Convexity.StdSimplex.exists_weights_ofCube_eq_zero_iff).symm

/-- Equivalently, `t ∈ Cube.boundary (Fin n)` if and only if `ofCube n t` lies in the image of a
codimension-`1` face map `Convexity.StdSimplex.map k.succAbove`. -/
theorem stdSimplex_ofCube_mem_faceRange_iff {n : ℕ} (t : Fin n → unitInterval) :
    t ∈ Cube.boundary (Fin n) ↔
      ∃ k : Fin (n + 1),
        Convexity.StdSimplex.ofCube n t ∈
          Set.range (Convexity.StdSimplex.map (R := ℝ) k.succAbove) := by
  simp only [stdSimplex_ofCube_boundaryWeights_iff,
    Convexity.StdSimplex.mem_range_map_succAbove_iff]

/-- Membership of `cubeToFullSimplex (n + 1) t` in the `k`-th face range is equivalent to
vanishing of the `k`-th barycentric weight. -/
theorem cubeToFullSimplex_mem_faceRange_iff {n : ℕ} (t : Fin (n + 1) → unitInterval)
    (k : Fin (n + 2)) :
    cubeToFullSimplex (n + 1) t ∈ Set.range (simplexFace n k) ↔
      (Convexity.StdSimplex.ofCube (n + 1) t).weights k = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' := congrArg (fun w : StdSimplex ℝ (Fin (n + 2)) ↦ w.weights k)
      (congrArg (fullSimplexEquivStdSimplex (n + 1)) hx)
    rw [fullSimplexEquivStdSimplex_simplexFace_self,
      fullSimplexEquivStdSimplex_cubeToFullSimplex] at hx'
    exact hx'.symm
  · intro hk
    obtain ⟨w, hw⟩ := (Convexity.StdSimplex.mem_range_map_succAbove_iff k _).2 hk
    refine ⟨(fullSimplexEquivStdSimplex n).symm w, ?_⟩
    apply (fullSimplexEquivStdSimplex (n + 1)).injective
    rw [fullSimplexEquivStdSimplex_simplexFace, fullSimplexEquivStdSimplex_cubeToFullSimplex]
    simpa only [Homeomorph.apply_symm_apply] using hw

/-- `cubeToFullSimplex n t` lands in the topological interior of `fullSimplex n` if and only if
`t` avoids the cube boundary `Cube.boundary (Fin n)`. -/
theorem cubeToFullSimplex_mem_interior_iff {n : ℕ} (t : Fin n → unitInterval) :
    (cubeToFullSimplex n t).1 ∈ interior (fullSimplex n) ↔ t ∉ Cube.boundary (Fin n) := by
  cases n with
  | zero =>
    have hin : interior (fullSimplex 0) = Set.univ := by
      rw [fullSimplex_zero_eq_univ, interior_univ]
    rw [Cube.boundary_eq_empty, Set.mem_empty_iff_false, not_false_eq_true, iff_true, hin]
    trivial
  | succ m =>
    rw [TauCeti.mem_interior_fullSimplex_iff, stdSimplex_ofCube_boundaryWeights_iff, not_exists]
    have hmem := (cubeToFullSimplex (m + 1) t).2
    have hsum : ∑ i : Fin (m + 1), (cubeToFullSimplex (m + 1) t).1 i ≤ 1 :=
      (mem_fullSimplex_iff.1 hmem).2
    have hw0 : (Convexity.StdSimplex.ofCube (m + 1) t).weights 0 =
        1 - ∑ i : Fin (m + 1), (cubeToFullSimplex (m + 1) t).1 i := by
      have h := fullSimplexEquivStdSimplex_weights_zero (cubeToFullSimplex (m + 1) t)
      simpa only [fullSimplexEquivStdSimplex_cubeToFullSimplex] using h
    constructor
    · rintro ⟨hpos, hlt⟩ k
      cases k using Fin.cases with
      | zero =>
        rw [hw0]
        linarith
      | succ i =>
        rw [← cubeToFullSimplex_apply_coord t i]
        exact (hpos i).ne'
    · intro hne
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [cubeToFullSimplex_apply_coord t i]
        exact lt_of_le_of_ne ((Convexity.StdSimplex.ofCube (m + 1) t).nonneg i.succ)
          (Ne.symm (hne i.succ))
      · have h0ne : (Convexity.StdSimplex.ofCube (m + 1) t).weights 0 ≠ 0 := hne 0
        rw [hw0] at h0ne
        exact lt_of_le_of_ne hsum fun heq ↦ h0ne (by linarith)

/-- `Convexity.StdSimplex.splitLast` decomposition of `cubeToFullSimplex (n + 1) t`. -/
theorem splitLast_cubeToFullSimplex {n : ℕ} (t : Fin (n + 1) → unitInterval) :
    Convexity.StdSimplex.splitLast
      (fullSimplexEquivStdSimplex n (cubeToFullSimplex n (Fin.init t)))
      (fullSimplexEquivStdSimplex 1 (cubeToFullSimplex 1 fun _ ↦ t (Fin.last n))) =
        Convexity.StdSimplex.ofCube (n + 1) t := by
  simp [Convexity.StdSimplex.splitLast_ofCube_init]

end CubeParameterization

section AffineSimplices

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Continuous linear part `x ↦ ∑ i, x i • (v i.succ - v 0)` of the affine simplex spanned by
vertices `v : Fin (p + 1) → E`. -/
def barycentricLinearMap {p : ℕ} (v : Fin (p + 1) → E) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin p, x i • (v i.succ - v 0)
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

/-- Pointwise evaluation of `barycentricLinearMap`. -/
theorem barycentricLinearMap_apply {p : ℕ} (v : Fin (p + 1) → E)
    (x : EuclideanSpace ℝ (Fin p)) :
    barycentricLinearMap v x = ∑ i : Fin p, x i • (v i.succ - v 0) := by
  rfl

@[simp]
theorem barycentricLinearMap_single {p : ℕ} (v : Fin (p + 1) → E) (i : Fin p) (r : ℝ) :
    barycentricLinearMap v (EuclideanSpace.single i r) = r • (v i.succ - v 0) := by
  rw [barycentricLinearMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Continuous affine map sending `EuclideanSpace ℝ (Fin p)` onto the affine hull of vertices
`v : Fin (p + 1) → E`, sending `0 ↦ v 0` and `e_i ↦ v i.succ`. -/
def barycentricAffineMap {p : ℕ} (v : Fin (p + 1) → E) :
    EuclideanSpace ℝ (Fin p) →ᴬ[ℝ] E where
  toFun x := v 0 + barycentricLinearMap v x
  linear := (barycentricLinearMap v).toLinearMap
  map_vadd' x y := by
    simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]
    abel
  cont := by fun_prop

/-- Definitional unfolding of `barycentricAffineMap`. -/
theorem barycentricAffineMap_def {p : ℕ} (v : Fin (p + 1) → E) :
    ⇑(barycentricAffineMap v) = fun x ↦ v 0 + ∑ i : Fin p, x i • (v i.succ - v 0) := by
  rfl

/-- Pointwise evaluation of `barycentricAffineMap`. -/
theorem barycentricAffineMap_apply {p : ℕ} (v : Fin (p + 1) → E)
    (x : EuclideanSpace ℝ (Fin p)) :
    barycentricAffineMap v x = v 0 + ∑ i : Fin p, x i • (v i.succ - v 0) := by
  rfl

@[simp]
theorem barycentricAffineMap_contLinear {p : ℕ} (v : Fin (p + 1) → E) :
    (barycentricAffineMap v).contLinear = barycentricLinearMap v := by
  rfl

@[simp]
theorem barycentricAffineMap_zero {p : ℕ} (v : Fin (p + 1) → E) :
    barycentricAffineMap v 0 = v 0 := by
  simp [barycentricAffineMap_apply]

@[simp]
theorem barycentricAffineMap_single_one {p : ℕ} (v : Fin (p + 1) → E) (i : Fin p) :
    barycentricAffineMap v (EuclideanSpace.single i 1) = v i.succ := by
  simp [barycentricAffineMap_apply]

/-- Evaluation of `barycentricAffineMap` at a point corresponding to
`w : StdSimplex ℝ (Fin (p + 1))` equals the barycentric combination `∑ k, w.weights k • v k`. -/
theorem barycentricAffineMap_eq_sum_stdSimplex {p : ℕ} (v : Fin (p + 1) → E)
    (w : StdSimplex ℝ (Fin (p + 1))) :
    barycentricAffineMap v ((fullSimplexEquivStdSimplex p).symm w).1 =
      ∑ k : Fin (p + 1), w.weights k • v k := by
  rw [barycentricAffineMap_apply]
  have hsum : ∑ i : Fin p, ((fullSimplexEquivStdSimplex p).symm w).1 i • (v i.succ - v 0) =
      (∑ i : Fin p, w.weights i.succ • v i.succ) -
        (∑ i : Fin p, w.weights i.succ) • v 0 := by
    simp_rw [fullSimplexEquivStdSimplex_symm_apply, smul_sub, Finset.sum_sub_distrib,
      Finset.sum_smul]
  have h0 : w.weights 0 = 1 - ∑ i : Fin p, w.weights i.succ := by
    have htot : ∑ k : Fin (p + 1), w.weights k = 1 := by
      simpa only [Finsupp.sum_fintype, implies_true] using w.total
    rw [Fin.sum_univ_succ] at htot
    linarith
  rw [hsum, Fin.sum_univ_succ, h0, sub_smul, one_smul]
  abel

@[simp]
theorem barycentricAffineMap_cubeToFullSimplex {p : ℕ} (v : Fin (p + 1) → E)
    (t : Fin p → unitInterval) :
    barycentricAffineMap v (cubeToFullSimplex p t).1 =
      ∑ k : Fin (p + 1), (Convexity.StdSimplex.ofCube p t).weights k • v k :=
  barycentricAffineMap_eq_sum_stdSimplex v (Convexity.StdSimplex.ofCube p t)

/-- The Fréchet derivative of `barycentricAffineMap v` at every point equals
`barycentricLinearMap v`. -/
theorem barycentricAffineMap_fderiv {p : ℕ} (v : Fin (p + 1) → E)
    (x : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (barycentricAffineMap v) x = barycentricLinearMap v :=
  (barycentricAffineMap v).hasFDerivAt.fderiv

/-- On an affinely independent simplex `s : Affine.Simplex ℝ E p`, `barycentricAffineMap s.points`
agrees with `s.coordMap`. -/
theorem barycentricAffineMap_points_eq_coordMap {p : ℕ} (s : Affine.Simplex ℝ E p)
    (x : EuclideanSpace ℝ (Fin p)) :
    barycentricAffineMap s.points x = s.coordMap x := by
  rw [barycentricAffineMap_apply, Affine.Simplex.coordMap_apply]

/-- Smooth singular `p`-simplex in `E` given by the affine parameterization
`barycentricAffineMap v` on `fullSimplex p`. -/
def affineSmoothSimplex {p : ℕ} (v : Fin (p + 1) → E) : SmoothSimplex 𝓘(ℝ, E) E p :=
  SmoothSimplex.ofContMDiff (barycentricAffineMap v).contDiff.contMDiff

@[simp]
theorem toContinuousMap_affineSmoothSimplex_apply {p : ℕ} (v : Fin (p + 1) → E)
    (x : fullSimplex p) :
    (affineSmoothSimplex v).toContinuousMap x = barycentricAffineMap v x.1 :=
  SmoothSimplex.toContinuousMap_ofContMDiff_apply _ x

/-- Evaluation of `affineSmoothSimplex v` along the cube parameterization `cubeToFullSimplex p`. -/
theorem toContinuousMap_affineSmoothSimplex_cubeToFullSimplex {p : ℕ} (v : Fin (p + 1) → E)
    (t : Fin p → unitInterval) :
    (affineSmoothSimplex v).toContinuousMap (cubeToFullSimplex p t) =
      ∑ k : Fin (p + 1), (Convexity.StdSimplex.ofCube p t).weights k • v k := by
  rw [toContinuousMap_affineSmoothSimplex_apply, barycentricAffineMap_cubeToFullSimplex]

/-- Splitting the last cube coordinate inside `affineSmoothSimplex v` reduces to an `n`-cube
barycentric combination with linearly interpolated final vertex. -/
theorem toContinuousMap_affineSmoothSimplex_splitLast {n : ℕ} (v : Fin (n + 2) → E)
    (t : Fin (n + 1) → unitInterval) :
    (affineSmoothSimplex v).toContinuousMap (cubeToFullSimplex (n + 1) t) =
      ∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (Fin.init t)).weights k •
        (Fin.lastCases
          ((1 - (t (Fin.last n) : ℝ)) • v (Fin.natAdd n 0) +
            (t (Fin.last n) : ℝ) • v (Fin.natAdd n 1))
          (fun j : Fin n ↦ v (Fin.castAdd 2 j)) k) := by
  rw [toContinuousMap_affineSmoothSimplex_cubeToFullSimplex,
    ← Convexity.StdSimplex.splitLast_ofCube_init]
  let g : Fin (n + 1) → E := fun k ↦
    (Convexity.StdSimplex.ofCube n (Fin.init t)).weights k •
      (Fin.lastCases
        ((1 - (t (Fin.last n) : ℝ)) • v (Fin.natAdd n 0) +
          (t (Fin.last n) : ℝ) • v (Fin.natAdd n 1))
        (fun j : Fin n ↦ v (Fin.castAdd 2 j)) k)
  have hsplit := Fin.sum_univ_castSucc g
  let w := Convexity.StdSimplex.splitLast (Convexity.StdSimplex.ofCube n (Fin.init t))
    (Convexity.StdSimplex.ofCube 1 fun _ ↦ t (Fin.last n))
  have h1 : ∑ k : Fin (n + 2), w.weights k • v k =
      (∑ j : Fin n,
        (Convexity.StdSimplex.ofCube n (Fin.init t)).weights j.castSucc •
          v (Fin.castAdd 2 j)) +
        ((Convexity.StdSimplex.ofCube n (Fin.init t)).weights (Fin.last n) *
          (1 - (t (Fin.last n) : ℝ))) • v (Fin.natAdd n 0) +
        ((Convexity.StdSimplex.ofCube n (Fin.init t)).weights (Fin.last n) *
          (t (Fin.last n) : ℝ)) • v (Fin.natAdd n 1) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hc : ∀ j : Fin n, w.weights j.castSucc.castSucc =
        (Convexity.StdSimplex.ofCube n (Fin.init t)).weights j.castSucc := fun j ↦
      Convexity.StdSimplex.splitLast_weights_castAdd _ _ j
    have hn0 : w.weights (Fin.last n).castSucc =
        (Convexity.StdSimplex.ofCube n (Fin.init t)).weights (Fin.last n) *
          (1 - (t (Fin.last n) : ℝ)) := by
      have h := Convexity.StdSimplex.splitLast_weights_natAdd
        (Convexity.StdSimplex.ofCube n (Fin.init t))
        (Convexity.StdSimplex.ofCube 1 fun _ ↦ t (Fin.last n)) 0
      rw [Convexity.StdSimplex.ofCube_weights_zero] at h
      exact h
    have hn1 : w.weights (Fin.last (n + 1)) =
        (Convexity.StdSimplex.ofCube n (Fin.init t)).weights (Fin.last n) *
          (t (Fin.last n) : ℝ) := by
      have h := Convexity.StdSimplex.splitLast_weights_natAdd
        (Convexity.StdSimplex.ofCube n (Fin.init t))
        (Convexity.StdSimplex.ofCube 1 fun _ ↦ t (Fin.last n)) 1
      rw [Convexity.StdSimplex.ofCube_one_weights_one] at h
      exact h
    have hv0 : (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) := by ext; simp
    have hv1 : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := by ext; simp
    have hjc : ∀ j : Fin n, j.castSucc.castSucc = Fin.castAdd 2 j := fun _ ↦ by ext; simp
    simp_rw [hc, hn0, hn1, hv0, hv1, hjc]
  change ∑ k : Fin (n + 2), w.weights k • v k = _
  rw [h1]
  change _ = ∑ k : Fin (n + 1), g k
  rw [hsplit]
  simp only [g, Fin.lastCases_castSucc, Fin.lastCases_last, smul_add, smul_smul]
  abel

/-- Simplicial face maps act on `affineSmoothSimplex` by vertex deletion `v ∘ i.succAbove`. -/
theorem δ_affineSmoothSimplex {p : ℕ} (v : Fin (p + 2) → E) (i : Fin (p + 2)) :
    (smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).δ i (affineSmoothSimplex v) =
      affineSmoothSimplex (v ∘ i.succAbove) := by
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.toContinuousMap_δ_apply, toContinuousMap_affineSmoothSimplex_apply,
    toContinuousMap_affineSmoothSimplex_apply]
  have hx1 : x.1 = ((fullSimplexEquivStdSimplex p).symm (fullSimplexEquivStdSimplex p x)).1 := by
    simp
  have hx2 : (simplexFace p i x).1 =
      ((fullSimplexEquivStdSimplex (p + 1)).symm
        ((fullSimplexEquivStdSimplex p x).map i.succAbove)).1 := by
    rw [← fullSimplexEquivStdSimplex_simplexFace]
    simp
  conv_lhs => rw [hx2, barycentricAffineMap_eq_sum_stdSimplex]
  conv_rhs => rw [hx1, barycentricAffineMap_eq_sum_stdSimplex]
  rw [Fin.sum_univ_succAbove _ i, Convexity.StdSimplex.weights_map_succAbove_self, zero_smul,
    zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Convexity.StdSimplex.weights_map_apply_of_injective Fin.succAbove_right_injective]
  rfl

/-- Composition of a continuous affine map `A : E →ᴬ[ℝ] E''` with `barycentricAffineMap v`
equals `barycentricAffineMap (fun i ↦ A (v i))`. -/
theorem continuousAffineMap_comp_barycentricAffineMap {E'' : Type v}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] {p : ℕ}
    (A : E →ᴬ[ℝ] E'') (v : Fin (p + 1) → E) (x : EuclideanSpace ℝ (Fin p)) :
    A (barycentricAffineMap v x) = barycentricAffineMap (fun i ↦ A (v i)) x := by
  have hv : ∀ y : E, A (v 0 + y) = A (v 0) + A.contLinear y := fun y ↦ by
    rw [add_comm (v 0), ← vadd_eq_add, A.map_vadd, vadd_eq_add, add_comm]
  rw [barycentricAffineMap_apply, barycentricAffineMap_apply, hv, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1
  have hsub := hv (v i.succ - v 0)
  rw [add_sub_cancel] at hsub
  rw [hsub, add_sub_cancel_left]

/-- Pushforward of `affineSmoothSimplex v` along a continuous affine map `A : E →ᴬ[ℝ] E'` is the
affine simplex spanned by `A ∘ v`. -/
theorem smoothSingularSubcomplexMap_app_affineSmoothSimplex {p : ℕ}
    (A : E →ᴬ[ℝ] E') (v : Fin (p + 1) → E) :
    (smoothSingularSubcomplexMap A A.contDiff.contMDiff).app (Opposite.op ⦋p⦌)
        (affineSmoothSimplex v) =
      affineSmoothSimplex (fun i ↦ A (v i)) := by
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    toContinuousMap_affineSmoothSimplex_apply]
  exact continuousAffineMap_comp_barycentricAffineMap A v x.1

/-- For the standard vertices `0, e₀, ..., e_{d-1}` in `EuclideanSpace ℝ (Fin d)`,
`affineSmoothSimplex` agrees with `stdSimplexMap d`. -/
theorem affineSmoothSimplex_stdVertices (d : ℕ) :
    affineSmoothSimplex (Fin.cases (0 : EuclideanSpace ℝ (Fin d))
      (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))) = stdSimplexMap d := by
  apply SmoothSimplex.ext
  intro x
  rw [toContinuousMap_affineSmoothSimplex_apply, toContinuousMap_stdSimplexMap_apply,
    barycentricAffineMap_apply]
  simp only [Fin.cases_zero, Fin.cases_succ, sub_zero, zero_add]
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end AffineSimplices

section ChainIntegrals

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integral of an arbitrary `p`-form over `affineSmoothSimplex v`. -/
theorem integral_affineSmoothSimplex {p : ℕ} (v : Fin (p + 1) → E)
    (φ : RoughForm 𝓘(ℝ, E) E F p) :
    (affineSmoothSimplex v).integral φ =
      ∫ x in fullSimplex p,
        φ (barycentricAffineMap v x)
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (barycentricAffineMap v x)).symm
            (v i.succ - v 0)) := by
  rw [affineSmoothSimplex, SmoothSimplex.integral_ofContMDiff]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_fullSimplex p) fun x _ ↦ ?_
  change (mpullback (𝓡 p) 𝓘(ℝ, E) (⇑(barycentricAffineMap v)) φ x)
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1)) = _
  rw [mpullback_apply, mfderiv_eq_fderiv]
  congr 1
  funext i
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (barycentricAffineMap v x)).symm
      (fderiv ℝ (barycentricAffineMap v) x
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i 1)))) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (barycentricAffineMap v x)).symm (v i.succ - v 0)
  rw [ContinuousLinearEquiv.apply_symm_apply, barycentricAffineMap_fderiv,
    barycentricLinearMap_single, one_smul]

/-- Integral of a constant `p`-form `SmoothForm.const A` over `affineSmoothSimplex v`. -/
@[simp]
theorem integral_affineSmoothSimplex_const [CompleteSpace F] {p : ℕ} (v : Fin (p + 1) → E)
    (A : E [⋀^Fin p]→L[ℝ] F) :
    (affineSmoothSimplex v).integral (SmoothForm.const A).1 =
      volume.real (fullSimplex p) • A (fun i : Fin p ↦ v i.succ - v 0) := by
  rw [integral_affineSmoothSimplex]
  have hcon : ∀ x : EuclideanSpace ℝ (Fin p),
      (SmoothForm.const A).1 (barycentricAffineMap v x)
        (fun i : Fin p ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (barycentricAffineMap v x)).symm
            (v i.succ - v 0)) =
        A (fun i : Fin p ↦ v i.succ - v 0) := fun x ↦ by
    rw [SmoothForm.const_apply]
    congr 1
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_fullSimplex p) fun x _ ↦ hcon x]
  exact setIntegral_const (A (fun i : Fin p ↦ v i.succ - v 0))

/-- Simplifies `chainIntegral` of a `Finsupp.linearCombination` of `0`-simplices built from
`Convexity.StdSimplex.ofCube` weights on a `0`-form `RoughForm.ofFunction 𝓘(ℝ, E) f`. -/
theorem chainIntegral_linearComb_ofCube_simp [CompleteSpace F] {ι : Type*} {n : ℕ} (a : ι →₀ ℝ)
    (t : ι → (Fin n → unitInterval)) (v : ι → Fin (n + 1) → E) (f : E → F) :
    chainIntegral
      (Finsupp.linearCombination ℝ
        (fun j ↦ Finsupp.single
          ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
            (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k))
          (1 : ℝ)) a)
      (RoughForm.ofFunction 𝓘(ℝ, E) f) =
      a.sum fun j r ↦
        r • f (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    simp [chainIntegral_zero]
  | single j r =>
    simp only [Finsupp.linearCombination_single, Finsupp.sum_single_index, zero_smul,
      chainIntegral_smul, chainIntegral_single, SmoothSimplex.integral_equiv₀_symm_ofFunction,
      one_smul]
  | add a₁ a₂ ih₁ ih₂ =>
    rw [map_add, chainIntegral_add, ih₁, ih₂, Finsupp.sum_add_index']
    · intro _; exact zero_smul ℝ _
    · intro _ _ _; exact add_smul _ _ _

/-- Specialization of `chainIntegral_linearComb_ofCube_simp` to `Finsupp.sum` over a `Finset`. -/
theorem chainIntegral_finsetSum_ofCube_simp [CompleteSpace F] {ι : Type*} {n : ℕ} (s : Finset ι)
    (a : ι → ℝ) (t : ι → (Fin n → unitInterval)) (v : ι → Fin (n + 1) → E) (f : E → F) :
    chainIntegral
      (∑ j ∈ s, a j • Finsupp.single
        ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
          (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k))
        (1 : ℝ))
      (RoughForm.ofFunction 𝓘(ℝ, E) f) =
      ∑ j ∈ s, a j •
        f (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k) := by
  induction s using Finset.cons_induction with
  | empty => simp [chainIntegral_zero]
  | cons j s hj ih =>
    rw [Finset.sum_cons, Finset.sum_cons, chainIntegral_add, chainIntegral_smul,
      chainIntegral_single, SmoothSimplex.integral_equiv₀_symm_ofFunction, one_smul, ih]

/-- Constant-form case of `chainIntegral_linearComb_ofCube_simp`. -/
theorem chainIntegral_linearComb_ofCube_const [CompleteSpace F] {ι : Type*} {n : ℕ} (a : ι →₀ ℝ)
    (t : ι → (Fin n → unitInterval)) (v : ι → Fin (n + 1) → E) (y₀ : F) :
    chainIntegral
      (Finsupp.linearCombination ℝ
        (fun j ↦ Finsupp.single
          ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
            (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k))
          (1 : ℝ)) a)
      (RoughForm.ofFunction 𝓘(ℝ, E) fun _ ↦ y₀) =
      (a.sum fun _ r ↦ r) • y₀ := by
  rw [chainIntegral_linearComb_ofCube_simp]
  simp only [Finsupp.sum, Finset.sum_smul]

/-- `n = 1` segment specialization of `chainIntegral_linearComb_ofCube_simp`. -/
theorem chainIntegral_linearComb_ofCube_one [CompleteSpace F] {ι : Type*} (a : ι →₀ ℝ)
    (t : ι → (Fin 1 → unitInterval)) (v : ι → Fin 2 → E) (f : E → F) :
    chainIntegral
      (Finsupp.linearCombination ℝ
        (fun j ↦ Finsupp.single
          ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
            (∑ k : Fin 2, (Convexity.StdSimplex.ofCube 1 (t j)).weights k • v j k))
          (1 : ℝ)) a)
      (RoughForm.ofFunction 𝓘(ℝ, E) f) =
      a.sum fun j r ↦
        r • f ((1 - (t j 0 : ℝ)) • v j 0 + (t j 0 : ℝ) • v j 1) := by
  rw [chainIntegral_linearComb_ofCube_simp]
  dsimp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, Convexity.StdSimplex.ofCube_weights_zero,
    Convexity.StdSimplex.ofCube_one_weights_one]

/-- `splitLast` recursion on `(n + 1)`-cube linear combinations under `chainIntegral`. -/
theorem chainIntegral_linearComb_ofCube_splitLast [CompleteSpace F] {ι : Type*} {n : ℕ}
    (a : ι →₀ ℝ) (t : ι → (Fin (n + 1) → unitInterval)) (v : ι → Fin (n + 2) → E) (f : E → F) :
    chainIntegral
      (Finsupp.linearCombination ℝ
        (fun j ↦ Finsupp.single
          ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
            (∑ k : Fin (n + 2), (Convexity.StdSimplex.ofCube (n + 1) (t j)).weights k • v j k))
          (1 : ℝ)) a)
      (RoughForm.ofFunction 𝓘(ℝ, E) f) =
      a.sum fun j r ↦
        r • f (∑ k : Fin (n + 1),
          (Convexity.StdSimplex.ofCube n (Fin.init (t j))).weights k •
            (Fin.lastCases
              ((1 - (t j (Fin.last n) : ℝ)) • v j (Fin.natAdd n 0) +
                (t j (Fin.last n) : ℝ) • v j (Fin.natAdd n 1))
              (fun i : Fin n ↦ v j (Fin.castAdd 2 i)) k)) := by
  rw [chainIntegral_linearComb_ofCube_simp]
  dsimp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := toContinuousMap_affineSmoothSimplex_splitLast (v j) (t j)
  rw [toContinuousMap_affineSmoothSimplex_cubeToFullSimplex] at h
  rw [h]

/-- Affine-map compatibility on `ofCube`-weighted linear combinations of `0`-simplices. -/
theorem chainIntegral_linearComb_ofCube_affine [CompleteSpace F] {ι : Type*} {n : ℕ} (a : ι →₀ ℝ)
    (t : ι → (Fin n → unitInterval)) (v : ι → Fin (n + 1) → E) (A : E →ᴬ[ℝ] F) :
    chainIntegral
      (Finsupp.linearCombination ℝ
        (fun j ↦ Finsupp.single
          ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) E).symm
            (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k))
          (1 : ℝ)) a)
      (RoughForm.ofFunction 𝓘(ℝ, E) A) =
      a.sum fun j r ↦
        r • ∑ k : Fin (n + 1),
          (Convexity.StdSimplex.ofCube n (t j)).weights k • A (v j k) := by
  rw [chainIntegral_linearComb_ofCube_simp]
  dsimp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : A (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k) =
      ∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • A (v j k) := by
    rw [← barycentricAffineMap_cubeToFullSimplex (v j) (t j),
      ← barycentricAffineMap_cubeToFullSimplex (fun k ↦ A (v j k)) (t j)]
    exact continuousAffineMap_comp_barycentricAffineMap A (v j) (cubeToFullSimplex n (t j)).1
  change a j • A (∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • v j k) =
    a j • ∑ k : Fin (n + 1), (Convexity.StdSimplex.ofCube n (t j)).weights k • A (v j k)
  rw [hA]

/-- Evaluation of `chainIntegral` on a finite linear combination of `affineSmoothSimplex`
`p`-simplices against a constant `p`-form `SmoothForm.const A`. -/
theorem chainIntegral_linearComb_affine_const [CompleteSpace F] {ι : Type*} {p : ℕ} (s : Finset ι)
    (a : ι → ℝ) (v : ι → Fin (p + 1) → E) (A : E [⋀^Fin p]→L[ℝ] F) :
    chainIntegral
      (∑ j ∈ s, a j • Finsupp.single (affineSmoothSimplex (v j)) (1 : ℝ))
      (SmoothForm.const A).1 =
      ∑ j ∈ s, (a j * volume.real (fullSimplex p)) •
        A (fun i : Fin p ↦ v j i.succ - v j 0) := by
  induction s using Finset.cons_induction with
  | empty => simp [chainIntegral_zero]
  | cons j s hj ih =>
    rw [Finset.sum_cons, Finset.sum_cons, chainIntegral_add, chainIntegral_smul,
      chainIntegral_single, one_smul, integral_affineSmoothSimplex_const, smul_smul, ih]

private def realEquivEuclideanOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private theorem measurePreserving_realEquivEuclideanOne :
    MeasurePreserving realEquivEuclideanOne volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private theorem preimage_realEquivEuclideanOne_fullSimplex :
    realEquivEuclideanOne ⁻¹' fullSimplex 1 = Set.Icc (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_preimage, mem_fullSimplex_iff, Fin.sum_univ_one, Fin.forall_fin_one,
    Set.mem_Icc, realEquivEuclideanOne, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
    MeasurableEquiv.funUnique_symm_apply]
  rfl

/-- Interval `[0, 1]` integration formula for an affine `1`-simplex `affineSmoothSimplex v`. -/
theorem integral_affineSmoothSimplex_one (v : Fin 2 → E) (φ : RoughForm 𝓘(ℝ, E) E F 1) :
    (affineSmoothSimplex v).integral φ =
      ∫ t in Set.Icc (0 : ℝ) 1,
        φ ((1 - t) • v 0 + t • v 1)
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) ((1 - t) • v 0 + t • v 1)).symm
            (v 1 - v 0)] := by
  rw [integral_affineSmoothSimplex]
  let g : EuclideanSpace ℝ (Fin 1) → F := fun x ↦
    φ (barycentricAffineMap v x)
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (barycentricAffineMap v x)).symm
        (v i.succ - v 0))
  change ∫ x in fullSimplex 1, g x = _
  rw [← measurePreserving_realEquivEuclideanOne.setIntegral_preimage_emb
    realEquivEuclideanOne.measurableEmbedding g (fullSimplex 1),
    preimage_realEquivEuclideanOne_fullSimplex]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hb : barycentricAffineMap v (realEquivEuclideanOne t) = (1 - t) • v 0 + t • v 1 := by
    rw [barycentricAffineMap_apply, Fin.sum_univ_one]
    simp only [realEquivEuclideanOne, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.funUnique_symm_apply, Fin.succ_zero_eq_one']
    change v 0 + t • (v 1 - v 0) = (1 - t) • v 0 + t • v 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  dsimp only [g]
  rw [hb]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

end ChainIntegrals

section TwoSimplexHodgeWitness

/-- Real Lebesgue volume of the standard Euclidean `1`-simplex `fullSimplex 1` equals `1`. -/
theorem volume_real_fullSimplex_one : volume.real (fullSimplex 1) = 1 := by
  rw [← measurePreserving_realEquivEuclideanOne.measureReal_preimage
      (measurableSet_fullSimplex 1).nullMeasurableSet,
    preimage_realEquivEuclideanOne_fullSimplex,
    Real.volume_real_Icc_of_le (by norm_num), sub_zero]

/-- Real Lebesgue area of the standard Euclidean `2`-simplex `fullSimplex 2` equals `1 / 2`. -/
theorem volume_real_fullSimplex_two : volume.real (fullSimplex 2) = 1 / 2 := by
  have hint : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (fullSimplex 2) :=
    integrableOn_const (isCompact_fullSimplex 2).measure_lt_top.ne
  have h1 : volume.real (fullSimplex 2) = ∫ _ in fullSimplex 2, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, TauCeti.setIntegral_fullSimplex_eq_iterated hint 0]
  have hslice : ∀ y ∈ coordinateSimplex (Fin 1),
      (∫ _ in Set.Icc (0 : ℝ) (1 - ∑ k : Fin 1, y k), (1 : ℝ)) = 1 - y 0 := by
    intro y hy
    have hle : (0 : ℝ) ≤ 1 - ∑ k : Fin 1, y k :=
      sub_nonneg.2 ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hle, sub_zero,
      Fin.sum_univ_one]
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex (Fin 1)).measurableSet hslice]
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' coordinateSimplex (Fin 1) = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, TauCeti.mem_coordinateSimplex, Fin.sum_univ_one,
      Fin.forall_fin_one, Set.mem_Icc, e, MeasurableEquiv.funUnique_symm_apply]
    rfl
  change (∫ y in coordinateSimplex (Fin 1), (fun y : Fin 1 → ℝ ↦ 1 - y 0) y) = 1 / 2
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding (fun y : Fin 1 → ℝ ↦ 1 - y 0)
    (coordinateSimplex (Fin 1)), hpre]
  have hfun : (fun t : ℝ ↦ 1 - e t 0) = fun t ↦ 1 - t := rfl
  rw [hfun, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
  have hid : ∫ x : ℝ in (0 : ℝ)..1, x = (1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
      (f' := fun x : ℝ ↦ x) (fun x _ ↦ ?_) (continuous_id.intervalIntegrable 0 1)
    convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
    ring
  rw [hid]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  norm_num

/-- Integral of the Euclidean `2`-dimensional standard orientation volume form over any affine
`2`-simplex `affineSmoothSimplex v` equals `(1 / 2) * det [v 1 - v 0, v 2 - v 0]`. -/
theorem integral_affineSmoothSimplex_euclideanTwo_areaForm (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (affineSmoothSimplex v).integral (SmoothForm.const (stdOrientation 2).volumeFormL).1 =
      (1 / 2 : ℝ) *
        (Matrix.of fun i j : Fin 2 ↦ (v j.succ - v 0) i).det := by
  rw [integral_affineSmoothSimplex_const, volume_real_fullSimplex_two, smul_eq_mul,
    Orientation.volumeFormL_apply]
  congr 1
  rw [(stdOrientation 2).volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ)
    (stdOrientation_def 2).symm, Module.Basis.det_apply]
  congr 1

private def unitE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private def unitE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

/-- Lower-right triangle `(0, 0), (1, 0), (1, 1)` of the unit square `[0, 1]²`. -/
def unitSquareLowerSimplex : SmoothSimplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 :=
  affineSmoothSimplex ![0, unitE0, unitE0 + unitE1]

/-- Upper-left triangle `(0, 0), (1, 1), (0, 1)` of the unit square `[0, 1]²`. -/
def unitSquareUpperSimplex : SmoothSimplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 :=
  affineSmoothSimplex ![0, unitE0 + unitE1, unitE1]

/-- Orientation-compatible triangulation `2`-chain of the unit square `[0, 1]²`. -/
def unitCubeTwoChain : SmoothSimplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 →₀ ℝ :=
  Finsupp.single unitSquareLowerSimplex 1 + Finsupp.single unitSquareUpperSimplex 1

/-- The shared diagonal `(0, 0) → (1, 1)` matches with opposite boundary orientation in
`unitSquareLowerSimplex` and `unitSquareUpperSimplex`. -/
theorem unitSquare_diagonal_face_eq :
    (smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).δ 1 unitSquareLowerSimplex =
      (smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).δ 2
        unitSquareUpperSimplex := by
  rw [unitSquareLowerSimplex, unitSquareUpperSimplex, δ_affineSmoothSimplex,
    δ_affineSmoothSimplex]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The two triangles `unitSquareLowerSimplex` and `unitSquareUpperSimplex` are distinct. -/
theorem unitSquareLowerSimplex_ne_unitSquareUpperSimplex :
    unitSquareLowerSimplex ≠ unitSquareUpperSimplex := by
  intro h
  have hx := congrArg (fun (s : SmoothSimplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2) ↦
    s.toContinuousMap ⟨EuclideanSpace.single 0 1, single_one_mem_fullSimplex 0⟩) h
  rw [unitSquareLowerSimplex, unitSquareUpperSimplex,
    toContinuousMap_affineSmoothSimplex_apply, toContinuousMap_affineSmoothSimplex_apply,
    barycentricAffineMap_single_one, barycentricAffineMap_single_one] at hx
  have h1 : unitE0 1 = (unitE0 + unitE1) 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx
  simp only [unitE0, unitE1, PiLp.add_apply, PiLp.single_apply] at h1
  norm_num at h1

private theorem unitSquareLowerSimplex_area :
    unitSquareLowerSimplex.integral (SmoothForm.const (stdOrientation 2).volumeFormL).1 =
      1 / 2 := by
  rw [unitSquareLowerSimplex, integral_affineSmoothSimplex_euclideanTwo_areaForm,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.succ_zero_eq_one', Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, sub_zero, unitE0, unitE1, PiLp.single_apply]
  norm_num

private theorem unitSquareUpperSimplex_area :
    unitSquareUpperSimplex.integral (SmoothForm.const (stdOrientation 2).volumeFormL).1 =
      1 / 2 := by
  rw [unitSquareUpperSimplex, integral_affineSmoothSimplex_euclideanTwo_areaForm,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.succ_zero_eq_one', Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, sub_zero, unitE0, unitE1, PiLp.add_apply,
    PiLp.single_apply]
  norm_num

/-- Positive non-vacuity witness connecting `unitSquareLowerSimplex`, `unitSquareUpperSimplex`,
`unitCubeTwoChain`, `SmoothForm`, `smoothInvHodgeStar`, `smoothFormIntegration`, and
`integrationCocycle` on `EuclideanSpace ℝ (Fin 2)`: the constant coordinate `1`-form `dx₀` pairs
with its inverse Hodge star `⋆⁻¹ dx₀ = -dx₁` to give the Euclidean area form `dx₀ ∧ dx₁`, whose
integrals over the lower triangle, upper triangle, and unit square `2`-chain are `1 / 2`, `1 / 2`,
and `1`. -/
private theorem euclideanTwoSimplex_hodgeDeRham_witness :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      (α : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1)
      (c : ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).X 2),
      unitSquareLowerSimplex ≠ unitSquareUpperSimplex ∧
      unitSquareLowerSimplex.integral
        (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α).1 = 1 / 2 ∧
      unitSquareUpperSimplex.integral
        (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α).1 = 1 / 2 ∧
      chainIntegral unitCubeTwoChain
        (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α).1 = 1 ∧
      c =
        ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) unitSquareLowerSimplex).hom 1 +
        ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) unitSquareUpperSimplex).hom 1 ∧
      ((((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex
          (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).iCycles 2
          (integrationCocycle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2
            (closedHodgeDualWedge (stdOrientation 2) h11 α α))).hom c = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  let dx0 : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ 0
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
  let α : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 := SmoothForm.const dx0
  let c : ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X 2 :=
    ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) unitSquareLowerSimplex).hom 1 +
    ((smoothSingularSubcomplex (𝓡 2) (EuclideanSpace ℝ (Fin 2)) : SSet).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) unitSquareUpperSimplex).hom 1
  have hpt : (invFormHodgeStar (stdOrientation 2) h11 dx0).wedge dx0 =
      (stdOrientation 2).volumeFormL := by
    refine Orientation.eq_volumeFormL_of_apply_orthonormal (stdOrientation 2) _
      (EuclideanSpace.basisFun (Fin 2) ℝ) (stdOrientation_def 2).symm ?_
    have hb : ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) =
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hb, ContinuousAlternatingMap.wedge_apply_one_one,
      invFormHodgeStar_euclideanTwo_apply h11, invFormHodgeStar_euclideanTwo_apply h11]
    have h0 : dx0 ![EuclideanSpace.basisFun (Fin 2) ℝ 0] = 1 := by
      change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1
      simp [PiLp.proj_apply, EuclideanSpace.basisFun_apply]
    have h1 : dx0 ![EuclideanSpace.basisFun (Fin 2) ℝ 1] = 0 := by
      change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0
      simp [PiLp.proj_apply, EuclideanSpace.basisFun_apply]
    rw [h0, h1]
    norm_num
  have hform : SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α =
      SmoothForm.const (stdOrientation 2).volumeFormL := by
    rw [← diffFormToSmoothForm_smoothFormToDiffForm
        (SmoothForm.wedge (smoothInvHodgeStar (stdOrientation 2) h11 α) α),
      ← diffFormToSmoothForm_smoothFormToDiffForm
        (SmoothForm.const (stdOrientation 2).volumeFormL)]
    congr 1
    funext x
    rw [smoothFormToDiffForm_wedge, smoothFormToDiffForm_smoothInvHodgeStar,
      DiffForm.wedge_apply, DiffForm.invHodgeStar_apply]
    have hα : smoothFormToDiffForm α x = dx0 := by
      ext u
      simp [α, smoothFormToDiffForm_apply, SmoothForm.const_apply]
    have hvol : smoothFormToDiffForm (SmoothForm.const (stdOrientation 2).volumeFormL) x =
        (stdOrientation 2).volumeFormL := by
      ext u
      simp [smoothFormToDiffForm_apply, SmoothForm.const_apply]
    rw [hα, hvol, hpt]
  refine ⟨h11, α, c, unitSquareLowerSimplex_ne_unitSquareUpperSimplex, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hform]
    exact unitSquareLowerSimplex_area
  · rw [hform]
    exact unitSquareUpperSimplex_area
  · rw [hform, unitCubeTwoChain, chainIntegral_add, chainIntegral_single, chainIntegral_single,
      one_smul, one_smul, unitSquareLowerSimplex_area, unitSquareUpperSimplex_area]
    norm_num
  · rw [iCycles_integrationCocycle, closedHodgeDualWedge_coe, map_add,
      integrationCochain_ιChainComplex, integrationCochain_ιChainComplex, one_smul, one_smul,
      hform, unitSquareLowerSimplex_area, unitSquareUpperSimplex_area]
    norm_num

/-- Negative boundary witness: `cubeToFullSimplex 2` fails to be globally injective on the cube
boundary `Cube.boundary (Fin 2)` (whereas `injOn_cubeToFullSimplex 2` holds on its complement),
since `(0, 0)` and `(0, 1)` are distinct boundary points mapping to the same simplex vertex `0`. -/
private theorem exists_ofCube_boundary_nonInj_witness :
    ∃ t₁ t₂ : Fin 2 → unitInterval,
      t₁ ≠ t₂ ∧ t₁ ∈ Cube.boundary (Fin 2) ∧ t₂ ∈ Cube.boundary (Fin 2) ∧
        cubeToFullSimplex 2 t₁ = cubeToFullSimplex 2 t₂ := by
  let t₁ : Fin 2 → unitInterval := ![0, 0]
  let t₂ : Fin 2 → unitInterval := ![0, 1]
  refine ⟨t₁, t₂, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp [t₁, t₂] at h1
  · rw [stdSimplex_ofCube_boundaryWeights_iff]
    refine ⟨1, ?_⟩
    rw [← Fin.succ_zero_eq_one', Convexity.StdSimplex.ofCube_weights_succ]
    simp [t₁]
  · rw [stdSimplex_ofCube_boundaryWeights_iff]
    refine ⟨1, ?_⟩
    rw [← Fin.succ_zero_eq_one', Convexity.StdSimplex.ofCube_weights_succ]
    simp [t₂]
  · apply Subtype.ext
    ext i
    fin_cases i
    · have h1 := (cubeToFullSimplex_two_apply t₁).1
      have h2 := (cubeToFullSimplex_two_apply t₂).1
      dsimp only [t₁, t₂] at h1 h2
      simp only [Matrix.cons_val_zero, Set.Icc.coe_zero, zero_mul] at h1 h2
      change (cubeToFullSimplex 2 t₁).1 0 = (cubeToFullSimplex 2 t₂).1 0
      rw [h1, h2]
    · have h1 := (cubeToFullSimplex_two_apply t₁).2
      have h2 := (cubeToFullSimplex_two_apply t₂).2
      dsimp only [t₁, t₂] at h1 h2
      simp only [Matrix.cons_val_zero, Set.Icc.coe_zero, zero_mul] at h1 h2
      change (cubeToFullSimplex 2 t₁).1 1 = (cubeToFullSimplex 2 t₂).1 1
      rw [h1, h2]

end TwoSimplexHodgeWitness

end PaperLib.Geometry.DeRhamSimplexHodgeInterop
