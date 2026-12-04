/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.RandomKnot.FaryMilnorTotalCurvature.CroftonBridgeBound
public import TauCeti.KnotTheory.GaussCode.Polygon.Basic

import PaperLib.Geometry.Sphere.LinearIsometry
import PaperLib.KnotTheory.RandomKnot.FaryMilnorTotalCurvature.FiveVertexBridge
import TauCeti.Geometry.Polygon.Crossing

/-!
# Polygonal Writhe Symmetry and Six-Stick Simple Trefoil Witness

This module develops directional and spatial polygonal writhe in `ℝ³`, proves orientation-reversal
invariance, reflection antisymmetry, expected-writhe vanishing on reflection-symmetric random
polygon ensembles, and agreement with the based oriented Gauss-code writhe on regular projections,
and constructs an explicit six-stick simple trefoil polygon witness. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.RandomKnot.polygonalEdgePairCrossingSign`: oriented crossing sign
  contributed by edge `i` crossing over edge `j` in viewing direction `u`.
* `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe`: directional writhe of a spatial
  polygon viewed from direction `u`.
* `PaperLib.KnotTheory.RandomKnot.polygonalSpatialWrithe`: spatial writhe averaged uniformly over
  unit viewing directions on `S²`.
* `PaperLib.KnotTheory.RandomKnot.sixStickTrefoil`: explicit six-vertex simple spatial trefoil
  polygon in `ℝ³`.

## Main results

* `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe_neg_dir` and
  `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe_reverse`: antipodal and
  orientation-reversal invariance of directional writhe.
* `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe_map_linearIsometryEquiv` and
  `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe_map_neg`: linear-isometry
  equivariance and central-reflection antisymmetry of directional writhe.
* `PaperLib.KnotTheory.RandomKnot.polygonalDirectionalWrithe_eq_gaussCode_writhe`: agreement of
  directional writhe with the Gauss-code writhe on regular projections.
* `PaperLib.KnotTheory.RandomKnot.integrable_polygonalDirectionalWrithe` and
  `PaperLib.KnotTheory.RandomKnot.expected_polygonalSpatialWrithe_eq_zero_of_symmetric_ensemble`:
  spherical integrability and vanishing of expected spatial writhe on reflection-symmetric random
  polygon ensembles.
* `PaperLib.KnotTheory.RandomKnot.sixStickTrefoil_bridgeCount_eq_two` and
  `PaperLib.KnotTheory.RandomKnot.sixStickTrefoil_minimalStickNumber_bound`: exact bridge count
  `2`, vertical directional writhe `3`, and minimal stick number `6` whenever bridge number is at
  least `2`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics
  **175**, Springer-Verlag, New York, Chapter 1, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), 2nd ed., De Gruyter Studies in Mathematics **5**,
  Walter de Gruyter, Berlin, Chapter 1, ISBN 3-11-017005-1.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory* (1977), Graduate Texts in Mathematics
  **57**, Springer-Verlag, New York, Chapter I.

## Tags

knot theory, polygonal knot, spatial writhe, Gauss code, trefoil, stick number, bridge number
-/

public section

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.KnotTheory.RandomKnot

/-! ### Directional and Spatial Polygonal Writhe and Reflection Symmetry -/

section Writhe
open scoped Topology

/-- Oriented crossing sign contributed by edge `i` crossing over edge `j` in direction `u`. -/
noncomputable def polygonalEdgePairCrossingSign {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3))
    (i j : Fin n) : ℤ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let c := P.crossingCoordinates b u i j
  if (P.crossingMatrix b u i j).det ≠ 0 ∧ c 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      c 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c 2 then
    ((SignType.sign (P.crossingMatrix b u i j).det : SignType) : ℤ)
  else 0

/-- Directional writhe of `P` viewed from direction `u`. -/
noncomputable def polygonalDirectionalWrithe {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, polygonalEdgePairCrossingSign P u i j

/-- Functional characterization of `polygonalDirectionalWrithe`. -/
theorem polygonalDirectionalWrithe_def {n : ℕ} :
    (polygonalDirectionalWrithe :
      Polygon (EuclideanSpace ℝ (Fin 3)) n → EuclideanSpace ℝ (Fin 3) → ℤ) =
    fun P u ↦ ∑ i : Fin n, ∑ j : Fin n, polygonalEdgePairCrossingSign P u i j := by rfl

/-- Pointwise formula for `polygonalDirectionalWrithe` as a double sum of edge-pair crossing
signs. -/
@[grind =] theorem polygonalDirectionalWrithe_apply {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) :
    polygonalDirectionalWrithe P u =
      ∑ i : Fin n, ∑ j : Fin n, polygonalEdgePairCrossingSign P u i j := by rfl

private theorem polygonalEdgePairCrossingSign_eq_mul_of_equiv {n₁ n₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) n₁} {u₁ : EuclideanSpace ℝ (Fin 3)}
    {i₁ j₁ : Fin n₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) n₂} {u₂ : EuclideanSpace ℝ (Fin 3)}
    {i₂ j₂ : Fin n₂} (k : ℤ)
    (hdet :
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (P₁.crossingMatrix b u₁ i₁ j₁).det ≠ 0 ↔ (P₂.crossingMatrix b u₂ i₂ j₂).det ≠ 0)
    (hcond :
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (P₂.crossingMatrix b u₂ i₂ j₂).det ≠ 0 →
      let c₁ := P₁.crossingCoordinates b u₁ i₁ j₁
      let c₂ := P₂.crossingCoordinates b u₂ i₂ j₂
      (c₁ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ c₁ 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c₁ 2) ↔
        (c₂ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ c₂ 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c₂ 2))
    (hsgn :
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (P₂.crossingMatrix b u₂ i₂ j₂).det ≠ 0 →
      ((SignType.sign (P₁.crossingMatrix b u₁ i₁ j₁).det : SignType) : ℤ) =
        k * ((SignType.sign (P₂.crossingMatrix b u₂ i₂ j₂).det : SignType) : ℤ)) :
    polygonalEdgePairCrossingSign P₁ u₁ i₁ j₁ =
      k * polygonalEdgePairCrossingSign P₂ u₂ i₂ j₂ := by
  dsimp only [polygonalEdgePairCrossingSign]
  split_ifs with h₁ h₂ h₂
  · exact hsgn h₂.1
  · exact absurd ⟨hdet.mp h₁.1, (hcond (hdet.mp h₁.1)).mp h₁.2⟩ h₂
  · exact absurd ⟨hdet.mpr h₂.1, (hcond h₂.1).mpr h₂.2⟩ h₁
  · exact (mul_zero k).symm

/-- Reversing the viewing direction swaps the role of the over- and under-strands in each
edge-pair crossing sign. -/
theorem polygonalEdgePairCrossingSign_neg_dir {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    polygonalEdgePairCrossingSign P (-u) i j = polygonalEdgePairCrossingSign P u j i := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet_eq : (P.crossingMatrix b (-u) i j).det = (P.crossingMatrix b u j i).det := by
    rw [Polygon.det_crossingMatrix, Polygon.det_crossingMatrix, Module.Basis.det_apply,
      Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_neg, Finsupp.neg_apply]
    ring
  dsimp only [b] at hdet_eq
  rw [← one_mul (polygonalEdgePairCrossingSign P u j i)]
  refine polygonalEdgePairCrossingSign_eq_mul_of_equiv 1
    (by simp only [hdet_eq]) (fun hdet ↦ ?_) (fun _ ↦ by simp only [hdet_eq, one_mul])
  have hdet' : (P.crossingMatrix b (-u) i j).det ≠ 0 := hdet_eq ▸ hdet
  let c := P.crossingCoordinates b u j i
  have hc : P.crossingCoordinates b (-u) i j = ![c 1, c 0, c 2] := by
    refine (Polygon.crossingCoordinates_eq_iff hdet' _).mpr ?_
    have hc0 := (Polygon.crossingCoordinates_eq_iff hdet c).mp rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_neg, vadd_eq_add] at hc0 ⊢
    rw [hc0]; abel
  dsimp only [b, c] at hc
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨h1, h0, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h1, h0, h2⟩⟩

/-- Reversing the orientation of a polygon preserves each edge-pair crossing sign under the induced
edge involution `k ↦ -finRotate n k`. -/
theorem polygonalEdgePairCrossingSign_reverse {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    polygonalEdgePairCrossingSign P.reverse u (-finRotate n i) (-finRotate n j) =
      polygonalEdgePairCrossingSign P u i j := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let φ : Fin n → Fin n := fun k ↦ -finRotate n k
  have hrev_v : ∀ k : Fin n, P.reverse (φ k) = P (finRotate n k) ∧
      P.reverse (finRotate n (φ k)) = P k := fun k ↦ by
    simp only [φ, Polygon.reverse_apply, neg_neg, Fin.finRotate_neg_finRotate, true_and]
  have hrev_e : ∀ k : Fin n, P.reverse (finRotate n (φ k)) -ᵥ P.reverse (φ k) =
      -(P (finRotate n k) -ᵥ P k) := fun k ↦ by
    rw [(hrev_v k).1, (hrev_v k).2, vsub_eq_sub, vsub_eq_sub, neg_sub]
  have hrev_path : ∀ (k : Fin n) (s : ℝ),
      P.reverse.edgePath ℝ (φ k) (1 - s) = P.edgePath ℝ k s := fun k s ↦ by
    simp only [Polygon.edgePath, (hrev_v k).1, (hrev_v k).2, AffineMap.lineMap_apply_module]
    module
  have hdet_eq : (P.reverse.crossingMatrix b u (φ i) (φ j)).det =
      (P.crossingMatrix b u i j).det := by
    rw [Polygon.det_crossingMatrix, Polygon.det_crossingMatrix, hrev_e i, hrev_e j,
      Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_neg, Finsupp.neg_apply]
    ring
  dsimp only [b, φ] at hdet_eq
  rw [← one_mul (polygonalEdgePairCrossingSign P u i j)]
  refine polygonalEdgePairCrossingSign_eq_mul_of_equiv 1
    (by simp only [hdet_eq]) (fun hdet ↦ ?_) (fun _ ↦ by simp only [hdet_eq, one_mul])
  have hdet' : (P.reverse.crossingMatrix b u (φ i) (φ j)).det ≠ 0 := hdet_eq.symm ▸ hdet
  let c := P.crossingCoordinates b u i j
  have hc : P.reverse.crossingCoordinates b u (φ i) (φ j) = ![1 - c 0, 1 - c 1, c 2] := by
    refine (Polygon.crossingCoordinates_eq_iff hdet' _).mpr ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hrev_path i, hrev_path j]
    exact (Polygon.crossingCoordinates_eq_iff hdet c).mp rfl
  have hIoo : ∀ x : ℝ, 1 - x ∈ Set.Ioo (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  dsimp only [b, φ, c] at hc
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hIoo]

/-- Applying a linear isometric equivalence `e` to both `P` and `u` scales each edge-pair crossing
sign by `SignType.sign (LinearMap.det e.toLinearMap)`. -/
theorem polygonalEdgePairCrossingSign_map_linearIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    polygonalEdgePairCrossingSign (P.map e) (e u) i j =
      ((SignType.sign (LinearMap.det e.toLinearMap) : SignType) : ℤ) *
        polygonalEdgePairCrossingSign P u i j := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet_mul : ((P.map e).crossingMatrix b (e u) i j).det =
      LinearMap.det e.toLinearMap * (P.crossingMatrix b u i j).det := by
    rw [Polygon.det_crossingMatrix, Polygon.det_crossingMatrix]
    have hcomp : ![P.map e (finRotate n i) -ᵥ P.map e i,
        P.map e (finRotate n j) -ᵥ P.map e j, e u] =
        e.toLinearMap ∘ ![P (finRotate n i) -ᵥ P i, P (finRotate n j) -ᵥ P j, u] := by
      ext k; fin_cases k <;> simp [Polygon.map_apply, vsub_eq_sub, map_sub]
    rw [hcomp, Module.Basis.det_comp]
  have he_ne : LinearMap.det e.toLinearMap ≠ 0 := by
    have h1 : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by
        ext x; simp, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one h1
  refine polygonalEdgePairCrossingSign_eq_mul_of_equiv
    ((SignType.sign (LinearMap.det e.toLinearMap) : SignType) : ℤ)
    ⟨fun h ↦ right_ne_zero_of_mul (hdet_mul ▸ h),
      fun h ↦ hdet_mul.symm ▸ mul_ne_zero he_ne h⟩
    (fun hdet ↦ ?_) (fun _ ↦ by rw [hdet_mul, sign_mul, SignType.coe_mul])
  have hdet' : ((P.map e).crossingMatrix b (e u) i j).det ≠ 0 :=
    hdet_mul.symm ▸ mul_ne_zero he_ne hdet
  have hc : (P.map e).crossingCoordinates b (e u) i j = P.crossingCoordinates b u i j := by
    refine (Polygon.crossingCoordinates_eq_iff hdet' _).mpr ?_
    have hc0 := congrArg e ((Polygon.crossingCoordinates_eq_iff hdet _).mp rfl)
    simpa only [Polygon.edgePath, Polygon.map_apply, AffineMap.lineMap_apply_module,
      vsub_eq_sub, vadd_eq_add, map_add, map_sub, map_smul] using hc0
  rw [hc]

/-- Antipodal invariance of directional polygonal writhe: `w(P, -u) = w(P, u)`. -/
@[simp, grind =] theorem polygonalDirectionalWrithe_neg_dir {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) :
    polygonalDirectionalWrithe P (-u) = polygonalDirectionalWrithe P u := by
  simp only [polygonalDirectionalWrithe_apply, polygonalEdgePairCrossingSign_neg_dir]
  exact Finset.sum_comm

/-- Orientation-reversal invariance of directional polygonal writhe: `w(P.reverse, u) = w(P, u)`.
-/
@[simp, grind =] theorem polygonalDirectionalWrithe_reverse {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) :
    polygonalDirectionalWrithe P.reverse u = polygonalDirectionalWrithe P u := by
  let φ : Equiv.Perm (Fin n) := (finRotate n).trans (Equiv.neg (Fin n))
  simp only [polygonalDirectionalWrithe_apply]
  rw [← Fintype.sum_equiv φ
    (fun i ↦ ∑ j : Fin n, polygonalEdgePairCrossingSign P.reverse u (φ i) j)
    (fun y ↦ ∑ j : Fin n, polygonalEdgePairCrossingSign P.reverse u y j)
    fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fintype.sum_equiv φ
    (fun j ↦ polygonalEdgePairCrossingSign P.reverse u (φ i) (φ j))
    (fun y ↦ polygonalEdgePairCrossingSign P.reverse u (φ i) y)
    fun _ ↦ rfl]
  exact Finset.sum_congr rfl fun j _ ↦ polygonalEdgePairCrossingSign_reverse P u i j

/-- Equivariance of directional polygonal writhe under linear isometric equivalences of `ℝ³`. -/
theorem polygonalDirectionalWrithe_map_linearIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) :
    polygonalDirectionalWrithe (P.map e) (e u) =
      ((SignType.sign (LinearMap.det e.toLinearMap) : SignType) : ℤ) *
        polygonalDirectionalWrithe P u := by
  simp only [polygonalDirectionalWrithe_apply,
    polygonalEdgePairCrossingSign_map_linearIsometryEquiv, ← Finset.mul_sum]

/-- Reflection antisymmetry of directional polygonal writhe under central inversion `x ↦ -x` in
`ℝ³`. -/
@[simp, grind =] theorem polygonalDirectionalWrithe_map_neg {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (u : EuclideanSpace ℝ (Fin 3)) :
    polygonalDirectionalWrithe (P.map (-·)) u = -polygonalDirectionalWrithe P u := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  have hdet : LinearMap.det e.toLinearMap = -1 := by
    have hsmul : e.toLinearMap = (-1 : ℝ) • (LinearMap.id : E3 →ₗ[ℝ] E3) := by
      ext x; simp [e, LinearIsometryEquiv.coe_neg]
    rw [hsmul, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]; norm_num
  have heP : P.map (-·) = P.map e := by rw [LinearIsometryEquiv.coe_neg]
  have heu : e (-u) = u := by simp [e, LinearIsometryEquiv.coe_neg]
  calc polygonalDirectionalWrithe (P.map (-·)) u
      = polygonalDirectionalWrithe (P.map e) (e (-u)) := by rw [heP, heu]
    _ = ((SignType.sign (LinearMap.det e.toLinearMap) : SignType) : ℤ) *
          polygonalDirectionalWrithe P (-u) :=
        polygonalDirectionalWrithe_map_linearIsometryEquiv e P (-u)
    _ = -polygonalDirectionalWrithe P u := by
        rw [polygonalDirectionalWrithe_neg_dir, hdet, sign_neg (neg_lt_zero.mpr one_pos)]
        norm_num

private theorem gaussCode_writhe_eq_sum_over {m : ℕ}
    (D : TauCeti.BasedOrientedGaussCode m) :
    D.writhe =
      ∑ k : {k : Fin (2 * m) // D.over k = true}, ((D.sign (D.visit k.1) : ℤˣ) : ℤ) := by
  rw [TauCeti.BasedOrientedGaussCode.writhe_def]
  let e : {k : Fin (2 * m) // D.over k = true} ≃ Fin m :=
    { toFun := fun k ↦ D.visit k.1
      invFun := fun c ↦ ⟨D.visitDataEquiv.symm (c, true), by
        have h := congrArg Prod.snd (D.visitDataEquiv.apply_symm_apply (c, true))
        rwa [TauCeti.BasedOrientedGaussCode.visitDataEquiv_apply] at h⟩
      left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext <| by
        have h := D.visitDataEquiv_apply k; rw [hk] at h
        exact D.visitDataEquiv.symm_apply_eq.2 h.symm
      right_inv := fun c ↦ by
        have h := congrArg Prod.fst (D.visitDataEquiv.apply_symm_apply (c, true))
        rwa [TauCeti.BasedOrientedGaussCode.visitDataEquiv_apply] at h }
  exact (Fintype.sum_equiv e _ (fun c ↦ ((D.sign c : ℤˣ) : ℤ)) fun _ ↦ rfl).symm

private noncomputable def gaussCodeEdgePair {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hs : P.IsSimple ℝ)
    {p₀ u : EuclideanSpace ℝ (Fin 3)} (hπ : P.IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ u))
    (k : Fin (2 * ((P.doublePoints ℝ (Polygon.projAlong ℝ p₀ u)).ncard / 2))) :
    Fin n × Fin n :=
  let D := P.gaussCode hs hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  (Polygon.edgeIndexAt n (P.visitTime hs hπ k),
    Polygon.edgeIndexAt n (P.visitTime hs hπ (D.partner.val k)))

private theorem gaussCode_over_visit_crossingData {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hs : P.IsSimple ℝ)
    {p₀ u : EuclideanSpace ℝ (Fin 3)} (hπ : P.IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ u))
    (k : {k : Fin (2 * ((P.doublePoints ℝ (Polygon.projAlong ℝ p₀ u)).ncard / 2)) //
      (P.gaussCode hs hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).over k = true}) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let D := P.gaussCode hs hπ b
    let pair := gaussCodeEdgePair hs hπ k.1
    polygonalEdgePairCrossingSign P u pair.1 pair.2 = ((D.sign (D.visit k.1) : ℤˣ) : ℤ) ∧
      polygonalEdgePairCrossingSign P u pair.1 pair.2 ≠ 0 ∧
      P.crossingCoordinates b u pair.1 pair.2 =
        ![Int.fract (P.visitTime hs hπ k.1), Int.fract (P.visitTime hs hπ (D.partner.val k.1)),
          (Polygon.gaussCode_over_eq_true_iff (hs := hs) (hπ := hπ) (b := b) k.1).mp
            k.2 |>.choose] := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D := P.gaussCode hs hπ b
  set t := P.visitTime hs hπ k.1
  set t' := P.visitTime hs hπ (D.partner.val k.1)
  set i := Polygon.edgeIndexAt n t
  set j := Polygon.edgeIndexAt n t'
  have ht_mem := P.visitTime_mem_crossingTimes (hs := hs) (hπ := hπ) k.1
  have ht'_mem := P.visitTime_mem_crossingTimes (hs := hs) (hπ := hπ) (D.partner.val k.1)
  have ht := Polygon.mem_crossingTimes.mp ht_mem
  have hfs := P.fract_mem_Ioo_of_mem_crossingTimes hπ ht_mem
  have hft := P.fract_mem_Ioo_of_mem_crossingTimes hπ ht'_mem
  have hc_spec :=
    ((Polygon.gaussCode_over_eq_true_iff (hs := hs) (hπ := hπ) (b := b) k.1).mp k.2).choose_spec
  set c :=
    ((Polygon.gaussCode_over_eq_true_iff (hs := hs) (hπ := hπ) (b := b) k.1).mp k.2).choose
  have hne : P.edgePath ℝ i (Int.fract t) ≠ P.edgePath ℝ j (Int.fract t') := by
    rw [← P.boundaryParam_eq_edgePath_edgeIndexAt t,
      ← P.boundaryParam_eq_edgePath_edgeIndexAt t', P.boundaryParam_visitTime_partner]
    exact (Polygon.doublePointPartner_ne ht.2).symm
  have hproj : Polygon.projAlong ℝ p₀ u (P.edgePath ℝ i (Int.fract t)) =
      Polygon.projAlong ℝ p₀ u (P.edgePath ℝ j (Int.fract t')) := by
    rw [← P.boundaryParam_eq_edgePath_edgeIndexAt t,
      ← P.boundaryParam_eq_edgePath_edgeIndexAt t', P.boundaryParam_visitTime_partner,
      Polygon.apply_doublePointPartner (R := ℝ) (poly := P) (π := Polygon.projAlong ℝ p₀ u)]
  have hdet : (P.crossingMatrix b u i j).det ≠ 0 := Polygon.det_crossingMatrix_ne_zero b
    (hπ.linearIndependent_of_projAlong_eq hs hfs hft hne hproj)
  have hcoords : P.crossingCoordinates b u i j = ![Int.fract t, Int.fract t', c] := by
    refine (Polygon.crossingCoordinates_eq_iff hdet _).mpr ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← P.boundaryParam_eq_edgePath_edgeIndexAt t,
      ← P.boundaryParam_eq_edgePath_edgeIndexAt t', hc_spec.2, vsub_vadd]
  have hsign_val : polygonalEdgePairCrossingSign P u i j =
      ((SignType.sign (P.crossingMatrix b u i j).det : SignType) : ℤ) := by
    dsimp only [polygonalEdgePairCrossingSign]
    rw [hcoords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hdet, hfs, hft, hc_spec.1⟩ h
  have hne0 : polygonalEdgePairCrossingSign P u i j ≠ 0 := by
    rw [hsign_val]; intro h0
    rcases hdet.lt_or_gt with h | h
    · rw [sign_neg h] at h0; cases h0
    · rw [sign_pos h] at h0; cases h0
  refine ⟨?_, hne0, hcoords⟩
  dsimp only [gaussCodeEdgePair]
  rw [hsign_val, Polygon.gaussCode_sign_visit (hs := hs) (hπ := hπ) (b := b) k.2,
    Polygon.det_crossingMatrix]

private theorem exists_over_visit_of_crossingSign_ne_zero {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hs : P.IsSimple ℝ)
    {p₀ u : EuclideanSpace ℝ (Fin 3)} (hπ : P.IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ u))
    (i j : Fin n) (hij : polygonalEdgePairCrossingSign P u i j ≠ 0) :
    ∃ k : {k : Fin (2 * ((P.doublePoints ℝ (Polygon.projAlong ℝ p₀ u)).ncard / 2)) //
      (P.gaussCode hs hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).over k = true},
      gaussCodeEdgePair hs hπ k.1 = (i, j) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D := P.gaussCode hs hπ b
  simp only [polygonalEdgePairCrossingSign, ne_eq, ite_eq_right_iff, not_forall] at hij
  obtain ⟨⟨hdet, hsI, htI, hc2⟩, _⟩ := hij
  set c := P.crossingCoordinates b u i j
  have hu0 : u ≠ 0 := fun hu0 ↦ hdet (by
    rw [Polygon.det_crossingMatrix, hu0]
    exact b.det.toMultilinearMap.map_coord_zero 2 rfl)
  have hi_le : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj_le : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ht_ico : (i : ℕ) + c 0 ∈ Set.Ico (0 : ℝ) n :=
    ⟨add_nonneg (Nat.cast_nonneg _) hsI.1.le, by linarith [hsI.2]⟩
  have ht'_ico : (j : ℕ) + c 1 ∈ Set.Ico (0 : ℝ) n :=
    ⟨add_nonneg (Nat.cast_nonneg _) htI.1.le, by linarith [htI.2]⟩
  have hbp_t : P.boundaryParam ((i : ℕ) + c 0) = P.edgePath ℝ i (c 0) :=
    P.boundaryParam_natCast_add i ⟨hsI.1.le, hsI.2.le⟩
  have hbp_t' : P.boundaryParam ((j : ℕ) + c 1) = P.edgePath ℝ j (c 1) :=
    P.boundaryParam_natCast_add j ⟨htI.1.le, htI.2.le⟩
  have hsol := (Polygon.crossingCoordinates_eq_iff hdet c).mp rfl
  have hne_bp : P.boundaryParam ((j : ℕ) + c 1) ≠ P.boundaryParam ((i : ℕ) + c 0) := by
    rw [hbp_t, hbp_t', hsol]; intro heq
    have := vsub_eq_zero_iff_eq.mpr heq.symm
    rw [vadd_vsub] at this; exact (smul_ne_zero hc2.ne' hu0) this
  have hproj_bp : Polygon.projAlong ℝ p₀ u (P.boundaryParam ((j : ℕ) + c 1)) =
      Polygon.projAlong ℝ p₀ u (P.boundaryParam ((i : ℕ) + c 0)) := by
    rw [hbp_t, hbp_t']; exact (P.crossingCoordinates_projAlong_eq hdet p₀).symm
  have hdp : P.boundaryParam ((i : ℕ) + c 0) ∈
      P.doublePoints ℝ (Polygon.projAlong ℝ p₀ u) :=
    Polygon.mem_doublePoints.mpr ⟨P.boundaryParam_mem_boundary _, P.boundaryParam ((j : ℕ) + c 1),
      P.boundaryParam_mem_boundary _, hne_bp, hproj_bp⟩
  have hct : (i : ℕ) + c 0 ∈ P.crossingTimes p₀ u := Polygon.mem_crossingTimes.mpr ⟨ht_ico, hdp⟩
  rw [← P.range_visitTime (hs := hs) (hπ := hπ)] at hct
  obtain ⟨k, hk_eq⟩ := hct
  have hpart_bp : P.boundaryParam (P.visitTime hs hπ (D.partner.val k)) =
      P.boundaryParam ((j : ℕ) + c 1) := by
    rw [P.boundaryParam_visitTime_partner, hk_eq]
    exact (hπ.eq_doublePointPartner (P.boundaryParam_mem_boundary _)
      (P.boundaryParam_mem_boundary _) hne_bp hproj_bp).symm
  have hpart_eq : P.visitTime hs hπ (D.partner.val k) = (j : ℕ) + c 1 :=
    hs.injOn_boundaryParam
      (Polygon.mem_crossingTimes.mp (P.visitTime_mem_crossingTimes (hs := hs) (hπ := hπ) _)).1
      ht'_ico hpart_bp
  have hover : D.over k = true :=
    (Polygon.gaussCode_over_eq_true_iff (hs := hs) (hπ := hπ) (b := b) k).mpr
      ⟨c 2, hc2, by rw [hk_eq, hpart_eq, hbp_t, hbp_t', hsol, vadd_vsub]⟩
  refine ⟨⟨k, hover⟩, Prod.ext ?_ ?_⟩
  · change Polygon.edgeIndexAt n (P.visitTime hs hπ k) = i
    rw [hk_eq]; exact Polygon.edgeIndexAt_natCast_add i ⟨hsI.1.le, hsI.2⟩
  · change Polygon.edgeIndexAt n (P.visitTime hs hπ (D.partner.val k)) = j
    rw [hpart_eq]; exact Polygon.edgeIndexAt_natCast_add j ⟨htI.1.le, htI.2⟩

/-- On any regular projection of a simple spatial polygon `P` in `ℝ³`, `polygonalDirectionalWrithe`
agrees with the writhe of the induced based oriented Gauss code. -/
theorem polygonalDirectionalWrithe_eq_gaussCode_writhe {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hs : P.IsSimple ℝ)
    {p₀ u : EuclideanSpace ℝ (Fin 3)}
    (hπ : P.IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ u)) :
    polygonalDirectionalWrithe P u =
      (P.gaussCode hs hπ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).writhe := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D := P.gaussCode hs hπ b
  -- Step 1: Restrict the directional writhe sum to nonzero edge-pair terms and rewrite Gauss writhe
  -- over over-crossing visits.
  have hDwrithe := gaussCode_writhe_eq_sum_over D
  have hWsum : polygonalDirectionalWrithe P u =
      ∑ p : {p : Fin n × Fin n // polygonalEdgePairCrossingSign P u p.1 p.2 ≠ 0},
        polygonalEdgePairCrossingSign P u p.1.1 p.1.2 := by
    classical
    rw [polygonalDirectionalWrithe_apply, ← Fintype.sum_prod_type',
      ← Finset.sum_filter_ne_zero (Finset.univ : Finset (Fin n × Fin n)),
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  -- Step 2: Build the map from over-crossing visits to nonzero crossing edge pairs and prove
  -- bijectivity.
  let φ : {k : Fin (2 * ((P.doublePoints ℝ (Polygon.projAlong ℝ p₀ u)).ncard / 2)) //
        D.over k = true} →
      {p : Fin n × Fin n // polygonalEdgePairCrossingSign P u p.1 p.2 ≠ 0} :=
    fun k ↦ ⟨gaussCodeEdgePair hs hπ k.1, (gaussCode_over_visit_crossingData hs hπ k).2.1⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨⟨i, j⟩, hij⟩ ↦ ?_⟩
    · have hp : gaussCodeEdgePair hs hπ k₁.1 = gaussCodeEdgePair hs hπ k₂.1 :=
        congrArg Subtype.val h
      have hi : (gaussCodeEdgePair hs hπ k₁.1).1 = (gaussCodeEdgePair hs hπ k₂.1).1 :=
        congrArg Prod.fst hp
      have hc1 := (gaussCode_over_visit_crossingData hs hπ k₁).2.2
      have hc2 := (gaussCode_over_visit_crossingData hs hπ k₂).2.2
      rw [hp] at hc1
      have hfr : Int.fract (P.visitTime hs hπ k₁.1) = Int.fract (P.visitTime hs hπ k₂.1) := by
        have h0 := congrArg (fun f : Fin 3 → ℝ ↦ f 0) (hc1.symm.trans hc2)
        simpa only [Matrix.cons_val_zero] using h0
      have hbp : P.boundaryParam (P.visitTime hs hπ k₁.1) =
          P.boundaryParam (P.visitTime hs hπ k₂.1) := by
        rw [P.boundaryParam_eq_edgePath_edgeIndexAt (P.visitTime hs hπ k₁.1),
          P.boundaryParam_eq_edgePath_edgeIndexAt (P.visitTime hs hπ k₂.1)]
        change P.edgePath ℝ (gaussCodeEdgePair hs hπ k₁.1).1 (Int.fract (P.visitTime hs hπ k₁.1)) =
          P.edgePath ℝ (gaussCodeEdgePair hs hπ k₂.1).1 (Int.fract (P.visitTime hs hπ k₂.1))
        rw [hi, hfr]
      exact Subtype.ext ((Polygon.strictMono_visitTime hs hπ).injective (hs.injOn_boundaryParam
        (Polygon.mem_crossingTimes.mp (P.visitTime_mem_crossingTimes (hs := hs) (hπ := hπ) k₁.1)).1
        (Polygon.mem_crossingTimes.mp (P.visitTime_mem_crossingTimes (hs := hs) (hπ := hπ) k₂.1)).1
        hbp))
    · obtain ⟨k, hk⟩ := exists_over_visit_of_crossingSign_ne_zero hs hπ i j hij
      exact ⟨k, Subtype.ext hk⟩
  -- Step 3: Equate the two sums along `φ`.
  rw [hWsum, hDwrithe]
  exact (Fintype.sum_equiv (Equiv.ofBijective φ hbij) _ _
    fun k ↦ (gaussCode_over_visit_crossingData hs hπ k).1.symm).symm

/-- Spatial writhe of `P`, averaged uniformly over viewing directions on `S²`. -/
noncomputable def polygonalSpatialWrithe {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) : ℝ :=
  ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    (polygonalDirectionalWrithe P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Functional characterization of `polygonalSpatialWrithe`. -/
theorem polygonalSpatialWrithe_def {n : ℕ} :
    (polygonalSpatialWrithe : Polygon (EuclideanSpace ℝ (Fin 3)) n → ℝ) = fun P ↦
      ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (polygonalDirectionalWrithe P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Pointwise integral formula for `polygonalSpatialWrithe`. -/
@[grind =] theorem polygonalSpatialWrithe_apply {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    polygonalSpatialWrithe P = ∫ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (polygonalDirectionalWrithe P (u : EuclideanSpace ℝ (Fin 3)) : ℝ)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by rfl

private theorem integrable_polygonalEdgePairCrossingSign {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    Integrable (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (polygonalEdgePairCrossingSign P (u : EuclideanSpace ℝ (Fin 3)) i j : ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ := TauCeti.Probability.uniformSphereMeasure E3
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Spos : Set ↥(Metric.sphere (0 : E3) 1) := {u |
    0 < (P.crossingMatrix b (u : E3) i j).det ∧
    P.crossingCoordinates b (u : E3) i j 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
    P.crossingCoordinates b (u : E3) i j 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    0 < P.crossingCoordinates b (u : E3) i j 2}
  let Sneg : Set ↥(Metric.sphere (0 : E3) 1) := {u |
    (P.crossingMatrix b (u : E3) i j).det < 0 ∧
    P.crossingCoordinates b (u : E3) i j 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
    P.crossingCoordinates b (u : E3) i j 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    0 < P.crossingCoordinates b (u : E3) i j 2}
  have hopen : ∀ (sgn : ℝ) (u : ↥(Metric.sphere (0 : E3) 1)),
      (sgn * (P.crossingMatrix b (u : E3) i j).det > 0) →
      P.crossingCoordinates b (u : E3) i j 0 ∈ Set.Ioo (0 : ℝ) 1 →
      P.crossingCoordinates b (u : E3) i j 1 ∈ Set.Ioo (0 : ℝ) 1 →
      0 < P.crossingCoordinates b (u : E3) i j 2 →
      ∀ᶠ v : ↥(Metric.sphere (0 : E3) 1) in 𝓝 u,
        sgn * (P.crossingMatrix b (v : E3) i j).det > 0 ∧
        P.crossingCoordinates b (v : E3) i j 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
        P.crossingCoordinates b (v : E3) i j 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < P.crossingCoordinates b (v : E3) i j 2 := fun sgn u hsd hs ht ha ↦ by
    have hdet_ne : (P.crossingMatrix b (u : E3) i j).det ≠ 0 := by
      intro hz; simp [hz] at hsd
    have hev := Polygon.eventually_crossingCoordinates_mem_and_sign_eq b
      (P := fun _ ↦ P) (d := Subtype.val) continuousAt_const continuousAt_const
      continuousAt_const continuousAt_const continuous_subtype_val.continuousAt
      hdet_ne hs ht ha.ne'
    filter_upwards [hev] with v ⟨_, hvs, hvt, hva, hvb⟩
    have hvb' : SignType.sign (P.crossingMatrix b (v : E3) i j).det =
        SignType.sign (P.crossingMatrix b (u : E3) i j).det := by
      simpa only [← Polygon.det_crossingMatrix] using hvb
    have ha_pos : 0 < P.crossingCoordinates b (v : E3) i j 2 := by
      rw [sign_pos ha] at hva
      exact sign_eq_one_iff.mp hva
    have hdet_same : 0 < sgn * (P.crossingMatrix b (v : E3) i j).det := by
      rcases lt_or_gt_of_ne hdet_ne with hdn | hdp
      · rw [sign_neg hdn] at hvb'
        have hlt : (P.crossingMatrix b (v : E3) i j).det < 0 := sign_eq_neg_one_iff.mp hvb'
        nlinarith
      · rw [sign_pos hdp] at hvb'
        have hgt : 0 < (P.crossingMatrix b (v : E3) i j).det := sign_eq_one_iff.mp hvb'
        nlinarith
    exact ⟨hdet_same, hvs, hvt, ha_pos⟩
  have hm1 : MeasurableSet Spos := (isOpen_iff_mem_nhds.2 fun u hu ↦ by
    rcases hu with ⟨hd, hs, ht, ha⟩
    filter_upwards [hopen 1 u (by linarith) hs ht ha] with v hv
    exact ⟨by linarith [hv.1], hv.2⟩).measurableSet
  have hm2 : MeasurableSet Sneg := (isOpen_iff_mem_nhds.2 fun u hu ↦ by
    rcases hu with ⟨hd, hs, ht, ha⟩
    filter_upwards [hopen (-1) u (by linarith) hs ht ha] with v hv
    exact ⟨by linarith [hv.1], hv.2⟩).measurableSet
  have hfun : (fun u : ↥(Metric.sphere (0 : E3) 1) ↦
      (polygonalEdgePairCrossingSign P (u : E3) i j : ℝ)) =
      fun u ↦ Spos.indicator (fun _ ↦ (1 : ℝ)) u - Sneg.indicator (fun _ ↦ (1 : ℝ)) u := by
    ext u; simp only [polygonalEdgePairCrossingSign]
    by_cases hcond : (P.crossingMatrix b (u : E3) i j).det ≠ 0 ∧
        P.crossingCoordinates b (u : E3) i j 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
        P.crossingCoordinates b (u : E3) i j 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < P.crossingCoordinates b (u : E3) i j 2
    · rcases lt_or_gt_of_ne hcond.1 with hdn | hdp
      · have hu1 : u ∉ Spos := fun h ↦ by linarith [h.1]
        have hu2 : u ∈ Sneg := ⟨hdn, hcond.2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          Set.indicator_of_notMem hu1, Set.indicator_of_mem hu2, sign_neg hdn]
        norm_num
      · have hu1 : u ∈ Spos := ⟨hdp, hcond.2⟩
        have hu2 : u ∉ Sneg := fun h ↦ by linarith [h.1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2, sign_pos hdp]
        norm_num
    · have hu1 : u ∉ Spos := fun h ↦ hcond ⟨h.1.ne', h.2⟩
      have hu2 : u ∉ Sneg := fun h ↦ hcond ⟨h.1.ne, h.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu2]
      norm_num
  rw [hfun]
  exact ((integrable_indicator_iff hm1).2 (integrableOn_const (hs := measure_ne_top μ Spos))).sub
    ((integrable_indicator_iff hm2).2 (integrableOn_const (hs := measure_ne_top μ Sneg)))

/-- Directional polygonal writhe is integrable with respect to the uniform measure on `S²`. -/
@[fun_prop]
theorem integrable_polygonalDirectionalWrithe {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    Integrable (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (polygonalDirectionalWrithe P (u : EuclideanSpace ℝ (Fin 3)) : ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  simp only [polygonalDirectionalWrithe_apply, Int.cast_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_polygonalEdgePairCrossingSign P i j

/-- Orientation-reversal invariance of spatial polygonal writhe. -/
@[simp, grind =] theorem polygonalSpatialWrithe_reverse {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    polygonalSpatialWrithe P.reverse = polygonalSpatialWrithe P := by
  simp only [polygonalSpatialWrithe_apply, polygonalDirectionalWrithe_reverse]

/-- Equivariance of spatial polygonal writhe under linear isometric equivalences of `ℝ³`. -/
theorem polygonalSpatialWrithe_map_linearIsometryEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    polygonalSpatialWrithe (P.map e) =
      (((SignType.sign (LinearMap.det e.toLinearMap) : SignType) : ℤ) : ℝ) *
        polygonalSpatialWrithe P := by
  let E3 := EuclideanSpace ℝ (Fin 3); let μ := TauCeti.Probability.uniformSphereMeasure E3
  let φ : ↥(Metric.sphere (0 : E3) 1) → ↥(Metric.sphere (0 : E3) 1) :=
    Subtype.map e fun x hx ↦ by simpa using hx
  have hmeas : AEMeasurable φ μ :=
    ((e.continuous.comp continuous_subtype_val).subtype_mk
      (fun x ↦ by simp)).measurable.aemeasurable
  have heq : polygonalSpatialWrithe (P.map e) =
      ∫ v : ↥(Metric.sphere (0 : E3) 1),
        (polygonalDirectionalWrithe (P.map e) (v : E3) : ℝ) ∂(μ.map φ) := by
    rw [polygonalSpatialWrithe_apply, LinearIsometryEquiv.map_uniformSphereMeasure]
  rw [heq, integral_map hmeas (by
    rw [LinearIsometryEquiv.map_uniformSphereMeasure]
    exact (integrable_polygonalDirectionalWrithe (P.map e)).aestronglyMeasurable)]
  simp_rw [show ∀ u : ↥(Metric.sphere (0 : E3) 1), (φ u : E3) = e (u : E3) from fun _ ↦ rfl,
    polygonalDirectionalWrithe_map_linearIsometryEquiv, Int.cast_mul, integral_const_mul]
  rfl

/-- Reflection antisymmetry of spatial polygonal writhe under central inversion `x ↦ -x` in `ℝ³`. -/
@[simp, grind =] theorem polygonalSpatialWrithe_map_neg {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 3)) n) :
    polygonalSpatialWrithe (P.map (-·)) = -polygonalSpatialWrithe P := by
  simp only [polygonalSpatialWrithe_apply, polygonalDirectionalWrithe_map_neg, Int.cast_neg,
    integral_neg]

/-- On any reflection-symmetric random polygon ensemble, the expected spatial writhe vanishes. -/
theorem expected_polygonalSpatialWrithe_eq_zero_of_symmetric_ensemble {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (P : Ω → Polygon (EuclideanSpace ℝ (Fin 3)) n)
    (R : Ω → Ω) (hR : AEMeasurable R ν)
    (hP : ∀ ω, P (R ω) = (P ω).map (-·))
    (hint : Integrable (fun ω ↦ polygonalSpatialWrithe (P ω)) ν)
    (hsym : ν.map R = ν) :
    ∫ ω, polygonalSpatialWrithe (P ω) ∂ν = 0 := by
  have heq : ∫ ω, polygonalSpatialWrithe (P ω) ∂ν =
      ∫ ω, polygonalSpatialWrithe (P (R ω)) ∂ν := by
    conv_lhs => rw [← hsym]
    rw [integral_map hR (hsym.symm ▸ hint.aestronglyMeasurable)]
  have hneg : ∫ ω, polygonalSpatialWrithe (P (R ω)) ∂ν =
      -∫ ω, polygonalSpatialWrithe (P ω) ∂ν := by
    simp_rw [hP, polygonalSpatialWrithe_map_neg, integral_neg]
  linarith

end Writhe

/-! ### Explicit Six-Stick Simple Trefoil Witness -/

private def sixStickVertZ : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 1], ![0, 3, -1], ![-1, -2, 1], ![2, 0, -1], ![-1, 2, 1], ![-3, -1, -1]]

private def sixStickEdgeZ (i : Fin 6) (k : Fin 3) : ℤ :=
  sixStickVertZ (finRotate 6 i) k - sixStickVertZ i k

private noncomputable def sixStickPoly : Polygon (EuclideanSpace ℝ (Fin 3)) 6 :=
  ⟨fun i ↦ WithLp.toLp 2 ![sixStickVertZ i 0, sixStickVertZ i 1, sixStickVertZ i 2]⟩

private theorem sixStickPoly_isSimple : sixStickPoly.IsSimple ℝ := by
  refine ⟨fun i ↦ ?_, fun i j x hij ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩ ↦ ?_⟩
  · fin_cases i <;> intro h <;>
      have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h <;>
      norm_num [sixStickPoly, sixStickVertZ] at hz
  · have hxy := hxs.trans hxt.symm
    suffices hstep : ∀ a b : Fin 6, a < b →
        ∀ (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
        sixStickPoly.edgePath ℝ a u = sixStickPoly.edgePath ℝ b v →
        (b = finRotate 6 a ∧ sixStickPoly.edgePath ℝ a u = sixStickPoly b) ∨
        (a = finRotate 6 b ∧ sixStickPoly.edgePath ℝ a u = sixStickPoly a) by
      rcases lt_or_gt_of_ne hij with h | h
      · rcases hstep i j h s t hs ht hxy with ⟨hrot, hpt⟩ | ⟨hrot, hpt⟩
        · exact Or.inl ⟨hrot, hxs.symm.trans hpt⟩
        · exact Or.inr ⟨hrot, hxs.symm.trans hpt⟩
      · rcases hstep j i h t s ht hs hxy.symm with ⟨hrot, hpt⟩ | ⟨hrot, hpt⟩
        · exact Or.inr ⟨hrot, hxt.symm.trans hpt⟩
        · exact Or.inl ⟨hrot, hxt.symm.trans hpt⟩
    clear! i j x hij s t hs ht hxs hxt hxy
    intro i j hij s t hs ht hxy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxy
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxy
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, sixStickPoly, sixStickVertZ] at h0 h1 h2
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (norm_num at h0 h1 h2; exfalso; linarith [hs.1, hs.2, ht.1, ht.2])
      | (norm_num at h0 h1 h2; left; refine ⟨by decide, ?_⟩
         have hs1 : s = 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
         simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hs1])
      | (norm_num at h0 h1 h2; right; refine ⟨by decide, ?_⟩
         have hs0 : s = 0 := by linarith [hs.1, hs.2, ht.1, ht.2]
         simp [Polygon.edgePath, AffineMap.lineMap_apply_module, hs0])

/-- Explicit six-stick simple polygon representing a trefoil knot. -/
noncomputable def sixStickTrefoil : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨6, sixStickPoly, sixStickPoly_isSimple⟩

/-- The explicit six-stick trefoil has `6` vertices. -/
theorem sixStickTrefoil_numVertices : sixStickTrefoil.numVertices = 6 := by rfl

private def sixStickCerts : List (Fin 6 → ℕ) :=
  [![1, 1, 1, 1, 1, 1], ![20, 0, 29, 25, 16, 0], ![37, 29, 0, 10, 18, 0],
   ![25, 25, 10, 0, 10, 0], ![8, 16, 18, 10, 0, 0], ![12, 0, 0, 14, 31, 29],
   ![20, 0, 14, 0, 19, 25], ![22, 14, 0, 0, 2, 10]]

private theorem sixStick_farkas : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (if b0 && !b1 then 1 else 0) + (if b1 && !b2 then 1 else 0) +
      (if b2 && !b3 then 1 else 0) + (if b3 && !b4 then 1 else 0) +
      (if b4 && !b5 then 1 else 0) + (if b5 && !b0 then 1 else 0) ≤ 1 →
    ∃ c ∈ sixStickCerts,
      (0 < c 0 + c 1 + c 2 + c 3 + c 4 + c 5) ∧
      (∑ i : Fin 6, (c i : ℤ) * (if ![b0, b1, b2, b3, b4, b5] i then 1 else -1) *
        sixStickEdgeZ i 0 = 0) ∧
      (∑ i : Fin 6, (c i : ℤ) * (if ![b0, b1, b2, b3, b4, b5] i then 1 else -1) *
        sixStickEdgeZ i 1 = 0) ∧
      (∑ i : Fin 6, (c i : ℤ) * (if ![b0, b1, b2, b3, b4, b5] i then 1 else -1) *
        sixStickEdgeZ i 2 = 0) := by
  decide

private theorem polyEdgeVec_sixStick (i : Fin 6) :
    polyEdgeVec sixStickPoly i = WithLp.toLp 2
      ![(sixStickEdgeZ i 0 : ℝ), (sixStickEdgeZ i 1 : ℝ), (sixStickEdgeZ i 2 : ℝ)] := by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [polyEdgeVec_apply, sixStickPoly, sixStickEdgeZ, sixStickVertZ] <;> norm_num

/-- The explicit six-stick trefoil polygon has exact polygonal bridge count `2`. -/
theorem sixStickTrefoil_bridgeCount_eq_two :
    polygonalBridgeCount sixStickTrefoil.toPolygon = 2 := by
  change polygonalBridgeCount sixStickPoly = 2
  refine le_antisymm ?_ ?_
  · -- Step 1: Upper bound via the explicit generic direction `(1, 0, 0)`.
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have hu0 : u ≠ 0 := by intro h; simpa [u] using congrArg (fun v ↦ v 0) h
    have hu_dots : ∀ i : Fin 6, ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ =
        ![(-1 : ℝ), -1, 3, -3, -2, 4] i := fun i ↦ by
      rw [polyEdgeVec_sixStick, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> norm_num [u, sixStickEdgeZ, sixStickVertZ]
    have hgen : IsGenericHeightDir sixStickPoly u := (isGenericHeightDir_iff _ _).mpr fun i ↦ by
      fin_cases i <;> rw [hu_dots] <;> norm_num
    refine (polygonalBridgeCount_le_of_isGeneric hu0 hgen).trans_eq ?_
    classical rw [polygonalLocalMaxCount_eq_card]
    trans ({2, 5} : Finset (Fin 6)).card
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i <;> rw [hu_dots, hu_dots] <;> norm_num
    · decide
  · -- Step 2: Lower bound via Farkas certificates excluding `≤ 1` local maxima for every
    -- generic direction.
    rw [polygonalBridgeCount_def]
    refine le_csInf ⟨_, WithLp.toLp 2 ![1, 0, 0], ?_, (isGenericHeightDir_iff _ _).mpr ?_, rfl⟩ ?_
    · intro h; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    · intro i; rw [polyEdgeVec_sixStick, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> norm_num [sixStickEdgeZ, sixStickVertZ]
    rintro k ⟨u, _, hu, rfl⟩
    rw [isGenericHeightDir_iff] at hu
    by_contra hlt
    have hle1 : polygonalLocalMaxCount sixStickPoly u ≤ 1 := by omega
    classical rw [polygonalLocalMaxCount_eq_card] at hle1
    let b : Fin 6 → Bool := fun i ↦ decide (0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ)
    have hcard_eq : (Finset.univ.filter fun i : Fin 6 ↦
        0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ ∧
        ⟪polyEdgeVec sixStickPoly (finRotate 6 i), u⟫_ℝ < 0).card =
        (if b 0 && !b 1 then 1 else 0) + (if b 1 && !b 2 then 1 else 0) +
        (if b 2 && !b 3 then 1 else 0) + (if b 3 && !b 4 then 1 else 0) +
        (if b 4 && !b 5 then 1 else 0) + (if b 5 && !b 0 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_six]
      have hpt : ∀ i : Fin 6,
          (if 0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ ∧
              ⟪polyEdgeVec sixStickPoly (finRotate 6 i), u⟫_ℝ < 0 then 1 else 0) =
          (if b i && !b (finRotate 6 i) then 1 else 0) := fun i ↦ by
        dsimp only [b]
        by_cases h1 : 0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ
        · by_cases h2 : 0 < ⟪polyEdgeVec sixStickPoly (finRotate 6 i), u⟫_ℝ
          · have hng : ¬ ⟪polyEdgeVec sixStickPoly (finRotate 6 i), u⟫_ℝ < 0 := h2.not_gt
            simp only [h1, h2, hng, decide_true, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, and_false, ↓reduceIte]
          · have hlt2 : ⟪polyEdgeVec sixStickPoly (finRotate 6 i), u⟫_ℝ < 0 :=
              lt_of_le_of_ne (not_lt.mp h2) (hu _)
            simp only [h1, h2, hlt2, decide_true, decide_false, Bool.not_false,
              Bool.and_self, and_self, ↓reduceIte]
        · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte]
      simp_rw [hpt]; rfl
    obtain ⟨c, _, hcpos, hcx, hcy, hcz⟩ := sixStick_farkas (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
      (hcard_eq ▸ hle1)
    let sgn : Fin 6 → ℝ := fun i ↦ if ![b 0, b 1, b 2, b 3, b 4, b 5] i then 1 else -1
    have hs_pos : ∀ i : Fin 6, 0 < sgn i * ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ := fun i ↦ by
      have hbi : ![b 0, b 1, b 2, b 3, b 4, b 5] i = b i := by fin_cases i <;> rfl
      dsimp only [sgn, b] at *; rw [hbi]
      by_cases hi : 0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ
      · have hd : decide (0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ) = true :=
          decide_eq_true_eq.mpr hi
        rw [hd]; simp only [↓reduceIte, one_mul]; exact hi
      · have hlt_i : ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ < 0 :=
          lt_of_le_of_ne (not_lt.mp hi) (hu i)
        have hd : decide (0 < ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ) = false :=
          decide_eq_false_iff_not.mpr hi
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hpos_sum : 0 < ∑ i : Fin 6, (c i : ℝ) *
        (sgn i * ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ) := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hs_pos i).le) ?_
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 6, 0 < c i := by
        by_contra h0; push Not at h0; simp [Nat.le_zero.mp (h0 _)] at hcpos
      exact ⟨i₀, Finset.mem_univ i₀, mul_pos (Nat.cast_pos.mpr hi₀) (hs_pos i₀)⟩
    have hzero_sum : ∑ i : Fin 6, (c i : ℝ) *
        (sgn i * ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ) = 0 := by
      have hexp : ∀ i : Fin 6,
          (c i : ℝ) * (sgn i * ⟪polyEdgeVec sixStickPoly i, u⟫_ℝ) =
          ((c i : ℤ) * (if ![b 0, b 1, b 2, b 3, b 4, b 5] i then 1 else -1) *
            sixStickEdgeZ i 0 : ℤ) * u 0 +
          ((c i : ℤ) * (if ![b 0, b 1, b 2, b 3, b 4, b 5] i then 1 else -1) *
            sixStickEdgeZ i 1 : ℤ) * u 1 +
          ((c i : ℤ) * (if ![b 0, b 1, b 2, b 3, b 4, b 5] i then 1 else -1) *
            sixStickEdgeZ i 2 : ℤ) * u 2 := fun i ↦ by
        rw [polyEdgeVec_sixStick, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, sgn, Int.cast_mul]
        cases ![b 0, b 1, b 2, b 3, b 4, b 5] i <;> simp <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum]
      rw [hcx, hcy, hcz]; norm_num
    linarith

private def sixStickDetZ (i j : Fin 6) : ℤ :=
  sixStickEdgeZ i 0 * sixStickEdgeZ j 1 - sixStickEdgeZ i 1 * sixStickEdgeZ j 0

private def sixStickN0 (i j : Fin 6) : ℤ :=
  (sixStickVertZ j 0 - sixStickVertZ i 0) * sixStickEdgeZ j 1 -
    (sixStickVertZ j 1 - sixStickVertZ i 1) * sixStickEdgeZ j 0

private def sixStickN1 (i j : Fin 6) : ℤ :=
  -sixStickEdgeZ i 0 * (sixStickVertZ j 1 - sixStickVertZ i 1) +
    sixStickEdgeZ i 1 * (sixStickVertZ j 0 - sixStickVertZ i 0)

private def sixStickN2 (i j : Fin 6) : ℤ :=
  sixStickDetZ i j * (sixStickVertZ i 2 - sixStickVertZ j 2) +
    sixStickN0 i j * sixStickEdgeZ i 2 - sixStickN1 i j * sixStickEdgeZ j 2

private theorem sixStickDetZ_ne_zero : ∀ i j : Fin 6, i ≠ j → sixStickDetZ i j ≠ 0 := by decide

private theorem sixStickWritheZ_sum :
    (∑ i : Fin 6, ∑ j : Fin 6,
      if decide (i ≠ j) ∧ decide (0 < sixStickN0 i j * sixStickDetZ i j ∧
          sixStickN0 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
        decide (0 < sixStickN1 i j * sixStickDetZ i j ∧
          sixStickN1 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
        decide (0 < sixStickN2 i j * sixStickDetZ i j) then
        (if 0 < sixStickDetZ i j then (1 : ℤ) else -1) else 0) = 3 := by
  decide

private theorem int_div_mem_Ioo_iff {n d : ℤ} (hd : (d : ℝ) ≠ 0) :
    ((n : ℝ) / d ∈ Set.Ioo (0 : ℝ) 1) ↔ (0 < n * d ∧ n * d < d * d) := by
  rw [Set.mem_Ioo, show (n : ℝ) / d = (n * d : ℤ) / (d * d : ℤ) by push_cast; field_simp [hd]]
  have hd2 : (0 : ℝ) < ((d * d : ℤ) : ℝ) := by push_cast; nlinarith [sq_pos_iff.mpr hd]
  rw [lt_div_iff₀ hd2, div_lt_iff₀ hd2, zero_mul, one_mul]
  norm_cast

private theorem int_div_pos_iff {n d : ℤ} (hd : (d : ℝ) ≠ 0) :
    (0 : ℝ) < (n : ℝ) / d ↔ 0 < n * d := by
  rw [show (n : ℝ) / d = (n * d : ℤ) / (d * d : ℤ) by push_cast; field_simp [hd]]
  have hd2 : (0 : ℝ) < ((d * d : ℤ) : ℝ) := by push_cast; nlinarith [sq_pos_iff.mpr hd]
  rw [lt_div_iff₀ hd2, zero_mul]; norm_cast

private theorem sixStickPoly_directionalWrithe_z :
    polygonalDirectionalWrithe sixStickPoly (WithLp.toLp 2 ![0, 0, 1]) = 3 := by
  let P : Polygon (EuclideanSpace ℝ (Fin 3)) 6 := sixStickPoly
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet_val : ∀ i j : Fin 6, (P.crossingMatrix b u i j).det = (sixStickDetZ i j : ℝ) :=
    fun i j ↦ by
      rw [Polygon.det_crossingMatrix, Module.Basis.det_apply, Matrix.det_fin_three]
      simp only [b, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis,
        PiLp.basisFun_repr, P, sixStickPoly, sixStickEdgeZ, u, vsub_eq_sub, sixStickDetZ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, PiLp.sub_apply]
      push_cast; ring
  have heach : ∀ i j : Fin 6, polygonalEdgePairCrossingSign P u i j =
      if decide (i ≠ j) ∧ decide (0 < sixStickN0 i j * sixStickDetZ i j ∧
          sixStickN0 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
        decide (0 < sixStickN1 i j * sixStickDetZ i j ∧
          sixStickN1 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
        decide (0 < sixStickN2 i j * sixStickDetZ i j) then
        (if 0 < sixStickDetZ i j then (1 : ℤ) else -1) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hd0 : (P.crossingMatrix b u i i).det = 0 := by
        rw [hdet_val, sixStickDetZ]; push_cast; ring
      dsimp only [b] at hd0
      simp [polygonalEdgePairCrossingSign, hd0]
    · have hDz : sixStickDetZ i j ≠ 0 := sixStickDetZ_ne_zero i j hij
      have hDr : (sixStickDetZ i j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDz
      have hdet : (P.crossingMatrix b u i j).det ≠ 0 := hdet_val i j ▸ hDr
      let c_sol : Fin 3 → ℝ :=
        ![(sixStickN0 i j : ℝ) / sixStickDetZ i j,
          (sixStickN1 i j : ℝ) / sixStickDetZ i j,
          (sixStickN2 i j : ℝ) / sixStickDetZ i j]
      have hcoords : P.crossingCoordinates b u i j = c_sol := by
        refine (Polygon.crossingCoordinates_eq_iff hdet c_sol).mpr ?_
        have he : ∀ k : Fin 3, ∀ a : Fin 6,
            (sixStickVertZ (finRotate 6 a) k : ℝ) - sixStickVertZ a k = sixStickEdgeZ a k :=
          fun k a ↦ by simp [sixStickEdgeZ]
        ext k; fin_cases k <;> dsimp <;>
          simp only [Polygon.edgePath, AffineMap.lineMap_apply_module,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            c_sol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, u, P, sixStickPoly]
        · have hx : (sixStickN0 i j : ℝ) * sixStickEdgeZ i 0 -
              (sixStickN1 i j : ℝ) * sixStickEdgeZ j 0 =
              (sixStickDetZ i j : ℝ) * (sixStickVertZ j 0 - sixStickVertZ i 0) := by
            simp only [sixStickN0, sixStickN1, sixStickDetZ, sixStickEdgeZ]; push_cast; ring
          field_simp [hDr]
          rw [← he 0 i, ← he 0 j] at hx; linarith
        · have hy : (sixStickN0 i j : ℝ) * sixStickEdgeZ i 1 -
              (sixStickN1 i j : ℝ) * sixStickEdgeZ j 1 =
              (sixStickDetZ i j : ℝ) * (sixStickVertZ j 1 - sixStickVertZ i 1) := by
            simp only [sixStickN0, sixStickN1, sixStickDetZ, sixStickEdgeZ]; push_cast; ring
          field_simp [hDr]
          rw [← he 1 i, ← he 1 j] at hy; linarith
        · have hz : (sixStickN0 i j : ℝ) * sixStickEdgeZ i 2 -
              (sixStickN1 i j : ℝ) * sixStickEdgeZ j 2 - (sixStickN2 i j : ℝ) =
              (sixStickDetZ i j : ℝ) * (sixStickVertZ j 2 - sixStickVertZ i 2) := by
            simp only [sixStickN2]; push_cast; ring
          field_simp [hDr]
          rw [← he 2 i, ← he 2 j] at hz; linarith
      have hc0 : P.crossingCoordinates b u i j 0 ∈ Set.Ioo (0 : ℝ) 1 ↔
          (0 < sixStickN0 i j * sixStickDetZ i j ∧
          sixStickN0 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) := by
        simpa [hcoords, c_sol] using int_div_mem_Ioo_iff hDr
      have hc1 : P.crossingCoordinates b u i j 1 ∈ Set.Ioo (0 : ℝ) 1 ↔
          (0 < sixStickN1 i j * sixStickDetZ i j ∧
          sixStickN1 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) := by
        simpa [hcoords, c_sol] using int_div_mem_Ioo_iff hDr
      have hc2 : 0 < P.crossingCoordinates b u i j 2 ↔
          0 < sixStickN2 i j * sixStickDetZ i j := by
        simpa [hcoords, c_sol] using int_div_pos_iff hDr
      have hdet_v := hdet_val i j
      dsimp only [b] at hdet_v hc0 hc1 hc2
      dsimp only [polygonalEdgePairCrossingSign]
      simp_rw [hdet_v, hc0, hc1, hc2]
      simp only [hij, ne_eq, not_false_eq_true, decide_true, true_and, decide_eq_true_eq]
      by_cases hc : (0 < sixStickN0 i j * sixStickDetZ i j ∧
          sixStickN0 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
          (0 < sixStickN1 i j * sixStickDetZ i j ∧
          sixStickN1 i j * sixStickDetZ i j < sixStickDetZ i j * sixStickDetZ i j) ∧
          0 < sixStickN2 i j * sixStickDetZ i j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hDr, hc⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        rcases lt_or_gt_of_ne hDz with hDn | hDp
        · simp [hDn.not_gt, sign_neg (Int.cast_lt_zero.mpr hDn)]
        · simp [hDp]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hc,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc]
  rw [polygonalDirectionalWrithe_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ heach i j).trans
    sixStickWritheZ_sum

/-- Minimal stick number witness for the six-stick trefoil: it has `6` vertices, bridge count `2`,
vertical directional writhe `3`, and exact stick number `6` whenever its bridge number is at least
`2`. -/
theorem sixStickTrefoil_minimalStickNumber_bound :
    sixStickTrefoil.numVertices = 6 ∧
    polygonalStickNumber sixStickTrefoil ≤ 6 ∧
    polygonalBridgeCount sixStickTrefoil.toPolygon = 2 ∧
    polygonalBridgeNumber sixStickTrefoil ≤ 2 ∧
    polygonalDirectionalWrithe sixStickTrefoil.toPolygon (WithLp.toLp 2 ![0, 0, 1]) = 3 ∧
    (2 ≤ polygonalBridgeNumber sixStickTrefoil → polygonalStickNumber sixStickTrefoil = 6) := by
  refine ⟨sixStickTrefoil_numVertices, polygonalStickNumber_le_numVertices sixStickTrefoil,
    sixStickTrefoil_bridgeCount_eq_two,
    (polygonalBridgeNumber_le_bridgeCount sixStickTrefoil).trans_eq
      sixStickTrefoil_bridgeCount_eq_two,
    sixStickPoly_directionalWrithe_z, fun h2 ↦
    le_antisymm (polygonalStickNumber_le_numVertices sixStickTrefoil)
      (six_le_polygonalStickNumber_of_two_le_bridgeNumber (by decide) h2)⟩

end PaperLib.KnotTheory.RandomKnot
