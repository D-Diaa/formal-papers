module

public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Euclidean Curl, Cylindrical Lifts, and Thin-Film Helicity Densities

This module develops 3D Euclidean vector calculus, cylindrical lifts, and thin-film Bloch and Néel
helicity densities on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`:

- **Partial derivatives and 3D Euclidean curl**: `EuclideanSpace.partialDeriv2`,
  `EuclideanSpace.partialDeriv3`, and `EuclideanSpace.euclideanCurl`, with `_def` and `@[simp]`
  coordinate evaluation lemmas and the cross-product identity
  `⟪euclideanCurl m x, v.cross w⟫ = ⟪fderiv ℝ m x v, w⟫ - ⟪fderiv ℝ m x w, v⟫`.
- **Cylindrical lifts and thin-film helicity densities**: `EuclideanSpace.cylindricalLift`,
  `EuclideanSpace.planarGradient`, `EuclideanSpace.planarDiv`, `EuclideanSpace.planarCurl`,
  `EuclideanSpace.blochHelicity`, and `EuclideanSpace.neelHelicity`, together with the quarter-turn
  Bloch–Néel correspondence.
- **Rotational symmetries and boundary vanishing**: simultaneous $\mathrm{SO}(3)$ invariance of
  `⟪m, euclideanCurl m⟫` (`EuclideanSpace.inner_curl_simultaneous_orthogonal`), a concrete
  spin-only rotation counterexample
  (`EuclideanSpace.exists_spinOnly_rotation_not_preserve_inner_curl`), simultaneous planar
  $\mathrm{SO}(2)$ invariance of `blochHelicity` (`EuclideanSpace.blochHelicity_simultaneous_so2`),
  simultaneous planar $\mathrm{O}(2)$ invariance of `neelHelicity`
  (`EuclideanSpace.neelHelicity_simultaneous_orthogonal`),
  and boundary vanishing when `v` is constant off a domain `S`
  (`EuclideanSpace.blochHelicity_eq_zero_of_eq_const_nhdsWithin`).

## Main declarations

- `EuclideanSpace.partialDeriv2`, `EuclideanSpace.partialDeriv3`, `EuclideanSpace.euclideanCurl`,
  `EuclideanSpace.planarGradient`, `EuclideanSpace.planarDiv`, `EuclideanSpace.planarCurl`,
  `EuclideanSpace.blochHelicity`, `EuclideanSpace.neelHelicity`, `EuclideanSpace.cylindricalLift`.
- `EuclideanSpace.inner_curl_simultaneous_orthogonal`,
  `EuclideanSpace.exists_spinOnly_rotation_not_preserve_inner_curl`,
  `EuclideanSpace.liftSO2`, `EuclideanSpace.blochHelicity_simultaneous_so2`,
  `EuclideanSpace.neelHelicity_simultaneous_orthogonal`,
  `EuclideanSpace.blochHelicity_eq_zero_of_eq_const_nhdsWithin`.
-/

public section

noncomputable section

open Real Matrix WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace EuclideanSpace

private lemma clm_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (L ∘ f) x = L.comp (fderiv ℝ f x) :=
  (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private lemma fderiv_comp_clm
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (L : E →L[ℝ] F) {x : E} (hf : DifferentiableAt ℝ f (L x)) :
    fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L :=
  (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv

section PartialDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin 2) → F` at `p`,
evaluated along the `i`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def partialDeriv2 (f : EuclideanSpace ℝ (Fin 2) → F) (i : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ f p (EuclideanSpace.basisFun (Fin 2) ℝ i)

/-- Definitional unfolding of `EuclideanSpace.partialDeriv2`. -/
theorem partialDeriv2_def (f : EuclideanSpace ℝ (Fin 2) → F) (i : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2 f i p = fderiv ℝ f p (EuclideanSpace.basisFun (Fin 2) ℝ i) := rfl

/-- Expanding the Fréchet derivative on `EuclideanSpace ℝ (Fin 2)` in partial derivatives. -/
theorem fderiv_apply_fin2 (f : EuclideanSpace ℝ (Fin 2) → F)
    (p w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f p w = w 0 • partialDeriv2 f 0 p + w 1 • partialDeriv2 f 1 p := by
  have hw : w = w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      w 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  nth_rw 1 [hw]
  simp only [map_add, map_smul, partialDeriv2_def]

/-- For a differentiable map into `EuclideanSpace ℝ (Fin n)`, the `j`-th component of
`partialDeriv2` equals `partialDeriv2` of the `j`-th scalar component function. -/
theorem partialDeriv2_apply_coord {n : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (i : Fin 2) (j : Fin n) :
    partialDeriv2 f i p j = partialDeriv2 (fun q ↦ f q j) i p := by
  have hcomp : (fun q ↦ f q j) = (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ f :=
    rfl
  rw [partialDeriv2_def, partialDeriv2_def, hcomp,
    clm_fderiv_comp (EuclideanSpace.proj j) hf, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj]

/-- The `i`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin 3) → F` at `x`,
evaluated along the `i`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def partialDeriv3 (f : EuclideanSpace ℝ (Fin 3) → F) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : F :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Definitional unfolding of `EuclideanSpace.partialDeriv3`. -/
theorem partialDeriv3_def (f : EuclideanSpace ℝ (Fin 3) → F) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 f i x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i) := rfl

/-- Expanding the Fréchet derivative on `EuclideanSpace ℝ (Fin 3)` in partial derivatives. -/
theorem fderiv_apply_fin3 (f : EuclideanSpace ℝ (Fin 3) → F)
    (x w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ f x w =
      w 0 • partialDeriv3 f 0 x + w 1 • partialDeriv3 f 1 x + w 2 • partialDeriv3 f 2 x := by
  have hw : w = w 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      w 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      w 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  nth_rw 1 [hw]
  simp only [map_add, map_smul, partialDeriv3_def]

/-- For a differentiable map into `EuclideanSpace ℝ (Fin n)`, the `j`-th component of
`partialDeriv3` equals `partialDeriv3` of the `j`-th scalar component function. -/
theorem partialDeriv3_apply_coord {n : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) (j : Fin n) :
    partialDeriv3 f i x j = partialDeriv3 (fun y ↦ f y j) i x := by
  have hcomp : (fun y ↦ f y j) = (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ f :=
    rfl
  rw [partialDeriv3_def, partialDeriv3_def, hcomp,
    clm_fderiv_comp (EuclideanSpace.proj j) hf, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj]

end PartialDerivatives

/-- The 3D Euclidean curl $\nabla \times m$ of a vector field
`m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` at `x`. -/
@[expose] def euclideanCurl (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![
    partialDeriv3 m 1 x 2 - partialDeriv3 m 2 x 1,
    partialDeriv3 m 2 x 0 - partialDeriv3 m 0 x 2,
    partialDeriv3 m 0 x 1 - partialDeriv3 m 1 x 0]

/-- Definitional unfolding of `EuclideanSpace.euclideanCurl`. -/
theorem euclideanCurl_def (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl m x = toLp 2 ![
      partialDeriv3 m 1 x 2 - partialDeriv3 m 2 x 1,
      partialDeriv3 m 2 x 0 - partialDeriv3 m 0 x 2,
      partialDeriv3 m 0 x 1 - partialDeriv3 m 1 x 0] := rfl

@[simp]
theorem euclideanCurl_apply_zero (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl m x 0 = partialDeriv3 m 1 x 2 - partialDeriv3 m 2 x 1 := rfl

@[simp]
theorem euclideanCurl_apply_one (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl m x 1 = partialDeriv3 m 2 x 0 - partialDeriv3 m 0 x 2 := rfl

@[simp]
theorem euclideanCurl_apply_two (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl m x 2 = partialDeriv3 m 0 x 1 - partialDeriv3 m 1 x 0 := rfl

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem cross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    (u.cross v) 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [EuclideanSpace.ofLp_cross, crossProduct]

@[simp]
theorem cross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    (u.cross v) 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [EuclideanSpace.ofLp_cross, crossProduct]

@[simp]
theorem cross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    (u.cross v) 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [EuclideanSpace.ofLp_cross, crossProduct]

/-- Pairing the 3D Euclidean curl with a cross product recovers the skew-symmetric part of the
Fréchet derivative: `⟪euclideanCurl m x, v.cross w⟫ = ⟪fderiv ℝ m x v, w⟫ - ⟪fderiv ℝ m x w, v⟫`. -/
theorem inner_euclideanCurl_cross (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanCurl m x, v.cross w⟫ = ⟪fderiv ℝ m x v, w⟫ - ⟪fderiv ℝ m x w, v⟫ := by
  rw [fderiv_apply_fin3 m x v, fderiv_apply_fin3 m x w,
    inner_fin3_eq, inner_fin3_eq, inner_fin3_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanCurl_apply_zero, euclideanCurl_apply_one, euclideanCurl_apply_two,
    cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The planar gradient $\nabla' f = (\partial_0 f, \partial_1 f)$ of a scalar function
`f : EuclideanSpace ℝ (Fin 2) → ℝ` at `p`. -/
@[expose] def planarGradient (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![partialDeriv2 f 0 p, partialDeriv2 f 1 p]

/-- Definitional unfolding of `EuclideanSpace.planarGradient`. -/
theorem planarGradient_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarGradient f p = toLp 2 ![partialDeriv2 f 0 p, partialDeriv2 f 1 p] := rfl

@[simp]
theorem planarGradient_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarGradient f p 0 = partialDeriv2 f 0 p := rfl

@[simp]
theorem planarGradient_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarGradient f p 1 = partialDeriv2 f 1 p := rfl

@[simp]
theorem planarGradient_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarGradient f p i = partialDeriv2 f i p := by
  fin_cases i <;> rfl

/-- The inner product with `planarGradient f p` computes the Fréchet derivative `fderiv ℝ f p`. -/
theorem inner_planarGradient (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p w : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarGradient f p, w⟫ = fderiv ℝ f p w := by
  rw [fderiv_apply_fin2 f p w, inner_fin2_eq, planarGradient_apply_zero, planarGradient_apply_one]
  simp only [smul_eq_mul]
  ring

/-- The planar divergence $\nabla' \cdot v = \partial_0 v_0 + \partial_1 v_1$ of a planar spin
field `v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` at `p`. -/
@[expose] def planarDiv (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1

/-- Definitional unfolding of `EuclideanSpace.planarDiv`. -/
theorem planarDiv_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarDiv v p = partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1 := rfl

@[simp]
theorem planarDiv_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarDiv v p = partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1 := rfl

/-- The planar curl
$\nabla' \times v = (\partial_1 v_2, -\partial_0 v_2, \partial_0 v_1 - \partial_1 v_0)$
of a planar spin field `v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` at `p`. -/
@[expose] def planarCurl (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![
    partialDeriv2 v 1 p 2,
    -partialDeriv2 v 0 p 2,
    partialDeriv2 v 0 p 1 - partialDeriv2 v 1 p 0]

/-- Definitional unfolding of `EuclideanSpace.planarCurl`. -/
theorem planarCurl_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarCurl v p = toLp 2 ![
      partialDeriv2 v 1 p 2,
      -partialDeriv2 v 0 p 2,
      partialDeriv2 v 0 p 1 - partialDeriv2 v 1 p 0] := rfl

@[simp]
theorem planarCurl_apply_zero (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarCurl v p 0 = partialDeriv2 v 1 p 2 := rfl

@[simp]
theorem planarCurl_apply_one (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarCurl v p 1 = -partialDeriv2 v 0 p 2 := rfl

@[simp]
theorem planarCurl_apply_two (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarCurl v p 2 = partialDeriv2 v 0 p 1 - partialDeriv2 v 1 p 0 := rfl

/-- The thin-film Bloch helicity density
$h_{\mathrm{Bloch}}(v) = \langle v, \nabla' \times v \rangle =
v_0 \partial_1 v_2 - v_1 \partial_0 v_2 + v_2(\partial_0 v_1 - \partial_1 v_0)$. -/
@[expose] def blochHelicity (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪v p, planarCurl v p⟫

/-- Definitional unfolding of `EuclideanSpace.blochHelicity`. -/
theorem blochHelicity_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    blochHelicity v p = ⟪v p, planarCurl v p⟫ := rfl

@[simp]
theorem blochHelicity_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    blochHelicity v p =
      v p 0 * partialDeriv2 v 1 p 2 - v p 1 * partialDeriv2 v 0 p 2 +
        v p 2 * (partialDeriv2 v 0 p 1 - partialDeriv2 v 1 p 0) := by
  rw [blochHelicity_def, inner_fin3_eq, planarCurl_apply_zero, planarCurl_apply_one,
    planarCurl_apply_two]
  ring

/-- The thin-film Néel helicity density
$h_{\mathrm{N\acute{e}el}}(v) = v_2(\partial_0 v_0 + \partial_1 v_1) -
(v_0 \partial_0 v_2 + v_1 \partial_1 v_2)$. -/
@[expose] def neelHelicity (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v p 2 * (partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1) -
    (v p 0 * partialDeriv2 v 0 p 2 + v p 1 * partialDeriv2 v 1 p 2)

/-- Definitional unfolding of `EuclideanSpace.neelHelicity`. -/
theorem neelHelicity_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    neelHelicity v p =
      v p 2 * (partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1) -
        (v p 0 * partialDeriv2 v 0 p 2 + v p 1 * partialDeriv2 v 1 p 2) := rfl

@[simp]
theorem neelHelicity_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    neelHelicity v p =
      v p 2 * (partialDeriv2 v 0 p 0 + partialDeriv2 v 1 p 1) -
        (v p 0 * partialDeriv2 v 0 p 2 + v p 1 * partialDeriv2 v 1 p 2) := rfl

/-- When `v` is differentiable at `p`, `neelHelicity v p` is written in terms of `planarDiv`
and `planarGradient (fun q ↦ v q 2) p`. -/
theorem neelHelicity_eq_of_differentiableAt
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v p) :
    neelHelicity v p =
      v p 2 * planarDiv v p -
        (v p 0 * planarGradient (fun q ↦ v q 2) p 0 +
          v p 1 * planarGradient (fun q ↦ v q 2) p 1) := by
  rw [neelHelicity_def, planarDiv_apply, planarGradient_apply_zero, planarGradient_apply_one,
    partialDeriv2_apply_coord hv 0 2, partialDeriv2_apply_coord hv 1 2]

/-- The cylindrical lift of `v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` to
`EuclideanSpace ℝ (Fin 3)`, sending `(x, y, z) ↦ v (x, y)`. -/
@[expose] def cylindricalLift (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v (toLp 2 ![x 0, x 1])

/-- Definitional unfolding of `EuclideanSpace.cylindricalLift`. -/
theorem cylindricalLift_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalLift v x = v (toLp 2 ![x 0, x 1]) := rfl

@[simp]
theorem cylindricalLift_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalLift v x = v (toLp 2 ![x 0, x 1]) := rfl

private def projFin3ToFin2LM :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := toLp 2 ![x 0, x 1]
  map_add' _ _ := by
    ext i
    fin_cases i <;> simp
  map_smul' _ _ := by
    ext i
    fin_cases i <;> simp

private def projFin3ToFin2CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap projFin3ToFin2LM

private lemma projFin3ToFin2CLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    projFin3ToFin2CLM x = toLp 2 ![x 0, x 1] :=
  congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) ↦ f x)
    (LinearMap.coe_toContinuousLinearMap' projFin3ToFin2LM)

private def embedFin2ToFin3CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p ↦ toLp 2 ![p 0, p 1, 0]
       map_add' := fun _ _ ↦ by
         ext i
         fin_cases i <;> simp
       map_smul' := fun c p ↦ by
         ext i
         fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

private lemma proj_comp_embed (p : EuclideanSpace ℝ (Fin 2)) :
    projFin3ToFin2CLM (embedFin2ToFin3CLM p) = p := by
  rw [projFin3ToFin2CLM_apply]
  ext i
  fin_cases i <;> rfl

/-- Smoothness of `v` on an open set `U2 ⊆ ℝ²` lifts to smoothness of `cylindricalLift v` on any
open set `U3 ⊆ ℝ³` projecting into `U2`. -/
theorem contDiffOn_cylindricalLift
    {U2 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {U3 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ x ∈ U3, toLp 2 ![x 0, x 1] ∈ U2)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiffOn ℝ ∞ v U2) :
    ContDiffOn ℝ ∞ (cylindricalLift v) U3 := by
  have hcomp : cylindricalLift v = v ∘ projFin3ToFin2CLM :=
    funext fun x ↦ congrArg v (projFin3ToFin2CLM_apply x).symm
  rw [hcomp]
  exact hv.comp projFin3ToFin2CLM.contDiff.contDiffOn fun x hx ↦ by
    rw [projFin3ToFin2CLM_apply]
    exact hU x hx

/-- The partial derivatives of `cylindricalLift v` match the planar partial derivatives of `v` in
the first two coordinates and vanish in the third coordinate. -/
theorem partialDeriv3_cylindricalLift
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    partialDeriv3 (cylindricalLift v) i x =
      match i with
      | 0 => partialDeriv2 v 0 (toLp 2 ![x 0, x 1])
      | 1 => partialDeriv2 v 1 (toLp 2 ![x 0, x 1])
      | 2 => 0 := by
  have hcomp_clm : cylindricalLift v = v ∘ projFin3ToFin2CLM :=
    funext fun y ↦ congrArg v (projFin3ToFin2CLM_apply y).symm
  have hf : fderiv ℝ (cylindricalLift v) x =
      (fderiv ℝ v (projFin3ToFin2CLM x)).comp projFin3ToFin2CLM := by
    rw [hcomp_clm]
    by_cases hv : DifferentiableAt ℝ v (projFin3ToFin2CLM x)
    · exact fderiv_comp_clm projFin3ToFin2CLM hv
    · have hnot : ¬ DifferentiableAt ℝ (v ∘ projFin3ToFin2CLM) x := by
        intro hdiff
        let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun p ↦
          embedFin2ToFin3CLM p + (x - embedFin2ToFin3CLM (projFin3ToFin2CLM x))
        have hs : DifferentiableAt ℝ s (projFin3ToFin2CLM x) :=
          embedFin2ToFin3CLM.differentiableAt.add (differentiableAt_const _)
        have hsx : s (projFin3ToFin2CLM x) = x := by
          simp [s]
        have hback : (v ∘ projFin3ToFin2CLM) ∘ s = v := by
          funext p
          simp only [Function.comp_apply, s, map_add, map_sub, proj_comp_embed]
          congr 1
          abel
        have hv' : DifferentiableAt ℝ v (projFin3ToFin2CLM x) := by
          rw [← hback]
          exact (hsx ▸ hdiff).comp (projFin3ToFin2CLM x) hs
        exact hv hv'
      rw [fderiv_zero_of_not_differentiableAt hv, fderiv_zero_of_not_differentiableAt hnot,
        ContinuousLinearMap.zero_comp]
  rw [partialDeriv3_def, hf, ContinuousLinearMap.comp_apply, projFin3ToFin2CLM_apply]
  have hp0 : projFin3ToFin2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext j
    fin_cases j <;> simp [projFin3ToFin2CLM_apply, EuclideanSpace.basisFun_apply]
  have hp1 : projFin3ToFin2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext j
    fin_cases j <;> simp [projFin3ToFin2CLM_apply, EuclideanSpace.basisFun_apply]
  have hp2 : projFin3ToFin2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    ext j
    fin_cases j <;> simp [projFin3ToFin2CLM_apply, EuclideanSpace.basisFun_apply]
  fin_cases i
  · exact congrArg (fderiv ℝ v (toLp 2 ![x 0, x 1])) hp0
  · exact congrArg (fderiv ℝ v (toLp 2 ![x 0, x 1])) hp1
  · change (fderiv ℝ v (toLp 2 ![x 0, x 1]))
      (projFin3ToFin2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = 0
    rw [hp2, map_zero]

/-- The 3D Euclidean curl of `cylindricalLift v` equals `planarCurl v` at the projected planar
point. -/
@[simp]
theorem euclideanCurl_cylindricalLift
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl (cylindricalLift v) x = planarCurl v (toLp 2 ![x 0, x 1]) := by
  ext i
  fin_cases i <;>
    simp [euclideanCurl, planarCurl, partialDeriv3_cylindricalLift]

/-- The 3D helicity density of `cylindricalLift v` equals `blochHelicity v` at the projected
planar point. -/
theorem inner_cylindricalLift_curl
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cylindricalLift v x, euclideanCurl (cylindricalLift v) x⟫ =
      blochHelicity v (toLp 2 ![x 0, x 1]) := by
  rw [cylindricalLift_apply, euclideanCurl_cylindricalLift, blochHelicity_def]

/-- Rotating the in-plane spin components by a quarter-turn `(v₀, v₁, v₂) ↦ (-v₁, v₀, v₂)`
transforms Bloch helicity density into Néel helicity density. -/
theorem blochHelicity_quarterTurn_eq_neelHelicity
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    blochHelicity (fun q ↦ toLp 2 ![-(v q 1), v q 0, v q 2]) p = neelHelicity v p := by
  let J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun u ↦ toLp 2 ![-(u 1), u 0, u 2]
         map_add' := fun _ _ ↦ by
           ext i
           fin_cases i <;> simp [add_comm]
         map_smul' := fun _ _ ↦ by
           ext i
           fin_cases i <;> simp } :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  have hJ : (fun q ↦ toLp 2 ![-(v q 1), v q 0, v q 2]) = J ∘ v := rfl
  have hf : ∀ i : Fin 2, partialDeriv2 (J ∘ v) i p = J (partialDeriv2 v i p) := by
    intro i
    by_cases hv : DifferentiableAt ℝ v p
    · rw [partialDeriv2_def, partialDeriv2_def, clm_fderiv_comp J hv,
        ContinuousLinearMap.comp_apply]
    · have hnot : ¬ DifferentiableAt ℝ (J ∘ v) p := by
        intro hdiff
        let Jinv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          LinearMap.toContinuousLinearMap
            ({ toFun := fun u ↦ toLp 2 ![u 1, -(u 0), u 2]
               map_add' := fun _ _ ↦ by
                 ext i
                 fin_cases i <;> simp [add_comm]
               map_smul' := fun _ _ ↦ by
                 ext i
                 fin_cases i <;> simp } :
              EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        have hcomp : Jinv ∘ (J ∘ v) = v := by
          funext q
          ext j
          fin_cases j <;> simp [J, Jinv]
        have hv' : DifferentiableAt ℝ v p := by
          rw [← hcomp]
          exact Jinv.differentiableAt.comp p hdiff
        exact hv hv'
      have hf1 : fderiv ℝ (J ∘ v) p = 0 := fderiv_zero_of_not_differentiableAt hnot
      have hf2 : fderiv ℝ v p = 0 := fderiv_zero_of_not_differentiableAt hv
      simp [partialDeriv2_def, hf1, hf2]
  rw [hJ, blochHelicity_apply, hf 0, hf 1, neelHelicity_def]
  simp only [Function.comp_apply, J, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma cross_basis_zero_one :
    (EuclideanSpace.basisFun (Fin 3) ℝ 0).cross (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma cross_basis_one_two :
    (EuclideanSpace.basisFun (Fin 3) ℝ 1).cross (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma cross_basis_two_zero :
    (EuclideanSpace.basisFun (Fin 3) ℝ 2).cross (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- An orientation-preserving linear isometry of `EuclideanSpace ℝ (Fin 3)` preserves the 3D
cross product. -/
theorem linearIsometryEquiv_cross
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    T (u.cross v) = (T u).cross (T v) := by
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : ∀ x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3),
      tripleProd x₀ x₁ x₂ = b.det ![x₀, x₁, x₂] := by
    intro x₀ x₁ x₂
    rw [tripleProd_eq_det, Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    fin_cases j <;> rfl
  refine ext_inner_left ℝ fun w ↦ ?_
  have h1 : ⟪w, T (u.cross v)⟫ = ⟪T.symm w, u.cross v⟫ := by
    rw [← T.inner_map_map (T.symm w) (u.cross v), T.apply_symm_apply]
  have h2 : ⟪T.symm w, u.cross v⟫ = tripleProd (T.symm w) u v := rfl
  have h3 : tripleProd w (T u) (T v) = ⟪w, (T u).cross (T v)⟫ := rfl
  rw [h1, h2, ← h3, hdet w (T u) (T v), hdet (T.symm w) u v]
  have hcomp : ![w, T u, T v] = T.toLinearMap ∘ ![T.symm w, u, v] := by
    ext i j
    fin_cases i <;> simp
  rw [hcomp, b.det_comp, hT, one_mul]

private lemma fderiv_conj_linearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (T : E' ≃ₗᵢ[ℝ] E') (m : E' → E') (x w : E') :
    fderiv ℝ (fun y ↦ T (m (T.symm y))) x w = T (fderiv ℝ m (T.symm x) (T.symm w)) := by
  let TL : E' →L[ℝ] E' := T.toContinuousLinearEquiv.toContinuousLinearMap
  let TR : E' →L[ℝ] E' := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hm_eq : (fun y ↦ T (m (T.symm y))) = TL ∘ m ∘ TR := rfl
  by_cases hm : DifferentiableAt ℝ m (T.symm x)
  · have h1 : DifferentiableAt ℝ (m ∘ TR) x := hm.comp x TR.differentiableAt
    have h2 : fderiv ℝ (TL ∘ (m ∘ TR)) x = TL.comp (fderiv ℝ (m ∘ TR) x) :=
      clm_fderiv_comp TL h1
    have h3 : fderiv ℝ (m ∘ TR) x = (fderiv ℝ m (TR x)).comp TR := fderiv_comp_clm TR hm
    rw [hm_eq, h2, h3]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ T (m (T.symm y))) x := by
      intro hdiff
      have hback : m = TR ∘ (fun y ↦ T (m (T.symm y))) ∘ TL := by
        funext y
        simp [TR, TL]
      have hm' : DifferentiableAt ℝ m (T.symm x) := by
        rw [hback]
        refine TR.differentiableAt.comp (T.symm x) ?_
        have hx' : TL (T.symm x) = x := by simp [TL]
        exact (hx' ▸ hdiff).comp (T.symm x) TL.differentiableAt
      exact hm hm'
    have hf1 : fderiv ℝ (fun y ↦ T (m (T.symm y))) x = 0 :=
      fderiv_zero_of_not_differentiableAt hnot
    have hf2 : fderiv ℝ m (T.symm x) = 0 :=
      fderiv_zero_of_not_differentiableAt hm
    simp [hf1, hf2]

/-- **Simultaneous $\mathrm{SO}(3)$ equivariance of 3D Euclidean curl**: for `T ∈ SO(3)`,
`euclideanCurl (fun y ↦ T (m (T.symm y))) x = T (euclideanCurl m (T.symm x))`. -/
theorem euclideanCurl_simultaneous_orthogonal
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl (fun y ↦ T (m (T.symm y))) x = T (euclideanCurl m (T.symm x)) := by
  have hT_symm : LinearMap.det T.symm.toLinearMap = 1 := by
    have hmul : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
        ext u
        simp
      rw [hid, LinearMap.det_id]
    rw [hT, one_mul] at hmul
    exact hmul
  have hcross : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪euclideanCurl (fun y ↦ T (m (T.symm y))) x, u.cross v⟫ =
        ⟪T (euclideanCurl m (T.symm x)), u.cross v⟫ := by
    intro u v
    rw [inner_euclideanCurl_cross, fderiv_conj_linearIsometryEquiv,
      fderiv_conj_linearIsometryEquiv]
    have h1 : ⟪T (fderiv ℝ m (T.symm x) (T.symm u)), v⟫ =
        ⟪fderiv ℝ m (T.symm x) (T.symm u), T.symm v⟫ := by
      rw [← T.inner_map_map _ (T.symm v), T.apply_symm_apply]
    have h2 : ⟪T (fderiv ℝ m (T.symm x) (T.symm v)), u⟫ =
        ⟪fderiv ℝ m (T.symm x) (T.symm v), T.symm u⟫ := by
      rw [← T.inner_map_map _ (T.symm u), T.apply_symm_apply]
    rw [h1, h2, ← inner_euclideanCurl_cross, ← linearIsometryEquiv_cross T.symm hT_symm u v,
      ← T.inner_map_map (euclideanCurl m (T.symm x)) (T.symm (u.cross v)), T.apply_symm_apply]
  ext i
  fin_cases i
  · have h := hcross (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2)
    rw [cross_basis_one_two, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.inner_basisFun_real] at h
    exact h
  · have h := hcross (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    rw [cross_basis_two_zero, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.inner_basisFun_real] at h
    exact h
  · have h := hcross (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
    rw [cross_basis_zero_one, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.inner_basisFun_real] at h
    exact h

/-- **Simultaneous $\mathrm{SO}(3)$ invariance of 3D helicity density**: for any
orientation-preserving linear isometry `T` of `EuclideanSpace ℝ (Fin 3)` (`det T = 1`),
`⟪T (m (T.symm x)), euclideanCurl (fun y ↦ T (m (T.symm y))) x⟫ =`
`⟪m (T.symm x), euclideanCurl m (T.symm x)⟫`. -/
theorem inner_curl_simultaneous_orthogonal
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪T (m (T.symm x)), euclideanCurl (fun y ↦ T (m (T.symm y))) x⟫ =
      ⟪m (T.symm x), euclideanCurl m (T.symm x)⟫ := by
  rw [euclideanCurl_simultaneous_orthogonal T hT m x, T.inner_map_map]

/-- Simultaneous $\mathrm{SO}(3)$ invariance evaluated at `T x`. -/
theorem inner_curl_simultaneous_orthogonal_apply
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : LinearMap.det T.toLinearMap = 1)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪T (m x), euclideanCurl (fun y ↦ T (m (T.symm y))) (T x)⟫ =
      ⟪m x, euclideanCurl m x⟫ := by
  simpa using inner_curl_simultaneous_orthogonal T hT m (T x)

/-- **Spin-only rotation counterexample**: rotating the target spin without transforming the
base coordinates does not preserve `⟪m, euclideanCurl m⟫`. Specifically, for
`m(x, y, z) = (-y, x, 1)` and the $90^\circ$ rotation `T(u₀, u₁, u₂) = (-u₁, u₀, u₂)`
(`det T = 1`), `⟪m 0, euclideanCurl m 0⟫ = 2` whereas `⟪T (m 0), euclideanCurl (T ∘ m) 0⟫ = 0`. -/
theorem exists_spinOnly_rotation_not_preserve_inner_curl :
    ∃ (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      LinearMap.det T.toLinearMap = 1 ∧ ContDiff ℝ ∞ m ∧
        ⟪T (m x), euclideanCurl (fun y ↦ T (m y)) x⟫ ≠ ⟪m x, euclideanCurl m x⟫ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Tlin : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ toLp 2 ![-(u 1), u 0, u 2]
      invFun := fun u ↦ toLp 2 ![u 1, -(u 0), u 2]
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp }
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearEquiv := Tlin
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [Tlin]
        ring }
  have hT : LinearMap.det T.toLinearMap = 1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hentry : ∀ i j : Fin 3,
        LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i := fun i j ↦ by
      simp [b, LinearMap.toMatrix_apply]
    simp [hentry, T, Tlin, EuclideanSpace.basisFun_apply]
  let mL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun u ↦ toLp 2 ![-(u 1), u 0, 0]
         map_add' := fun _ _ ↦ by
           ext i
           fin_cases i <;> simp [add_comm]
         map_smul' := fun _ _ ↦ by
           ext i
           fin_cases i <;> simp } :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  let c₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u ↦ mL u + c₀
  have hm_smooth : ContDiff ℝ ∞ m := mL.contDiff.add contDiff_const
  have hm_deriv : fderiv ℝ m 0 = mL := by
    have h1 := mL.hasFDerivAt.add (hasFDerivAt_const c₀ 0)
    have h2 : (fun u ↦ mL u + c₀) = (⇑mL + fun _ ↦ c₀) := rfl
    change fderiv ℝ (fun u ↦ mL u + c₀) 0 = mL
    rw [h2, h1.fderiv, add_zero]
  let TmL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.comp mL
  have hTm_deriv : fderiv ℝ (fun y ↦ T (m y)) 0 = TmL := by
    have h1 := (T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := m 0)).comp 0
      (mL.hasFDerivAt.add (hasFDerivAt_const c₀ 0))
    change fderiv ℝ (⇑T.toContinuousLinearEquiv.toContinuousLinearMap ∘ m) 0 = TmL
    rw [h1.fderiv, add_zero]
  refine ⟨T, m, 0, hT, hm_smooth, ?_⟩
  have hval1 : ⟪m 0, euclideanCurl m 0⟫ = 2 := by
    rw [inner_fin3_eq, euclideanCurl_apply_zero, euclideanCurl_apply_one, euclideanCurl_apply_two,
      partialDeriv3_def, partialDeriv3_def, partialDeriv3_def, hm_deriv]
    simp [m, mL, c₀, EuclideanSpace.basisFun_apply]
    ring
  have hval2 : ⟪T (m 0), euclideanCurl (fun y ↦ T (m y)) 0⟫ = 0 := by
    rw [inner_fin3_eq, euclideanCurl_apply_zero, euclideanCurl_apply_one, euclideanCurl_apply_two,
      partialDeriv3_def, partialDeriv3_def, partialDeriv3_def, hTm_deriv]
    simp [m, mL, c₀, TmL, T, Tlin, EuclideanSpace.basisFun_apply]
  rw [hval1, hval2]
  norm_num

/-- Lifting a planar linear isometry `T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`
to act on the first two coordinates of `EuclideanSpace ℝ (Fin 3)` while fixing the third
coordinate. -/
@[expose] def liftSO2 (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := toLp 2 ![(T (toLp 2 ![u 0, u 1])) 0, (T (toLp 2 ![u 0, u 1])) 1, u 2]
  invFun u := toLp 2 ![(T.symm (toLp 2 ![u 0, u 1])) 0, (T.symm (toLp 2 ![u 0, u 1])) 1, u 2]
  left_inv u := by
    have hproj : toLp 2 ![(T (toLp 2 ![u 0, u 1])) 0, (T (toLp 2 ![u 0, u 1])) 1] =
        T (toLp 2 ![u 0, u 1]) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i <;> simp [hproj]
  right_inv u := by
    have hproj : toLp 2 ![(T.symm (toLp 2 ![u 0, u 1])) 0, (T.symm (toLp 2 ![u 0, u 1])) 1] =
        T.symm (toLp 2 ![u 0, u 1]) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i <;> simp [hproj]
  map_add' u v := by
    have hadd : toLp 2 ![u 0 + v 0, u 1 + v 1] =
        toLp 2 ![u 0, u 1] + toLp 2 ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp only [PiLp.add_apply]
      rw [hadd, map_add]
      rfl
    · simp only [PiLp.add_apply]
      rw [hadd, map_add]
      rfl
    · rfl
  map_smul' c u := by
    have hsmul : toLp 2 ![c * u 0, c * u 1] = c • toLp 2 ![u 0, u 1] := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [hsmul, map_smul]
      rfl
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [hsmul, map_smul]
      rfl
    · rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hTnorm : ‖T (toLp 2 ![u 0, u 1])‖ ^ 2 = ‖toLp 2 ![u 0, u 1]‖ ^ 2 := by
      rw [T.norm_map]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hTnorm
    change (T (toLp 2 ![u 0, u 1])) 0 ^ 2 + (T (toLp 2 ![u 0, u 1])) 1 ^ 2 + u 2 ^ 2 =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hTnorm
    linarith

@[simp]
theorem liftSO2_apply_zero (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    liftSO2 T u 0 = (T (toLp 2 ![u 0, u 1])) 0 := rfl

@[simp]
theorem liftSO2_apply_one (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    liftSO2 T u 1 = (T (toLp 2 ![u 0, u 1])) 1 := rfl

@[simp]
theorem liftSO2_apply_two (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    liftSO2 T u 2 = u 2 := rfl

@[simp]
theorem liftSO2_symm (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (liftSO2 T).symm = liftSO2 T.symm := rfl

theorem det_liftSO2 (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (liftSO2 T).toLinearMap = LinearMap.det T.toLinearMap := by
  let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b3, ← LinearMap.det_toMatrix b2,
    Matrix.det_fin_three, Matrix.det_fin_two]
  have hb0 : toLp 2 ![(EuclideanSpace.basisFun (Fin 3) ℝ 0) 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) 1] = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hb1 : toLp 2 ![(EuclideanSpace.basisFun (Fin 3) ℝ 1) 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) 1] = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hb2 : toLp 2 ![(EuclideanSpace.basisFun (Fin 3) ℝ 2) 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) 1] = 0 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hentry3 : ∀ i j : Fin 3,
      LinearMap.toMatrix b3 b3 (liftSO2 T).toLinearMap i j =
        (liftSO2 T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i := fun i j ↦ by
    simp [b3, LinearMap.toMatrix_apply]
  have hentry2 : ∀ i j : Fin 2,
      LinearMap.toMatrix b2 b2 T.toLinearMap i j =
        (T (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := fun i j ↦ by
    simp [b2, LinearMap.toMatrix_apply]
  simp only [hentry3, hentry2, liftSO2_apply_zero, liftSO2_apply_one, liftSO2_apply_two,
    hb0, hb1, hb2, map_zero, PiLp.zero_apply]
  have h20 : (EuclideanSpace.basisFun (Fin 3) ℝ 0) 2 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have h21 : (EuclideanSpace.basisFun (Fin 3) ℝ 1) 2 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have h22 : (EuclideanSpace.basisFun (Fin 3) ℝ 2) 2 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [h20, h21, h22]
  ring

/-- **Simultaneous $\mathrm{SO}(2)$ invariance of Bloch helicity density**: for any
`T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` with `det T = 1`,
`blochHelicity (fun q ↦ liftSO2 T (v (T.symm q))) p = blochHelicity v (T.symm p)`. -/
theorem blochHelicity_simultaneous_so2
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    blochHelicity (fun q ↦ liftSO2 T (v (T.symm q))) p = blochHelicity v (T.symm p) := by
  let x : EuclideanSpace ℝ (Fin 3) := toLp 2 ![p 0, p 1, 0]
  have hx_proj : toLp 2 ![x 0, x 1] = p := by
    ext i
    fin_cases i <;> rfl
  have hlift : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      liftSO2 T (cylindricalLift v ((liftSO2 T).symm y))) =
      cylindricalLift (fun q ↦ liftSO2 T (v (T.symm q))) := by
    funext y
    have hxy : toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1] =
        T.symm (toLp 2 ![y 0, y 1]) := by
      ext j
      fin_cases j <;> rfl
    ext i
    fin_cases i
    · change (T (toLp 2 ![(v (toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1])) 0,
        (v (toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1])) 1])) 0 =
        (T (toLp 2 ![(v (T.symm (toLp 2 ![y 0, y 1]))) 0,
        (v (T.symm (toLp 2 ![y 0, y 1]))) 1])) 0
      rw [hxy]
    · change (T (toLp 2 ![(v (toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1])) 0,
        (v (toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1])) 1])) 1 =
        (T (toLp 2 ![(v (T.symm (toLp 2 ![y 0, y 1]))) 0,
        (v (T.symm (toLp 2 ![y 0, y 1]))) 1])) 1
      rw [hxy]
    · change (v (toLp 2 ![((liftSO2 T).symm y) 0, ((liftSO2 T).symm y) 1])) 2 =
        (v (T.symm (toLp 2 ![y 0, y 1]))) 2
      rw [hxy]
  have hsymm_proj : toLp 2 ![((liftSO2 T).symm x) 0, ((liftSO2 T).symm x) 1] = T.symm p := by
    have h1 : toLp 2 ![((liftSO2 T).symm x) 0, ((liftSO2 T).symm x) 1] =
        T.symm (toLp 2 ![x 0, x 1]) := by
      ext i
      fin_cases i <;> rfl
    rw [h1, hx_proj]
  have hdet : LinearMap.det (liftSO2 T).toLinearMap = 1 := (det_liftSO2 T).trans hT
  have h3 := inner_curl_simultaneous_orthogonal (liftSO2 T) hdet (cylindricalLift v) x
  have hlift_x : liftSO2 T (cylindricalLift v ((liftSO2 T).symm x)) =
      cylindricalLift (fun q ↦ liftSO2 T (v (T.symm q))) x := congrFun hlift x
  rw [hlift, hlift_x, inner_cylindricalLift_curl, inner_cylindricalLift_curl, hx_proj,
    hsymm_proj] at h3
  exact h3

/-- Simultaneous $\mathrm{SO}(2)$ invariance of Bloch helicity density evaluated at `T p`. -/
theorem blochHelicity_simultaneous_so2_apply
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : LinearMap.det T.toLinearMap = 1)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    blochHelicity (fun q ↦ liftSO2 T (v (T.symm q))) (T p) = blochHelicity v p := by
  simpa using blochHelicity_simultaneous_so2 T hT v (T p)

/-- **Simultaneous $\mathrm{O}(2)$ invariance of Néel helicity density**: for any
`T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`,
`neelHelicity (fun q ↦ liftSO2 T (v (T.symm q))) p = neelHelicity v (T.symm p)`. -/
theorem neelHelicity_simultaneous_orthogonal
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    neelHelicity (fun q ↦ liftSO2 T (v (T.symm q))) p = neelHelicity v (T.symm p) := by
  let v' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ liftSO2 T (v (T.symm q))
  let v_in : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := projFin3ToFin2CLM ∘ v
  let v'_in : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := projFin3ToFin2CLM ∘ v'
  let vz : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj 2 ∘ v
  let vz' : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj 2 ∘ v'
  by_cases hv : DifferentiableAt ℝ v (T.symm p)
  · have hv_in : DifferentiableAt ℝ v_in (T.symm p) :=
      projFin3ToFin2CLM.differentiableAt.comp _ hv
    have hvz : DifferentiableAt ℝ vz (T.symm p) :=
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp _ hv
    have hv' : DifferentiableAt ℝ v' p := by
      have hv'eq : v' = (liftSO2 T).toContinuousLinearEquiv.toContinuousLinearMap ∘ v ∘
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl
      rw [hv'eq]
      exact (liftSO2 T).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp p
        (hv.comp p T.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt)
    have hv'_in : DifferentiableAt ℝ v'_in p :=
      projFin3ToFin2CLM.differentiableAt.comp _ hv'
    have hvz' : DifferentiableAt ℝ vz' p :=
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp _ hv'
    have hv'_in_eq : v'_in = T.toContinuousLinearEquiv.toContinuousLinearMap ∘ v_in ∘
        T.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      funext q
      ext i
      fin_cases i <;> simp [v'_in, v_in, v', projFin3ToFin2CLM_apply]
    have hdiv_eq : partialDeriv2 v 0 (T.symm p) 0 + partialDeriv2 v 1 (T.symm p) 1 =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ v_in (T.symm p)).toLinearMap := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace_fin_two]
      have hf1 : fderiv ℝ v_in (T.symm p) = projFin3ToFin2CLM.comp (fderiv ℝ v (T.symm p)) :=
        clm_fderiv_comp projFin3ToFin2CLM hv
      have hm0 : LinearMap.toMatrix b b (fderiv ℝ v_in (T.symm p)).toLinearMap 0 0 =
          partialDeriv2 v 0 (T.symm p) 0 := by
        rw [LinearMap.toMatrix_apply]
        simp [b, hf1, partialDeriv2_def, projFin3ToFin2CLM_apply]
      have hm1 : LinearMap.toMatrix b b (fderiv ℝ v_in (T.symm p)).toLinearMap 1 1 =
          partialDeriv2 v 1 (T.symm p) 1 := by
        rw [LinearMap.toMatrix_apply]
        simp [b, hf1, partialDeriv2_def, projFin3ToFin2CLM_apply]
      rw [hm0, hm1]
    have hdiv'_eq : partialDeriv2 v' 0 p 0 + partialDeriv2 v' 1 p 1 =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ v'_in p).toLinearMap := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace_fin_two]
      have hf1 : fderiv ℝ v'_in p = projFin3ToFin2CLM.comp (fderiv ℝ v' p) :=
        clm_fderiv_comp projFin3ToFin2CLM hv'
      have hm0 : LinearMap.toMatrix b b (fderiv ℝ v'_in p).toLinearMap 0 0 =
          partialDeriv2 v' 0 p 0 := by
        rw [LinearMap.toMatrix_apply]
        simp [b, hf1, partialDeriv2_def, projFin3ToFin2CLM_apply]
      have hm1 : LinearMap.toMatrix b b (fderiv ℝ v'_in p).toLinearMap 1 1 =
          partialDeriv2 v' 1 p 1 := by
        rw [LinearMap.toMatrix_apply]
        simp [b, hf1, partialDeriv2_def, projFin3ToFin2CLM_apply]
      rw [hm0, hm1]
    have htrace :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ v'_in p).toLinearMap =
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
            (fderiv ℝ v_in (T.symm p)).toLinearMap := by
      have hfderiv_in : (fderiv ℝ v'_in p).toLinearMap =
          T.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ v_in (T.symm p)).toLinearMap ∘ₗ
            T.toLinearEquiv.symm.toLinearMap := by
        ext w i
        have hcomp1 : fderiv ℝ v'_in p w = T (fderiv ℝ v_in (T.symm p) (T.symm w)) := by
          rw [hv'_in_eq]
          exact fderiv_conj_linearIsometryEquiv T v_in p w
        simp [hcomp1]
      rw [hfderiv_in]
      exact LinearMap.trace_conj' (fderiv ℝ v_in (T.symm p)).toLinearMap T.toLinearEquiv
    have hgrad_eq : v (T.symm p) 0 * partialDeriv2 v 0 (T.symm p) 2 +
        v (T.symm p) 1 * partialDeriv2 v 1 (T.symm p) 2 =
        fderiv ℝ vz (T.symm p) (v_in (T.symm p)) := by
      rw [fderiv_apply_fin2 vz (T.symm p) (v_in (T.symm p)),
        partialDeriv2_apply_coord hv 0 2, partialDeriv2_apply_coord hv 1 2]
      simp only [v_in, vz, Function.comp_apply, projFin3ToFin2CLM_apply, EuclideanSpace.coe_proj,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      rfl
    have hgrad'_eq : v' p 0 * partialDeriv2 v' 0 p 2 + v' p 1 * partialDeriv2 v' 1 p 2 =
        fderiv ℝ vz' p (v'_in p) := by
      rw [fderiv_apply_fin2 vz' p (v'_in p),
        partialDeriv2_apply_coord hv' 0 2, partialDeriv2_apply_coord hv' 1 2]
      simp only [v'_in, vz', Function.comp_apply, projFin3ToFin2CLM_apply, EuclideanSpace.coe_proj,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      rfl
    have hgrad_inv : fderiv ℝ vz' p (v'_in p) = fderiv ℝ vz (T.symm p) (v_in (T.symm p)) := by
      have hvz'_eq : vz' = vz ∘ T.symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl
      rw [hvz'_eq, fderiv_comp_clm T.symm.toContinuousLinearEquiv.toContinuousLinearMap hvz,
        ContinuousLinearMap.comp_apply]
      have hvin : T.symm (v'_in p) = v_in (T.symm p) := by
        have h1 : v'_in p = T (v_in (T.symm p)) := by
          ext i
          fin_cases i <;> simp [v'_in, v_in, v', projFin3ToFin2CLM_apply]
        rw [h1, T.symm_apply_apply]
      simpa using congrArg (fderiv ℝ vz (T.symm p)) hvin
    have hvz_val : v' p 2 = v (T.symm p) 2 := rfl
    rw [neelHelicity_def, neelHelicity_def, hdiv'_eq, hdiv_eq, htrace, hgrad'_eq, hgrad_eq,
      hgrad_inv, hvz_val]
  · have hnot : ¬ DifferentiableAt ℝ v' p := by
      intro hdiff
      have hback : v = (liftSO2 T).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘ v' ∘
          T.toContinuousLinearEquiv.toContinuousLinearMap := by
        funext q
        change v q = (liftSO2 T).symm ((liftSO2 T) (v (T.symm (T q))))
        rw [T.symm_apply_apply, (liftSO2 T).symm_apply_apply]
      have hv2 : DifferentiableAt ℝ v (T.symm p) := by
        rw [hback]
        refine (liftSO2 T).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
          (T.symm p) ?_
        have hp' : T (T.symm p) = p := T.apply_symm_apply p
        exact (hp' ▸ hdiff).comp (T.symm p)
          T.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
      exact hv hv2
    have hf1 : fderiv ℝ v' p = 0 := fderiv_zero_of_not_differentiableAt hnot
    have hf2 : fderiv ℝ v (T.symm p) = 0 := fderiv_zero_of_not_differentiableAt hv
    change neelHelicity v' p = neelHelicity v (T.symm p)
    simp [partialDeriv2_def, hf1, hf2]

/-- **Boundary vanishing of Bloch helicity density** (via interior accumulation): if `v` is `C^1`
on an open set `M ⊆ ℝ²`, equals a constant vector `c` on `M \ S`, and `p ∈ frontier S ∩ M` lies
in `closure (interior (M \ S))`, then `blochHelicity v p = 0`. -/
theorem blochHelicity_eq_zero_of_eq_const_nhdsWithin
    {M S : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} (hv : ContDiffOn ℝ 1 v M)
    (hconst : Set.EqOn v (fun _ ↦ c) (M \ S))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier S ∩ M)
    (hacc : p ∈ closure (interior (M \ S))) :
    blochHelicity v p = 0 := by
  have hzero_int : ∀ q ∈ interior (M \ S), blochHelicity v q = 0 := by
    intro q hq
    have hev : v =ᶠ[𝓝 q] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hq)
        (fun y hy ↦ hconst (interior_subset hy))
    have hfderiv : fderiv ℝ v q = 0 := by
      rw [hev.fderiv_eq]
      exact (hasFDerivAt_const c q).fderiv
    simp [partialDeriv2_def, hfderiv]
  have hfderiv_cont : ContinuousOn (fderiv ℝ v) M :=
    hv.continuousOn_fderiv_of_isOpen hM le_rfl
  have hp_cont_fderiv : ContinuousAt (fderiv ℝ v) p :=
    hfderiv_cont.continuousAt (hM.mem_nhds hp.2)
  have hp_cont_v : ContinuousAt v p :=
    hv.continuousOn.continuousAt (hM.mem_nhds hp.2)
  have hp_cont_pd : ∀ i : Fin 2, ContinuousAt (fun q ↦ partialDeriv2 v i q) p := fun i ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.continuousAt.comp hp_cont_fderiv
  have hp_cont_coord : ∀ j : Fin 3, ContinuousAt (fun q ↦ v q j) p := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
      hp_cont_v
  have hp_cont_pd_coord : ∀ (i : Fin 2) (j : Fin 3),
      ContinuousAt (fun q ↦ partialDeriv2 v i q j) p := fun i j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
      (hp_cont_pd i)
  have hp_cont_bloch : ContinuousAt (blochHelicity v) p := by
    have hfn : blochHelicity v = fun q ↦
        v q 0 * partialDeriv2 v 1 q 2 - v q 1 * partialDeriv2 v 0 q 2 +
          v q 2 * (partialDeriv2 v 0 q 1 - partialDeriv2 v 1 q 0) :=
      funext (blochHelicity_apply v)
    rw [hfn]
    exact ((hp_cont_coord 0).mul (hp_cont_pd_coord 1 2) |>.sub
      ((hp_cont_coord 1).mul (hp_cont_pd_coord 0 2))).add
      ((hp_cont_coord 2).mul ((hp_cont_pd_coord 0 1).sub (hp_cont_pd_coord 1 0)))
  by_contra hp0
  obtain ⟨q, hq_ne, hq_mem⟩ := mem_closure_iff_nhds.mp hacc {q | blochHelicity v q ≠ 0}
    (hp_cont_bloch.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp0))
  exact hq_ne (hzero_int q hq_mem)

/-- **Boundary vanishing of Bloch helicity density** (via unique differentiability of `M \ S` at
`p`, i.e. when `M \ S` spans `ℝ²` in tangent directions at `p`). -/
theorem blochHelicity_eq_zero_of_uniqueDiffWithinAt
    {M S : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} (hv : ContDiffOn ℝ 1 v M)
    (hconst : Set.EqOn v (fun _ ↦ c) (M \ S))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier S ∩ M)
    (huniq : UniqueDiffWithinAt ℝ (M \ S) p) :
    blochHelicity v p = 0 := by
  have hp_diff : DifferentiableAt ℝ v p :=
    (hv.differentiableOn (by simp) p hp.2).differentiableAt (hM.mem_nhds hp.2)
  have hp_cont : ContinuousAt v p := hp_diff.continuousAt
  have hvp : v p = c := by
    by_contra hne
    obtain ⟨q, hq_ne, hq_mem⟩ := mem_closure_iff_nhds.mp huniq.mem_closure {q | v q ≠ c}
      (hp_cont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne))
    exact hq_ne (hconst hq_mem)
  have hwithin : HasFDerivWithinAt v (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (M \ S) p :=
    (hasFDerivAt_const c p).hasFDerivWithinAt.congr (fun q hq ↦ hconst hq) hvp
  have hfderiv : fderiv ℝ v p = 0 := by
    rw [← hp_diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq]
    exact hwithin.fderivWithin huniq
  simp [partialDeriv2_def, hfderiv]

/-- **Boundary vanishing of Néel helicity density** (via interior accumulation): if `v` is `C^1`
on an open set `M ⊆ ℝ²`, equals a constant vector `c` on `M \ S`, and `p ∈ frontier S ∩ M` lies
in `closure (interior (M \ S))`, then `neelHelicity v p = 0`. -/
theorem neelHelicity_eq_zero_of_eq_const_nhdsWithin
    {M S : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 3)} (hv : ContDiffOn ℝ 1 v M)
    (hconst : Set.EqOn v (fun _ ↦ c) (M \ S))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier S ∩ M)
    (hacc : p ∈ closure (interior (M \ S))) :
    neelHelicity v p = 0 := by
  have hzero_int : ∀ q ∈ interior (M \ S), neelHelicity v q = 0 := by
    intro q hq
    have hev : v =ᶠ[𝓝 q] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hq)
        (fun y hy ↦ hconst (interior_subset hy))
    have hfderiv : fderiv ℝ v q = 0 := by
      rw [hev.fderiv_eq]
      exact (hasFDerivAt_const c q).fderiv
    simp [partialDeriv2_def, hfderiv]
  have hfderiv_cont : ContinuousOn (fderiv ℝ v) M :=
    hv.continuousOn_fderiv_of_isOpen hM le_rfl
  have hp_cont_fderiv : ContinuousAt (fderiv ℝ v) p :=
    hfderiv_cont.continuousAt (hM.mem_nhds hp.2)
  have hp_cont_v : ContinuousAt v p :=
    hv.continuousOn.continuousAt (hM.mem_nhds hp.2)
  have hp_cont_pd : ∀ i : Fin 2, ContinuousAt (fun q ↦ partialDeriv2 v i q) p := fun i ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.continuousAt.comp hp_cont_fderiv
  have hp_cont_coord : ∀ j : Fin 3, ContinuousAt (fun q ↦ v q j) p := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
      hp_cont_v
  have hp_cont_pd_coord : ∀ (i : Fin 2) (j : Fin 3),
      ContinuousAt (fun q ↦ partialDeriv2 v i q j) p := fun i j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
      (hp_cont_pd i)
  have hp_cont_neel : ContinuousAt (neelHelicity v) p := by
    have hfn : neelHelicity v = fun q ↦
        v q 2 * (partialDeriv2 v 0 q 0 + partialDeriv2 v 1 q 1) -
          (v q 0 * partialDeriv2 v 0 q 2 + v q 1 * partialDeriv2 v 1 q 2) :=
      funext (neelHelicity_def v)
    rw [hfn]
    exact ((hp_cont_coord 2).mul ((hp_cont_pd_coord 0 0).add (hp_cont_pd_coord 1 1))).sub
      (((hp_cont_coord 0).mul (hp_cont_pd_coord 0 2)).add
        ((hp_cont_coord 1).mul (hp_cont_pd_coord 1 2)))
  by_contra hp0
  obtain ⟨q, hq_ne, hq_mem⟩ := mem_closure_iff_nhds.mp hacc {q | neelHelicity v q ≠ 0}
    (hp_cont_neel.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp0))
  exact hq_ne (hzero_int q hq_mem)

end EuclideanSpace
