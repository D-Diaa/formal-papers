module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.SelfDual
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra
import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Discriminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exterior Gram Determinants, Rank-`4` Bivector Metrics, and Finite-Type Gauss Maps

For a commutative ring `R`, an `R`-module `M`, and a bilinear form `B : LinearMap.BilinForm R M`,
this module develops the exterior Gram pairing on pure wedges in `⋀[R]^k M` and its functoriality
under isometries, the `6`-dimensional Plücker coordinate model `Bivector4 = (Fin 6 → ℝ)` of
`⋀[ℝ]^2 (Fin 4 → ℝ)` with its diagonal signature metric (delegated to `MovingFrame.lean`),
adapted-frame bivector pseudo-orthonormality, surface Gauss map calculus (specialized to `E₂⁴`),
and the Chen–Piccinni hierarchy of exact `k`-type, `1`-type, and pointwise `1`-type (first/second
kind) Gauss maps.

## Main declarations

- **Exterior bilinear form, Gram determinant & isometry functoriality**:
  `PseudoEuclidean.gramMatrix`, `PseudoEuclidean.wedgeGramInner`,
  `PseudoEuclidean.wedgeGramInner_eq_det_gramMatrix`, `PseudoEuclidean.wedgeGramInner_comm`,
  `PseudoEuclidean.wedgeGramInner_two`, `PseudoEuclidean.wedgeGramInner_comp_isometry`,
  `PseudoEuclidean.exteriorPower_map_of_isometry`.
- **Rank-`4` bivectors, Plücker coordinates, and Lagrange–Cauchy–Binet**:
  `PseudoEuclidean.Bivector4`, `PseudoEuclidean.bivE12` .. `PseudoEuclidean.bivE34`,
  `PseudoEuclidean.bivector4Equiv`, `PseudoEuclidean.bivectorWedge`,
  `PseudoEuclidean.hasDerivAt_bivectorWedge`, `PseudoEuclidean.bivectorSign`,
  `PseudoEuclidean.isCausalSignVec_bivectorSign`, `PseudoEuclidean.bivectorBilinForm`,
  `PseudoEuclidean.bivectorInner`, `PseudoEuclidean.bivectorInner_bivector4Equiv`,
  `PseudoEuclidean.bivectorInner_bivectorWedge`,
  `PseudoEuclidean.isPseudoOrthonormalFrame_bivectorWedge`,
  `PseudoEuclidean.e42BivectorSign`, `PseudoEuclidean.e42BivectorInner`,
  `PseudoEuclidean.e42BivectorInner_bivectorWedge`, `PseudoEuclidean.surfaceGaussMap`,
  `PseudoEuclidean.hasDerivAt_surfaceGaussMap`.
- **Chen–Piccinni finite-type & pointwise `1`-type hierarchy**:
  `PseudoEuclidean.IsFiniteTypeMap`, `PseudoEuclidean.IsOneTypeGaussMap`,
  `PseudoEuclidean.IsPointwiseOneTypeGaussMap`, `PseudoEuclidean.IsPointwiseOneTypeFirstKind`,
  `PseudoEuclidean.IsPointwiseOneTypeSecondKind`, `PseudoEuclidean.isFiniteTypeMap_zero_iff`,
  `PseudoEuclidean.isOneTypeGaussMap_of_isFiniteTypeMap_one`,
  `PseudoEuclidean.isFiniteTypeMap_one_of_isOneTypeGaussMap`,
  `PseudoEuclidean.isFiniteTypeMap_one_iff_isOneTypeGaussMap`,
  `PseudoEuclidean.isPointwiseOneTypeGaussMap_of_isOneType`,
  `PseudoEuclidean.isPointwiseOneTypeGaussMap_of_harmonic`,
  `PseudoEuclidean.isPointwiseOneTypeGaussMap_iff_firstKind_or_secondKind`,
  `PseudoEuclidean.not_isPointwiseOneTypeFirstKind_and_secondKind`,
  `PseudoEuclidean.isPointwiseOneTypeSecondKind_of_linearIndependent`,
  `PseudoEuclidean.exists_pointwiseOneType_not_oneType_bivector4`,
  `PseudoEuclidean.exists_secondKind_not_firstKind_bivector4`,
  `PseudoEuclidean.exists_firstKind_not_secondKind_bivector4`,
  `PseudoEuclidean.exists_isFiniteTypeMap_two_not_pointwiseOneType_bivector4`,
  `PseudoEuclidean.exists_not_isFiniteTypeMap_bivector4`.
-/

@[expose] public section

namespace PseudoEuclidean

/-! ### 1. Induced Exterior Bilinear Form and Gram Determinant -/

section ExteriorGram

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M)

/-- The `k × k` Gram matrix of `u, v : Fin k → M` for `B : LinearMap.BilinForm R M`. -/
def gramMatrix {k : ℕ} (u v : Fin k → M) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ B (u i) (v j)

/-- Definitional unfolding of `PseudoEuclidean.gramMatrix`. -/
theorem gramMatrix_def {k : ℕ} (u v : Fin k → M) :
    gramMatrix B u v = Matrix.of fun i j ↦ B (u i) (v j) := rfl

/-- Entry evaluation `(gramMatrix B u v) i j = B (u i) (v j)`. -/
@[simp, grind =] theorem gramMatrix_apply {k : ℕ} (u v : Fin k → M) (i j : Fin k) :
    gramMatrix B u v i j = B (u i) (v j) := rfl

/-- Left zero vanishing of `PseudoEuclidean.gramMatrix`. -/
@[simp, grind =] theorem gramMatrix_zero_left {k : ℕ} (v : Fin k → M) :
    gramMatrix B (0 : Fin k → M) v = 0 := by ext i j; simp

/-- Right zero vanishing of `PseudoEuclidean.gramMatrix`. -/
@[simp, grind =] theorem gramMatrix_zero_right {k : ℕ} (u : Fin k → M) :
    gramMatrix B u (0 : Fin k → M) = 0 := by ext i j; simp

/-- For a pairwise `B`-orthogonal tuple `u : Fin k → M`, `gramMatrix B u u` is diagonal. -/
theorem gramMatrix_eq_diagonal_of_orthogonal {k : ℕ} {u : Fin k → M}
    (hu : ∀ i j : Fin k, i ≠ j → B (u i) (u j) = 0) :
    gramMatrix B u u = Matrix.diagonal fun i ↦ B (u i) (u i) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, hu i j hij]

/-- Induced `k`-th exterior bilinear pairing of pure wedges in `⋀[R]^k M` under `B`. -/
noncomputable def wedgeGramInner {k : ℕ} (u v : Fin k → M) : R :=
  (B.exteriorPower k) (_root_.exteriorPower.ιMulti R k u) (_root_.exteriorPower.ιMulti R k v)

/-- Definitional unfolding of `PseudoEuclidean.wedgeGramInner`. -/
theorem wedgeGramInner_def {k : ℕ} (u v : Fin k → M) :
    wedgeGramInner B u v = (B.exteriorPower k) (_root_.exteriorPower.ιMulti R k u)
      (_root_.exteriorPower.ιMulti R k v) := rfl

/-- **Exterior Gram determinant identity**: `wedgeGramInner B u v = (gramMatrix B u v).det`. -/
@[grind =] theorem wedgeGramInner_eq_det_gramMatrix {k : ℕ} (u v : Fin k → M) :
    wedgeGramInner B u v = (gramMatrix B u v).det := B.exteriorPower_ιMulti_ιMulti k u v

/-- Degree-`0` exterior Gram pairing equals `1`. -/
@[simp, grind =] theorem wedgeGramInner_zero_deg (u v : Fin 0 → M) :
    wedgeGramInner B u v = 1 := by rw [wedgeGramInner_eq_det_gramMatrix, Matrix.det_fin_zero]

/-- Degree-`1` exterior Gram pairing recovers `B u₁ v₁`. -/
@[simp, grind =] theorem wedgeGramInner_one (u₁ v₁ : M) :
    wedgeGramInner B ![u₁] ![v₁] = B u₁ v₁ := by
  rw [wedgeGramInner_eq_det_gramMatrix, Matrix.det_fin_one]; rfl

/-- **Lagrange–Cauchy–Binet identity in degree `2`** for `wedgeGramInner B ![u₁, u₂] ![v₁, v₂]`. -/
@[simp, grind =] theorem wedgeGramInner_two (u₁ u₂ v₁ v₂ : M) :
    wedgeGramInner B ![u₁, u₂] ![v₁, v₂] = B u₁ v₁ * B u₂ v₂ - B u₁ v₂ * B u₂ v₁ := by
  rw [wedgeGramInner_eq_det_gramMatrix, Matrix.det_fin_two]; rfl

/-- For a pairwise `B`-orthogonal tuple `u`, `wedgeGramInner B u u = ∏ i, B (u i) (u i)`. -/
theorem wedgeGramInner_self_of_orthogonal {k : ℕ} {u : Fin k → M}
    (hu : ∀ i j : Fin k, i ≠ j → B (u i) (u j) = 0) :
    wedgeGramInner B u u = ∏ i : Fin k, B (u i) (u i) := by
  rw [wedgeGramInner_eq_det_gramMatrix, gramMatrix_eq_diagonal_of_orthogonal B hu,
    Matrix.det_diagonal]

variable {B}

/-- For symmetric `B`, transposing `gramMatrix B u v` swaps `u` and `v`. -/
theorem gramMatrix_transpose (hB : B.IsSymm) {k : ℕ} (u v : Fin k → M) :
    (gramMatrix B u v).transpose = gramMatrix B v u := by ext i j; exact hB.eq (u j) (v i)

/-- For symmetric `B`, the self-Gram matrix `gramMatrix B u u` is symmetric. -/
theorem isSymm_gramMatrix_self (hB : B.IsSymm) {k : ℕ} (u : Fin k → M) :
    (gramMatrix B u u).IsSymm := gramMatrix_transpose hB u u

/-- For symmetric `B`, `wedgeGramInner B` is symmetric in `u` and `v`. -/
theorem wedgeGramInner_comm (hB : B.IsSymm) {k : ℕ} (u v : Fin k → M) :
    wedgeGramInner B u v = wedgeGramInner B v u :=
  ((LinearMap.BilinForm.isSymm_iff.mp hB).exteriorPower k).eq _ _

/-- **Isometry invariance of `wedgeGramInner`**: if `T : M →ₗ[R] N` preserves bilinear pairings,
then `wedgeGramInner` is preserved on all `k`-tuples. -/
theorem wedgeGramInner_comp_isometry {N : Type*} [AddCommGroup N] [Module R N]
    {B_N : LinearMap.BilinForm R N} {T : M →ₗ[R] N}
    (hT : ∀ x y : M, B_N (T x) (T y) = B x y) {k : ℕ} (u v : Fin k → M) :
    wedgeGramInner B_N (T ∘ u) (T ∘ v) = wedgeGramInner B u v := by
  rw [wedgeGramInner_eq_det_gramMatrix, wedgeGramInner_eq_det_gramMatrix]
  congr 1; ext i j; exact hT (u i) (v j)

/-- **Functoriality of `B.exteriorPower k` under isometries**: if `T : M →ₗ[R] N` satisfies
`B_N (T x) (T y) = B x y` for all `x, y : M`, then `exteriorPower.map k T` preserves the induced
exterior bilinear form on all elements of `⋀[R]^k M`. -/
theorem exteriorPower_map_of_isometry {N : Type*} [AddCommGroup N] [Module R N]
    {B_N : LinearMap.BilinForm R N} {T : M →ₗ[R] N}
    (hT : ∀ x y : M, B_N (T x) (T y) = B x y) (k : ℕ) (α β : ⋀[R]^k M) :
    B_N.exteriorPower k (_root_.exteriorPower.map k T α) (_root_.exteriorPower.map k T β) =
      B.exteriorPower k α β := by
  have heq : LinearMap.comp (_root_.exteriorPower.map k T).dualMap
      (LinearMap.comp (B_N.exteriorPower k) (_root_.exteriorPower.map k T)) =
      B.exteriorPower k := by
    apply _root_.exteriorPower.linearMap_ext
    ext u v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
      _root_.exteriorPower.map_apply_ιMulti]
    exact wedgeGramInner_comp_isometry hT u v
  exact congrArg (fun f ↦ f α β) heq

end ExteriorGram

/-! ### 2. Rank-`4` Bivectors, Plücker Coordinates, and Lagrange–Cauchy–Binet -/

section BivectorPlucker

/-- Coordinate model `Fin 6 → ℝ` of `⋀[ℝ]^2 (Fin 4 → ℝ)` ordered lexicographically as
`(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)`. -/
abbrev Bivector4 : Type := Fin 6 → ℝ

/-- Standard basis bivector `e₁ ∧ e₂` (`(0, 1)`-slot) in `Bivector4`. -/
def bivE12 : Bivector4 := Pi.single 0 1

/-- Standard basis bivector `e₁ ∧ e₃` (`(0, 2)`-slot) in `Bivector4`. -/
def bivE13 : Bivector4 := Pi.single 1 1

/-- Standard basis bivector `e₁ ∧ e₄` (`(0, 3)`-slot) in `Bivector4`. -/
def bivE14 : Bivector4 := Pi.single 2 1

/-- Standard basis bivector `e₂ ∧ e₃` (`(1, 2)`-slot) in `Bivector4`. -/
def bivE23 : Bivector4 := Pi.single 3 1

/-- Standard basis bivector `e₂ ∧ e₄` (`(1, 3)`-slot) in `Bivector4`. -/
def bivE24 : Bivector4 := Pi.single 4 1

/-- Standard basis bivector `e₃ ∧ e₄` (`(2, 3)`-slot) in `Bivector4`. -/
def bivE34 : Bivector4 := Pi.single 5 1

/-- Definitional unfolding of `PseudoEuclidean.bivE12`. -/
theorem bivE12_def : bivE12 = Pi.single 0 1 := rfl

/-- Definitional unfolding of `PseudoEuclidean.bivE13`. -/
theorem bivE13_def : bivE13 = Pi.single 1 1 := rfl

/-- Definitional unfolding of `PseudoEuclidean.bivE14`. -/
theorem bivE14_def : bivE14 = Pi.single 2 1 := rfl

/-- Definitional unfolding of `PseudoEuclidean.bivE23`. -/
theorem bivE23_def : bivE23 = Pi.single 3 1 := rfl

/-- Definitional unfolding of `PseudoEuclidean.bivE24`. -/
theorem bivE24_def : bivE24 = Pi.single 4 1 := rfl

/-- Definitional unfolding of `PseudoEuclidean.bivE34`. -/
theorem bivE34_def : bivE34 = Pi.single 5 1 := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE12`. -/
@[simp, grind =] theorem bivE12_apply (k : Fin 6) : bivE12 k = if k = 0 then 1 else 0 :=
  Pi.single_apply 0 1 k

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE13`. -/
@[simp, grind =] theorem bivE13_apply (k : Fin 6) : bivE13 k = if k = 1 then 1 else 0 :=
  Pi.single_apply 1 1 k

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE14`. -/
@[simp, grind =] theorem bivE14_apply (k : Fin 6) : bivE14 k = if k = 2 then 1 else 0 :=
  Pi.single_apply 2 1 k

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE23`. -/
@[simp, grind =] theorem bivE23_apply (k : Fin 6) : bivE23 k = if k = 3 then 1 else 0 :=
  Pi.single_apply 3 1 k

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE24`. -/
@[simp, grind =] theorem bivE24_apply (k : Fin 6) : bivE24 k = if k = 4 then 1 else 0 :=
  Pi.single_apply 4 1 k

/-- Coordinate evaluation formula for `PseudoEuclidean.bivE34`. -/
@[simp, grind =] theorem bivE34_apply (k : Fin 6) : bivE34 k = if k = 5 then 1 else 0 :=
  Pi.single_apply 5 1 k

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE12`. -/
theorem bivE12_ne_zero : bivE12 ≠ 0 := fun h ↦ by simpa [h] using bivE12_apply 0

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE13`. -/
theorem bivE13_ne_zero : bivE13 ≠ 0 := fun h ↦ by simpa [h] using bivE13_apply 1

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE14`. -/
theorem bivE14_ne_zero : bivE14 ≠ 0 := fun h ↦ by simpa [h] using bivE14_apply 2

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE23`. -/
theorem bivE23_ne_zero : bivE23 ≠ 0 := fun h ↦ by simpa [h] using bivE23_apply 3

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE24`. -/
theorem bivE24_ne_zero : bivE24 ≠ 0 := fun h ↦ by simpa [h] using bivE24_apply 4

/-- Nonvanishing of the basis bivector `PseudoEuclidean.bivE34`. -/
theorem bivE34_ne_zero : bivE34 ≠ 0 := fun h ↦ by simpa [h] using bivE34_apply 5

/-- Expansion of any `x : Bivector4` along `bivE12 .. bivE34`. -/
theorem bivector4_eq_linComb (x : Bivector4) :
    x = x 0 • bivE12 + x 1 • bivE13 + x 2 • bivE14 +
        x 3 • bivE23 + x 4 • bivE24 + x 5 • bivE34 := by ext k; fin_cases k <;> simp

/-- The six basis bivectors `![bivE12, bivE13, bivE14, bivE23, bivE24, bivE34]` are linearly
independent over `ℝ`. -/
theorem linearIndependent_bivE :
    LinearIndependent ℝ ![bivE12, bivE13, bivE14, bivE23, bivE24, bivE34] := by
  have h : ![bivE12, bivE13, bivE14, bivE23, bivE24, bivE34] = ⇑(Pi.basisFun ℝ (Fin 6)) := by
    ext k j; fin_cases k <;> simp [Pi.basisFun_apply, Pi.single_apply]
  exact h ▸ (Pi.basisFun ℝ (Fin 6)).linearIndependent

/-- **Canonical Plücker coordinate equivalence** `(⋀[ℝ]^2 (Fin 4 → ℝ)) ≃ₗ[ℝ] Bivector4` built from
the six ordered pair coordinates `(Pi.basisFun ℝ (Fin 4)).bivectorCoord i j` (`0 ≤ i < j ≤ 3`). -/
noncomputable def bivector4Equiv : (⋀[ℝ]^2 (Fin 4 → ℝ)) ≃ₗ[ℝ] Bivector4 :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi ![(Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 1 (by decide),
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 2 (by decide),
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 3 (by decide),
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 2 (by decide),
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 3 (by decide),
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 2 3 (by decide)])
    ((LinearMap.proj (R := ℝ) (0 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 0 1) +
      (LinearMap.proj (R := ℝ) (1 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 0 2) +
      (LinearMap.proj (R := ℝ) (2 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 0 3) +
      (LinearMap.proj (R := ℝ) (3 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 1 2) +
      (LinearMap.proj (R := ℝ) (4 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 1 3) +
      (LinearMap.proj (R := ℝ) (5 : Fin 6)).smulRight ((Pi.basisFun ℝ (Fin 4)).bivector 2 3))
    (LinearMap.ext fun c ↦ by ext k; fin_cases k <;> simp)
    (LinearMap.ext fun x ↦ ((Pi.basisFun ℝ (Fin 4)).eq_sum_bivectorCoord_smul_bivector x).symm)

/-- Explicit tuple formula for `PseudoEuclidean.bivector4Equiv`. -/
theorem bivector4Equiv_def (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x = ![(Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 1 (by decide) x,
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 2 (by decide) x,
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 3 (by decide) x,
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 2 (by decide) x,
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 3 (by decide) x,
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 2 3 (by decide) x] := by ext k; fin_cases k <;> rfl

/-- Coordinate `0` (`(0, 1)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_zero (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 0 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 1 (by decide) x := rfl

/-- Coordinate `1` (`(0, 2)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_one (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 1 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 2 (by decide) x := rfl

/-- Coordinate `2` (`(0, 3)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_two (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 2 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 3 (by decide) x := rfl

/-- Coordinate `3` (`(1, 2)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_three (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 3 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 2 (by decide) x := rfl

/-- Coordinate `4` (`(1, 3)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_four (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 4 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 3 (by decide) x := rfl

/-- Coordinate `5` (`(2, 3)`-slot) of `PseudoEuclidean.bivector4Equiv`. -/
@[simp, grind =] theorem bivector4Equiv_apply_five (x : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivector4Equiv x 5 = (Pi.basisFun ℝ (Fin 4)).bivectorCoord 2 3 (by decide) x := rfl

/-- Explicit expansion of the inverse equivalence `bivector4Equiv.symm`. -/
@[simp, grind =] theorem bivector4Equiv_symm_apply (c : Bivector4) :
    bivector4Equiv.symm c =
      c 0 • (Pi.basisFun ℝ (Fin 4)).bivector 0 1 + c 1 • (Pi.basisFun ℝ (Fin 4)).bivector 0 2 +
        c 2 • (Pi.basisFun ℝ (Fin 4)).bivector 0 3 + c 3 • (Pi.basisFun ℝ (Fin 4)).bivector 1 2 +
        c 4 • (Pi.basisFun ℝ (Fin 4)).bivector 1 3 + c 5 • (Pi.basisFun ℝ (Fin 4)).bivector 2 3 :=
  rfl

/-- Action of `bivector4Equiv` on `(Pi.basisFun ℝ (Fin 4)).bivector i j` (`i, j : Fin 4`). -/
@[simp, grind =] theorem bivector4Equiv_bivector (i j : Fin 4) :
    bivector4Equiv ((Pi.basisFun ℝ (Fin 4)).bivector i j) =
      if i = 0 ∧ j = 1 then bivE12 else if i = 1 ∧ j = 0 then -bivE12
      else if i = 0 ∧ j = 2 then bivE13 else if i = 2 ∧ j = 0 then -bivE13
      else if i = 0 ∧ j = 3 then bivE14 else if i = 3 ∧ j = 0 then -bivE14
      else if i = 1 ∧ j = 2 then bivE23 else if i = 2 ∧ j = 1 then -bivE23
      else if i = 1 ∧ j = 3 then bivE24 else if i = 3 ∧ j = 1 then -bivE24
      else if i = 2 ∧ j = 3 then bivE34 else if i = 3 ∧ j = 2 then -bivE34 else 0 := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Action of `bivector4Equiv` on `ιMulti ℝ 2 ![u, v]`, giving the six `2 × 2` Plücker minors. -/
theorem bivector4Equiv_ιMulti (u v : Fin 4 → ℝ) :
    bivector4Equiv (_root_.exteriorPower.ιMulti ℝ 2 ![u, v]) =
      ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
        u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2] := by
  ext k; fin_cases k <;> simp

/-- **Bilinear exterior wedge product** `(Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] Bivector4`
defined canonically via `bivector4Equiv (exteriorPower.ιMulti ℝ 2 ![u, v])`. -/
noncomputable def bivectorWedge : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] Bivector4 :=
  (bivector4Equiv.toLinearMap.compAlternatingMap
    (_root_.exteriorPower.ιMulti ℝ 2)).toMultilinearMap.toBilinMap

/-- Definitional unfolding of `PseudoEuclidean.bivectorWedge` via `bivector4Equiv`. -/
theorem bivectorWedge_def (u v : Fin 4 → ℝ) :
    bivectorWedge u v = bivector4Equiv (_root_.exteriorPower.ιMulti ℝ 2 ![u, v]) := by
  simp [bivectorWedge]

/-- Coordinate `0` (`(0, 1)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_zero (u v : Fin 4 → ℝ) :
    bivectorWedge u v 0 = u 0 * v 1 - u 1 * v 0 := by simp [bivectorWedge_def]

/-- Coordinate `1` (`(0, 2)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_one (u v : Fin 4 → ℝ) :
    bivectorWedge u v 1 = u 0 * v 2 - u 2 * v 0 := by simp [bivectorWedge_def]

/-- Coordinate `2` (`(0, 3)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_two (u v : Fin 4 → ℝ) :
    bivectorWedge u v 2 = u 0 * v 3 - u 3 * v 0 := by simp [bivectorWedge_def]

/-- Coordinate `3` (`(1, 2)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_three (u v : Fin 4 → ℝ) :
    bivectorWedge u v 3 = u 1 * v 2 - u 2 * v 1 := by simp [bivectorWedge_def]

/-- Coordinate `4` (`(1, 3)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_four (u v : Fin 4 → ℝ) :
    bivectorWedge u v 4 = u 1 * v 3 - u 3 * v 1 := by simp [bivectorWedge_def]

/-- Coordinate `5` (`(2, 3)`-minor) of `PseudoEuclidean.bivectorWedge`. -/
@[simp, grind =] theorem bivectorWedge_apply_five (u v : Fin 4 → ℝ) :
    bivectorWedge u v 5 = u 2 * v 3 - u 3 * v 2 := by simp [bivectorWedge_def]

/-- Basis expansion of `bivectorWedge u v` along `bivE12 .. bivE34`. -/
theorem bivectorWedge_eq_linComb (u v : Fin 4 → ℝ) :
    bivectorWedge u v =
      (u 0 * v 1 - u 1 * v 0) • bivE12 + (u 0 * v 2 - u 2 * v 0) • bivE13 +
        (u 0 * v 3 - u 3 * v 0) • bivE14 + (u 1 * v 2 - u 2 * v 1) • bivE23 +
        (u 1 * v 3 - u 3 * v 1) • bivE24 + (u 2 * v 3 - u 3 * v 2) • bivE34 := by
  simpa using bivector4_eq_linComb (bivectorWedge u v)

/-- Alternating property of `bivectorWedge`: `u ∧ u = 0`. -/
theorem isAlt_bivectorWedge : bivectorWedge.IsAlt :=
  AlternatingMap.isAlt_toBilinMap _

/-- Self-wedge vanishing `bivectorWedge u u = 0`. -/
@[simp, grind =] theorem bivectorWedge_self (u : Fin 4 → ℝ) : bivectorWedge u u = 0 :=
  isAlt_bivectorWedge.self_eq_zero u

/-- Antisymmetry `v ∧ u = -(u ∧ v)` of `bivectorWedge`. -/
theorem bivectorWedge_swap (u v : Fin 4 → ℝ) : bivectorWedge v u = -bivectorWedge u v :=
  (isAlt_bivectorWedge.neg u v).symm

/-- Evaluation of `bivectorWedge` on pairs of standard basis vectors in `Fin 4 → ℝ`. -/
@[simp, grind =] theorem bivectorWedge_pi_single (i j : Fin 4) :
    bivectorWedge (Pi.single i 1) (Pi.single j 1) =
      if i = 0 ∧ j = 1 then bivE12 else if i = 1 ∧ j = 0 then -bivE12
      else if i = 0 ∧ j = 2 then bivE13 else if i = 2 ∧ j = 0 then -bivE13
      else if i = 0 ∧ j = 3 then bivE14 else if i = 3 ∧ j = 0 then -bivE14
      else if i = 1 ∧ j = 2 then bivE23 else if i = 2 ∧ j = 1 then -bivE23
      else if i = 1 ∧ j = 3 then bivE24 else if i = 3 ∧ j = 1 then -bivE24
      else if i = 2 ∧ j = 3 then bivE34 else if i = 3 ∧ j = 2 then -bivE34 else 0 := by
  have hb : ∀ r : Fin 4, (Pi.single r (1 : ℝ) : Fin 4 → ℝ) = (Pi.basisFun ℝ (Fin 4)) r :=
    fun r ↦ (Pi.basisFun_apply ℝ (Fin 4) r).symm
  rw [hb i, hb j, bivectorWedge_def, ← Module.Basis.bivector_def, bivector4Equiv_bivector]

/-- **Plücker–Klein decomposability criterion on `Bivector4`**: `x : Bivector4` is a pure wedge
`bivectorWedge u v` if and only if `x 0 * x 5 - x 1 * x 4 + x 2 * x 3 = 0`. -/
theorem exists_bivectorWedge_eq_iff (x : Bivector4) :
    (∃ u v : Fin 4 → ℝ, bivectorWedge u v = x) ↔ x 0 * x 5 - x 1 * x 4 + x 2 * x 3 = 0 := by
  have heq : (∃ u v : Fin 4 → ℝ, bivectorWedge u v = x) ↔
      ∃ u v : Fin 4 → ℝ, _root_.exteriorPower.ιMulti ℝ 2 ![u, v] = bivector4Equiv.symm x :=
    exists_congr fun u ↦ exists_congr fun v ↦ by
      rw [bivectorWedge_def]; exact (LinearEquiv.eq_symm_apply bivector4Equiv).symm
  rw [heq, (Pi.basisFun ℝ (Fin 4)).exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero,
    Module.Basis.pluckerQuadraticForm_apply]
  change bivector4Equiv (bivector4Equiv.symm x) 0 * bivector4Equiv (bivector4Equiv.symm x) 5 -
      bivector4Equiv (bivector4Equiv.symm x) 1 * bivector4Equiv (bivector4Equiv.symm x) 4 +
      bivector4Equiv (bivector4Equiv.symm x) 2 * bivector4Equiv (bivector4Equiv.symm x) 3 = 0 ↔ _
  rw [bivector4Equiv.apply_symm_apply]

/-- **Leibniz product rule for `bivectorWedge`** along differentiable curves `u, v`. -/
theorem hasDerivAt_bivectorWedge {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ bivectorWedge (u s) (v s))
      (bivectorWedge u' (v t) + bivectorWedge (u t) v') t := by
  have hu' := hasDerivAt_pi.mp hu; have hv' := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  have hmin : ∀ i j : Fin 4, HasDerivAt (fun s ↦ u s i * v s j - u s j * v s i)
      ((u' i * v t j - u t j * v' i) + (u t i * v' j - u' j * v t i)) t := fun i j ↦ by
    convert ((hu' i).mul (hv' j)).sub ((hu' j).mul (hv' i)) using 1; ring
  fin_cases k
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 0 1
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 0 2
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 0 3
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 1 2
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 1 3
  · simpa [Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmin 2 3

section BivectorMetric

variable (ε : Fin 4 → ℝ)

/-- Induced `6`-component bivector signature weights for `ε : Fin 4 → ℝ`. -/
def bivectorSign : Fin 6 → ℝ :=
  ![ε 0 * ε 1, ε 0 * ε 2, ε 0 * ε 3, ε 1 * ε 2, ε 1 * ε 3, ε 2 * ε 3]

/-- Definitional unfolding of `PseudoEuclidean.bivectorSign`. -/
theorem bivectorSign_def :
    bivectorSign ε = ![ε 0 * ε 1, ε 0 * ε 2, ε 0 * ε 3, ε 1 * ε 2, ε 1 * ε 3, ε 2 * ε 3] := rfl

/-- Coordinate `0` (`(0, 1)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_zero : bivectorSign ε 0 = ε 0 * ε 1 := rfl

/-- Coordinate `1` (`(0, 2)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_one : bivectorSign ε 1 = ε 0 * ε 2 := rfl

/-- Coordinate `2` (`(0, 3)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_two : bivectorSign ε 2 = ε 0 * ε 3 := rfl

/-- Coordinate `3` (`(1, 2)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_three : bivectorSign ε 3 = ε 1 * ε 2 := rfl

/-- Coordinate `4` (`(1, 3)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_four : bivectorSign ε 4 = ε 1 * ε 3 := rfl

/-- Coordinate `5` (`(2, 3)`-slot) of `PseudoEuclidean.bivectorSign`. -/
@[simp, grind =] theorem bivectorSign_five : bivectorSign ε 5 = ε 2 * ε 3 := rfl

/-- Diagonal bilinear form `signedBilinForm (bivectorSign ε)` on `Bivector4`. -/
def bivectorBilinForm : LinearMap.BilinForm ℝ Bivector4 :=
  signedBilinForm (bivectorSign ε)

/-- Definitional unfolding of `PseudoEuclidean.bivectorBilinForm`. -/
theorem bivectorBilinForm_def :
    bivectorBilinForm ε = signedBilinForm (bivectorSign ε) := rfl

/-- `bivectorBilinForm ε` is symmetric for every `ε : Fin 4 → ℝ`. -/
theorem isSymm_bivectorBilinForm : (bivectorBilinForm ε).IsSymm :=
  isSymm_signedBilinForm (bivectorSign ε)

/-- Induced inner product `bivectorInner ε x y = signedInner (bivectorSign ε) x y` on
`Bivector4`. -/
def bivectorInner (x y : Bivector4) : ℝ := signedInner (bivectorSign ε) x y

/-- Definitional unfolding of `PseudoEuclidean.bivectorInner`. -/
theorem bivectorInner_def (x y : Bivector4) :
    bivectorInner ε x y = signedInner (bivectorSign ε) x y := rfl

/-- Explicit `6`-term coordinate formula for `bivectorInner ε x y`. -/
theorem bivectorInner_apply (x y : Bivector4) :
    bivectorInner ε x y =
      ε 0 * ε 1 * x 0 * y 0 + ε 0 * ε 2 * x 1 * y 1 + ε 0 * ε 3 * x 2 * y 2 +
        ε 1 * ε 2 * x 3 * y 3 + ε 1 * ε 3 * x 4 * y 4 + ε 2 * ε 3 * x 5 * y 5 := by
  rw [bivectorInner_def, signedInner_apply, Fin.sum_univ_six]
  simp only [bivectorSign_zero, bivectorSign_one, bivectorSign_two, bivectorSign_three,
    bivectorSign_four, bivectorSign_five]

/-- Pairing of `Pi.single i 1` and `Pi.single j 1` under `bivectorInner ε`. -/
theorem bivectorInner_pi_single (i j : Fin 6) :
    bivectorInner ε (Pi.single i 1) (Pi.single j 1) = if i = j then bivectorSign ε i else 0 :=
  signedInner_pi_single (bivectorSign ε) i j

/-- Self-pairing of `PseudoEuclidean.bivE12` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE12_self : bivectorInner ε bivE12 bivE12 = ε 0 * ε 1 := by
  simp [bivE12_def, bivectorInner_pi_single]

/-- Self-pairing of `PseudoEuclidean.bivE13` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE13_self : bivectorInner ε bivE13 bivE13 = ε 0 * ε 2 := by
  simp [bivE13_def, bivectorInner_pi_single]

/-- Self-pairing of `PseudoEuclidean.bivE14` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE14_self : bivectorInner ε bivE14 bivE14 = ε 0 * ε 3 := by
  simp [bivE14_def, bivectorInner_pi_single]

/-- Self-pairing of `PseudoEuclidean.bivE23` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE23_self : bivectorInner ε bivE23 bivE23 = ε 1 * ε 2 := by
  simp [bivE23_def, bivectorInner_pi_single]

/-- Self-pairing of `PseudoEuclidean.bivE24` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE24_self : bivectorInner ε bivE24 bivE24 = ε 1 * ε 3 := by
  simp [bivE24_def, bivectorInner_pi_single]

/-- Self-pairing of `PseudoEuclidean.bivE34` under `bivectorInner ε`. -/
@[simp, grind =] theorem bivectorInner_bivE34_self : bivectorInner ε bivE34 bivE34 = ε 2 * ε 3 := by
  simp [bivE34_def, bivectorInner_pi_single]

/-- **Leibniz differentiation rule for `bivectorInner`** along differentiable curves `x, y`. -/
theorem hasDerivAt_bivectorInner {x y : ℝ → Bivector4} {x' y' : Bivector4} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ bivectorInner ε (x s) (y s))
      (bivectorInner ε x' (y t) + bivectorInner ε (x t) y') t :=
  hasDerivAt_signedInner (bivectorSign ε) hx hy

/-- **Canonical exterior-power metric bridge**: under `bivector4Equiv`, `bivectorInner ε` coincides
with `(signedBilinForm ε).exteriorPower 2` on `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
theorem bivectorInner_bivector4Equiv (x y : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    bivectorInner ε (bivector4Equiv x) (bivector4Equiv y) =
      ((signedBilinForm ε).exteriorPower 2) x y := by
  let b := Pi.basisFun ℝ (Fin 4); let B := signedBilinForm ε
  have hbB : ∀ i j : Fin 4, B (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    simpa only [B, b, Pi.basisFun_apply, ← signedInner_def] using signedInner_pi_single ε i j
  have hbiv : ∀ i j k l : Fin 4,
      (B.exteriorPower 2) (b.bivector i j) (b.bivector k l) =
        (if i = k then ε i else 0) * (if j = l then ε j else 0) -
          (if i = l then ε i else 0) * (if j = k then ε j else 0) := fun i j k l ↦ by
    rw [Module.Basis.bivector_def, Module.Basis.bivector_def,
      B.exteriorPower_ιMulti_ιMulti 2, Matrix.det_fin_two]; simp [hbB]
  conv_rhs => rw [b.eq_sum_bivectorCoord_smul_bivector x, b.eq_sum_bivectorCoord_smul_bivector y]
  simp only [B, b, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hbiv, Fin.isValue, Fin.reduceEq, ↓reduceIte, bivectorInner_apply,
    bivector4Equiv_apply_zero, bivector4Equiv_apply_one, bivector4Equiv_apply_two,
    bivector4Equiv_apply_three, bivector4Equiv_apply_four, bivector4Equiv_apply_five]
  ring

/-- **Lagrange–Cauchy–Binet identity on `Bivector4`**: pairing `bivectorWedge u v` and
`bivectorWedge w z` under `bivectorInner ε` gives the `2 × 2` Gram determinant for `ε`. -/
theorem bivectorInner_bivectorWedge (u v w z : Fin 4 → ℝ) :
    bivectorInner ε (bivectorWedge u v) (bivectorWedge w z) =
      signedInner ε u w * signedInner ε v z - signedInner ε u z * signedInner ε v w := by
  rw [bivectorWedge_def, bivectorWedge_def, bivectorInner_bivector4Equiv]
  exact wedgeGramInner_two (signedBilinForm ε) u v w z

variable {ε}

/-- A causal sign vector `ε : Fin 4 → ℝ` induces a causal bivector sign vector `bivectorSign ε`. -/
theorem isCausalSignVec_bivectorSign (hε : IsCausalSignVec ε) :
    IsCausalSignVec (bivectorSign ε) := fun k ↦ by
  fin_cases k <;> simp [mul_pow, hε.sq_eq_one]

/-- Causal signs `ε` induce unit bivector signs `bivectorSign ε k ∈ {1, -1}`. -/
theorem bivectorSign_eq_one_or_neg_one (hε : IsCausalSignVec ε) (k : Fin 6) :
    bivectorSign ε k = 1 ∨ bivectorSign ε k = -1 :=
  isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_bivectorSign hε) k

/-- For a causal sign vector `ε`, `bivectorSign ε k * bivectorSign ε k = 1`. -/
theorem bivectorSign_mul_self (hε : IsCausalSignVec ε) (k : Fin 6) :
    bivectorSign ε k * bivectorSign ε k = 1 :=
  (isCausalSignVec_bivectorSign hε).mul_self k

/-- For a causal sign vector `ε`, `bivectorSign ε k ≠ 0`. -/
theorem bivectorSign_ne_zero (hε : IsCausalSignVec ε) (k : Fin 6) :
    bivectorSign ε k ≠ 0 :=
  (isCausalSignVec_bivectorSign hε).ne_zero k

/-- For a causal sign vector `ε`, `bivectorBilinForm ε` is bijective onto
`Module.Dual ℝ Bivector4`. -/
theorem bijective_bivectorBilinForm (hε : IsCausalSignVec ε) :
    Function.Bijective (bivectorBilinForm ε) :=
  bijective_signedBilinForm (isCausalSignVec_bivectorSign hε)

/-- For a causal sign vector `ε`, `bivectorBilinForm ε` is nondegenerate. -/
theorem nondegenerate_bivectorBilinForm (hε : IsCausalSignVec ε) :
    (bivectorBilinForm ε).Nondegenerate :=
  nondegenerate_signedBilinForm (isCausalSignVec_bivectorSign hε)

/-- Nondegeneracy criterion for `bivectorInner ε` when `ε` is a causal sign vector. -/
theorem bivectorInner_eq_zero_forall_iff (hε : IsCausalSignVec ε) {x : Bivector4} :
    (∀ y : Bivector4, bivectorInner ε x y = 0) ↔ x = 0 :=
  signedInner_eq_zero_forall_iff (isCausalSignVec_bivectorSign hε) x

/-- **Adapted-frame bivector pseudo-orthonormality**: if `e : Fin 4 → Fin 4 → ℝ` is a
pseudo-orthonormal frame in `(ℝ^4, ⟨·, ·⟩_ε)` with causal signs `η`, then the six ordered wedge
bivectors `e_i ∧ e_j` (`0 ≤ i < j ≤ 3`) form a pseudo-orthonormal frame in
`(Bivector4, ⟨·, ·⟩_{bivectorSign ε})` with causal signs `bivectorSign η`. -/
theorem isPseudoOrthonormalFrame_bivectorWedge {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : IsPseudoOrthonormalFrame ε η e) :
    IsPseudoOrthonormalFrame (bivectorSign ε) (bivectorSign η)
      ![bivectorWedge (e 0) (e 1), bivectorWedge (e 0) (e 2), bivectorWedge (e 0) (e 3),
        bivectorWedge (e 1) (e 2), bivectorWedge (e 1) (e 3), bivectorWedge (e 2) (e 3)] := by
  refine ⟨isCausalSignVec_bivectorSign he.isCausalSignVec, fun a b ↦ ?_⟩
  change bivectorInner ε _ _ = _
  fin_cases a <;> fin_cases b <;>
    simp [-signedInner_apply, bivectorInner_bivectorWedge, he.signedInner_eq]

end BivectorMetric

section E42AndGaussMap

/-- Induced bivector signature `![1, -1, -1, -1, -1, 1]` on `⋀[ℝ]^2 E₂⁴`. -/
def e42BivectorSign : Fin 6 → ℝ := bivectorSign e42Sign

/-- Definitional unfolding of `PseudoEuclidean.e42BivectorSign`. -/
theorem e42BivectorSign_def : e42BivectorSign = bivectorSign e42Sign := rfl

/-- Explicit tuple value `![1, -1, -1, -1, -1, 1]` of `PseudoEuclidean.e42BivectorSign`. -/
theorem e42BivectorSign_eq : e42BivectorSign = ![1, -1, -1, -1, -1, 1] := by
  ext k; fin_cases k <;> simp [e42BivectorSign_def]

/-- Coordinate `0` of `PseudoEuclidean.e42BivectorSign` equals `1`. -/
@[simp, grind =] theorem e42BivectorSign_zero : e42BivectorSign 0 = 1 := by
  simp [e42BivectorSign_def]

/-- Coordinate `1` of `PseudoEuclidean.e42BivectorSign` equals `-1`. -/
@[simp, grind =] theorem e42BivectorSign_one : e42BivectorSign 1 = -1 := by
  simp [e42BivectorSign_def]

/-- Coordinate `2` of `PseudoEuclidean.e42BivectorSign` equals `-1`. -/
@[simp, grind =] theorem e42BivectorSign_two : e42BivectorSign 2 = -1 := by
  simp [e42BivectorSign_def]

/-- Coordinate `3` of `PseudoEuclidean.e42BivectorSign` equals `-1`. -/
@[simp, grind =] theorem e42BivectorSign_three : e42BivectorSign 3 = -1 := by
  simp [e42BivectorSign_def]

/-- Coordinate `4` of `PseudoEuclidean.e42BivectorSign` equals `-1`. -/
@[simp, grind =] theorem e42BivectorSign_four : e42BivectorSign 4 = -1 := by
  simp [e42BivectorSign_def]

/-- Coordinate `5` of `PseudoEuclidean.e42BivectorSign` equals `1`. -/
@[simp, grind =] theorem e42BivectorSign_five : e42BivectorSign 5 = 1 := by
  simp [e42BivectorSign_def]

/-- Indefinite bivector inner product on `⋀[ℝ]^2 E₂⁴ ≃ Bivector4` of signature
`(+, -, -, -, -, +)` induced by `e42Sign`. -/
def e42BivectorInner (x y : Bivector4) : ℝ := bivectorInner e42Sign x y

/-- Definitional unfolding of `PseudoEuclidean.e42BivectorInner`. -/
theorem e42BivectorInner_def (x y : Bivector4) :
    e42BivectorInner x y = bivectorInner e42Sign x y := rfl

/-- Explicit `6`-term formula `x₀ y₀ - x₁ y₁ - x₂ y₂ - x₃ y₃ - x₄ y₄ + x₅ y₅`. -/
theorem e42BivectorInner_apply (x y : Bivector4) :
    e42BivectorInner x y =
      x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 - x 4 * y 4 + x 5 * y 5 := by
  rw [e42BivectorInner_def, bivectorInner_apply]
  simp only [e42Sign_zero, e42Sign_one, e42Sign_two, e42Sign_three]; ring

/-- Nondegeneracy of `e42BivectorInner` on `Bivector4`. -/
theorem e42BivectorInner_eq_zero_forall_iff {x : Bivector4} :
    (∀ y : Bivector4, e42BivectorInner x y = 0) ↔ x = 0 :=
  bivectorInner_eq_zero_forall_iff isCausalSignVec_e42Sign

/-- Self-pairing of `PseudoEuclidean.bivE12` under `e42BivectorInner` equals `1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE12_self : e42BivectorInner bivE12 bivE12 = 1 := by
  simp [e42BivectorInner_def]

/-- Self-pairing of `PseudoEuclidean.bivE13` under `e42BivectorInner` equals `-1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE13_self : e42BivectorInner bivE13 bivE13 = -1 := by
  simp [e42BivectorInner_def]

/-- Self-pairing of `PseudoEuclidean.bivE14` under `e42BivectorInner` equals `-1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE14_self : e42BivectorInner bivE14 bivE14 = -1 := by
  simp [e42BivectorInner_def]

/-- Self-pairing of `PseudoEuclidean.bivE23` under `e42BivectorInner` equals `-1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE23_self : e42BivectorInner bivE23 bivE23 = -1 := by
  simp [e42BivectorInner_def]

/-- Self-pairing of `PseudoEuclidean.bivE24` under `e42BivectorInner` equals `-1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE24_self : e42BivectorInner bivE24 bivE24 = -1 := by
  simp [e42BivectorInner_def]

/-- Self-pairing of `PseudoEuclidean.bivE34` under `e42BivectorInner` equals `1`. -/
@[simp, grind =] theorem e42BivectorInner_bivE34_self : e42BivectorInner bivE34 bivE34 = 1 := by
  simp [e42BivectorInner_def]

/-- **Lagrange–Cauchy–Binet identity in `E₂⁴`** for `e42BivectorInner`. -/
theorem e42BivectorInner_bivectorWedge (u v w z : Fin 4 → ℝ) :
    e42BivectorInner (bivectorWedge u v) (bivectorWedge w z) =
      e42Inner u w * e42Inner v z - e42Inner u z * e42Inner v w :=
  bivectorInner_bivectorWedge e42Sign u v w z

/-- Leibniz differentiation rule for `e42BivectorInner` along differentiable bivector curves. -/
theorem hasDerivAt_e42BivectorInner {x y : ℝ → Bivector4} {x' y' : Bivector4} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ e42BivectorInner (x s) (y s))
      (e42BivectorInner x' (y t) + e42BivectorInner (x t) y') t :=
  hasDerivAt_bivectorInner e42Sign hx hy

/-- **Surface Gauss map** `G(p) = e₁(p) ∧ e₂(p) ∈ Bivector4` for `e₁, e₂ : α → Fin 4 → ℝ`. -/
noncomputable def surfaceGaussMap {α : Type*} (e₁ e₂ : α → Fin 4 → ℝ) (p : α) : Bivector4 :=
  bivectorWedge (e₁ p) (e₂ p)

/-- Definitional unfolding of `PseudoEuclidean.surfaceGaussMap`. -/
theorem surfaceGaussMap_def {α : Type*} (e₁ e₂ : α → Fin 4 → ℝ) :
    surfaceGaussMap e₁ e₂ = fun p ↦ bivectorWedge (e₁ p) (e₂ p) := rfl

/-- Pointwise evaluation formula `surfaceGaussMap e₁ e₂ p = bivectorWedge (e₁ p) (e₂ p)`. -/
@[simp, grind =] theorem surfaceGaussMap_apply {α : Type*} (e₁ e₂ : α → Fin 4 → ℝ) (p : α) :
    surfaceGaussMap e₁ e₂ p = bivectorWedge (e₁ p) (e₂ p) := rfl

/-- Reversing the tangent frame orientation `e₁, e₂` negates `surfaceGaussMap`. -/
theorem surfaceGaussMap_swap {α : Type*} (e₁ e₂ : α → Fin 4 → ℝ) :
    surfaceGaussMap e₂ e₁ = -surfaceGaussMap e₁ e₂ := by
  ext p k; exact congrFun (bivectorWedge_swap (e₁ p) (e₂ p)) k

/-- Self-pairing `bivectorInner ε (G p) (G p)` of `surfaceGaussMap e₁ e₂` at `p : α`. -/
theorem bivectorInner_surfaceGaussMap_self {α : Type*} (ε : Fin 4 → ℝ) (e₁ e₂ : α → Fin 4 → ℝ)
    (p : α) :
    bivectorInner ε (surfaceGaussMap e₁ e₂ p) (surfaceGaussMap e₁ e₂ p) =
      signedInner ε (e₁ p) (e₁ p) * signedInner ε (e₂ p) (e₂ p) -
        signedInner ε (e₁ p) (e₂ p) ^ 2 := by
  rw [surfaceGaussMap_apply, bivectorInner_bivectorWedge, signedInner_comm ε (e₂ p) (e₁ p), sq]

/-- Self-pairing `e42BivectorInner (G p) (G p)` of `surfaceGaussMap e₁ e₂` in `E₂⁴`. -/
theorem e42BivectorInner_surfaceGaussMap_self {α : Type*} (e₁ e₂ : α → Fin 4 → ℝ) (p : α) :
    e42BivectorInner (surfaceGaussMap e₁ e₂ p) (surfaceGaussMap e₁ e₂ p) =
      e42Inner (e₁ p) (e₁ p) * e42Inner (e₂ p) (e₂ p) - e42Inner (e₁ p) (e₂ p) ^ 2 :=
  bivectorInner_surfaceGaussMap_self e42Sign e₁ e₂ p

/-- **Leibniz derivative formula for `surfaceGaussMap`** along a `1`-parameter frame `e₁, e₂`. -/
theorem hasDerivAt_surfaceGaussMap {e₁ e₂ : ℝ → Fin 4 → ℝ} {e₁' e₂' : Fin 4 → ℝ} {t : ℝ}
    (he₁ : HasDerivAt e₁ e₁' t) (he₂ : HasDerivAt e₂ e₂' t) :
    HasDerivAt (surfaceGaussMap e₁ e₂)
      (bivectorWedge e₁' (e₂ t) + bivectorWedge (e₁ t) e₂') t :=
  hasDerivAt_bivectorWedge he₁ he₂

end E42AndGaussMap

end BivectorPlucker

/-! ### 3. Chen–Piccinni Finite-Type and Pointwise `1`-Type Gauss Map Hierarchy -/

section GaussMapTypes

variable {α V : Type*} [AddCommGroup V] [Module ℝ V] (lap : (α → V) → (α → V))

/-- **Chen exact `k`-type map**: `x(p) = x₀ + ∑ i, comp i p` for a constant `x₀ : V`, `k`
non-constant eigenmaps `comp i` of `lap` with pairwise distinct real eigenvalues `eig i`. -/
def IsFiniteTypeMap (k : ℕ) (x : α → V) : Prop :=
  ∃ (x₀ : V) (comp : Fin k → α → V) (eig : Fin k → ℝ),
    Function.Injective eig ∧ (∀ i : Fin k, ¬ ∃ c : V, ∀ p : α, comp i p = c) ∧
      (∀ (i : Fin k) (p : α), lap (comp i) p = eig i • comp i p) ∧
      ∀ p : α, x p = x₀ + ∑ i : Fin k, comp i p

/-- Definitional unfolding of `PseudoEuclidean.IsFiniteTypeMap`. -/
theorem isFiniteTypeMap_def (k : ℕ) (x : α → V) :
    IsFiniteTypeMap lap k x =
      ∃ (x₀ : V) (comp : Fin k → α → V) (eig : Fin k → ℝ),
        Function.Injective eig ∧ (∀ i : Fin k, ¬ ∃ c : V, ∀ p : α, comp i p = c) ∧
          (∀ (i : Fin k) (p : α), lap (comp i) p = eig i • comp i p) ∧
          ∀ p : α, x p = x₀ + ∑ i : Fin k, comp i p := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsFiniteTypeMap`. -/
@[simp, grind =] theorem isFiniteTypeMap_iff {lap : (α → V) → (α → V)} {k : ℕ} {x : α → V} :
    IsFiniteTypeMap lap k x ↔
      ∃ (x₀ : V) (comp : Fin k → α → V) (eig : Fin k → ℝ),
        Function.Injective eig ∧ (∀ i : Fin k, ¬ ∃ c : V, ∀ p : α, comp i p = c) ∧
          (∀ (i : Fin k) (p : α), lap (comp i) p = eig i • comp i p) ∧
          ∀ p : α, x p = x₀ + ∑ i : Fin k, comp i p := Iff.rfl

/-- **Chen–Piccinni `1`-type Gauss map**: `lap G p = lam • (G p + C)` for `lam : ℝ`, `C : V`. -/
def IsOneTypeGaussMap (G : α → V) : Prop :=
  ∃ (lam : ℝ) (C : V), ∀ p : α, lap G p = lam • (G p + C)

/-- Definitional unfolding of `PseudoEuclidean.IsOneTypeGaussMap`. -/
theorem isOneTypeGaussMap_def (G : α → V) :
    IsOneTypeGaussMap lap G = ∃ (lam : ℝ) (C : V), ∀ p : α, lap G p = lam • (G p + C) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsOneTypeGaussMap`. -/
@[simp, grind =] theorem isOneTypeGaussMap_iff {lap : (α → V) → (α → V)} {G : α → V} :
    IsOneTypeGaussMap lap G ↔ ∃ (lam : ℝ) (C : V), ∀ p : α, lap G p = lam • (G p + C) := Iff.rfl

/-- **Pointwise `1`-type Gauss map**: `lap G p = f p • (G p + C)` for `f : α → ℝ`, `C : V`. -/
def IsPointwiseOneTypeGaussMap (G : α → V) : Prop :=
  ∃ (f : α → ℝ) (C : V), ∀ p : α, lap G p = f p • (G p + C)

/-- Definitional unfolding of `PseudoEuclidean.IsPointwiseOneTypeGaussMap`. -/
theorem isPointwiseOneTypeGaussMap_def (G : α → V) :
    IsPointwiseOneTypeGaussMap lap G =
      ∃ (f : α → ℝ) (C : V), ∀ p : α, lap G p = f p • (G p + C) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPointwiseOneTypeGaussMap`. -/
@[simp, grind =] theorem isPointwiseOneTypeGaussMap_iff {lap : (α → V) → (α → V)} {G : α → V} :
    IsPointwiseOneTypeGaussMap lap G ↔
      ∃ (f : α → ℝ) (C : V), ∀ p : α, lap G p = f p • (G p + C) := Iff.rfl

/-- **Pointwise `1`-type Gauss map of the first kind**: `lap G p = f p • G p` (`C = 0`). -/
def IsPointwiseOneTypeFirstKind (G : α → V) : Prop :=
  ∃ f : α → ℝ, ∀ p : α, lap G p = f p • G p

/-- Definitional unfolding of `PseudoEuclidean.IsPointwiseOneTypeFirstKind`. -/
theorem isPointwiseOneTypeFirstKind_def (G : α → V) :
    IsPointwiseOneTypeFirstKind lap G = ∃ f : α → ℝ, ∀ p : α, lap G p = f p • G p := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPointwiseOneTypeFirstKind`. -/
@[simp, grind =] theorem isPointwiseOneTypeFirstKind_iff {lap : (α → V) → (α → V)} {G : α → V} :
    IsPointwiseOneTypeFirstKind lap G ↔ ∃ f : α → ℝ, ∀ p : α, lap G p = f p • G p := Iff.rfl

/-- **Pointwise `1`-type Gauss map of the second kind**: `G` is NOT of the first kind, and there
exist `f : α → ℝ` and `C ≠ 0` with `lap G p = f p • (G p + C)` for all `p`. -/
def IsPointwiseOneTypeSecondKind (G : α → V) : Prop :=
  ¬ IsPointwiseOneTypeFirstKind lap G ∧
    ∃ (f : α → ℝ) (C : V), C ≠ 0 ∧ ∀ p : α, lap G p = f p • (G p + C)

/-- Definitional unfolding of `PseudoEuclidean.IsPointwiseOneTypeSecondKind`. -/
theorem isPointwiseOneTypeSecondKind_def (G : α → V) :
    IsPointwiseOneTypeSecondKind lap G =
      (¬ IsPointwiseOneTypeFirstKind lap G ∧
        ∃ (f : α → ℝ) (C : V), C ≠ 0 ∧ ∀ p : α, lap G p = f p • (G p + C)) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPointwiseOneTypeSecondKind`. -/
@[simp, grind =] theorem isPointwiseOneTypeSecondKind_iff {lap : (α → V) → (α → V)} {G : α → V} :
    IsPointwiseOneTypeSecondKind lap G ↔
      ¬ IsPointwiseOneTypeFirstKind lap G ∧
        ∃ (f : α → ℝ) (C : V), C ≠ 0 ∧ ∀ p : α, lap G p = f p • (G p + C) := Iff.rfl

/-- A map `x : α → V` is of `0`-type with respect to `lap` if and only if `x` is constant. -/
theorem isFiniteTypeMap_zero_iff (x : α → V) :
    IsFiniteTypeMap lap 0 x ↔ ∃ x₀ : V, ∀ p : α, x p = x₀ :=
  ⟨fun ⟨x₀, _, _, _, _, _, hx⟩ ↦ ⟨x₀, fun p ↦ by simpa using hx p⟩,
    fun ⟨x₀, hx⟩ ↦ ⟨x₀, Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun p ↦ by simp [hx p]⟩⟩

variable {lap}

/-- If `lap` kills constants, any nonzero eigenmap with `lam ≠ 0` is nonconstant. -/
theorem eigenmap_nonconstant_of_eig_ne_zero (hconst : ∀ c : V, lap (fun _ ↦ c) = 0)
    {g : α → V} {lam : ℝ} (hg : g ≠ 0) (hlam : lam ≠ 0) (heig : ∀ p : α, lap g p = lam • g p) :
    ¬ ∃ c : V, ∀ p : α, g p = c := by
  rintro ⟨c, hc⟩; apply hg; have hgc : g = fun _ ↦ c := funext hc
  ext p; have hp := heig p; rw [hgc, hconst c, Pi.zero_apply] at hp
  rw [hc p, Pi.zero_apply]; exact (smul_eq_zero.mp hp.symm).resolve_left hlam

/-- If `lap` is additive and kills constants, every `1`-type map satisfies `IsOneTypeGaussMap`. -/
theorem isOneTypeGaussMap_of_isFiniteTypeMap_one
    (hadd : ∀ f g : α → V, lap (f + g) = lap f + lap g)
    (hconst : ∀ c : V, lap (fun _ ↦ c) = 0) {G : α → V}
    (hG : IsFiniteTypeMap lap 1 G) : IsOneTypeGaussMap lap G := by
  obtain ⟨x₀, comp, eig, _, _, heig, hdecomp⟩ := hG
  refine ⟨eig 0, -x₀, fun p ↦ ?_⟩
  have hfun : G = (fun _ ↦ x₀) + comp 0 := funext fun q ↦ by simpa using hdecomp q
  have hsub : comp 0 p = G p + -x₀ := by
    have hp : G p = x₀ + comp 0 p := by simpa using hdecomp p
    rw [hp, add_comm x₀ (comp 0 p), add_neg_cancel_right]
  calc lap G p = lap ((fun _ ↦ x₀) + comp 0) p := by rw [hfun]
    _ = lap (fun _ ↦ x₀) p + lap (comp 0) p := by rw [hadd, Pi.add_apply]
    _ = eig 0 • comp 0 p := by rw [hconst x₀, Pi.zero_apply, zero_add, heig 0 p]
    _ = eig 0 • (G p + -x₀) := by rw [hsub]

/-- Conversely, if `lap` is additive and kills constants, every nonconstant map `G` satisfying
`IsOneTypeGaussMap lap G` is of `1`-type (`IsFiniteTypeMap lap 1 G`). -/
theorem isFiniteTypeMap_one_of_isOneTypeGaussMap
    (hadd : ∀ f g : α → V, lap (f + g) = lap f + lap g)
    (hconst : ∀ c : V, lap (fun _ ↦ c) = 0) {G : α → V}
    (hnc : ¬ ∃ c : V, ∀ p : α, G p = c) (hG : IsOneTypeGaussMap lap G) :
    IsFiniteTypeMap lap 1 G := by
  obtain ⟨lam, C, hlam⟩ := hG
  refine ⟨-C, fun _ p ↦ G p + C, fun _ ↦ lam, Function.injective_of_subsingleton _,
    fun _ ⟨c, hc⟩ ↦ hnc ⟨c - C, fun p ↦ eq_sub_of_add_eq (hc p)⟩,
    fun _ p ↦ ?_, fun p ↦ by simp⟩
  have hsum : (fun q ↦ G q + C) = G + fun _ ↦ C := rfl
  change lap (fun q ↦ G q + C) p = lam • (G p + C)
  rw [hsum, hadd, Pi.add_apply, hconst C, Pi.zero_apply, add_zero, hlam p]

/-- On nonconstant maps `G : α → V` under an additive `lap` killing constants, `IsFiniteTypeMap
lap 1 G` is equivalent to `IsOneTypeGaussMap lap G`. -/
theorem isFiniteTypeMap_one_iff_isOneTypeGaussMap
    (hadd : ∀ f g : α → V, lap (f + g) = lap f + lap g)
    (hconst : ∀ c : V, lap (fun _ ↦ c) = 0) {G : α → V}
    (hnc : ¬ ∃ c : V, ∀ p : α, G p = c) : IsFiniteTypeMap lap 1 G ↔ IsOneTypeGaussMap lap G :=
  ⟨isOneTypeGaussMap_of_isFiniteTypeMap_one hadd hconst,
    isFiniteTypeMap_one_of_isOneTypeGaussMap hadd hconst hnc⟩

/-- Every `lap`-harmonic map (`∀ p, lap G p = 0`) has `1`-type Gauss map (`lam = 0`, `C = 0`). -/
theorem isOneTypeGaussMap_of_harmonic {G : α → V} (h : ∀ p : α, lap G p = 0) :
    IsOneTypeGaussMap lap G := ⟨0, 0, fun p ↦ by simp [h p]⟩

/-- Any eigenmap `∀ p, lap G p = lam • G p` has `1`-type Gauss map (`C = 0`). -/
theorem isOneTypeGaussMap_of_smul {G : α → V} {lam : ℝ} (h : ∀ p : α, lap G p = lam • G p) :
    IsOneTypeGaussMap lap G := ⟨lam, 0, fun p ↦ by simp [h p]⟩

/-- Every `1`-type Gauss map is a pointwise `1`-type Gauss map. -/
theorem isPointwiseOneTypeGaussMap_of_isOneType {G : α → V} (h : IsOneTypeGaussMap lap G) :
    IsPointwiseOneTypeGaussMap lap G := let ⟨lam, C, hG⟩ := h; ⟨fun _ ↦ lam, C, hG⟩

/-- Every `lap`-harmonic map has pointwise `1`-type Gauss map of the first kind (`f = 0`). -/
theorem isPointwiseOneTypeFirstKind_of_harmonic {G : α → V} (h : ∀ p : α, lap G p = 0) :
    IsPointwiseOneTypeFirstKind lap G := ⟨0, fun p ↦ by simp [h p]⟩

/-- Every `lap`-harmonic map has pointwise `1`-type Gauss map. -/
theorem isPointwiseOneTypeGaussMap_of_harmonic {G : α → V} (h : ∀ p : α, lap G p = 0) :
    IsPointwiseOneTypeGaussMap lap G :=
  isPointwiseOneTypeGaussMap_of_isOneType (isOneTypeGaussMap_of_harmonic h)

/-- Every first-kind pointwise `1`-type map is pointwise `1`-type. -/
theorem isPointwiseOneTypeGaussMap_of_firstKind {G : α → V}
    (h : IsPointwiseOneTypeFirstKind lap G) : IsPointwiseOneTypeGaussMap lap G := by
  obtain ⟨f, hf⟩ := h; exact ⟨f, 0, fun p ↦ by simpa using hf p⟩

/-- Every second-kind pointwise `1`-type map is pointwise `1`-type. -/
theorem isPointwiseOneTypeGaussMap_of_secondKind {G : α → V}
    (h : IsPointwiseOneTypeSecondKind lap G) : IsPointwiseOneTypeGaussMap lap G :=
  let ⟨_, f, C, _, hf⟩ := h; ⟨f, C, hf⟩

/-- **Disjointness of first and second kinds**: no map is simultaneously pointwise `1`-type of
the first kind and of the second kind. -/
theorem not_isPointwiseOneTypeFirstKind_and_secondKind (lap : (α → V) → (α → V)) (G : α → V) :
    ¬ (IsPointwiseOneTypeFirstKind lap G ∧ IsPointwiseOneTypeSecondKind lap G) :=
  fun ⟨h1, h2⟩ ↦ h2.1 h1

/-- **First-kind / second-kind partition**: `G` has pointwise `1`-type Gauss map if and only if
`G` is of the first kind (`C = 0`) or of the second kind (not first kind, with `C ≠ 0`). -/
theorem isPointwiseOneTypeGaussMap_iff_firstKind_or_secondKind (lap : (α → V) → (α → V))
    (G : α → V) :
    IsPointwiseOneTypeGaussMap lap G ↔
      IsPointwiseOneTypeFirstKind lap G ∨ IsPointwiseOneTypeSecondKind lap G := by
  refine ⟨fun ⟨f, C, hf⟩ ↦ ?_, fun h ↦ h.elim isPointwiseOneTypeGaussMap_of_firstKind
    isPointwiseOneTypeGaussMap_of_secondKind⟩
  by_cases h1 : IsPointwiseOneTypeFirstKind lap G
  · exact Or.inl h1
  · refine Or.inr ⟨h1, f, C, fun hC ↦ h1 ⟨f, fun p ↦ by simpa [hC] using hf p⟩, hf⟩

/-- **Linear-independence criterion for the second kind**: if `lap G p = f p • (G p + C)` with
`C ≠ 0`, and at some point `p₀` we have `f p₀ ≠ 0` and `![G p₀, C]` linearly independent over `ℝ`,
then `G` is strictly pointwise `1`-type of the second kind. -/
theorem isPointwiseOneTypeSecondKind_of_linearIndependent {G : α → V} {f : α → ℝ} {C : V}
    (hC : C ≠ 0) (hf : ∀ p : α, lap G p = f p • (G p + C)) {p₀ : α} (hf₀ : f p₀ ≠ 0)
    (hli : LinearIndependent ℝ ![G p₀, C]) :
    IsPointwiseOneTypeSecondKind lap G := by
  refine ⟨fun ⟨h, hh⟩ ↦ hf₀ ?_, f, C, hC, hf⟩
  have heq : (h p₀ - f p₀) • G p₀ + (-f p₀) • C = 0 := by
    have hp := (hh p₀).symm.trans (hf p₀)
    rw [smul_add] at hp
    rw [sub_smul, neg_smul, hp]; abel
  have hsum : ∑ i : Fin 2, ![h p₀ - f p₀, -f p₀] i • ![G p₀, C] i = 0 := by
    simpa [Fin.sum_univ_two] using heq
  have h1 := Fintype.linearIndependent_iff.mp hli ![h p₀ - f p₀, -f p₀] hsum 1
  simpa using h1

end GaussMapTypes

/-! ### 4. Nontriviality and Strict Separation Witnesses on `Bivector4` -/

section BivectorWitnesses

/-- `Bivector4` under `e42BivectorInner` simultaneously admits unit spacelike (`+1`), unit timelike
(`-1`), and nonzero lightlike/null (`0`) bivectors. -/
theorem exists_spacelike_timelike_null_bivector4 :
    ∃ u v w : Bivector4, w ≠ 0 ∧
      e42BivectorInner u u = 1 ∧ e42BivectorInner v v = -1 ∧ e42BivectorInner w w = 0 := by
  refine ⟨bivE12, bivE13, bivE12 + bivE13, ?_, e42BivectorInner_bivE12_self,
    e42BivectorInner_bivE13_self, by rw [e42BivectorInner_apply]; norm_num⟩
  intro hw; have h0 := congrFun hw 0; simp at h0

private noncomputable def eulerBivectorOp (G : ℝ → Bivector4) (t : ℝ) : Bivector4 :=
  fun k ↦ t * deriv (fun s ↦ G s k) t

private theorem eulerBivectorOp_smul_biv (φ : ℝ → ℝ) {φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (b : Bivector4) (t : ℝ) :
    eulerBivectorOp (fun s ↦ φ s • b) t = (t * φ' t) • b := by
  ext k; simp only [eulerBivectorOp, Pi.smul_apply, smul_eq_mul]
  rw [((hφ t).mul_const (b k)).deriv]; ring

private theorem eulerBivectorOp_add_smul_biv (φ ψ : ℝ → ℝ) {φ' ψ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t)
    (b₁ b₂ : Bivector4) (t : ℝ) :
    eulerBivectorOp (fun s ↦ φ s • b₁ + ψ s • b₂) t = (t * φ' t) • b₁ + (t * ψ' t) • b₂ := by
  ext k; simp only [eulerBivectorOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [(((hφ t).mul_const (b₁ k)).fun_add ((hψ t).mul_const (b₂ k))).deriv]; ring

/-- Active `1`-type witness on `ℝ → Bivector4`: there exist `lap` and `G : ℝ → Bivector4`
satisfying `IsFiniteTypeMap lap 1 G`, `IsOneTypeGaussMap lap G`, and
`IsPointwiseOneTypeFirstKind lap G`. -/
theorem exists_isFiniteTypeMap_one_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      IsFiniteTypeMap lap 1 G ∧ IsOneTypeGaussMap lap G ∧ IsPointwiseOneTypeFirstKind lap G := by
  let G : ℝ → Bivector4 := fun t ↦ t • bivE12
  have hderiv : ∀ t : ℝ, eulerBivectorOp G t = (1 : ℝ) • G t := fun t ↦ by
    simpa [G] using eulerBivectorOp_smul_biv id (fun s ↦ hasDerivAt_id s) bivE12 t
  have hG_nc : ¬ ∃ c : Bivector4, ∀ t : ℝ, G t = c := fun ⟨c, hc⟩ ↦ by
    have h0 := congrFun (hc 0) 0; have h1 := congrFun (hc 1) 0; simp [G] at h0 h1; linarith
  exact ⟨eulerBivectorOp, G, ⟨0, fun _ ↦ G, fun _ ↦ 1, Function.injective_of_subsingleton _,
    fun _ ↦ hG_nc, fun _ t ↦ hderiv t, fun t ↦ by simp⟩,
    isOneTypeGaussMap_of_smul hderiv, ⟨fun _ ↦ 1, hderiv⟩⟩

/-- **Strictness of `1`-type `⊂` pointwise `1`-type on `Bivector4`**: there exist `lap` and
`G : ℝ → Bivector4` that is pointwise `1`-type of the first kind yet NOT globally `1`-type. -/
theorem exists_pointwiseOneType_not_oneType_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      IsPointwiseOneTypeFirstKind lap G ∧ ¬ IsOneTypeGaussMap lap G := by
  let p : ℝ → ℝ := fun t ↦ 1 + t ^ 2 + t ^ 4; let G : ℝ → Bivector4 := fun t ↦ p t • bivE12
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (2 * t + 4 * t ^ 3) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    simpa [p, zero_add] using ((hasDerivAt_const t (1 : ℝ)).fun_add h2).fun_add h4
  have hlap : ∀ t : ℝ, eulerBivectorOp G t = (2 * t ^ 2 + 4 * t ^ 4) • bivE12 := fun t ↦ by
    rw [eulerBivectorOp_smul_biv p hp_deriv bivE12 t]; congr 1; ring
  refine ⟨eulerBivectorOp, G, ⟨fun t ↦ (2 * t ^ 2 + 4 * t ^ 4) / p t, fun t ↦ ?_⟩, ?_⟩
  · have hp_pos : 0 < p t := by dsimp [p]; positivity
    rw [hlap t, smul_smul, div_mul_cancel₀ _ hp_pos.ne']
  · rintro ⟨lam, C, hC⟩
    have h0 := congrFun (hC 0) 0; have h1 := congrFun (hC 1) 0; have h2 := congrFun (hC 2) 0
    simp only [hlap, G, p, Pi.smul_apply, Pi.add_apply, bivE12_apply, ↓reduceIte,
      smul_eq_mul] at h0 h1 h2; linarith

/-- **Strict separation of second kind from first kind on `Bivector4`**: there exist `lap` and
`G : ℝ → Bivector4` that is `1`-type and second-kind pointwise `1`-type, yet NOT first-kind. -/
theorem exists_secondKind_not_firstKind_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      IsOneTypeGaussMap lap G ∧ IsPointwiseOneTypeSecondKind lap G ∧
        ¬ IsPointwiseOneTypeFirstKind lap G := by
  let G : ℝ → Bivector4 := fun t ↦ t • bivE12 + (1 : ℝ) • bivE34
  have hlap : ∀ t : ℝ, eulerBivectorOp G t = t • bivE12 := fun t ↦ by
    simpa [G] using eulerBivectorOp_add_smul_biv id (fun _ ↦ 1) (fun s ↦ hasDerivAt_id s)
      (fun s ↦ hasDerivAt_const s (1 : ℝ)) bivE12 bivE34 t
  have hGC : ∀ t : ℝ, eulerBivectorOp G t = (1 : ℝ) • (G t + -bivE34) := fun t ↦ by
    rw [hlap t, one_smul]; simp [G]
  have hnot1 : ¬ IsPointwiseOneTypeFirstKind eulerBivectorOp G := fun ⟨f, hf⟩ ↦ by
    have h10 := congrFun (hf 1) 0; have h15 := congrFun (hf 1) 5
    rw [hlap 1] at h10 h15; simp [G] at h10 h15; linarith
  exact ⟨eulerBivectorOp, G, ⟨1, -bivE34, hGC⟩,
    ⟨hnot1, fun _ ↦ 1, -bivE34, neg_ne_zero.mpr bivE34_ne_zero, hGC⟩, hnot1⟩

/-- **Genuine `2`-type curve on `Bivector4` failing pointwise `1`-type**: there exist `lap` and
`G : ℝ → Bivector4` with `IsFiniteTypeMap lap 2 G` and `¬ IsPointwiseOneTypeGaussMap lap G`. -/
theorem exists_isFiniteTypeMap_two_not_pointwiseOneType_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      IsFiniteTypeMap lap 2 G ∧ ¬ IsPointwiseOneTypeGaussMap lap G := by
  let c₀ : ℝ → Bivector4 := fun t ↦ t • bivE12; let c₁ : ℝ → Bivector4 := fun t ↦ (t ^ 2) • bivE13
  let G : ℝ → Bivector4 := fun t ↦ c₀ t + c₁ t
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  have hc₀ : ∀ t : ℝ, eulerBivectorOp c₀ t = (1 : ℝ) • c₀ t := fun t ↦ by
    simpa [c₀] using eulerBivectorOp_smul_biv id (fun s ↦ hasDerivAt_id s) bivE12 t
  have hc₁ : ∀ t : ℝ, eulerBivectorOp c₁ t = (2 : ℝ) • c₁ t := fun t ↦ by
    rw [eulerBivectorOp_smul_biv (fun s ↦ s ^ 2) hsq bivE13 t]; simp only [c₁, smul_smul]
    congr 1; ring
  have hlapG : ∀ t : ℝ, eulerBivectorOp G t = t • bivE12 + (2 * t ^ 2) • bivE13 := fun t ↦ by
    rw [show G = fun s ↦ id s • bivE12 + (s ^ 2) • bivE13 from rfl,
      eulerBivectorOp_add_smul_biv id (fun s ↦ s ^ 2) (fun s ↦ hasDerivAt_id s) hsq bivE12 bivE13 t]
    congr 2 <;> simp [mul_left_comm, sq]
  refine ⟨eulerBivectorOp, G,
    ⟨0, ![c₀, c₁], ![1, 2], ?_, ?_, ?_, fun t ↦ by simp [G, Fin.sum_univ_two]⟩, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i
    · rintro ⟨c, hc⟩
      have h0 := congrFun (hc 0) 0; have h1 := congrFun (hc 1) 0; simp [c₀] at h0 h1; linarith
    · rintro ⟨c, hc⟩
      have h0 := congrFun (hc 0) 1; have h1 := congrFun (hc 1) 1; simp [c₁] at h0 h1; linarith
  · intro i t; fin_cases i
    · exact hc₀ t
    · exact hc₁ t
  · rintro ⟨f, C, hC⟩
    have hrel : ∀ t : ℝ, t = f t * (t + C 0) ∧ 2 * t ^ 2 = f t * (t ^ 2 + C 1) := fun t ↦ by
      have ht0 := congrFun (hC t) 0; have ht1 := congrFun (hC t) 1; rw [hlapG t] at ht0 ht1
      simp only [G, c₀, c₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bivE12_apply, bivE13_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] at ht0 ht1; constructor <;> linarith
    obtain ⟨h10, h11⟩ := hrel 1; obtain ⟨hm0, hm1⟩ := hrel (-1); obtain ⟨h20, h21⟩ := hrel 2
    have hdet1 : 2 * (1 + C 0) = 1 + C 1 := mul_left_cancel₀ (a := f 1)
      (fun hf ↦ by rw [hf, zero_mul] at h10; norm_num at h10) (by linarith)
    have hdetm : 2 * (-1 + C 0) = -(1 + C 1) := mul_left_cancel₀ (a := f (-1))
      (fun hf ↦ by rw [hf, zero_mul] at hm0; norm_num at hm0) (by linarith)
    have hdet2 : 4 * (2 + C 0) = 4 + C 1 := mul_left_cancel₀ (a := f 2)
      (fun hf ↦ by rw [hf, zero_mul] at h20; norm_num at h20) (by linarith)
    linarith

/-- **Negative witness for `IsPointwiseOneTypeSecondKind` on `Bivector4`**: there exist `lap` and
`G : ℝ → Bivector4` that is pointwise `1`-type of the first kind and NOT of the second kind. -/
theorem exists_firstKind_not_secondKind_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      IsPointwiseOneTypeFirstKind lap G ∧ ¬ IsPointwiseOneTypeSecondKind lap G := by
  obtain ⟨lap, G, _, _, h1⟩ := exists_isFiniteTypeMap_one_bivector4
  exact ⟨lap, G, h1, fun h2 ↦ not_isPointwiseOneTypeFirstKind_and_secondKind lap G ⟨h1, h2⟩⟩

/-- **Infinite-type negative witness for `IsFiniteTypeMap` on `Bivector4`**: under the linear
multiplication operator `lap G t := t • G t`, the curve `G t := t • bivE12` is not of `k`-type
for any `k : ℕ`. -/
theorem exists_not_isFiniteTypeMap_bivector4 :
    ∃ (lap : (ℝ → Bivector4) → (ℝ → Bivector4)) (G : ℝ → Bivector4),
      ∀ k : ℕ, ¬ IsFiniteTypeMap lap k G := by
  refine ⟨fun F t ↦ t • F t, fun t ↦ t • bivE12, fun k ⟨x₀, comp, eig, _, _, heig, hdecomp⟩ ↦ ?_⟩
  let S : Finset ℝ := Finset.univ.image eig
  have hvan : ∀ (i : Fin k) (t : ℝ), t ∉ S → comp i t = 0 := fun i t ht ↦ by
    have hne : t - eig i ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht (h ▸ Finset.mem_image_of_mem eig (Finset.mem_univ i))
    have h0 : (t - eig i) • comp i t = 0 := by
      rw [sub_smul, sub_eq_zero]; exact heig i t
    exact (smul_eq_zero.mp h0).resolve_left hne
  have hconst : ∀ t : ℝ, t ∉ S → t • bivE12 = x₀ := fun t ht ↦ by
    have hsum : ∑ i : Fin k, comp i t = 0 := Finset.sum_eq_zero fun i _ ↦ hvan i t ht
    simpa [hsum] using hdecomp t
  obtain ⟨t₁, _, ht₁⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ S
  obtain ⟨t₂, _, ht₂⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ (insert t₁ S)
  have ht₂S : t₂ ∉ S := fun h ↦ ht₂ (Finset.mem_insert_of_mem h)
  have ht₂ne : t₂ ≠ t₁ := fun h ↦ ht₂ (h ▸ Finset.mem_insert_self t₁ S)
  have heq : t₁ • bivE12 = t₂ • bivE12 := (hconst t₁ ht₁).trans (hconst t₂ ht₂S).symm
  have h0 := congrFun heq 0
  simp only [Pi.smul_apply, bivE12_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
  exact ht₂ne h0.symm

end BivectorWitnesses

end PseudoEuclidean
