module

public import PaperLib.Algebra.Lie.ConformalAlgebra

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Left-Symmetric and Post-Lie Conformal Algebras

This module defines left-symmetric conformal algebras, post-Lie conformal algebras (PLCAs), and
commutative post-Lie conformal algebras (CPLCAs) over a commutative ring `K` using the
`λ`-bracket formalism on a `K[∂]`-module `V`. It constructs the left multiplication conformal
derivation `L(x)_λ y = x ∘_λ y`, the sub-adjacent `λ`-bracket `{x_λ y}`, proves sesquilinearity,
skew-symmetry, and the action compatibility identity for `{x_λ y}` (note that the conformal
Jacobi identity for `{x_λ y}` is not formalized here), proves
`ConformalDerivation.center_mem_center`, establishes the weight-1 Rota--Baxter correspondence for
centerless Lie conformal algebras with inner `∘_λ` and for complete Lie conformal algebras
(`PostLieConformalAlgebra.rotaBaxter_of_ad_eq`, `PostLieConformalAlgebra.rotaBaxter_of_complete`),
and constructs the PLCA structure induced by a weight-1 Rota--Baxter operator
(`IsLieConformalRotaBaxterOp.toPLCAStructure`).

## Main declarations

- `Conformal.LeftSymmetricConformalAlgebra`: left-symmetric conformal algebra over `K`.
- `Conformal.PostLieConformalAlgebra`, `Conformal.IsPLCAStructure`,
  `Conformal.IsPLCAStructure.toPostLieConformalAlgebra`: post-Lie conformal algebra over `K` and
  predicate packaging a compatible conformal algebra operation on an existing
  `Conformal.LieConformalAlgebra K V`.
- `Conformal.CommutativePostLieConformalAlgebra`, `Conformal.IsCPLCAStructure`,
  `Conformal.IsCPLCAStructure.toCommutativePostLieConformalAlgebra`: commutative post-Lie conformal
  algebra and predicate variant with instance bridge.
- `Conformal.PostLieConformalAlgebra.leftMulConformalDerivation`: `y ↦ x ∘_λ y` as a
  `Conformal.ConformalDerivation`.
- `Conformal.PostLieConformalAlgebra.subAdjacentLambdaMul`: the sub-adjacent bracket `{x_λ y}`.
- `Conformal.PostLieConformalAlgebra.subAdjacent_partial_lambdaMul`,
  `Conformal.PostLieConformalAlgebra.subAdjacent_lambdaMul_partial`,
  `Conformal.PostLieConformalAlgebra.subAdjacent_lambdaMul_skew`,
  `Conformal.PostLieConformalAlgebra.subAdjacent_lambdaMul_circ`: conformal sesquilinearity,
  skew-symmetry, and action compatibility for `{x_λ y}`.
- `Conformal.ConformalDerivation.center_mem_center`: derivations commuting with all inner
  derivations take values in the center `Z(R)`.
- `Conformal.PostLieConformalAlgebra.rotaBaxter_cd_eq`: commutator form of
  `subAdjacent_lambdaMul_circ` for left multiplication operators `L(x)`.
- `Conformal.PostLieConformalAlgebra.rotaBaxter_of_ad_eq`,
  `Conformal.PostLieConformalAlgebra.rotaBaxter_of_complete`: weight-1 Rota--Baxter
  correspondence on centerless Lie conformal algebras (with inner `∘_λ`) and complete Lie
  conformal algebras.
- `Conformal.IsLieConformalRotaBaxterOp.toCircLambda`,
  `Conformal.IsLieConformalRotaBaxterOp.toPLCAStructure`: PLCA structure induced by a weight-1
  Rota--Baxter operator `x ∘_λ y = [T(x)_λ y]`.
-/

universe u v

public section

open scoped Polynomial

namespace Conformal

section ConformalPostLieClasses

variable (K : Type u) (V : Type v) [CommRing K] [AddCommGroup V]
  [Module K V] [Module (Polynomial K) V] [IsScalarTower K (Polynomial K) V]

/-- A left-symmetric conformal algebra over `K` is a conformal algebra `(V, ·_λ ·)` satisfying
`(a_λ b)_{λ+μ} c - a_λ (b_μ c) = (b_μ a)_{λ+μ} c - b_μ (a_λ c)`. -/
class LeftSymmetricConformalAlgebra extends ConformalAlgebra K V where
  /-- Left-symmetric associator symmetry identity. -/
  associator_symm (a b c : V) :
    applyRightShifted K (lambdaMul.flip c) (lambdaMul a b) -
        applyLeftParam K (lambdaMul a) (lambdaMul b c) =
      swapLambdaMu K (applyRightShifted K (lambdaMul.flip c) (lambdaMul b a)) -
        swapLambdaMu K (applyLeftParam K (lambdaMul b) (lambdaMul a c))

/-- A post-Lie conformal algebra (PLCA) over `K` is a Lie conformal algebra `(V, [·_λ ·])`
equipped with a conformal sesquilinear product `∘_λ` satisfying the conformal derivation rule over
`[·_λ ·]` and the post-Lie associator defect identity. -/
class PostLieConformalAlgebra extends LieConformalAlgebra K V where
  /-- The post-Lie conformal product `∘_λ`. -/
  circLambda : V →ₗ[K] V →ₗ[K] (ℕ →₀ V)
  /-- Left conformal sesquilinearity for `∘_λ`: `(∂ x) ∘_λ y = -λ (x ∘_λ y)`. -/
  partial_circLambda (x y : V) :
    circLambda ((Polynomial.X : Polynomial K) • x) y = -mulLambda (K := K) (circLambda x y)
  /-- Right conformal sesquilinearity for `∘_λ`: `x ∘_λ (∂ y) = (∂ + λ)(x ∘_λ y)`. -/
  circLambda_partial (x y : V) :
    circLambda x ((Polynomial.X : Polynomial K) • y) =
      (Polynomial.X : Polynomial K) • circLambda x y + mulLambda (K := K) (circLambda x y)
  /-- Derivation compatibility: `x ∘_λ [y_μ z] = [(x ∘_λ y)_{λ+μ} z] + [y_μ (x ∘_λ z)]`. -/
  circ_lambdaMul (x y z : V) :
    applyLeftParam K (circLambda x) (lambdaMul y z) =
      applyRightShifted K (lambdaMul.flip z) (circLambda x y) +
        swapLambdaMu K (applyLeftParam K (lambdaMul y) (circLambda x z))
  /-- Post-Lie associator defect compatibility. -/
  lambdaMul_circ (x y z : V) :
    applyRightShifted K (circLambda.flip z) (lambdaMul x y) =
      (applyLeftParam K (circLambda x) (circLambda y z) -
          swapLambdaMu K (applyLeftParam K (circLambda y) (circLambda x z))) -
        (applyRightShifted K (circLambda.flip z) (circLambda x y) -
          swapLambdaMu K (applyRightShifted K (circLambda.flip z) (circLambda y x)))

/-- Predicate packaging a PLCA structure `circ` on an existing Lie conformal algebra
`(V, [·_λ ·])`. -/
structure IsPLCAStructure [LieConformalAlgebra K V] (circ : V →ₗ[K] V →ₗ[K] (ℕ →₀ V)) :
    Prop where
  /-- Left conformal sesquilinearity `(∂ x) ∘_λ y = -λ (x ∘_λ y)`. -/
  partial_circ (x y : V) :
    circ ((Polynomial.X : Polynomial K) • x) y = -mulLambda (K := K) (circ x y)
  /-- Right conformal sesquilinearity `x ∘_λ (∂ y) = (∂ + λ)(x ∘_λ y)`. -/
  circ_partial (x y : V) :
    circ x ((Polynomial.X : Polynomial K) • y) =
      (Polynomial.X : Polynomial K) • circ x y + mulLambda (K := K) (circ x y)
  /-- Derivation compatibility with `[·_λ ·]`. -/
  circ_lambdaMul (x y z : V) :
    applyLeftParam K (circ x) (ConformalAlgebra.lambdaMul (K := K) y z) =
      applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip z) (circ x y) +
        swapLambdaMu K (applyLeftParam K (ConformalAlgebra.lambdaMul (K := K) y) (circ x z))
  /-- Post-Lie associator defect compatibility. -/
  lambdaMul_circ (x y z : V) :
    applyRightShifted K (circ.flip z) (ConformalAlgebra.lambdaMul (K := K) x y) =
      (applyLeftParam K (circ x) (circ y z) -
          swapLambdaMu K (applyLeftParam K (circ y) (circ x z))) -
        (applyRightShifted K (circ.flip z) (circ x y) -
          swapLambdaMu K (applyRightShifted K (circ.flip z) (circ y x)))

/-- Convert an `IsPLCAStructure` witness into a `PostLieConformalAlgebra` instance. -/
@[expose, instance_reducible] def IsPLCAStructure.toPostLieConformalAlgebra
    [LieConformalAlgebra K V] {circ : V →ₗ[K] V →ₗ[K] (ℕ →₀ V)}
    (h : IsPLCAStructure K V circ) :
    PostLieConformalAlgebra K V where
  circLambda := circ
  partial_circLambda := h.partial_circ
  circLambda_partial := h.circ_partial
  circ_lambdaMul := h.circ_lambdaMul
  lambdaMul_circ := h.lambdaMul_circ

/-- A commutative post-Lie conformal algebra (CPLCA) is a PLCA satisfying
`x ∘_λ y = y ∘_{-∂-λ} x`. -/
class CommutativePostLieConformalAlgebra extends PostLieConformalAlgebra K V where
  /-- Conformal commutativity of `∘_λ`. -/
  circLambda_comm (x y : V) :
    circLambda x y = substNegPartialSubLambda K (circLambda y x)

/-- Predicate packaging a CPLCA structure `circ` on an existing Lie conformal algebra
`(V, [·_λ ·])`. -/
structure IsCPLCAStructure [LieConformalAlgebra K V] (circ : V →ₗ[K] V →ₗ[K] (ℕ →₀ V)) :
    Prop extends IsPLCAStructure K V circ where
  /-- Conformal commutativity `x ∘_λ y = y ∘_{-∂-λ} x`. -/
  circ_comm (x y : V) :
    circ x y = substNegPartialSubLambda K (circ y x)

/-- Convert an `IsCPLCAStructure` witness into a `CommutativePostLieConformalAlgebra`
instance. -/
@[expose, instance_reducible] def IsCPLCAStructure.toCommutativePostLieConformalAlgebra
    [LieConformalAlgebra K V] {circ : V →ₗ[K] V →ₗ[K] (ℕ →₀ V)}
    (h : IsCPLCAStructure K V circ) :
    CommutativePostLieConformalAlgebra K V where
  toPostLieConformalAlgebra := h.toIsPLCAStructure.toPostLieConformalAlgebra
  circLambda_comm := h.circ_comm

end ConformalPostLieClasses

namespace PostLieConformalAlgebra

variable (K : Type u) {V : Type v} [CommRing K] [AddCommGroup V]
  [Module K V] [Module (Polynomial K) V] [IsScalarTower K (Polynomial K) V]
  [PostLieConformalAlgebra K V]

/-- For every `x : V`, the left multiplication operator `L(x)_λ y = x ∘_λ y` is a conformal
derivation of the underlying Lie conformal algebra `(V, [·_λ ·])`. -/
def leftMulConformalDerivation (x : V) : ConformalDerivation K V where
  toLinearMap := circLambda (K := K) x
  partial_comm' y := by
    rw [circLambda_partial]
    abel
  leibniz' y z := circ_lambdaMul (K := K) x y z

/-- Evaluation of `leftMulConformalDerivation`. -/
@[simp, grind =] theorem leftMulConformalDerivation_apply (x y : V) :
    (leftMulConformalDerivation K x).toLinearMap y = circLambda (K := K) x y := by rfl

/-- The sub-adjacent `λ`-bracket `{x_λ y} = x ∘_λ y - y ∘_{-∂-λ} x + [x_λ y]` associated to a
PLCA `V`. -/
noncomputable def subAdjacentLambdaMul : V →ₗ[K] V →ₗ[K] (ℕ →₀ V) where
  toFun x :=
    { toFun := fun y ↦
        circLambda (K := K) x y -
          substNegPartialSubLambda K (circLambda (K := K) y x) +
          ConformalAlgebra.lambdaMul (K := K) x y
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_sub, smul_add] }
  map_add' x₁ x₂ := by
    ext y n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    abel
  map_smul' r x := by
    ext y n
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_add, smul_sub]

/-- Unfolding lemma for `subAdjacentLambdaMul`. -/
theorem subAdjacentLambdaMul_def :
    subAdjacentLambdaMul K (V := V) =
      LinearMap.mk₂ K
        (fun x y ↦
          circLambda (K := K) x y -
            substNegPartialSubLambda K (circLambda (K := K) y x) +
            ConformalAlgebra.lambdaMul (K := K) x y)
        (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
        (fun x y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub]) := by
  ext x y n
  rfl

/-- Evaluation of `subAdjacentLambdaMul`. -/
@[simp, grind =] theorem subAdjacentLambdaMul_apply (x y : V) :
    subAdjacentLambdaMul K x y =
      circLambda (K := K) x y -
        substNegPartialSubLambda K (circLambda (K := K) y x) +
        ConformalAlgebra.lambdaMul (K := K) x y := by rfl

private lemma substNeg_circLambda_partial (x y : V) :
    substNegPartialSubLambda K (circLambda (K := K) y ((Polynomial.X : Polynomial K) • x)) =
      -mulLambda (K := K) (substNegPartialSubLambda K (circLambda (K := K) y x)) := by
  rw [circLambda_partial, map_add, substNegPartialSubLambda_smul_poly,
    substNegPartialSubLambda_mulLambda, bivarAct_sub, bivarAct_X, ← Polynomial.C_neg, bivarAct_C,
    neg_smul]
  abel

private lemma substNeg_partial_circLambda (x y : V) :
    substNegPartialSubLambda K (circLambda (K := K) ((Polynomial.X : Polynomial K) • y) x) =
      (Polynomial.X : Polynomial K) • substNegPartialSubLambda K (circLambda (K := K) y x) +
        mulLambda (K := K) (substNegPartialSubLambda K (circLambda (K := K) y x)) := by
  rw [partial_circLambda, map_neg, substNegPartialSubLambda_mulLambda, bivarAct_sub, bivarAct_X,
    ← Polynomial.C_neg, bivarAct_C, neg_smul]
  abel

/-- Left conformal sesquilinearity for `subAdjacentLambdaMul`: `{(∂ x)_λ y} = -λ {x_λ y}`. -/
theorem subAdjacent_partial_lambdaMul (x y : V) :
    subAdjacentLambdaMul K ((Polynomial.X : Polynomial K) • x) y =
      -mulLambda (K := K) (subAdjacentLambdaMul K x y) := by
  rw [subAdjacentLambdaMul_apply, partial_circLambda, substNeg_circLambda_partial,
    ConformalAlgebra.partial_lambdaMul, subAdjacentLambdaMul_apply, map_add, map_sub]
  abel

/-- Right conformal sesquilinearity for `subAdjacentLambdaMul`: `{x_λ (∂ y)} = (∂ + λ) {x_λ y}`. -/
theorem subAdjacent_lambdaMul_partial (x y : V) :
    subAdjacentLambdaMul K x ((Polynomial.X : Polynomial K) • y) =
      (Polynomial.X : Polynomial K) • subAdjacentLambdaMul K x y +
        mulLambda (K := K) (subAdjacentLambdaMul K x y) := by
  rw [subAdjacentLambdaMul_apply, circLambda_partial, substNeg_partial_circLambda,
    ConformalAlgebra.lambdaMul_partial, subAdjacentLambdaMul_apply, smul_add, smul_sub,
    map_add, map_sub]
  abel

/-- Conformal skew-symmetry for `subAdjacentLambdaMul`: `{x_λ y} = -{y_{-∂-λ} x}`. -/
theorem subAdjacent_lambdaMul_skew (x y : V) :
    subAdjacentLambdaMul K x y =
      -substNegPartialSubLambda K (subAdjacentLambdaMul K y x) := by
  rw [subAdjacentLambdaMul_apply, subAdjacentLambdaMul_apply, map_add, map_sub,
    substNegPartialSubLambda_involutive, LieConformalAlgebra.lambdaMul_skew (K := K) x y]
  abel

/-- Action compatibility for `subAdjacentLambdaMul`:
`{x_λ y} ∘_{λ+μ} z = x ∘_λ (y ∘_μ z) - y ∘_μ (x ∘_λ z)`. -/
theorem subAdjacent_lambdaMul_circ (x y z : V) :
    applyRightShifted K ((circLambda (K := K)).flip z) (subAdjacentLambdaMul K x y) =
      applyLeftParam K (circLambda (K := K) x) (circLambda (K := K) y z) -
        swapLambdaMu K (applyLeftParam K (circLambda (K := K) y) (circLambda (K := K) x z)) := by
  rw [subAdjacentLambdaMul_apply, applyRightShifted_add_right, applyRightShifted_sub_right,
    applyRightShifted_substNegPartialSubLambda K
      (fun u ↦ partial_circLambda (K := K) u z) (circLambda (K := K) y x),
    lambdaMul_circ (K := K) x y z]
  abel

end PostLieConformalAlgebra

section RotaBaxterCorrespondence

variable (K : Type u) {R : Type v} [CommRing K] [AddCommGroup R]
  [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]

private lemma conformal_leibniz_inner_comm [LieConformalAlgebra K R]
    (d : ConformalDerivation K R) (x y : R) :
    applyLeftParam K d.toLinearMap (ConformalAlgebra.lambdaMul (K := K) x y) -
        swapLambdaMu K
          (applyLeftParam K (ConformalAlgebra.lambdaMul (K := K) x) (d.toLinearMap y)) =
      applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip y) (d.toLinearMap x) := by
  rw [d.leibniz' x y]
  abel

/-- If a conformal derivation `d` of a Lie conformal algebra `R` satisfies
`d_λ([x_μ y]) = [x_μ (d_λ y)]` for all `x, y ∈ R` (i.e., `d` commutes with all inner conformal
derivations), then every coefficient of `d_λ x` lies in the center `Z(R)`. -/
theorem ConformalDerivation.center_mem_center [LieConformalAlgebra K R]
    (d : ConformalDerivation K R)
    (hcomm : ∀ x y : R,
      applyLeftParam K d.toLinearMap (ConformalAlgebra.lambdaMul (K := K) x y) =
        swapLambdaMu K
          (applyLeftParam K (ConformalAlgebra.lambdaMul (K := K) x) (d.toLinearMap y))) :
    ∀ x : R, ∀ i : ℕ, d.toLinearMap x i ∈ LieConformalAlgebra.center K R := by
  intro x i
  rw [LieConformalAlgebra.mem_center_iff]
  intro y
  have hzero : applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip y)
      (d.toLinearMap x) = 0 := by
    rw [← conformal_leibniz_inner_comm K d x y, hcomm x y, sub_self]
  exact applyRightShifted_eq_zero_coeff K hzero i

/-- On any PLCA `(R, ∘_λ, [·_λ ·])`, the commutator of left multiplication operators
`L(x)_λ(L(y)_μ z) - L(y)_μ(L(x)_λ z)` equals `L({x_λ y})_{λ+μ} z`, where
`{x_λ y} = x ∘_λ y - y ∘_{-∂-λ} x + [x_λ y]` is the sub-adjacent `λ`-bracket. -/
theorem PostLieConformalAlgebra.rotaBaxter_cd_eq [PostLieConformalAlgebra K R]
    (x y z : R) :
    applyLeftParam K (PostLieConformalAlgebra.circLambda (K := K) x)
        (PostLieConformalAlgebra.circLambda (K := K) y z) -
      swapLambdaMu K (applyLeftParam K (PostLieConformalAlgebra.circLambda (K := K) y)
        (PostLieConformalAlgebra.circLambda (K := K) x z)) =
      applyRightShifted K ((PostLieConformalAlgebra.circLambda (K := K)).flip z)
        (PostLieConformalAlgebra.subAdjacentLambdaMul K x y) :=
  (PostLieConformalAlgebra.subAdjacent_lambdaMul_circ K x y z).symm

private lemma applyRightShifted_flip_comp {g₁ g₂ : R →ₗ[K] (ℕ →₀ R)}
    (T : R →ₗ[Polynomial K] R) (hg : ∀ u : R, g₁ u = g₂ (T u)) (p : ℕ →₀ R) :
    applyRightShifted K g₁ p =
      applyRightShifted K g₂ (p.mapRange T (map_zero T)) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Finsupp.mapRange_add (map_add T), applyRightShifted_add_right, ih₁, ih₂,
      applyRightShifted_add_right]
  | single i u =>
    by_cases hu : u = 0
    · subst hu; simp
    · have h1 : applyRightShifted K g₁ (Finsupp.single i u) =
          trivarAct K ((MvPolynomial.X 1) ^ i) (substAddLambdaMu K (g₁ u)) := by
        rw [applyRightShifted_def]
        exact Finsupp.sum_single_index (by simp)
      have h2 : applyRightShifted K g₂ ((Finsupp.single i u).mapRange T (map_zero T)) =
          trivarAct K ((MvPolynomial.X 1) ^ i) (substAddLambdaMu K (g₂ (T u))) := by
        rw [Finsupp.mapRange_single, applyRightShifted_def]
        exact Finsupp.sum_single_index (by simp)
      rw [h1, h2, hg u]

/-- If `R` has trivial center `Z(R) = ⊥` and a PLCA structure `∘_λ` is given by
`x ∘_λ y = [T(x)_λ y]` for a `K[∂]`-linear map `T : R →ₗ[Polynomial K] R`, then `T` is a
Rota--Baxter operator of weight `1` on `R`. -/
theorem PostLieConformalAlgebra.rotaBaxter_of_ad_eq [PostLieConformalAlgebra K R]
    (hZ : LieConformalAlgebra.center K R = ⊥) (T : R →ₗ[Polynomial K] R)
    (hT : ∀ x y : R, PostLieConformalAlgebra.circLambda (K := K) x y =
      ConformalAlgebra.lambdaMul (K := K) (T x) y) :
    IsLieConformalRotaBaxterOp K R (1 : K) T := by
  intro x y
  have hsub : PostLieConformalAlgebra.subAdjacentLambdaMul K x y =
      ConformalAlgebra.lambdaMul (K := K) (T x) y +
        ConformalAlgebra.lambdaMul (K := K) x (T y) +
        (1 : K) • ConformalAlgebra.lambdaMul (K := K) x y := by
    rw [PostLieConformalAlgebra.subAdjacentLambdaMul_apply, hT x y, hT y x, one_smul]
    have hskew' : -substNegPartialSubLambda K (ConformalAlgebra.lambdaMul (K := K) (T y) x) =
        ConformalAlgebra.lambdaMul (K := K) x (T y) :=
      (LieConformalAlgebra.lambdaMul_skew (K := K) x (T y)).symm
    rw [sub_eq_add_neg, hskew']
  have hcd_z : ∀ z : R,
      applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip z)
        (ConformalAlgebra.lambdaMul (K := K) (T x) (T y) -
          (ConformalAlgebra.lambdaMul (K := K) (T x) y +
            ConformalAlgebra.lambdaMul (K := K) x (T y) +
            (1 : K) • ConformalAlgebra.lambdaMul (K := K) x y).mapRange T (map_zero T)) = 0 := by
    intro z
    have hcd := PostLieConformalAlgebra.rotaBaxter_cd_eq K x y z
    have hcx : PostLieConformalAlgebra.circLambda (K := K) x =
        ConformalAlgebra.lambdaMul (K := K) (T x) := LinearMap.ext fun w ↦ hT x w
    have hcy : PostLieConformalAlgebra.circLambda (K := K) y =
        ConformalAlgebra.lambdaMul (K := K) (T y) := LinearMap.ext fun w ↦ hT y w
    have hrhs := applyRightShifted_flip_comp K
      (g₁ := (PostLieConformalAlgebra.circLambda (K := K)).flip z)
      (g₂ := (ConformalAlgebra.lambdaMul (K := K)).flip z)
      T (fun u ↦ hT u z)
      (PostLieConformalAlgebra.subAdjacentLambdaMul K x y)
    rw [hcx, hcy, LieConformalAlgebra.lambdaMul_jacobi, hrhs, hsub] at hcd
    rw [applyRightShifted_sub_right, sub_eq_zero]
    exact hcd
  ext n
  have hmem : (ConformalAlgebra.lambdaMul (K := K) (T x) (T y) -
      (ConformalAlgebra.lambdaMul (K := K) (T x) y +
        ConformalAlgebra.lambdaMul (K := K) x (T y) +
        (1 : K) • ConformalAlgebra.lambdaMul (K := K) x y).mapRange T (map_zero T)) n ∈
      LieConformalAlgebra.center K R := by
    rw [LieConformalAlgebra.mem_center_iff]
    intro z
    exact applyRightShifted_eq_zero_coeff K (hcd_z z) n
  rw [hZ, Submodule.mem_bot, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at hmem
  exact hmem

/-- Every PLCA structure on a complete Lie conformal algebra `R` is induced by a weight-1
Rota--Baxter operator `T : R →ₗ[Polynomial K] R` via `x ∘_λ y = [T(x)_λ y]`. -/
theorem PostLieConformalAlgebra.rotaBaxter_of_complete [PostLieConformalAlgebra K R]
    (hcomp : LieConformalAlgebra.IsComplete K R) :
    ∃ T : R →ₗ[Polynomial K] R,
      IsLieConformalRotaBaxterOp K R (1 : K) T ∧
        ∀ x y : R, PostLieConformalAlgebra.circLambda (K := K) x y =
          ConformalAlgebra.lambdaMul (K := K) (T x) y := by
  rcases hcomp with ⟨hZ, hsurj⟩
  have had_inj : ∀ a₁ a₂ : R,
      (∀ y : R, ConformalAlgebra.lambdaMul (K := K) a₁ y =
        ConformalAlgebra.lambdaMul (K := K) a₂ y) → a₁ = a₂ := by
    intro a₁ a₂ h
    have hmem : a₁ - a₂ ∈ LieConformalAlgebra.center K R := by
      rw [LieConformalAlgebra.mem_center_iff]
      intro y
      simp [h y]
    rw [hZ, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  choose T_fun hT_der using fun x : R ↦
    hsurj (PostLieConformalAlgebra.leftMulConformalDerivation K x)
  have hT_eq : ∀ x y : R,
      PostLieConformalAlgebra.circLambda (K := K) x y =
        ConformalAlgebra.lambdaMul (K := K) (T_fun x) y := fun x y ↦ by
    simpa using congr_arg (fun d : ConformalDerivation K R ↦ d.toLinearMap y) (hT_der x)
  let T : R →ₗ[Polynomial K] R :=
    { toFun := T_fun
      map_add' := fun x₁ x₂ ↦ had_inj _ _ fun y ↦ by
        rw [← hT_eq, map_add, LinearMap.add_apply, hT_eq, hT_eq, map_add, LinearMap.add_apply]
      map_smul' := fun f x ↦ by
        simp only [RingHom.id_apply]
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ =>
          simp only [add_smul]
          have hadd : T_fun (f₁ • x + f₂ • x) = T_fun (f₁ • x) + T_fun (f₂ • x) :=
            had_inj _ _ fun y ↦ by
              rw [← hT_eq, map_add, LinearMap.add_apply, hT_eq, hT_eq, map_add,
                LinearMap.add_apply]
          rw [hadd, ih₁, ih₂]
        | monomial n c =>
          induction n with
          | zero =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one]
            have hc : ∀ u : R, (Polynomial.C c : Polynomial K) • u = c • u := fun u ↦ by
              change algebraMap K (Polynomial K) c • u = c • u
              exact algebraMap_smul (Polynomial K) c u
            rw [hc, hc]
            exact had_inj _ _ fun y ↦ by
              rw [← hT_eq, map_smul, LinearMap.smul_apply, hT_eq, map_smul, LinearMap.smul_apply]
          | succ n ih =>
            have hsucc : Polynomial.monomial (n + 1) c =
                (Polynomial.X : Polynomial K) * Polynomial.monomial n c := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
                pow_succ', mul_left_comm]
            rw [hsucc, mul_smul, mul_smul]
            have hX : ∀ u : R, T_fun ((Polynomial.X : Polynomial K) • u) =
                (Polynomial.X : Polynomial K) • T_fun u := fun u ↦
              had_inj _ _ fun y ↦ by
                rw [← hT_eq, PostLieConformalAlgebra.partial_circLambda, hT_eq,
                  ConformalAlgebra.partial_lambdaMul]
            rw [hX, ih] }
  refine ⟨T, PostLieConformalAlgebra.rotaBaxter_of_ad_eq K hZ T hT_eq, hT_eq⟩

/-- The `λ`-product `x ∘_λ y = [T(x)_λ y]` induced by a `K[∂]`-linear endomorphism `T`. -/
noncomputable def IsLieConformalRotaBaxterOp.toCircLambda [LieConformalAlgebra K R]
    (T : R →ₗ[Polynomial K] R) :
    R →ₗ[K] R →ₗ[K] (ℕ →₀ R) :=
  (ConformalAlgebra.lambdaMul (K := K)).comp (T.restrictScalars K)

/-- Evaluation of `IsLieConformalRotaBaxterOp.toCircLambda`. -/
@[simp, grind =] theorem IsLieConformalRotaBaxterOp.toCircLambda_apply [LieConformalAlgebra K R]
    (T : R →ₗ[Polynomial K] R) (x y : R) :
    IsLieConformalRotaBaxterOp.toCircLambda K T x y =
      ConformalAlgebra.lambdaMul (K := K) (T x) y := by rfl

/-- Conversely, every weight-1 Rota--Baxter operator `T` on a Lie conformal algebra `R` induces
a PLCA structure `x ∘_λ y = [T(x)_λ y]` on `R`. -/
theorem IsLieConformalRotaBaxterOp.toPLCAStructure [LieConformalAlgebra K R]
    {T : R →ₗ[Polynomial K] R}
    (hT : IsLieConformalRotaBaxterOp K R (1 : K) T) :
    IsPLCAStructure K R (IsLieConformalRotaBaxterOp.toCircLambda K T) where
  partial_circ x y := by
    simp only [IsLieConformalRotaBaxterOp.toCircLambda_apply, map_smul,
      ConformalAlgebra.partial_lambdaMul]
  circ_partial x y := by
    simp only [IsLieConformalRotaBaxterOp.toCircLambda_apply, ConformalAlgebra.lambdaMul_partial]
  circ_lambdaMul x y z := by
    simp only [IsLieConformalRotaBaxterOp.toCircLambda_apply]
    rw [← LieConformalAlgebra.lambdaMul_jacobi (K := K) (T x) y z]
    abel
  lambdaMul_circ x y z := by
    let c := IsLieConformalRotaBaxterOp.toCircLambda K T
    have hc_part : ∀ u : R, c.flip z ((Polynomial.X : Polynomial K) • u) =
        -mulLambda (K := K) (c.flip z u) := fun u ↦ by
      simp only [LinearMap.flip_apply, c, IsLieConformalRotaBaxterOp.toCircLambda_apply, map_smul,
        ConformalAlgebra.partial_lambdaMul]
    have hswap : swapLambdaMu K (applyRightShifted K (c.flip z) (c y x)) =
        applyRightShifted K (c.flip z) (substNegPartialSubLambda K (c y x)) :=
      (applyRightShifted_substNegPartialSubLambda K hc_part (c y x)).symm
    have hflip : ∀ p : ℕ →₀ R,
        applyRightShifted K (c.flip z) p =
          applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip z)
            (p.mapRange T (map_zero T)) :=
      applyRightShifted_flip_comp K
        (g₁ := c.flip z)
        (g₂ := (ConformalAlgebra.lambdaMul (K := K)).flip z)
        T fun u ↦ rfl
    have hskew' : -substNegPartialSubLambda K (c y x) =
        ConformalAlgebra.lambdaMul (K := K) x (T y) :=
      (LieConformalAlgebra.lambdaMul_skew (K := K) x (T y)).symm
    have hsum : applyRightShifted K (c.flip z) (ConformalAlgebra.lambdaMul (K := K) x y) +
        (applyRightShifted K (c.flip z) (c x y) -
          swapLambdaMu K (applyRightShifted K (c.flip z) (c y x))) =
        applyLeftParam K (c x) (c y z) -
          swapLambdaMu K (applyLeftParam K (c y) (c x z)) := by
      rw [hswap, ← applyRightShifted_sub_right, ← applyRightShifted_add_right, hflip]
      have harg : ConformalAlgebra.lambdaMul (K := K) x y +
          (c x y - substNegPartialSubLambda K (c y x)) =
          ConformalAlgebra.lambdaMul (K := K) (T x) y +
            ConformalAlgebra.lambdaMul (K := K) x (T y) +
            (1 : K) • ConformalAlgebra.lambdaMul (K := K) x y := by
        rw [sub_eq_add_neg, hskew', one_smul]
        change ConformalAlgebra.lambdaMul (K := K) x y +
          (ConformalAlgebra.lambdaMul (K := K) (T x) y +
            ConformalAlgebra.lambdaMul (K := K) x (T y)) = _
        abel
      rw [harg, ← hT x y, ← LieConformalAlgebra.lambdaMul_jacobi]
      rfl
    rw [← hsum]
    abel

end RotaBaxterCorrespondence

end Conformal
