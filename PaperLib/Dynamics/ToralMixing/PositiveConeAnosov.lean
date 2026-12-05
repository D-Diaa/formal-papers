module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralConjugacy
public import PaperLib.Dynamics.Torus.Automorphism
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralLift
import PaperLib.Dynamics.ToralMixing.PositiveConeCocycle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Dynamics.CatMap

/-!
# Positive-Cone Area-Preserving Anosov Diffeomorphisms on the Two-Torus

This module develops smooth $\mathbb{Z}^2$-equivariant diffeomorphisms on `EuclideanTorus 2` and
`UnitAddTorus (Fin 2)`, smooth Anosov splittings, and the positive-cone hyperbolicity criterion:
any $C^2$ area-preserving $\mathbb{Z}^2$-equivariant diffeomorphism
$F : \mathbb{R}^2 \simeq_t \mathbb{R}^2$ whose Jacobian matrix satisfies $\det DF(x) = 1$ and
lies entrywise above a positive matrix $M$ with column and row sums strictly exceeding $1$
admits a continuous $\mathbb{Z}^2$-periodic invariant Anosov splitting, is two-sided expansive,
satisfies two-sided shadowing (hence is topologically Anosov), and is topologically conjugate
to the linear toral automorphism induced by its homology matrix $A$.

## Main declarations

- `Dynamics.IsToralLiftEquivariant`, `Dynamics.toralHomeomorphOfLift`,
  `Dynamics.unitAddTorusHomeomorphOfLift`: $\mathbb{Z}^2$-equivariance of lifts and the induced
  toral homeomorphisms on `EuclideanTorus 2` and `UnitAddTorus (Fin 2)`.
- `Dynamics.jacobianMatrix2`, `Dynamics.IsSmoothAnosovTorusTwo`,
  `Dynamics.HasPositiveDetOneJacobian`: $2 \times 2$ Jacobian matrices in the standard Euclidean
  basis, smooth Anosov toral diffeomorphisms, and the positive-cone Jacobian criterion.
- `Dynamics.isSmoothAnosovTorusTwo_of_hasPositiveDetOneJacobian`: smooth Anosov splitting from
  nested positive-cone intersections.
- `Dynamics.isTwoSidedExpansive_toralHomeomorphOfLift`,
  `Dynamics.hasTwoSidedShadowing_toralHomeomorphOfLift`,
  `Dynamics.isTopologicalAnosov_of_hasPositiveDetOneJacobian`: global two-sided expansivity,
  Banach-contraction shadowing via the non-autonomous Green's operator, and topological Anosov
  property.
- `Dynamics.exists_topologicalConjugacy_toralAuto_of_hasPositiveDetOneJacobian`,
  `Dynamics.exists_topologicalConjugacy_matrixEndomorphism_of_hasPositiveDetOneJacobian`:
  topological conjugacy to `toralAuto hA` and `UnitAddTorus.matrixEndomorphism A`.
- `Dynamics.hasPositiveDetOneJacobian_catMap`, `Dynamics.isSmoothAnosovTorusTwo_catMap`,
  `Dynamics.not_isSmoothAnosovTorusTwo_one`: nontrivial positive and negative witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix Metric Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. $\mathbb{Z}^2$-equivariant lifts and induced torus homeomorphisms -/

section ToralLiftHomeomorph

/-- A map $F : E_2 \to E_2$ is $\mathbb{Z}^2$-equivariant for an integer matrix
$A \in M_2(\mathbb{Z})$ if $F(x + \iota_2(k)) = F(x) + \iota_2(Ak)$ for all $x \in E_2$ and
$k \in \mathbb{Z}^2$. -/
def IsToralLiftEquivariant (A : Matrix (Fin 2) (Fin 2) ℤ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ),
    F (x + euclideanIntCastHom 2 k) = F x + euclideanIntCastHom 2 (A *ᵥ k)

/-- Definitional unfolding of `Dynamics.IsToralLiftEquivariant`. -/
lemma isToralLiftEquivariant_def (A : Matrix (Fin 2) (Fin 2) ℤ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsToralLiftEquivariant A F =
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ),
        F (x + euclideanIntCastHom 2 k) = F x + euclideanIntCastHom 2 (A *ᵥ k)) := rfl

/-- Characterization of `Dynamics.IsToralLiftEquivariant`. -/
@[simp, grind =] lemma isToralLiftEquivariant_iff {A : Matrix (Fin 2) (Fin 2) ℤ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsToralLiftEquivariant A F ↔
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ),
        F (x + euclideanIntCastHom 2 k) = F x + euclideanIntCastHom 2 (A *ᵥ k) := Iff.rfl

/-- Inverse lifts of unimodular $\mathbb{Z}^2$-equivariant homeomorphisms are equivariant for
`unimodularInvMatrix A`. -/
theorem IsToralLiftEquivariant.symm {A : Matrix (Fin 2) (Fin 2) ℤ}
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    IsToralLiftEquivariant (unimodularInvMatrix A) F.symm :=
  toralLift_symm_equivariant hA hF

/-- Natural iterates of a $\mathbb{Z}^2$-equivariant map are equivariant for $A^n$. -/
theorem IsToralLiftEquivariant.iterate {A : Matrix (Fin 2) (Fin 2) ℤ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : IsToralLiftEquivariant A F) (n : ℕ) :
    IsToralLiftEquivariant (A ^ n) (F^[n]) := by
  induction n with
  | zero => intro x k; simp
  | succ n ih =>
    intro x k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x k, hF,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- The torus homeomorphism `EuclideanTorus 2 ≃ₜ EuclideanTorus 2` induced by a unimodular
$\mathbb{Z}^2$-equivariant homeomorphism `F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def toralHomeomorphOfLift
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    EuclideanTorus 2 ≃ₜ EuclideanTorus 2 :=
  let mkC : C(EuclideanSpace ℝ (Fin 2), EuclideanTorus 2) :=
    ⟨euclideanTorusMk 2, continuous_euclideanTorusMk 2⟩
  let hq : IsQuotientMap mkC :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := euclideanIntLattice 2)).isQuotientMap
  let Gf : C(EuclideanSpace ℝ (Fin 2), EuclideanTorus 2) := ⟨_, mkC.continuous.comp F.continuous⟩
  have hfacF : Function.FactorsThrough Gf mkC := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hxy
    change euclideanTorusMk 2 (F x) = euclideanTorusMk 2 (F y)
    rw [eq_add_of_sub_eq' hk.symm, hF y k]; exact euclideanTorusMk_eq_iff.mpr (by simp)
  let fwd : C(EuclideanTorus 2, EuclideanTorus 2) := hq.lift Gf hfacF
  let Gb : C(EuclideanSpace ℝ (Fin 2), EuclideanTorus 2) :=
    ⟨_, mkC.continuous.comp F.symm.continuous⟩
  have hfacB : Function.FactorsThrough Gb mkC := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hxy
    change euclideanTorusMk 2 (F.symm x) = euclideanTorusMk 2 (F.symm y)
    rw [eq_add_of_sub_eq' hk.symm, hF.symm hA y k]; exact euclideanTorusMk_eq_iff.mpr (by simp)
  let bwd : C(EuclideanTorus 2, EuclideanTorus 2) := hq.lift Gb hfacB
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 q
      have hf : fwd (mkC x) = Gf x := DFunLike.congr_fun (hq.lift_comp Gf hfacF) x
      have hb : bwd (mkC (F x)) = Gb (F x) := DFunLike.congr_fun (hq.lift_comp Gb hfacB) (F x)
      change bwd (fwd (mkC x)) = mkC x
      rw [hf]; change bwd (mkC (F x)) = mkC x; rw [hb]; simp [Gb, mkC, F.symm_apply_apply]
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 q
      have hb : bwd (mkC x) = Gb x := DFunLike.congr_fun (hq.lift_comp Gb hfacB) x
      have hf : fwd (mkC (F.symm x)) = Gf (F.symm x) :=
        DFunLike.congr_fun (hq.lift_comp Gf hfacF) (F.symm x)
      change fwd (bwd (mkC x)) = mkC x
      rw [hb]; change fwd (mkC (F.symm x)) = mkC x; rw [hf]; simp [Gf, mkC, F.apply_symm_apply]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Forward evaluation of `Dynamics.toralHomeomorphOfLift` on quotient classes. -/
@[simp, grind =] lemma toralHomeomorphOfLift_mk
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toralHomeomorphOfLift F hF hA (euclideanTorusMk 2 x) = euclideanTorusMk 2 (F x) := by
  let mkC : C(EuclideanSpace ℝ (Fin 2), EuclideanTorus 2) :=
    ⟨euclideanTorusMk 2, continuous_euclideanTorusMk 2⟩
  let hq : IsQuotientMap mkC :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := euclideanIntLattice 2)).isQuotientMap
  let Gf : C(EuclideanSpace ℝ (Fin 2), EuclideanTorus 2) := ⟨_, mkC.continuous.comp F.continuous⟩
  have hfacF : Function.FactorsThrough Gf mkC := fun u v huv ↦ by
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp huv
    change euclideanTorusMk 2 (F u) = euclideanTorusMk 2 (F v)
    rw [eq_add_of_sub_eq' hk.symm, hF v k]; exact euclideanTorusMk_eq_iff.mpr (by simp)
  exact DFunLike.congr_fun (hq.lift_comp Gf hfacF) x

/-- Inverse evaluation of `Dynamics.toralHomeomorphOfLift` on quotient classes. -/
@[simp, grind =] lemma toralHomeomorphOfLift_symm_mk
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (toralHomeomorphOfLift F hF hA).symm (euclideanTorusMk 2 x) =
      euclideanTorusMk 2 (F.symm x) := by
  apply (toralHomeomorphOfLift F hF hA).injective
  rw [Homeomorph.apply_symm_apply, toralHomeomorphOfLift_mk, F.apply_symm_apply]

/-- Semiconjugacy between `F` and `Dynamics.toralHomeomorphOfLift F hF hA` via `euclideanTorusMk 2`.
-/
theorem semiconj_euclideanTorusMk_toralHomeomorphOfLift
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    Function.Semiconj (euclideanTorusMk 2) F (toralHomeomorphOfLift F hF hA) :=
  fun x ↦ (toralHomeomorphOfLift_mk F hF hA x).symm

/-- The unit-torus homeomorphism `UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2)` induced by `F` via
`Dynamics.euclideanTorusHomeomorphUnitAddTorus 2`. -/
noncomputable def unitAddTorusHomeomorphOfLift
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) :=
  ((euclideanTorusHomeomorphUnitAddTorus 2).symm.trans (toralHomeomorphOfLift F hF hA)).trans
    (euclideanTorusHomeomorphUnitAddTorus 2)

/-- Definitional unfolding of `Dynamics.unitAddTorusHomeomorphOfLift`. -/
lemma unitAddTorusHomeomorphOfLift_def
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    unitAddTorusHomeomorphOfLift F hF hA =
      ((euclideanTorusHomeomorphUnitAddTorus 2).symm.trans (toralHomeomorphOfLift F hF hA)).trans
        (euclideanTorusHomeomorphUnitAddTorus 2) := rfl

/-- Evaluation of `Dynamics.unitAddTorusHomeomorphOfLift` on coordinatewise `UnitAddCircle` classes.
-/
@[simp] lemma unitAddTorusHomeomorphOfLift_coe
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    unitAddTorusHomeomorphOfLift F hF hA (fun j ↦ (v.ofLp j : UnitAddCircle)) i =
      ((F v).ofLp i : UnitAddCircle) := by
  rw [unitAddTorusHomeomorphOfLift_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
    euclideanTorusHomeomorphUnitAddTorus_symm_coe]
  simp only [WithLp.toLp_ofLp, toralHomeomorphOfLift_mk,
    euclideanTorusHomeomorphUnitAddTorus_mk]

/-- Inverse evaluation of `Dynamics.unitAddTorusHomeomorphOfLift` on coordinatewise `UnitAddCircle`
classes. -/
@[simp] lemma unitAddTorusHomeomorphOfLift_symm_coe
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (unitAddTorusHomeomorphOfLift F hF hA).symm (fun j ↦ (v.ofLp j : UnitAddCircle)) i =
      ((F.symm v).ofLp i : UnitAddCircle) := by
  have h1 : (unitAddTorusHomeomorphOfLift F hF hA).symm (fun j ↦ (v.ofLp j : UnitAddCircle)) =
      fun j ↦ ((F.symm v).ofLp j : UnitAddCircle) := by
    apply (unitAddTorusHomeomorphOfLift F hF hA).injective
    rw [Homeomorph.apply_symm_apply]
    ext j
    rw [unitAddTorusHomeomorphOfLift_coe, F.apply_symm_apply]
  exact congrFun h1 i

/-- Semiconjugacy between `toralHomeomorphOfLift` and `unitAddTorusHomeomorphOfLift`. -/
theorem semiconj_euclideanTorusHomeomorphUnitAddTorus_ofLift
    (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsToralLiftEquivariant A F) (hA : |A.det| = 1) :
    Function.Semiconj (euclideanTorusHomeomorphUnitAddTorus 2)
      (toralHomeomorphOfLift F hF hA) (unitAddTorusHomeomorphOfLift F hF hA) := fun x ↦ by
  rw [unitAddTorusHomeomorphOfLift_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]

/-- Semiconjugacy between `toralAuto hA` on `EuclideanTorus 2` and
`UnitAddTorus.matrixEndomorphism A` on `UnitAddTorus (Fin 2)`. -/
theorem semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : |A.det| = 1) :
    Function.Semiconj (euclideanTorusHomeomorphUnitAddTorus 2)
      (toralAuto hA) (UnitAddTorus.matrixEndomorphism A) := fun q ↦ by
  obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk 2 q
  ext i
  rw [toralAuto_mk, euclideanTorusHomeomorphUnitAddTorus_mk,
    show euclideanTorusHomeomorphUnitAddTorus 2 (euclideanTorusMk 2 v) =
      fun j ↦ (v.ofLp j : UnitAddCircle) from funext fun _ ↦ rfl,
    UnitAddTorus.matrixEndomorphism_coe]
  simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct]

end ToralLiftHomeomorph

/-! ### 2. $2 \times 2$ Jacobian matrices, smooth Anosov toral diffeomorphisms, and positive cones
-/

section SmoothAnosovDefs

/-- The $2 \times 2$ Jacobian matrix of
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` at `x` in the standard orthonormal basis
`EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def jacobianMatrix2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ F x).toLinearMap

/-- Definitional unfolding of `Dynamics.jacobianMatrix2`. -/
lemma jacobianMatrix2_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 F x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ F x).toLinearMap := rfl

/-- Entrywise evaluation of `Dynamics.jacobianMatrix2`. -/
@[simp, grind =] lemma jacobianMatrix2_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    jacobianMatrix2 F x i j =
      (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ j)).ofLp i := by
  simp [jacobianMatrix2_def, LinearMap.toMatrix_apply]

/-- Action of `fderiv ℝ F x` in standard coordinates coincides with multiplication by
`Dynamics.jacobianMatrix2 F x`. -/
theorem fderiv_ofLp_eq_jacobianMatrix2_mulVec
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x v : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ F x v).ofLp = jacobianMatrix2 F x *ᵥ v.ofLp := by
  have hv : v = v.ofLp 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v.ofLp 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  ext i
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, jacobianMatrix2_apply]
  ring

/-- Chain rule for `Dynamics.jacobianMatrix2`. -/
theorem jacobianMatrix2_comp
    {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jacobianMatrix2 (G ∘ F) x = jacobianMatrix2 G (F x) * jacobianMatrix2 F x := by
  rw [jacobianMatrix2_def, fderiv_comp x hG hF]
  exact LinearMap.toMatrix_comp _ _ _ _ _

/-- The Jacobian of the identity map is the identity matrix. -/
@[simp] lemma jacobianMatrix2_id (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 id x = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp [jacobianMatrix2_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply]

/-- Inverse Jacobian identity: `jacobianMatrix2 F.symm y * jacobianMatrix2 F (F.symm y) = 1`. -/
theorem jacobianMatrix2_symm_mul
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hF : Differentiable ℝ F) (hFinv : Differentiable ℝ F.symm)
    (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 F.symm y * jacobianMatrix2 F (F.symm y) = 1 := by
  have hcomp : (⇑F.symm ∘ ⇑F) = id := funext F.symm_apply_apply
  have h1 := jacobianMatrix2_comp (hG := hFinv (F (F.symm y))) (hF := hF (F.symm y))
  rw [hcomp, F.apply_symm_apply, jacobianMatrix2_id] at h1
  exact h1.symm

/-- Inverse Jacobian identity: `jacobianMatrix2 F (F.symm y) * jacobianMatrix2 F.symm y = 1`. -/
theorem jacobianMatrix2_mul_symm
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hF : Differentiable ℝ F) (hFinv : Differentiable ℝ F.symm)
    (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 F (F.symm y) * jacobianMatrix2 F.symm y = 1 := by
  have hcomp : (⇑F ∘ ⇑F.symm) = id := funext F.apply_symm_apply
  have h1 := jacobianMatrix2_comp (hG := hF (F.symm y)) (hF := hFinv y)
  rw [hcomp, jacobianMatrix2_id] at h1
  exact h1.symm

/-- $\mathbb{Z}^2$-periodicity of `Dynamics.jacobianMatrix2` for $\mathbb{Z}^2$-equivariant maps. -/
theorem jacobianMatrix2_periodic {A : Matrix (Fin 2) (Fin 2) ℤ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : IsToralLiftEquivariant A F) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2 → ℤ) :
    jacobianMatrix2 F (x + euclideanIntCastHom 2 k) = jacobianMatrix2 F x := by
  have hshift : (fun y ↦ F (y + euclideanIntCastHom 2 k)) =
      (fun y ↦ F y + euclideanIntCastHom 2 (A *ᵥ k)) := funext fun y ↦ hF y k
  have hfd : fderiv ℝ F (x + euclideanIntCastHom 2 k) = fderiv ℝ F x := by
    have h1 : fderiv ℝ (fun y ↦ F (y + euclideanIntCastHom 2 k)) x =
        fderiv ℝ F (x + euclideanIntCastHom 2 k) := fderiv_comp_add_right _
    have h2 : fderiv ℝ (fun y ↦ F y + euclideanIntCastHom 2 (A *ᵥ k)) x = fderiv ℝ F x :=
      fderiv_add_const _
    rw [← h1, hshift, h2]
  simp [jacobianMatrix2_def, hfd]

/-- Continuity of `Dynamics.jacobianMatrix2 F` for $C^1$ maps `F`. -/
theorem continuous_jacobianMatrix2
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ 1 F) :
    Continuous (jacobianMatrix2 F) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have heval : Continuous (fun x ↦ fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.basisFun (Fin 2) ℝ j)).continuous.comp hfd
  exact ((PiLp.continuous_apply 2 _ i).comp heval).congr fun x ↦
    (jacobianMatrix2_apply F x i j).symm

/-- The Jacobian matrix of a linear toral lift `euclideanLinearHomeomorph hA` is the constant real
matrix `A.map Int.cast`. -/
@[simp] lemma jacobianMatrix2_euclideanLinearHomeomorph {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : |A.det| = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 (euclideanLinearHomeomorph hA) x = A.map (Int.cast : ℤ → ℝ) := by
  ext i j
  have hfd : fderiv ℝ (euclideanLinearHomeomorph hA) x = euclideanMatrixCLM A :=
    (euclideanMatrixCLM A).hasFDerivAt.fderiv
  rw [jacobianMatrix2_apply, hfd, euclideanMatrixCLM_apply]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

/-- A $\mathbb{Z}^2$-equivariant $C^1$ diffeomorphism `F : E_2 ≃ₜ E_2` with unimodular homology
matrix `A` is a smooth Anosov toral diffeomorphism if there exist continuous $\mathbb{Z}^2$-periodic
unit vector fields `eu, es` linearly independent at every point, $DF$-invariant, and uniformly
expanded / contracted at exponential rates $\mu^n$ and $\mu^{-n}$ ($\mu > 1$, $C \ge 1$). -/
def IsSmoothAnosovTorusTwo (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
    ∃ (eu es : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (C μ : ℝ),
      1 ≤ C ∧ 1 < μ ∧ Continuous eu ∧ Continuous es ∧
      (∀ x k, eu (x + euclideanIntCastHom 2 k) = eu x) ∧
      (∀ x k, es (x + euclideanIntCastHom 2 k) = es x) ∧
      (∀ x, ‖eu x‖ = 1) ∧ (∀ x, ‖es x‖ = 1) ∧
      (∀ x, LinearIndependent ℝ ![eu x, es x]) ∧
      (∀ x, ∃ c : ℝ, fderiv ℝ F x (eu x) = c • eu (F x)) ∧
      (∀ x, ∃ c : ℝ, fderiv ℝ F x (es x) = c • es (F x)) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
        C⁻¹ * μ ^ n ≤ ‖fderiv ℝ (⇑F)^[n] x (eu x)‖) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
        ‖fderiv ℝ (⇑F)^[n] x (es x)‖ ≤ C * μ ^ (-(n : ℤ)))

/-- Definitional unfolding of `Dynamics.IsSmoothAnosovTorusTwo`. -/
lemma isSmoothAnosovTorusTwo_def (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (A : Matrix (Fin 2) (Fin 2) ℤ) :
    IsSmoothAnosovTorusTwo F A =
      (IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
        ∃ (eu es : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (C μ : ℝ),
          1 ≤ C ∧ 1 < μ ∧ Continuous eu ∧ Continuous es ∧
          (∀ x k, eu (x + euclideanIntCastHom 2 k) = eu x) ∧
          (∀ x k, es (x + euclideanIntCastHom 2 k) = es x) ∧
          (∀ x, ‖eu x‖ = 1) ∧ (∀ x, ‖es x‖ = 1) ∧ (∀ x, LinearIndependent ℝ ![eu x, es x]) ∧
          (∀ x, ∃ c : ℝ, fderiv ℝ F x (eu x) = c • eu (F x)) ∧
          (∀ x, ∃ c : ℝ, fderiv ℝ F x (es x) = c • es (F x)) ∧
          (∀ n x, C⁻¹ * μ ^ n ≤ ‖fderiv ℝ (⇑F)^[n] x (eu x)‖) ∧
          (∀ n x, ‖fderiv ℝ (⇑F)^[n] x (es x)‖ ≤ C * μ ^ (-(n : ℤ)))) := rfl

/-- Characterization of `Dynamics.IsSmoothAnosovTorusTwo`. -/
@[simp, grind =] lemma isSmoothAnosovTorusTwo_iff
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)} {A : Matrix (Fin 2) (Fin 2) ℤ} :
    IsSmoothAnosovTorusTwo F A ↔
      IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
        ∃ (eu es : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (C μ : ℝ),
          1 ≤ C ∧ 1 < μ ∧ Continuous eu ∧ Continuous es ∧
          (∀ x k, eu (x + euclideanIntCastHom 2 k) = eu x) ∧
          (∀ x k, es (x + euclideanIntCastHom 2 k) = es x) ∧
          (∀ x, ‖eu x‖ = 1) ∧ (∀ x, ‖es x‖ = 1) ∧ (∀ x, LinearIndependent ℝ ![eu x, es x]) ∧
          (∀ x, ∃ c : ℝ, fderiv ℝ F x (eu x) = c • eu (F x)) ∧
          (∀ x, ∃ c : ℝ, fderiv ℝ F x (es x) = c • es (F x)) ∧
          (∀ n x, C⁻¹ * μ ^ n ≤ ‖fderiv ℝ (⇑F)^[n] x (eu x)‖) ∧
          (∀ n x, ‖fderiv ℝ (⇑F)^[n] x (es x)‖ ≤ C * μ ^ (-(n : ℤ))) := Iff.rfl

/-- Positive-cone determinant-$1$ Jacobian criterion: `F` is a $C^2$ $\mathbb{Z}^2$-equivariant
diffeomorphism with unimodular homology matrix `A`, and `M` is an entrywise strictly positive
$2 \times 2$ lower-bound matrix whose column sums and row sums strictly exceed $1$, such that
$\det J_F(x) = 1$ and $M_{ij} \le (J_F(x))_{ij}$ everywhere on $E_2$. -/
def HasPositiveDetOneJacobian (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 2 F ∧ ContDiff ℝ 2 F.symm ∧
    (∀ i j, 0 < M i j) ∧ 1 < M 0 0 + M 1 0 ∧ 1 < M 0 1 + M 1 1 ∧
    1 < M 1 1 + M 1 0 ∧ 1 < M 0 1 + M 0 0 ∧
    ∀ x, (jacobianMatrix2 F x).det = 1 ∧ ∀ i j, M i j ≤ jacobianMatrix2 F x i j

/-- Definitional unfolding of `Dynamics.HasPositiveDetOneJacobian`. -/
lemma hasPositiveDetOneJacobian_def (F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasPositiveDetOneJacobian F A M =
      (IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 2 F ∧ ContDiff ℝ 2 F.symm ∧
        (∀ i j, 0 < M i j) ∧ 1 < M 0 0 + M 1 0 ∧ 1 < M 0 1 + M 1 1 ∧
        1 < M 1 1 + M 1 0 ∧ 1 < M 0 1 + M 0 0 ∧
        ∀ x, (jacobianMatrix2 F x).det = 1 ∧ ∀ i j, M i j ≤ jacobianMatrix2 F x i j) := rfl

/-- Characterization of `Dynamics.HasPositiveDetOneJacobian`. -/
@[simp, grind =] lemma hasPositiveDetOneJacobian_iff
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ} :
    HasPositiveDetOneJacobian F A M ↔
      IsToralLiftEquivariant A F ∧ |A.det| = 1 ∧ ContDiff ℝ 2 F ∧ ContDiff ℝ 2 F.symm ∧
        (∀ i j, 0 < M i j) ∧ 1 < M 0 0 + M 1 0 ∧ 1 < M 0 1 + M 1 1 ∧
        1 < M 1 1 + M 1 0 ∧ 1 < M 0 1 + M 0 0 ∧
        ∀ x, (jacobianMatrix2 F x).det = 1 ∧ ∀ i j, M i j ≤ jacobianMatrix2 F x i j := Iff.rfl

end SmoothAnosovDefs

/-! ### 3. Smooth Anosov splitting, expansivity, shadowing, and topological conjugacy -/

section PositiveConeAnosovTheorems

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := WithLp.toLp 2 ![1, 0]

private lemma continuous_matrix_entry {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 2) (Fin 2) ℝ} (hf : Continuous f) (i j : Fin 2) :
    Continuous (fun x ↦ f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hf)

private lemma exists_upper_bound_of_continuous_periodic {g : E2 → ℝ} (hg : Continuous g)
    (hper : ∀ x k, g (x + euclideanIntCastHom 2 k) = g x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : E2, g x ≤ K := by
  let Q : Set E2 := {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
  have hQ : IsCompact Q := by
    have himg : Q = (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ''
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨B, hB⟩ := (hQ.image hg).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right B 1), fun x ↦ ?_⟩
  let k : Fin 2 → ℤ := fun i ↦ ⌊x.ofLp i⌋
  let r : E2 := x - euclideanIntCastHom 2 k
  have hrQ : r ∈ Q := fun i ↦ by
    simp only [r, k, PiLp.sub_apply, euclideanIntCastHom_apply, Set.mem_Icc]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (x.ofLp i)]⟩
  have hgx : g x = g r := by
    have hx : x = r + euclideanIntCastHom 2 k := (sub_add_cancel x _).symm
    rw [hx, hper r k]
  have hmem := hB ⟨r, hrQ, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hgx ▸ (le_abs_self (g r)).trans (hmem.trans (le_max_left B 1))

private lemma exists_jacobian_bounds {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hPos : HasPositiveDetOneJacobian F A M) :
    (∃ K : ℝ, 0 < K ∧ ∀ (x : E2) (i j : Fin 2), jacobianMatrix2 F x i j ≤ K) ∧
    (∃ L : ℝ, 0 < L ∧ ∀ x y : E2, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨hEq, -, hF2, -⟩ := hPos
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hJ_cont : Continuous (jacobianMatrix2 F) := continuous_jacobianMatrix2 hF1
  let gJ : E2 → ℝ := fun x ↦ max (max (jacobianMatrix2 F x 0 0) (jacobianMatrix2 F x 0 1))
    (max (jacobianMatrix2 F x 1 0) (jacobianMatrix2 F x 1 1))
  have hgJ_cont : Continuous gJ :=
    ((continuous_matrix_entry hJ_cont 0 0).max (continuous_matrix_entry hJ_cont 0 1)).max
      ((continuous_matrix_entry hJ_cont 1 0).max (continuous_matrix_entry hJ_cont 1 1))
  have hgJ_per : ∀ x k, gJ (x + euclideanIntCastHom 2 k) = gJ x := fun x k ↦ by
    dsimp only [gJ]; rw [jacobianMatrix2_periodic hEq x k]
  obtain ⟨K, hK_pos, hK⟩ := exists_upper_bound_of_continuous_periodic hgJ_cont hgJ_per
  have hfd_per : ∀ x k, fderiv ℝ F (x + euclideanIntCastHom 2 k) = fderiv ℝ F x := fun x k ↦ by
    have hshift : (fun y ↦ F (y + euclideanIntCastHom 2 k)) =
        (fun y ↦ F y + euclideanIntCastHom 2 (A *ᵥ k)) := funext fun y ↦ hEq y k
    rw [← fderiv_comp_add_right (euclideanIntCastHom 2 k), hshift, fderiv_add_const]
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (by norm_num)
  have h2_cont : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ F) x‖) :=
    (hfd_cd.continuous_fderiv one_ne_zero).norm
  have h2_per : ∀ x k, ‖fderiv ℝ (fderiv ℝ F) (x + euclideanIntCastHom 2 k)‖ =
      ‖fderiv ℝ (fderiv ℝ F) x‖ := fun x k ↦ by
    rw [← fderiv_comp_add_right (euclideanIntCastHom 2 k),
      show (fun y ↦ fderiv ℝ F (y + euclideanIntCastHom 2 k)) = fderiv ℝ F from
        funext fun y ↦ hfd_per y k]
  obtain ⟨L, hL_pos, hL⟩ := exists_upper_bound_of_continuous_periodic h2_cont h2_per
  refine ⟨⟨K, hK_pos, fun x i j ↦ ?_⟩, ⟨L, hL_pos, fun x y ↦ ?_⟩⟩
  · exact (by fin_cases i <;> fin_cases j <;> simp [gJ] : jacobianMatrix2 F x i j ≤ gJ x).trans
      (hK x)
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hfd_cd.differentiable one_ne_zero) z) (fun z _ ↦ hL z) (Set.mem_univ y)
      (Set.mem_univ x)

private lemma linearIndependent_finTwo_of_det2_ne_zero {u v : E2} (hne : det2 u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h0 : g 0 * u.ofLp 0 + g 1 * v.ofLp 0 = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply] using congrArg (fun x : E2 ↦ x.ofLp 0) hg
  have h1 : g 0 * u.ofLp 1 + g 1 * v.ofLp 1 = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply] using congrArg (fun x : E2 ↦ x.ofLp 1) hg
  have hg0 : g 0 * det2 u v = 0 := by
    rw [det2_def]; linear_combination v.ofLp 1 * h0 - v.ofLp 0 * h1
  have hg1 : g 1 * det2 u v = 0 := by
    rw [det2_def]; linear_combination u.ofLp 0 * h1 - u.ofLp 1 * h0
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hne
  · exact (mul_eq_zero.mp hg1).resolve_right hne

private lemma continuous_euSeq_of_cocycle {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : E2 → ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ x n, (B x n).det = 1) (hMB : ∀ x n i j, M i j ≤ B x n i j)
    (hB_cont : ∀ n : ℤ, Continuous (fun x ↦ B x n)) :
    Continuous (fun x : E2 ↦ euSeq (B x) 0) := by
  have hcoc_cont : ∀ (n : ℤ) (k : ℕ), Continuous (fun x : E2 ↦ cocycleFwd (B x) n k) := by
    intro n k
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact (hB_cont (n + k)).mul ih
  have happ_cont : ∀ k : ℕ, Continuous (fun x : E2 ↦ uApprox (B x) 0 k) := fun k ↦ by
    have hv_cont : Continuous (fun x : E2 ↦ mulE2CLM (cocycleFwd (B x) (0 - k) k) e0) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · simpa [mulE2CLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] using
          continuous_matrix_entry (hcoc_cont (0 - k) k) 0 0
      · simpa [mulE2CLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0] using
          continuous_matrix_entry (hcoc_cont (0 - k) k) 1 0
    refine Continuous.smul (hv_cont.norm.inv₀ fun x ↦ ?_) hv_cont
    have hv := cocycleFwd_uCone hM_pos (hMB x) (0 - k) k (v := e0) (by norm_num [e0])
      (by norm_num [e0])
    have h1 := norm_e2_ge_l1_div_sqrt_two (mulE2CLM (cocycleFwd (B x) (0 - k) k) e0)
    rw [abs_of_nonneg hv.1, abs_of_nonneg hv.2.1] at h1
    have hsum : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ k ≤
        (mulE2CLM (cocycleFwd (B x) (0 - k) k) e0).ofLp 0 +
          (mulE2CLM (cocycleFwd (B x) (0 - k) k) e0).ofLp 1 := by
      simpa [e0] using hv.2.2
    exact ((by positivity : 0 < _ / Real.sqrt 2).trans_le
      ((div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg 2)).trans h1)).ne'
  have htu : TendstoUniformly (fun k x ↦ uApprox (B x) 0 k) (fun x ↦ euSeq (B x) 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    set r := (min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ ^ 2
    have hr_lt : r < 1 := by
      have h1 : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμu
      nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ min (M 0 0 + M 1 0) (M 0 1 + M 1 1))]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < 2 * Real.sqrt 2))
      hr_lt
    refine (eventually_ge_atTop N).mono fun k hk x ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact (norm_uApprox_sub_euSeq_le hM_pos hμu (hdet x) (hMB x) 0 k).trans_lt
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hr_lt.le hk)
        (by positivity)).trans_lt ((lt_div_iff₀' (by positivity)).mp hN))
  exact htu.continuous (Eventually.of_forall happ_cont).frequently

/-- **Positive-cone criterion implies smooth Anosov**: any $C^2$ area-preserving
$\mathbb{Z}^2$-equivariant diffeomorphism with Jacobian strictly bounded below by a positive matrix
`M` whose column and row sums exceed $1$ is a smooth Anosov toral diffeomorphism
(`Dynamics.IsSmoothAnosovTorusTwo`). -/
theorem isSmoothAnosovTorusTwo_of_hasPositiveDetOneJacobian
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    IsSmoothAnosovTorusTwo F A := by
  obtain ⟨hEq, hAdet, hF2, hFinv2, hM_pos, hcol0, hcol1, hrow0, hrow1, hJ⟩ := hPos
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hFinv1 : ContDiff ℝ 1 F.symm := hFinv2.of_le (by norm_num)
  have hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1) := lt_min hcol0 hcol1
  have hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0) := lt_min hrow0 hrow1
  obtain ⟨⟨K, hK_pos, hBK⟩, -⟩ := exists_jacobian_bounds
    ⟨hEq, hAdet, hF2, hFinv2, hM_pos, hcol0, hcol1, hrow0, hrow1, hJ⟩
  let orbitJac : E2 → ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun x n ↦ jacobianMatrix2 F ((F ^ n) x)
  have hdet : ∀ x n, (orbitJac x n).det = 1 := fun x n ↦ (hJ ((F ^ n) x)).1
  have hMB : ∀ x n i j, M i j ≤ orbitJac x n i j := fun x n i j ↦ (hJ ((F ^ n) x)).2 i j
  let eu : E2 → E2 := fun x ↦ euSeq (orbitJac x) 0
  let es : E2 → E2 := fun x ↦ esSeq (orbitJac x) 0
  have hJ_cont : Continuous (jacobianMatrix2 F) := continuous_jacobianMatrix2 hF1
  have heu_cont : Continuous eu :=
    continuous_euSeq_of_cocycle hM_pos hμu hdet hMB fun n ↦ hJ_cont.comp (F ^ n).continuous
  have hes_cont : Continuous es := by
    have hflip_cont : Continuous flipMat := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        exact continuous_matrix_entry continuous_id _ _
    obtain ⟨h1, h2, -, -⟩ := revSeq_hyp hM_pos hμs (hdet 0) (hMB 0)
    have hrev_cont : Continuous (fun x : E2 ↦ euSeq (revSeq (orbitJac x)) 0) :=
      continuous_euSeq_of_cocycle h1 h2
        (fun x ↦ (revSeq_hyp hM_pos hμs (hdet x) (hMB x)).2.2.1)
        (fun x ↦ (revSeq_hyp hM_pos hμs (hdet x) (hMB x)).2.2.2)
        fun n ↦ hflip_cont.comp (hJ_cont.comp (F ^ (-n - 1)).continuous)
    exact flipVecCLM.continuous.comp hrev_cont
  have horb_per : ∀ (x : E2) (k : Fin 2 → ℤ), orbitJac (x + euclideanIntCastHom 2 k) = orbitJac x :=
    fun x k ↦ funext fun n ↦ by
      obtain ⟨Mn, hMn⟩ := toralLift_zpow_equivariant hAdet hEq n
      simp only [orbitJac, hMn x k, jacobianMatrix2_periodic hEq]
  have horb_shift : ∀ (x : E2) (n : ℤ), orbitJac (F x) n = orbitJac x (n + 1) := fun x n ↦ by
    simp only [orbitJac]
    rw [show (F ^ (n + 1)) x = (F ^ n) (F x) by rw [homeomorph_zpow_add_apply, zpow_one]]
  have heu_shift : ∀ x : E2, euSeq (orbitJac x) 1 = eu (F x) := fun x ↦ by
    have hall : ∀ (m : ℕ) (a : ℤ),
        cocycleFwd (orbitJac x) (a + 1) m = cocycleFwd (orbitJac (F x)) a m := fun m a ↦ by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [cocycleFwd_succ, cocycleFwd_succ, ihm, horb_shift, show a + 1 + m = a + m + 1 by ring]
    have hu_eq : uApprox (orbitJac x) 1 = uApprox (orbitJac (F x)) 0 := funext fun k ↦ by
      have hidx : (1 - (k : ℤ)) = (0 - (k : ℤ)) + 1 := by ring
      simp [uApprox_def, hidx, hall]
    simp [eu, euSeq_def, hu_eq]
  have hes_shift : ∀ x : E2, esSeq (orbitJac x) 1 = es (F x) := fun x ↦ by
    have hrev_eq : ∀ (m : ℕ) (a : ℤ),
        cocycleFwd (revSeq (orbitJac x)) (a - 1) m = cocycleFwd (revSeq (orbitJac (F x))) a m := by
      intro m a
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [cocycleFwd_succ, cocycleFwd_succ, ihm, revSeq_def, revSeq_def, horb_shift]
        congr 3; ring
    have hu_eq : uApprox (revSeq (orbitJac x)) (-1) = uApprox (revSeq (orbitJac (F x))) 0 :=
      funext fun k ↦ by
        have hidx : (-1 - (k : ℤ)) = (0 - (k : ℤ)) - 1 := by ring
        simp [uApprox_def, hidx, hrev_eq]
    simp [es, esSeq_def, euSeq_def, hu_eq]
  have hdiff_iter : ∀ m : ℕ, Differentiable ℝ (⇑F)^[m] := by
    intro m
    induction m with
    | zero => exact differentiable_id
    | succ m ihm => rw [Function.iterate_succ']; exact (hF1.differentiable one_ne_zero).comp ihm
  have hiter_jac : ∀ (n : ℕ) (x : E2),
      jacobianMatrix2 (⇑F)^[n] x = cocycleFwd (orbitJac x) 0 n := by
    intro n
    induction n with
    | zero => intro x; simp [cocycleFwd_zero]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ', jacobianMatrix2_comp ((hF1.differentiable one_ne_zero) _)
        (hdiff_iter n x), ih x, cocycleFwd_succ, zero_add]
      congr 1
      simp only [orbitJac, homeomorph_zpow_natCast_eq_iterate]
  have hfd_iter : ∀ (n : ℕ) (x v : E2),
      fderiv ℝ (⇑F)^[n] x v = mulE2CLM (cocycleFwd (orbitJac x) 0 n) v := fun n x v ↦ by
    ext i
    rw [fderiv_ofLp_eq_jacobianMatrix2_mulVec, hiter_jac n x]
    rfl
  set μ := min (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) (min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
  refine ⟨hEq, hAdet, hF1, hFinv1, eu, es, Real.sqrt 2, μ,
    by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2],
    lt_min hμu hμs, heu_cont, hes_cont,
    fun x k ↦ by simp [eu, horb_per x k], fun x k ↦ by simp [es, horb_per x k],
    fun x ↦ (euSeq_props hM_pos hμu (hdet x) (hMB x) 0).1,
    fun x ↦ (esSeq_props hM_pos hμs (hdet x) (hMB x) 0).1,
    fun x ↦ linearIndependent_finTwo_of_det2_ne_zero (abs_pos.mp <| lt_of_lt_of_le
      (by
        have hm : 0 < min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) :=
          lt_min (lt_min (hM_pos 0 0) (hM_pos 0 1)) (lt_min (hM_pos 1 0) (hM_pos 1 1))
        positivity)
      (abs_det2_euSeq_esSeq_ge hM_pos hμu hμs (hdet x) (hMB x) hK_pos
        (fun n i j ↦ hBK ((F ^ n) x) i j) 0)),
    fun x ↦ ⟨‖mulE2CLM (orbitJac x 0) (eu x)‖, by
      have h1 : fderiv ℝ F x (eu x) = mulE2CLM (orbitJac x 0) (eu x) := by
        ext i; rw [fderiv_ofLp_eq_jacobianMatrix2_mulVec]; simp [orbitJac, mulE2CLM_def]
      calc fderiv ℝ F x (eu x) = mulE2CLM (orbitJac x 0) (eu x) := h1
        _ = ‖mulE2CLM (orbitJac x 0) (eu x)‖ • euSeq (orbitJac x) 1 := by
            simpa only [zero_add] using mulE2CLM_euSeq hM_pos hμu (hdet x) (hMB x) 0
        _ = ‖mulE2CLM (orbitJac x 0) (eu x)‖ • eu (F x) := by rw [heu_shift]⟩,
    fun x ↦ ⟨(‖mulE2CLM (inv2 (orbitJac x 0)) (esSeq (orbitJac x) 1)‖)⁻¹, by
      have h1 : fderiv ℝ F x (es x) = mulE2CLM (orbitJac x 0) (es x) := by
        ext i; rw [fderiv_ofLp_eq_jacobianMatrix2_mulVec]; simp [orbitJac, mulE2CLM_def]
      calc fderiv ℝ F x (es x) = mulE2CLM (orbitJac x 0) (es x) := h1
        _ = (‖mulE2CLM (inv2 (orbitJac x 0)) (esSeq (orbitJac x) 1)‖)⁻¹ •
              esSeq (orbitJac x) 1 := by
            simpa only [zero_add] using mulE2CLM_esSeq hM_pos hμs (hdet x) (hMB x) 0
        _ = _ := by rw [hes_shift]⟩,
    fun n x ↦ by
      rw [hfd_iter n x (eu x)]
      have hle : μ ^ n ≤ (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ n :=
        pow_le_pow_left₀ (by linarith [lt_min hμu hμs]) (min_le_left _ _) n
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
        (norm_cocycleFwd_euSeq_ge hM_pos hμu (hdet x) (hMB x) 0 n),
    fun n x ↦ by
      rw [hfd_iter n x (es x)]
      have hle : (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ (-(n : ℤ)) ≤ μ ^ (-(n : ℤ)) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by linarith [lt_min hμu hμs]) (min_le_right _ _)) n
      exact (norm_cocycleFwd_esSeq_le hM_pos hμs (hdet x) (hMB x) 0 n).trans
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2))⟩

/-- Fundamental theorem of calculus in coordinates for a $C^1$ map on
`EuclideanSpace ℝ (Fin 2)`: `(G q - G p)_i = ∫_0^1 (J_G(p + t(q - p)) (q - p))_i dt`. -/
theorem sub_ofLp_eq_integral_jacobianMatrix2
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiff ℝ 1 G) (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (G q - G p).ofLp i =
      ∫ t in (0 : ℝ)..1, (jacobianMatrix2 G (p + t • (q - p)) *ᵥ (q - p).ofLp) i := by
  let v := q - p
  let γ : ℝ → E2 := fun t ↦ p + t • v
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (G (γ s)).ofLp i) ((jacobianMatrix2 G (γ t) *ᵥ v.ofLp) i) t := by
    intro t _
    have hγ : HasDerivAt γ v t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ p + s • v) ((1 : ℝ) • v) t :=
        ((hasDerivAt_id' t).smul_const v).const_add p
      simpa only [one_smul] using h1
    have hGγ : HasDerivAt (G ∘ γ) (fderiv ℝ G (γ t) v) t :=
      ((hG.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    have hcoord : HasDerivAt (fun s ↦ (G (γ s)).ofLp i)
        ((EuclideanSpace.proj i) (fderiv ℝ G (γ t) v)) t :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hGγ
    have heq : (EuclideanSpace.proj i) (fderiv ℝ G (γ t) v) =
        (jacobianMatrix2 G (γ t) *ᵥ v.ofLp) i := by
      change (fderiv ℝ G (γ t) v).ofLp i = _
      rw [fderiv_ofLp_eq_jacobianMatrix2_mulVec]
    exact heq ▸ hcoord
  have hcont : Continuous (fun t : ℝ ↦ (jacobianMatrix2 G (γ t) *ᵥ v.ofLp) i) := by
    have hJ : Continuous (fun t : ℝ ↦ jacobianMatrix2 G (γ t)) :=
      (continuous_jacobianMatrix2 hG).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((continuous_matrix_entry hJ i 0).mul continuous_const).add
      ((continuous_matrix_entry hJ i 1).mul continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hγ1 : γ 1 = q := by simp [γ, v]
  have hγ0 : γ 0 = p := by simp [γ]
  rw [hγ1, hγ0] at hftc
  change (G q).ofLp i - (G p).ofLp i = _
  exact hftc.symm

private lemma ftc_uCone_step {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hPos : HasPositiveDetOneJacobian F A M)
    {p q : E2} (h0 : 0 ≤ (q - p).ofLp 0) (h1 : 0 ≤ (q - p).ofLp 1) :
    0 ≤ (F q - F p).ofLp 0 ∧ 0 ≤ (F q - F p).ofLp 1 ∧
      min (M 0 0 + M 1 0) (M 0 1 + M 1 1) * ((q - p).ofLp 0 + (q - p).ofLp 1) ≤
        (F q - F p).ofLp 0 + (F q - F p).ofLp 1 := by
  obtain ⟨-, -, hF2, -, hM_pos, -, -, -, -, hJ⟩ := hPos
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hge : ∀ i : Fin 2, (M *ᵥ (q - p).ofLp) i ≤ (F q - F p).ofLp i := fun i ↦ by
    rw [sub_ofLp_eq_integral_jacobianMatrix2 hF1 p q i]
    have hcont : Continuous (fun t : ℝ ↦
        (jacobianMatrix2 F (p + t • (q - p)) *ᵥ (q - p).ofLp) i) := by
      have hJc : Continuous (fun t : ℝ ↦ jacobianMatrix2 F (p + t • (q - p))) :=
        (continuous_jacobianMatrix2 hF1).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuous_matrix_entry hJc i 0).mul continuous_const).add
        ((continuous_matrix_entry hJc i 1).mul continuous_const)
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ : ℝ ↦ (M *ᵥ (q - p).ofLp) i) (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) fun t _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact add_le_add (mul_le_mul_of_nonneg_right ((hJ _).2 i 0) h0)
          (mul_le_mul_of_nonneg_right ((hJ _).2 i 1) h1)
    simpa using hmono
  have hM0 : 0 ≤ (M *ᵥ (q - p).ofLp) 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM_pos 0 0).le h0) (mul_nonneg (hM_pos 0 1).le h1)
  have hM1 : 0 ≤ (M *ᵥ (q - p).ofLp) 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM_pos 1 0).le h0) (mul_nonneg (hM_pos 1 1).le h1)
  refine ⟨hM0.trans (hge 0), hM1.trans (hge 1), ?_⟩
  have hsum := add_le_add (hge 0) (hge 1)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsum
  nlinarith [min_le_left (M 0 0 + M 1 0) (M 0 1 + M 1 1),
    min_le_right (M 0 0 + M 1 0) (M 0 1 + M 1 1)]

private lemma ftc_sCone_step {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hPos : HasPositiveDetOneJacobian F A M)
    {p q : E2} (h0 : 0 ≤ (q - p).ofLp 0) (h1 : (q - p).ofLp 1 ≤ 0) :
    0 ≤ (F.symm q - F.symm p).ofLp 0 ∧ (F.symm q - F.symm p).ofLp 1 ≤ 0 ∧
      min (M 1 1 + M 1 0) (M 0 1 + M 0 0) * ((q - p).ofLp 0 - (q - p).ofLp 1) ≤
        (F.symm q - F.symm p).ofLp 0 - (F.symm q - F.symm p).ofLp 1 := by
  obtain ⟨-, -, hF2, hFinv2, hM_pos, -, -, -, -, hJ⟩ := hPos
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hFinv1 : ContDiff ℝ 1 F.symm := hFinv2.of_le (by norm_num)
  have hJinv : ∀ z : E2, jacobianMatrix2 F.symm z = inv2 (jacobianMatrix2 F (F.symm z)) := fun z ↦
    eq_inv2_of_mul_eq_one (hJ (F.symm z)).1
      (jacobianMatrix2_symm_mul (hF1.differentiable one_ne_zero)
        (hFinv1.differentiable one_ne_zero) z)
  have hcont : ∀ i : Fin 2, Continuous
      (fun t : ℝ ↦ (jacobianMatrix2 F.symm (p + t • (q - p)) *ᵥ (q - p).ofLp) i) := fun i ↦ by
    have hJc : Continuous (fun t : ℝ ↦ jacobianMatrix2 F.symm (p + t • (q - p))) :=
      (continuous_jacobianMatrix2 hFinv1).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((continuous_matrix_entry hJc i 0).mul continuous_const).add
      ((continuous_matrix_entry hJc i 1).mul continuous_const)
  have hge0 : M 1 1 * (q - p).ofLp 0 + M 0 1 * (-(q - p).ofLp 1) ≤
      (F.symm q - F.symm p).ofLp 0 := by
    rw [sub_ofLp_eq_integral_jacobianMatrix2 hFinv1 p q 0]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ : ℝ ↦ M 1 1 * (q - p).ofLp 0 + M 0 1 * (-(q - p).ofLp 1))
      (by norm_num : (0 : ℝ) ≤ 1) intervalIntegrable_const ((hcont 0).intervalIntegrable 0 1)
      fun t _ ↦ by
        rw [hJinv]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv2_def, Matrix.of_apply]
        have h11 := (hJ (F.symm (p + t • (q - p)))).2 1 1
        have h01 := (hJ (F.symm (p + t • (q - p)))).2 0 1
        nlinarith
    simpa using hmono
  have hle1 : (F.symm q - F.symm p).ofLp 1 ≤
      -(M 1 0 * (q - p).ofLp 0 + M 0 0 * (-(q - p).ofLp 1)) := by
    rw [sub_ofLp_eq_integral_jacobianMatrix2 hFinv1 p q 1]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ : ℝ ↦ -(M 1 0 * (q - p).ofLp 0 + M 0 0 * (-(q - p).ofLp 1)))
      (by norm_num : (0 : ℝ) ≤ 1) ((hcont 1).intervalIntegrable 0 1) intervalIntegrable_const
      fun t _ ↦ by
        rw [hJinv]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv2_def, Matrix.of_apply]
        have h10 := (hJ (F.symm (p + t • (q - p)))).2 1 0
        have h00 := (hJ (F.symm (p + t • (q - p)))).2 0 0
        nlinarith
    simpa using hmono
  have hnv1 : 0 ≤ -(q - p).ofLp 1 := neg_nonneg.mpr h1
  refine ⟨by nlinarith [hM_pos 1 1, hM_pos 0 1], by nlinarith [hM_pos 1 0, hM_pos 0 0], ?_⟩
  nlinarith [min_le_left (M 1 1 + M 1 0) (M 0 1 + M 0 0),
    min_le_right (M 1 1 + M 1 0) (M 0 1 + M 0 0)]

/-- **Global two-sided expansivity**: under `HasPositiveDetOneJacobian F A M`, the induced torus
homeomorphism `toralHomeomorphOfLift F hF hA` is two-sided expansive. -/
theorem isTwoSidedExpansive_toralHomeomorphOfLift
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    IsTwoSidedExpansive (toralHomeomorphOfLift F hPos.1 hPos.2.1) := by
  have hEq := hPos.1
  have hAdet := hPos.2.1
  let f := toralHomeomorphOfLift F hEq hAdet
  have hucF := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨F, F.continuous⟩ A hEq) (1 / 2) (by norm_num)
  have hucFinv := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨F.symm, F.symm.continuous⟩ (unimodularInvMatrix A)
      (hEq.symm hAdet)) (1 / 2) (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hucF
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hucFinv
  let c₀ : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  refine ⟨c₀, hc₀_pos, fun {p q} hpq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  have hq0 : q ∈ Metric.ball (euclideanTorusMk 2 x) (1 / 4) := by
    rw [Metric.mem_ball, dist_comm]
    have h0 := hpq 0
    simp only [zpow_zero, Homeomorph.one_apply] at h0
    linarith [min_le_left (1 / 8) (min (δ₁ / 2) (δ₂ / 2))]
  obtain ⟨y, hy_ball, rfl⟩ := (bijOn_euclideanTorusMk_ball x (τ := 1 / 4) le_rfl).2.2 hq0
  have hlift : ∀ z, euclideanTorusMk 2 (F z) = f (euclideanTorusMk 2 z) :=
    fun z ↦ (toralHomeomorphOfLift_mk F hEq hAdet z).symm
  have hdist_eq : ∀ u v : E2, dist u v ≤ 1 / 2 →
      dist (euclideanTorusMk 2 u) (euclideanTorusMk 2 v) = dist u v := fun u v huv ↦ by
    rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
    refine le_antisymm QuotientAddGroup.norm_mk_le_norm
      (QuotientAddGroup.le_norm_iff.mpr fun m hm ↦ ?_)
    have hsub : m - (u - v) ∈ euclideanIntLattice 2 := euclideanTorusMk_eq_iff.mp hm
    rcases eq_or_ne (m - (u - v)) 0 with h0 | hne
    · rw [sub_eq_zero.mp h0]
    · rw [dist_eq_norm] at huv
      linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hsub hne, norm_sub_le m (u - v)]
  have hxy0 : dist x y ≤ c₀ := by
    rw [← dist_euclideanTorusMk_eq_of_mem_ball (x := x) (τ := 1 / 4) le_rfl
      (Metric.mem_ball_self (by norm_num)) hy_ball]
    simpa [zpow_zero, Homeomorph.one_apply] using hpq 0
  have hpos_dist : ∀ n : ℕ, dist ((F ^ (n : ℤ)) x) ((F ^ (n : ℤ)) y) ≤ c₀ := by
    intro n
    induction n with
    | zero => simpa using hxy0
    | succ n ih =>
      have hlt_δ1 : dist ((F ^ (n : ℤ)) x) ((F ^ (n : ℤ)) y) < δ₁ := by
        have : c₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hstep : dist ((F ^ ((n + 1 : ℕ) : ℤ)) x) ((F ^ ((n + 1 : ℕ) : ℤ)) y) < 1 / 2 := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply,
          homeomorph_zpow_add_apply, zpow_one]
        exact hδ₁ hlt_δ1
      rw [← hdist_eq _ _ hstep.le, toralLift_zpow_semiconj hlift, toralLift_zpow_semiconj hlift]
      exact hpq ((n + 1 : ℕ) : ℤ)
  have hneg_dist : ∀ n : ℕ, dist ((F ^ (-(n : ℤ))) x) ((F ^ (-(n : ℤ))) y) ≤ c₀ := by
    intro n
    induction n with
    | zero => simpa using hxy0
    | succ n ih =>
      have hlt_δ2 : dist ((F ^ (-(n : ℤ))) x) ((F ^ (-(n : ℤ))) y) < δ₂ := by
        have : c₀ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
      have hstep : dist ((F ^ (-((n + 1 : ℕ) : ℤ))) x) ((F ^ (-((n + 1 : ℕ) : ℤ))) y) < 1 / 2 := by
        rw [show -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(n : ℤ) by omega, homeomorph_zpow_add_apply,
          homeomorph_zpow_add_apply, _root_.zpow_neg_one]
        exact hδ₂ hlt_δ2
      rw [← hdist_eq _ _ hstep.le, toralLift_zpow_semiconj hlift, toralLift_zpow_semiconj hlift]
      exact hpq (-((n + 1 : ℕ) : ℤ))
  suffices hxy : x = y by rw [hxy]
  by_contra hne
  have hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1) := lt_min hPos.2.2.2.2.2.1 hPos.2.2.2.2.2.2.1
  have hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0) :=
    lt_min hPos.2.2.2.2.2.2.2.1 hPos.2.2.2.2.2.2.2.2.1
  have hgrow_u : ∀ (a b : E2), (∀ n : ℕ, dist ((F ^ (n : ℤ)) a) ((F ^ (n : ℤ)) b) ≤ c₀) →
      0 ≤ (b - a).ofLp 0 → 0 ≤ (b - a).ofLp 1 → a = b := fun a b hbd h0 h1 ↦ by
    have hind : ∀ n : ℕ, 0 ≤ ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 0 ∧
        0 ≤ ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 1 ∧
        (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ n * ((b - a).ofLp 0 + (b - a).ofLp 1) ≤
          ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 0 +
            ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 1 := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, pow_zero, one_mul]
        exact ⟨h0, h1, le_rfl⟩
      | succ n ih =>
        have hst : ∀ z : E2, (F ^ ((n + 1 : ℕ) : ℤ)) z = F ((F ^ (n : ℤ)) z) := fun z ↦ by
          rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
        rw [hst b, hst a]
        have hc := ftc_uCone_step hPos ih.1 ih.2.1
        refine ⟨hc.1, hc.2.1, ?_⟩
        calc (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ (n + 1) * ((b - a).ofLp 0 + (b - a).ofLp 1)
            = min (M 0 0 + M 1 0) (M 0 1 + M 1 1) *
              ((min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ n * ((b - a).ofLp 0 + (b - a).ofLp 1)) := by
              rw [pow_succ', mul_assoc]
          _ ≤ _ := (mul_le_mul_of_nonneg_left ih.2.2 (by linarith)).trans hc.2.2
    by_contra hab
    have hsum_pos : 0 < (b - a).ofLp 0 + (b - a).ofLp 1 := by
      have h1n := l1_ge_norm_e2 (b - a)
      rw [abs_of_nonneg h0, abs_of_nonneg h1] at h1n
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))).trans_le h1n
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hμu)
      ((Real.sqrt 2 * c₀) / ((b - a).ofLp 0 + (b - a).ofLp 1) + 1)).exists
    have hle : ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 0 +
        ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a).ofLp 1 ≤ Real.sqrt 2 * c₀ := by
      have h1n := norm_e2_ge_l1_div_sqrt_two ((F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a)
      rw [abs_of_nonneg (hind n).1, abs_of_nonneg (hind n).2.1,
        div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at h1n
      have hbn : ‖(F ^ (n : ℤ)) b - (F ^ (n : ℤ)) a‖ ≤ c₀ := by
        rw [← dist_eq_norm, dist_comm]; exact hbd n
      exact h1n.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbn (Real.sqrt_nonneg 2))
    have hgt : Real.sqrt 2 * c₀ < (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ n *
        ((b - a).ofLp 0 + (b - a).ofLp 1) := (div_lt_iff₀ hsum_pos).mp (by linarith)
    linarith [(hind n).2.2]
  have hgrow_s : ∀ (a b : E2), (∀ n : ℕ, dist ((F ^ (-(n : ℤ))) a) ((F ^ (-(n : ℤ))) b) ≤ c₀) →
      0 ≤ (b - a).ofLp 0 → (b - a).ofLp 1 ≤ 0 → a = b := fun a b hbd h0 h1 ↦ by
    have hind : ∀ n : ℕ, 0 ≤ ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 0 ∧
        ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 1 ≤ 0 ∧
        (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ n * ((b - a).ofLp 0 - (b - a).ofLp 1) ≤
          ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 0 -
            ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 1 := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply, pow_zero, one_mul]
        exact ⟨h0, h1, le_rfl⟩
      | succ n ih =>
        have hst : ∀ z : E2, (F ^ (-((n + 1 : ℕ) : ℤ))) z = F.symm ((F ^ (-(n : ℤ))) z) :=
          fun z ↦ by
            rw [show -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(n : ℤ) by omega,
              homeomorph_zpow_add_apply, _root_.zpow_neg_one]; rfl
        rw [hst b, hst a]
        have hc := ftc_sCone_step hPos ih.1 ih.2.1
        refine ⟨hc.1, hc.2.1, ?_⟩
        calc (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ (n + 1) * ((b - a).ofLp 0 - (b - a).ofLp 1)
            = min (M 1 1 + M 1 0) (M 0 1 + M 0 0) *
              ((min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ n * ((b - a).ofLp 0 - (b - a).ofLp 1)) := by
              rw [pow_succ', mul_assoc]
          _ ≤ _ := (mul_le_mul_of_nonneg_left ih.2.2 (by linarith)).trans hc.2.2
    by_contra hab
    have hsum_pos : 0 < (b - a).ofLp 0 - (b - a).ofLp 1 := by
      have h1n := l1_ge_norm_e2 (b - a)
      rw [abs_of_nonneg h0, abs_of_nonpos h1, ← sub_eq_add_neg] at h1n
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))).trans_le h1n
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hμs)
      ((Real.sqrt 2 * c₀) / ((b - a).ofLp 0 - (b - a).ofLp 1) + 1)).exists
    have hle : ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 0 -
        ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a).ofLp 1 ≤ Real.sqrt 2 * c₀ := by
      have h1n := norm_e2_ge_l1_div_sqrt_two ((F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a)
      rw [abs_of_nonneg (hind n).1, abs_of_nonpos (hind n).2.1, ← sub_eq_add_neg,
        div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at h1n
      have hbn : ‖(F ^ (-(n : ℤ))) b - (F ^ (-(n : ℤ))) a‖ ≤ c₀ := by
        rw [← dist_eq_norm, dist_comm]; exact hbd n
      exact h1n.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbn (Real.sqrt_nonneg 2))
    have hgt : Real.sqrt 2 * c₀ < (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ n *
        ((b - a).ofLp 0 - (b - a).ofLp 1) := (div_lt_iff₀ hsum_pos).mp (by linarith)
    linarith [(hind n).2.2]
  rcases le_total 0 ((y - x).ofLp 0) with h0 | h0 <;>
    rcases le_total 0 ((y - x).ofLp 1) with h1 | h1
  · exact hne (hgrow_u x y hpos_dist h0 h1)
  · exact hne (hgrow_s x y hneg_dist h0 h1)
  · exact hne (hgrow_s y x (fun n ↦ by rw [dist_comm]; exact hneg_dist n)
      (by simpa [PiLp.sub_apply] using h0) (by simpa [PiLp.sub_apply] using h1)).symm
  · exact hne (hgrow_u y x (fun n ↦ by rw [dist_comm]; exact hpos_dist n)
      (by simpa [PiLp.sub_apply] using h0) (by simpa [PiLp.sub_apply] using h1)).symm

private lemma lift_toral_pseudoOrbit {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hEq : IsToralLiftEquivariant A F) (hAdet : |A.det| = 1) {δ : ℝ} (hδ_le : δ ≤ 1 / 4)
    {ξ : ℤ → EuclideanTorus 2}
    (hξ : IsTwoSidedPseudoOrbit (toralHomeomorphOfLift F hEq hAdet) δ ξ) :
    ∃ x : ℤ → E2, (∀ n, euclideanTorusMk 2 (x n) = ξ n) ∧
      ∀ n, dist (F (x n)) (x (n + 1)) < δ := by
  let f := toralHomeomorphOfLift F hEq hAdet
  obtain ⟨x0, hx0⟩ := surjective_euclideanTorusMk 2 (ξ 0)
  have hstep_pos : ∀ (n : ℕ) (p : {y : E2 // euclideanTorusMk 2 y = ξ n}),
      ∃ q : {y : E2 // euclideanTorusMk 2 y = ξ (n + 1)}, dist (F p.1) q.1 < δ := fun n p ↦ by
    have hmem : ξ (n + 1) ∈ Metric.ball (euclideanTorusMk 2 (F p.1)) δ := by
      rw [Metric.mem_ball, dist_comm, ← toralHomeomorphOfLift_mk F hEq hAdet p.1, p.2]
      exact hξ.2 n
    obtain ⟨y, hy_ball, hy_mk⟩ := (bijOn_euclideanTorusMk_ball (F p.1) hδ_le).2.2 hmem
    exact ⟨⟨y, hy_mk⟩, by rwa [Metric.mem_ball, dist_comm] at hy_ball⟩
  have hstep_neg : ∀ (n : ℕ) (p : {y : E2 // euclideanTorusMk 2 y = ξ (-(n : ℤ))}),
      ∃ q : {y : E2 // euclideanTorusMk 2 y = ξ (-((n + 1 : ℕ) : ℤ))}, dist (F q.1) p.1 < δ :=
    fun n p ↦ by
      have hmem : f (ξ (-((n + 1 : ℕ) : ℤ))) ∈ Metric.ball (euclideanTorusMk 2 p.1) δ := by
        rw [Metric.mem_ball, p.2, show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by omega]
        exact hξ.2 (-((n + 1 : ℕ) : ℤ))
      obtain ⟨y, hy_ball, hy_mk⟩ := (bijOn_euclideanTorusMk_ball p.1 hδ_le).2.2 hmem
      refine ⟨⟨F.symm y, ?_⟩, ?_⟩
      · apply f.injective
        rw [toralHomeomorphOfLift_mk F hEq hAdet, F.apply_symm_apply, hy_mk]
      · rw [F.apply_symm_apply]; exact Metric.mem_ball.mp hy_ball
  let xPos : (n : ℕ) → {y : E2 // euclideanTorusMk 2 y = ξ n} :=
    Nat.rec ⟨x0, hx0⟩ fun n p ↦ (hstep_pos n p).choose
  let xNeg : (n : ℕ) → {y : E2 // euclideanTorusMk 2 y = ξ (-(n : ℤ))} :=
    Nat.rec ⟨x0, by simpa using hx0⟩ fun n p ↦ (hstep_neg n p).choose
  let x : ℤ → E2 := fun
    | Int.ofNat n => (xPos n).1
    | Int.negSucc n => (xNeg (n + 1)).1
  refine ⟨x, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | ofNat n => exact (xPos n).2
    | negSucc n => exact (xNeg (n + 1)).2
  · cases n with
    | ofNat n => exact (hstep_pos n (xPos n)).choose_spec
    | negSucc n =>
      cases n with
      | zero => exact (hstep_neg 0 (xNeg 0)).choose_spec
      | succ n => exact (hstep_neg (n + 1) (xNeg (n + 1))).choose_spec

/-- **Two-sided shadowing**: under `HasPositiveDetOneJacobian F A M`, the induced torus
homeomorphism `toralHomeomorphOfLift F hF hA` has the two-sided shadowing property. -/
theorem hasTwoSidedShadowing_toralHomeomorphOfLift
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    HasTwoSidedShadowing (toralHomeomorphOfLift F hPos.1 hPos.2.1) := by
  obtain ⟨hEq, hAdet, hF2, hFinv2, hM_pos, hcol0, hcol1, hrow0, hrow1, hJ⟩ := hPos
  have hF1 : ContDiff ℝ 1 F := hF2.of_le (by norm_num)
  have hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1) := lt_min hcol0 hcol1
  have hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0) := lt_min hrow0 hrow1
  obtain ⟨⟨K, hK_pos, hBK⟩, ⟨L, hL_pos, hL⟩⟩ := exists_jacobian_bounds
    ⟨hEq, hAdet, hF2, hFinv2, hM_pos, hcol0, hcol1, hrow0, hrow1, hJ⟩
  set μ := min (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) (min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
  set α := min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) / (Real.sqrt 2 * K)
  set CG := 2 * Real.sqrt 2 * α⁻¹ / (1 - μ⁻¹)
  have hμ_gt : 1 < μ := lt_min hμu hμs
  have hα_pos : 0 < α := by
    have hm : 0 < min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) :=
      lt_min (lt_min (hM_pos 0 0) (hM_pos 0 1)) (lt_min (hM_pos 1 0) (hM_pos 1 1))
    positivity
  have hCG_pos : 0 < CG := by
    have h1 : 0 < 1 - μ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hμ_gt)
    positivity
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / (2 * CG * L + 1))
  have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
  have hCGLr : CG * L * r ≤ 1 / 2 := by
    have hr_le : r ≤ 1 / (2 * CG * L + 1) := min_le_right _ _
    have hden : 0 < 2 * CG * L + 1 := by positivity
    calc CG * L * r ≤ CG * L * (1 / (2 * CG * L + 1)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]; linarith
  let δ : ℝ := min (r / (2 * CG)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨x, hx_mk, hx_po⟩ := lift_toral_pseudoOrbit hEq hAdet (min_le_right _ _) hξ
  let B : ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ jacobianMatrix2 F (x n)
  have hBdet : ∀ n, (B n).det = 1 := fun n ↦ (hJ (x n)).1
  have hBMB : ∀ n i j, M i j ≤ B n i j := fun n i j ↦ (hJ (x n)).2 i j
  have hBBK : ∀ n i j, B n i j ≤ K := fun n i j ↦ hBK (x n) i j
  let Rmap : (ℤ →ᵇ E2) → ℤ → E2 := fun v n ↦
    (F (x n) - x (n + 1)) + (F (x n + v n) - F (x n) - fderiv ℝ F (x n) (v n))
  have hR0_bd : ∀ n : ℤ, ‖Rmap 0 n‖ ≤ δ := fun n ↦ by
    have heq0 : Rmap 0 n = F (x n) - x (n + 1) := by simp [Rmap]
    rw [heq0, ← dist_eq_norm]; exact (hx_po n).le
  have hR_lip : ∀ (u v : ℤ →ᵇ E2), ‖u‖ ≤ r → ‖v‖ ≤ r → ∀ n : ℤ,
      ‖Rmap u n - Rmap v n‖ ≤ (L * r) * ‖u - v‖ := fun u v hu hv n ↦ by
    let h_n : E2 → E2 := fun z ↦ F (x n + z) - fderiv ℝ F (x n) z
    have hdiff : ∀ z ∈ Metric.closedBall (0 : E2) r, DifferentiableAt ℝ h_n z := fun z _ ↦
      ((hF1.differentiable one_ne_zero) (x n + z)).comp z
        (differentiableAt_const (x n) |>.add differentiableAt_id) |>.sub
        (fderiv ℝ F (x n)).differentiableAt
    have hderiv_le : ∀ z ∈ Metric.closedBall (0 : E2) r, ‖fderiv ℝ h_n z‖ ≤ L * r := fun z hz ↦ by
      have hfd1 : HasFDerivAt (fun w : E2 ↦ F (x n + w)) (fderiv ℝ F (x n + z)) z := by
        have h1 := ((hF1.differentiable one_ne_zero) (x n + z)).hasFDerivAt.comp z
          ((hasFDerivAt_const (x n) z).add (hasFDerivAt_id z))
        simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_id] using h1
      have hfd : fderiv ℝ h_n z = fderiv ℝ F (x n + z) - fderiv ℝ F (x n) :=
        (hfd1.sub (fderiv ℝ F (x n)).hasFDerivAt).fderiv
      rw [hfd]
      have h1 := hL (x n + z) (x n)
      rw [add_sub_cancel_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hL_pos.le)
    have hun : u n ∈ Metric.closedBall (0 : E2) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (u.norm_coe_le_norm n).trans hu
    have hvn : v n ∈ Metric.closedBall (0 : E2) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (v.norm_coe_le_norm n).trans hv
    have heq : Rmap u n - Rmap v n = h_n (u n) - h_n (v n) := by simp only [Rmap, h_n]; abel
    rw [heq]
    exact ((convex_closedBall (0 : E2) r).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv_le
      hvn hun).trans (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm n) (by positivity))
  have hR_bd : ∀ (u : ℤ →ᵇ E2), ‖u‖ ≤ r → ∀ n : ℤ, ‖Rmap u n‖ ≤ δ + L * r ^ 2 := fun u hu n ↦ by
    have h1 := hR_lip u 0 hu (by simp [hr_pos.le]) n
    rw [sub_zero] at h1
    calc ‖Rmap u n‖ = ‖(Rmap u n - Rmap 0 n) + Rmap 0 n‖ := by abel_nf
      _ ≤ ‖Rmap u n - Rmap 0 n‖ + ‖Rmap 0 n‖ := norm_add_le _ _
      _ ≤ L * r * ‖u‖ + δ := add_le_add h1 (hR0_bd n)
      _ ≤ L * r * r + δ :=
          add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg hL_pos.le hr_pos.le)) le_rfl
      _ = δ + L * r ^ 2 := by ring
  let S := Metric.closedBall (0 : ℤ →ᵇ E2) r
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have hS_norm : ∀ u : S, ‖u.1‖ ≤ r := fun u ↦ by
    have hmem : u.1 ∈ Metric.closedBall (0 : ℤ →ᵇ E2) r := u.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hG : ∀ (w : ℤ → E2) (R : ℝ), 0 ≤ R → (∀ k, ‖w k‖ ≤ R) →
      (∀ n, ‖greenOp B w n‖ ≤ CG * R) ∧
      (∀ n, greenOp B w (n + 1) - mulE2CLM (B n) (greenOp B w n) = w n) ∧
      (∀ w' : ℤ → E2, (∀ n, ‖w' n‖ ≤ R) →
        ∀ n, greenOp B (fun k ↦ w k - w' k) n = greenOp B w n - greenOp B w' n) :=
    fun w R hR hw ↦ greenOp_props hM_pos hμu hμs hBdet hBMB hK_pos hBBK (w := w) hR hw
  let Φ : S → S := fun u ↦
    let hu : ‖u.1‖ ≤ r := hS_norm u
    let g := BoundedContinuousFunction.mkOfBound
      ⟨greenOp B (Rmap u.1), continuous_of_discreteTopology⟩ (2 * (CG * (δ + L * r ^ 2)))
      fun n m ↦ by
        have hgp := (hG (Rmap u.1) (δ + L * r ^ 2) (by positivity) (hR_bd u.1 hu)).1
        dsimp only [ContinuousMap.coe_mk]
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hgp n, hgp m])
    ⟨g, by
      rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le hr_pos.le]
      intro n
      have hgp0 := hG (Rmap u.1) (δ + L * r ^ 2) (by positivity) (hR_bd u.1 hu)
      have hgp_zero := hG (Rmap 0) δ hδ_pos.le hR0_bd
      have hgp_diff := hG (fun k ↦ Rmap u.1 k - Rmap 0 k) (L * r * ‖u.1‖) (by positivity)
        (fun m ↦ by simpa using hR_lip u.1 0 hu (by simp [hr_pos.le]) m)
      have hsub := hgp0.2.2 (Rmap 0)
        (fun m ↦ (hR0_bd m).trans (by linarith [mul_nonneg hL_pos.le (sq_nonneg r)])) n
      have hgn : g n = greenOp B (fun k ↦ Rmap u.1 k - Rmap 0 k) n + greenOp B (Rmap 0) n := by
        change greenOp B (Rmap u.1) n = _; rw [hsub]; abel
      have hδ_le : CG * δ ≤ r / 2 := by
        calc CG * δ ≤ CG * (r / (2 * CG)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCG_pos.le
          _ = r / 2 := by field_simp [hCG_pos.ne']
      calc ‖g n‖ ≤ ‖greenOp B (fun k ↦ Rmap u.1 k - Rmap 0 k) n‖ + ‖greenOp B (Rmap 0) n‖ :=
            hgn ▸ norm_add_le _ _
        _ ≤ CG * (L * r * ‖u.1‖) + CG * δ := add_le_add (hgp_diff.1 n) (hgp_zero.1 n)
        _ ≤ (CG * L * r) * r + r / 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ CG * L * r)]
        _ ≤ (1 / 2) * r + r / 2 := by nlinarith
        _ = r := by ring⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, fun u v ↦ ?_⟩
    rw [edist_dist, edist_dist]
    have hcoe : ((1 / 2 : NNReal) : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    rw [hcoe, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu : ‖u.1‖ ≤ r := hS_norm u
    have hv : ‖v.1‖ ≤ r := hS_norm v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro n
    have hgp := hG (Rmap u.1) (δ + L * r ^ 2) (by positivity) (hR_bd u.1 hu)
    have hgp_diff := hG (fun k ↦ Rmap u.1 k - Rmap v.1 k) (L * r * ‖u.1 - v.1‖) (by positivity)
      (hR_lip u.1 v.1 hu hv)
    change ‖greenOp B (Rmap u.1) n - greenOp B (Rmap v.1) n‖ ≤ (1 / 2 : ℝ) * ‖u.1 - v.1‖
    rw [← hgp.2.2 (Rmap v.1) (hR_bd v.1 hv) n]
    calc ‖greenOp B (fun k ↦ Rmap u.1 k - Rmap v.1 k) n‖
        ≤ CG * (L * r * ‖u.1 - v.1‖) := hgp_diff.1 n
      _ = (CG * L * r) * ‖u.1 - v.1‖ := by ring
      _ ≤ (1 / 2) * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_right hCGLr (norm_nonneg _)
  obtain ⟨v, hv_fix, -⟩ := hcontract.exists_fixedPoint
    ⟨0, Metric.mem_closedBall_self hr_pos.le⟩ (edist_ne_top _ _)
  have hv_le : ‖v.1‖ ≤ r := hS_norm v
  have hv_eq : ∀ n : ℤ, v.1 n = greenOp B (Rmap v.1) n := fun n ↦
    congrArg (fun s : S ↦ s.1 n) hv_fix.symm
  have horb_step : ∀ n : ℤ, F (x n + v.1 n) = x (n + 1) + v.1 (n + 1) := fun n ↦ by
    have hgp := (hG (Rmap v.1) (δ + L * r ^ 2) (by positivity) (hR_bd v.1 hv_le)).2.1 n
    rw [← hv_eq (n + 1), ← hv_eq n] at hgp
    have hlin : mulE2CLM (B n) (v.1 n) = fderiv ℝ F (x n) (v.1 n) := by
      ext i; rw [fderiv_ofLp_eq_jacobianMatrix2_mulVec]; rfl
    rw [hlin] at hgp
    dsimp only [Rmap] at hgp
    have hsub : v.1 (n + 1) - (F (x n + v.1 n) - x (n + 1)) = 0 := by
      calc v.1 (n + 1) - (F (x n + v.1 n) - x (n + 1))
          = (v.1 (n + 1) - fderiv ℝ F (x n) (v.1 n)) -
            ((F (x n) - x (n + 1)) +
              (F (x n + v.1 n) - F (x n) - fderiv ℝ F (x n) (v.1 n))) := by abel
        _ = 0 := sub_eq_zero.mpr hgp
    exact eq_add_of_sub_eq' (sub_eq_zero.mp hsub).symm
  have horb_zpow : ∀ n : ℤ, (F ^ n) (x 0 + v.1 0) = x n + v.1 n := fun n ↦ by
    cases n with
    | ofNat k =>
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show Int.ofNat (k + 1) = (1 : ℤ) + Int.ofNat k by simp [Int.ofNat_eq_natCast]; omega,
          homeomorph_zpow_add_apply, zpow_one, ih, horb_step]
        simp [Int.ofNat_eq_natCast, add_comm]
    | negSucc k =>
      induction k with
      | zero =>
        change F.symm (x 0 + v.1 0) = x (-1) + v.1 (-1)
        apply F.injective
        rw [F.apply_symm_apply, horb_step (-1), show (-1 : ℤ) + 1 = 0 by omega]
      | succ k ih =>
        have hstep : (F ^ Int.negSucc (k + 1)) (x 0 + v.1 0) =
            F.symm ((F ^ Int.negSucc k) (x 0 + v.1 0)) := by
          rw [show Int.negSucc (k + 1) = (-1 : ℤ) + Int.negSucc k by omega,
            homeomorph_zpow_add_apply, _root_.zpow_neg_one]; rfl
        rw [hstep, ih]
        apply F.injective
        rw [F.apply_symm_apply, horb_step, show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
  refine ⟨euclideanTorusMk 2 (x 0 + v.1 0), hε, fun n ↦ ?_⟩
  have hlift : ∀ z, euclideanTorusMk 2 (F z) =
      toralHomeomorphOfLift F hEq hAdet (euclideanTorusMk 2 z) :=
    fun z ↦ (toralHomeomorphOfLift_mk F hEq hAdet z).symm
  rw [← toralLift_zpow_semiconj hlift n, horb_zpow n, ← hx_mk n, dist_eq_norm, ← map_sub,
    add_sub_cancel_left, euclideanTorusMk_apply]
  have hnorm_le : ‖v.1 n‖ ≤ r := (v.1.norm_coe_le_norm n).trans hv_le
  have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact QuotientAddGroup.norm_mk_le_norm.trans_lt (hnorm_le.trans_lt hr_lt)

/-- **Positive-cone criterion implies topological Anosov**: under
`HasPositiveDetOneJacobian F A M`, `toralHomeomorphOfLift F hF hA` satisfies
`Dynamics.IsTopologicalAnosov`. -/
theorem isTopologicalAnosov_of_hasPositiveDetOneJacobian
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    IsTopologicalAnosov (toralHomeomorphOfLift F hPos.1 hPos.2.1) :=
  ⟨isTwoSidedExpansive_toralHomeomorphOfLift hPos,
    hasTwoSidedShadowing_toralHomeomorphOfLift hPos⟩

/-- **Topological conjugacy to `toralAuto hA`**: under `HasPositiveDetOneJacobian F A M`, the
induced torus homeomorphism `toralHomeomorphOfLift F hF hA` is topologically conjugate to
`Dynamics.toralAuto hA`. -/
theorem exists_topologicalConjugacy_toralAuto_of_hasPositiveDetOneJacobian
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    ∃ h : EuclideanTorus 2 ≃ₜ EuclideanTorus 2,
      Function.Semiconj h (toralHomeomorphOfLift F hPos.1 hPos.2.1) (toralAuto hPos.2.1) := by
  have hEq := hPos.1
  have hAdet := hPos.2.1
  let f := toralHomeomorphOfLift F hEq hAdet
  have hTA : IsTopologicalAnosov f := isTopologicalAnosov_of_hasPositiveDetOneJacobian hPos
  obtain ⟨B, hB, e, he⟩ := isConjugateToLinearAnosov_of_isTopologicalAnosov_torus
    (by norm_num : 1 ≤ 2) hTA
  obtain ⟨eLift, P, hP_det, heLift, heEq⟩ := exists_toralHomeomorph_lift e
  let g₁ : C(E2, E2) := ⟨fun x ↦ eLift (F x), eLift.continuous.comp F.continuous⟩
  let g₂ : C(E2, E2) := ⟨fun x ↦ euclideanMatrixCLM B (eLift x),
    (euclideanMatrixCLM B).continuous.comp eLift.continuous⟩
  have hlift₁ : ∀ x, euclideanTorusMk 2 (g₁ x) = e (f (euclideanTorusMk 2 x)) := fun x ↦ by
    change euclideanTorusMk 2 (eLift (F x)) = _
    rw [heLift, toralHomeomorphOfLift_mk]
  have hlift₂ : ∀ x, euclideanTorusMk 2 (g₂ x) = e (f (euclideanTorusMk 2 x)) := fun x ↦ by
    change euclideanTorusMk 2 (euclideanMatrixCLM B (eLift x)) = _
    rw [← toralAuto_mk hB.abs_det_eq_one, heLift, he]
  have hdiff_const : ∀ x : E2, g₁ x - g₂ x = g₁ 0 - g₂ 0 := fun x ↦ by
    have hmem : ∀ z, g₁ z - g₂ z ∈ euclideanIntLattice 2 := fun z ↦
      euclideanTorusMk_eq_iff.mp ((hlift₁ z).trans (hlift₂ z).symm)
    let φ : E2 → euclideanIntLattice 2 := fun z ↦ ⟨g₁ z - g₂ z, hmem z⟩
    have hloc : IsLocallyConstant φ :=
      (IsLocallyConstant.iff_continuous φ).mpr ((g₁.continuous.sub g₂.continuous).subtype_mk _)
    exact congrArg Subtype.val (hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ x) (Set.mem_univ 0))
  have hPA_eq : ∀ x k, g₁ (x + euclideanIntCastHom 2 k) =
      g₁ x + euclideanIntCastHom 2 ((P * A) *ᵥ k) := fun x k ↦ by
    change eLift (F (x + euclideanIntCastHom 2 k)) = _
    rw [hEq, heEq, Matrix.mulVec_mulVec]; rfl
  have hBP_eq : ∀ x k, g₁ (x + euclideanIntCastHom 2 k) =
      g₁ x + euclideanIntCastHom 2 ((B * P) *ᵥ k) := fun x k ↦ by
    have hg2 : g₂ (x + euclideanIntCastHom 2 k) = g₂ x + euclideanIntCastHom 2 ((B * P) *ᵥ k) := by
      change euclideanMatrixCLM B (eLift (x + euclideanIntCastHom 2 k)) = _
      rw [heEq, map_add, euclideanMatrixCLM_euclideanIntCastHom, Matrix.mulVec_mulVec]; rfl
    have h1 := hdiff_const (x + euclideanIntCastHom 2 k)
    have h2 := hdiff_const x
    have h3 : g₁ (x + euclideanIntCastHom 2 k) - g₁ x =
        g₂ (x + euclideanIntCastHom 2 k) - g₂ x := by
      calc g₁ (x + euclideanIntCastHom 2 k) - g₁ x
          = (g₁ (x + euclideanIntCastHom 2 k) - g₂ (x + euclideanIntCastHom 2 k)) -
            (g₁ x - g₂ x) + (g₂ (x + euclideanIntCastHom 2 k) - g₂ x) := by abel
        _ = g₂ (x + euclideanIntCastHom 2 k) - g₂ x := by rw [h1, h2, sub_self, zero_add]
    rw [hg2, add_sub_cancel_left] at h3
    exact eq_add_of_sub_eq' h3
  obtain ⟨M₀, -, hM₀_uniq⟩ := existsUnique_toralLift_matrix
    ⟨fun q ↦ e (f q), e.continuous.comp f.continuous⟩ g₁ hlift₁
  have hPA_eq_BP : P * A = B * P := (hM₀_uniq (P * A) hPA_eq).trans (hM₀_uniq (B * P) hBP_eq).symm
  refine ⟨e.trans (toralAuto hP_det).symm, fun q ↦ ?_⟩
  apply (toralAuto hP_det).injective
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, he q]
  have hcomm : toralAuto hP_det (toralAuto hAdet ((toralAuto hP_det).symm (e q))) =
      toralAuto hB.abs_det_eq_one (e q) := by
    change (toralEndo P).comp (toralEndo A) ((toralAuto hP_det).symm (e q)) =
      toralEndo B (e q)
    rw [← toralEndo_mul, hPA_eq_BP, toralEndo_mul, AddMonoidHom.comp_apply]
    change toralEndo B (toralAuto hP_det ((toralAuto hP_det).symm (e q))) = _
    rw [Homeomorph.apply_symm_apply]
  exact hcomm.symm

/-- **Topological conjugacy on `UnitAddTorus (Fin 2)`**: under `HasPositiveDetOneJacobian F A M`,
`unitAddTorusHomeomorphOfLift F hF hA` is topologically conjugate to
`UnitAddTorus.matrixEndomorphism A`. -/
theorem exists_topologicalConjugacy_matrixEndomorphism_of_hasPositiveDetOneJacobian
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M) :
    ∃ h : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2),
      Function.Semiconj h (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
        (UnitAddTorus.matrixEndomorphism A) := by
  obtain ⟨hE, hhE⟩ := exists_topologicalConjugacy_toralAuto_of_hasPositiveDetOneJacobian hPos
  let eU := euclideanTorusHomeomorphUnitAddTorus 2
  refine ⟨(eU.symm.trans hE).trans eU, fun z ↦ ?_⟩
  simp only [Homeomorph.trans_apply]
  have h1 : eU.symm (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1 z) =
      toralHomeomorphOfLift F hPos.1 hPos.2.1 (eU.symm z) := by
    apply eU.injective
    rw [eU.apply_symm_apply, semiconj_euclideanTorusHomeomorphUnitAddTorus_ofLift,
      eU.apply_symm_apply]
  rw [h1, hhE (eU.symm z), semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto hPos.2.1]

end PositiveConeAnosovTheorems

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Arnold's cat map matrix has unimodular determinant `|det| = 1`. -/
theorem abs_det_catMap_eq_one : |TauCeti.catMap.det| = 1 := by
  rw [TauCeti.det_catMap]; norm_num

/-- **Positive witness**: Arnold's cat map lift `euclideanLinearHomeomorph` satisfies
`HasPositiveDetOneJacobian` with `M = TauCeti.catMap.map Int.cast`. -/
theorem hasPositiveDetOneJacobian_catMap :
    HasPositiveDetOneJacobian (euclideanLinearHomeomorph abs_det_catMap_eq_one) TauCeti.catMap
      (TauCeti.catMap.map (Int.cast : ℤ → ℝ)) := by
  refine ⟨fun x k ↦ by
      rw [euclideanLinearHomeomorph_apply, euclideanLinearHomeomorph_apply, map_add,
        euclideanMatrixCLM_euclideanIntCastHom],
    abs_det_catMap_eq_one,
    (euclideanMatrixCLM TauCeti.catMap).contDiff,
    (euclideanMatrixCLM (unimodularInvMatrix TauCeti.catMap)).contDiff,
    fun i j ↦ ?_, ?_, ?_, ?_, ?_, fun x ↦ ⟨?_, fun i j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [TauCeti.catMap_def]
  · simp [TauCeti.catMap_def]
  · simp [TauCeti.catMap_def]
  · simp [TauCeti.catMap_def]
  · simp [TauCeti.catMap_def]
  · rw [jacobianMatrix2_euclideanLinearHomeomorph, Matrix.det_fin_two]
    simp [TauCeti.catMap_def]; norm_num
  · rw [jacobianMatrix2_euclideanLinearHomeomorph]

/-- **Positive witness**: Arnold's cat map is a smooth Anosov toral diffeomorphism. -/
theorem isSmoothAnosovTorusTwo_catMap :
    IsSmoothAnosovTorusTwo (euclideanLinearHomeomorph abs_det_catMap_eq_one) TauCeti.catMap :=
  isSmoothAnosovTorusTwo_of_hasPositiveDetOneJacobian hasPositiveDetOneJacobian_catMap

/-- **Negative witness**: the identity diffeomorphism on $\mathbb{R}^2$ (matrix `1`) is not a
smooth Anosov toral diffeomorphism. -/
theorem not_isSmoothAnosovTorusTwo_one :
    ¬ IsSmoothAnosovTorusTwo (Homeomorph.refl (EuclideanSpace ℝ (Fin 2)))
      (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨-, -, -, -, eu, -, C, μ, hC, hμ, -, -, -, -, heu_norm, -, -, -, -, hexp, -⟩
  have hiter : ∀ m : ℕ, ((⇑(Homeomorph.refl (EuclideanSpace ℝ (Fin 2))))^[m]) = id := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ', ih]; rfl
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hμ) (C + 1)).exists
  have h1 := hexp n 0
  rw [hiter n, fderiv_id, ContinuousLinearMap.id_apply, heu_norm 0] at h1
  have hlt : 1 < C⁻¹ * μ ^ n := by
    rw [inv_mul_eq_div, one_lt_div (by linarith : 0 < C)]; linarith
  linarith

end Witnesses

end Dynamics
