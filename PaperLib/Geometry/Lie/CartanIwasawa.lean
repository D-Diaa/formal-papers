/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.SiegelModular
public import PaperLib.Geometry.Lie.BorelIwasawa.Basic
public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.Geometry.Lie.MatrixLieGroup.Flow
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Cartan
public import TauCeti.Geometry.Lie.Iwasawa
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Cartan

import TauCeti.Analysis.Matrix.Polar
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Cartan Involutions, Smooth `SL` Iwasawa Decomposition, and Polar/Cartan `K A⁺ K`

This module develops three classical structural decompositions for finite-dimensional smooth Lie
groups and general/special linear matrix groups over `ℝ` and `ℂ`:

1. **Smooth Lie-group Cartan involutions and symmetric pairs**: defines `LieGroup.fixedSubgroup`
   and `LieGroup.IsCartanInvolution`, proves that the fixed-point Lie subalgebra equals the
   `+1`-eigenspace of the induced Lie-algebra involution, and constructs Cartan involutions
   `g ↦ (gᴴ)⁻¹` on `GL(n, 𝕜)` and `SL(n, 𝕜)`.
2. **Smooth `SL` Iwasawa `KAN` decomposition**: restricts `TauCeti.iwasawaDiffeomorph` and
   `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph` to
   `specialLinearMatrixSubgroup (Fin n) 𝕜` over `[RCLike 𝕜]`.
3. **Hermitian square roots, polar `K · P` decomposition, and Cartan `K A⁺ K` decomposition**:
   extends `Matrix.PosDef.sqrtGL` to `[RCLike 𝕜]`, proves uniqueness of positive-definite square
   roots, constructs the smooth polar diffeomorphism onto `U(n) × P` (and its `SL` restriction),
   and proves the singular-value Cartan `K A⁺ K` decomposition for `GL(n, 𝕜)` and `SL(n, 𝕜)`.

## Main declarations

* `LieGroup.fixedSubgroup`, `LieGroup.IsCartanInvolution`,
  `LieGroup.isClosed_fixedSubgroup`, `LieGroup.isEmbeddedLieSubgroup_fixedSubgroup`,
  `LieGroup.lieSubalgebraOfSubgroup_fixedSubgroup`,
  `LieGroup.isSymmetricDecomposition_fixedSubgroup`
* `Matrix.glCartanInvolution`, `Matrix.isCartanInvolution_glCartanInvolution`,
  `Matrix.unitsLieAlgebraLieEquiv_lieMap_glCartanInvolution`,
  `Matrix.slCartanInvolution`, `Matrix.isCartanInvolution_slCartanInvolution`
* `Matrix.slPosDiagonalSubgroup`, `Matrix.slIwasawaDiffeomorph`, `Matrix.existsUnique_slIwasawa`,
  `Matrix.GeneralLinearGroup.slRightIwasawaDiffeomorph`,
  `Matrix.GeneralLinearGroup.slRightIwasawa_prod_rightIwasawaDiag_eq_one`,
  `Matrix.GeneralLinearGroup.slRightIwasawa_finTwo_witness`
* `Matrix.PosDef.hermitianSqrtGL`, `Matrix.PosDef.eq_hermitianSqrtGL_of_posSemidef_mul_self`,
  `Matrix.polarDiffeomorph`, `Matrix.existsUnique_unitary_mul_posDef`,
  `Matrix.SpecialLinearGroup.slHermitianExpHomeomorph`,
  `Matrix.SpecialLinearGroup.polarHomeomorph`,
  `Matrix.SpecialLinearGroup.existsUnique_specialUnitary_mul_posDef`
* `Matrix.existsUnique_cartan_KAK_gl`, `Matrix.existsUnique_cartan_KAK_sl`,
  `Matrix.cartan_KAK_sl_finTwo_witness`
-/

public section

open Matrix Manifold Filter Topology PaperLib.Matrix
open scoped ComplexOrder ContDiff Manifold Pointwise

/-! ### 1. Smooth Lie-group Cartan involutions and symmetric pairs -/

namespace LieGroup

section FixedAndCartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {n : ℕ∞ω}

/-- The subgroup of fixed points `G^θ = { g ∈ G | θ g = g }` of a smooth group endomorphism
`θ : ContMDiffMonoidMorphism I I n G G`. -/
def fixedSubgroup (θ : ContMDiffMonoidMorphism I I n G G) : Subgroup G :=
  TauCeti.fixedSubgroup θ.toMonoidHom

/-- Definitional expansion of `LieGroup.fixedSubgroup`. -/
theorem fixedSubgroup_def (θ : ContMDiffMonoidMorphism I I n G G) :
    fixedSubgroup θ = TauCeti.fixedSubgroup θ.toMonoidHom := (rfl)

/-- Membership characterization for `LieGroup.fixedSubgroup`. -/
@[simp, grind =] theorem mem_fixedSubgroup_iff {θ : ContMDiffMonoidMorphism I I n G G} {g : G} :
    g ∈ fixedSubgroup θ ↔ θ g = g := (Iff.rfl)

/-- The fixed subgroup of a smooth group endomorphism on a Hausdorff space is closed. -/
theorem isClosed_fixedSubgroup [T2Space G] (θ : ContMDiffMonoidMorphism I I n G G) :
    IsClosed (fixedSubgroup θ : Set G) :=
  isClosed_eq θ.contMDiff_toFun.continuous continuous_id

/-- A smooth Lie-group endomorphism `θ` is a *Cartan involution* if it is involutive
(`θ (θ g) = g`) and its fixed-point subgroup `fixedSubgroup θ` is compact. -/
def IsCartanInvolution (θ : ContMDiffMonoidMorphism I I ∞ G G) : Prop :=
  (∀ g : G, θ (θ g) = g) ∧ IsCompact (fixedSubgroup θ : Set G)

/-- Characterization of `LieGroup.IsCartanInvolution`. -/
@[simp, grind =] theorem isCartanInvolution_iff {θ : ContMDiffMonoidMorphism I I ∞ G G} :
    IsCartanInvolution θ ↔ (∀ g : G, θ (θ g) = g) ∧ IsCompact (fixedSubgroup θ : Set G) :=
  (Iff.rfl)

/-- Every Cartan involution satisfies `θ (θ g) = g`. -/
theorem IsCartanInvolution.involutive {θ : ContMDiffMonoidMorphism I I ∞ G G}
    (hθ : IsCartanInvolution θ) : ∀ g : G, θ (θ g) = g := hθ.1

/-- The fixed subgroup of a Cartan involution is compact. -/
theorem IsCartanInvolution.isCompact_fixedSubgroup {θ : ContMDiffMonoidMorphism I I ∞ G G}
    (hθ : IsCartanInvolution θ) : IsCompact (fixedSubgroup θ : Set G) := hθ.2

section LieStructure

variable [LieGroup I ∞ G]

/-- The fixed subgroup of a Cartan involution is closed. -/
theorem IsCartanInvolution.isClosed_fixedSubgroup {θ : ContMDiffMonoidMorphism I I ∞ G G}
    (_ : IsCartanInvolution θ) : IsClosed (fixedSubgroup θ : Set G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact LieGroup.isClosed_fixedSubgroup θ

variable [FiniteDimensional ℝ E]

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The fixed subgroup of a smooth endomorphism of a finite-dimensional real Lie group is an
embedded Lie subgroup. -/
theorem isEmbeddedLieSubgroup_fixedSubgroup (θ : ContMDiffMonoidMorphism I I ∞ G G) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := I) (fixedSubgroup θ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_fixedSubgroup θ)

/-- The fixed subgroup of a Cartan involution is an embedded Lie subgroup. -/
theorem IsCartanInvolution.isEmbeddedLieSubgroup_fixedSubgroup
    {θ : ContMDiffMonoidMorphism I I ∞ G G} (_ : IsCartanInvolution θ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := I) (fixedSubgroup θ) :=
  LieGroup.isEmbeddedLieSubgroup_fixedSubgroup θ

section WithT2Space

variable [T2Space G]

/-- For an involutive smooth endomorphism `θ` of a finite-dimensional real Lie group `G`, the
Lie subalgebra of its fixed subgroup equals the fixed subalgebra of `θ.toInvolutiveLieEquiv`. -/
theorem lieSubalgebraOfSubgroup_fixedSubgroup (θ : ContMDiffMonoidMorphism I I ∞ G G)
    (hθ : ∀ g : G, θ (θ g) = g) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (fixedSubgroup θ) =
      (θ.toInvolutiveLieEquiv hθ).toLieHom.fixedSubalgebra := by
  have hclosed : IsClosed (fixedSubgroup θ : Set G) := isClosed_fixedSubgroup θ
  ext X
  rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hclosed, LieHom.mem_fixedSubalgebra,
    ContMDiffMonoidMorphism.toInvolutiveLieEquiv_toLieHom]
  constructor
  · intro hX
    have hγ : oneParameterSubgroup (I := I) (G := G) (lieMap θ X) =
        oneParameterSubgroup (I := I) (G := G) X := by
      ext t
      have ht := hX (Multiplicative.toAdd t)
      rw [mem_fixedSubgroup_iff] at ht
      have hexp : θ (lieExp (Multiplicative.toAdd t • X)) =
          lieExp (Multiplicative.toAdd t • lieMap θ X) := by
        simpa only [map_smul] using map_lieExp θ (Multiplicative.toAdd t • X)
      have hof : t = Multiplicative.ofAdd (Multiplicative.toAdd t) := (ofAdd_toAdd t).symm
      rw [hof, oneParameterSubgroup_apply, oneParameterSubgroup_apply]
      exact hexp.symm.trans ht
    exact oneParameterSubgroup_injective (I := I) (G := G) hγ
  · intro hX t
    rw [mem_fixedSubgroup_iff]
    have hexp := map_lieExp θ (t • X)
    rw [map_smul, hX] at hexp
    exact hexp

/-- An involutive smooth endomorphism `θ` induces a symmetric decomposition of
`LeftInvariantDerivation I G` whose `+1`-subalgebra is the Lie subalgebra of `fixedSubgroup θ`. -/
theorem isSymmetricDecomposition_fixedSubgroup (θ : ContMDiffMonoidMorphism I I ∞ G G)
    (hθ : ∀ g : G, θ (θ g) = g) :
    LieAlgebra.IsSymmetricDecomposition
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (fixedSubgroup θ))
      (θ.toInvolutiveLieEquiv hθ).antiFixedSubmodule := by
  rw [lieSubalgebraOfSubgroup_fixedSubgroup θ hθ]
  exact θ.isSymmetricDecomposition_leftInvariantDerivation hθ

/-- The Lie subalgebra of `fixedSubgroup θ` equals the fixed subalgebra of
`θ.toInvolutiveLieEquiv`. -/
theorem IsCartanInvolution.lieSubalgebraOfSubgroup_fixedSubgroup
    {θ : ContMDiffMonoidMorphism I I ∞ G G} (hθ : IsCartanInvolution θ) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (fixedSubgroup θ) =
      (θ.toInvolutiveLieEquiv hθ.involutive).toLieHom.fixedSubalgebra :=
  LieGroup.lieSubalgebraOfSubgroup_fixedSubgroup θ hθ.involutive

/-- A Cartan involution induces a symmetric decomposition of the Lie algebra of `G` with
`+1`-component equal to the Lie algebra of `fixedSubgroup θ`. -/
theorem IsCartanInvolution.isSymmetricDecomposition {θ : ContMDiffMonoidMorphism I I ∞ G G}
    (hθ : IsCartanInvolution θ) :
    LieAlgebra.IsSymmetricDecomposition
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (fixedSubgroup θ))
      (θ.toInvolutiveLieEquiv hθ.involutive).antiFixedSubmodule :=
  LieGroup.isSymmetricDecomposition_fixedSubgroup θ hθ.involutive

end WithT2Space

end LieStructure
end FixedAndCartan

end LieGroup

namespace Matrix

section MatrixCartanInvolutions

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def starMatrixCLM (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
  let f : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r A ↦ by
        ext i j
        simp [star_trivial] }
  f.toContinuousLinearMap

private lemma starMatrixCLM_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    starMatrixCLM n 𝕜 A = Aᴴ := rfl

private def starInvMonoidHom (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    GL (Fin n) 𝕜 →* GL (Fin n) 𝕜 where
  toFun g := (star g)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [star_mul]

private lemma contMDiff_starGL (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
      (star : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hstar : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
      (fun g : GL (Fin n) 𝕜 ↦ starMatrixCLM n 𝕜 (g : Matrix (Fin n) (Fin n) 𝕜)) :=
    (starMatrixCLM n 𝕜).contDiff.contMDiff.comp Units.contMDiff_val
  exact hstar.congr fun _ ↦ rfl

/-- The standard Cartan involution `g ↦ (gᴴ)⁻¹` on `GL (Fin n) 𝕜` for `𝕜 = ℝ` or `ℂ`, packaged
as a smooth Lie-group automorphism. -/
def glCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    ContMDiffMonoidMorphism 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜)
      𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞ (GL (Fin n) 𝕜) (GL (Fin n) 𝕜) where
  toMonoidHom := starInvMonoidHom n 𝕜
  contMDiff_toFun := (contMDiff_starGL n 𝕜).inv

/-- Definitional expansion of `Matrix.glCartanInvolution`. -/
theorem glCartanInvolution_def (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    (glCartanInvolution n 𝕜 : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) = fun g ↦ (star g)⁻¹ := (rfl)

/-- Pointwise evaluation of `Matrix.glCartanInvolution`. -/
@[simp, grind =] theorem glCartanInvolution_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : GL (Fin n) 𝕜) : glCartanInvolution n 𝕜 g = (star g)⁻¹ := (rfl)

/-- Underlying matrix of `glCartanInvolution n 𝕜 g`. -/
theorem coe_glCartanInvolution_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : GL (Fin n) 𝕜) :
    ((glCartanInvolution n 𝕜 g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have h : (star g)⁻¹ = star (g⁻¹) :=
    inv_eq_of_mul_eq_one_right (by rw [← star_mul, inv_mul_cancel, star_one])
  rw [glCartanInvolution_apply, h, ← star_eq_conjTranspose]
  rfl

/-- `glCartanInvolution n 𝕜` is involutive. -/
theorem glCartanInvolution_involutive (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : GL (Fin n) 𝕜) : glCartanInvolution n 𝕜 (glCartanInvolution n 𝕜 g) = g := by
  simp [glCartanInvolution_apply]

/-- The fixed subgroup of `glCartanInvolution n 𝕜` is `unitarySubgroup (GL (Fin n) 𝕜)`. -/
theorem fixedSubgroup_glCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    LieGroup.fixedSubgroup (glCartanInvolution n 𝕜) = unitarySubgroup (GL (Fin n) 𝕜) := by
  ext g
  rw [LieGroup.mem_fixedSubgroup_iff, glCartanInvolution_apply, mem_unitarySubgroup_iff,
    TauCeti.mem_unitary_units_iff, Unitary.mem_iff]
  constructor
  · intro h
    have hinv : star g = g⁻¹ := (inv_inv (star g)).symm.trans (congrArg Inv.inv h)
    have h1 : star (g : Matrix (Fin n) (Fin n) 𝕜) =
        ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
      change ((star g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = _
      rw [hinv]
    rw [h1]
    exact ⟨by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
      by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  · intro h
    have hmul : star g * g = 1 :=
      Units.ext (by simpa only [Units.val_mul, Units.coe_star, Units.val_one] using h.1)
    exact inv_eq_of_mul_eq_one_right hmul

/-- Over `ℝ`, the fixed subgroup of `glCartanInvolution n ℝ` is
`orthogonalMatrixSubgroup (Fin n)`. -/
theorem fixedSubgroup_glCartanInvolution_real (n : ℕ) :
    LieGroup.fixedSubgroup (glCartanInvolution n ℝ) = orthogonalMatrixSubgroup (Fin n) := by
  rw [fixedSubgroup_glCartanInvolution]
  ext g
  rw [mem_orthogonalMatrixSubgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff, mul_eq_one_comm]

/-- Over `ℂ`, the fixed subgroup of `glCartanInvolution n ℂ` is `unitaryMatrixSubgroup (Fin n)`. -/
theorem fixedSubgroup_glCartanInvolution_complex (n : ℕ) :
    LieGroup.fixedSubgroup (glCartanInvolution n ℂ) = unitaryMatrixSubgroup (Fin n) := by
  rw [fixedSubgroup_glCartanInvolution]
  ext g
  rw [mem_unitaryMatrixSubgroup_iff, mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
    Unitary.mem_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩⟩

/-- `glCartanInvolution n 𝕜` is a Cartan involution of `GL (Fin n) 𝕜`. -/
theorem isCartanInvolution_glCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    LieGroup.IsCartanInvolution (glCartanInvolution n 𝕜) := by
  refine ⟨glCartanInvolution_involutive n 𝕜, ?_⟩
  rw [fixedSubgroup_glCartanInvolution]
  exact GeneralLinearGroup.isCompact_unitarySubgroup

/-- Under `unitsLieAlgebraLieEquiv`, the differential of `glCartanInvolution` is `A ↦ -Aᴴ`. -/
theorem unitsLieAlgebraLieEquiv_lieMap_glCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (D : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) (GL (Fin n) 𝕜)) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv (lieMap (glCartanInvolution n 𝕜) D) =
      -(TauCeti.Lie.unitsLieAlgebraLieEquiv D)ᴴ := by
  set X : Matrix (Fin n) (Fin n) 𝕜 := TauCeti.Lie.unitsLieAlgebraLieEquiv D
  set Y : Matrix (Fin n) (Fin n) 𝕜 :=
    TauCeti.Lie.unitsLieAlgebraLieEquiv (lieMap (glCartanInvolution n 𝕜) D)
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • Y) = NormedSpace.exp (t • (-Xᴴ)) := by
    intro t
    have h1 := map_lieExp (glCartanInvolution n 𝕜) (t • D)
    rw [map_smul] at h1
    have h2 := congrArg Units.val h1
    have hL : ((lieExp (t • lieMap (glCartanInvolution n 𝕜) D) : GL (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜) = NormedSpace.exp (t • Y) := by
      rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv.symm_apply_apply (t • lieMap _ D),
        map_smul, TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_apply, lieExp_eq_expUnit,
        TauCeti.expUnit_coe]
      simp [Y]
    have hR : ((glCartanInvolution n 𝕜 (lieExp (t • D)) : GL (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜) = NormedSpace.exp (t • (-Xᴴ)) := by
      have hD : ((lieExp (t • D) : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
          NormedSpace.exp (t • X) := by
        rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv.symm_apply_apply (t • D), map_smul,
          TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_apply, lieExp_eq_expUnit, TauCeti.expUnit_coe]
        simp [X]
      rw [coe_glCartanInvolution_apply]
      have hinv : (((lieExp (t • D) : GL (Fin n) 𝕜)⁻¹ : GL (Fin n) 𝕜) :
          Matrix (Fin n) (Fin n) 𝕜) = NormedSpace.exp (-(t • X)) := by
        apply Units.inv_eq_of_mul_eq_one_right
        rw [hD, ← NormedSpace.exp_add_of_commute (Commute.refl (t • X)).neg_right,
          add_neg_cancel, NormedSpace.exp_zero]
      rw [hinv, ← star_eq_conjTranspose, NormedSpace.star_exp]
      simp [star_eq_conjTranspose, smul_neg]
    exact hL.symm.trans (h2.symm.trans hR)
  exact TauCeti.eq_of_forall_exp_smul_eq hexp

section SpecialLinearCartan

attribute [local instance]
  PaperLib.Matrix.matrixGroupChartedSpace PaperLib.Matrix.matrixGroupLieGroup

private lemma glCartanInvolution_mem_specialLinear {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g : GL (Fin n) 𝕜} (hg : g ∈ specialLinearMatrixSubgroup (Fin n) 𝕜) :
    glCartanInvolution n 𝕜 g ∈ specialLinearMatrixSubgroup (Fin n) 𝕜 := by
  rw [mem_specialLinearMatrixSubgroup_iff, coe_glCartanInvolution_apply, det_conjTranspose]
  have hginv : g⁻¹ ∈ specialLinearMatrixSubgroup (Fin n) 𝕜 := inv_mem hg
  rw [mem_specialLinearMatrixSubgroup_iff] at hginv
  rw [hginv, star_one]

/-- The Cartan involution `g ↦ (gᴴ)⁻¹` restricted to `specialLinearMatrixSubgroup (Fin n) 𝕜` as
a smooth Lie-group automorphism. -/
def slCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    ContMDiffMonoidMorphism
      𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) 𝕜))
      𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) 𝕜)) ∞
      (specialLinearMatrixSubgroup (Fin n) 𝕜)
      (specialLinearMatrixSubgroup (Fin n) 𝕜) where
  toMonoidHom :=
    { toFun := fun g ↦ ⟨glCartanInvolution n 𝕜 g.1, glCartanInvolution_mem_specialLinear g.2⟩
      map_one' := Subtype.ext (map_one (glCartanInvolution n 𝕜))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (glCartanInvolution n 𝕜) a.1 b.1) }
  contMDiff_toFun := by
    rw [contMDiff_iff_contMDiff_coe_matrix]
    have hsub :=
      (matrixEmbeddedLieData (specialLinearMatrixSubgroup (Fin n) 𝕜)).contMDiff_subtypeVal
    exact Units.contMDiff_val.comp ((glCartanInvolution n 𝕜).contMDiff_toFun.comp hsub)

/-- Definitional expansion of `Matrix.slCartanInvolution` on underlying `GL` elements. -/
theorem slCartanInvolution_def (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    (fun g : specialLinearMatrixSubgroup (Fin n) 𝕜 ↦ (slCartanInvolution n 𝕜 g : GL (Fin n) 𝕜)) =
      fun g ↦ glCartanInvolution n 𝕜 g.1 := (rfl)

/-- Coercion of `slCartanInvolution n 𝕜 g` to `GL (Fin n) 𝕜` agrees with `glCartanInvolution`. -/
@[simp, grind =] theorem coe_slCartanInvolution_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    (slCartanInvolution n 𝕜 g : GL (Fin n) 𝕜) = glCartanInvolution n 𝕜 g.1 := (rfl)

/-- `slCartanInvolution n 𝕜` is involutive. -/
@[simp] theorem slCartanInvolution_involutive (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    slCartanInvolution n 𝕜 (slCartanInvolution n 𝕜 g) = g :=
  Subtype.ext (glCartanInvolution_involutive n 𝕜 g.1)

/-- Membership in `LieGroup.fixedSubgroup (slCartanInvolution n 𝕜)` corresponds to
`TauCeti.GLSpecialUnitary (Fin n) 𝕜` in `GL (Fin n) 𝕜`. -/
theorem mem_fixedSubgroup_slCartanInvolution_iff (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    g ∈ LieGroup.fixedSubgroup (slCartanInvolution n 𝕜) ↔
      (g : GL (Fin n) 𝕜) ∈ TauCeti.GLSpecialUnitary (Fin n) 𝕜 := by
  rw [LieGroup.mem_fixedSubgroup_iff, Subtype.ext_iff, coe_slCartanInvolution_apply,
    ← LieGroup.mem_fixedSubgroup_iff, fixedSubgroup_glCartanInvolution,
    TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det,
    ← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, ← specialLinearMatrixSubgroup_def]
  exact ⟨fun h ↦ ⟨h, g.2⟩, fun h ↦ h.1⟩

/-- The image of `LieGroup.fixedSubgroup (slCartanInvolution n 𝕜)` inside `GL (Fin n) 𝕜` is
`TauCeti.GLSpecialUnitary (Fin n) 𝕜`. -/
theorem fixedSubgroup_slCartanInvolution_map_subtype (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    (LieGroup.fixedSubgroup (slCartanInvolution n 𝕜)).map
        (specialLinearMatrixSubgroup (Fin n) 𝕜).subtype =
      TauCeti.GLSpecialUnitary (Fin n) 𝕜 := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, mem_fixedSubgroup_slCartanInvolution_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hx
    have hdet : x ∈ specialLinearMatrixSubgroup (Fin n) 𝕜 := by
      rw [specialLinearMatrixSubgroup_def, Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
      exact (TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det (Fin n) 𝕜 ▸ hx).2
    exact ⟨⟨x, hdet⟩, hx, rfl⟩

/-- Over `ℝ`, the ambient image of the fixed subgroup of `slCartanInvolution n ℝ` is `SO(n)`. -/
theorem fixedSubgroup_slCartanInvolution_real (n : ℕ) :
    (LieGroup.fixedSubgroup (slCartanInvolution n ℝ)).map
        (specialLinearMatrixSubgroup (Fin n) ℝ).subtype =
      specialOrthogonalMatrixSubgroup (Fin n) := by
  rw [fixedSubgroup_slCartanInvolution_map_subtype]
  ext x
  rw [specialOrthogonalMatrixSubgroup_def, Subgroup.mem_inf,
    TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det (Fin n) ℝ, Subgroup.mem_inf,
    mem_orthogonalMatrixSubgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff, mul_eq_one_comm,
    ← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, ← specialLinearMatrixSubgroup_def]

/-- Over `ℂ`, the ambient image of the fixed subgroup of `slCartanInvolution n ℂ` is `SU(n)`. -/
theorem fixedSubgroup_slCartanInvolution_complex (n : ℕ) :
    (LieGroup.fixedSubgroup (slCartanInvolution n ℂ)).map
        (specialLinearMatrixSubgroup (Fin n) ℂ).subtype =
      specialUnitaryMatrixSubgroup (Fin n) := by
  rw [fixedSubgroup_slCartanInvolution_map_subtype]
  ext x
  rw [specialUnitaryMatrixSubgroup_def, Subgroup.mem_inf, mem_unitaryMatrixSubgroup_iff,
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, Matrix.mem_specialUnitaryGroup_iff,
    Matrix.mem_unitaryGroup_iff', mem_specialLinearMatrixSubgroup_iff, star_eq_conjTranspose]

/-- `slCartanInvolution n 𝕜` is a Cartan involution of `specialLinearMatrixSubgroup (Fin n) 𝕜`. -/
theorem isCartanInvolution_slCartanInvolution (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    LieGroup.IsCartanInvolution (slCartanInvolution n 𝕜) := by
  refine ⟨slCartanInvolution_involutive n 𝕜, ?_⟩
  have hcompact : IsCompact (TauCeti.GLSpecialUnitary (Fin n) 𝕜 : Set (GL (Fin n) 𝕜)) :=
    GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset
      (TauCeti.isClosed_GLSpecialUnitary (Fin n) 𝕜)
      fun _ h ↦ TauCeti.GLSpecialUnitary.le_unitarySubgroup h
  have himg : Subtype.val '' (LieGroup.fixedSubgroup (slCartanInvolution n 𝕜) :
      Set (specialLinearMatrixSubgroup (Fin n) 𝕜)) =
      (TauCeti.GLSpecialUnitary (Fin n) 𝕜 : Set (GL (Fin n) 𝕜)) := by
    rw [← fixedSubgroup_slCartanInvolution_map_subtype]
    ext x
    simp [Set.mem_image]
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (himg ▸ hcompact)

end SpecialLinearCartan
end MatrixCartanInvolutions

/-! ### 2. Smooth `SL` Iwasawa `KAN` decomposition -/

section SLSubgroupSetup

/-- `TauCeti.GLSpecialUnitary (Fin n) 𝕜` is a matrix Lie group over `[RCLike 𝕜]`. -/
theorem isMatrixLieGroup_glSpecialUnitary (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    IsMatrixLieGroup (TauCeti.GLSpecialUnitary (Fin n) 𝕜) :=
  ⟨TauCeti.isClosed_GLSpecialUnitary (Fin n) 𝕜⟩

/-- The determinant-one positive real diagonal subgroup `A ∩ SL(n, ℝ)` inside `GL (Fin n) ℝ`. -/
noncomputable def slPosDiagonalSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℝ) :=
  TauCeti.posDiagonalSubgroup (Fin n) ℝ ⊓ specialLinearMatrixSubgroup (Fin n) ℝ

/-- Definitional expansion of `Matrix.slPosDiagonalSubgroup`. -/
theorem slPosDiagonalSubgroup_def (n : ℕ) :
    slPosDiagonalSubgroup n =
      TauCeti.posDiagonalSubgroup (Fin n) ℝ ⊓ specialLinearMatrixSubgroup (Fin n) ℝ :=
  (rfl)

/-- Membership characterization for `Matrix.slPosDiagonalSubgroup`. -/
@[simp, grind =] theorem mem_slPosDiagonalSubgroup_iff {n : ℕ} {g : GL (Fin n) ℝ} :
    g ∈ slPosDiagonalSubgroup n ↔
      g ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ ∧ (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [slPosDiagonalSubgroup_def, Subgroup.mem_inf, mem_specialLinearMatrixSubgroup_iff]

/-- `Matrix.slPosDiagonalSubgroup n` is a matrix Lie group. -/
instance instIsMatrixLieGroupSLPosDiagonal (n : ℕ) :
    IsMatrixLieGroup (slPosDiagonalSubgroup n) :=
  ⟨by
    rw [slPosDiagonalSubgroup_def, Subgroup.coe_inf]
    exact (TauCeti.isClosed_posDiagonalSubgroup (Fin n) ℝ).inter
      (IsMatrixLieGroup.isClosed (G := specialLinearMatrixSubgroup (Fin n) ℝ))⟩

/-- Every upper-unitriangular matrix has determinant `1`. -/
theorem upperUnitriangularGroup_le_specialLinear (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ≤ specialLinearMatrixSubgroup (Fin n) 𝕜 := by
  intro u hu
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [mem_specialLinearMatrixSubgroup_iff, Matrix.det_of_isUpperTriangular hu'.isUpperTriangular]
  exact Finset.prod_eq_one fun i _ ↦ hu'.apply_diag i

/-- If `k * a * u` in the Iwasawa factorization lies in `SL(n, 𝕜)`, then automatically `det k = 1`
and `det a = 1`. -/
theorem det_eq_one_of_iwasawa_mem_specialLinear {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {k : GL (Fin n) 𝕜} {a : GL (Fin n) ℝ} {u : GL (Fin n) 𝕜}
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
    (hg : k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u ∈
      specialLinearMatrixSubgroup (Fin n) 𝕜) :
    k ∈ TauCeti.GLSpecialUnitary (Fin n) 𝕜 ∧ a ∈ slPosDiagonalSubgroup n := by
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha
  have hdet_u : (u : Matrix (Fin n) (Fin n) 𝕜).det = 1 :=
    mem_specialLinearMatrixSubgroup_iff.mp (upperUnitriangularGroup_le_specialLinear n 𝕜 hu)
  have hdet_aℝ : (a : Matrix (Fin n) (Fin n) ℝ).det = ∏ i, d i := by
    rw [had, det_diagonal]
  have hdet_a𝕜 :
      ((GeneralLinearGroup.map (algebraMap ℝ 𝕜) a : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det =
        ((∏ i, d i : ℝ) : 𝕜) := by
    rw [GeneralLinearGroup.val_map_apply, had, diagonal_map (map_zero _), det_diagonal,
      ← map_prod (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal]
  have hdet_g :
      (k : Matrix (Fin n) (Fin n) 𝕜).det * ((∏ i, d i : ℝ) : 𝕜) = 1 := by
    have hg' := mem_specialLinearMatrixSubgroup_iff.mp hg
    simpa only [Units.val_mul, det_mul, hdet_a𝕜, hdet_u, mul_one] using hg'
  have hk_norm : ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary
      (Matrix.det_of_mem_unitary (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk))
  have hprod_pos : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd i
  have hnorm := congrArg (‖·‖) hdet_g
  rw [norm_mul, hk_norm, one_mul, RCLike.norm_ofReal, abs_of_pos hprod_pos, norm_one] at hnorm
  have hdet_k : (k : Matrix (Fin n) (Fin n) 𝕜).det = 1 := by
    simpa only [hnorm, RCLike.ofReal_one, mul_one] using hdet_g
  refine ⟨?_, mem_slPosDiagonalSubgroup_iff.mpr ⟨ha, hdet_aℝ.trans hnorm⟩⟩
  rw [TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det, Subgroup.mem_inf, MonoidHom.mem_ker,
    Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one]
  exact ⟨hk, hdet_k⟩

end SLSubgroupSetup

section SpecialLinearIwasawa

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] isMatrixLieGroup_glSpecialUnitary
attribute [local instance]
  PaperLib.Matrix.matrixGroupChartedSpace PaperLib.Matrix.matrixGroupLieGroup

private lemma mem_specialLinear_of_mem_glSpecialUnitary {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {k : GL (Fin n) 𝕜} (hk : k ∈ TauCeti.GLSpecialUnitary (Fin n) 𝕜) :
    k ∈ specialLinearMatrixSubgroup (Fin n) 𝕜 := by
  rw [TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det] at hk
  rw [specialLinearMatrixSubgroup_def, Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  exact hk.2

private lemma map_mem_specialLinear_of_mem_slPosDiagonal {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : GL (Fin n) ℝ} (ha : a ∈ slPosDiagonalSubgroup n) :
    GeneralLinearGroup.map (algebraMap ℝ 𝕜) a ∈ specialLinearMatrixSubgroup (Fin n) 𝕜 := by
  rw [mem_specialLinearMatrixSubgroup_iff, GeneralLinearGroup.val_map_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, (mem_slPosDiagonalSubgroup_iff.mp ha).2, map_one]

/-- **Smooth `SL` Iwasawa `KAN` diffeomorphism**: multiplication `K_SL × A_SL × N → SL(n, 𝕜)`
is a real smooth diffeomorphism from `SO(n)/SU(n)` times determinant-one positive real diagonal
matrices times upper-unitriangular matrices onto `specialLinearMatrixSubgroup (Fin n) 𝕜`. -/
noncomputable def slIwasawaDiffeomorph (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Diffeomorph
      (𝓘(ℝ, matrixLieModel (TauCeti.GLSpecialUnitary (Fin n) 𝕜)).prod
        (𝓘(ℝ, matrixLieModel (slPosDiagonalSubgroup n)).prod
          𝓘(ℝ, matrixLieModel (TauCeti.upperUnitriangularGroup (Fin n) 𝕜))))
      𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) 𝕜))
      (TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
        TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
      (specialLinearMatrixSubgroup (Fin n) 𝕜) ∞ where
  toFun p :=
    ⟨p.1.1 * GeneralLinearGroup.map (algebraMap ℝ 𝕜) p.2.1.1 * p.2.2.1,
      mul_mem (mul_mem (mem_specialLinear_of_mem_glSpecialUnitary p.1.2)
          (map_mem_specialLinear_of_mem_slPosDiagonal p.2.1.2))
        (upperUnitriangularGroup_le_specialLinear n 𝕜 p.2.2.2)⟩
  invFun g :=
    let q := (TauCeti.iwasawaDiffeomorph 𝕜 n).symm g.1
    have hq : q.1.1 * GeneralLinearGroup.map (algebraMap ℝ 𝕜) q.2.1.1 * q.2.2.1 ∈
        specialLinearMatrixSubgroup (Fin n) 𝕜 := by
      have happ := congrArg Units.val ((TauCeti.iwasawaDiffeomorph 𝕜 n).apply_symm_apply g.1)
      rw [TauCeti.iwasawaDiffeomorph_apply] at happ
      exact Units.ext happ ▸ g.2
    have hdet := det_eq_one_of_iwasawa_mem_specialLinear q.1.2 q.2.1.2 q.2.2.2 hq
    (⟨q.1.1, hdet.1⟩, ⟨q.2.1.1, hdet.2⟩, q.2.2)
  left_inv p := by
    have h := (TauCeti.iwasawaDiffeomorph 𝕜 n).symm_apply_apply
      (⟨p.1.1, TauCeti.GLSpecialUnitary.le_unitarySubgroup p.1.2⟩,
        ⟨p.2.1.1, (mem_slPosDiagonalSubgroup_iff.mp p.2.1.2).1⟩, p.2.2)
    rw [TauCeti.iwasawaDiffeomorph_apply] at h
    exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
      (Prod.ext (Subtype.ext (congrArg (fun x ↦ x.2.1.1) h)) (congrArg (fun x ↦ x.2.2) h))
  right_inv g := by
    apply Subtype.ext
    simpa only [← TauCeti.iwasawaDiffeomorph_apply] using
      (TauCeti.iwasawaDiffeomorph 𝕜 n).apply_symm_apply g.1
  contMDiff_toFun := by
    rw [contMDiff_iff_contMDiff_coe_matrix]
    let Idom := 𝓘(ℝ, matrixLieModel (TauCeti.GLSpecialUnitary (Fin n) 𝕜)).prod
      (𝓘(ℝ, matrixLieModel (slPosDiagonalSubgroup n)).prod
        𝓘(ℝ, matrixLieModel (TauCeti.upperUnitriangularGroup (Fin n) 𝕜)))
    have hk : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
        (fun p : TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
            TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ↦
          (p.1.1 : Matrix (Fin n) (Fin n) 𝕜)) :=
      (contMDiff_coe_matrixLieGroup (TauCeti.GLSpecialUnitary (Fin n) 𝕜)).comp contMDiff_fst
    have ha : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
        (fun p : TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
            TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ↦
          (GeneralLinearGroup.map (algebraMap ℝ 𝕜) p.2.1.1 : Matrix (Fin n) (Fin n) 𝕜)) :=
      Units.contMDiff_val.comp
        ((GeneralLinearGroup.contMDiff_map_real (𝕜 := 𝕜) (n := Fin n)).comp
          ((matrixEmbeddedLieData (slPosDiagonalSubgroup n)).contMDiff_subtypeVal.comp
            (contMDiff_fst.comp contMDiff_snd)))
    have hu : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
        (fun p : TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
            TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ↦
          (p.2.2.1 : Matrix (Fin n) (Fin n) 𝕜)) :=
      Units.contMDiff_val.comp
        ((TauCeti.Lie.upperUnitriangularEmbeddedLieSubgroupData (n := Fin n)
          (𝕜 := 𝕜)).contMDiff_subtypeVal.comp (contMDiff_snd.comp contMDiff_snd))
    refine (contDiff_mul.comp_contMDiff
      ((contDiff_mul.comp_contMDiff (hk.prodMk_space ha)).prodMk_space hu)).congr fun p ↦ ?_
    change ((p.1.1 * GeneralLinearGroup.map (algebraMap ℝ 𝕜) p.2.1.1 * p.2.2.1 :
      GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = _
    rw [Units.val_mul, Units.val_mul]
    rfl
  contMDiff_invFun := by
    have hq : ContMDiff 𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) 𝕜)) _ ∞
        (fun g : specialLinearMatrixSubgroup (Fin n) 𝕜 ↦
          (TauCeti.iwasawaDiffeomorph 𝕜 n).symm g.1) :=
      (TauCeti.iwasawaDiffeomorph 𝕜 n).symm.contMDiff.comp
        (matrixEmbeddedLieData (specialLinearMatrixSubgroup (Fin n) 𝕜)).contMDiff_subtypeVal
    refine ContMDiff.prodMk ?_ (ContMDiff.prodMk ?_ (contMDiff_snd.comp (contMDiff_snd.comp hq)))
    · rw [contMDiff_iff_contMDiff_coe_matrix]
      exact Units.contMDiff_val.comp
        ((TauCeti.Lie.matrixUnitaryEmbeddedLieSubgroupData (n := Fin n)
          (𝕜 := 𝕜)).contMDiff_subtypeVal.comp (contMDiff_fst.comp hq))
    · rw [contMDiff_iff_contMDiff_coe_matrix]
      exact Units.contMDiff_val.comp
        ((TauCeti.Lie.posDiagonalEmbeddedLieSubgroupData (n := Fin n)).contMDiff_subtypeVal.comp
          (contMDiff_fst.comp (contMDiff_snd.comp hq)))

/-- The smooth `SL` Iwasawa diffeomorphism multiplies its three factors. -/
@[simp, grind =] theorem coe_slIwasawaDiffeomorph_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (p : TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
      TauCeti.upperUnitriangularGroup (Fin n) 𝕜) :
    (slIwasawaDiffeomorph n 𝕜 p : GL (Fin n) 𝕜) =
      p.1.1 * GeneralLinearGroup.map (algebraMap ℝ 𝕜) p.2.1.1 * p.2.2.1 :=
  (rfl)

/-- First (`SU(n)`/`SO(n)`) component of `(slIwasawaDiffeomorph n 𝕜).symm g`. -/
@[simp] theorem coe_slIwasawaDiffeomorph_symm_apply_fst (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    (((slIwasawaDiffeomorph n 𝕜).symm g).1 : GL (Fin n) 𝕜) =
      ((TauCeti.iwasawaDiffeomorph 𝕜 n).symm g.1).1.1 :=
  (rfl)

/-- Second (`A_SL`) component of `(slIwasawaDiffeomorph n 𝕜).symm g`. -/
@[simp] theorem coe_slIwasawaDiffeomorph_symm_apply_snd_fst (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    (((slIwasawaDiffeomorph n 𝕜).symm g).2.1 : GL (Fin n) ℝ) =
      ((TauCeti.iwasawaDiffeomorph 𝕜 n).symm g.1).2.1.1 :=
  (rfl)

/-- Third (`N_n`) component of `(slIwasawaDiffeomorph n 𝕜).symm g`. -/
@[simp] theorem slIwasawaDiffeomorph_symm_apply_snd_snd (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    ((slIwasawaDiffeomorph n 𝕜).symm g).2.2 =
      ((TauCeti.iwasawaDiffeomorph 𝕜 n).symm g.1).2.2 :=
  (rfl)

/-- **Existence and uniqueness of the `SL` Iwasawa decomposition** over `[RCLike 𝕜]`. -/
theorem existsUnique_slIwasawa {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (g : specialLinearMatrixSubgroup (Fin n) 𝕜) :
    ∃! p : TauCeti.GLSpecialUnitary (Fin n) 𝕜 × slPosDiagonalSubgroup n ×
        TauCeti.upperUnitriangularGroup (Fin n) 𝕜,
      p.1.1 * GeneralLinearGroup.map (algebraMap ℝ 𝕜) p.2.1.1 * p.2.2.1 = g.1 := by
  refine ⟨(slIwasawaDiffeomorph n 𝕜).symm g, ?_, fun q hq ↦ ?_⟩
  · exact congrArg Subtype.val ((slIwasawaDiffeomorph n 𝕜).apply_symm_apply g)
  · apply (slIwasawaDiffeomorph n 𝕜).toEquiv.injective
    apply Subtype.ext
    rw [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply, coe_slIwasawaDiffeomorph_apply]
    exact hq

namespace GeneralLinearGroup

open PaperLib.Matrix.GeneralLinearGroup

private lemma det_eq_one_of_rightIwasawa_mem_specialLinear {n : ℕ}
    {u a k : GL (Fin n) ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ)
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ))
    (hg : u * a * k ∈ specialLinearMatrixSubgroup (Fin n) ℝ) :
    a ∈ slPosDiagonalSubgroup n ∧ k ∈ TauCeti.GLSpecialUnitary (Fin n) ℝ := by
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha
  have hdet_u : (u : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
    mem_specialLinearMatrixSubgroup_iff.mp (upperUnitriangularGroup_le_specialLinear n ℝ hu)
  have hdet_a : (a : Matrix (Fin n) (Fin n) ℝ).det = ∏ i, d i := by
    rw [had, det_diagonal]
  have hk_norm : |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
    simpa only [Real.norm_eq_abs] using CStarRing.norm_of_mem_unitary
      (Matrix.det_of_mem_unitary (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk))
  have hdet_g : (∏ i, d i) * (k : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have hg' := mem_specialLinearMatrixSubgroup_iff.mp hg
    simpa only [Units.val_mul, det_mul, hdet_u, one_mul, hdet_a] using hg'
  have hprod_pos : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd i
  have habs := congrArg abs hdet_g
  rw [abs_mul, abs_of_pos hprod_pos, hk_norm, mul_one, abs_one] at habs
  have hdet_k : (k : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    simpa only [habs, one_mul] using hdet_g
  refine ⟨mem_slPosDiagonalSubgroup_iff.mpr ⟨ha, hdet_a.trans habs⟩, ?_⟩
  rw [TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det, Subgroup.mem_inf, MonoidHom.mem_ker,
    Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one]
  exact ⟨hk, hdet_k⟩

/-- **Smooth right-orthogonal `SL` Iwasawa diffeomorphism**: multiplication `U_n × A_SL × SO(n)`
restricts to a real smooth diffeomorphism onto `specialLinearMatrixSubgroup (Fin n) ℝ`. -/
noncomputable def slRightIwasawaDiffeomorph (n : ℕ) :
    Diffeomorph
      (𝓘(ℝ, matrixLieModel (TauCeti.upperUnitriangularGroup (Fin n) ℝ)).prod
        (𝓘(ℝ, matrixLieModel (slPosDiagonalSubgroup n)).prod
          𝓘(ℝ, matrixLieModel (TauCeti.GLSpecialUnitary (Fin n) ℝ))))
      𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) ℝ))
      (TauCeti.upperUnitriangularGroup (Fin n) ℝ × slPosDiagonalSubgroup n ×
        TauCeti.GLSpecialUnitary (Fin n) ℝ)
      (specialLinearMatrixSubgroup (Fin n) ℝ) ∞ where
  toFun p :=
    ⟨p.1.1 * p.2.1.1 * p.2.2.1,
      mul_mem (mul_mem (upperUnitriangularGroup_le_specialLinear n ℝ p.1.2)
          (mem_slPosDiagonalSubgroup_iff.mp p.2.1.2 |> fun h ↦
            mem_specialLinearMatrixSubgroup_iff.mpr h.2))
        (mem_specialLinear_of_mem_glSpecialUnitary p.2.2.2)⟩
  invFun g :=
    let q := (rightIwasawaDiffeomorph n).symm g.1
    have hq : q.1.1 * q.2.1.1 * q.2.2.1 ∈ specialLinearMatrixSubgroup (Fin n) ℝ := by
      rw [rightIwasawaDiffeomorph_symm_mul]
      exact g.2
    have hdet := det_eq_one_of_rightIwasawa_mem_specialLinear q.1.2 q.2.1.2 q.2.2.2 hq
    (q.1, ⟨q.2.1.1, hdet.1⟩, ⟨q.2.2.1, hdet.2⟩)
  left_inv p := by
    have h := (rightIwasawaDiffeomorph n).symm_apply_apply
      (p.1, ⟨p.2.1.1, (mem_slPosDiagonalSubgroup_iff.mp p.2.1.2).1⟩,
        ⟨p.2.2.1, TauCeti.GLSpecialUnitary.le_unitarySubgroup p.2.2.2⟩)
    rw [rightIwasawaDiffeomorph_apply] at h
    exact Prod.ext (congrArg (fun x ↦ x.1) h)
      (Prod.ext (Subtype.ext (congrArg (fun x ↦ x.2.1.1) h))
        (Subtype.ext (congrArg (fun x ↦ x.2.2.1) h)))
  right_inv g := Subtype.ext (rightIwasawaDiffeomorph_symm_mul g.1)
  contMDiff_toFun := by
    rw [contMDiff_iff_contMDiff_coe_matrix]
    let Idom := 𝓘(ℝ, matrixLieModel (TauCeti.upperUnitriangularGroup (Fin n) ℝ)).prod
      (𝓘(ℝ, matrixLieModel (slPosDiagonalSubgroup n)).prod
        𝓘(ℝ, matrixLieModel (TauCeti.GLSpecialUnitary (Fin n) ℝ)))
    have hu : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
        (fun p : TauCeti.upperUnitriangularGroup (Fin n) ℝ × slPosDiagonalSubgroup n ×
            TauCeti.GLSpecialUnitary (Fin n) ℝ ↦
          (p.1.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      Units.contMDiff_val.comp
        ((TauCeti.Lie.upperUnitriangularEmbeddedLieSubgroupData (n := Fin n)
          (𝕜 := ℝ)).contMDiff_subtypeVal.comp contMDiff_fst)
    have ha : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
        (fun p : TauCeti.upperUnitriangularGroup (Fin n) ℝ × slPosDiagonalSubgroup n ×
            TauCeti.GLSpecialUnitary (Fin n) ℝ ↦
          (p.2.1.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (contMDiff_coe_matrixLieGroup (slPosDiagonalSubgroup n)).comp
        (contMDiff_fst.comp contMDiff_snd)
    have hk : ContMDiff Idom 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
        (fun p : TauCeti.upperUnitriangularGroup (Fin n) ℝ × slPosDiagonalSubgroup n ×
            TauCeti.GLSpecialUnitary (Fin n) ℝ ↦
          (p.2.2.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (contMDiff_coe_matrixLieGroup (TauCeti.GLSpecialUnitary (Fin n) ℝ)).comp
        (contMDiff_snd.comp contMDiff_snd)
    refine (contDiff_mul.comp_contMDiff
      ((contDiff_mul.comp_contMDiff (hu.prodMk_space ha)).prodMk_space hk)).congr fun p ↦ ?_
    change ((p.1.1 * p.2.1.1 * p.2.2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
    rw [Units.val_mul, Units.val_mul]
    rfl
  contMDiff_invFun := by
    have hq : ContMDiff 𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) ℝ)) _ ∞
        (fun g : specialLinearMatrixSubgroup (Fin n) ℝ ↦
          (rightIwasawaDiffeomorph n).symm g.1) :=
      (rightIwasawaDiffeomorph n).symm.contMDiff.comp
        (matrixEmbeddedLieData (specialLinearMatrixSubgroup (Fin n) ℝ)).contMDiff_subtypeVal
    refine ContMDiff.prodMk (contMDiff_fst.comp hq) (ContMDiff.prodMk ?_ ?_)
    · rw [contMDiff_iff_contMDiff_coe_matrix]
      exact Units.contMDiff_val.comp
        ((TauCeti.Lie.posDiagonalEmbeddedLieSubgroupData (n := Fin n)).contMDiff_subtypeVal.comp
          (contMDiff_fst.comp (contMDiff_snd.comp hq)))
    · rw [contMDiff_iff_contMDiff_coe_matrix]
      exact Units.contMDiff_val.comp
        ((TauCeti.Lie.matrixUnitaryEmbeddedLieSubgroupData (n := Fin n)
          (𝕜 := ℝ)).contMDiff_subtypeVal.comp (contMDiff_snd.comp (contMDiff_snd.comp hq)))

/-- The smooth right-orthogonal `SL` Iwasawa diffeomorphism multiplies its three factors. -/
@[simp, grind =] theorem coe_slRightIwasawaDiffeomorph_apply (n : ℕ)
    (p : TauCeti.upperUnitriangularGroup (Fin n) ℝ × slPosDiagonalSubgroup n ×
      TauCeti.GLSpecialUnitary (Fin n) ℝ) :
    (slRightIwasawaDiffeomorph n p : GL (Fin n) ℝ) = p.1.1 * p.2.1.1 * p.2.2.1 :=
  (rfl)

/-- For every `g ∈ SL(n, ℝ)`, the product of the right-orthogonal Iwasawa diagonal entries is
`1`. -/
theorem slRightIwasawa_prod_rightIwasawaDiag_eq_one {n : ℕ}
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    ∏ i : Fin n, rightIwasawaDiag g.1 i = 1 := by
  let q := (rightIwasawaDiffeomorph n).symm g.1
  have hdet := det_eq_one_of_rightIwasawa_mem_specialLinear q.1.2 q.2.1.2 q.2.2.2
    (by rw [rightIwasawaDiffeomorph_symm_mul]; exact g.2)
  have hda : (q.2.1.1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ rightIwasawaDiag g.1 i) := by
    rw [TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup q.2.1.2]
    congr 1
    ext i
    exact (rightIwasawaDiag_def g.1 i).symm
  simpa only [hda, det_diagonal] using (mem_slPosDiagonalSubgroup_iff.mp hdet.1).2

/-- Concrete `n = 2` witness in `SL(2, ℝ)`: the non-diagonal matrix `[[1/2, -2], [1/2, 0]]` has
right-orthogonal Iwasawa diagonal entries `2` and `1/2` with product `1`. -/
theorem slRightIwasawa_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), -2], ![1 / 2, 0]]
    ∃ g : specialLinearMatrixSubgroup (Fin 2) ℝ,
      (g.1 : Matrix (Fin 2) (Fin 2) ℝ) = M ∧
        ¬ M.IsDiag ∧
        rightIwasawaDiag g.1 0 = 2 ∧
        rightIwasawaDiag g.1 1 = 1 / 2 ∧
        ∏ i : Fin 2, rightIwasawaDiag g.1 i = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), -2], ![1 / 2, 0]]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  let gGL : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero M (by norm_num [hM_det])
  have hgSL : gGL ∈ specialLinearMatrixSubgroup (Fin 2) ℝ :=
    mem_specialLinearMatrixSubgroup_iff.mpr hM_det
  let uMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hu_tri : uMat.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [uMat]
    · fin_cases i <;> rfl
  let u : GL (Fin 2) ℝ := hu_tri.toGL
  let a : GL (Fin 2) ℝ := TauCeti.diagGL fun i : Fin 2 ↦
    Units.mk0 (if i = 0 then (2 : ℝ) else 1 / 2) (by split_ifs <;> norm_num)
  let kMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let k : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero kMat (by
    rw [Matrix.det_fin_two]; norm_num [kMat])
  have hu_mem : u ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℝ :=
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hu_tri
  have ha_mem : a ∈ TauCeti.posDiagonalSubgroup (Fin 2) ℝ := by
    refine TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hk_mem : k ∈ unitarySubgroup (GL (Fin 2) ℝ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k, kMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : u * a * k = gGL := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gGL, M, u, uMat, a, k, kMat, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_two]
  refine ⟨⟨gGL, hgSL⟩, rfl, ?_, ?_, ?_, slRightIwasawa_prod_rightIwasawaDiag_eq_one ⟨gGL, hgSL⟩⟩
  · intro hd
    have h10 : M 1 0 = 0 := hd (by decide)
    norm_num [M] at h10
  · rw [rightIwasawaDiag_eq_of_mul_mul hu_mem ha_mem hk_mem hmul 0]; simp [a]
  · rw [rightIwasawaDiag_eq_of_mul_mul hu_mem ha_mem hk_mem hmul 1]; simp [a]

end GeneralLinearGroup
end SpecialLinearIwasawa

/-! ### 3. Hermitian square roots, polar `K · P`, and Cartan `K A⁺ K` -/

section HermitianSqrt

namespace PosDef

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma unitary_mul_diagonal_mul_star_mul_𝕜 {U : Matrix ι ι 𝕜}
    (hU : star U * U = 1) (f g : ι → 𝕜) :
    (U * diagonal f * star U) * (U * diagonal g * star U) =
      U * diagonal (fun i ↦ f i * g i) * star U := by
  calc
    (U * diagonal f * star U) * (U * diagonal g * star U)
        = U * (diagonal f * ((star U * U) * diagonal g)) * star U := by noncomm_ring
    _ = U * diagonal (fun i ↦ f i * g i) * star U := by
        rw [hU, Matrix.one_mul, diagonal_mul_diagonal]

/-- Invertible Hermitian positive-definite square root `Y^{1/2} ∈ GL ι 𝕜` of a positive-definite
matrix `Y` over `ℝ` or `ℂ`, constructed via the spectral theorem. -/
noncomputable def hermitianSqrtGL {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) : GL ι 𝕜 :=
  let U : Matrix ι ι 𝕜 := (IsHermitian.eigenvectorUnitary hY.1 : Matrix ι ι 𝕜)
  let d : ι → 𝕜 := fun i ↦ ((Real.sqrt (IsHermitian.eigenvalues hY.1 i) : ℝ) : 𝕜)
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self (IsHermitian.eigenvectorUnitary hY.1)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self (IsHermitian.eigenvectorUnitary hY.1)
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hY.eigenvalues_pos i)).ne'
  ⟨U * diagonal d * star U, U * diagonal (fun i ↦ (d i)⁻¹) * star U, by
    rw [unitary_mul_diagonal_mul_star_mul_𝕜 hU_star]
    have hdiag : diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij; · simp [mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul], by
    rw [unitary_mul_diagonal_mul_star_mul_𝕜 hU_star]
    have hdiag : diagonal (fun i ↦ (d i)⁻¹ * d i) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij; · simp [inv_mul_cancel₀ (hd_ne i)]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul]⟩

/-- Spectral formula for the underlying matrix of `Matrix.PosDef.hermitianSqrtGL`. -/
theorem hermitianSqrtGL_def {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜) =
      (IsHermitian.eigenvectorUnitary hY.1 : Matrix ι ι 𝕜) *
        diagonal (fun i ↦ ((Real.sqrt (IsHermitian.eigenvalues hY.1 i) : ℝ) : 𝕜)) *
        star (IsHermitian.eigenvectorUnitary hY.1 : Matrix ι ι 𝕜) :=
  (rfl)

/-- The square root `hY.hermitianSqrtGL` is Hermitian. -/
theorem isHermitian_hermitianSqrtGL {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜).IsHermitian := by
  rw [IsHermitian, hermitianSqrtGL_def, ← star_eq_conjTranspose, star_mul, star_mul, star_star,
    Matrix.mul_assoc]
  congr 2
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- The square root `hY.hermitianSqrtGL` is positive definite. -/
theorem posDef_hermitianSqrtGL {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜).PosDef := by
  rw [hermitianSqrtGL_def]
  exact (Unitary.isUnit_coe
    (U := IsHermitian.eigenvectorUnitary hY.1)).posDef_star_right_conjugate_iff.mpr
    (PosDef.diagonal fun i ↦ RCLike.ofReal_pos.mpr (Real.sqrt_pos.mpr (hY.eigenvalues_pos i)))

/-- The positive-definite square root `hY.hermitianSqrtGL` satisfies `R * R = Y`. -/
@[simp] theorem hermitianSqrtGL_mul_self {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜) * (hY.hermitianSqrtGL : Matrix ι ι 𝕜) = Y := by
  have hU_star : star (IsHermitian.eigenvectorUnitary hY.1 : Matrix ι ι 𝕜) *
      (IsHermitian.eigenvectorUnitary hY.1 : Matrix ι ι 𝕜) = 1 :=
    Unitary.coe_star_mul_self (IsHermitian.eigenvectorUnitary hY.1)
  rw [hermitianSqrtGL_def, unitary_mul_diagonal_mul_star_mul_𝕜 hU_star]
  have hd_sq :
      diagonal (fun i ↦ ((Real.sqrt (IsHermitian.eigenvalues hY.1 i) : ℝ) : 𝕜) *
          ((Real.sqrt (IsHermitian.eigenvalues hY.1 i) : ℝ) : 𝕜)) =
        diagonal (RCLike.ofReal ∘ IsHermitian.eigenvalues hY.1) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_apply_eq, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (hY.eigenvalues_pos i).le]
      rfl
    · simp [hij]
  rw [hd_sq]
  exact (IsHermitian.spectral_theorem hY.1).symm

/-- The positive-definite square root `hY.hermitianSqrtGL` satisfies `R * Rᴴ = Y`. -/
@[simp] theorem hermitianSqrtGL_mul_conjTranspose {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜) * (hY.hermitianSqrtGL : Matrix ι ι 𝕜)ᴴ = Y := by
  rw [hY.isHermitian_hermitianSqrtGL.eq, hY.hermitianSqrtGL_mul_self]

/-- Over `ℝ`, `Matrix.PosDef.hermitianSqrtGL` agrees with `Matrix.PosDef.sqrtGL`. -/
theorem hermitianSqrtGL_eq_sqrtGL {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    hY.hermitianSqrtGL = hY.sqrtGL := by
  apply Units.ext
  rw [hermitianSqrtGL_def, sqrtGL_def]
  rfl

end PosDef

end HermitianSqrt

section PolarDiffeomorph

open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PosDef

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Under the `ℓ²` operator norm, `hY.hermitianSqrtGL` agrees with `CFC.sqrt Y`. -/
theorem hermitianSqrtGL_eq_cfc_sqrt {Y : Matrix ι ι 𝕜} (hY : Y.PosDef) :
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜) = CFC.sqrt Y := by
  have hnn : (0 : Matrix ι ι 𝕜) ≤ (hY.hermitianSqrtGL : Matrix ι ι 𝕜) :=
    hY.posDef_hermitianSqrtGL.posSemidef.nonneg
  calc
    (hY.hermitianSqrtGL : Matrix ι ι 𝕜)
        = CFC.sqrt ((hY.hermitianSqrtGL : Matrix ι ι 𝕜) *
            (hY.hermitianSqrtGL : Matrix ι ι 𝕜)) :=
          (CFC.sqrt_mul_self (hY.hermitianSqrtGL : Matrix ι ι 𝕜) hnn).symm
    _ = CFC.sqrt Y := by rw [hY.hermitianSqrtGL_mul_self]

/-- **Uniqueness of the positive semidefinite square root**: if `R.PosSemidef` and `R * R = Y`
with `Y.PosDef`, then `R = hY.hermitianSqrtGL`. -/
theorem eq_hermitianSqrtGL_of_posSemidef_mul_self {R Y : Matrix ι ι 𝕜} (hY : Y.PosDef)
    (hR : R.PosSemidef) (hsq : R * R = Y) :
    R = (hY.hermitianSqrtGL : Matrix ι ι 𝕜) := by
  rw [hY.hermitianSqrtGL_eq_cfc_sqrt, ← hsq, CFC.sqrt_mul_self R hR.nonneg]

/-- Uniqueness of the positive-definite square root `R * R = Y`. -/
theorem eq_hermitianSqrtGL_of_posDef_mul_self {R Y : Matrix ι ι 𝕜} (hY : Y.PosDef)
    (hR : R.PosDef) (hsq : R * R = Y) :
    R = (hY.hermitianSqrtGL : Matrix ι ι 𝕜) :=
  hY.eq_hermitianSqrtGL_of_posSemidef_mul_self hR.posSemidef hsq

end PosDef

/-- **Smooth polar `K · P` diffeomorphism**: `(U, P) ↦ U * P` is a global real smooth
diffeomorphism `U(n, 𝕜) × PosDef(n, 𝕜) ≃ₘ^∞ GL(n, 𝕜)`. -/
noncomputable def polarDiffeomorph (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    (unitaryGroup n 𝕜 × posDefOpens n 𝕜) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n 𝕜)).prod 𝓘(ℝ, selfAdjoint (Matrix n n 𝕜)),
      𝓘(ℝ, Matrix n n 𝕜)⟯ GL n 𝕜 :=
  ((Diffeomorph.refl (Unitary.model (Matrix n n 𝕜)) (unitaryGroup n 𝕜) ∞).prodCongr
      (hermitianExpDiffeomorph n 𝕜 ∞).symm).trans
    (GeneralLinearGroup.cartanDiffeomorph n 𝕜)

/-- The smooth polar diffeomorphism multiplies its unitary and positive-definite factors. -/
@[simp, grind =] theorem coe_polarDiffeomorph_apply
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (p : unitaryGroup n 𝕜 × posDefOpens n 𝕜) :
    (polarDiffeomorph n 𝕜 p : Matrix n n 𝕜) =
      (p.1 : Matrix n n 𝕜) * (p.2.1 : Matrix n n 𝕜) := by
  rw [polarDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_prodCongr,
    Prod.map_apply, Diffeomorph.coe_refl, id_eq, GeneralLinearGroup.val_cartanDiffeomorph_apply,
    coe_hermitianExpDiffeomorph_symm_apply,
    ((Matrix.mem_posDefOpens p.2.1).mp p.2.2).exp_cfc_log]

/-- The unitary factor of `(polarDiffeomorph n 𝕜).symm g` is `g.polarUnitary`. -/
@[simp] theorem polarDiffeomorph_symm_apply_fst
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (g : GL n 𝕜) :
    ((polarDiffeomorph n 𝕜).symm g).1 = g.polarUnitary := by
  rw [polarDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.prodCongr_symm, Diffeomorph.coe_prodCongr, Prod.map_apply, Diffeomorph.symm_refl,
    Diffeomorph.coe_refl, id_eq, GeneralLinearGroup.cartanDiffeomorph_symm_apply_fst]

/-- The positive-definite factor of `(polarDiffeomorph n 𝕜).symm g` is `√(gᴴ g)`. -/
@[simp] theorem coe_polarDiffeomorph_symm_apply_snd
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (g : GL n 𝕜) :
    (((polarDiffeomorph n 𝕜).symm g).2.1 : Matrix n n 𝕜) =
      CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜)) := by
  have hsymm :
      ((hermitianExpDiffeomorph n 𝕜 ∞).symm).symm = hermitianExpDiffeomorph n 𝕜 ∞ :=
    Diffeomorph.ext fun _ ↦ rfl
  rw [polarDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.prodCongr_symm, Diffeomorph.coe_prodCongr, Prod.map_apply, hsymm,
    coe_hermitianExpDiffeomorph_apply, GeneralLinearGroup.coe_cartanDiffeomorph_symm_apply_snd]
  have hpos : (CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜))).PosDef := by
    simpa only [Units.coe_star, star_star] using GeneralLinearGroup.posDef_sqrt_mul_star (star g)
  exact hpos.exp_cfc_log

/-- The positive-definite factor of `(polarDiffeomorph n 𝕜).symm g` agrees with
`PosDef.hermitianSqrtGL` applied to `gᴴ g`. -/
theorem coe_polarDiffeomorph_symm_apply_snd_eq_hermitianSqrtGL
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (g : GL n 𝕜) :
    have hY : (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜)).PosDef := by
      simpa only [Matrix.mul_one] using
        (Units.isUnit g).posDef_star_left_conjugate_iff.mpr Matrix.PosDef.one
    (((polarDiffeomorph n 𝕜).symm g).2.1 : Matrix n n 𝕜) =
      (hY.hermitianSqrtGL : Matrix n n 𝕜) := by
  intro hY
  rw [coe_polarDiffeomorph_symm_apply_snd, hY.hermitianSqrtGL_eq_cfc_sqrt]

/-- **Existence and uniqueness of the `K · P` polar factorization** on `GL n 𝕜`. -/
theorem existsUnique_unitary_mul_posDef
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (g : GL n 𝕜) :
    ∃! p : unitaryGroup n 𝕜 × posDefOpens n 𝕜,
      (p.1 : Matrix n n 𝕜) * (p.2.1 : Matrix n n 𝕜) = g := by
  refine ⟨(polarDiffeomorph n 𝕜).symm g, ?_, fun q hq ↦ ?_⟩
  · dsimp only
    rw [← coe_polarDiffeomorph_apply, Diffeomorph.apply_symm_apply]
  · apply (polarDiffeomorph n 𝕜).toEquiv.injective
    apply Units.ext
    rw [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply, coe_polarDiffeomorph_apply, hq]

namespace SpecialLinearGroup

/-- The real subspace of trace-zero Hermitian matrices `𝔭₀ ⊆ selfAdjoint (Matrix n n 𝕜)`. -/
def slHermitianSubmodule (n 𝕜 : Type*) [Fintype n] [RCLike 𝕜] :
    Submodule ℝ (selfAdjoint (Matrix n n 𝕜)) where
  carrier := {X | (X : Matrix n n 𝕜).trace = 0}
  add_mem' {a b} ha hb := by
    change ((a : Matrix n n 𝕜) + (b : Matrix n n 𝕜)).trace = 0
    have ha' : (a : Matrix n n 𝕜).trace = 0 := ha
    have hb' : (b : Matrix n n 𝕜).trace = 0 := hb
    rw [Matrix.trace_add, ha', hb', add_zero]
  zero_mem' := by simp
  smul_mem' r {X} hX := by
    change (r • (X : Matrix n n 𝕜)).trace = 0
    have hX' : (X : Matrix n n 𝕜).trace = 0 := hX
    rw [Matrix.trace_smul, hX', smul_zero]

/-- Membership in `slHermitianSubmodule n 𝕜` is vanishing of the matrix trace. -/
@[simp, grind =] theorem mem_slHermitianSubmodule_iff
    {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (X : selfAdjoint (Matrix n n 𝕜)) :
    X ∈ slHermitianSubmodule n 𝕜 ↔ (X : Matrix n n 𝕜).trace = 0 :=
  (Iff.rfl)

/-- The positive-definite matrices of determinant `1` inside `posDefOpens n 𝕜`. -/
def slPosDefSet (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    Set (posDefOpens n 𝕜) :=
  {P | (P.1 : Matrix n n 𝕜).det = 1}

/-- Membership in `slPosDefSet n 𝕜`. -/
@[simp, grind =] theorem mem_slPosDefSet_iff
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (P : posDefOpens n 𝕜) :
    P ∈ slPosDefSet n 𝕜 ↔ (P.1 : Matrix n n 𝕜).det = 1 :=
  (Iff.rfl)

/-- Exponential homeomorphism between trace-zero Hermitian matrices and determinant-one
positive-definite matrices. -/
noncomputable def slHermitianExpHomeomorph (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    slHermitianSubmodule n 𝕜 ≃ₜ slPosDefSet n 𝕜 where
  toFun X :=
    ⟨hermitianExpDiffeomorph n 𝕜 ∞ X.1, by
      rw [mem_slPosDefSet_iff, coe_hermitianExpDiffeomorph_apply]
      exact (isHermitian_iff_isSelfAdjoint.mpr X.1.prop).det_exp_eq_one_iff.mpr X.2⟩
  invFun P :=
    ⟨(hermitianExpDiffeomorph n 𝕜 ∞).symm P.1, by
      rw [mem_slHermitianSubmodule_iff]
      set X := (hermitianExpDiffeomorph n 𝕜 ∞).symm P.1
      refine (isHermitian_iff_isSelfAdjoint.mpr X.prop).det_exp_eq_one_iff.mp ?_
      have hexp := congrArg (fun q : posDefOpens n 𝕜 ↦ (q.1 : Matrix n n 𝕜))
        ((hermitianExpDiffeomorph n 𝕜 ∞).apply_symm_apply P.1)
      rw [coe_hermitianExpDiffeomorph_apply] at hexp
      exact hexp.symm ▸ P.2⟩
  left_inv X := Subtype.ext ((hermitianExpDiffeomorph n 𝕜 ∞).symm_apply_apply X.1)
  right_inv P := Subtype.ext ((hermitianExpDiffeomorph n 𝕜 ∞).apply_symm_apply P.1)
  continuous_toFun :=
    ((hermitianExpDiffeomorph n 𝕜 ∞).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((hermitianExpDiffeomorph n 𝕜 ∞).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- **Polar homeomorphism of `SL(n, 𝕜)`**: `SU(n) × slPosDefSet n 𝕜 ≃ₜ SL(n, 𝕜)`. -/
noncomputable def polarHomeomorph (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    specialUnitaryGroup n 𝕜 × slPosDefSet n 𝕜 ≃ₜ SpecialLinearGroup n 𝕜 :=
  let eP : slPosDefSet n 𝕜 ≃ₜ
      {X : selfAdjoint (Matrix n n 𝕜) // (X : Matrix n n 𝕜).trace = 0} :=
    { toFun := fun P ↦
        ⟨((slHermitianExpHomeomorph n 𝕜).symm P).1,
          ((slHermitianExpHomeomorph n 𝕜).symm P).2⟩
      invFun := fun X ↦ (slHermitianExpHomeomorph n 𝕜) ⟨X.1, X.2⟩
      left_inv := fun P ↦ (slHermitianExpHomeomorph n 𝕜).apply_symm_apply P
      right_inv := fun X ↦ Subtype.ext
        (congrArg Subtype.val ((slHermitianExpHomeomorph n 𝕜).symm_apply_apply ⟨X.1, X.2⟩))
      continuous_toFun :=
        (continuous_subtype_val.comp (slHermitianExpHomeomorph n 𝕜).symm.continuous).subtype_mk _
      continuous_invFun :=
        (slHermitianExpHomeomorph n 𝕜).continuous.comp (continuous_subtype_val.subtype_mk _) }
  ((Homeomorph.refl (specialUnitaryGroup n 𝕜)).prodCongr eP).trans (cartanHomeomorph n 𝕜)

/-- The `SL(n, 𝕜)` polar homeomorphism multiplies its unitary and positive-definite factors. -/
@[simp, grind =] theorem val_polarHomeomorph_apply
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (p : specialUnitaryGroup n 𝕜 × slPosDefSet n 𝕜) :
    (polarHomeomorph n 𝕜 p : Matrix n n 𝕜) =
      (p.1 : Matrix n n 𝕜) * (p.2.1.1 : Matrix n n 𝕜) := by
  rw [polarHomeomorph, Homeomorph.trans_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
    val_cartanHomeomorph_apply]
  change (p.1 : Matrix n n 𝕜) *
      NormedSpace.exp (((hermitianExpDiffeomorph n 𝕜 ∞).symm p.2.1 :
        selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) = _
  rw [coe_hermitianExpDiffeomorph_symm_apply,
    ((Matrix.mem_posDefOpens p.2.1.1).mp p.2.1.2).exp_cfc_log]

/-- The special unitary factor of `(polarHomeomorph n 𝕜).symm g` is `(toGL g).polarUnitary`. -/
@[simp] theorem coe_polarHomeomorph_symm_apply_fst
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : SpecialLinearGroup n 𝕜) :
    (((polarHomeomorph n 𝕜).symm g).1 : Matrix n n 𝕜) = (toGL g).polarUnitary := by
  simp [polarHomeomorph]

/-- The positive-definite factor of `(polarHomeomorph n 𝕜).symm g` is `√(gᴴ g)`. -/
@[simp] theorem coe_polarHomeomorph_symm_apply_snd
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : SpecialLinearGroup n 𝕜) :
    ((((polarHomeomorph n 𝕜).symm g).2.1.1 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) =
      CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜)) := by
  change (((hermitianExpDiffeomorph n 𝕜 ∞ ((cartanHomeomorph n 𝕜).symm g).2.1).1 :
    selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) = _
  rw [coe_hermitianExpDiffeomorph_apply, coe_cartanHomeomorph_symm_apply_snd]
  have hpos : (CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜))).PosDef := by
    simpa only [Units.coe_star, star_star, coe_GL_coe_matrix] using
      GeneralLinearGroup.posDef_sqrt_mul_star (star (toGL g))
  exact hpos.exp_cfc_log

/-- **Existence and uniqueness of the `K · P` polar factorization** on `SL(n, 𝕜)`. -/
theorem existsUnique_specialUnitary_mul_posDef
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : SpecialLinearGroup n 𝕜) :
    ∃! p : specialUnitaryGroup n 𝕜 × slPosDefSet n 𝕜,
      (p.1 : Matrix n n 𝕜) * (p.2.1.1 : Matrix n n 𝕜) = g := by
  refine ⟨(polarHomeomorph n 𝕜).symm g, ?_, fun q hq ↦ ?_⟩
  · simpa only [← val_polarHomeomorph_apply] using
      congrArg Subtype.val ((polarHomeomorph n 𝕜).apply_symm_apply g)
  · apply (polarHomeomorph n 𝕜).toEquiv.injective
    apply Subtype.ext
    rw [Homeomorph.coe_toEquiv, Homeomorph.apply_symm_apply, val_polarHomeomorph_apply, hq]

/-- Restricting `polarDiffeomorph` to `SL(n, 𝕜)` gives a special unitary factor and a
determinant-one positive-definite factor. -/
theorem polarDiffeomorph_symm_mem_sl_of_mem_specialLinear
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : SpecialLinearGroup n 𝕜) :
    (((polarDiffeomorph n 𝕜).symm (toGL g)).1 : Matrix n n 𝕜) ∈ specialUnitaryGroup n 𝕜 ∧
      ((polarDiffeomorph n 𝕜).symm (toGL g)).2 ∈ slPosDefSet n 𝕜 := by
  have hU := GeneralLinearGroup.det_polarUnitary_of_det_eq_one (toGL g)
    (coe_GL_coe_matrix g ▸ g.2)
  have hdet := congrArg Matrix.det
    (congrArg Units.val ((polarDiffeomorph n 𝕜).apply_symm_apply (toGL g)))
  rw [coe_polarDiffeomorph_apply, det_mul, polarDiffeomorph_symm_apply_fst, hU, one_mul,
    coe_GL_coe_matrix, g.2] at hdet
  refine ⟨?_, (mem_slPosDefSet_iff _).mpr hdet⟩
  rw [polarDiffeomorph_symm_apply_fst]
  exact mem_specialUnitaryGroup_iff.mpr ⟨((toGL g).polarUnitary).2, hU⟩

end SpecialLinearGroup
end PolarDiffeomorph

section CartanKAK

/-- **Singular-value Cartan `K A⁺ K` decomposition for `GL(n, 𝕜)`**: every `g : GL (Fin n) 𝕜`
admits a unique positive antitone diagonal matrix `d` such that `g = U * diagonal d * V` for some
`U, V ∈ unitaryGroup (Fin n) 𝕜`. -/
theorem existsUnique_cartan_KAK_gl {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (g : GL (Fin n) 𝕜) :
    ∃! d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧
      ∃ U V : unitaryGroup (Fin n) 𝕜,
        (g : Matrix (Fin n) (Fin n) 𝕜) =
          (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * V :=
  GeneralLinearGroup.existsUnique_pos_antitone_and_eq_unitary_mul_diagonal_mul_unitary g

/-- Existence form of the Cartan `K A⁺ K` decomposition for `GL(n, 𝕜)`. -/
theorem exists_cartan_KAK_gl {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (g : GL (Fin n) 𝕜) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧
      ∃ U V : unitaryGroup (Fin n) 𝕜,
        (g : Matrix (Fin n) (Fin n) 𝕜) =
          (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * V :=
  (existsUnique_cartan_KAK_gl g).exists

/-- **Singular-value Cartan `K A⁺ K` decomposition for `SL(n, 𝕜)`**: every `g : SL(n, 𝕜)`
admits a unique positive antitone product-one diagonal `d` such that `g = U * diagonal d * V` for
some `U, V ∈ specialUnitaryGroup (Fin n) 𝕜`. -/
theorem existsUnique_cartan_KAK_sl {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (g : SpecialLinearGroup (Fin n) 𝕜) :
    ∃! d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧ ∏ i, d i = 1 ∧
      ∃ U V : specialUnitaryGroup (Fin n) 𝕜,
        (g : Matrix (Fin n) (Fin n) 𝕜) =
          (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * V :=
  SpecialLinearGroup.existsUnique_pos_antitone_and_eq_specialUnitary_mul_diagonal_mul_specialUnitary
    g

/-- Existence form of the Cartan `K A⁺ K` decomposition for `SL(n, 𝕜)`. -/
theorem exists_cartan_KAK_sl {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (g : SpecialLinearGroup (Fin n) 𝕜) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧ ∏ i, d i = 1 ∧
      ∃ U V : specialUnitaryGroup (Fin n) 𝕜,
        (g : Matrix (Fin n) (Fin n) 𝕜) =
          (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * V :=
  (existsUnique_cartan_KAK_sl g).exists

/-- Concrete `n = 2` witness for `SL(2, ℝ)` Cartan `K A⁺ K`: the non-diagonal matrix
`[[6/5, -2/5], [8/5, 3/10]]` has unique positive antitone diagonal factor `![2, 1/2]`. -/
theorem cartan_KAK_sl_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(6 / 5 : ℝ), -(2 / 5)], ![8 / 5, 3 / 10]]
    let g : SpecialLinearGroup (Fin 2) ℝ := ⟨M, by rw [Matrix.det_fin_two]; norm_num [M]⟩
    ∃ U V : specialUnitaryGroup (Fin 2) ℝ,
      ¬ M.IsDiag ∧
        (g : Matrix (Fin 2) (Fin 2) ℝ) =
          (U : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![(2 : ℝ), 1 / 2] *
            (V : Matrix (Fin 2) (Fin 2) ℝ) ∧
        ∀ d' : Fin 2 → ℝ, (∀ i, 0 < d' i) → Antitone d' → ∏ i, d' i = 1 →
          (∃ U' V' : specialUnitaryGroup (Fin 2) ℝ,
            (g : Matrix (Fin 2) (Fin 2) ℝ) =
              (U' : Matrix (Fin 2) (Fin 2) ℝ) * diagonal d' *
                (V' : Matrix (Fin 2) (Fin 2) ℝ)) →
          d' = ![2, 1 / 2] := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(6 / 5 : ℝ), -(2 / 5)], ![8 / 5, 3 / 10]]
  let g : SpecialLinearGroup (Fin 2) ℝ := ⟨M, by rw [Matrix.det_fin_two]; norm_num [M]⟩
  let UMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), -(4 / 5)], ![4 / 5, 3 / 5]]
  have hUMat : UMat ∈ specialUnitaryGroup (Fin 2) ℝ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    refine ⟨?_, by rw [Matrix.det_fin_two]; norm_num [UMat]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UMat, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let U : specialUnitaryGroup (Fin 2) ℝ := ⟨UMat, hUMat⟩
  have hfac : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (U : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![(2 : ℝ), 1 / 2] *
        ((1 : specialUnitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, M, U, UMat, Matrix.vecMul_diagonal] <;> norm_num
  have hd_pos : ∀ i : Fin 2, (0 : ℝ) < ![2, 1 / 2] i := by
    intro i; fin_cases i <;> norm_num
  have hd_anti : Antitone ![2, (1 / 2 : ℝ)] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hd_prod : ∏ i : Fin 2, (![2, (1 / 2 : ℝ)] i) = 1 := by
    rw [Fin.prod_univ_two]; norm_num
  refine ⟨U, 1, ?_, ?_, fun d' hd' hanti' hprod' hex' ↦ ?_⟩
  · intro hd
    have h10 : M 1 0 = 0 := hd (by decide)
    norm_num [M] at h10
  · exact hfac
  · exact (existsUnique_cartan_KAK_sl g).unique ⟨hd', hanti', hprod', hex'⟩
      ⟨hd_pos, hd_anti, hd_prod, ⟨U, 1, hfac⟩⟩

end CartanKAK

end Matrix
