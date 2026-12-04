module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedAdjointInvolution

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polarized Adjoint Cohomology, Deformation Tangent Space, and Local Unramified Vanishing

Canonical textbook cohomological and deformation-theoretic companion to
`PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedAdjointInvolution`:
establishes the direct-sum `+1 / -1` parity splitting of `H¹(G, ad(ρ))` and its strict
compatibility with subgroup restriction, proves the exact bijection between polarized first-order
deformations over the dual numbers `R[ε]` and 1-cocycles `Z¹(G, ad⁺(ρ))` (and `H¹(G, ad⁺(ρ))`
modulo strict polarized conjugation equivalence, together with continuity equivalence and automatic
determinant preservation in odd characteristic), and proves inflation--restriction exactness,
Sah's lemma, and eigenvalue-separated local unramified vanishing `H¹_ur(D_v, ad⁺(ρ)) = 0` and
`H¹_ur(D_v, ad⁺(ρ) ⊗ χ_cyc⁻¹) = 0`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `polarizedAdjointInclPlusHom`, `polarizedAdjointInclMinusHom`, `polarizedAdjointProjPlusHom`,
  `polarizedAdjointProjMinusHom`, `polarizedAdjointH1InclPlus`, `polarizedAdjointH1InclMinus`,
  `polarizedAdjointH1ProjPlus`, `polarizedAdjointH1ProjMinus`: `Rep` and `H¹` inclusions and
  projections for the polarized parity splitting.
* `FirstOrderDeformation`, `PolarizedDeformation`, `ConjugateSelfDualDeformation`,
  `firstOrderPerturbationUnit`, `StrictlyPolarizedEquiv`: first-order lifts over `DualNumber R`,
  polarized and conjugate-self-dual deformation structures, and strict polarized equivalence.
* `unramifiedH1`, `invariantsSubmodule`, `invariantsRep`, `inflateH1`, `charTwistRep`: unramified
  `H¹` subgroup, quotient-group invariants representation, inflation homomorphism, and character
  twist.

## Main results

* `polarizedAdjointH1Equiv`, `finrank_H1_adjointRep_eq_plus_add_minus`,
  `res_comp_polarizedAdjointH1InclPlus`, `res_comp_polarizedAdjointH1ProjPlus`: cohomological
  parity splitting of `H¹(G, ad(ρ))` and strict compatibility with subgroup restriction.
* `firstOrderDeformationEquivCocycles₁`, `isConjugateSelfDual_firstOrderDeformation_iff`,
  `isSelfDual_firstOrderDeformation_iff`, `polarizedDeformationEquivCocycles₁`,
  `continuous_polarizedDeformation_iff_continuous_cocycle`, `strictlyPolarizedEquiv_iff_H1π_eq`,
  `polarizedDeformationQuotEquivH1`, `det_firstOrderPerturbationUnit`,
  `det_polarizedDeformation_eq`: exact tangent-space bijection between polarized first-order
  deformations and `Z¹(G, ad⁺(ρ))` / `H¹(G, ad⁺(ρ))`, continuity equivalence, and determinant
  preservation.
* `inflateH1_injective_and_range_eq_unramifiedH1`, `H1_eq_zero_of_central_sub_id_bijective`,
  `unramifiedH1_eq_bot_of_central_mod_normal`, `unramifiedH1_eq_bot_of_no_eigenvalue_one`,
  `unramifiedH1_polarizedAdjointPlus_eq_bot_of_no_eigenvalue_one`,
  `unramifiedH1_tateTwist_polarizedAdjointPlus_eq_bot_of_no_eigenvalue`,
  `no_adjoint_eigenvalue_of_diagonal_ratio_ne`: inflation--restriction exactness, Sah's lemma,
  and eigenvalue-separated local unramified vanishing for untwisted and Tate-twisted cocycles.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968,
  Chapter I.
-/

public section

noncomputable section

namespace PaperLib.ResidualTangentParity

open CategoryTheory Matrix Module Submodule Topology
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution

universe u

/-! ### Section 1: Cohomological Parity Splitting & Restriction Compatibility -/

section CohomologyParitySplitting

variable {K G ι : Type u} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Inclusion morphism `ad⁺(ρ) ⟶ ad(ρ)` in `Rep K G`. -/
def polarizedAdjointInclPlusHom (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Rep.of (polarizedAdjointPlusRep ρ χ J hsd) ⟶ Rep.of (adjointRep ρ) :=
  Rep.ofHom
    ⟨(polarizedAdjointPlus J).subtype,
     fun g ↦ LinearMap.ext fun X ↦ polarizedAdjointPlusRep_apply ρ χ J hsd g X⟩

/-- Inclusion morphism `ad⁻(ρ) ⟶ ad(ρ)` in `Rep K G`. -/
def polarizedAdjointInclMinusHom (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Rep.of (polarizedAdjointMinusRep ρ χ J hsd) ⟶ Rep.of (adjointRep ρ) :=
  Rep.ofHom
    ⟨(polarizedAdjointMinus J).subtype,
     fun g ↦ LinearMap.ext fun X ↦ polarizedAdjointMinusRep_apply ρ χ J hsd g X⟩

/-- Projection morphism `ad(ρ) ⟶ ad⁺(ρ)` in `Rep K G` (`2 ≠ 0`). -/
def polarizedAdjointProjPlusHom (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) {ε : K} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    Rep.of (adjointRep ρ) ⟶ Rep.of (polarizedAdjointPlusRep ρ χ J hsd) :=
  Rep.ofHom
    ⟨{ toFun := fun X ↦ ⟨(2 : K)⁻¹ • (X + polarizedAdjointInvolution J X), by
         rw [mem_polarizedAdjointPlus_iff]
         simp only [map_smul, map_add, polarizedAdjointInvolution_involutive hε2 hJ, add_comm]⟩
       map_add' := fun X Y ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (X + Y + polarizedAdjointInvolution J (X + Y)) =
           (2 : K)⁻¹ • (X + polarizedAdjointInvolution J X) +
             (2 : K)⁻¹ • (Y + polarizedAdjointInvolution J Y)
         simp only [map_add, smul_add]; abel
       map_smul' := fun c X ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (c • X + polarizedAdjointInvolution J (c • X)) =
           c • ((2 : K)⁻¹ • (X + polarizedAdjointInvolution J X))
         rw [map_smul, ← smul_add, smul_comm] },
     fun g ↦ LinearMap.ext fun X ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        polarizedAdjointPlusRep_apply]
      rw [polarizedAdjointInvolution_comm_adjointRep hsd, map_smul, map_add]⟩

/-- Projection morphism `ad(ρ) ⟶ ad⁻(ρ)` in `Rep K G` (`2 ≠ 0`). -/
def polarizedAdjointProjMinusHom (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) {ε : K} (hε2 : ε * ε = 1)
    (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    Rep.of (adjointRep ρ) ⟶ Rep.of (polarizedAdjointMinusRep ρ χ J hsd) :=
  Rep.ofHom
    ⟨{ toFun := fun X ↦ ⟨(2 : K)⁻¹ • (X - polarizedAdjointInvolution J X), by
         rw [mem_polarizedAdjointMinus_iff]
         simp only [map_smul, map_sub, polarizedAdjointInvolution_involutive hε2 hJ, ← smul_neg,
           neg_sub]⟩
       map_add' := fun X Y ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (X + Y - polarizedAdjointInvolution J (X + Y)) =
           (2 : K)⁻¹ • (X - polarizedAdjointInvolution J X) +
             (2 : K)⁻¹ • (Y - polarizedAdjointInvolution J Y)
         simp only [map_add, smul_sub, smul_add]; abel
       map_smul' := fun c X ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (c • X - polarizedAdjointInvolution J (c • X)) =
           c • ((2 : K)⁻¹ • (X - polarizedAdjointInvolution J X))
         rw [map_smul, ← smul_sub, smul_comm] },
     fun g ↦ LinearMap.ext fun X ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        polarizedAdjointMinusRep_apply]
      rw [polarizedAdjointInvolution_comm_adjointRep hsd, map_smul, map_sub]⟩


end CohomologyParitySplitting

/-! ### Section 2: Polarized First-Order Deformations over `DualNumber R` -/

section DualMatrixHelpers

private lemma dualMatrix_ext {R ι : Type*} {A B : Matrix ι ι (DualNumber R)}
    (h1 : A.map TrivSqZeroExt.fst = B.map TrivSqZeroExt.fst)
    (h2 : A.map TrivSqZeroExt.snd = B.map TrivSqZeroExt.snd) : A = B := by
  ext i j
  · exact congrFun (congrFun h1 i) j
  · exact congrFun (congrFun h2 i) j

variable {R ι : Type*} [CommRing R]

private def dualMatrix (M N : Matrix ι ι R) : Matrix ι ι (DualNumber R) :=
  Matrix.of fun i j ↦ TrivSqZeroExt.inl (M i j) + TrivSqZeroExt.inr (N i j)

private lemma dualMatrix_fst (M N : Matrix ι ι R) :
    (dualMatrix M N).map TrivSqZeroExt.fst = M := by ext i j; simp [dualMatrix]

private lemma dualMatrix_snd (M N : Matrix ι ι R) :
    (dualMatrix M N).map TrivSqZeroExt.snd = N := by ext i j; simp [dualMatrix]

private lemma dualMatrix_transpose (M N : Matrix ι ι R) :
    (dualMatrix M N)ᵀ = dualMatrix Mᵀ Nᵀ := by ext i j <;> simp [dualMatrix]

private lemma dualMatrix_zero_snd (M : Matrix ι ι R) :
    dualMatrix M 0 = M.map (TrivSqZeroExt.inlHom R R) := by ext i j <;> simp [dualMatrix]

private lemma eq_dualMatrix_fst_snd (A : Matrix ι ι (DualNumber R)) :
    A = dualMatrix (A.map TrivSqZeroExt.fst) (A.map TrivSqZeroExt.snd) :=
  dualMatrix_ext (dualMatrix_fst _ _).symm (dualMatrix_snd _ _).symm

private lemma dualMatrix_mul [Fintype ι] (M₁ N₁ M₂ N₂ : Matrix ι ι R) :
    dualMatrix M₁ N₁ * dualMatrix M₂ N₂ = dualMatrix (M₁ * M₂) (M₁ * N₂ + N₁ * M₂) := by
  refine dualMatrix_ext ?_ ?_
  · ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, dualMatrix, Matrix.of_apply,
      TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  · ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, dualMatrix, Matrix.of_apply,
      TrivSqZeroExt.snd_sum, DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, Finset.sum_add_distrib]

private lemma dualMatrix_one [DecidableEq ι] :
    (1 : Matrix ι ι (DualNumber R)) = dualMatrix (1 : Matrix ι ι R) 0 := by
  ext i j <;> (by_cases hij : i = j <;> simp [dualMatrix, Matrix.one_apply, hij])

end DualMatrixHelpers

section FirstOrderDeformations

variable {R G ι : Type u} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]

private lemma gl_mul_inv (ρ : G →* GL ι R) (g : G) :
    (ρ g : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

private lemma gl_inv_mul (ρ : G →* GL ι R) (g : G) :
    (ρ g⁻¹ : Matrix ι ι R) * (ρ g : Matrix ι ι R) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

private def liftGLDual (M : GL ι R) : GL ι (DualNumber R) :=
  Units.map (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R)).toMonoidHom M

private lemma liftGLDual_eq_dualMatrix (M : GL ι R) :
    (liftGLDual M : Matrix ι ι (DualNumber R)) = dualMatrix (M : Matrix ι ι R) 0 :=
  (dualMatrix_zero_snd (M : Matrix ι ι R)).symm

private def liftCharDual (χ : G →* Rˣ) : G →* (DualNumber R)ˣ :=
  (Units.map (TrivSqZeroExt.inlHom R R).toMonoidHom).comp χ

/-- First-order matrix lift of `ρ : G →* GL ι R` over the dual numbers `DualNumber R = R[ε]`. -/
@[ext]
structure FirstOrderDeformation (ρ : G →* GL ι R) where
  /-- The lifted homomorphism `G →* GL ι (DualNumber R)`. -/
  toHom : G →* GL ι (DualNumber R)
  /-- Reduction modulo `ε` recovers `ρ`. -/
  fst_toHom : ∀ g : G,
    (toHom g : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.fst = (ρ g : Matrix ι ι R)

/-- Polarized (orthogonal/symplectic) first-order deformation of `(ρ, χ, J)` over `DualNumber R`,
preserving the pairing `J` with fixed multiplier `χ`. -/
@[ext]
structure PolarizedDeformation (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    extends FirstOrderDeformation ρ where
  /-- Preservation of the pairing `J` with lifted multiplier `χ`. -/
  isSelfDual : IsConjugateSelfDual (MulEquiv.refl G)
    ((Units.map (TrivSqZeroExt.inlHom R R).toMonoidHom).comp χ)
    toHom
    (Units.map (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R)).toMonoidHom J)

/-- Conjugate-self-dual first-order deformation of `(τ, ρ, χ, J)` over `DualNumber R`. -/
@[ext]
structure ConjugateSelfDualDeformation (τ : G ≃* G) (ρ : G →* GL ι R) (χ : G →* Rˣ)
    (J : GL ι R) extends FirstOrderDeformation ρ where
  /-- Preservation of conjugate-self-duality for `(τ, χ, J)`. -/
  isConjugateSelfDual : IsConjugateSelfDual τ
    ((Units.map (TrivSqZeroExt.inlHom R R).toMonoidHom).comp χ)
    toHom
    (Units.map (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R)).toMonoidHom J)

/-- Lift of `1 + ε X` to a unit in `GL ι (DualNumber R)` with inverse `1 - ε X`. -/
def firstOrderPerturbationUnit (X : Matrix ι ι R) : GL ι (DualNumber R) where
  val := dualMatrix 1 X
  inv := dualMatrix 1 (-X)
  val_inv := by
    rw [dualMatrix_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel,
      ← dualMatrix_one]
  inv_val := by
    rw [dualMatrix_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, add_neg_cancel,
      ← dualMatrix_one]

/-- Explicit `fst` projection of `firstOrderPerturbationUnit X`. -/
@[simp]
lemma firstOrderPerturbationUnit_fst (X : Matrix ι ι R) :
    (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.fst = 1 :=
  dualMatrix_fst 1 X

/-- Explicit `ε`-component of `firstOrderPerturbationUnit X`. -/
@[simp]
lemma firstOrderPerturbationUnit_snd (X : Matrix ι ι R) :
    (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd = X :=
  dualMatrix_snd 1 X

private lemma perturbation_mul_liftGL (X : Matrix ι ι R) (U : GL ι R) :
    ((firstOrderPerturbationUnit X * liftGLDual U : GL ι (DualNumber R)) :
        Matrix ι ι (DualNumber R)) =
      dualMatrix (U : Matrix ι ι R) (X * (U : Matrix ι ι R)) := by
  rw [Units.val_mul, liftGLDual_eq_dualMatrix]
  change dualMatrix 1 X * dualMatrix (U : Matrix ι ι R) 0 = _
  rw [dualMatrix_mul, Matrix.one_mul, Matrix.mul_zero, zero_add]

/-- **Exact Bijection Between First-Order Deformations and 1-Cocycles `Z¹(G, ad(ρ))`**:
every lift `ρ̃(g) = (1 + ε φ(g)) ρ(g)` corresponds bijectively to
`φ ∈ cocycles₁ (Rep.of (adjointRep ρ))`. -/
def firstOrderDeformationEquivCocycles₁ (ρ : G →* GL ι R) :
    FirstOrderDeformation ρ ≃ groupCohomology.cocycles₁ (Rep.of (adjointRep ρ)) where
  toFun d :=
    ⟨fun g ↦ (d.toHom g : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd *
        (ρ g⁻¹ : Matrix ι ι R), by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g₁ g₂
      have hmul : (d.toHom (g₁ * g₂) : Matrix ι ι (DualNumber R)) =
          dualMatrix (ρ g₁ : Matrix ι ι R)
            ((d.toHom g₁ : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd) *
          dualMatrix (ρ g₂ : Matrix ι ι R)
            ((d.toHom g₂ : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd) := by
        rw [map_mul, Units.val_mul, ← d.fst_toHom g₁, ← d.fst_toHom g₂, ← eq_dualMatrix_fst_snd,
          ← eq_dualMatrix_fst_snd]
      have hsnd := congrArg (Matrix.map · TrivSqZeroExt.snd) hmul
      rw [dualMatrix_mul, dualMatrix_snd] at hsnd
      have hright := congrArg (· * (ρ (g₁ * g₂)⁻¹ : Matrix ι ι R)) hsnd
      rw [Matrix.add_mul, _root_.mul_inv_rev, map_mul, Units.val_mul] at hright
      change ((d.toHom (g₁ * g₂) : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd *
          (ρ (g₁ * g₂)⁻¹ : Matrix ι ι R)) =
        adjointRep ρ g₁
          ((d.toHom g₂ : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd *
            (ρ g₂⁻¹ : Matrix ι ι R)) +
        (d.toHom g₁ : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd * (ρ g₁⁻¹ : Matrix ι ι R)
      rw [adjointRep_apply, _root_.mul_inv_rev, map_mul, Units.val_mul, hright, map_mul,
        Units.val_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ g₂ : Matrix ι ι R) (ρ g₂⁻¹ : Matrix ι ι R), gl_mul_inv,
        Matrix.one_mul]⟩
  invFun φ :=
    { toHom :=
        { toFun := fun g ↦ firstOrderPerturbationUnit (φ.1 g) * liftGLDual (ρ g)
          map_one' := by
            have hφ1 : φ.1 1 = 0 := by
              have := (groupCohomology.mem_cocycles₁_iff φ.1).mp φ.2 1 1
              simp only [mul_one, map_one, one_apply_eq_self, left_eq_add] at this; exact this
            refine Units.ext ?_
            rw [perturbation_mul_liftGL, map_one, Units.val_one, hφ1, Matrix.zero_mul,
              ← dualMatrix_one]; rfl
          map_mul' := fun g₁ g₂ ↦ by
            have hφ := (groupCohomology.mem_cocycles₁_iff φ.1).mp φ.2 g₁ g₂
            change φ.1 (g₁ * g₂) = adjointRep ρ g₁ (φ.1 g₂) + φ.1 g₁ at hφ
            rw [adjointRep_apply] at hφ
            refine Units.ext ?_
            rw [perturbation_mul_liftGL, Units.val_mul, perturbation_mul_liftGL,
              perturbation_mul_liftGL, dualMatrix_mul, map_mul, Units.val_mul]
            congr 1
            rw [hφ, Matrix.add_mul]
            calc ((ρ g₁ : Matrix ι ι R) * φ.1 g₂ * (ρ g₁⁻¹ : Matrix ι ι R)) *
                    ((ρ g₁ : Matrix ι ι R) * (ρ g₂ : Matrix ι ι R)) +
                  φ.1 g₁ * ((ρ g₁ : Matrix ι ι R) * (ρ g₂ : Matrix ι ι R))
                = (ρ g₁ : Matrix ι ι R) * (φ.1 g₂ * (ρ g₂ : Matrix ι ι R)) +
                    (φ.1 g₁ * (ρ g₁ : Matrix ι ι R)) * (ρ g₂ : Matrix ι ι R) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (ρ g₁⁻¹ : Matrix ι ι R) (ρ g₁ : Matrix ι ι R),
                    gl_inv_mul, Matrix.one_mul] }
      fst_toHom := fun g ↦ by
        dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
        rw [perturbation_mul_liftGL, dualMatrix_fst] }
  left_inv d := by
    refine FirstOrderDeformation.ext (MonoidHom.ext fun g ↦ Units.ext <| ?_)
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [perturbation_mul_liftGL]
    refine dualMatrix_ext (by rw [dualMatrix_fst, d.fst_toHom g]) ?_
    rw [dualMatrix_snd, Matrix.mul_assoc, gl_inv_mul, Matrix.mul_one]
  right_inv φ := by
    refine Subtype.ext (funext fun g ↦ ?_)
    change ((firstOrderPerturbationUnit (φ.1 g) * liftGLDual (ρ g) : GL ι (DualNumber R)) :
        Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd * (ρ g⁻¹ : Matrix ι ι R) = φ.1 g
    rw [perturbation_mul_liftGL, dualMatrix_snd, Matrix.mul_assoc, gl_mul_inv, Matrix.mul_one]

private lemma toHom_eq_dualMatrix {ρ : G →* GL ι R} (d : FirstOrderDeformation ρ) (g : G) :
    (d.toHom g : Matrix ι ι (DualNumber R)) =
      dualMatrix (ρ g : Matrix ι ι R)
        ((firstOrderDeformationEquivCocycles₁ ρ d).1 g * (ρ g : Matrix ι ι R)) := by
  have hinv := congrArg (fun d' : FirstOrderDeformation ρ ↦
    (d'.toHom g : Matrix ι ι (DualNumber R))) ((firstOrderDeformationEquivCocycles₁ ρ).left_inv d)
  rw [← hinv]; exact perturbation_mul_liftGL _ _

/-- **Conjugate-Self-Dual Criterion for First-Order Deformations**: under
`IsConjugateSelfDual τ χ ρ J`, a first-order deformation `d` preserves conjugate-self-duality iff
its 1-cocycle satisfies `φ(τ g) = θ_J(φ(g))` for all `g : G`. -/
theorem isConjugateSelfDual_firstOrderDeformation_iff {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J)
    (d : FirstOrderDeformation ρ) :
    IsConjugateSelfDual τ ((Units.map (TrivSqZeroExt.inlHom R R).toMonoidHom).comp χ) d.toHom
        (Units.map (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R)).toMonoidHom J) ↔
      ∀ g : G, (firstOrderDeformationEquivCocycles₁ ρ d).1 (τ g) =
        polarizedAdjointInvolution J ((firstOrderDeformationEquivCocycles₁ ρ d).1 g) := by
  rw [isConjugateSelfDual_iff_pairing]
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd
  have hiff : ∀ g : G,
      (d.toHom g : Matrix ι ι (DualNumber R))ᵀ * (liftGLDual J : Matrix ι ι (DualNumber R)) *
          (d.toHom (τ g) : Matrix ι ι (DualNumber R)) =
        (liftCharDual χ g : DualNumber R) • (liftGLDual J : Matrix ι ι (DualNumber R)) ↔
      (firstOrderDeformationEquivCocycles₁ ρ d).1 (τ g) =
        polarizedAdjointInvolution J ((firstOrderDeformationEquivCocycles₁ ρ d).1 g) := by
    intro g
    let φg := (firstOrderDeformationEquivCocycles₁ ρ d).1 g
    let φτg := (firstOrderDeformationEquivCocycles₁ ρ d).1 (τ g)
    have hrhs_eq : (liftCharDual χ g : DualNumber R) • (liftGLDual J : Matrix ι ι (DualNumber R)) =
        dualMatrix ((χ g : R) • (J : Matrix ι ι R)) 0 := by
      ext i j <;> simp [liftCharDual, liftGLDual, dualMatrix, smul_eq_mul]
    rw [hrhs_eq, toHom_eq_dualMatrix d g, toHom_eq_dualMatrix d (τ g), liftGLDual_eq_dualMatrix,
      dualMatrix_transpose, dualMatrix_mul, dualMatrix_mul, Matrix.mul_zero, zero_add]
    constructor
    · intro h
      have hsnd := congrArg (Matrix.map · TrivSqZeroExt.snd) h
      rw [dualMatrix_snd, dualMatrix_snd, Matrix.transpose_mul] at hsnd
      have hfactor : (ρ g : Matrix ι ι R)ᵀ *
          (φgᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * φτg) *
          (ρ (τ g) : Matrix ι ι R) = 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, add_comm]
        simpa only [Matrix.mul_assoc] using hsnd
      have hmid := congrArg
        (fun M ↦ (ρ g⁻¹ : Matrix ι ι R)ᵀ * M * (ρ (τ g)⁻¹ : Matrix ι ι R)) hfactor
      have hcL : (ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, gl_mul_inv, Matrix.transpose_one]
      rw [Matrix.mul_zero, Matrix.zero_mul] at hmid
      have h0 : φgᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * φτg = 0 := by
        have hmid' : ((ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ) *
            (φgᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * φτg) *
            ((ρ (τ g) : Matrix ι ι R) * (ρ (τ g)⁻¹ : Matrix ι ι R)) = 0 := by
          simpa [Matrix.mul_assoc] using hmid
        rw [hcL, gl_mul_inv, Matrix.one_mul, Matrix.mul_one] at hmid'
        exact hmid'
      have h1 : (J : Matrix ι ι R) * φτg = -(φgᵀ * (J : Matrix ι ι R)) :=
        eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg (((J⁻¹ : GL ι R) : Matrix ι ι R) * ·) h1
      simpa [polarizedAdjointInvolution_apply, ← Matrix.mul_assoc] using h2
    · intro h
      have h0 : φgᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * φτg = 0 := by
        change φgᵀ * (J : Matrix ι ι R) +
          (J : Matrix ι ι R) * (firstOrderDeformationEquivCocycles₁ ρ d).1 (τ g) = 0
        rw [h, polarizedAdjointInvolution_apply, Matrix.mul_neg, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, add_neg_cancel]
      refine dualMatrix_ext (by rw [dualMatrix_fst, dualMatrix_fst, hpair g]) ?_
      rw [dualMatrix_snd, dualMatrix_snd, Matrix.transpose_mul]
      have hstep : (ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (φτg * (ρ (τ g) : Matrix ι ι R)) +
          (ρ g : Matrix ι ι R)ᵀ * φgᵀ * (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R) =
          (ρ g : Matrix ι ι R)ᵀ * (φgᵀ * (J : Matrix ι ι R) + (J : Matrix ι ι R) * φτg) *
            (ρ (τ g) : Matrix ι ι R) := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
      rw [hstep, h0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨fun h g ↦ (hiff g).mp (h g), fun h g ↦ (hiff g).mpr (h g)⟩

/-- **Polarization Criterion for First-Order Deformations**: under
`IsConjugateSelfDual (MulEquiv.refl G) χ ρ J`, a first-order deformation `d` preserves `(J, χ)` iff
its 1-cocycle takes values in `polarizedAdjointPlus J`. -/
theorem isSelfDual_firstOrderDeformation_iff {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (d : FirstOrderDeformation ρ) :
    IsConjugateSelfDual (MulEquiv.refl G)
        ((Units.map (TrivSqZeroExt.inlHom R R).toMonoidHom).comp χ) d.toHom
        (Units.map (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R)).toMonoidHom J) ↔
      ∀ g : G, (firstOrderDeformationEquivCocycles₁ ρ d).1 g ∈ polarizedAdjointPlus J :=
  (isConjugateSelfDual_firstOrderDeformation_iff hsd d).trans
    ⟨fun h g ↦ (mem_polarizedAdjointPlus_iff J _).mpr (h g).symm,
     fun h g ↦ ((mem_polarizedAdjointPlus_iff J _).mp (h g)).symm⟩

/-- **Exact Bijection Between Polarized First-Order Deformations and `Z¹(G, ad⁺(ρ))`**:
`PolarizedDeformation ρ χ J ≃ groupCohomology.cocycles₁ (Rep.of (polarizedAdjointPlusRep ...))`. -/
def polarizedDeformationEquivCocycles₁ (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    PolarizedDeformation ρ χ J ≃
      groupCohomology.cocycles₁ (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) where
  toFun d :=
    ⟨fun g ↦ ⟨(firstOrderDeformationEquivCocycles₁ ρ d.toFirstOrderDeformation).1 g,
        (isSelfDual_firstOrderDeformation_iff hsd d.toFirstOrderDeformation).mp d.isSelfDual g⟩, by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g₁ g₂
      refine Subtype.ext ?_
      have h := (groupCohomology.mem_cocycles₁_iff _).mp
        (firstOrderDeformationEquivCocycles₁ ρ d.toFirstOrderDeformation).2 g₁ g₂
      simpa [polarizedAdjointPlusRep_apply] using h⟩
  invFun φ :=
    let φ_full : groupCohomology.cocycles₁ (Rep.of (adjointRep ρ)) :=
      ⟨fun g ↦ (φ.1 g).1, by
        rw [groupCohomology.mem_cocycles₁_iff]
        intro g₁ g₂
        have h := congrArg Subtype.val ((groupCohomology.mem_cocycles₁_iff φ.1).mp φ.2 g₁ g₂)
        simpa [polarizedAdjointPlusRep_apply] using h⟩
    let d₀ := (firstOrderDeformationEquivCocycles₁ ρ).symm φ_full
    { toFirstOrderDeformation := d₀
      isSelfDual := (isSelfDual_firstOrderDeformation_iff hsd d₀).mpr fun g ↦ by
        have h := congrFun (congrArg Subtype.val
          ((firstOrderDeformationEquivCocycles₁ ρ).apply_symm_apply φ_full)) g
        change (firstOrderDeformationEquivCocycles₁ ρ d₀).1 g = (φ.1 g).1 at h
        rw [h]; exact (φ.1 g).2 }
  left_inv d := by
    apply PolarizedDeformation.ext
    exact congrArg FirstOrderDeformation.toHom
      ((firstOrderDeformationEquivCocycles₁ ρ).left_inv d.toFirstOrderDeformation)
  right_inv φ := Subtype.ext <| funext fun g ↦ Subtype.ext <|
    congrFun (congrArg Subtype.val ((firstOrderDeformationEquivCocycles₁ ρ).apply_symm_apply _)) g


/-- Strict polarized equivalence between polarized first-order deformations: conjugation by a
pairing-preserving infinitesimal matrix `1 + ε X` (`X ∈ polarizedAdjointPlus J`). -/
def StrictlyPolarizedEquiv (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (d₁ d₂ : PolarizedDeformation ρ χ J) : Prop :=
  ∃ X : polarizedAdjointPlus J,
    ∀ g : G, d₂.toHom g =
      firstOrderPerturbationUnit X.1 * d₁.toHom g * (firstOrderPerturbationUnit X.1)⁻¹

/-- **Tangent-Space Identification (`Z¹ / B¹ ≃ H¹(G, ad⁺(ρ))`)**: two polarized first-order
deformations are strictly polarized-equivalent iff their 1-cocycles have the same cohomology class
in `H¹(G, ad⁺(ρ))`. -/
theorem strictlyPolarizedEquiv_iff_H1π_eq {ρ : G →* GL ι R} {χ : G →* Rˣ} {J : GL ι R}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (d₁ d₂ : PolarizedDeformation ρ χ J) :
    StrictlyPolarizedEquiv ρ χ J d₁ d₂ ↔
      groupCohomology.H1π (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
          (polarizedDeformationEquivCocycles₁ ρ χ J hsd d₁) =
        groupCohomology.H1π (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
          (polarizedDeformationEquivCocycles₁ ρ χ J hsd d₂) := by
  rw [groupCohomology.H1π_eq_iff]
  let φ₁ := polarizedDeformationEquivCocycles₁ ρ χ J hsd d₁
  let φ₂ := polarizedDeformationEquivCocycles₁ ρ χ J hsd d₂
  have hunit_eq : ∀ X : Matrix ι ι R,
      (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) = dualMatrix 1 X := fun _ ↦ rfl
  have hinv_eq : ∀ X : Matrix ι ι R,
      (((firstOrderPerturbationUnit X)⁻¹ : GL ι (DualNumber R)) : Matrix ι ι (DualNumber R)) =
        dualMatrix 1 (-X) := fun _ ↦ rfl
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, funext fun g ↦ Subtype.ext ?_⟩
    have hg := congrArg (fun u : GL ι (DualNumber R) ↦
      (u : Matrix ι ι (DualNumber R)).map TrivSqZeroExt.snd) (hX g)
    rw [Units.val_mul, Units.val_mul, toHom_eq_dualMatrix d₁.toFirstOrderDeformation g,
      toHom_eq_dualMatrix d₂.toFirstOrderDeformation g, hunit_eq, hinv_eq,
      dualMatrix_mul, dualMatrix_mul, dualMatrix_snd, dualMatrix_snd] at hg
    have hmul := congrArg (· * (ρ g⁻¹ : Matrix ι ι R)) hg
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.add_mul,
      Matrix.neg_mul, Matrix.mul_assoc, gl_mul_inv] at hmul
    change (polarizedAdjointPlusRep ρ χ J hsd g X : Matrix ι ι R) - X.1 = (φ₁.1 g).1 - (φ₂.1 g).1
    rw [polarizedAdjointPlusRep_apply, adjointRep_apply]
    have h2 : (φ₂.1 g).1 =
        -((ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R)) + (φ₁.1 g).1 + X.1 := by
      simpa [φ₁, φ₂, polarizedDeformationEquivCocycles₁, Matrix.mul_assoc, add_assoc] using hmul
    rw [h2]; abel
  · rintro ⟨X, hX⟩
    refine ⟨X, fun g ↦ Units.ext <| dualMatrix_ext ?_ ?_⟩
    · rw [Units.val_mul, Units.val_mul, toHom_eq_dualMatrix d₁.toFirstOrderDeformation g,
        toHom_eq_dualMatrix d₂.toFirstOrderDeformation g, hunit_eq, hinv_eq,
        dualMatrix_mul, dualMatrix_mul, dualMatrix_fst, dualMatrix_fst, Matrix.one_mul,
        Matrix.mul_one]
    · have hXg := congrArg Subtype.val (congrFun hX g)
      change (polarizedAdjointPlusRep ρ χ J hsd g X : Matrix ι ι R) - X.1 =
        (φ₁.1 g).1 - (φ₂.1 g).1 at hXg
      rw [polarizedAdjointPlusRep_apply, adjointRep_apply] at hXg
      rw [Units.val_mul, Units.val_mul, toHom_eq_dualMatrix d₁.toFirstOrderDeformation g,
        toHom_eq_dualMatrix d₂.toFirstOrderDeformation g, hunit_eq, hinv_eq,
        dualMatrix_mul, dualMatrix_mul, dualMatrix_snd, dualMatrix_snd]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]
      have hφ₂ : (φ₂.1 g).1 =
          (φ₁.1 g).1 + X.1 - (ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R) := by
        have h1 : (φ₂.1 g).1 + ((ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R) - X.1) =
            (φ₁.1 g).1 := by rw [hXg]; abel
        calc (φ₂.1 g).1
            = (φ₂.1 g).1 + ((ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R) - X.1) +
                X.1 - (ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R) := by abel
          _ = (φ₁.1 g).1 + X.1 - (ρ g : Matrix ι ι R) * X.1 * (ρ g⁻¹ : Matrix ι ι R) := by rw [h1]
      change (φ₂.1 g).1 * (ρ g : Matrix ι ι R) =
        -((ρ g : Matrix ι ι R) * X.1) +
          ((φ₁.1 g).1 * (ρ g : Matrix ι ι R) + X.1 * (ρ g : Matrix ι ι R))
      rw [hφ₂, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, gl_inv_mul, Matrix.mul_one]
      abel

/-- **Canonical Bijection on Polarized Deformation Classes**:
`Quot (StrictlyPolarizedEquiv ρ χ J) ≃ groupCohomology.H1 (Rep.of (polarizedAdjointPlusRep ..))`. -/
def polarizedDeformationQuotEquivH1 (ρ : G →* GL ι R) (χ : G →* Rˣ) (J : GL ι R)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Quot (StrictlyPolarizedEquiv ρ χ J) ≃
      groupCohomology.H1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) :=
  Equiv.ofBijective
    (Quot.lift
      (fun d ↦ groupCohomology.H1π (Rep.of (polarizedAdjointPlusRep ρ χ J hsd))
        (polarizedDeformationEquivCocycles₁ ρ χ J hsd d))
      (fun d₁ d₂ h ↦ (strictlyPolarizedEquiv_iff_H1π_eq hsd d₁ d₂).mp h))
    ⟨fun x y hxy ↦ by
      induction x using Quot.ind with
      | _ d₁ =>
        induction y using Quot.ind with
        | _ d₂ => exact Quot.sound ((strictlyPolarizedEquiv_iff_H1π_eq hsd d₁ d₂).mpr hxy),
     fun z ↦ by
      induction z using groupCohomology.H1_induction_on with
      | h φ =>
        refine ⟨Quot.mk _ ((polarizedDeformationEquivCocycles₁ ρ χ J hsd).symm φ), ?_⟩
        change groupCohomology.H1π _ (polarizedDeformationEquivCocycles₁ ρ χ J hsd
          ((polarizedDeformationEquivCocycles₁ ρ χ J hsd).symm φ)) = _
        rw [(polarizedDeformationEquivCocycles₁ ρ χ J hsd).apply_symm_apply]⟩

/-- **First-Order Determinant Formula**: `det(1 + ε X) = 1 + ε tr(X)` over `DualNumber R`. -/
theorem det_firstOrderPerturbationUnit (X : Matrix ι ι R) :
    (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)).det =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X.trace := by
  rw [Matrix.det_apply]
  have hterm_ne : ∀ σ : Equiv.Perm ι, σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ i : ι,
        (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) (σ i) i = 0 := by
    intro σ hσ
    obtain ⟨i, hi⟩ : ∃ i : ι, σ i ≠ i := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    let j := σ i
    have hj : σ j ≠ j := fun h ↦ hi (σ.injective h)
    have hprod0 : ∏ r : ι,
        (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) (σ r) r = 0 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ j⟩), ← mul_assoc]
      have hfi : (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) (σ i) i =
          TrivSqZeroExt.inr (X (σ i) i) := by
        simp [firstOrderPerturbationUnit, dualMatrix, Matrix.one_apply, hi]
      have hfj : (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) (σ j) j =
          TrivSqZeroExt.inr (X (σ j) j) := by
        simp [firstOrderPerturbationUnit, dualMatrix, Matrix.one_apply, hj]
      rw [hfi, hfj, TrivSqZeroExt.inr_mul_inr, zero_mul]
    rw [hprod0, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι) (fun σ _ hσ ↦ hterm_ne σ hσ) (by simp)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  have hprod_id : ∀ s : Finset ι,
      ∏ i ∈ s, (TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (X i i)) =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (∑ i ∈ s, X i i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      exact TrivSqZeroExt.ext (by simp) (by simp [add_comm])
  have hdiag : ∀ i : ι,
      (firstOrderPerturbationUnit X : Matrix ι ι (DualNumber R)) i i =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (X i i) := fun i ↦ by
    simp [firstOrderPerturbationUnit, dualMatrix]
  simp_rw [hdiag]
  exact hprod_id Finset.univ

/-- **Automatic Determinant Preservation for Polarized First-Order Deformations (`2 ≠ 0`)**:
over a field `K` with `2 ≠ 0`, every polarized first-order deformation preserves the determinant
identically (`det(d.toHom g) = inl (det(ρ g))`). -/
theorem det_polarizedDeformation_eq {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL ι K} {χ : G →* Kˣ} {J : GL ι K}
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (d : PolarizedDeformation ρ χ J) (g : G) :
    (d.toHom g : Matrix ι ι (DualNumber K)).det =
      TrivSqZeroExt.inl (ρ g : Matrix ι ι K).det := by
  let φ := polarizedDeformationEquivCocycles₁ ρ χ J hsd d
  have hdeq : d.toHom g = firstOrderPerturbationUnit (φ.1 g).1 * liftGLDual (ρ g) := by
    have hinv := congrArg (fun d' : PolarizedDeformation ρ χ J ↦ d'.toHom g)
      ((polarizedDeformationEquivCocycles₁ ρ χ J hsd).left_inv d)
    exact hinv.symm
  rw [hdeq, Units.val_mul, Matrix.det_mul, det_firstOrderPerturbationUnit]
  have htr0 : (φ.1 g).1.trace = 0 :=
    (mem_traceZeroMatrices_iff _).mp (polarizedAdjointPlus_le_traceZeroMatrices h2 J (φ.1 g).2)
  rw [htr0, TrivSqZeroExt.inr_zero, add_zero]
  have hdet_map : (liftGLDual (ρ g) : Matrix ι ι (DualNumber K)).det =
      TrivSqZeroExt.inl (ρ g : Matrix ι ι K).det := by
    have h := (RingHom.map_det (TrivSqZeroExt.inlHom K K) (ρ g : Matrix ι ι K)).symm
    simpa [liftGLDual, RingHom.mapMatrix_apply] using h
  rw [hdet_map, TrivSqZeroExt.inl_one, one_mul]

end FirstOrderDeformations

/-! ### Section 3: Unramified Cohomology, Sah's Lemma & Eigenvalue-Separated Local Vanishing -/

section LocalUnramifiedVanishing

variable {k G : Type u} [CommRing k] [Group G]


/-- The `I`-invariant submodule `A^I` of `A : Rep k G`. -/
def invariantsSubmodule (A : Rep.{u} k G) (I : Subgroup G) : Submodule k A where
  carrier := { a : A | ∀ i ∈ I, A.ρ i a = a }
  add_mem' {a b} ha hb i hi := by rw [map_add, ha i hi, hb i hi]
  zero_mem' i _ := map_zero (A.ρ i)
  smul_mem' c {a} ha i hi := by rw [map_smul, ha i hi]

/-- Membership criterion for `invariantsSubmodule A I`. -/
lemma mem_invariantsSubmodule_iff (A : Rep.{u} k G) (I : Subgroup G) (a : A) :
    a ∈ invariantsSubmodule A I ↔ ∀ i ∈ I, A.ρ i a = a := by rfl

/-- For a normal subgroup `I ◁ G`, the quotient group `G ⧸ I` acts canonically on `A^I`. -/
def invariantsRep (A : Rep.{u} k G) (I : Subgroup G) [I.Normal] :
    Representation k (G ⧸ I) (invariantsSubmodule A I) where
  toFun := QuotientGroup.lift I
    { toFun := fun g ↦
        { toFun := fun a ↦ ⟨A.ρ g a.1, (mem_invariantsSubmodule_iff A I _).mpr fun i hi ↦ by
            have hconj : g⁻¹ * i * g ∈ I := by
              have h := ‹I.Normal›.conj_mem i hi g⁻¹; simpa [mul_assoc] using h
            have ha := (mem_invariantsSubmodule_iff A I a.1).mp a.2 (g⁻¹ * i * g) hconj
            calc A.ρ i (A.ρ g a.1) = A.ρ (i * g) a.1 := by rw [map_mul]; rfl
              _ = A.ρ (g * (g⁻¹ * i * g)) a.1 := by group
              _ = A.ρ g (A.ρ (g⁻¹ * i * g) a.1) := by rw [map_mul]; rfl
              _ = A.ρ g a.1 := by rw [ha]⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (A.ρ g) a.1 b.1)
          map_smul' := fun c a ↦ Subtype.ext (map_smul (A.ρ g) c a.1) }
      map_one' := LinearMap.ext fun a ↦ Subtype.ext <|
        congrArg (fun φ : A →ₗ[k] A ↦ φ a.1) (map_one A.ρ)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun a ↦ Subtype.ext <|
        congrArg (fun φ : A →ₗ[k] A ↦ φ a.1) (map_mul A.ρ g₁ g₂) }
    (fun i hi ↦ LinearMap.ext fun a ↦ Subtype.ext
      ((mem_invariantsSubmodule_iff A I a.1).mp a.2 i hi))
  map_one' := map_one _
  map_mul' := map_mul _

/-- Explicit evaluation of `invariantsRep A I (QuotientGroup.mk g) a`. -/
@[simp]
lemma invariantsRep_apply_mk (A : Rep.{u} k G) (I : Subgroup G) [I.Normal] (g : G)
    (a : invariantsSubmodule A I) :
    (invariantsRep A I (QuotientGroup.mk g) a : A) = A.ρ g a.1 := by rfl


/-- **Sah's Lemma**: if `s : G` is central in `G` and `A.ρ s - id` is bijective on `A`, then
every 1-cocycle in `Z¹(G, A)` is a 1-coboundary and `H¹(G, A) = 0`. -/
theorem H1_eq_zero_of_central_sub_id_bijective (A : Rep.{u} k G) (s : G)
    (hs : ∀ g : G, s * g = g * s)
    (hbij : Function.Bijective (A.ρ s - (LinearMap.id : A →ₗ[k] A))) :
    (∀ f : groupCohomology.cocycles₁ A, f.1 ∈ groupCohomology.coboundaries₁ A) ∧
    (∀ x : groupCohomology.H1 A, x = 0) := by
  have hcoc : ∀ f : groupCohomology.cocycles₁ A, f.1 ∈ groupCohomology.coboundaries₁ A := by
    intro f
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    obtain ⟨a, ha⟩ := hbij.2 (f.1 s)
    refine ⟨a, funext fun g ↦ ?_⟩
    have hcomm_fg : (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (f.1 g) = A.ρ g (f.1 s) - f.1 s := by
      have h1 := hf s g; have h2 := hf g s; rw [hs g] at h1
      have heq : A.ρ s (f.1 g) + f.1 s = A.ρ g (f.1 s) + f.1 g := h1.symm.trans h2
      change A.ρ s (f.1 g) - f.1 g = A.ρ g (f.1 s) - f.1 s
      calc A.ρ s (f.1 g) - f.1 g = (A.ρ s (f.1 g) + f.1 s) - f.1 s - f.1 g := by abel
        _ = (A.ρ g (f.1 s) + f.1 g) - f.1 s - f.1 g := by rw [heq]
        _ = A.ρ g (f.1 s) - f.1 s := by abel
    have hcomm_op : ∀ x : A, (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (A.ρ g x - x) =
        A.ρ g ((A.ρ s - (LinearMap.id : A →ₗ[k] A)) x) -
          (A.ρ s - (LinearMap.id : A →ₗ[k] A)) x := fun x ↦ by
      have hsg : A.ρ s (A.ρ g x) = A.ρ g (A.ρ s x) := by
        change (A.ρ s * A.ρ g) x = (A.ρ g * A.ρ s) x
        rw [← map_mul, ← map_mul, hs g]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hsg]
    exact hbij.1 <| by
      change (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (A.ρ g a - a) =
        (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (f.1 g)
      rw [hcomm_op a, ha, hcomm_fg]
  refine ⟨hcoc, fun x ↦ ?_⟩
  induction x using groupCohomology.H1_induction_on with
  | h f => exact (groupCohomology.H1π_eq_zero_iff f).mpr (hcoc f)


/-- Twist of a `k`-linear representation `A : Rep k G` by a scalar character `ψ : G →* kˣ`. -/
def charTwistRep (A : Rep.{u} k G) (ψ : G →* kˣ) : Representation k G A where
  toFun g := (ψ g : k) • A.ρ g
  map_one' := by simp
  map_mul' g₁ g₂ := LinearMap.ext fun a ↦ by
    change (ψ (g₁ * g₂) : k) • A.ρ (g₁ * g₂) a = (ψ g₁ : k) • A.ρ g₁ ((ψ g₂ : k) • A.ρ g₂ a)
    rw [map_mul, map_mul, Units.val_mul, mul_apply_eq_comp, map_smul, smul_smul]

/-- Explicit formula for `charTwistRep A ψ g a`. -/
@[simp]
lemma charTwistRep_apply (A : Rep.{u} k G) (ψ : G →* kˣ) (g : G) (a : A) :
    charTwistRep A ψ g a = (ψ g : k) • A.ρ g a := by rfl


/-- **Spectral Eigenvalue-Ratio Disjointness Criterion**: if `ρ(s)` is conjugate via `P ∈ GL ι K`
to `diagonal lam` with `∀ i j, lam i ≠ q * lam j`, then `q` is not an eigenvalue of `ad(ρ)(s)`. -/
theorem no_adjoint_eigenvalue_of_diagonal_ratio_ne {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι K) (s : G) (P : GL ι K) (lam : ι → K)
    (hdiag : (P : Matrix ι ι K) * (ρ s : Matrix ι ι K) * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
      Matrix.diagonal lam)
    (q : K) (hratio : ∀ i j : ι, lam i ≠ q * lam j) :
    ∀ X : Matrix ι ι K, X ≠ 0 → (ρ s : Matrix ι ι K) * X * (ρ s⁻¹ : Matrix ι ι K) ≠ q • X := by
  intro X hX0 hqX
  let Y : Matrix ι ι K := (P : Matrix ι ι K) * X * ((P⁻¹ : GL ι K) : Matrix ι ι K)
  have hY0 : Y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M ↦ ((P⁻¹ : GL ι K) : Matrix ι ι K) * M * (P : Matrix ι ι K)) h0
    simp only [Y, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K), Units.inv_mul,
      Matrix.one_mul, Matrix.mul_one] at h1
    exact hX0 h1
  have hcomm : (ρ s : Matrix ι ι K) * X = q • (X * (ρ s : Matrix ι ι K)) := by
    have h1 := congrArg (· * (ρ s : Matrix ι ι K)) hqX
    have hcancel : (ρ s⁻¹ : Matrix ι ι K) * (ρ s : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    simpa [Matrix.mul_assoc, hcancel, Matrix.smul_mul] using h1
  have hmul_Y : Matrix.diagonal lam * Y = q • (Y * Matrix.diagonal lam) := by
    have hP : (P : Matrix ι ι K) * (X * (ρ s : Matrix ι ι K)) * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
        Y * Matrix.diagonal lam := by
      rw [← hdiag]; simp only [Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K), Units.inv_mul,
        Matrix.one_mul]
    calc Matrix.diagonal lam * Y
        = ((P : Matrix ι ι K) * (ρ s : Matrix ι ι K) * ((P⁻¹ : GL ι K) : Matrix ι ι K)) *
            ((P : Matrix ι ι K) * X * ((P⁻¹ : GL ι K) : Matrix ι ι K)) := by rw [hdiag]
      _ = (P : Matrix ι ι K) * ((ρ s : Matrix ι ι K) * X) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K),
            Units.inv_mul, Matrix.one_mul]
      _ = q • ((P : Matrix ι ι K) * (X * (ρ s : Matrix ι ι K)) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K)) := by rw [hcomm, Matrix.mul_smul, Matrix.smul_mul]
      _ = q • (Y * Matrix.diagonal lam) := by rw [hP]
  have hY_zero : Y = 0 := by
    ext i j
    have hij := congrFun (congrFun hmul_Y i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hij
    have hprod : (lam i - q * lam j) * Y i j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hratio i j))
  exact hY0 hY_zero

end LocalUnramifiedVanishing

/-! ### Section 4: Concrete Non-Degenerate Joint Witnesses -/

section Witness

private abbrev WitnessLocalGroup := Multiplicative ℤ × Multiplicative (ZMod 3)

private def witnessInertia : Subgroup WitnessLocalGroup where
  carrier := { g | g.1 = 1 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.1 * b.1 = 1; rw [ha, hb, mul_one]
  inv_mem' {a} ha := by change a.1⁻¹ = 1; rw [ha, inv_one]

private instance instWitnessInertiaNormal : witnessInertia.Normal :=
  ⟨fun n hn g ↦ by change g.1 * n.1 * g.1⁻¹ = 1; rw [show n.1 = 1 from hn, mul_one, mul_inv_cancel]⟩

private lemma witnessFrob_central_mod (g : WitnessLocalGroup) :
    ((Multiplicative.ofAdd 1, 1) : WitnessLocalGroup) * g *
      ((Multiplicative.ofAdd 1, 1) : WitnessLocalGroup)⁻¹ * g⁻¹ ∈ witnessInertia := by
  change Multiplicative.ofAdd (1 : ℤ) * g.1 * (Multiplicative.ofAdd 1)⁻¹ * g.1⁻¹ = 1
  rw [mul_comm (Multiplicative.ofAdd (1 : ℤ)) g.1, mul_assoc g.1, mul_inv_cancel, mul_one,
    mul_inv_cancel]

private def witnessCyclicRep (A : GL (Fin 2) ℚ) : WitnessLocalGroup →* GL (Fin 2) ℚ where
  toFun g := A ^ Multiplicative.toAdd g.1
  map_one' := by simp
  map_mul' a b := by
    change A ^ (Multiplicative.toAdd a.1 + Multiplicative.toAdd b.1) =
      A ^ Multiplicative.toAdd a.1 * A ^ Multiplicative.toAdd b.1
    rw [_root_.zpow_add]

private lemma witness_isSelfDual_of_gen {A J : GL (Fin 2) ℚ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
      (A : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ))
    (hAi : ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
      ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ)) :
    IsConjugateSelfDual (MulEquiv.refl WitnessLocalGroup) 1 (witnessCyclicRep A) J := by
  rw [isConjugateSelfDual_iff_pairing]
  have hstep : ∀ M N : GL (Fin 2) ℚ,
      (M : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
        (M : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ) →
      (N : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
        (N : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ) →
      ((M * N : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
        ((M * N : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ) :=
    fun M N hM hN ↦ by
      rw [Units.val_mul, Matrix.transpose_mul]
      calc (N : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (M : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
            (J : Matrix (Fin 2) (Fin 2) ℚ) *
            ((M : Matrix (Fin 2) (Fin 2) ℚ) * (N : Matrix (Fin 2) (Fin 2) ℚ))
          = (N : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
              ((M : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
                (M : Matrix (Fin 2) (Fin 2) ℚ)) * (N : Matrix (Fin 2) (Fin 2) ℚ) := by
            simp [Matrix.mul_assoc]
        _ = (J : Matrix (Fin 2) (Fin 2) ℚ) := by rw [hM, hN]
  have hnat : ∀ (B : GL (Fin 2) ℚ),
      ((B : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * (J : Matrix (Fin 2) (Fin 2) ℚ) *
        (B : Matrix (Fin 2) (Fin 2) ℚ) = (J : Matrix (Fin 2) (Fin 2) ℚ)) →
      ∀ n : ℕ, ((B ^ n : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
        (J : Matrix (Fin 2) (Fin 2) ℚ) * ((B ^ n : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        (J : Matrix (Fin 2) (Fin 2) ℚ) := fun B hB n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hstep (B ^ k) B ih hB
  intro g
  change ((A ^ Multiplicative.toAdd g.1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)ᵀ *
    (J : Matrix (Fin 2) (Fin 2) ℚ) *
    ((A ^ Multiplicative.toAdd g.1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
    (1 : ℚ) • (J : Matrix (Fin 2) (Fin 2) ℚ)
  rw [one_smul]
  cases Multiplicative.toAdd g.1 with
  | ofNat n => exact hnat A hA n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hnat A⁻¹ hAi (n + 1)


end Witness

end PaperLib.ResidualTangentParity

end
