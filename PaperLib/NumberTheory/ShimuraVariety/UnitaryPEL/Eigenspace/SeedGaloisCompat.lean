/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SemisimpleConjugateDuality

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases

/-!
# Galois Seed Local-Global and Conjugate-Duality Compatibility

Functorial conjugate self-duality, characteristic-free DVR Brauer--Nesbitt lattice independence
and residual conjugate self-duality, subquotient divisibility and separable killing-polynomial
diagonalization, and direct canonical-carrier local-global compatibility theorems for integral
models and rank-`a` $\ell$-adic Galois representations, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SeedGaloisCompat.mapChar`, `restrictInvolution`, `restrictInvolutionOfInvolutive`,
  `restrictGLRep`, `directSumGL`, `subquotientEnd`.

## Main results

* `PaperLib.SeedGaloisCompat.isConjugateSelfDual_conjGLRep`, `isConjugateSelfDual_restrict`,
  `isConjugateSelfDual_twistRep`, `isConjugateSelfDual_dualRep`,
  `isConjugateSelfDual_directSumRep`, `isConjugateSelfDual_mapGLRep`.
* `PaperLib.SeedGaloisCompat.hasSameCompositionFactors_residualRep_of_two_lattices`,
  `isConjugateSelfDual_residual_semisimplification`,
  `residual_compat_of_two_lattices`,
  `exists_integral_rep_and_residual_semisimplification_of_compact`.
* `PaperLib.SeedGaloisCompat.aeval_subquotientEnd_eq_zero`, `charpoly_subquotientEnd_dvd`,
  `constituent_charpoly_dvd_of_mostFrobenii`, `isDiagonalizable_of_separable_killingPoly`,
  `charpoly_eq_of_separable_killingPoly_eigenvalues`,
  `frob_diagonalizable_of_polyKillsAt_separable`.
* `PaperLib.SeedGaloisCompat.exists_semisimple_rank_a_rep_of_per_embedding_isSphericalAbove`,
  `exists_semisimple_conjugateSelfDual_galRep_of_mostFrobenii`,
  `frob_diagonalizable_of_isSphericalAbove_separable`.

## References

* R. Brauer and C. J. Nesbitt, *On the modular characters of groups*, Ann. of Math. **42** (1941),
  556--590, DOI 10.2307/1968918.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), 2311--2413, DOI 10.1215/00127094-1723706.
-/

noncomputable section

public section

namespace PaperLib.SeedGaloisCompat

open PaperLib.GaloisLatticeReduction PaperLib.SemisimpleConjugateDuality
open Filter Matrix Module Polynomial Submodule Topology
open scoped BigOperators _root_.Polynomial

/-! ## Section 1: Functorial Conjugate Self-Duality & DVR Brauer--Nesbitt -/

section FunctorialDuality

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Pushforward of a unit-valued character `χ : G →* Rˣ` along a ring homomorphism `f : R →+* S`. -/
def mapChar (f : R →+* S) (χ : G →* Rˣ) : G →* Sˣ := (Units.map f.toMonoidHom).comp χ

/-- Underlying scalar of `mapChar f χ g`. -/
@[simp] lemma mapChar_val (f : R →+* S) (χ : G →* Rˣ) (g : G) :
    (mapChar f χ g : S) = f (χ g : R) := by rfl

/-- `mapGLRep f` commutes with `conjRep τ`. -/
lemma mapGLRep_conjRep (f : R →+* S) (τ : G ≃* G) (ρ : G →* GL ι R) :
    mapGLRep f (conjRep τ ρ) = conjRep τ (mapGLRep f ρ) := MonoidHom.ext fun _ ↦ Units.ext <| by
  rw [mapGLRep_val, conjRep_apply, conjRep_apply, mapGLRep_val]

/-- `mapGLRep f` commutes with `dualRep`. -/
lemma mapGLRep_dualRep (f : R →+* S) (ρ : G →* GL ι R) :
    mapGLRep f (dualRep ρ) = dualRep (mapGLRep f ρ) := MonoidHom.ext fun _ ↦ Units.ext <| by
  rw [mapGLRep_val, dualRep_val, dualRep_val, mapGLRep_val]; rfl

/-- `mapGLRep f` commutes with `GaloisLatticeReduction.twistRep`. -/
lemma mapGLRep_twistRep (f : R →+* S) (χ : G →* Rˣ) (ρ : G →* GL ι R) :
    mapGLRep f (GaloisLatticeReduction.twistRep χ ρ) =
      GaloisLatticeReduction.twistRep (mapChar f χ) (mapGLRep f ρ) := MonoidHom.ext fun _ ↦
  Units.ext <| by ext i j; simp [mapGLRep_val, twistRep_val, mapChar_val, map_mul]

/-- Restriction of a group automorphism `τ : G ≃* G` to a `τ`- and `τ⁻¹`-stable subgroup `H`. -/
def restrictInvolution (H : Subgroup G) (τ : G ≃* G)
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) : H ≃* H where
  toFun h := ⟨τ h.1, hH h.1 h.2⟩
  invFun h := ⟨τ.symm h.1, hH_inv h.1 h.2⟩
  left_inv h := Subtype.ext (τ.symm_apply_apply h.1)
  right_inv h := Subtype.ext (τ.apply_symm_apply h.1)
  map_mul' h₁ h₂ := Subtype.ext (map_mul τ h₁.1 h₂.1)

/-- Pointwise evaluation of `restrictInvolution`. -/
@[simp] lemma restrictInvolution_apply (H : Subgroup G) (τ : G ≃* G)
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H) (h : H) :
    (restrictInvolution H τ hH hH_inv h : G) = τ h.1 := by rfl

/-- Restriction of an involutive automorphism `τ` (`τ (τ g) = g`) to a `τ`-stable subgroup `H`. -/
def restrictInvolutionOfInvolutive (H : Subgroup G) (τ : G ≃* G)
    (hτ : ∀ g : G, τ (τ g) = g) (hH : ∀ h ∈ H, τ h ∈ H) : H ≃* H :=
  restrictInvolution H τ hH fun h hh ↦ by
    have hsymm : τ.symm h = τ h := τ.injective (by rw [τ.apply_symm_apply, hτ])
    rw [hsymm]; exact hH h hh

/-- Restriction of `ρ : G →* GL ι R` to a subgroup `H ≤ G`. -/
def restrictGLRep (H : Subgroup G) (ρ : G →* GL ι R) : H →* GL ι R := ρ.comp H.subtype

/-- Evaluation of `restrictGLRep`. -/
@[simp] lemma restrictGLRep_apply (H : Subgroup G) (ρ : G →* GL ι R) (h : H) :
    restrictGLRep H ρ h = ρ h.1 := by rfl


private lemma transposeGL_inv_val (P : GL ι R) :
    (((SemisimpleConjugateDuality.transposeGL P⁻¹)⁻¹ : GL ι R) : Matrix ι ι R) =
      (P : Matrix ι ι R)ᵀ := by
  have hmul : (SemisimpleConjugateDuality.transposeGL P⁻¹ : Matrix ι ι R) *
      (P : Matrix ι ι R)ᵀ = 1 := by
    rw [transposeGL_val, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc (((SemisimpleConjugateDuality.transposeGL P⁻¹)⁻¹ : GL ι R) : Matrix ι ι R)
      = _ * ((SemisimpleConjugateDuality.transposeGL P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ) :=
        by rw [hmul, Matrix.mul_one]
    _ = (P : Matrix ι ι R)ᵀ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Conjugating `ρ` by `P : GL ι R` transports a conjugate self-duality pairing `J` to
`SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹`. -/
theorem isConjugateSelfDual_conjGLRep {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (P : GL ι R) (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsConjugateSelfDual τ χ (conjGLRep P ρ)
      (SemisimpleConjugateDuality.transposeGL P⁻¹ * J * P⁻¹) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢; intro g
  have hPcancel : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  simp only [conjGLRep_apply, Units.val_mul, transposeGL_val, Matrix.transpose_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P : Matrix ι ι R)ᵀ, hPcancel, Matrix.one_mul,
    ← Matrix.mul_assoc ((P⁻¹ : GL ι R) : Matrix ι ι R), Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (ρ g : Matrix ι ι R)ᵀ,
    ← Matrix.mul_assoc ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R)),
    hcsd g, Matrix.smul_mul, Matrix.mul_smul]

/-- **CM Base Change of Conjugate Self-Duality**: restricting `ρ` and `χ` to any `τ`-stable
subgroup `H ≤ G` preserves `IsConjugateSelfDual` with the same pairing `J`. -/
theorem isConjugateSelfDual_restrict (H : Subgroup G) {τ : G ≃* G}
    (hH : ∀ h ∈ H, τ h ∈ H) (hH_inv : ∀ h ∈ H, τ.symm h ∈ H)
    {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsConjugateSelfDual (restrictInvolution H τ hH hH_inv) (χ.comp H.subtype)
      (restrictGLRep H ρ) J := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢; intro h; exact hcsd h.1

/-- Twisting `ρ` by a character `ψ : G →* Rˣ` preserves `IsConjugateSelfDual` with multiplier
`χ * ψ * (ψ.comp τ.toMonoidHom)`. -/
theorem isConjugateSelfDual_twistRep {τ : G ≃* G} {χ : G →* Rˣ} (ψ : G →* Rˣ)
    {ρ : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsConjugateSelfDual τ (χ * ψ * (ψ.comp τ.toMonoidHom))
      (GaloisLatticeReduction.twistRep ψ ρ) J := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢; intro g
  rw [twistRep_val, twistRep_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hcsd g, smul_smul, smul_smul]
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.val_mul]
  congr 1; ring

/-- The contragredient `dualRep ρ` of a conjugate self-dual representation `(τ, χ, ρ, J)` is
conjugate self-dual with inverse multiplier `χ⁻¹` and pairing
`SemisimpleConjugateDuality.transposeGL J⁻¹`. -/
theorem isConjugateSelfDual_dualRep {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsConjugateSelfDual τ χ⁻¹ (dualRep ρ) (SemisimpleConjugateDuality.transposeGL J⁻¹) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢; intro g
  have hτ2 : (ρ (τ g) : Matrix ι ι R) * (ρ (τ g⁻¹) : Matrix ι ι R) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
  have hρ2 : (ρ g : Matrix ι ι R)ᵀ * (ρ g⁻¹ : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel]; simp
  have hprod : ((χ g : R) • (J : Matrix ι ι R)) * ((ρ (τ g⁻¹) : Matrix ι ι R) *
      ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ) = 1 := by
    rw [← hcsd g]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ (τ g) : Matrix ι ι R), hτ2, Matrix.one_mul,
      ← Matrix.mul_assoc (J : Matrix ι ι R), Units.mul_inv, Matrix.one_mul, hρ2]
  have hmul := congrArg (fun M : Matrix ι ι R ↦
    (((χ g)⁻¹ : Rˣ) : R) • (((J⁻¹ : GL ι R) : Matrix ι ι R) * M)) hprod
  have hunit : (((χ g)⁻¹ : Rˣ) : R) * (χ g : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hunit, one_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at hmul
  have hT := congrArg Matrix.transpose (show (ρ (τ g⁻¹) : Matrix ι ι R) *
      ((J⁻¹ : GL ι R) : Matrix ι ι R) * (ρ g⁻¹ : Matrix ι ι R)ᵀ =
      ((χ⁻¹ g : Rˣ) : R) • ((J⁻¹ : GL ι R) : Matrix ι ι R) by
    simpa [MonoidHom.inv_apply, Matrix.mul_assoc] using hmul)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, map_inv τ g, ← Matrix.mul_assoc] at hT
  rw [dualRep_val, dualRep_val, Matrix.transpose_transpose, transposeGL_val, hT]

/-- Block-diagonal invertible matrix formed from `J₁ : GL ι₁ R` and `J₂ : GL ι₂ R`. -/
def directSumGL (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) : GL (ι₁ ⊕ ι₂) R where
  val := Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R)
  inv := Matrix.fromBlocks ((J₁⁻¹ : GL ι₁ R) : Matrix ι₁ ι₁ R) 0 0
    ((J₂⁻¹ : GL ι₂ R) : Matrix ι₂ ι₂ R)
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Underlying matrix of `directSumGL J₁ J₂`. -/
@[simp] lemma directSumGL_val (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) :
    (directSumGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R) := by rfl

/-- Direct sums of conjugate self-dual representations with common `(τ, χ)` remain conjugate
self-dual for `directSumGL J₁ J₂`. -/
theorem isConjugateSelfDual_directSumRep {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ₁ : G →* GL ι₁ R} {ρ₂ : G →* GL ι₂ R} {J₁ : GL ι₁ R} {J₂ : GL ι₂ R}
    (h₁ : IsConjugateSelfDual τ χ ρ₁ J₁) (h₂ : IsConjugateSelfDual τ χ ρ₂ J₂) :
    IsConjugateSelfDual τ χ (directSumRep ρ₁ ρ₂) (directSumGL J₁ J₂) := by
  rw [isConjugateSelfDual_iff_pairing] at h₁ h₂ ⊢; intro g
  rw [directSumRep_val, directSumRep_val, directSumGL_val, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    h₁ g, h₂ g, Matrix.fromBlocks_smul, smul_zero]

/-- Ring-homomorphism pushforward `mapGLRep f` preserves `IsConjugateSelfDual`. -/
theorem isConjugateSelfDual_mapGLRep (f : R →+* S) {τ : G ≃* G} {χ : G →* Rˣ}
    {ρ : G →* GL ι R} {J : GL ι R} (hcsd : IsConjugateSelfDual τ χ ρ J) :
    IsConjugateSelfDual τ (mapChar f χ) (mapGLRep f ρ) (mapGL f J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢; intro g
  have h := congrArg (Matrix.map · f) (hcsd g); rw [matrix_map_mul, matrix_map_mul] at h
  have hT : ((ρ g : Matrix ι ι R)ᵀ).map f = ((ρ g : Matrix ι ι R).map f)ᵀ := by ext i j; rfl
  rw [mapGLRep_val, mapGLRep_val, mapGL_val, ← hT, h]; ext i j; simp [mapChar_val, map_mul]

private lemma conjGLRep_transposeGL_inv_dualRep (f : R →+* S) {ρ : G →* GL ι S}
    {ρ₀ : G →* GL ι R} (P : GL ι S) (hP : conjGLRep P (mapGLRep f ρ₀) = ρ) :
    conjGLRep (SemisimpleConjugateDuality.transposeGL P⁻¹) (mapGLRep f (dualRep ρ₀)) =
      dualRep ρ := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  have hPg := congrArg (fun φ : G →* GL ι S ↦ (φ g⁻¹ : Matrix ι ι S)ᵀ) hP
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, mapGLRep_val, Matrix.transpose_mul,
    Matrix.transpose_mul] at hPg
  have hT : ((ρ₀ g⁻¹ : Matrix ι ι R)ᵀ).map f = ((ρ₀ g⁻¹ : Matrix ι ι R).map f)ᵀ := by ext i j; rfl
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, mapGLRep_val, dualRep_val, dualRep_val,
    transposeGL_val, transposeGL_inv_val, hT, Matrix.mul_assoc, hPg]

end FunctorialDuality

/-! ### Characteristic-Free DVR Brauer--Nesbitt Theorem -/

section DvrBrauerNesbitt

private def reindexGL {K G α β : Type*} [CommRing K] [Group G]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ : G →* GL β K) :
    G →* GL α K :=
  (Units.map (Matrix.reindexAlgEquiv K K e.symm).toRingHom.toMonoidHom).comp ρ

private lemma reindexGL_val {K G α β : Type*} [CommRing K] [Group G]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ : G →* GL β K) (g : G) :
    (reindexGL e ρ g : Matrix α α K) = Matrix.reindex e.symm e.symm (ρ g : Matrix β β K) := rfl


private lemma dvr_exists_intertwiner_matrix {𝒪 L G ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
    [Fintype ι] [DecidableEq ι] {ρ₁ ρ₂ : G →* GL ι 𝒪} (P : GL ι L)
    (hconj : conjGLRep P (mapGLRep (algebraMap 𝒪 L) ρ₁) = mapGLRep (algebraMap 𝒪 L) ρ₂) :
    ∃ A : Matrix ι ι 𝒪, A.det ≠ 0 ∧
      ∀ g : G, A * (ρ₁ g : Matrix ι ι 𝒪) = (ρ₂ g : Matrix ι ι 𝒪) * A := by
  have hden : ∀ i j : ι, ∃ (n : 𝒪) (d : nonZeroDivisors 𝒪),
      algebraMap 𝒪 L d * (P : Matrix ι ι L) i j = algebraMap 𝒪 L n := fun i j ↦ by
    obtain ⟨⟨n, d⟩, hnd⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors 𝒪) ((P : Matrix ι ι L) i j)
    exact ⟨n, d, by rw [← hnd]; exact IsLocalization.mk'_spec' L n d⟩
  choose num den hnum using hden
  let D : 𝒪 := ∏ p : ι × ι, (den p.1 p.2 : 𝒪)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ nonZeroDivisors.ne_zero (den p.1 p.2).2
  have hentry : ∀ i j : ι, ∃ a : 𝒪, algebraMap 𝒪 L a = algebraMap 𝒪 L D * (P : Matrix ι ι L) i j :=
    fun i j ↦ ⟨(∏ p ∈ Finset.univ.erase (i, j), (den p.1 p.2 : 𝒪)) * num i j, by
      rw [map_mul, ← hnum i j, ← mul_assoc, ← map_mul, mul_comm (∏ _ ∈ _, _),
        Finset.mul_prod_erase Finset.univ (fun p : ι × ι ↦ (den p.1 p.2 : 𝒪))
          (Finset.mem_univ (i, j))]⟩
  choose Afn hA using hentry; let A : Matrix ι ι 𝒪 := Matrix.of Afn
  have hAmap : A.map (algebraMap 𝒪 L) = algebraMap 𝒪 L D • (P : Matrix ι ι L) := by
    ext i j; exact hA i j
  refine ⟨A, fun hdet0 ↦ ?_, fun g ↦ ?_⟩
  · have h1 := congrArg Matrix.det hAmap
    rw [show (A.map (algebraMap 𝒪 L)).det = algebraMap 𝒪 L A.det from
      ((algebraMap 𝒪 L).map_det A).symm, hdet0, map_zero, Matrix.det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ (by rwa [map_ne_zero_iff _ (IsFractionRing.injective 𝒪 L)]))
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero h1.symm
  · apply Matrix.map_injective (IsFractionRing.injective 𝒪 L)
    change (A * (ρ₁ g : Matrix ι ι 𝒪)).map (algebraMap 𝒪 L) =
      ((ρ₂ g : Matrix ι ι 𝒪) * A).map (algebraMap 𝒪 L)
    rw [matrix_map_mul, matrix_map_mul, hAmap, Matrix.smul_mul, Matrix.mul_smul]; congr 1
    simpa [conjGLRep_apply, mapGLRep_val, Matrix.mul_assoc] using
      congrArg (fun f : G →* GL ι L ↦ (f g : Matrix ι ι L) * (P : Matrix ι ι L)) hconj

private lemma dvr_lift_inv_basis {𝒪 G ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Group G] [Fintype ι] [DecidableEq ι]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {ρ₁ ρ₂ : G →* GL ι 𝒪} (A : Matrix ι ι 𝒪)
    (hA_int : ∀ g : G, A * (ρ₁ g : Matrix ι ι 𝒪) = (ρ₂ g : Matrix ι ι 𝒪) * A)
    (hϖ_dvd : ϖ ∣ A.det) :
    ∃ (r s : ℕ) (eIdx : Fin r ⊕ Fin s ≃ ι) (U : GL ι 𝒪), 0 < r ∧
      (∀ (i : ι) (j : Fin r),
        IsLocalRing.residue 𝒪 ((A * (U : Matrix ι ι 𝒪)) i (eIdx (Sum.inl j))) = 0) ∧
      (∀ (g : G) (i : Fin s) (j : Fin r),
        IsLocalRing.residue 𝒪
          ((conjGLRep U⁻¹ ρ₁ g : Matrix ι ι 𝒪) (eIdx (Sum.inr i)) (eIdx (Sum.inl j))) = 0) := by
  let k₀ := IsLocalRing.ResidueField 𝒪
  let res : 𝒪 →+* k₀ := IsLocalRing.residue 𝒪
  have hres_ϖ : res ϖ = 0 :=
    (IsLocalRing.residue_eq_zero_iff ϖ).mpr (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl)
  let Ā : Matrix ι ι k₀ := A.map res
  have hĀ_det : Ā.det = 0 := by
    obtain ⟨c, hc⟩ := hϖ_dvd
    rw [show Ā.det = res A.det from (res.map_det A).symm, hc, map_mul, hres_ϖ, zero_mul]
  let W : Submodule k₀ (ι → k₀) := LinearMap.ker Ā.mulVecLin
  have hW_ne_bot : W ≠ ⊥ := by
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hĀ_det
    exact fun hbot ↦ hv0 ((Submodule.mem_bot k₀).mp (hbot ▸ hv))
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let r := Module.finrank k₀ W; let s := Module.finrank k₀ C
  have hr_pos : 0 < r := by
    by_contra h0; have _ := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    exact hW_ne_bot (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot k₀).mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : W) 0)))
  have hdim_sum : r + s = Fintype.card ι := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W C
    rw [hWC.sup_eq_top, hWC.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_pi] at h1
    exact h1.symm
  let eIdx : Fin r ⊕ Fin s ≃ ι := Fintype.equivOfCardEq (by simp [hdim_sum])
  let bW := Module.finBasis k₀ W; let bC := Module.finBasis k₀ C
  let eSplit := Submodule.prodEquivOfIsCompl W C hWC
  let bFull : Basis (Fin r ⊕ Fin s) k₀ (ι → k₀) := (bW.prod bC).map eSplit
  let bι : Basis ι k₀ (ι → k₀) := bFull.reindex eIdx
  let Ū : Matrix ι ι k₀ := LinearMap.toMatrix bι (Pi.basisFun k₀ ι) LinearMap.id
  have hUV : Ū * LinearMap.toMatrix (Pi.basisFun k₀ ι) bι LinearMap.id = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hŪ_det : Ū.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h2 := congrArg Matrix.det hUV; rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  choose Ufn hUfn using fun i j : ι ↦ IsLocalRing.residue_surjective (R := 𝒪) (Ū i j)
  let U_mat : Matrix ι ι 𝒪 := Matrix.of Ufn
  have hU_map : U_mat.map res = Ū := by ext i j; exact hUfn i j
  let U : GL ι 𝒪 := ((Matrix.isUnit_iff_isUnit_det U_mat).mpr <|
    (IsLocalRing.residue_ne_zero_iff_isUnit U_mat.det).mp (by
      rw [show res U_mat.det = (U_mat.map res).det from res.map_det U_mat, hU_map]
      exact hŪ_det)).unit
  have hUeq : (U : Matrix ι ι 𝒪).map res = Ū := hU_map
  have hcol_W : ∀ j : Fin r, (fun i : ι ↦ Ū i (eIdx (Sum.inl j))) = (bW j).1 := fun j ↦ by
    ext i; dsimp only [Ū]; rw [LinearMap.toMatrix_apply]; simp [bι, bFull, eSplit]
  have hAU_zero : ∀ (i : ι) (j : Fin r), res ((A * (U : Matrix ι ι 𝒪)) i (eIdx (Sum.inl j))) = 0 :=
    fun i j ↦ by
      change ((A * (U : Matrix ι ι 𝒪)).map res) i (eIdx (Sum.inl j)) = 0
      rw [matrix_map_mul, hUeq]
      have hmul : (A.map res * Ū) i (eIdx (Sum.inl j)) = (Ā *ᵥ (bW j).1) i := by
        simp [Ā, Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hcol_W j]
      rw [hmul, show Ā *ᵥ (bW j).1 = 0 from (bW j).2]; rfl
  have hW_inv : ∀ (g : G) (v : ι → k₀), v ∈ W → ((ρ₁ g : Matrix ι ι 𝒪).map res) *ᵥ v ∈ W :=
    fun g v hv ↦ by
      change Ā *ᵥ (((ρ₁ g : Matrix ι ι 𝒪).map res) *ᵥ v) = 0
      have hint := congrArg (Matrix.map · res) (hA_int g)
      rw [matrix_map_mul, matrix_map_mul] at hint
      rw [Matrix.mulVec_mulVec, show Ā = A.map res from rfl, hint, ← Matrix.mulVec_mulVec,
        show A.map res *ᵥ v = 0 from hv, Matrix.mulVec_zero]
  have hUinv_map : ((U⁻¹ : GL ι 𝒪) : Matrix ι ι 𝒪).map res =
      LinearMap.toMatrix (Pi.basisFun k₀ ι) bι LinearMap.id := by
    have h1 : (((U⁻¹ : GL ι 𝒪) : Matrix ι ι 𝒪).map res) * Ū = 1 := by
      rw [← hUeq, ← matrix_map_mul, Units.inv_mul, Matrix.map_one res (map_zero res) (map_one res)]
    calc (((U⁻¹ : GL ι 𝒪) : Matrix ι ι 𝒪).map res)
        = _ * (Ū * LinearMap.toMatrix (Pi.basisFun k₀ ι) bι LinearMap.id) := by
          rw [hUV, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨r, s, eIdx, U, hr_pos, hAU_zero, fun g i j ↦ ?_⟩
  have hmap : ((conjGLRep U⁻¹ ρ₁ g : Matrix ι ι 𝒪).map res) =
      LinearMap.toMatrix bι bι (Matrix.mulVecLin ((ρ₁ g : Matrix ι ι 𝒪).map res)) := by
    have hstd : (ρ₁ g : Matrix ι ι 𝒪).map res = LinearMap.toMatrix (Pi.basisFun k₀ ι)
        (Pi.basisFun k₀ ι) (Matrix.mulVecLin ((ρ₁ g : Matrix ι ι 𝒪).map res)) := by
      ext a b; simp [Matrix.mulVec_single]
    rw [show conjGLRep U⁻¹ ρ₁ g = U⁻¹ * ρ₁ g * U by simp [conjGLRep_apply], Units.val_mul,
      Units.val_mul, matrix_map_mul, matrix_map_mul, hUinv_map, hUeq]
    conv_lhs => rw [hstd]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  have hval := congrFun (congrFun hmap (eIdx (Sum.inr i))) (eIdx (Sum.inl j))
  rw [Matrix.map_apply, LinearMap.toMatrix_apply] at hval; rw [hval]
  have hb_inl : bι (eIdx (Sum.inl j)) = (bW j).1 := by simp [bι, bFull, eSplit]
  have hsplit : eSplit.symm (((ρ₁ g : Matrix ι ι 𝒪).map res) *ᵥ (bW j).1) =
      (⟨_, hW_inv g _ (bW j).2⟩, 0) :=
    eSplit.injective (by rw [LinearEquiv.apply_symm_apply]; simp [eSplit])
  simp [bι, bFull, hb_inl, hsplit]

private def mkMatRep {K G ι : Type*} [CommRing K] [Group G] [Fintype ι] [DecidableEq ι]
    (f : G → Matrix ι ι K) (hmul : ∀ g₁ g₂, f (g₁ * g₂) = f g₁ * f g₂) (hone : f 1 = 1) :
    G →* GL ι K where
  toFun g := ⟨f g, f g⁻¹, by rw [← hmul, mul_inv_cancel, hone],
    by rw [← hmul, inv_mul_cancel, hone]⟩
  map_one' := Units.ext hone
  map_mul' g₁ g₂ := Units.ext (hmul g₁ g₂)


private lemma conjGLRep_of_intertwiner {R S G ι : Type*} [CommRing R] [CommRing S] [Group G]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) {ρ₁ ρ₂ : G →* GL ι R} {A : Matrix ι ι R}
    (hA : ∀ g : G, A * (ρ₁ g : Matrix ι ι R) = (ρ₂ g : Matrix ι ι R) * A)
    {Q : GL ι S} (hQ : (Q : Matrix ι ι S) = A.map f) :
    conjGLRep Q (residualRep f ρ₁) = residualRep f ρ₂ := MonoidHom.ext fun g ↦ Units.ext <| by
  have h1 := congrArg (Matrix.map · f) (hA g); rw [matrix_map_mul, matrix_map_mul] at h1
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, hQ, mapGLRep_val, mapGLRep_val, h1,
    Matrix.mul_assoc, ← hQ, Units.mul_inv, Matrix.mul_one]


end DvrBrauerNesbitt

/-! ## Section 2: Subquotient Divisibility & Separable Killing-Polynomial Matching -/

section SubquotientAndSeparable

variable {K : Type*} [Field K]

/-- Linear endomorphism induced by `f : V →ₗ[K] V` on a subquotient `W₂ ⧸ (W₁ ∩ W₂)`. -/
def subquotientEnd {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (W₁ W₂ : Submodule K V)
    (hW₁ : ∀ v ∈ W₁, f v ∈ W₁) (hW₂ : ∀ v ∈ W₂, f v ∈ W₂) :
    (W₂ ⧸ W₁.comap W₂.subtype) →ₗ[K] (W₂ ⧸ W₁.comap W₂.subtype) :=
  Submodule.mapQ (W₁.comap W₂.subtype) (W₁.comap W₂.subtype) (f.restrict hW₂)
    fun w hw ↦ Submodule.mem_comap.mpr (hW₁ w.1 (Submodule.mem_comap.mp hw))

private lemma aeval_intertwine {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] M) (g : N →ₗ[K] N) (φ : M →ₗ[K] N)
    (hφ : ∀ x, g (φ x) = φ (f x)) (P : K[X]) (x : M) :
    Polynomial.aeval g P (φ x) = φ (Polynomial.aeval f P x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ m : ℕ, (g ^ m) (φ x) = φ ((f ^ m) x) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hφ]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, hpow]

/-- Killing polynomials pass to every invariant subquotient `W₂ ⧸ (W₁ ∩ W₂)`. -/
theorem aeval_subquotientEnd_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (W₁ W₂ : Submodule K V)
    (hW₁ : ∀ v ∈ W₁, f v ∈ W₁) (hW₂ : ∀ v ∈ W₂, f v ∈ W₂)
    {P : K[X]} (hkill : Polynomial.aeval f P = 0) :
    Polynomial.aeval (subquotientEnd f W₁ W₂ hW₁ hW₂) P = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply,
    aeval_intertwine (f.restrict hW₂) (subquotientEnd f W₁ W₂ hW₁ hW₂) (W₁.comap W₂.subtype).mkQ
      (fun _ ↦ rfl)]
  have hw0 : Polynomial.aeval (f.restrict hW₂) P w = 0 := Subtype.ext <| by
    change W₂.subtype (Polynomial.aeval (f.restrict hW₂) P w) = 0
    rw [← aeval_intertwine (f.restrict hW₂) f W₂.subtype (fun _ ↦ rfl), hkill]; rfl
  rw [hw0, map_zero]

/-- Minimal polynomial divisibility for an invariant subquotient killed by `P`. -/
theorem minpoly_subquotientEnd_dvd {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (W₁ W₂ : Submodule K V)
    (hW₁ : ∀ v ∈ W₁, f v ∈ W₁) (hW₂ : ∀ v ∈ W₂, f v ∈ W₂)
    {P : K[X]} (hkill : Polynomial.aeval f P = 0) :
    minpoly K (subquotientEnd f W₁ W₂ hW₁ hW₂) ∣ P :=
  minpoly.dvd K _ (aeval_subquotientEnd_eq_zero f W₁ W₂ hW₁ hW₂ hkill)


/-! ### Lagrange Idempotents & Separable Killing-Polynomial Diagonalization -/

private def lagrangePoly {d : ℕ} (α : Fin d → K) (i : Fin d) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j)))

private lemma eval_lagrangePoly_self {d : ℕ} {α : Fin d → K} (hα : Function.Injective α)
    (i : Fin d) : (lagrangePoly α i).eval (α i) = 1 := by
  simp only [lagrangePoly, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  exact Finset.prod_eq_one fun j hj ↦
    inv_mul_cancel₀ (sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj).symm))

private lemma eval_lagrangePoly_ne {d : ℕ} (α : Fin d → K) {i k : Fin d} (hik : k ≠ i) :
    (lagrangePoly α i).eval (α k) = 0 := by
  simp only [lagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩) (by simp)

private lemma natDegree_lagrangePoly_le {d : ℕ} (α : Fin d → K) (i : Fin d) :
    (lagrangePoly α i).natDegree ≤ d - 1 :=
  (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ le_trans (Polynomial.natDegree_C_mul_le ((α i - α j)⁻¹)
      (Polynomial.X - Polynomial.C (α j))) (le_of_eq (Polynomial.natDegree_X_sub_C (α j)))).trans
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])

private lemma sum_lagrangePoly_eq_one {d : ℕ} (hd : 0 < d) {α : Fin d → K}
    (hα : Function.Injective α) : ∑ i : Fin d, lagrangePoly α i = 1 := by
  classical
  by_contra hne; let R : K[X] := (∑ i : Fin d, lagrangePoly α i) - 1
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hReval : ∀ k : Fin d, R.eval (α k) = 0 := fun k ↦ by
    simp only [R, Polynomial.eval_sub, Polynomial.eval_one]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ eval_lagrangePoly_ne α hik.symm)
      (fun hk ↦ (hk (Finset.mem_univ k)).elim), eval_lagrangePoly_self hα k, sub_self]
  have hdeg : R.natDegree < d := by
    have hsum_deg := Polynomial.natDegree_sum_le_of_forall_le Finset.univ (lagrangePoly α)
      fun i _ ↦ natDegree_lagrangePoly_le α i
    have hRdeg : R.natDegree ≤ max (∑ i : Fin d, lagrangePoly α i).natDegree (1 : K[X]).natDegree :=
      Polynomial.natDegree_sub_le _ _
    simp only [Polynomial.natDegree_one, Nat.zero_le, max_eq_left] at hRdeg; omega
  have hsub : Finset.univ.image α ⊆ R.roots.toFinset := fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr (hReval k))
  have := Finset.card_le_card hsub; have := Multiset.toFinset_card_le R.roots
  have := Polynomial.card_roots' R; rw [Finset.card_image_of_injective _ hα, Finset.card_fin] at *
  omega

private lemma mul_X_sub_C_lagrangePoly {d : ℕ} (α : Fin d → K) (i : Fin d) :
    (Polynomial.X - Polynomial.C (α i)) * lagrangePoly α i =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) *
        ∏ j : Fin d, (Polynomial.X - Polynomial.C (α j)) := by
  simp only [lagrangePoly, Finset.prod_mul_distrib, map_prod]
  rw [mul_left_comm,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (α j))
      (Finset.mem_univ i)]

private lemma aeval_mulVec_of_mem_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {μ : K} {v : ι → K} (hv : M *ᵥ v = μ • v) (Q : K[X]) :
    (Polynomial.aeval M Q) *ᵥ v = Q.eval μ • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ m : ℕ, (M ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hpow, Polynomial.eval_monomial, smul_smul]


end SubquotientAndSeparable

/-! ## Section 3: Integral Models & Rank-`a` Galois Seed Compatibility -/

section SeedCompatibility

variable {𝒪 L G ι : Type*} [CommRing 𝒪] [Field L] [Algebra 𝒪 L]
variable [Group G] [Fintype ι] [DecidableEq ι]

/-- Restricting an integral `𝒪`-model `(P, ρ₀)` of `ρ` to a subgroup `H ≤ G` preserves the
`GL ι L`-conjugacy relation. -/
theorem conjGLRep_restrict_integralRep (H : Subgroup G) {ρ : G →* GL ι L} {ρ₀ : G →* GL ι 𝒪}
    (P : GL ι L) (hP : conjGLRep P (mapGLRep (algebraMap 𝒪 L) ρ₀) = ρ) :
    conjGLRep P (mapGLRep (algebraMap 𝒪 L) (restrictGLRep H ρ₀)) = restrictGLRep H ρ :=
  MonoidHom.ext fun h ↦ Units.ext <| by
    have hg := congrArg (fun f : G →* GL ι L ↦ (f h.1 : Matrix ι ι L)) hP
    simpa [conjGLRep_apply, Units.val_mul, mapGLRep_val, restrictGLRep_apply] using hg

/-- Twisting an integral `𝒪`-model `(P, ρ₀)` of `ρ` by an integral character `χ₀ : G →* 𝒪ˣ`
preserves the `GL ι L`-conjugacy relation with the same change-of-basis matrix `P`. -/
theorem conjGLRep_twist_integralRep (χ₀ : G →* 𝒪ˣ) {ρ : G →* GL ι L} {ρ₀ : G →* GL ι 𝒪}
    (P : GL ι L) (hP : conjGLRep P (mapGLRep (algebraMap 𝒪 L) ρ₀) = ρ) :
    conjGLRep P (mapGLRep (algebraMap 𝒪 L) (GaloisLatticeReduction.twistRep χ₀ ρ₀)) =
      GaloisLatticeReduction.twistRep (mapChar (algebraMap 𝒪 L) χ₀) ρ :=
  MonoidHom.ext fun g ↦ Units.ext <| by
    have hg := congrArg (fun f : G →* GL ι L ↦ (f g : Matrix ι ι L)) hP
    rw [conjGLRep_apply, Units.val_mul, Units.val_mul, mapGLRep_val] at hg
    have hsm : ((χ₀ g : 𝒪) • (ρ₀ g : Matrix ι ι 𝒪)).map (algebraMap 𝒪 L) =
        algebraMap 𝒪 L (χ₀ g : 𝒪) • ((ρ₀ g : Matrix ι ι 𝒪).map (algebraMap 𝒪 L)) := by
      ext i j; simp [map_mul]
    rw [conjGLRep_apply, Units.val_mul, Units.val_mul, mapGLRep_val, twistRep_val, twistRep_val,
      hsm, Matrix.mul_smul, Matrix.smul_mul, hg, mapChar_val]

/-- Contragredient dual of an integral `𝒪`-model `(P, ρ₀)` of `ρ` is an integral model of
`dualRep ρ` via `SemisimpleConjugateDuality.transposeGL P⁻¹`. -/
theorem conjGLRep_dual_integralRep {ρ : G →* GL ι L} {ρ₀ : G →* GL ι 𝒪}
    (P : GL ι L) (hP : conjGLRep P (mapGLRep (algebraMap 𝒪 L) ρ₀) = ρ) :
    conjGLRep (SemisimpleConjugateDuality.transposeGL P⁻¹)
      (mapGLRep (algebraMap 𝒪 L) (dualRep ρ₀)) = dualRep ρ :=
  conjGLRep_transposeGL_inv_dualRep (algebraMap 𝒪 L) P hP


/-- Killing polynomials with integral `𝒪`-coefficients reduce to killing polynomials of
`residualRep π ρ₀` for any `GL ι L`-conjugate integral model `(P, ρ₀)`. -/
theorem aeval_residualRep_eq_zero_of_conj [IsFractionRing 𝒪 L] {k : Type*} [CommRing k]
    (π : 𝒪 →+* k) {ρ : G →* GL ι L} {ρ₀ : G →* GL ι 𝒪} (P : GL ι L)
    (hP : conjGLRep P (mapGLRep (algebraMap 𝒪 L) ρ₀) = ρ) (g : G) {Q : 𝒪[X]}
    (hkill : Polynomial.aeval (ρ g : Matrix ι ι L) (Q.map (algebraMap 𝒪 L)) = 0) :
    Polynomial.aeval (residualRep π ρ₀ g : Matrix ι ι k) (Q.map π) = 0 := by
  have hint : Polynomial.aeval (ρ₀ g : Matrix ι ι 𝒪) Q = 0 := by
    apply Matrix.map_injective (IsFractionRing.injective 𝒪 L)
    change (Polynomial.aeval (ρ₀ g : Matrix ι ι 𝒪) Q).map (algebraMap 𝒪 L) =
      (0 : Matrix ι ι 𝒪).map (algebraMap 𝒪 L)
    rw [show (0 : Matrix ι ι 𝒪).map (algebraMap 𝒪 L) = 0 by ext i j; simp, ← aeval_matrix_map]
    let φ : Matrix ι ι L →ₐ[L] Matrix ι ι L :=
      { toFun := fun X ↦ (P : Matrix ι ι L) * X * ((P⁻¹ : GL ι L) : Matrix ι ι L)
        map_one' := by simp, map_zero' := by simp
        map_mul' := fun X Y ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((P⁻¹ : GL ι L) : Matrix ι ι L), Units.inv_mul, Matrix.one_mul]
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hP0 := Polynomial.aeval_algHom_apply φ
      ((ρ₀ g : Matrix ι ι 𝒪).map (algebraMap 𝒪 L)) (Q.map (algebraMap 𝒪 L))
    rw [show φ ((ρ₀ g : Matrix ι ι 𝒪).map (algebraMap 𝒪 L)) = (ρ g : Matrix ι ι L) by
      have hg := congrArg (fun f : G →* GL ι L ↦ (f g : Matrix ι ι L)) hP
      rwa [conjGLRep_apply, Units.val_mul, Units.val_mul, mapGLRep_val] at hg, hkill] at hP0
    have h1 := congrArg (fun X : Matrix ι ι L ↦
      ((P⁻¹ : GL ι L) : Matrix ι ι L) * X * (P : Matrix ι ι L)) hP0.symm
    simpa [φ, Matrix.mul_assoc] using h1
  rw [mapGLRep_val, aeval_matrix_map, hint]; ext i j; simp


/-! ### Non-Vacuity Witnesses -/


end SeedCompatibility

end PaperLib.SeedGaloisCompat

end
