module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.ResidualTangentParity

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Ribet Congruence Descent, Non-Split Extensions, and Polarized Involution Parity

Canonical textbook algebraic theory of residual Galois extensions, Ribet's lemma for integral
congruence-depth descent, polarized congruence descent into `H¹(G, ad⁺(ρ̄))`, and exact
odd-multiplier complex-conjugation parity formulas on `ad⁺(J)`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `homMatrixRep`, `blockUpperTriangularGL`, `unipotentBlockUnit`: `Hom(ρ₂, ρ₁)` representation,
  block upper-triangular matrix extensions, and unipotent shear matrices.
* `ribetCocycleOfCongruenceDepth`, `polarizedCongruenceCocycle`, `trivialPolarizedDeformation`:
  mod-`ϖ` 1-cocycles from integral off-diagonal and polarized congruences, and the trivial
  polarized first-order deformation.
* `cEvenPolarizedAdjoint`, `cOddPolarizedAdjoint`: `+1` and `-1` complex-conjugation eigenspaces
  inside `polarizedAdjointPlus J`.

## Main results

* `blockUpperTriangularGL_splits_iff_H1_eq_zero`, `H1π_ne_zero_of_no_invariant_block_complement`:
  cohomological splitting criterion in `H¹(G, Hom(ρ₂, ρ₁))`.
* `ribet_descent_step_of_H1_eq_zero`, `ribet_nonzero_H1_of_maximal_congruence_depth`: Ribet's
  lemma for integral off-diagonal congruence-depth descent.
* `isConjugateSelfDual_residualRep`, `polarizedDeformationEquivCocycles₁_trivial`,
  `polarized_congruence_descent_to_H1_plus`, `polarized_congruence_non_trivial_deformation`,
  `ne_zero_plus_or_minus_of_H1_adjoint_ne_zero`: polarized congruence descent into
  `H¹(G, ad⁺(ρ̄))`, non-trivial first-order deformations, and parity dichotomy.
* `isCompl_cEven_cOdd_polarizedAdjoint`, `cEvenPolarizedAdjointEquivEnd`,
  `finrank_cEven_cOdd_polarizedAdjoint_odd_multiplier`: exact odd-multiplier complex-conjugation
  eigenspace dimensions `dim (ad⁺)^{c=+1} = m²` and `dim (ad⁺)^{c=-1} = m(m ∓ 1)`.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065, MR0419403.
* J. Bellaïche, *À propos d'un lemme de Ribet*, Rend. Semin. Mat. Univ. Padova **109** (2003),
  45--62, MR1997985.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
-/

public section

noncomputable section

namespace PaperLib.RibetCongruenceDescent

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
  PaperLib.ResidualTangentParity

universe u

private lemma matrix_map_add {A B α β : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (M N : Matrix α β A) : (M + N).map π = M.map π + N.map π := by ext i j; simp

private lemma matrix_map_sub {A B α β : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (M N : Matrix α β A) : (M - N).map π = M.map π - N.map π := by ext i j; simp

private lemma matrix_map_zero {A B α β : Type*} [CommRing A] [CommRing B] (π : A →+* B) :
    (0 : Matrix α β A).map π = 0 := by ext i j; simp

private lemma matrix_map_smul {A B α β : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (c : A) (M : Matrix α β A) : (c • M).map π = π c • M.map π := by ext i j; simp

private lemma matrix_map_mul {A B α β γ : Type*} [CommRing A] [CommRing B] [Fintype β]
    (π : A →+* B) (M : Matrix α β A) (N : Matrix β γ A) :
    (M * N).map π = M.map π * N.map π := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_transpose {A B α β : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (M : Matrix α β A) : (Mᵀ).map π = (M.map π)ᵀ := by ext i j; simp

private lemma toBlocks₁₂_fromBlocks {A ι₁ ι₂ : Type*} (M₁₁ : Matrix ι₁ ι₁ A)
    (M₁₂ : Matrix ι₁ ι₂ A) (M₂₁ : Matrix ι₂ ι₁ A) (M₂₂ : Matrix ι₂ ι₂ A) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toBlocks₁₂ = M₁₂ := by ext i j; rfl

private lemma gl_mul_inv_aux {A G ι : Type*} [CommRing A] [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι A) (g : G) : (ρ g : Matrix ι ι A) * (ρ g⁻¹ : Matrix ι ι A) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

private lemma gl_inv_mul_aux {A G ι : Type*} [CommRing A] [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι A) (g : G) : (ρ g⁻¹ : Matrix ι ι A) * (ρ g : Matrix ι ι A) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

private lemma dotProduct_transpose_mulVec {K ι : Type*} [CommRing K] [Fintype ι]
    (u w : ι → K) (Z : Matrix ι ι K) :
    dotProduct u (Zᵀ *ᵥ w) = dotProduct (Z *ᵥ u) w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-! ### Section 1: `Hom(ρ₂, ρ₁)` Extensions & Cohomological Splitting Criterion -/

section RibetExtensions

variable {R G ι₁ ι₂ : Type u} [CommRing R] [Group G]
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- The `Hom(ρ₂, ρ₁)` matrix representation `(g, B) ↦ ρ₁(g) * B * ρ₂(g)⁻¹` on `Matrix ι₁ ι₂ R`. -/
def homMatrixRep (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) :
    Representation R G (Matrix ι₁ ι₂ R) where
  toFun g :=
    { toFun := fun B ↦ (ρ₁ g : Matrix ι₁ ι₁ R) * B * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R)
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c B ↦ by simp }
  map_one' := by ext B i j; simp
  map_mul' g₁ g₂ := by
    ext B i j
    change ((ρ₁ (g₁ * g₂) : Matrix ι₁ ι₁ R) * B * (ρ₂ (g₁ * g₂)⁻¹ : Matrix ι₂ ι₂ R)) i j =
      ((ρ₁ g₁ : Matrix ι₁ ι₁ R) * ((ρ₁ g₂ : Matrix ι₁ ι₁ R) * B * (ρ₂ g₂⁻¹ : Matrix ι₂ ι₂ R)) *
        (ρ₂ g₁⁻¹ : Matrix ι₂ ι₂ R)) i j
    rw [map_mul, _root_.mul_inv_rev, map_mul, Units.val_mul, Units.val_mul]
    simp [Matrix.mul_assoc]

/-- Explicit matrix formula for `homMatrixRep ρ₁ ρ₂ g B`. -/
@[simp]
lemma homMatrixRep_apply (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G)
    (B : Matrix ι₁ ι₂ R) :
    homMatrixRep ρ₁ ρ₂ g B = (ρ₁ g : Matrix ι₁ ι₁ R) * B * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) := by rfl

/-- Block upper-triangular matrix extension `g ↦ [[ρ₁(g), φ(g) ρ₂(g)], [0, ρ₂(g)]]` attached to a
1-cocycle `φ ∈ Z¹(G, Hom(ρ₂, ρ₁))`. -/
def blockUpperTriangularGL (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R)
    (φ : groupCohomology.cocycles₁ (Rep.of (homMatrixRep ρ₁ ρ₂))) :
    G →* GL (ι₁ ⊕ ι₂) R where
  toFun g :=
    ⟨Matrix.fromBlocks (ρ₁ g : Matrix ι₁ ι₁ R) (φ.1 g * (ρ₂ g : Matrix ι₂ ι₂ R))
       0 (ρ₂ g : Matrix ι₂ ι₂ R),
     Matrix.fromBlocks (ρ₁ g⁻¹ : Matrix ι₁ ι₁ R) (-((ρ₁ g⁻¹ : Matrix ι₁ ι₁ R) * φ.1 g))
       0 (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R),
     by
       rw [Matrix.fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc (ρ₁ g : Matrix ι₁ ι₁ R),
         gl_mul_inv_aux, Matrix.mul_assoc (φ.1 g) (ρ₂ g : Matrix ι₂ ι₂ R) (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R),
         gl_mul_inv_aux]
       simp [Matrix.fromBlocks_one],
     by
       rw [Matrix.fromBlocks_multiply, Matrix.neg_mul, ← Matrix.mul_assoc (ρ₁ g⁻¹ : Matrix ι₁ ι₁ R),
         gl_inv_mul_aux, gl_inv_mul_aux, Matrix.mul_assoc (ρ₁ g⁻¹ : Matrix ι₁ ι₁ R)]
       simp [Matrix.fromBlocks_one]⟩
  map_one' := by
    have hφ1 : φ.1 1 = 0 := by
      have h := (groupCohomology.mem_cocycles₁_iff φ.1).mp φ.2 1 1
      simp only [mul_one, map_one, one_apply_eq_self, left_eq_add] at h
      exact h
    refine Units.ext ?_
    change Matrix.fromBlocks (ρ₁ 1 : Matrix ι₁ ι₁ R) (φ.1 1 * (ρ₂ 1 : Matrix ι₂ ι₂ R))
      0 (ρ₂ 1 : Matrix ι₂ ι₂ R) = 1
    rw [map_one, map_one, Units.val_one, Units.val_one, hφ1, Matrix.zero_mul,
      Matrix.fromBlocks_one]
  map_mul' g₁ g₂ := by
    have hφ := (groupCohomology.mem_cocycles₁_iff φ.1).mp φ.2 g₁ g₂
    change φ.1 (g₁ * g₂) = (ρ₁ g₁ : Matrix ι₁ ι₁ R) * φ.1 g₂ * (ρ₂ g₁⁻¹ : Matrix ι₂ ι₂ R) +
      φ.1 g₁ at hφ
    refine Units.ext ?_
    change Matrix.fromBlocks (ρ₁ (g₁ * g₂) : Matrix ι₁ ι₁ R)
        (φ.1 (g₁ * g₂) * (ρ₂ (g₁ * g₂) : Matrix ι₂ ι₂ R)) 0 (ρ₂ (g₁ * g₂) : Matrix ι₂ ι₂ R) =
      Matrix.fromBlocks (ρ₁ g₁ : Matrix ι₁ ι₁ R) (φ.1 g₁ * (ρ₂ g₁ : Matrix ι₂ ι₂ R))
        0 (ρ₂ g₁ : Matrix ι₂ ι₂ R) *
      Matrix.fromBlocks (ρ₁ g₂ : Matrix ι₁ ι₁ R) (φ.1 g₂ * (ρ₂ g₂ : Matrix ι₂ ι₂ R))
        0 (ρ₂ g₂ : Matrix ι₂ ι₂ R)
    rw [Matrix.fromBlocks_multiply]
    simp only [map_mul, Units.val_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    rw [hφ, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ₂ g₁⁻¹ : Matrix ι₂ ι₂ R) (ρ₂ g₁ : Matrix ι₂ ι₂ R), gl_inv_mul_aux,
      Matrix.one_mul]

/-- Explicit block-matrix formula for `blockUpperTriangularGL ρ₁ ρ₂ φ g`. -/
@[simp]
lemma blockUpperTriangularGL_val (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R)
    (φ : groupCohomology.cocycles₁ (Rep.of (homMatrixRep ρ₁ ρ₂))) (g : G) :
    (blockUpperTriangularGL ρ₁ ρ₂ φ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks (ρ₁ g : Matrix ι₁ ι₁ R) (φ.1 g * (ρ₂ g : Matrix ι₂ ι₂ R))
        0 (ρ₂ g : Matrix ι₂ ι₂ R) := by rfl

/-- Unipotent block shear unit `[[1, X], [0, 1]] ∈ GL (ι₁ ⊕ ι₂) R`. -/
def unipotentBlockUnit (X : Matrix ι₁ ι₂ R) : GL (ι₁ ⊕ ι₂) R where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Explicit matrix value of `unipotentBlockUnit X`. -/
@[simp]
lemma unipotentBlockUnit_val (X : Matrix ι₁ ι₂ R) :
    (unipotentBlockUnit X : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) = Matrix.fromBlocks 1 X 0 1 := by rfl

private lemma unipotentBlockUnit_inv_val (X : Matrix ι₁ ι₂ R) :
    (((unipotentBlockUnit X)⁻¹ : GL (ι₁ ⊕ ι₂) R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks 1 (-X) 0 1 := rfl

/-- **Splitting Criterion in `H¹(G, Hom(ρ₂, ρ₁))`**: the block upper-triangular extension
`blockUpperTriangularGL ρ₁ ρ₂ φ` is unipotently conjugate to `directSumRep ρ₁ ρ₂` iff the
cohomology class of `φ` vanishes in `H¹(G, Hom(ρ₂, ρ₁))`. -/
theorem blockUpperTriangularGL_splits_iff_H1_eq_zero (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R)
    (φ : groupCohomology.cocycles₁ (Rep.of (homMatrixRep ρ₁ ρ₂))) :
    (∃ X : Matrix ι₁ ι₂ R,
        conjGLRep (unipotentBlockUnit X) (blockUpperTriangularGL ρ₁ ρ₂ φ) =
          directSumRep ρ₁ ρ₂) ↔
      groupCohomology.H1π (Rep.of (homMatrixRep ρ₁ ρ₂)) φ = 0 := by
  rw [groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, funext fun g ↦ ?_⟩
    have hg := congrArg (fun u : GL (ι₁ ⊕ ι₂) R ↦ (u : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R).toBlocks₁₂)
      (congrFun (congrArg DFunLike.coe hX) g)
    rw [conjGLRep_apply, Units.val_mul, Units.val_mul, unipotentBlockUnit_val,
      unipotentBlockUnit_inv_val, blockUpperTriangularGL_val, directSumRep_val] at hg
    simp only [Matrix.fromBlocks_multiply, toBlocks₁₂_fromBlocks, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg] at hg
    have hmul := congrArg (· * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R)) hg
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_assoc, gl_mul_inv_aux,
      Matrix.mul_one] at hmul
    change (ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) - X = φ.1 g
    have h1 : -((ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R)) + (φ.1 g + X) = 0 := by
      simpa [← Matrix.mul_assoc, add_assoc] using hmul
    calc (ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) - X
        = (ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) - X +
            (-((ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R)) + (φ.1 g + X)) := by
          rw [h1, add_zero]
      _ = φ.1 g := by abel
  · rintro ⟨X, hX⟩
    refine ⟨X, MonoidHom.ext fun g ↦ Units.ext ?_⟩
    have hXg := congrFun hX g
    change (ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) - X = φ.1 g at hXg
    rw [conjGLRep_apply, Units.val_mul, Units.val_mul, unipotentBlockUnit_val,
      unipotentBlockUnit_inv_val, blockUpperTriangularGL_val, directSumRep_val]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, neg_zero]
    congr 1
    rw [← hXg, Matrix.sub_mul, Matrix.mul_assoc, gl_inv_mul_aux, Matrix.mul_one]
    abel

/-- **Non-Split Extension Produces Nonzero `H¹` Class**: if there is no graph-complement matrix
`S : Matrix ι₁ ι₂ R` satisfying `ρ₁(g) S + φ(g) ρ₂(g) = S ρ₂(g)` for all `g : G`, then
`H1π φ ≠ 0` in `H¹(G, Hom(ρ₂, ρ₁))`. -/
theorem H1π_ne_zero_of_no_invariant_block_complement (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R)
    (φ : groupCohomology.cocycles₁ (Rep.of (homMatrixRep ρ₁ ρ₂)))
    (hns : ¬ ∃ S : Matrix ι₁ ι₂ R, ∀ g : G,
      (ρ₁ g : Matrix ι₁ ι₁ R) * S + φ.1 g * (ρ₂ g : Matrix ι₂ ι₂ R) =
        S * (ρ₂ g : Matrix ι₂ ι₂ R)) :
    groupCohomology.H1π (Rep.of (homMatrixRep ρ₁ ρ₂)) φ ≠ 0 := by
  intro h0
  obtain ⟨X, hX⟩ := (groupCohomology.H1π_eq_zero_iff φ).mp h0
  refine hns ⟨-X, fun g ↦ ?_⟩
  have hXg := congrFun hX g
  change (ρ₁ g : Matrix ι₁ ι₁ R) * X * (ρ₂ g⁻¹ : Matrix ι₂ ι₂ R) - X = φ.1 g at hXg
  rw [← hXg, Matrix.sub_mul, Matrix.mul_assoc, gl_inv_mul_aux, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul]
  abel

end RibetExtensions

/-! ### Section 2: Ribet Congruence-Depth Descent & Polarized Congruence Cocycles -/

section RibetDescent

variable {𝒪 K G ι₁ ι₂ ι : Type u} [CommRing 𝒪] [IsDomain 𝒪] [Field K] [Group G]
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable [Fintype ι] [DecidableEq ι]

/-- **Ribet Extension Cocycle from Integral Congruence Depth**: given `ρ₀ : G →* GL (ι₁ ⊕ ι₂) 𝒪`
over an integral domain `𝒪` with nonzero uniformizer `ϖ` and reduction `π : 𝒪 →+* K` whose
diagonal blocks reduce mod `ϖ` to `ρb₁`, `ρb₂` and whose upper-right block equals `ϖ ^ m • B g`,
the normalized reduction `g ↦ (B g).map π * ρb₂(g)⁻¹` is a 1-cocycle in `Z¹(G, Hom(ρb₂, ρb₁))`. -/
def ribetCocycleOfCongruenceDepth {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (π : 𝒪 →+* K)
    (ρ₀ : G →* GL (ι₁ ⊕ ι₂) 𝒪) (ρb₁ : G →* GL ι₁ K) (ρb₂ : G →* GL ι₂ K)
    (h11 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁).map π =
      (ρb₁ g : Matrix ι₁ ι₁ K))
    (h22 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂).map π =
      (ρb₂ g : Matrix ι₂ ι₂ K))
    (m : ℕ) (B : G → Matrix ι₁ ι₂ 𝒪)
    (h12 : ∀ g : G, (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ = ϖ ^ m • B g) :
    groupCohomology.cocycles₁ (Rep.of (homMatrixRep ρb₁ ρb₂)) :=
  ⟨fun g ↦ (B g).map π * (ρb₂ g⁻¹ : Matrix ι₂ ι₂ K), by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g₁ g₂
    have hmul : (ρ₀ (g₁ * g₂) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ =
        (ρ₀ g₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁ *
          (ρ₀ g₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ +
        (ρ₀ g₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ *
          (ρ₀ g₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂ := by
      have h := congrArg Matrix.toBlocks₁₂
        (show (ρ₀ (g₁ * g₂) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪) =
          (ρ₀ g₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪) * (ρ₀ g₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪) by
          rw [map_mul, Units.val_mul])
      rw [← Matrix.fromBlocks_toBlocks (ρ₀ g₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪),
        ← Matrix.fromBlocks_toBlocks (ρ₀ g₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪),
        Matrix.fromBlocks_multiply, toBlocks₁₂_fromBlocks] at h
      exact h
    rw [h12 (g₁ * g₂), h12 g₁, h12 g₂, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hmul
    have hB : B (g₁ * g₂) = (ρ₀ g₁ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁ * B g₂ +
        B g₁ * (ρ₀ g₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂ := by
      ext i j; exact mul_left_cancel₀ (pow_ne_zero m hϖ) (congrFun (congrFun hmul i) j)
    have hBπ : (B (g₁ * g₂)).map π = (ρb₁ g₁ : Matrix ι₁ ι₁ K) * (B g₂).map π +
        (B g₁).map π * (ρb₂ g₂ : Matrix ι₂ ι₂ K) := by
      have hmap := congrArg (Matrix.map · π) hB
      rw [matrix_map_add, matrix_map_mul, matrix_map_mul, h11 g₁, h22 g₂] at hmap; exact hmap
    change (B (g₁ * g₂)).map π * (ρb₂ (g₁ * g₂)⁻¹ : Matrix ι₂ ι₂ K) =
      (ρb₁ g₁ : Matrix ι₁ ι₁ K) * ((B g₂).map π * (ρb₂ g₂⁻¹ : Matrix ι₂ ι₂ K)) *
        (ρb₂ g₁⁻¹ : Matrix ι₂ ι₂ K) + (B g₁).map π * (ρb₂ g₁⁻¹ : Matrix ι₂ ι₂ K)
    rw [hBπ, Matrix.add_mul, _root_.mul_inv_rev, map_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρb₂ g₂ : Matrix ι₂ ι₂ K) (ρb₂ g₂⁻¹ : Matrix ι₂ ι₂ K), gl_mul_inv_aux,
      Matrix.one_mul]⟩

/-- **Ribet Unipotent Descent Step**: if `ribetCocycleOfCongruenceDepth` vanishes in
`H¹(G, Hom(ρb₂, ρb₁))` (`m ≥ 1`, `π` surjective, `∀ x, π x = 0 ↔ ϖ ∣ x`), then there exists
`X0 : Matrix ι₁ ι₂ 𝒪` whose unipotent conjugate `conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀`
has `(1, 2)`-block divisible by `ϖ ^ (m + 1)`. -/
theorem ribet_descent_step_of_H1_eq_zero {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {π : 𝒪 →+* K}
    (hπ_surj : Function.Surjective π) (hπ_ker : ∀ x : 𝒪, π x = 0 ↔ ϖ ∣ x)
    (ρ₀ : G →* GL (ι₁ ⊕ ι₂) 𝒪) (ρb₁ : G →* GL ι₁ K) (ρb₂ : G →* GL ι₂ K)
    (h11 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁).map π =
      (ρb₁ g : Matrix ι₁ ι₁ K))
    (h22 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂).map π =
      (ρb₂ g : Matrix ι₂ ι₂ K))
    {m : ℕ} (hm : 1 ≤ m) (B : G → Matrix ι₁ ι₂ 𝒪)
    (h12 : ∀ g : G, (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ = ϖ ^ m • B g)
    (h0 : groupCohomology.H1π (Rep.of (homMatrixRep ρb₁ ρb₂))
      (ribetCocycleOfCongruenceDepth hϖ π ρ₀ ρb₁ ρb₂ h11 h22 m B h12) = 0) :
    ∃ X0 : Matrix ι₁ ι₂ 𝒪, ∀ (g : G) (i : ι₁) (j : ι₂),
      ϖ ^ (m + 1) ∣
        ((conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀ g :
          Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂) i j := by
  obtain ⟨X, hX⟩ := (groupCohomology.H1π_eq_zero_iff _).mp h0
  choose lift hlift using hπ_surj
  let X0 : Matrix ι₁ ι₂ 𝒪 := Matrix.of fun i j ↦ lift (X i j)
  have hX0_map : X0.map π = X := by ext i j; exact hlift (X i j)
  refine ⟨X0, fun g i j ↦ ?_⟩
  have hblk : ((conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀ g :
      Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂) =
      ϖ ^ m • (B g + X0 * (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂ -
        (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁ * X0) -
      ϖ ^ (2 * m) • (X0 * (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₁ * X0) := by
    have hval : (conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀ g :
        Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪) =
        Matrix.fromBlocks 1 (ϖ ^ m • X0) 0 1 *
          Matrix.fromBlocks
            (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁
            (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂
            (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₁
            (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂ *
          Matrix.fromBlocks 1 (-(ϖ ^ m • X0)) 0 1 := by
      rw [conjGLRep_apply, Units.val_mul, Units.val_mul, unipotentBlockUnit_val,
        unipotentBlockUnit_inv_val, Matrix.fromBlocks_toBlocks]
    rw [hval, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, toBlocks₁₂_fromBlocks]
    simp only [Matrix.one_mul, Matrix.mul_one, h12 g, Matrix.add_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, two_mul, smul_add, smul_sub]
    abel
  rw [hblk]
  have hπ_diff : ((B g + X0 * (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂ -
      (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁ * X0).map π) = 0 := by
    have hXg := congrFun hX g
    change (ρb₁ g : Matrix ι₁ ι₁ K) * X * (ρb₂ g⁻¹ : Matrix ι₂ ι₂ K) - X =
      (B g).map π * (ρb₂ g⁻¹ : Matrix ι₂ ι₂ K) at hXg
    have hmul := congrArg (· * (ρb₂ g : Matrix ι₂ ι₂ K)) hXg
    simp only [Matrix.sub_mul, Matrix.mul_assoc, gl_inv_mul_aux, Matrix.mul_one] at hmul
    rw [matrix_map_sub, matrix_map_add, matrix_map_mul, matrix_map_mul, hX0_map, h11 g, h22 g,
      ← hmul]
    abel
  obtain ⟨c, hc⟩ := (hπ_ker _).mp (congrFun (congrFun hπ_diff i) j)
  refine dvd_sub ⟨c, ?_⟩ (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) _)
  simp only [Matrix.smul_apply, smul_eq_mul, hc, pow_succ, mul_assoc]

/-- **Ribet's Lemma (Maximal Congruence-Depth Descent)**: if no unipotent conjugate
`unipotentBlockUnit (ϖ ^ m • X0)` raises `(1, 2)`-divisibility to `ϖ ^ (m + 1)`, then
`ribetCocycleOfCongruenceDepth` represents a **nonzero** class in `H¹(G, Hom(ρb₂, ρb₁))`. -/
theorem ribet_nonzero_H1_of_maximal_congruence_depth {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {π : 𝒪 →+* K}
    (hπ_surj : Function.Surjective π) (hπ_ker : ∀ x : 𝒪, π x = 0 ↔ ϖ ∣ x)
    (ρ₀ : G →* GL (ι₁ ⊕ ι₂) 𝒪) (ρb₁ : G →* GL ι₁ K) (ρb₂ : G →* GL ι₂ K)
    (h11 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₁).map π =
      (ρb₁ g : Matrix ι₁ ι₁ K))
    (h22 : ∀ g : G, ((ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₂₂).map π =
      (ρb₂ g : Matrix ι₂ ι₂ K))
    {m : ℕ} (hm : 1 ≤ m) (B : G → Matrix ι₁ ι₂ 𝒪)
    (h12 : ∀ g : G, (ρ₀ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂ = ϖ ^ m • B g)
    (hmax : ∀ X0 : Matrix ι₁ ι₂ 𝒪, ∃ (g : G) (i : ι₁) (j : ι₂),
      ¬ ϖ ^ (m + 1) ∣
        ((conjGLRep (unipotentBlockUnit (ϖ ^ m • X0)) ρ₀ g :
          Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝒪).toBlocks₁₂) i j) :
    groupCohomology.H1π (Rep.of (homMatrixRep ρb₁ ρb₂))
      (ribetCocycleOfCongruenceDepth hϖ π ρ₀ ρb₁ ρb₂ h11 h22 m B h12) ≠ 0 := by
  intro h0
  obtain ⟨X0, hX0⟩ := ribet_descent_step_of_H1_eq_zero hϖ hπ_surj hπ_ker ρ₀ ρb₁ ρb₂ h11 h22 hm B
    h12 h0
  obtain ⟨g, i, j, hndvd⟩ := hmax X0
  exact hndvd (hX0 g i j)

omit [IsDomain 𝒪] in
/-- Reduction of a self-dual polarized integral pairing along `π : 𝒪 →+* K`. -/
lemma isConjugateSelfDual_residualRep (π : 𝒪 →+* K) {χ₀ : G →* 𝒪ˣ} {ρ₀ : G →* GL ι 𝒪}
    {J₀ : GL ι 𝒪} (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₀ J₀) :
    IsConjugateSelfDual (MulEquiv.refl G)
      ((Units.map π.toMonoidHom).comp χ₀) (residualRep π ρ₀)
      (Units.map π.mapMatrix.toMonoidHom J₀) := by
  rw [isConjugateSelfDual_iff_pairing]
  intro g
  have h := congrArg (Matrix.map · π) ((isConjugateSelfDual_iff_pairing _ _ _ _).mp hsd g)
  rw [matrix_map_mul, matrix_map_mul, matrix_map_smul, matrix_map_transpose] at h
  simp only [mapGLRep_val, Units.coe_map, MonoidHom.coe_comp, Function.comp_apply,
    RingHom.toMonoidHom_eq_coe]
  exact h

/-- **Polarized Congruence Cocycle in `Z¹(G, ad⁺(ρ̄₀))`**: given two polarized integral
representations `ρ₀, ρ₁ : G →* GL ι 𝒪` sharing `(χ₀, J₀)` with `ρ₁(g) = (1 + ϖ ^ m • Φ g) ρ₀(g)`
(`m ≥ 1`), `g ↦ (Φ g).map π` lands in `polarizedAdjointPlus` and defines a 1-cocycle in
`Z¹(G, ad⁺(ρ̄₀))`. -/
def polarizedCongruenceCocycle {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (π : 𝒪 →+* K) (hπϖ : π ϖ = 0)
    {χ₀ : G →* 𝒪ˣ} {ρ₀ ρ₁ : G →* GL ι 𝒪} {J₀ : GL ι 𝒪}
    (hsd₀ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₀ J₀)
    (hsd₁ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₁ J₀)
    {m : ℕ} (hm : 1 ≤ m) (Φ : G → Matrix ι ι 𝒪)
    (hcong : ∀ g : G, (ρ₁ g : Matrix ι ι 𝒪) = (1 + ϖ ^ m • Φ g) * (ρ₀ g : Matrix ι ι 𝒪)) :
    groupCohomology.cocycles₁
      (Rep.of (polarizedAdjointPlusRep (residualRep π ρ₀)
        ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀)
        (isConjugateSelfDual_residualRep π hsd₀))) := by
  have hπm : π (ϖ ^ m) = 0 := by rw [map_pow, hπϖ, zero_pow (by omega)]
  have hplus : ∀ g : G, (Φ g).map π ∈
      polarizedAdjointPlus (Units.map π.mapMatrix.toMonoidHom J₀) := by
    intro g
    rw [mem_polarizedAdjointPlus_iff_pairing]
    have heq : (ρ₁ g : Matrix ι ι 𝒪)ᵀ * (J₀ : Matrix ι ι 𝒪) * (ρ₁ g : Matrix ι ι 𝒪) =
        (ρ₀ g : Matrix ι ι 𝒪)ᵀ * (J₀ : Matrix ι ι 𝒪) * (ρ₀ g : Matrix ι ι 𝒪) :=
      ((isConjugateSelfDual_iff_pairing _ _ _ _).mp hsd₁ g).trans
        ((isConjugateSelfDual_iff_pairing _ _ _ _).mp hsd₀ g).symm
    rw [hcong g, Matrix.transpose_mul] at heq
    have hcancel := congrArg
      (fun M ↦ (ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ * M * (ρ₀ g⁻¹ : Matrix ι ι 𝒪)) heq
    have hcL : (ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ * (ρ₀ g : Matrix ι ι 𝒪)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, gl_mul_inv_aux, Matrix.transpose_one]
    have hmid : (1 + ϖ ^ m • Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) * (1 + ϖ ^ m • Φ g) =
        (J₀ : Matrix ι ι 𝒪) := by
      have hL : (ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ *
          (((ρ₀ g : Matrix ι ι 𝒪)ᵀ * (1 + ϖ ^ m • Φ g)ᵀ) * (J₀ : Matrix ι ι 𝒪) *
            ((1 + ϖ ^ m • Φ g) * (ρ₀ g : Matrix ι ι 𝒪))) * (ρ₀ g⁻¹ : Matrix ι ι 𝒪) =
          (1 + ϖ ^ m • Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) * (1 + ϖ ^ m • Φ g) := by
        calc _ = ((ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ * (ρ₀ g : Matrix ι ι 𝒪)ᵀ) *
              (1 + ϖ ^ m • Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) * (1 + ϖ ^ m • Φ g) *
              ((ρ₀ g : Matrix ι ι 𝒪) * (ρ₀ g⁻¹ : Matrix ι ι 𝒪)) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hcL, gl_mul_inv_aux, Matrix.one_mul, Matrix.mul_one]
      have hR : (ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ *
          ((ρ₀ g : Matrix ι ι 𝒪)ᵀ * (J₀ : Matrix ι ι 𝒪) * (ρ₀ g : Matrix ι ι 𝒪)) *
          (ρ₀ g⁻¹ : Matrix ι ι 𝒪) = (J₀ : Matrix ι ι 𝒪) := by
        calc _ = ((ρ₀ g⁻¹ : Matrix ι ι 𝒪)ᵀ * (ρ₀ g : Matrix ι ι 𝒪)ᵀ) * (J₀ : Matrix ι ι 𝒪) *
              ((ρ₀ g : Matrix ι ι 𝒪) * (ρ₀ g⁻¹ : Matrix ι ι 𝒪)) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hcL, gl_mul_inv_aux, Matrix.one_mul, Matrix.mul_one]
      rw [hL, hR] at hcancel; exact hcancel
    have hexp : ϖ ^ m • ((Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) + (J₀ : Matrix ι ι 𝒪) * Φ g +
        ϖ ^ m • ((Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) * Φ g)) = 0 := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc] at hmid
      have hsub := sub_eq_zero.mpr hmid
      simp only [smul_add, Matrix.mul_assoc]
      calc _ = (J₀ : Matrix ι ι 𝒪) + ϖ ^ m • ((Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪)) +
            ϖ ^ m • ((J₀ : Matrix ι ι 𝒪) * Φ g +
              ϖ ^ m • ((Φ g)ᵀ * ((J₀ : Matrix ι ι 𝒪) * Φ g))) -
            (J₀ : Matrix ι ι 𝒪) := by simp only [smul_add]; abel
        _ = 0 := hsub
    have hdiv : (Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) + (J₀ : Matrix ι ι 𝒪) * Φ g +
        ϖ ^ m • ((Φ g)ᵀ * (J₀ : Matrix ι ι 𝒪) * Φ g) = 0 := by
      ext i j
      exact mul_left_cancel₀ (pow_ne_zero m hϖ)
        (by simpa [Matrix.smul_apply] using congrFun (congrFun hexp i) j)
    have hmap := congrArg (Matrix.map · π) hdiv
    rw [matrix_map_add, matrix_map_add, matrix_map_mul, matrix_map_mul, matrix_map_smul, hπm,
      zero_smul, add_zero, matrix_map_zero, matrix_map_transpose] at hmap
    simpa [Units.coe_map, RingHom.mapMatrix_apply] using hmap
  refine ⟨fun g ↦ ⟨(Φ g).map π, hplus g⟩, ?_⟩
  rw [groupCohomology.mem_cocycles₁_iff]
  intro g₁ g₂
  refine Subtype.ext ?_
  have hmul : (1 + ϖ ^ m • Φ (g₁ * g₂)) * (ρ₀ (g₁ * g₂) : Matrix ι ι 𝒪) =
      ((1 + ϖ ^ m • Φ g₁) * (ρ₀ g₁ : Matrix ι ι 𝒪)) *
        ((1 + ϖ ^ m • Φ g₂) * (ρ₀ g₂ : Matrix ι ι 𝒪)) := by
    rw [← hcong (g₁ * g₂), ← hcong g₁, ← hcong g₂, map_mul, Units.val_mul]
  have hr := congrArg (· * (ρ₀ (g₁ * g₂)⁻¹ : Matrix ι ι 𝒪)) hmul
  rw [Matrix.mul_assoc, gl_mul_inv_aux, Matrix.mul_one] at hr
  have hrhs : ((1 + ϖ ^ m • Φ g₁) * (ρ₀ g₁ : Matrix ι ι 𝒪)) *
      ((1 + ϖ ^ m • Φ g₂) * (ρ₀ g₂ : Matrix ι ι 𝒪)) * (ρ₀ (g₁ * g₂)⁻¹ : Matrix ι ι 𝒪) =
      1 + ϖ ^ m • (Φ g₁ + (ρ₀ g₁ : Matrix ι ι 𝒪) * Φ g₂ * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪) +
        ϖ ^ m • (Φ g₁ * ((ρ₀ g₁ : Matrix ι ι 𝒪) * Φ g₂ * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪)))) := by
    rw [_root_.mul_inv_rev, map_mul, Units.val_mul]
    have h1 : ((1 + ϖ ^ m • Φ g₁) * (ρ₀ g₁ : Matrix ι ι 𝒪)) *
        ((1 + ϖ ^ m • Φ g₂) * (ρ₀ g₂ : Matrix ι ι 𝒪)) *
        ((ρ₀ g₂⁻¹ : Matrix ι ι 𝒪) * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪)) =
        (1 + ϖ ^ m • Φ g₁) * ((ρ₀ g₁ : Matrix ι ι 𝒪) * (1 + ϖ ^ m • Φ g₂) *
          (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ₀ g₂ : Matrix ι ι 𝒪) (ρ₀ g₂⁻¹ : Matrix ι ι 𝒪), gl_mul_inv_aux,
        Matrix.one_mul]
    have h2 : (ρ₀ g₁ : Matrix ι ι 𝒪) * (1 + ϖ ^ m • Φ g₂) * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪) =
        1 + ϖ ^ m • ((ρ₀ g₁ : Matrix ι ι 𝒪) * Φ g₂ * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, gl_mul_inv_aux, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [h1, h2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_add, smul_add]
    abel
  rw [hrhs] at hr
  have hsub := add_left_cancel hr
  have hdiv : Φ (g₁ * g₂) = Φ g₁ + (ρ₀ g₁ : Matrix ι ι 𝒪) * Φ g₂ * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪) +
      ϖ ^ m • (Φ g₁ * ((ρ₀ g₁ : Matrix ι ι 𝒪) * Φ g₂ * (ρ₀ g₁⁻¹ : Matrix ι ι 𝒪))) := by
    ext i j; exact mul_left_cancel₀ (pow_ne_zero m hϖ) (congrFun (congrFun hsub i) j)
  have hmap := congrArg (Matrix.map · π) hdiv
  rw [matrix_map_add, matrix_map_add, matrix_map_mul, matrix_map_mul, matrix_map_smul, hπm,
    zero_smul, add_zero] at hmap
  change (Φ (g₁ * g₂)).map π =
    ((polarizedAdjointPlusRep (residualRep π ρ₀) ((Units.map π.toMonoidHom).comp χ₀)
        (Units.map π.mapMatrix.toMonoidHom J₀) (isConjugateSelfDual_residualRep π hsd₀) g₁
        ⟨(Φ g₂).map π, hplus g₂⟩) + ⟨(Φ g₁).map π, hplus g₁⟩ : polarizedAdjointPlus _).1
  rw [Submodule.coe_add, polarizedAdjointPlusRep_apply, adjointRep_apply,
    mapGLRep_val, mapGLRep_val, hmap, add_comm]

/-- The canonical trivial polarized first-order deformation over `DualNumber R'` (corresponding to
the zero 1-cocycle under `polarizedDeformationEquivCocycles₁`). -/
def trivialPolarizedDeformation {R' : Type u} [CommRing R'] (ρ : G →* GL ι R') (χ : G →* R'ˣ)
    (J : GL ι R') (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    PolarizedDeformation ρ χ J :=
  (polarizedDeformationEquivCocycles₁ ρ χ J hsd).symm 0

/-- `polarizedDeformationEquivCocycles₁` maps `trivialPolarizedDeformation` to `0`. -/
@[simp]
lemma polarizedDeformationEquivCocycles₁_trivial {R' : Type u} [CommRing R'] (ρ : G →* GL ι R')
    (χ : G →* R'ˣ) (J : GL ι R') (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    polarizedDeformationEquivCocycles₁ ρ χ J hsd (trivialPolarizedDeformation ρ χ J hsd) = 0 := by
  exact (polarizedDeformationEquivCocycles₁ ρ χ J hsd).apply_symm_apply 0

/-- **Polarized Congruence Descent into `H¹(G, ad⁺(ρ̄₀))`**: if `ρ₁ ≡ ρ₀ (mod ϖ ^ m)` (`m ≥ 1`)
share `(χ₀, J₀)` and no `ad⁺`-valued lift `X0` intertwines `ρ₁` and `ρ₀` modulo `ϖ ^ (m + 1)`,
then `polarizedCongruenceCocycle` defines a **nonzero** class in `H¹(G, ad⁺(ρ̄₀))`. -/
theorem polarized_congruence_descent_to_H1_plus {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {π : 𝒪 →+* K}
    (hπ_surj : Function.Surjective π) (hπ_ker : ∀ x : 𝒪, π x = 0 ↔ ϖ ∣ x)
    {χ₀ : G →* 𝒪ˣ} {ρ₀ ρ₁ : G →* GL ι 𝒪} {J₀ : GL ι 𝒪}
    (hsd₀ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₀ J₀)
    (hsd₁ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₁ J₀)
    {m : ℕ} (hm : 1 ≤ m) (Φ : G → Matrix ι ι 𝒪)
    (hcong : ∀ g : G, (ρ₁ g : Matrix ι ι 𝒪) = (1 + ϖ ^ m • Φ g) * (ρ₀ g : Matrix ι ι 𝒪))
    (hmax : ∀ X0 : Matrix ι ι 𝒪,
      X0.map π ∈ polarizedAdjointPlus (Units.map π.mapMatrix.toMonoidHom J₀) →
      ∃ (g : G) (i j : ι),
        ¬ ϖ ^ (m + 1) ∣
          ((1 + ϖ ^ m • X0) * (ρ₁ g : Matrix ι ι 𝒪) -
            (ρ₀ g : Matrix ι ι 𝒪) * (1 + ϖ ^ m • X0)) i j) :
    groupCohomology.H1π
      (Rep.of (polarizedAdjointPlusRep (residualRep π ρ₀)
        ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀)
        (isConjugateSelfDual_residualRep π hsd₀)))
      (polarizedCongruenceCocycle hϖ π ((hπ_ker ϖ).mpr dvd_rfl) hsd₀ hsd₁ hm Φ hcong) ≠ 0 := by
  intro h0
  obtain ⟨X, hX⟩ := (groupCohomology.H1π_eq_zero_iff _).mp h0
  choose lift hlift using hπ_surj
  let X0 : Matrix ι ι 𝒪 := Matrix.of fun i j ↦ lift (X.1 i j)
  have hX0_map : X0.map π = X.1 := by ext i j; exact hlift (X.1 i j)
  obtain ⟨g, i, j, hndvd⟩ := hmax X0 (hX0_map.symm ▸ X.2)
  refine hndvd ?_
  have hexp : (1 + ϖ ^ m • X0) * (ρ₁ g : Matrix ι ι 𝒪) -
      (ρ₀ g : Matrix ι ι 𝒪) * (1 + ϖ ^ m • X0) =
      ϖ ^ m • ((X0 + Φ g) * (ρ₀ g : Matrix ι ι 𝒪) - (ρ₀ g : Matrix ι ι 𝒪) * X0) +
      ϖ ^ (2 * m) • (X0 * Φ g * (ρ₀ g : Matrix ι ι 𝒪)) := by
    rw [hcong g]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_add, two_mul, smul_sub, smul_add, Matrix.mul_assoc]
    abel
  rw [hexp]
  have hπ_zero : (((X0 + Φ g) * (ρ₀ g : Matrix ι ι 𝒪) - (ρ₀ g : Matrix ι ι 𝒪) * X0).map π) = 0 := by
    have hXg : (polarizedAdjointPlusRep (residualRep π ρ₀) ((Units.map π.toMonoidHom).comp χ₀)
        (Units.map π.mapMatrix.toMonoidHom J₀) (isConjugateSelfDual_residualRep π hsd₀) g X -
        X : polarizedAdjointPlus _).1 = (Φ g).map π := congrArg Subtype.val (congrFun hX g)
    rw [Submodule.coe_sub, polarizedAdjointPlusRep_apply, adjointRep_apply] at hXg
    have hmul := congrArg (· * (residualRep π ρ₀ g : Matrix ι ι K)) hXg
    simp only [Matrix.sub_mul, Matrix.mul_assoc, gl_inv_mul_aux, Matrix.mul_one] at hmul
    rw [matrix_map_sub, matrix_map_mul, matrix_map_add, matrix_map_mul, hX0_map, Matrix.add_mul]
    have hres : (ρ₀ g : Matrix ι ι 𝒪).map π = (residualRep π ρ₀ g : Matrix ι ι K) :=
      (mapGLRep_val π ρ₀ g).symm
    rw [hres, ← hmul]; abel
  obtain ⟨c, hc⟩ := (hπ_ker _).mp (congrFun (congrFun hπ_zero i) j)
  refine dvd_add ⟨c, ?_⟩ (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (by omega)) _)
  simp only [Matrix.smul_apply, smul_eq_mul, hc, pow_succ, mul_assoc]

/-- **Non-Trivial Polarized First-Order Deformation from Ribet Congruence**: produces a polarized
first-order deformation of `residualRep π ρ₀` not strictly polarized-equivalent to the trivial
deformation. -/
theorem polarized_congruence_non_trivial_deformation {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {π : 𝒪 →+* K}
    (hπ_surj : Function.Surjective π) (hπ_ker : ∀ x : 𝒪, π x = 0 ↔ ϖ ∣ x)
    {χ₀ : G →* 𝒪ˣ} {ρ₀ ρ₁ : G →* GL ι 𝒪} {J₀ : GL ι 𝒪}
    (hsd₀ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₀ J₀)
    (hsd₁ : IsConjugateSelfDual (MulEquiv.refl G) χ₀ ρ₁ J₀)
    {m : ℕ} (hm : 1 ≤ m) (Φ : G → Matrix ι ι 𝒪)
    (hcong : ∀ g : G, (ρ₁ g : Matrix ι ι 𝒪) = (1 + ϖ ^ m • Φ g) * (ρ₀ g : Matrix ι ι 𝒪))
    (hmax : ∀ X0 : Matrix ι ι 𝒪,
      X0.map π ∈ polarizedAdjointPlus (Units.map π.mapMatrix.toMonoidHom J₀) →
      ∃ (g : G) (i j : ι),
        ¬ ϖ ^ (m + 1) ∣
          ((1 + ϖ ^ m • X0) * (ρ₁ g : Matrix ι ι 𝒪) -
            (ρ₀ g : Matrix ι ι 𝒪) * (1 + ϖ ^ m • X0)) i j) :
    ∃ d : PolarizedDeformation (residualRep π ρ₀)
        ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀),
      ¬ StrictlyPolarizedEquiv (residualRep π ρ₀)
        ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀)
        d (trivialPolarizedDeformation (residualRep π ρ₀)
          ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀)
          (isConjugateSelfDual_residualRep π hsd₀)) := by
  let hsd := isConjugateSelfDual_residualRep π hsd₀
  let φ := polarizedCongruenceCocycle hϖ π ((hπ_ker ϖ).mpr dvd_rfl) hsd₀ hsd₁ hm Φ hcong
  let d := (polarizedDeformationEquivCocycles₁ (residualRep π ρ₀)
    ((Units.map π.toMonoidHom).comp χ₀) (Units.map π.mapMatrix.toMonoidHom J₀) hsd).symm φ
  refine ⟨d, fun heq ↦ ?_⟩
  have hH1 := (strictlyPolarizedEquiv_iff_H1π_eq hsd d
    (trivialPolarizedDeformation _ _ _ hsd)).mp heq
  rw [polarizedDeformationEquivCocycles₁_trivial, map_zero,
    (polarizedDeformationEquivCocycles₁ _ _ _ hsd).apply_symm_apply φ] at hH1
  exact polarized_congruence_descent_to_H1_plus hϖ hπ_surj hπ_ker hsd₀ hsd₁ hm Φ hcong hmax hH1


end RibetDescent

/-! ### Section 3: Complex-Conjugation Involution Parity on `ad⁺(J)` -/

section ComplexConjugationParity

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The `c`-even subspace `{X ∈ ad⁺(J) | A * X * A = X}` for an involution `A` (`A² = 1`). -/
def cEvenPolarizedAdjoint (J : GL ι K) (A : Matrix ι ι K) :
    Submodule K (polarizedAdjointPlus J) where
  carrier := { X | A * X.1 * A = X.1 }
  add_mem' {X Y} hX hY := by
    change A * (X.1 + Y.1) * A = X.1 + Y.1; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by change A * 0 * A = 0; simp
  smul_mem' c {X} hX := by
    change A * (c • X.1) * A = c • X.1; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- The `c`-odd subspace `{X ∈ ad⁺(J) | A * X * A = -X}` for an involution `A` (`A² = 1`). -/
def cOddPolarizedAdjoint (J : GL ι K) (A : Matrix ι ι K) :
    Submodule K (polarizedAdjointPlus J) where
  carrier := { X | A * X.1 * A = -X.1 }
  add_mem' {X Y} hX hY := by
    change A * (X.1 + Y.1) * A = -(X.1 + Y.1); rw [Matrix.mul_add, Matrix.add_mul, hX, hY, neg_add]
  zero_mem' := by change A * 0 * A = -0; simp
  smul_mem' c {X} hX := by
    change A * (c • X.1) * A = -(c • X.1); rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

/-- Membership criterion for `cEvenPolarizedAdjoint J A`. -/
@[simp]
lemma mem_cEvenPolarizedAdjoint_iff (J : GL ι K) (A : Matrix ι ι K)
    (X : polarizedAdjointPlus J) :
    X ∈ cEvenPolarizedAdjoint J A ↔ A * X.1 * A = X.1 := by rfl

/-- Membership criterion for `cOddPolarizedAdjoint J A`. -/
@[simp]
lemma mem_cOddPolarizedAdjoint_iff (J : GL ι K) (A : Matrix ι ι K)
    (X : polarizedAdjointPlus J) :
    X ∈ cOddPolarizedAdjoint J A ↔ A * X.1 * A = -X.1 := by rfl

/-- **Direct-Sum Complex-Conjugation Splitting of `ad⁺(J)` (`2 ≠ 0`)**: whenever `A² = 1`
preserves `J` up to a scalar `μ` (`Aᵀ * J * A = μ • J`), `ad⁺(J)` splits as the internal direct
sum of its `c`-even and `c`-odd eigenspaces. -/
theorem isCompl_cEven_cOdd_polarizedAdjoint (h2 : (2 : K) ≠ 0) {J : GL ι K} {A : Matrix ι ι K}
    (hA : A * A = 1) {μ : K}
    (hAJ : Aᵀ * (J : Matrix ι ι K) * A = μ • (J : Matrix ι ι K)) :
    IsCompl (cEvenPolarizedAdjoint J A) (cOddPolarizedAdjoint J A) := by
  have hconj_mem : ∀ X : polarizedAdjointPlus J, A * X.1 * A ∈ polarizedAdjointPlus J := by
    intro X
    rw [mem_polarizedAdjointPlus_iff_pairing]
    have hX := (mem_polarizedAdjointPlus_iff_pairing J X.1).mp X.2
    have hJmul : (J : Matrix ι ι K) * A = μ • (Aᵀ * (J : Matrix ι ι K)) := by
      have h1 := congrArg (Aᵀ * ·) hAJ
      have hAT2 : Aᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hA, Matrix.transpose_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAT2, Matrix.one_mul, Matrix.mul_smul] at h1
      exact h1
    have hAJ' : Aᵀ * (J : Matrix ι ι K) = μ • ((J : Matrix ι ι K) * A) := by
      have h1 := congrArg (· * A) hAJ
      rw [Matrix.mul_assoc, hA, Matrix.mul_one, Matrix.smul_mul] at h1; exact h1
    have ht1 : Aᵀ * (X.1ᵀ * Aᵀ) * (J : Matrix ι ι K) =
        μ • (Aᵀ * (X.1ᵀ * (J : Matrix ι ι K)) * A) := by
      calc Aᵀ * (X.1ᵀ * Aᵀ) * (J : Matrix ι ι K)
          = Aᵀ * X.1ᵀ * (Aᵀ * (J : Matrix ι ι K)) := by simp [Matrix.mul_assoc]
        _ = Aᵀ * X.1ᵀ * (μ • ((J : Matrix ι ι K) * A)) := by rw [hAJ']
        _ = μ • (Aᵀ * (X.1ᵀ * (J : Matrix ι ι K)) * A) := by
            simp [Matrix.mul_assoc]
    have ht2 : (J : Matrix ι ι K) * (A * X.1 * A) =
        μ • (Aᵀ * ((J : Matrix ι ι K) * X.1) * A) := by
      calc (J : Matrix ι ι K) * (A * X.1 * A)
          = ((J : Matrix ι ι K) * A) * X.1 * A := by simp [Matrix.mul_assoc]
        _ = (μ • (Aᵀ * (J : Matrix ι ι K))) * X.1 * A := by rw [hJmul]
        _ = μ • (Aᵀ * ((J : Matrix ι ι K) * X.1) * A) := by
            simp [Matrix.mul_assoc]
    have hcalc : (A * X.1 * A)ᵀ * (J : Matrix ι ι K) + (J : Matrix ι ι K) * (A * X.1 * A) =
        μ • (Aᵀ * (X.1ᵀ * (J : Matrix ι ι K) + (J : Matrix ι ι K) * X.1) * A) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ht1, ht2, ← smul_add,
        Matrix.mul_add, Matrix.add_mul]
    rw [hcalc, hX, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  constructor
  · rw [Submodule.disjoint_def]
    intro X hE hO
    rw [mem_cEvenPolarizedAdjoint_iff] at hE
    rw [mem_cOddPolarizedAdjoint_iff] at hO
    have h2X : (2 : K) • X.1 = 0 := by
      rw [two_smul]; have hneg : X.1 = -X.1 := hE.symm.trans hO
      nth_rw 1 [hneg]; exact neg_add_cancel X.1
    exact Subtype.ext ((smul_eq_zero.mp h2X).resolve_left h2)
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let Xc : polarizedAdjointPlus J := ⟨A * X.1 * A, hconj_mem X⟩
    let Xe : polarizedAdjointPlus J := (2 : K)⁻¹ • (X + Xc)
    let Xo : polarizedAdjointPlus J := (2 : K)⁻¹ • (X - Xc)
    have hXc2 : A * Xc.1 * A = X.1 := by
      calc A * (A * X.1 * A) * A = (A * A) * X.1 * (A * A) := by simp [Matrix.mul_assoc]
        _ = X.1 := by rw [hA, Matrix.one_mul, Matrix.mul_one]
    have hXe : Xe ∈ cEvenPolarizedAdjoint J A := by
      rw [mem_cEvenPolarizedAdjoint_iff]
      change A * ((2 : K)⁻¹ • (X.1 + Xc.1)) * A = (2 : K)⁻¹ • (X.1 + Xc.1)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hXc2, add_comm]
    have hXo : Xo ∈ cOddPolarizedAdjoint J A := by
      rw [mem_cOddPolarizedAdjoint_iff]
      change A * ((2 : K)⁻¹ • (X.1 - Xc.1)) * A = -((2 : K)⁻¹ • (X.1 - Xc.1))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hXc2, ← smul_neg,
        neg_sub]
    have hsum : Xe + Xo = X := by
      simp only [Xe, Xo, ← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hXe hXo


end ComplexConjugationParity

/-! ### Section 4: Explicit Non-Degenerate Joint Witnesses -/

section Witness

private abbrev WitnessIntGroup := ULift.{0} (Multiplicative ℤ)

private def witnessUnipotentIntRep : WitnessIntGroup →* GL (Fin 1 ⊕ Fin 1) ℤ where
  toFun g :=
    unipotentBlockUnit (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦
      (5 : ℤ) * Multiplicative.toAdd g.down)
  map_one' := by
    refine Units.ext ?_
    rw [unipotentBlockUnit_val]
    have h0 : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦
        (5 : ℤ) * Multiplicative.toAdd (1 : WitnessIntGroup).down) = 0 := by
      ext i j; simp
    rw [h0, Matrix.fromBlocks_one]; rfl
  map_mul' a b := by
    refine Units.ext ?_
    rw [Units.val_mul, unipotentBlockUnit_val, unipotentBlockUnit_val, unipotentBlockUnit_val,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1; ext i j
    change (5 : ℤ) * (Multiplicative.toAdd a.down + Multiplicative.toAdd b.down) =
      (5 : ℤ) * Multiplicative.toAdd b.down + (5 : ℤ) * Multiplicative.toAdd a.down
    ring


end Witness

end PaperLib.RibetCongruenceDescent

end
