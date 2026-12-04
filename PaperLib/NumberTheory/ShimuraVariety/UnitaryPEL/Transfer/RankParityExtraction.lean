module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Polarized Unitary Seed Bundles & Rank-1 Direct-Sum Cancellation

This module introduces the all-rank polarized unitary Galois seed bundle `PolarizedUnitarySeed`
and establishes exact rank-1 direct-sum cancellation (`n + 1 ↦ n`) preserving Frobenius
characteristic polynomials, traces, determinants, crystalline Hodge--Tate weights, and exact
polarization sign `ε ∈ {±1}` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Polarized Unitary Seed Bundles & Rank-1 Padding (`PolarizedSeedCore`)**: defines
   `PolarizedUnitarySeed`, packaging `HeckeNeighbours.LocalGlobalSeedCompat` (continuity,
   unramifiedness away from `ℓ`, crystallinity above `ℓ`, exact Hodge--Tate weights `W`, and
   Eichler--Shimura killing polynomials), `GaloisRep.Attached`,
   `GaloisLatticeReduction.IsConjugateSelfDual τ μ r J_pol`, and explicit `ε`-symmetry
   `J_polᵀ = ε • J_pol`. Defines exact rank-1 Eichler--Shimura parameter padding
   `padHeckeCoeff q n α t` with exact factorization
   `eichlerShimuraHeckePoly q (n + 1) (padHeckeCoeff q n α t) = (X - C α) * P_n`, together with
   representation and pairing transport primitives (`charMatRep`, `permGL`, `permGLRep`,
   `congruentPairing`, `blockDiagGL`, `finSuccSumEquiv`).
2. **Exact Rank-1 Direct-Sum Cancellation (`RankOneCancellation`)**: proves closure of
   `IsTraceNondeg` under binary direct sums, Brauer--Nesbitt splitting `ρ_pad ≅ χ ⊕ r`, exact
   `(2, 2)`-block pairing and polarization sign extraction from a single simple-root witness
   `¬ (X - C (ψ 0 h₀)) ^ 2 ∣ (ρ_pad 0 h₀).val.charpoly`, crystalline weight and coprime
   killing-polynomial descent, and `cancel_rankOne_polarizedUnitarySeed`.

## Main definitions

* `PaperLib.Transfer.AllRankSeed.PolarizedUnitarySeed`: canonical all-rank polarized seed bundle.
* `PaperLib.Transfer.AllRankSeed.padHeckeCoeff`, `PaperLib.Transfer.AllRankSeed.rankOnePadPoly`:
  rank-1 Eichler--Shimura parameter and polynomial padding.
* `PaperLib.Transfer.AllRankSeed.charMatRep`, `PaperLib.Transfer.AllRankSeed.permGL`,
  `PaperLib.Transfer.AllRankSeed.permGLRep`, `PaperLib.Transfer.AllRankSeed.congruentPairing`,
  `PaperLib.Transfer.AllRankSeed.blockDiagGL`, `PaperLib.Transfer.AllRankSeed.finSuccSumEquiv`:
  representation and pairing transport primitives.

## Main results

* `PaperLib.Transfer.AllRankSeed.PolarizedUnitarySeed.eps_eq_one_or_neg_one`: `ε = 1 ∨ ε = -1`
  from invertibility of an `ε`-symmetric pairing.
* `PaperLib.Transfer.AllRankSeed.eichlerShimuraHeckePoly_padHeckeCoeff`: exact degree-`(n + 1)`
  Eichler--Shimura factorization of `padHeckeCoeff`.
* `PaperLib.Transfer.AllRankSeed.isTraceNondeg_directSumRep_of`: trace non-degeneracy of binary
  direct sums over algebraically closed fields of characteristic zero.
* `PaperLib.Transfer.AllRankSeed.brauer_nesbitt_rankOne_split`: Brauer--Nesbitt conjugacy
  `ρ_pad ≅ charMatRep χ ⊕ r` with exact charpoly and determinant factorization.
* `PaperLib.Transfer.AllRankSeed.extract_polarized_pairing_of_directSum_not_isRoot` and
  `PaperLib.Transfer.AllRankSeed.cancel_polarized_sign_of_simple_root`: exact block pairing and
  polarization sign descent.
* `PaperLib.Transfer.AllRankSeed.cancel_rankOne_polarizedUnitarySeed`: full rank-1 cancellation
  for `PolarizedUnitarySeed`.

## References

* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, DOI 10.24033/ast.782.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Cambridge
  J. Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
-/

public section

noncomputable section

namespace PaperLib.Transfer.AllRankSeed

open Matrix Filter Topology Submodule
open PaperLib PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-! ## Section 1: Polarized Unitary Seed Bundles & Rank-1 Padding Primitives -/

section PolarizedSeedCore


/-- Rank-1 linear polynomial padding `rankOnePadPoly α P = (X - C α) * P`. -/
@[expose] def rankOnePadPoly {R : Type*} [CommRing R] (α : R) (P : R[X]) : R[X] :=
  (Polynomial.X - Polynomial.C α) * P

lemma rankOnePadPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (α : R) (P : R[X]) :
    (rankOnePadPoly α P).map f = rankOnePadPoly (f α) (P.map f) := by
  simp [rankOnePadPoly, Polynomial.map_mul, Polynomial.map_sub]

/-- **Exact Rank-1 Eichler--Shimura Hecke Parameter Padding (`n ↦ n + 1`)**: produces rank-`(n + 1)`
Hecke parameters whose Eichler--Shimura polynomial factors identically as
`(X - C α) * eichlerShimuraHeckePoly q n t` whenever `(q : K) ≠ 0`. -/
def padHeckeCoeff {K : Type*} [Field K] (q n : ℕ) (α : K) (t : ℕ → K) (j : ℕ) : K :=
  if j = 0 then t 0
  else if j ≤ n then t j + α * ((q : K) ^ (j - 1))⁻¹ * t (j - 1)
  else if j = n + 1 then α * ((q : K) ^ n)⁻¹ * t n
  else 0

@[simp]
lemma padHeckeCoeff_zero {K : Type*} [Field K] (q n : ℕ) (α : K) (t : ℕ → K) :
    padHeckeCoeff q n α t 0 = t 0 := by
  simp [padHeckeCoeff]

private lemma choose_two_eq_pred_add {j : ℕ} (hj : 1 ≤ j) :
    j.choose 2 = (j - 1).choose 2 + (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [Nat.choose_succ_succ, add_comm]


section MatrixPrimitives

variable {R G : Type*} [CommRing R] [Group G]
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- 1-dimensional matrix representation `G →* GL (Fin 1) R` associated to a character `χ`. -/
def charMatRep (χ : G →* Rˣ) : G →* GL (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ

@[simp]
lemma charMatRep_val (χ : G →* Rˣ) (g : G) :
    (charMatRep χ g : Matrix (Fin 1) (Fin 1) R) = Matrix.scalar (Fin 1) (χ g : R) := by rfl

lemma trace_charMatRep (χ : G →* Rˣ) (g : G) :
    (charMatRep χ g : Matrix (Fin 1) (Fin 1) R).trace = (χ g : R) := by
  simp [charMatRep_val, Matrix.trace]

lemma det_charMatRep (χ : G →* Rˣ) (g : G) :
    (charMatRep χ g : Matrix (Fin 1) (Fin 1) R).det = (χ g : R) := by
  simp [charMatRep_val]

lemma charpoly_charMatRep (χ : G →* Rˣ) (g : G) :
    (charMatRep χ g : Matrix (Fin 1) (Fin 1) R).charpoly =
      Polynomial.X - Polynomial.C (χ g : R) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp [charMatRep_val]


lemma isConjugateSelfDual_charMatRep_iff (τ : G ≃* G) (μ χ : G →* Rˣ) :
    IsConjugateSelfDual τ μ (charMatRep χ) 1 ↔ ∀ g : G, χ g * χ (τ g) = μ g := by
  rw [isConjugateSelfDual_iff_pairing]
  refine ⟨fun h g ↦ Units.ext ?_, fun h g ↦ ?_⟩
  · simpa [charMatRep_val, Matrix.scalar_apply, Matrix.mul_apply, Units.val_mul] using
      congrFun (congrFun (h g) 0) 0
  · ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [charMatRep_val, Matrix.scalar_apply, Matrix.mul_apply, Units.val_mul] using
      congrArg Units.val (h g)

omit [DecidableEq ι₁] [DecidableEq ι₂] in
private lemma reindex_mul_diag (e : ι₁ ≃ ι₂) (A B : Matrix ι₁ ι₁ R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun k ↦ by simp).symm

/-- Coordinate reindexing `GL ι₁ R → GL ι₂ R` along `e : ι₁ ≃ ι₂`. -/
def permGL (e : ι₁ ≃ ι₂) (M : GL ι₁ R) : GL ι₂ R :=
  ⟨Matrix.reindex e e (M : Matrix ι₁ ι₁ R), Matrix.reindex e e ((M⁻¹ : GL ι₁ R) : Matrix ι₁ ι₁ R),
   by rw [← reindex_mul_diag]; simp, by rw [← reindex_mul_diag]; simp⟩

@[simp]
lemma permGL_val (e : ι₁ ≃ ι₂) (M : GL ι₁ R) :
    (permGL e M : Matrix ι₂ ι₂ R) = Matrix.reindex e e (M : Matrix ι₁ ι₁ R) := by rfl

/-- Representation coordinate reindexing along `e : ι₁ ≃ ι₂`. -/
def permGLRep (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) : G →* GL ι₂ R where
  toFun g := permGL e (ρ g)
  map_one' := Units.ext (by simp)
  map_mul' g₁ g₂ := Units.ext <| by
    change Matrix.reindex e e (ρ (g₁ * g₂) : Matrix ι₁ ι₁ R) =
      Matrix.reindex e e (ρ g₁ : Matrix ι₁ ι₁ R) * Matrix.reindex e e (ρ g₂ : Matrix ι₁ ι₁ R)
    rw [map_mul, Units.val_mul, reindex_mul_diag]

@[simp]
lemma permGLRep_val (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (permGLRep e ρ g : Matrix ι₂ ι₂ R) = Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R) := by rfl

lemma trace_permGLRep (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (permGLRep e ρ g : Matrix ι₂ ι₂ R).trace = (ρ g : Matrix ι₁ ι₁ R).trace := by
  rw [permGLRep_val, Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp

lemma det_permGLRep (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (permGLRep e ρ g : Matrix ι₂ ι₂ R).det = (ρ g : Matrix ι₁ ι₁ R).det := by
  rw [permGLRep_val, Matrix.det_reindex_self]

lemma charpoly_permGLRep (e : ι₁ ≃ ι₂) (ρ : G →* GL ι₁ R) (g : G) :
    (permGLRep e ρ g : Matrix ι₂ ι₂ R).charpoly = (ρ g : Matrix ι₁ ι₁ R).charpoly := by
  rw [permGLRep_val, Matrix.charpoly_reindex]

theorem isConjugateSelfDual_permGLRep (e : ι₁ ≃ ι₂) {τ : G ≃* G} {μ : G →* Rˣ}
    {ρ : G →* GL ι₁ R} {J : GL ι₁ R} (hcsd : IsConjugateSelfDual τ μ ρ J) :
    IsConjugateSelfDual τ μ (permGLRep e ρ) (permGL e J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  rw [permGLRep_val, permGLRep_val, permGL_val]
  have htr : (Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R))ᵀ =
      Matrix.reindex e e (ρ g : Matrix ι₁ ι₁ R)ᵀ := by ext i j; simp
  rw [htr, ← reindex_mul_diag, ← reindex_mul_diag, hcsd g]
  ext i j; simp

theorem transpose_permGL_eq_smul (e : ι₁ ≃ ι₂) {J : GL ι₁ R} {ε : R}
    (hJ : (J : Matrix ι₁ ι₁ R)ᵀ = ε • (J : Matrix ι₁ ι₁ R)) :
    (permGL e J : Matrix ι₂ ι₂ R)ᵀ = ε • (permGL e J : Matrix ι₂ ι₂ R) := by
  rw [permGL_val]; ext i j; simpa using congrFun (congrFun hJ (e.symm i)) (e.symm j)

/-- Congruence-transported invertible pairing `(P⁻¹)ᵀ * J * P⁻¹` in `GL ι R`. -/
def congruentPairing (P J : GL ι R) : GL ι R :=
  ⟨((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R),
   (P : Matrix ι ι R) * ((J⁻¹ : GL ι R) : Matrix ι ι R) * (P : Matrix ι ι R)ᵀ,
   by
     have hP : ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (P : Matrix ι ι R)ᵀ = 1 := by
       rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
     simp only [Matrix.mul_assoc]
     rw [← Matrix.mul_assoc ((P⁻¹ : GL ι R) : Matrix ι ι R) (P : Matrix ι ι R), Units.inv_mul,
       Matrix.one_mul, ← Matrix.mul_assoc (J : Matrix ι ι R), Units.mul_inv, Matrix.one_mul, hP],
   by
     have hP : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
       rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
     simp only [Matrix.mul_assoc]
     rw [← Matrix.mul_assoc (P : Matrix ι ι R)ᵀ, hP, Matrix.one_mul,
       ← Matrix.mul_assoc ((J⁻¹ : GL ι R) : Matrix ι ι R), Units.inv_mul, Matrix.one_mul,
       Units.mul_inv]⟩

@[simp]
lemma congruentPairing_val (P J : GL ι R) :
    (congruentPairing P J : Matrix ι ι R) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R) := by
  rfl

theorem isConjugateSelfDual_conjGLRep_congruent {τ : G ≃* G} {μ : G →* Rˣ}
    {ρ : G →* GL ι R} {J : GL ι R} (P : GL ι R) (hcsd : IsConjugateSelfDual τ μ ρ J) :
    IsConjugateSelfDual τ μ (conjGLRep P ρ) (congruentPairing P J) := by
  rw [isConjugateSelfDual_iff_pairing] at hcsd ⊢
  intro g
  have hPT : (P : Matrix ι ι R)ᵀ * ((P⁻¹ : GL ι R) : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rw [conjGLRep_apply, conjGLRep_apply, congruentPairing_val, Units.val_mul, Units.val_mul,
    Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P : Matrix ι ι R)ᵀ, hPT, Matrix.one_mul,
    ← Matrix.mul_assoc ((P⁻¹ : GL ι R) : Matrix ι ι R) (P : Matrix ι ι R), Units.inv_mul,
    Matrix.one_mul]
  have hmid : (ρ g : Matrix ι ι R)ᵀ * ((J : Matrix ι ι R) *
      ((ρ (τ g) : Matrix ι ι R) * ((P⁻¹ : GL ι R) : Matrix ι ι R))) =
      ((ρ g : Matrix ι ι R)ᵀ * (J : Matrix ι ι R) * (ρ (τ g) : Matrix ι ι R)) *
        ((P⁻¹ : GL ι R) : Matrix ι ι R) := by simp only [Matrix.mul_assoc]
  rw [hmid, hcsd g, Matrix.smul_mul, Matrix.mul_smul]

theorem transpose_congruentPairing_eq_smul (P : GL ι R) {J : GL ι R} {ε : R}
    (hJ : (J : Matrix ι ι R)ᵀ = ε • (J : Matrix ι ι R)) :
    (congruentPairing P J : Matrix ι ι R)ᵀ = ε • (congruentPairing P J : Matrix ι ι R) := by
  rw [congruentPairing_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hJ]
  simp [Matrix.mul_assoc]

/-- Block-diagonal invertible matrix `diag(J₁, J₂)` in `GL (ι₁ ⊕ ι₂) R`. -/
def blockDiagGL (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) : GL (ι₁ ⊕ ι₂) R :=
  ⟨Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R),
   Matrix.fromBlocks ((J₁⁻¹ : GL ι₁ R) : Matrix ι₁ ι₁ R) 0 0 ((J₂⁻¹ : GL ι₂ R) : Matrix ι₂ ι₂ R),
   by rw [Matrix.fromBlocks_multiply]; simp, by rw [Matrix.fromBlocks_multiply]; simp⟩

@[simp]
lemma blockDiagGL_val (J₁ : GL ι₁ R) (J₂ : GL ι₂ R) :
    (blockDiagGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      Matrix.fromBlocks (J₁ : Matrix ι₁ ι₁ R) 0 0 (J₂ : Matrix ι₂ ι₂ R) := by rfl

theorem isConjugateSelfDual_directSumRep_blockDiag {τ : G ≃* G} {μ : G →* Rˣ}
    {ρ₁ : G →* GL ι₁ R} {ρ₂ : G →* GL ι₂ R} {J₁ : GL ι₁ R} {J₂ : GL ι₂ R}
    (h₁ : IsConjugateSelfDual τ μ ρ₁ J₁) (h₂ : IsConjugateSelfDual τ μ ρ₂ J₂) :
    IsConjugateSelfDual τ μ (directSumRep ρ₁ ρ₂) (blockDiagGL J₁ J₂) := by
  rw [isConjugateSelfDual_iff_pairing] at h₁ h₂ ⊢
  intro g
  rw [directSumRep_val, directSumRep_val, blockDiagGL_val, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero,
    h₁ g, h₂ g]

theorem transpose_blockDiagGL_eq_smul {J₁ : GL ι₁ R} {J₂ : GL ι₂ R} {ε : R}
    (h₁ : (J₁ : Matrix ι₁ ι₁ R)ᵀ = ε • (J₁ : Matrix ι₁ ι₁ R))
    (h₂ : (J₂ : Matrix ι₂ ι₂ R)ᵀ = ε • (J₂ : Matrix ι₂ ι₂ R)) :
    (blockDiagGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)ᵀ =
      ε • (blockDiagGL J₁ J₂ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) := by
  rw [blockDiagGL_val, Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, h₁, h₂]
  simp [Matrix.transpose_zero]

end MatrixPrimitives

/-- Canonical bijection `Fin (n + 1) ≃ Fin 1 ⊕ Fin n` sending `0 ↦ inl 0` and `k + 1 ↦ inr k`. -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ ↦ rfl) i
  right_inv s := by
    rcases s with i | k
    · rw [Fin.eq_zero i]; rfl
    · rfl

end PolarizedSeedCore

/-! ## Section 2: Exact Rank-1 Direct-Sum Cancellation (Charpoly, Weights & Polarization Sign) -/

section RankOneCancellation


private lemma toBlocks₁₁_fromBlocks' {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : (Matrix.fromBlocks A B C D).toBlocks₁₁ = A := by
  ext i j; rfl

private lemma toBlocks₁₂_fromBlocks' {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : (Matrix.fromBlocks A B C D).toBlocks₁₂ = B := by
  ext i j; rfl

private lemma toBlocks₂₁_fromBlocks' {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : (Matrix.fromBlocks A B C D).toBlocks₂₁ = C := by
  ext i j; rfl

private lemma toBlocks₂₂_fromBlocks' {R ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : (Matrix.fromBlocks A B C D).toBlocks₂₂ = D := by
  ext i j; rfl


private lemma eigvec_eq_zero_of_not_isRoot_charpoly {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] {M : Matrix n n K} {α : K}
    (hnot : ¬ M.charpoly.IsRoot α) {v : n → K} (hv : Mᵀ *ᵥ v = α • v) : v = 0 := by
  by_contra hv0
  have hker : (Matrix.scalar n α - Mᵀ) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hv]; ext i; simp [Matrix.scalar_apply]
  have hdet0 : (Matrix.scalar n α - Mᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hker⟩
  apply hnot
  rw [← Matrix.charpoly_transpose M, Polynomial.IsRoot, Matrix.eval_charpoly]
  exact hdet0

/-- **Exact Block Pairing & Polarization Sign Extraction**: on `directSumRep (charMatRep χ) r` with
polarized pairing `J` where `∀ g, χ g * χ (τ g) = μ g`, if `χ h₀` is not a root of
`(r h₀).val.charpoly` at some `h₀ : G`, then `J` is block-diagonal (`toBlocks₁₂ = 0`,
`toBlocks₂₁ = 0`), its `(2, 2)` block `J₂ : GL n K` is a conjugate-self-dual pairing for `r`, and
`Jᵀ = ε • J → J₂ᵀ = ε • J₂`. -/
theorem extract_polarized_pairing_of_directSum_not_isRoot {K G : Type*} [Field K] [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {τ : G ≃* G} {μ χ : G →* Kˣ}
    {r : G →* GL n K} {J : GL (Fin 1 ⊕ n) K}
    (hcsd : IsConjugateSelfDual τ μ (directSumRep (charMatRep χ) r) J)
    (hχ_dual : ∀ g : G, χ g * χ (τ g) = μ g)
    {h₀ : G} (hnot : ¬ (r h₀ : Matrix n n K).charpoly.IsRoot (χ h₀ : K)) :
    (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₂ = 0 ∧
    (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₁ = 0 ∧
    ∃ J₂ : GL n K,
      (J₂ : Matrix n n K) = (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₂ ∧
      IsConjugateSelfDual τ μ r J₂ ∧
      (∀ ε : K, (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)ᵀ =
        ε • (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K) →
        (J₂ : Matrix n n K)ᵀ = ε • (J₂ : Matrix n n K)) := by
  have hpair :=
    (isConjugateSelfDual_iff_pairing τ μ (directSumRep (charMatRep χ) r) J).mp hcsd
  let J₁₁ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₁
  let J₁₂ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₁₂
  let J₂₁ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₁
  let J₂₂ := (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K).toBlocks₂₂
  have hblock (g : G) :
      Matrix.fromBlocks
        ((charMatRep χ g : Matrix (Fin 1) (Fin 1) K)ᵀ * J₁₁ *
          (charMatRep χ (τ g) : Matrix (Fin 1) (Fin 1) K))
        ((charMatRep χ g : Matrix (Fin 1) (Fin 1) K)ᵀ * J₁₂ * (r (τ g) : Matrix n n K))
        ((r g : Matrix n n K)ᵀ * J₂₁ * (charMatRep χ (τ g) : Matrix (Fin 1) (Fin 1) K))
        ((r g : Matrix n n K)ᵀ * J₂₂ * (r (τ g) : Matrix n n K)) =
      Matrix.fromBlocks ((μ g : K) • J₁₁) ((μ g : K) • J₁₂)
        ((μ g : K) • J₂₁) ((μ g : K) • J₂₂) := by
    have hg := hpair g
    rw [directSumRep_val, directSumRep_val, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero] at hg
    conv_lhs at hg => rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    conv_rhs at hg => rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at hg
    simpa [J₁₁, J₁₂, J₂₁, J₂₂, Matrix.mul_zero, Matrix.zero_mul] using hg
  have h12_eq (g : G) : J₁₂ * (r (τ g) : Matrix n n K) = (χ (τ g) : K) • J₁₂ := by
    have h12 := congrArg Matrix.toBlocks₁₂ (hblock g)
    simp only [toBlocks₁₂_fromBlocks', charMatRep_val, Matrix.scalar_apply,
      Matrix.diagonal_transpose, Matrix.mul_assoc] at h12
    have hμ : (μ g : K) = (χ g : K) * (χ (τ g) : K) := by
      simpa [Units.val_mul] using congrArg Units.val (hχ_dual g).symm
    ext i j
    have hij := congrFun (congrFun h12 i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hμ, mul_assoc] at hij
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (Units.ne_zero (χ g)) hij
  have h21_eq (g : G) : (r g : Matrix n n K)ᵀ * J₂₁ = (χ g : K) • J₂₁ := by
    have h21 := congrArg Matrix.toBlocks₂₁ (hblock g)
    simp only [toBlocks₂₁_fromBlocks', charMatRep_val, Matrix.scalar_apply] at h21
    have hμ : (μ g : K) = (χ g : K) * (χ (τ g) : K) := by
      simpa [Units.val_mul] using congrArg Units.val (hχ_dual g).symm
    ext i j
    have hij := congrFun (congrFun h21 i) j
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hμ, mul_comm (χ g : K),
      mul_assoc] at hij
    have hij' : (χ (τ g) : K) * (((r g : Matrix n n K)ᵀ * J₂₁) i j) =
        (χ (τ g) : K) * ((χ g : K) * J₂₁ i j) := by simpa [mul_comm] using hij
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (Units.ne_zero (χ (τ g))) hij'
  have h22_eq (g : G) :
      (r g : Matrix n n K)ᵀ * J₂₂ * (r (τ g) : Matrix n n K) = (μ g : K) • J₂₂ := by
    simpa [toBlocks₂₂_fromBlocks'] using congrArg Matrix.toBlocks₂₂ (hblock g)
  have hJ12_zero : J₁₂ = 0 := by
    have hh := h12_eq (τ.symm h₀); rw [τ.apply_symm_apply] at hh
    have hv : (r h₀ : Matrix n n K)ᵀ *ᵥ (fun j ↦ J₁₂ 0 j) = (χ h₀ : K) • (fun j ↦ J₁₂ 0 j) := by
      ext j; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm] using
        congrFun (congrFun hh 0) j
    have hv0 := eigvec_eq_zero_of_not_isRoot_charpoly hnot hv
    ext i j; rw [Fin.eq_zero i]; exact congrFun hv0 j
  have hJ21_zero : J₂₁ = 0 := by
    have hh := h21_eq h₀
    have hw : (r h₀ : Matrix n n K)ᵀ *ᵥ (fun i ↦ J₂₁ i 0) = (χ h₀ : K) • (fun i ↦ J₂₁ i 0) := by
      ext i; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using congrFun (congrFun hh i) 0
    have hw0 := eigvec_eq_zero_of_not_isRoot_charpoly hnot hw
    ext i j; rw [Fin.eq_zero j]; exact congrFun hw0 i
  have hJ_diag : (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K) = Matrix.fromBlocks J₁₁ 0 0 J₂₂ := by
    rw [← Matrix.fromBlocks_toBlocks (J : Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) K)]
    exact congrArg₂ (fun A B ↦ Matrix.fromBlocks J₁₁ A B J₂₂) hJ12_zero hJ21_zero
  have hdet_ne : J₂₂.det ≠ 0 := by
    have hJdet := ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero
    rw [hJ_diag, Matrix.det_fromBlocks_zero₂₁] at hJdet
    exact right_ne_zero_of_mul hJdet
  let J₂ : GL n K := Matrix.nonsingInvUnit J₂₂ (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hJ12_zero, hJ21_zero, J₂, rfl,
    (isConjugateSelfDual_iff_pairing τ μ r J₂).mpr h22_eq, fun ε hε ↦ ?_⟩
  ext i j; exact congrFun (congrFun hε (Sum.inr i)) (Sum.inr j)


end RankOneCancellation

end PaperLib.Transfer.AllRankSeed

end
