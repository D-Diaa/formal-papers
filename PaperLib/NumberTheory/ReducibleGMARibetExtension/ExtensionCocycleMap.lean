module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.MultiBlockGMA
public import PaperLib.NumberTheory.Selmer.Cocycle
public import PaperLib.RepresentationTheory.Rep.MatrixRepresentation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

import Mathlib.Tactic.FinCases

/-!
# Off-Diagonal Extension Extraction, Schur Adjoint Vanishing, and Continuous Cohomology

This module builds the off-diagonal Bellaïche–Chenevier extension extraction map for multi-block
generalized matrix algebras `multiBlockGMA d Aij hdiag hmul` (`MultiBlockGMA.lean`), proves Schur
`H^0` vanishing and the `Hom` dictionary for `BlockGMAAdjoint`, bridges the extracted cohomology
classes into `TauCeti.ContCohomology`, and verifies a non-degenerate `Fin 3` `(1, 1, 1)` order-`6`
witness alongside its trivial-quotient contrast.

## Main declarations

* `GaloisDeformation.multiBlockGMACocycle`, `GaloisDeformation.isOneCocycle_multiBlockGMACocycle`,
  `GaloisDeformation.multiBlockGMACocycleLinearMap`, `GaloisDeformation.multiBlockGMACocycleClass`,
  `GaloisDeformation.multiBlockGMACocycleClass_injective_of_single_mem_range`,
  `GaloisDeformation.multiBlockGMACocycleClass_injective`,
  `GaloisDeformation.multiBlockGMACocycle_col_eq_zero_of_offDiag_col_eq_zero`,
  `GaloisDeformation.multiBlockGMACocycle_col_eq_zero_of_diagRep_col_eq_zero`.
* `GaloisDeformation.matrixGLRep`, `GaloisDeformation.uliftRep`,
  `GaloisDeformation.matrixRepTensor`,
  `GaloisDeformation.subsingleton_fixedPoints_blockGMAAdjoint_of_isEmpty_equiv`,
  `GaloisDeformation.blockGMAAdjointEquivHomTensor`, `GaloisDeformation.blockGMAAdjointEquivHom`,
  `GaloisDeformation.blockGMAAdjointEquivHomTensor_smul_group`.
* `GaloisDeformation.multiBlockGMACocycleToContH1`,
  `GaloisDeformation.multiBlockGMACocycleToContH1_injective`,
  `GaloisDeformation.multiBlockGMACocycleToContinuousCohomology`,
  `GaloisDeformation.multiBlockGMACocycleToContinuousCohomology_injective`.
* `GaloisDeformation.threeBlockSubmodules`, `GaloisDeformation.threeBlock_cocycle_nonzero_orderSix`,
  `GaloisDeformation.threeBlockNeg_quotient_subsingleton`.
-/

public section

open Matrix CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

universe uS uG uV w₀

/-! ### 1. Off-diagonal multi-block cocycle map, injectivity, and column vanishing -/

section MultiBlockCocycle

variable {A K S G : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing S] [Algebra A S]
  [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}

private lemma matMulRight_one_loc {n m : Type*} [Fintype m] [DecidableEq m]
    {S' M' : Type*} [CommRing S'] [AddCommGroup M'] [Module S' M'] (X : Matrix n m M') :
    matMulRight X (1 : Matrix m m S') = X := by
  ext p q; simp [matMulRight_apply, Matrix.one_apply]

private lemma matMulRight_mul_loc {n m : Type*} [Fintype m]
    {S' M' : Type*} [CommRing S'] [AddCommGroup M'] [Module S' M']
    (X : Matrix n m M') (D₁ D₂ : Matrix m m S') :
    matMulRight X (D₁ * D₂) = matMulRight (matMulRight X D₁) D₂ := by
  ext p q; simp only [matMulRight_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

private lemma matMulLeft_matMulRight_comm_loc {n m : Type*} [Fintype n] [Fintype m]
    {S' M' : Type*} [CommRing S'] [AddCommGroup M'] [Module S' M']
    (B : Matrix n n S') (X : Matrix n m M') (D : Matrix m m S') :
    matMulLeft B (matMulRight X D) = matMulRight (matMulLeft B X) D := by
  ext p q; simp only [matMulLeft_apply, matMulRight_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private lemma matMulRight_add_loc {n m : Type*} [Fintype m]
    {S' M' : Type*} [CommRing S'] [AddCommGroup M'] [Module S' M']
    (X Y : Matrix n m M') (D : Matrix m m S') :
    matMulRight (X + Y) D = matMulRight X D + matMulRight Y D := by
  ext p q; simp [smul_add, Finset.sum_add_distrib]

private lemma matMulRight_smul_loc {n m : Type*} [Fintype m]
    {A' S' M' : Type*} [CommRing A'] [CommRing S'] [Algebra A' S']
    [AddCommGroup M'] [Module S' M'] [Module A' M'] [IsScalarTower A' S' M']
    (a : A') (X : Matrix n m M') (D : Matrix m m S') :
    matMulRight (a • X) D = a • matMulRight X D := by
  ext p q; simp only [matMulRight_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← algebraMap_smul S' a (X p r), ← algebraMap_smul S' a (D r q • X p r), smul_comm]

private lemma multiBlockGMAOffDiag_mul_sub_mem_composite {i j : ι} (hij : i ≠ j)
    (x y : multiBlockGMA d Aij hdiag hmul) (p : d i) (q : d j) :
    multiBlockGMAOffDiag (x * y) i j p q -
      ((∑ r : d i, multiBlockGMADiag x i p r • multiBlockGMAOffDiag y i j r q) +
        (∑ r : d j, multiBlockGMADiag y j r q • multiBlockGMAOffDiag x i j p r)) ∈
      compositeSubmodule Aij i j := by
  rw [mem_compositeSubmodule_iff, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_sum, coe_multiBlockGMAOffDiag]
  simp_rw [Submodule.coe_smul_of_tower]
  have hxy : (x * y).1 ⟨i, p⟩ ⟨j, q⟩ =
      (∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨j, q⟩) +
      (∑ r : d j, x.1 ⟨i, p⟩ ⟨j, r⟩ * y.1 ⟨j, r⟩ ⟨j, q⟩) +
      ∑ k ∈ (Finset.univ.erase i).erase j, ∑ r : d k, x.1 ⟨i, p⟩ ⟨k, r⟩ * y.1 ⟨k, r⟩ ⟨j, q⟩ := by
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj, add_assoc, add_comm
      (∑ r : d j, _) _, ← add_assoc]
  have h1 : (∑ r : d i, (multiBlockGMADiag x i p r • multiBlockGMAOffDiag y i j r q : K)) =
      ∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨j, q⟩ :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp [Algebra.smul_def, coe_multiBlockGMAOffDiag]
  have h2 : (∑ r : d j, (multiBlockGMADiag y j r q • multiBlockGMAOffDiag x i j p r : K)) =
      ∑ r : d j, x.1 ⟨i, p⟩ ⟨j, r⟩ * y.1 ⟨j, r⟩ ⟨j, q⟩ :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp [Algebra.smul_def, coe_multiBlockGMAOffDiag, mul_comm]
  rw [hxy, h1, h2, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun r _ ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  exact Submodule.mem_iSup_of_mem k <| Submodule.mem_iSup_of_mem hki <|
    Submodule.mem_iSup_of_mem hkj <| Submodule.mul_mem_mul
      ((mem_multiBlockGMA_iff.mp x.2) i k p r) ((mem_multiBlockGMA_iff.mp y.2) k j r q)

/-- Off-diagonal Bellaïche–Chenevier cochain
`g ↦ ⟨φ(ρ(g)_{i,j}) * ρ_j(g)⁻¹⟩ : BlockGMAAdjoint ρ_i ρ_j M` attached to an `A`-linear map
`φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M`. -/
noncomputable def multiBlockGMACocycle {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) (g : G) :
    BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M :=
  ⟨matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
    (φ.comp (compositeSubmodule Aij i j).mkQ))
    (↑(multiBlockGMADiagRep hinj j hIj hIS ρ g)⁻¹ : Matrix (d j) (d j) S)⟩

/-- Definitional equation for `multiBlockGMACocycle`. -/
theorem multiBlockGMACocycle_def {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) (g : G) :
    multiBlockGMACocycle hinj hIi hIj hIS ρ φ g =
      ⟨matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
        (φ.comp (compositeSubmodule Aij i j).mkQ))
        (↑(multiBlockGMADiagRep hinj j hIj hIS ρ g)⁻¹ : Matrix (d j) (d j) S)⟩ := by
  rfl

@[simp, grind =]
theorem toMatrix_multiBlockGMACocycle {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) (g : G) :
    (multiBlockGMACocycle hinj hIi hIj hIS ρ φ g).toMatrix =
      matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
        (φ.comp (compositeSubmodule Aij i j).mkQ))
        (↑(multiBlockGMADiagRep hinj j hIj hIS ρ g)⁻¹ : Matrix (d j) (d j) S) := by
  rfl

/-- For distinct blocks `i ≠ j`, `multiBlockGMACocycle hinj hIi hIj hIS ρ φ` is an inhomogeneous
`1`-cocycle in `BlockGMAAdjoint ρ_i ρ_j M`. -/
theorem isOneCocycle_multiBlockGMACocycle {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    NumberTheory.IsOneCocycle G
      (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M)
      (multiBlockGMACocycle hinj hIi hIj hIS ρ φ) := by
  intro g h
  apply BlockGMAAdjoint.ext
  let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ
  let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
  let φ' : Aij i j →ₗ[A] M := φ.comp (compositeSubmodule Aij i j).mkQ
  have hUR : (multiBlockGMAOffDiag (ρ (g * h) : multiBlockGMA d Aij hdiag hmul) i j).map φ' =
      matMulLeft (ρi g : Matrix (d i) (d i) S)
        ((multiBlockGMAOffDiag (ρ h : multiBlockGMA d Aij hdiag hmul) i j).map φ') +
      matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ')
        (ρj h : Matrix (d j) (d j) S) := by
    ext p q
    have hmul_gh : (ρ (g * h) : multiBlockGMA d Aij hdiag hmul) =
        (ρ g : multiBlockGMA d Aij hdiag hmul) * (ρ h : multiBlockGMA d Aij hdiag hmul) := by
      rw [map_mul, Units.val_mul]
    have hker : φ' (multiBlockGMAOffDiag ((ρ g : multiBlockGMA d Aij hdiag hmul) *
        (ρ h : multiBlockGMA d Aij hdiag hmul)) i j p q -
        ((∑ r : d i, multiBlockGMADiag (ρ g : multiBlockGMA d Aij hdiag hmul) i p r •
          multiBlockGMAOffDiag (ρ h : multiBlockGMA d Aij hdiag hmul) i j r q) +
        (∑ r : d j, multiBlockGMADiag (ρ h : multiBlockGMA d Aij hdiag hmul) j r q •
          multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j p r))) = 0 := by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
        (multiBlockGMAOffDiag_mul_sub_mem_composite hij _ _ p q), map_zero]
    rw [map_sub, sub_eq_zero] at hker
    simp only [Matrix.map_apply, hmul_gh, Matrix.add_apply, matMulLeft_apply, matMulRight_apply]
    rw [hker, map_add, map_sum, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
    · rw [map_smul, show (ρi g : Matrix (d i) (d i) S) p r =
          algebraMap A S (multiBlockGMADiag (ρ g : multiBlockGMA d Aij hdiag hmul) i p r) from
        coe_multiBlockGMADiagRep hinj i hIi hIS ρ g p r, algebraMap_smul]
    · rw [map_smul, show (ρj h : Matrix (d j) (d j) S) r q =
          algebraMap A S (multiBlockGMADiag (ρ h : multiBlockGMA d Aij hdiag hmul) j r q) from
        coe_multiBlockGMADiagRep hinj j hIj hIS ρ h r q, algebraMap_smul]
  rw [BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group,
    toMatrix_multiBlockGMACocycle, toMatrix_multiBlockGMACocycle, toMatrix_multiBlockGMACocycle]
  have hinv : (↑(ρj (g * h))⁻¹ : Matrix (d j) (d j) S) =
      (↑(ρj h)⁻¹ : Matrix (d j) (d j) S) * (↑(ρj g)⁻¹ : Matrix (d j) (d j) S) := by
    rw [map_mul, _root_.mul_inv_rev]; rfl
  change matMulRight ((multiBlockGMAOffDiag (ρ (g * h) :
      multiBlockGMA d Aij hdiag hmul) i j).map φ') (↑(ρj (g * h))⁻¹ : Matrix (d j) (d j) S) =
    matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ')
      (↑(ρj g)⁻¹ : Matrix (d j) (d j) S) +
    matMulRight (matMulLeft (ρi g : Matrix (d i) (d i) S)
      (matMulRight ((multiBlockGMAOffDiag (ρ h : multiBlockGMA d Aij hdiag hmul) i j).map φ')
        (↑(ρj h)⁻¹ : Matrix (d j) (d j) S))) (↑(ρj g)⁻¹ : Matrix (d j) (d j) S)
  rw [hUR, hinv, matMulRight_add_loc, matMulRight_mul_loc, matMulRight_mul_loc]
  have hcancel : matMulRight
      (matMulRight ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ')
        (ρj h : Matrix (d j) (d j) S)) (↑(ρj h)⁻¹ : Matrix (d j) (d j) S) =
      (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ' := by
    rw [← matMulRight_mul_loc, show (ρj h : Matrix (d j) (d j) S) *
      (↑(ρj h)⁻¹ : Matrix (d j) (d j) S) = 1 from Units.mul_inv (ρj h), matMulRight_one_loc]
  rw [hcancel, add_comm, matMulLeft_matMulRight_comm_loc]

/-- Column-vanishing criterion for `multiBlockGMACocycle`: if on a subgroup `H ≤ G` the `q`-th
column of `multiBlockGMAOffDiag (ρ h) i j` vanishes and `(ρ_j h)⁻¹` has vanishing off-diagonal
entries in column `q`, then column `q` of `multiBlockGMACocycle` vanishes on `H`. -/
theorem multiBlockGMACocycle_col_eq_zero_of_offDiag_col_eq_zero
    {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    (H : Subgroup G) (q : d j)
    (hOD : ∀ h ∈ H, ∀ p : d i,
      multiBlockGMAOffDiag (ρ h : multiBlockGMA d Aij hdiag hmul) i j p q = 0)
    (hcol : ∀ h ∈ H, ∀ r : d j, r ≠ q →
      (↑(multiBlockGMADiagRep hinj j hIj hIS ρ h)⁻¹ : Matrix (d j) (d j) S) r q = 0)
    {h : G} (hh : h ∈ H) (p : d i) :
    (multiBlockGMACocycle hinj hIi hIj hIS ρ φ h).toMatrix p q = 0 := by
  rw [toMatrix_multiBlockGMACocycle, matMulRight_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hrq : r = q <;> [subst hrq; skip] <;> simp [hOD h hh p, hcol h hh r, *]

private lemma gl_inv_col_eq_zero_of_col_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix.GeneralLinearGroup m S) (j : m)
    (hD : ∀ k : m, k ≠ j → (D : Matrix m m S) k j = 0) :
    ∀ k : m, k ≠ j → (↑D⁻¹ : Matrix m m S) k j = 0 := by
  have hAM : (↑D⁻¹ : Matrix m m S) * (D : Matrix m m S) = 1 := Units.inv_mul D
  have hMA : (D : Matrix m m S) * (↑D⁻¹ : Matrix m m S) = 1 := Units.mul_inv D
  have h1 : (↑D⁻¹ : Matrix m m S) j j * (D : Matrix m m S) j j = 1 := by
    have hjj := congrArg (fun Z : Matrix m m S ↦ Z j j) hAM
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j
      (fun l _ hlj ↦ by rw [hD l hlj, mul_zero]) (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hjj
    exact hjj
  let E : Matrix m m S :=
    Matrix.of fun p q ↦ if p = j ∧ q = j then (↑D⁻¹ : Matrix m m S) j j else 0
  have hME : ∀ p : m, ((D : Matrix m m S) * E) p j = (1 : Matrix m m S) p j := fun p ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [E, hlj]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [E, Matrix.of_apply, and_self, ↓reduceIte]
    by_cases hpj : p = j
    · subst hpj; rw [Matrix.one_apply_eq, mul_comm, h1]
    · rw [hD p hpj, zero_mul, Matrix.one_apply_ne hpj]
  intro k hkj
  have hAE := congrArg (fun Z : Matrix m m S ↦ ((↑D⁻¹ : Matrix m m S) * Z) k j) hMA
  rw [← mul_assoc, hAM, one_mul, Matrix.mul_apply] at hAE
  have hAE' : ∑ l : m, (↑D⁻¹ : Matrix m m S) k l * (1 : Matrix m m S) l j =
      ∑ l : m, (↑D⁻¹ : Matrix m m S) k l * ((D : Matrix m m S) * E) l j :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hME l]
  rw [hAE', ← Matrix.mul_apply, ← mul_assoc, hAM, one_mul] at hAE
  simpa [E, hkj] using hAE

/-- Coordinate-line stabilization column-vanishing criterion for `multiBlockGMACocycle`: if on
`H ≤ G` column `q` of `multiBlockGMAOffDiag (ρ h) i j` vanishes and `ρ_j h` fixes the `q`-th
coordinate line, then column `q` of `multiBlockGMACocycle` vanishes on `H`. -/
theorem multiBlockGMACocycle_col_eq_zero_of_diagRep_col_eq_zero
    {M : Type*} [AddCommGroup M] [Module S M] [Module A M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    (H : Subgroup G) (q : d j)
    (hOD : ∀ h ∈ H, ∀ p : d i,
      multiBlockGMAOffDiag (ρ h : multiBlockGMA d Aij hdiag hmul) i j p q = 0)
    (hcol : ∀ h ∈ H, ∀ r : d j, r ≠ q →
      (multiBlockGMADiagRep hinj j hIj hIS ρ h : Matrix (d j) (d j) S) r q = 0)
    {h : G} (hh : h ∈ H) (p : d i) :
    (multiBlockGMACocycle hinj hIi hIj hIS ρ φ h).toMatrix p q = 0 :=
  multiBlockGMACocycle_col_eq_zero_of_offDiag_col_eq_zero hinj hIi hIj hIS ρ φ H q hOD
    (fun h' hh' ↦ gl_inv_col_eq_zero_of_col_eq_zero _ q (hcol h' hh')) hh p

/-- The `A`-linear Bellaïche–Chenevier extension `1`-cocycle map
`Hom_A(Aij i j ⧸ compositeSubmodule Aij i j, M) →ₗ[A] Z¹(G, BlockGMAAdjoint ρ_i ρ_j M)`. -/
noncomputable def multiBlockGMACocycleLinearMap (M : Type*) [AddCommGroup M] [Module S M]
    [Module A M] [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ) :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →ₗ[A]
      NumberTheory.oneCocycleSubmodule A G
        (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
          (multiBlockGMADiagRep hinj j hIj hIS ρ) M) where
  toFun φ := ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
    NumberTheory.mem_oneCocycleSubmodule_iff.mpr
      (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext
    rw [Submodule.coe_add, Pi.add_apply, BlockGMAAdjoint.toMatrix_add,
      toMatrix_multiBlockGMACocycle, toMatrix_multiBlockGMACocycle, toMatrix_multiBlockGMACocycle,
      ← matMulRight_add_loc]
    rfl
  map_smul' a φ := by
    apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext
    rw [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, BlockGMAAdjoint.toMatrix_smul,
      toMatrix_multiBlockGMACocycle, toMatrix_multiBlockGMACocycle, ← matMulRight_smul_loc (A' :=
        A)]
    rfl

/-- The `A`-linear Bellaïche–Chenevier off-diagonal extension extraction homomorphism
`ι_{i,j} : Hom_A(Aij i j ⧸ compositeSubmodule Aij i j, M) →ₗ[A] H¹(G, BlockGMAAdjoint ρ_i ρ_j M)`.
-/
noncomputable def multiBlockGMACocycleClass (M : Type*) [AddCommGroup M] [Module S M]
    [Module A M] [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ) :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →ₗ[A]
      NumberTheory.FirstCohomology G
        (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
          (multiBlockGMADiagRep hinj j hIj hIS ρ) M) :=
  (NumberTheory.firstCohomologyLinearMk A G _).comp
    (multiBlockGMACocycleLinearMap M hinj hij hIi hIj hIS ρ)

@[simp, grind =]
theorem multiBlockGMACocycleClass_apply {M : Type*} [AddCommGroup M] [Module S M]
    [Module A M] [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ =
      NumberTheory.firstCohomologyMk G _
        ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
          NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr
            (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩ := by
  rw [multiBlockGMACocycleClass, LinearMap.comp_apply,
    NumberTheory.firstCohomologyLinearMk_apply]
  rfl

/-- **Bellaïche–Chenevier Off-Diagonal Injectivity (Elementary-Matrix Form)**: if for a fixed pair
`(p₀, q₀) : d i × d j` every elementary `(i, j)`-entry matrix `multiBlockSingle i j hij p₀ q₀ b`
lies in the image of `MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G ρ`, then
`multiBlockGMACocycleClass` is injective. -/
theorem multiBlockGMACocycleClass_injective_of_single_mem_range
    {M : Type*} [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (p₀ : d i) (q₀ : d j)
    (hsingle : ∀ b : Aij i j, ∃ w : MonoidAlgebra A G,
      MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w =
        multiBlockSingle i j hij p₀ q₀ b) :
    Function.Injective (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  rw [multiBlockGMACocycleClass_apply, NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at hφ
  obtain ⟨X₀, hX⟩ := hφ
  let X : Matrix (d i) (d j) M := X₀.toMatrix
  let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ
  let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
  let φ' : Aij i j →ₗ[A] M := φ.comp (compositeSubmodule Aij i j).mkQ
  have hgroup : ∀ g : G,
      (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ' =
        matMulLeft (ρi g : Matrix (d i) (d i) S) X -
          matMulRight X (ρj g : Matrix (d j) (d j) S) := fun g ↦ by
    have hg := congrArg (fun Z ↦ matMulRight Z.toMatrix (ρj g : Matrix (d j) (d j) S)) (hX g)
    change matMulRight (multiBlockGMACocycle hinj hIi hIj hIS ρ φ g).toMatrix
        (ρj g : Matrix (d j) (d j) S) =
      matMulRight ((g • X₀ - X₀).toMatrix) (ρj g : Matrix (d j) (d j) S) at hg
    rw [toMatrix_multiBlockGMACocycle, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul_group] at hg
    have hinv_mul : (↑(ρj g)⁻¹ : Matrix (d j) (d j) S) * (ρj g : Matrix (d j) (d j) S) = 1 :=
      Units.inv_mul _
    have hL : matMulRight (matMulRight
        ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ')
          (↑(ρj g)⁻¹ : Matrix (d j) (d j) S)) (ρj g : Matrix (d j) (d j) S) =
        (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ' := by
      rw [← matMulRight_mul_loc, hinv_mul, matMulRight_one_loc]
    have hR : matMulRight (matMulRight (matMulLeft (ρi g : Matrix (d i) (d i) S) X)
        (↑(ρj g)⁻¹ : Matrix (d j) (d j) S) - X) (ρj g : Matrix (d j) (d j) S) =
        matMulLeft (ρi g : Matrix (d i) (d i) S) X -
          matMulRight X (ρj g : Matrix (d j) (d j) S) := by
      rw [sub_eq_add_neg, matMulRight_add_loc, ← matMulRight_mul_loc, hinv_mul, matMulRight_one_loc]
      ext p q; simp [matMulRight_apply, sub_eq_add_neg]
    exact hL ▸ hR ▸ hg
  let L := MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
    ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)
  let D_of (k : ι) (z : multiBlockGMA d Aij hdiag hmul) : Matrix (d k) (d k) S :=
    (multiBlockGMADiag z k).map (algebraMap A S)
  have hlin : ∀ w : MonoidAlgebra A G,
      (multiBlockGMAOffDiag (L w) i j).map φ' =
        matMulLeft (D_of i (L w)) X - matMulRight X (D_of j (L w)) := fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero]; ext p q
      have h0U : multiBlockGMAOffDiag (0 : multiBlockGMA d Aij hdiag hmul) i j = 0 := by
        ext r s
        rw [coe_multiBlockGMAOffDiag, ZeroMemClass.coe_zero, Matrix.zero_apply,
          Matrix.zero_apply, ZeroMemClass.coe_zero]
      simp [D_of, multiBlockGMADiag_zero hinj, h0U]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add]
      have hUmap : (multiBlockGMAOffDiag (L w₁ + L w₂) i j).map φ' =
          (multiBlockGMAOffDiag (L w₁) i j).map φ' + (multiBlockGMAOffDiag (L w₂) i j).map φ' := by
        ext p q
        have heq : multiBlockGMAOffDiag (L w₁ + L w₂) i j p q =
            multiBlockGMAOffDiag (L w₁) i j p q + multiBlockGMAOffDiag (L w₂) i j p q :=
          Subtype.ext (by
            simp only [coe_multiBlockGMAOffDiag, Submodule.coe_add, Subalgebra.coe_add,
              Matrix.add_apply])
        simp [heq]
      have hAmap : matMulLeft (D_of i (L w₁ + L w₂)) X =
          matMulLeft (D_of i (L w₁)) X + matMulLeft (D_of i (L w₂)) X := by
        ext p q; simp [D_of, multiBlockGMADiag_add hinj, add_smul, Finset.sum_add_distrib]
      have hDmap : matMulRight X (D_of j (L w₁ + L w₂)) =
          matMulRight X (D_of j (L w₁)) + matMulRight X (D_of j (L w₂)) := by
        ext p q; simp [D_of, multiBlockGMADiag_add hinj, add_smul, Finset.sum_add_distrib]
      rw [hUmap, hw₁, hw₂, hAmap, hDmap]; abel
    | single g a =>
      rw [MonoidAlgebra.lift_single]
      have hsmulU :
          (multiBlockGMAOffDiag (a • (ρ g : multiBlockGMA d Aij hdiag hmul)) i j).map φ' =
            a • (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ' := by
        ext p q
        have heq : multiBlockGMAOffDiag (a • (ρ g : multiBlockGMA d Aij hdiag hmul)) i j p q =
            a • multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j p q :=
          Subtype.ext (by
            simp only [coe_multiBlockGMAOffDiag, SetLike.val_smul, Matrix.smul_apply])
        simp [heq]
      have hAsm : matMulLeft (D_of i (a • (ρ g : multiBlockGMA d Aij hdiag hmul))) X =
          a • matMulLeft (ρi g : Matrix (d i) (d i) S) X := by
        ext p q
        simp only [D_of, multiBlockGMADiag_smul hinj, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, map_mul, matMulLeft_apply, Finset.smul_sum, ρi, coe_multiBlockGMADiagRep]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, algebraMap_smul]
      have hDsm : matMulRight X (D_of j (a • (ρ g : multiBlockGMA d Aij hdiag hmul))) =
          a • matMulRight X (ρj g : Matrix (d j) (d j) S) := by
        ext p q
        simp only [D_of, multiBlockGMADiag_smul hinj, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, map_mul, matMulRight_apply, Finset.smul_sum, ρj, coe_multiBlockGMADiagRep]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, algebraMap_smul]
      change (multiBlockGMAOffDiag (a • (ρ g : multiBlockGMA d Aij hdiag hmul)) i j).map φ' =
        matMulLeft (D_of i (a • (ρ g : multiBlockGMA d Aij hdiag hmul))) X -
          matMulRight X (D_of j (a • (ρ g : multiBlockGMA d Aij hdiag hmul)))
      rw [hsmulU, hgroup g, smul_sub, hAsm, hDsm]
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, hw⟩ := hsingle b
  have hE := hlin w
  rw [hw] at hE
  have hAi : D_of i (multiBlockSingle i j hij p₀ q₀ b) = 0 := by
    ext r s; simp [D_of, multiBlockGMADiag_multiBlockSingle hinj]
  have hDj : D_of j (multiBlockSingle i j hij p₀ q₀ b) = 0 := by
    ext r s; simp [D_of, multiBlockGMADiag_multiBlockSingle hinj]
  simpa [hAi, hDj, φ'] using congrArg (fun Z : Matrix (d i) (d j) M ↦ Z p₀ q₀) hE

/-- **Bellaïche–Chenevier Off-Diagonal Injectivity Theorem**: if `d i` and `d j` are nonempty and
`MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G ρ` is surjective, then
`multiBlockGMACocycleClass` is injective. -/
theorem multiBlockGMACocycleClass_injective
    {M : Type*} [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} [Nonempty (d i)] [Nonempty (d j)] (hij : i ≠ j)
    {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ) :=
  multiBlockGMACocycleClass_injective_of_single_mem_range hinj hij hIi hIj hIS ρ
    (Classical.arbitrary (d i)) (Classical.arbitrary (d j)) fun b ↦
    hsurj (multiBlockSingle i j hij _ _ b)

end MultiBlockCocycle

/-! ### 2. Matrix representations, Schur `H^0` vanishing, and `Hom` dictionary -/

section RepAndAdjoint

/-- Categorical `Rep S G` object attached to a matrix representation `σ : G →* GL n S`. -/
@[expose] noncomputable def matrixGLRep {S G n : Type*} [CommRing S] [Group G] [Fintype n]
    [DecidableEq n] (σ : G →* Matrix.GeneralLinearGroup n S) : Rep S G :=
  Rep.of (ofMatrixGL σ)

@[simp, grind =]
theorem matrixGLRep_V {S G n : Type*} [CommRing S] [Group G] [Fintype n] [DecidableEq n]
    (σ : G →* Matrix.GeneralLinearGroup n S) :
    (matrixGLRep σ).V = (n → S) := by
  rfl

@[simp, grind =]
theorem matrixGLRep_ρ_apply {S G n : Type*} [CommRing S] [Group G] [Fintype n] [DecidableEq n]
    (σ : G →* Matrix.GeneralLinearGroup n S) (g : G) (v : n → S) :
    (matrixGLRep σ).ρ g v = (σ g : Matrix n n S) *ᵥ v := by
  rfl

/-- Universe-lifted `Rep` object `ULift X.V` with the transported `S`-linear `G`-action. -/
@[expose] noncomputable def uliftRep {S : Type uS} {G : Type uG} [CommRing S] [Group G]
    (X : Rep.{w₀} S G) : Rep.{max w₀ uV} S G :=
  Rep.of
    { toFun g := ULift.moduleEquiv.symm.toLinearMap ∘ₗ X.ρ g ∘ₗ ULift.moduleEquiv.toLinearMap
      map_one' := by apply LinearMap.ext; intro x; simp
      map_mul' g h := by apply LinearMap.ext; intro x; simp }

@[simp, grind =]
theorem uliftRep_V {S : Type uS} {G : Type uG} [CommRing S] [Group G]
    (X : Rep.{w₀} S G) :
    (uliftRep.{uS, uG, uV, w₀} X).V = ULift.{uV} X.V := by
  rfl

@[simp, grind =]
theorem uliftRep_ρ_apply {S : Type uS} {G : Type uG} [CommRing S] [Group G]
    (X : Rep.{w₀} S G) (g : G) (x : ULift.{uV} X.V) :
    (uliftRep.{uS, uG, uV, w₀} X).ρ g x = ULift.up (X.ρ g x.down) := by
  rfl

/-- Categorical `Rep S G` object `(n → S) ⊗[S] M` with trivial `G`-action on `M`. -/
@[expose] noncomputable def matrixRepTensor {S G n M : Type*} [CommRing S] [Group G] [Fintype n]
    [DecidableEq n] [AddCommGroup M] [Module S M]
    (σ : G →* Matrix.GeneralLinearGroup n S) : Rep S G :=
  Rep.of ((ofMatrixGL σ).tprod (Representation.trivial S G M))

@[simp, grind =]
theorem matrixRepTensor_V {S G n M : Type*} [CommRing S] [Group G] [Fintype n] [DecidableEq n]
    [AddCommGroup M] [Module S M] (σ : G →* Matrix.GeneralLinearGroup n S) :
    (matrixRepTensor (M := M) σ).V = ((n → S) ⊗[S] M) := by
  rfl

@[simp, grind =]
theorem matrixRepTensor_ρ_apply {S G n M : Type*} [CommRing S] [Group G] [Fintype n]
    [DecidableEq n] [AddCommGroup M] [Module S M] (σ : G →* Matrix.GeneralLinearGroup n S)
    (g : G) (v : n → S) (m : M) :
    (matrixRepTensor (M := M) σ).ρ g (v ⊗ₜ[S] m) =
      ((σ g : Matrix n n S) *ᵥ v) ⊗ₜ[S] m := by
  rfl

/-- **Schur `H^0` Vanishing on Adjoint Hom Modules**: if `ofMatrixGL ρ₁` and
`ofMatrixGL ρ₂` are non-isomorphic irreducible representations over a field `k`, then
`BlockGMAAdjoint ρ₁ ρ₂ M` has trivial `G`-fixed submodule (`H^0(G, Hom_k(ρ₂, ρ₁ ⊗ M)) = 0`). -/
theorem subsingleton_fixedPoints_blockGMAAdjoint_of_isEmpty_equiv
    {k G M : Type*} [Field k] [Group G]
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ k}
    {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ k}
    [AddCommGroup M] [Module k M]
    (hirr₁ : (ofMatrixGL ρ₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρ₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρ₂).Equiv (ofMatrixGL ρ₁))) :
    NumberTheory.fixedPointsSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ M) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro X hX
  rw [NumberTheory.mem_fixedPointsSubmodule_iff] at hX
  apply BlockGMAAdjoint.ext
  ext p₀ q₀
  by_contra hnz
  let b := Module.Free.chooseBasis k M
  have hrep : b.repr (X.toMatrix p₀ q₀) ≠ 0 := by
    intro h0; exact hnz (b.repr.injective (by simpa using h0))
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp hrep
  let α : M →ₗ[k] k := b.coord t
  have hα : α (X.toMatrix p₀ q₀) ≠ 0 := ht
  let f : (ofMatrixGL ρ₂).IntertwiningMap (ofMatrixGL ρ₁) :=
    { toFun v p := ∑ q : n₂, v q • α (X.toMatrix p q)
      map_add' u v := funext fun p ↦ by
        simp only [Pi.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' c v := funext fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        funext p
        have hXg := congrArg (fun Z ↦ matMulRight Z.toMatrix (ρ₂ g : Matrix n₂ n₂ k)) (hX g)
        have hrel : matMulLeft (ρ₁ g : Matrix n₁ n₁ k) X.toMatrix =
            matMulRight X.toMatrix (ρ₂ g : Matrix n₂ n₂ k) := by
          have h1 : matMulRight ((g • X).toMatrix) (ρ₂ g : Matrix n₂ n₂ k) =
              matMulLeft (ρ₁ g : Matrix n₁ n₁ k) X.toMatrix := by
            rw [BlockGMAAdjoint.toMatrix_smul_group]
            ext r s
            simp only [matMulRight_apply, matMulLeft_apply, Finset.smul_sum]
            rw [Finset.sum_comm]
            have hinvmul : (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ k) * (ρ₂ g : Matrix n₂ n₂ k) = 1 :=
              Units.inv_mul (ρ₂ g)
            calc (∑ k' : n₂, ∑ l : n₂, ∑ m : n₁,
                  (ρ₂ g : Matrix n₂ n₂ k) l s • (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ k) k' l •
                    (ρ₁ g : Matrix n₁ n₁ k) r m • X.toMatrix m k')
                = ∑ k' : n₂, ∑ l : n₂, ∑ m : n₁,
                    ((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ k) k' l * (ρ₂ g : Matrix n₂ n₂ k) l s) •
                      ((ρ₁ g : Matrix n₁ n₁ k) r m • X.toMatrix m k') := by
                  refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l _ ↦
                    Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [smul_smul, mul_comm ((ρ₂ g : Matrix n₂ n₂ k) l s)]
              _ = ∑ k' : n₂,
                    (∑ l : n₂, (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ k) k' l * (ρ₂ g : Matrix n₂ n₂ k) l s) •
                      ∑ m : n₁, (ρ₁ g : Matrix n₁ n₁ k) r m • X.toMatrix m k' := by
                  refine Finset.sum_congr rfl fun k' _ ↦ ?_
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.sum_smul]
                  rw [← Finset.smul_sum]
              _ = ∑ m : n₁, (ρ₁ g : Matrix n₁ n₁ k) r m • X.toMatrix m s := by
                  have heq : ∀ l : n₂, ∑ k' : n₂, (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ k) l k' *
                      (ρ₂ g : Matrix n₂ n₂ k) k' s = if l = s then 1 else 0 := fun l ↦ by
                    have := congrArg (fun Z : Matrix n₂ n₂ k ↦ Z l s) hinvmul
                    simpa [Matrix.mul_apply, Matrix.one_apply] using this
                  simp_rw [heq]
                  simp
          exact h1.symm.trans hXg
        have hrel_pq : ∀ q : n₂,
            (∑ r : n₁, (ρ₁ g : Matrix n₁ n₁ k) p r • X.toMatrix r q) =
              ∑ r : n₂, (ρ₂ g : Matrix n₂ n₂ k) r q • X.toMatrix p r := fun q ↦ by
          simpa [matMulLeft_apply, matMulRight_apply] using
            congrArg (fun Z : Matrix n₁ n₂ M ↦ Z p q) hrel
        change ∑ q : n₂, ((ρ₂ g : Matrix n₂ n₂ k) *ᵥ v) q • α (X.toMatrix p q) =
          ((ρ₁ g : Matrix n₁ n₁ k) *ᵥ fun l ↦ ∑ r : n₂, v r • α (X.toMatrix l r)) p
        simp only [Matrix.mulVec_apply, smul_eq_mul]
        calc ∑ q : n₂, (∑ r : n₂, (ρ₂ g : Matrix n₂ n₂ k) q r * v r) * α (X.toMatrix p q)
            = ∑ r : n₂, v r * ∑ q : n₂, (ρ₂ g : Matrix n₂ n₂ k) q r * α (X.toMatrix p q) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ r : n₂, v r * ∑ l : n₁, (ρ₁ g : Matrix n₁ n₁ k) p l * α (X.toMatrix l r) := by
              refine Finset.sum_congr rfl fun r _ ↦ congrArg (v r * ·) ?_
              have hsum := congrArg α (hrel_pq r)
              simp only [map_sum, map_smul, smul_eq_mul] at hsum
              exact hsum.symm
          _ = ∑ l : n₁, (ρ₁ g : Matrix n₁ n₁ k) p l * ∑ r : n₂, v r * α (X.toMatrix l r) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring }
  have hsimple₂ : IsSimpleModule k[G] (ofMatrixGL ρ₂).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr₂
  have hsimple₁ : IsSimpleModule k[G] (ofMatrixGL ρ₁).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr₁
  have hiso_empty : IsEmpty ((ofMatrixGL ρ₂).asModule ≃ₗ[k[G]]
      (ofMatrixGL ρ₁).asModule) := by
    refine ⟨fun e ↦ hne.false ?_⟩
    let u : (n₂ → k) ≃ₗ[k] (n₁ → k) :=
      ((ofMatrixGL ρ₂).asModuleEquiv.symm.trans (e.restrictScalars k)).trans
        (ofMatrixGL ρ₁).asModuleEquiv
    refine { toLinearEquiv := u, isIntertwining' := fun g ↦ ?_ }
    apply LinearMap.ext
    intro v
    change (ofMatrixGL ρ₁).asModuleEquiv
        (e ((ofMatrixGL ρ₂).asModuleEquiv.symm (ofMatrixGL ρ₂ g v))) =
      ofMatrixGL ρ₁ g ((ofMatrixGL ρ₁).asModuleEquiv
        (e ((ofMatrixGL ρ₂).asModuleEquiv.symm v)))
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  let f_mod : (ofMatrixGL ρ₂).asModule →ₗ[k[G]] (ofMatrixGL ρ₁).asModule :=
    { toFun x := (ofMatrixGL ρ₁).asModuleEquiv.symm
        (f ((ofMatrixGL ρ₂).asModuleEquiv x))
      map_add' x y := by simp
      map_smul' r x := by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ h₁ h₂ =>
          simp only [RingHom.id_apply] at h₁ h₂ ⊢
          rw [add_smul, LinearEquiv.map_add, map_add, LinearEquiv.map_add, h₁, h₂, add_smul]
        | single g c =>
          simp only [RingHom.id_apply]
          apply (ofMatrixGL ρ₁).asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply, map_smul, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, LinearMap.smul_apply,
            LinearEquiv.apply_symm_apply]
          have hg := congrArg (fun m : (n₂ → k) →ₗ[k] (n₁ → k) ↦
            m ((ofMatrixGL ρ₂).asModuleEquiv x)) (f.2 g)
          rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply,
            Function.comp_apply] at hg
          change c • f.toLinearMap (ofMatrixGL ρ₂ g
              ((ofMatrixGL ρ₂).asModuleEquiv x)) =
            c • ofMatrixGL ρ₁ g
              (f.toLinearMap ((ofMatrixGL ρ₂).asModuleEquiv x))
          rw [hg] }
  have hf0 : f_mod = 0 := TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hiso_empty f_mod
  have h0 : α (X.toMatrix p₀ q₀) = 0 := by
    have hv := congrArg (fun m : (ofMatrixGL ρ₂).asModule →ₗ[k[G]]
      (ofMatrixGL ρ₁).asModule ↦
        (ofMatrixGL ρ₁).asModuleEquiv
          (m ((ofMatrixGL ρ₂).asModuleEquiv.symm
            (Pi.single q₀ (1 : k) : n₂ → k))) p₀) hf0
    simp only [f_mod, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply, map_zero, Pi.zero_apply] at hv
    have hfq : f (Pi.single q₀ (1 : k) : n₂ → k) p₀ = α (X.toMatrix p₀ q₀) := by
      change (∑ q : n₂, (Pi.single q₀ (1 : k) : n₂ → k) q • α (X.toMatrix p₀ q)) = _
      rw [Finset.sum_eq_single q₀]
      · simp
      · intro q _ hq; simp [hq]
      · intro hq; exact absurd (Finset.mem_univ q₀) hq
    exact hfq.symm.trans hv
  exact hα h0

section AdjointHom

variable {S G : Type*} [CommRing S] [Group G]
  {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
  {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S}
  {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S}

private lemma sum_proj_rTensor_lid {M : Type*} [AddCommGroup M] [Module S M]
    (z : (n₁ → S) ⊗[S] M) :
    ∑ p : n₁, (Pi.single p (1 : S)) ⊗ₜ[S] (TensorProduct.lid S M ((LinearMap.proj p).rTensor M z)) =
      z := by
  induction z using TensorProduct.inductionOn with
  | tmul u m =>
    have hu : u = ∑ p : n₁, u p • Pi.single p (1 : S) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    simp only [LinearMap.rTensor_tmul, LinearMap.proj_apply, TensorProduct.lid_tmul]
    calc ∑ p : n₁, Pi.single p (1 : S) ⊗ₜ[S] (u p • m)
        = ∑ p : n₁, (u p • Pi.single p (1 : S)) ⊗ₜ[S] m := by
          refine Finset.sum_congr rfl fun p _ ↦ (TensorProduct.smul_tmul _ _ _).symm
      _ = (∑ p : n₁, u p • Pi.single p (1 : S)) ⊗ₜ[S] m :=
          (TensorProduct.sum_tmul Finset.univ (fun p ↦ u p • Pi.single p (1 : S)) m).symm
      _ = u ⊗ₜ[S] m := congrArg (· ⊗ₜ[S] m) hu.symm
  | add x y hx hy => simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

private noncomputable def adjointToHomFun (M : Type*) [AddCommGroup M] [Module S M]
    (X : BlockGMAAdjoint ρ₁ ρ₂ M) : (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M) where
  toFun v := ∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix p q
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← TensorProduct.smul_tmul',
      Finset.smul_sum, RingHom.id_apply]

private noncomputable def homToAdjointFun (M : Type*) [AddCommGroup M] [Module S M]
    (f : (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M)) : BlockGMAAdjoint ρ₁ ρ₂ M :=
  ⟨Matrix.of fun p q ↦ TensorProduct.lid S M ((LinearMap.proj p).rTensor M (f (Pi.single q 1)))⟩

private lemma adjoint_left_inv {M : Type*} [AddCommGroup M] [Module S M]
    (X : BlockGMAAdjoint ρ₁ ρ₂ M) :
    homToAdjointFun M (adjointToHomFun M X) = X := by
  apply BlockGMAAdjoint.ext
  ext p q
  let F : ((n₁ → S) ⊗[S] M) →ₗ[S] (S ⊗[S] M) :=
    (LinearMap.proj (R := S) (φ := fun _ : n₁ ↦ S) p).rTensor M
  let uq : n₂ → S := Pi.single q (1 : S)
  let up (p' : n₁) : n₁ → S := Pi.single p' (1 : S)
  have hF : F (∑ p' : n₁, ∑ q' : n₂, (uq q' • up p') ⊗ₜ[S] X.toMatrix p' q') =
      (1 : S) ⊗ₜ[S] X.toMatrix p q := by
    rw [map_sum, Finset.sum_eq_single p]
    · rw [map_sum, Finset.sum_eq_single q]
      · simp only [uq, up, Pi.single_eq_same, one_smul]
        change (LinearMap.proj (R := S) (φ := fun _ : n₁ ↦ S) p).rTensor M
          ((Pi.single p (1 : S) : n₁ → S) ⊗ₜ[S] X.toMatrix p q) = _
        rw [LinearMap.rTensor_tmul, LinearMap.proj_apply, Pi.single_eq_same]
      · intro q' _ hqq'
        have hq0 : uq q' = 0 := by simp [uq, hqq']
        rw [hq0, zero_smul, TensorProduct.zero_tmul, map_zero]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro p' _ hpp'
      rw [map_sum]
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      change (LinearMap.proj (R := S) (φ := fun _ : n₁ ↦ S) p).rTensor M
        ((uq q' • up p') ⊗ₜ[S] X.toMatrix p' q') = 0
      rw [LinearMap.rTensor_tmul, LinearMap.proj_apply, Pi.smul_apply]
      have hp0 : up p' p = 0 := by simp [up, hpp'.symm]
      rw [hp0, smul_zero, TensorProduct.zero_tmul]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  change TensorProduct.lid S M (F (∑ p' : n₁, ∑ q' : n₂,
    (uq q' • up p') ⊗ₜ[S] X.toMatrix p' q')) = X.toMatrix p q
  rw [hF, TensorProduct.lid_tmul, one_smul]

private lemma adjoint_right_inv {M : Type*} [AddCommGroup M] [Module S M]
    (f : (n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M)) :
    adjointToHomFun (ρ₁ := ρ₁) (ρ₂ := ρ₂) M (homToAdjointFun M f) = f := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ q : n₂, v q • Pi.single q (1 : S) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  change ∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S]
      TensorProduct.lid S M ((LinearMap.proj p).rTensor M (f (Pi.single q 1))) = f v
  calc ∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S]
          TensorProduct.lid S M ((LinearMap.proj p).rTensor M (f (Pi.single q 1)))
      = ∑ q : n₂, v q • ∑ p : n₁, (Pi.single p (1 : S)) ⊗ₜ[S]
          TensorProduct.lid S M ((LinearMap.proj p).rTensor M (f (Pi.single q 1))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    _ = ∑ q : n₂, v q • f (Pi.single q 1) := by
        refine Finset.sum_congr rfl fun q _ ↦ congrArg (v q • ·) (sum_proj_rTensor_lid _)
    _ = f (∑ q : n₂, v q • Pi.single q 1) := by simp [map_sum, map_smul]
    _ = f v := congrArg f hv.symm

/-- Canonical `S`-linear equivalence identifying `BlockGMAAdjoint ρ₁ ρ₂ M` with
`Hom_S(n₂ → S, (n₁ → S) ⊗[S] M)`. -/
noncomputable def blockGMAAdjointEquivHomTensor (M : Type*) [AddCommGroup M] [Module S M] :
    BlockGMAAdjoint ρ₁ ρ₂ M ≃ₗ[S] ((n₂ → S) →ₗ[S] ((n₁ → S) ⊗[S] M)) where
  toFun := adjointToHomFun M
  invFun := homToAdjointFun M
  left_inv := adjoint_left_inv
  right_inv := adjoint_right_inv
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    change (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] (X + Y).toMatrix p q) =
      (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix p q) +
        (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] Y.toMatrix p q)
    simp only [BlockGMAAdjoint.toMatrix_add, Matrix.add_apply, TensorProduct.tmul_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    apply LinearMap.ext
    intro v
    change (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] (c • X).toMatrix p q) =
      c • (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix p q)
    simp only [BlockGMAAdjoint.toMatrix_smul, Matrix.smul_apply, TensorProduct.tmul_smul,
      Finset.smul_sum]

@[simp, grind =]
theorem blockGMAAdjointEquivHomTensor_apply (M : Type*) [AddCommGroup M] [Module S M]
    (X : BlockGMAAdjoint ρ₁ ρ₂ M) (v : n₂ → S) :
    blockGMAAdjointEquivHomTensor M X v =
      ∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix p q := by
  rfl

/-- Specialized `S`-linear equivalence `BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((n₂ → S) →ₗ[S] (n₁ → S))`. -/
noncomputable def blockGMAAdjointEquivHom :
    BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((n₂ → S) →ₗ[S] (n₁ → S)) :=
  (blockGMAAdjointEquivHomTensor S).trans
    (LinearEquiv.congrRight (M := n₂ → S) (TensorProduct.rid S (n₁ → S)))

private lemma mulVec_smul_single {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n S) (c : S) (l : n) :
    A *ᵥ (c • Pi.single l (1 : S)) = ∑ p : n, (c * A p l) • Pi.single p (1 : S) := by
  ext p
  have hL : (A *ᵥ (c • Pi.single l (1 : S))) p = c * A p l := by
    rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single l]
    · simp [mul_comm]
    · intro r _ hr; simp [hr]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hR : (∑ q : n, (c * A q l) • Pi.single q (1 : S)) p = c * A p l := by
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  exact hL.trans hR.symm

/-- `G`-equivariance of `blockGMAAdjointEquivHomTensor`: the adjoint action `g • X` corresponds to
`(ρ₁(g) ⊗ id_M) ∘ (Φ X) ∘ ρ₂(g)⁻¹`. -/
theorem blockGMAAdjointEquivHomTensor_smul_group (M : Type*) [AddCommGroup M] [Module S M]
    (g : G) (X : BlockGMAAdjoint ρ₁ ρ₂ M) (v : n₂ → S) :
    blockGMAAdjointEquivHomTensor M (g • X) v =
      (matrixRepTensor (M := M) ρ₁).ρ g
        (blockGMAAdjointEquivHomTensor M X (ofMatrixGL ρ₂ g⁻¹ v)) := by
  rw [blockGMAAdjointEquivHomTensor_apply, blockGMAAdjointEquivHomTensor_apply]
  have hr2 : ∀ q : n₂,
      ofMatrixGL ρ₂ g⁻¹ v q =
        ∑ l : n₂, (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) q l * v l := fun q ↦ by
    have hinv : (ρ₂ g⁻¹ : Matrix n₂ n₂ S) = (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) := by rw [map_inv]
    simp only [ofMatrixGL_apply_apply, hinv, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  have hRHS : (matrixRepTensor (M := M) ρ₁).ρ g
      (∑ l : n₁, ∑ k : n₂,
        (ofMatrixGL ρ₂ g⁻¹ v k • Pi.single l (1 : S)) ⊗ₜ[S] X.toMatrix l k) =
      ∑ l : n₁, ∑ k : n₂, ∑ p : n₁, ∑ q : n₂,
        (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
          Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [matrixRepTensor_ρ_apply, hr2 k, mulVec_smul_single, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.sum_mul, Finset.sum_smul, TensorProduct.sum_tmul]
    rfl
  have hLHS : (∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S] (g • X).toMatrix p q) =
      ∑ l : n₁, ∑ k : n₂, ∑ p : n₁, ∑ q : n₂,
        (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
          Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k := by
    simp only [BlockGMAAdjoint.toMatrix_smul_group, matMulRight_apply, matMulLeft_apply]
    calc ∑ p : n₁, ∑ q : n₂, (v q • Pi.single p (1 : S)) ⊗ₜ[S]
            ∑ k : n₂, (↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q •
              ∑ l : n₁, (ρ₁ g : Matrix n₁ n₁ S) p l • X.toMatrix l k
        = ∑ p : n₁, ∑ q : n₂, ∑ k : n₂, ∑ l : n₁,
            (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
              Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_right_comm]
      _ = ∑ p : n₁, ∑ q : n₂, ∑ l : n₁, ∑ k : n₂,
            (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
              Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ p : n₁, ∑ l : n₁, ∑ q : n₂, ∑ k : n₂,
            (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
              Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ l : n₁, ∑ p : n₁, ∑ q : n₂, ∑ k : n₂,
            (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
              Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k := Finset.sum_comm
      _ = ∑ l : n₁, ∑ k : n₂, ∑ p : n₁, ∑ q : n₂,
            (((↑(ρ₂ g)⁻¹ : Matrix n₂ n₂ S) k q * v q * (ρ₁ g : Matrix n₁ n₁ S) p l) •
              Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix l k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact hLHS.trans hRHS.symm

end AdjointHom

end RepAndAdjoint

/-! ### 3. Continuous cohomology extraction for discrete Galois representations -/

section ContCohomologyExtraction

/-- Extraction of the off-diagonal Bellaïche–Chenevier extension class into `TauCeti`'s explicit
continuous first cohomology `TauCeti.ContCohomology.H1 G (BlockGMAAdjoint ρ_i ρ_j M)` when `G`
carries the discrete topology. -/
noncomputable def multiBlockGMACocycleToContH1
    {A K S G : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing S] [Algebra A S]
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [IsTopologicalAddGroup (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)] :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+
      TauCeti.ContCohomology.H1 G
        (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
          (multiBlockGMADiagRep hinj j hIj hIS ρ) M) :=
  (NumberTheory.firstCohomologyAddEquivContCohomologyH1 G _).toAddMonoidHom.comp
    (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ).toAddMonoidHom

/-- Injectivity of `multiBlockGMACocycleToContH1` under `MonoidAlgebra` surjectivity. -/
theorem multiBlockGMACocycleToContH1_injective
    {A K S G : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing S] [Algebra A S]
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} [Nonempty (d i)] [Nonempty (d j)] (hij : i ≠ j)
    {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [IsTopologicalAddGroup (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleToContH1 M hinj hij hIi hIj hIS ρ) :=
  (NumberTheory.firstCohomologyAddEquivContCohomologyH1 G _).injective.comp
    (multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ hsurj)

/-- Extraction of the off-diagonal Bellaïche–Chenevier extension class into Mathlib's canonical
continuous cohomology `continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G _)`. -/
noncomputable def multiBlockGMACocycleToContinuousCohomology
    {A K S : Type*} {G : Type uG} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing S] [Algebra A S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type uG} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (M : Type uG) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [DiscreteTopology (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)] :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+
      continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
        (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
          (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).toAddMonoidHom.comp
    (multiBlockGMACocycleToContH1 M hinj hij hIi hIj hIS ρ)

/-- Injectivity of `multiBlockGMACocycleToContinuousCohomology` under `MonoidAlgebra` surjectivity.
-/
theorem multiBlockGMACocycleToContinuousCohomology_injective
    {A K S : Type*} {G : Type uG} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing S] [Algebra A S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type uG} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (M : Type uG) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K))
    {i j : ι} [Nonempty (d i)] [Nonempty (d j)] (hij : i ≠ j)
    {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [DiscreteTopology (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleToContinuousCohomology M hinj hij hIi hIj hIS ρ) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).injective.comp
    (multiBlockGMACocycleToContH1_injective M hinj hij hIi hIj hIS ρ hsurj)

end ContCohomologyExtraction

/-! ### 4. Concrete `Fin 3` `(1, 1, 1)` positive and negative witnesses -/

section ThreeBlockWitness

/-- Index family for the `Fin 3` `(1, 1, 1)` upper-triangular multi-block GMA witness. -/
abbrev threeBlockIdx : Fin 3 → Type := fun _ ↦ Fin 1

/-- Upper-triangular `ℤ`-submodules in `ℚ` with `A_{0,1} = 2ℤ`, `A_{1,2} = 3ℤ`, `A_{0,2} = ℤ`
so `J_{0,2} = 6ℤ ⊊ ℤ = A_{0,2}`. -/
@[expose] def threeBlockSubmodules (i j : Fin 3) : Submodule ℤ ℚ :=
  match i.1, j.1 with
  | 0, 0 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 1, 1 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 2, 2 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 0, 1 => Submodule.span ℤ {(2 : ℚ)}
  | 1, 2 => Submodule.span ℤ {(3 : ℚ)}
  | 0, 2 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | _, _ => ⊥

private lemma mul_range_algebraMap_int_rat (P : Submodule ℤ ℚ) :
    P * LinearMap.range (Algebra.linearMap ℤ ℚ) ≤ P := by
  rw [Submodule.mul_le]
  rintro a ha _ ⟨z, rfl⟩
  simpa [Algebra.algebraMap_eq_smul_one, mul_comm] using P.smul_mem z ha

private lemma range_algebraMap_int_rat_mul (P : Submodule ℤ ℚ) :
    LinearMap.range (Algebra.linearMap ℤ ℚ) * P ≤ P := by
  rw [Submodule.mul_le]
  rintro _ ⟨z, rfl⟩ b hb
  simpa [Algebra.algebraMap_eq_smul_one] using P.smul_mem z hb

private lemma submod_bot_mul_le (P Q : Submodule ℤ ℚ) : (⊥ : Submodule ℤ ℚ) * P ≤ Q := by
  rw [Submodule.mul_le]
  rintro a ha _ _
  simp only [Submodule.mem_bot] at ha
  rw [ha, zero_mul]
  exact zero_mem _

private lemma submod_mul_bot_le (P Q : Submodule ℤ ℚ) : P * (⊥ : Submodule ℤ ℚ) ≤ Q := by
  rw [Submodule.mul_le]
  rintro _ _ b hb
  simp only [Submodule.mem_bot] at hb
  rw [hb, mul_zero]
  exact zero_mem _

private lemma span_two_mul_span_three_eq_span_six :
    Submodule.span ℤ {(2 : ℚ)} * Submodule.span ℤ {(3 : ℚ)} = Submodule.span ℤ {(6 : ℚ)} := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.mul_le]
    intro a ha b hb
    rw [Submodule.mem_span_singleton] at ha hb ⊢
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    refine ⟨x * y, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    rw [show (6 : ℚ) = 2 * 3 by norm_num]
    exact Submodule.mul_mem_mul (Submodule.subset_span rfl) (Submodule.subset_span rfl)

/-- Diagonal condition for `threeBlockSubmodules`. -/
theorem threeBlockSubmodules_diag (i : Fin 3) :
    threeBlockSubmodules i i = LinearMap.range (Algebra.linearMap ℤ ℚ) := by
  fin_cases i <;> rfl

private lemma threeBlockSubmodules_eq_bot_of_lt {i j : Fin 3} (h : j.1 < i.1) :
    threeBlockSubmodules i j = ⊥ := by
  fin_cases i <;> fin_cases j <;> dsimp only at * <;> first | exact absurd h (by omega) | rfl

/-- Multiplicative closure for `threeBlockSubmodules`. -/
theorem threeBlockSubmodules_mul (i j k : Fin 3) :
    threeBlockSubmodules i j * threeBlockSubmodules j k ≤ threeBlockSubmodules i k := by
  by_cases hij : i = j
  · subst hij; rw [threeBlockSubmodules_diag]; exact range_algebraMap_int_rat_mul _
  by_cases hjk : j = k
  · subst hjk; rw [threeBlockSubmodules_diag]; exact mul_range_algebraMap_int_rat _
  by_cases h012 : i = 0 ∧ j = 1 ∧ k = 2
  · rcases h012 with ⟨rfl, rfl, rfl⟩
    change Submodule.span ℤ {(2 : ℚ)} * Submodule.span ℤ {(3 : ℚ)} ≤
      LinearMap.range (Algebra.linearMap ℤ ℚ)
    rw [span_two_mul_span_three_eq_span_six, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨6, by norm_num⟩
  · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    have h012' : ¬(i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2) := fun ⟨hi0, hj1, hk2⟩ ↦
      h012 ⟨Fin.ext hi0, Fin.ext hj1, Fin.ext hk2⟩
    have hi3 : i.1 < 3 := i.2
    have hj3 : j.1 < 3 := j.2
    have hk3 : k.1 < 3 := k.2
    have hor : j.1 < i.1 ∨ k.1 < j.1 := by omega
    rcases hor with h | h
    · rw [threeBlockSubmodules_eq_bot_of_lt h]; exact submod_bot_mul_le _ _
    · rw [threeBlockSubmodules_eq_bot_of_lt h]; exact submod_mul_bot_le _ _

private lemma mem_compositeSubmodule_threeBlock_02_iff (b : threeBlockSubmodules 0 2) :
    b ∈ compositeSubmodule threeBlockSubmodules 0 2 ↔ ∃ z : ℤ, (b : ℚ) = (6 * z : ℤ) := by
  rw [mem_compositeSubmodule_iff]
  have hsup : (⨆ (k : Fin 3) (_ : k ≠ 0) (_ : k ≠ 2),
      threeBlockSubmodules 0 k * threeBlockSubmodules k 2) = Submodule.span ℤ {(6 : ℚ)} := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ iSup_le fun hk0 ↦ iSup_le fun hk2 ↦ ?_
      fin_cases k
      · exact absurd rfl hk0
      · exact span_two_mul_span_three_eq_span_six.le
      · exact absurd rfl hk2
    · rw [← span_two_mul_span_three_eq_span_six]
      exact le_iSup_of_le 1 (le_iSup_of_le (by decide) (le_iSup_of_le (by decide) le_rfl))
  rw [hsup, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [zsmul_eq_mul] at hz
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast at hz
    linarith

private lemma threeBlock_blockReducibilityIdeal_eq_bot (i : Fin 3) :
    blockReducibilityIdeal threeBlockSubmodules i = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [mem_blockReducibilityIdeal_iff] at ha
  have hsup : (⨆ (j : Fin 3) (_ : j ≠ i),
      threeBlockSubmodules i j * threeBlockSubmodules j i) = ⊥ := by
    rw [eq_bot_iff]
    refine iSup₂_le fun j hji ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [threeBlockSubmodules] at *
  rw [hsup, Submodule.mem_bot] at ha
  simpa using ha

/-- Canonical surjection `(A_{0,2} ⧸ J_{0,2}) →ₗ[ℤ] ZMod 6` for `threeBlockSubmodules`. -/
noncomputable def threeBlockQuotToZMod6 :
    (threeBlockSubmodules 0 2 ⧸ compositeSubmodule threeBlockSubmodules 0 2) →ₗ[ℤ] ZMod 6 :=
  let toZ : threeBlockSubmodules 0 2 →ₗ[ℤ] ZMod 6 :=
    { toFun b := ((Classical.choose b.2 : ℤ) : ZMod 6)
      map_add' b₁ b₂ := by
        have h1 : ((Classical.choose b₁.2 : ℤ) : ℚ) = b₁ := Classical.choose_spec b₁.2
        have h2 : ((Classical.choose b₂.2 : ℤ) : ℚ) = b₂ := Classical.choose_spec b₂.2
        have h12 : ((Classical.choose (b₁ + b₂).2 : ℤ) : ℚ) = (b₁ + b₂ : ℚ) :=
          Classical.choose_spec (b₁ + b₂).2
        have heq : Classical.choose (b₁ + b₂).2 = Classical.choose b₁.2 + Classical.choose b₂.2 :=
          Int.cast_injective (α := ℚ) (by push_cast; linarith)
        change ((Classical.choose (b₁ + b₂).2 : ℤ) : ZMod 6) =
          ((Classical.choose b₁.2 : ℤ) : ZMod 6) + ((Classical.choose b₂.2 : ℤ) : ZMod 6)
        rw [heq, Int.cast_add]
      map_smul' a b := by
        have h1 : ((Classical.choose b.2 : ℤ) : ℚ) = b := Classical.choose_spec b.2
        have ha : ((Classical.choose (a • b).2 : ℤ) : ℚ) = ((a : ℚ) * (b : ℚ)) := by
          simpa [zsmul_eq_mul] using Classical.choose_spec (a • b).2
        have heq : Classical.choose (a • b).2 = a * Classical.choose b.2 :=
          Int.cast_injective (α := ℚ) (by push_cast; rw [ha, h1])
        change ((Classical.choose (a • b).2 : ℤ) : ZMod 6) =
          a • ((Classical.choose b.2 : ℤ) : ZMod 6)
        rw [heq, Int.cast_mul, zsmul_eq_mul] }
  Submodule.liftQ _ toZ fun b hb ↦ by
    rw [LinearMap.mem_ker]
    obtain ⟨z, hz⟩ := (mem_compositeSubmodule_threeBlock_02_iff b).mp hb
    have hb_spec : ((Classical.choose b.2 : ℤ) : ℚ) = b := Classical.choose_spec b.2
    have heq : Classical.choose b.2 = 6 * z :=
      Int.cast_injective (α := ℚ) (by
        push_cast at hz ⊢
        rw [hb_spec, hz])
    change ((Classical.choose b.2 : ℤ) : ZMod 6) = 0
    rw [heq, Int.cast_mul]
    change ((6 : ℤ) : ZMod 6) * (z : ZMod 6) = 0
    rw [show ((6 : ℤ) : ZMod 6) = 0 by decide, zero_mul]

/-- **Positive Non-Degenerate `Fin 3` `(1, 1, 1)` Witness**: in `threeBlockSubmodules`,
`multiBlockGMACocycleClass` produces an explicit cohomology class of exact additive order `6`. -/
theorem threeBlock_cocycle_nonzero_orderSix :
    ∃ (G : Type) (_ : Group G)
      (ρ : G →* (multiBlockGMA threeBlockIdx threeBlockSubmodules
        threeBlockSubmodules_diag threeBlockSubmodules_mul)ˣ)
      (hIi : blockReducibilityIdeal threeBlockSubmodules 0 ≤ Ideal.span {(6 : ℤ)})
      (hIj : blockReducibilityIdeal threeBlockSubmodules 2 ≤ Ideal.span {(6 : ℤ)})
      (hIS : ∀ r ∈ Ideal.span {(6 : ℤ)}, algebraMap ℤ (ZMod 6) r = 0),
      let c₆ := multiBlockGMACocycleClass (ZMod 6) Int.cast_injective (by decide : (0 : Fin 3) ≠ 2)
        hIi hIj hIS ρ threeBlockQuotToZMod6
      c₆ ≠ 0 ∧ (6 : ℕ) • c₆ = 0 ∧ ∀ k : ℕ, 0 < k → k < 6 → k • c₆ ≠ 0 := by
  let E := multiBlockGMA threeBlockIdx threeBlockSubmodules
    threeBlockSubmodules_diag threeBlockSubmodules_mul
  let I : Ideal ℤ := Ideal.span {(6 : ℤ)}
  have hIi : blockReducibilityIdeal threeBlockSubmodules 0 ≤ I := by
    rw [threeBlock_blockReducibilityIdeal_eq_bot]; exact bot_le
  have hIj : blockReducibilityIdeal threeBlockSubmodules 2 ≤ I := by
    rw [threeBlock_blockReducibilityIdeal_eq_bot]; exact bot_le
  have hIS : ∀ r ∈ I, algebraMap ℤ (ZMod 6) r = 0 := fun r hr ↦ by
    rw [Ideal.mem_span_singleton] at hr
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 6).mpr hr
  refine ⟨Eˣ, inferInstance, MonoidHom.id Eˣ, hIi, hIj, hIS, ?_⟩
  dsimp only
  have hinj : Function.Injective (multiBlockGMACocycleClass (ZMod 6) Int.cast_injective
      (by decide : (0 : Fin 3) ≠ 2) hIi hIj hIS (MonoidHom.id Eˣ)) := by
    refine multiBlockGMACocycleClass_injective_of_single_mem_range Int.cast_injective
      (by decide : (0 : Fin 3) ≠ 2) hIi hIj hIS (MonoidHom.id Eˣ) 0 0 fun b ↦ ?_
    let s : E := multiBlockSingle 0 2 (by decide : (0 : Fin 3) ≠ 2) 0 0 b
    have hs_sq : s * s = 0 := by
      apply Subtype.ext
      ext ⟨u, p⟩ ⟨v, q⟩
      rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply,
        Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hwu : w = 2
      · subst hwu
        simp [s, coe_multiBlockSingle]
      · simp [s, coe_multiBlockSingle, hwu]
    let u_b : Eˣ := ⟨1 + s, 1 - s, by
        rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, ← add_sub_assoc, sub_add_cancel,
          hs_sq, sub_zero],
      by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hs_sq, add_zero,
          add_sub_cancel_right]⟩
    refine ⟨MonoidAlgebra.single u_b 1 - MonoidAlgebra.single 1 1, ?_⟩
    rw [map_sub, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul]
    change (u_b : E) - (1 : E) = s
    change (1 + s) - 1 = s
    exact add_sub_cancel_left 1 s
  let φ := threeBlockQuotToZMod6
  have h1_mem : (1 : ℚ) ∈ threeBlockSubmodules 0 2 := ⟨1, by simp⟩
  let q₁ : threeBlockSubmodules 0 2 ⧸ compositeSubmodule threeBlockSubmodules 0 2 :=
    Submodule.Quotient.mk ⟨1, h1_mem⟩
  have hφ1 : φ q₁ = (1 : ZMod 6) := by
    have hch : Classical.choose h1_mem = 1 :=
      Int.cast_injective (α := ℚ) ((Classical.choose_spec h1_mem).trans Int.cast_one.symm)
    change ((Classical.choose h1_mem : ℤ) : ZMod 6) = 1
    rw [hch]; norm_num
  have h6φ : (6 : ℕ) • φ = 0 := by
    apply LinearMap.ext
    intro q
    rw [LinearMap.smul_apply, LinearMap.zero_apply, nsmul_eq_mul,
      show ((6 : ℕ) : ZMod 6) = 0 by decide, zero_mul]
  have hkφ : ∀ k : ℕ, 0 < k → k < 6 → k • φ ≠ 0 := fun k hk0 hk6 h ↦ by
    have hq := congrArg (fun ψ : _ →ₗ[ℤ] ZMod 6 ↦ ψ q₁) h
    rw [LinearMap.smul_apply, hφ1, LinearMap.zero_apply, nsmul_eq_mul, mul_one] at hq
    have hdvd : 6 ∣ k := (ZMod.natCast_eq_zero_iff k 6).mp hq
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hk6)
  refine ⟨fun h0 ↦ ?_, ?_, fun k hk0 hk6 hk ↦ ?_⟩
  · have hq := congrArg (fun ψ : _ →ₗ[ℤ] ZMod 6 ↦ ψ q₁) (hinj (h0.trans (map_zero _).symm))
    rw [hφ1, LinearMap.zero_apply] at hq
    exact absurd hq (by decide)
  · rw [← map_nsmul, h6φ, map_zero]
  · rw [← map_nsmul] at hk
    exact hkφ k hk0 hk6 (hinj (hk.trans (map_zero _).symm))

/-- Contrast `Fin 3` submodule matrix where `A'_{0,2} = 6ℤ = J'_{0,2}`, causing the quotient
`A'_{0,2} ⧸ J'_{0,2}` to collapse to a subsingleton. -/
@[expose] def threeBlockSubmodulesNeg (i j : Fin 3) : Submodule ℤ ℚ :=
  match i.1, j.1 with
  | 0, 0 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 1, 1 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 2, 2 => LinearMap.range (Algebra.linearMap ℤ ℚ)
  | 0, 1 => Submodule.span ℤ {(2 : ℚ)}
  | 1, 2 => Submodule.span ℤ {(3 : ℚ)}
  | 0, 2 => Submodule.span ℤ {(6 : ℚ)}
  | _, _ => ⊥

/-- Negative / contrast witness: when `A'_{0,2} = A'_{0,1} * A'_{1,2} = 6ℤ`, the quotient
`A'_{0,2} ⧸ J'_{0,2}` is trivial (`Subsingleton`). -/
theorem threeBlockNeg_quotient_subsingleton :
    Subsingleton (threeBlockSubmodulesNeg 0 2 ⧸ compositeSubmodule threeBlockSubmodulesNeg 0 2)
      := by
  have htop : compositeSubmodule threeBlockSubmodulesNeg 0 2 = ⊤ := by
    rw [eq_top_iff]
    intro b _
    rw [mem_compositeSubmodule_iff]
    have h6 : Submodule.span ℤ {(6 : ℚ)} ≤
        ⨆ (k : Fin 3) (_ : k ≠ 0) (_ : k ≠ 2),
          threeBlockSubmodulesNeg 0 k * threeBlockSubmodulesNeg k 2 := by
      rw [← span_two_mul_span_three_eq_span_six]
      exact le_iSup_of_le 1 (le_iSup_of_le (by decide) (le_iSup_of_le (by decide) le_rfl))
    exact h6 b.2
  exact Submodule.Quotient.subsingleton_iff.mpr htop

end ThreeBlockWitness

end GaloisDeformation
