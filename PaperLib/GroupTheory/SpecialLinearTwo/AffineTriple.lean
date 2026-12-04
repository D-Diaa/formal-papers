/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.MacbeathTriples
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Twisted Hermitian Representation, Affine Subgroups, and Singerman's Theorem

This module develops Macbeath's geometric characterization of singular triples in `SL(2, F)` and
Singerman's reflexivity theorem for `PSL(2, F)` over finite fields `F` of arbitrary characteristic
(including characteristic `2`): twisted Hermitian representation
`twistedHermitianSL F E ≃* SL(2, F)`, affine subgroups (`upperBorelPSL` and `nonSplitCartanPSL`),
Macbeath's affine-triple equivalence, Singerman's theorem, and concrete witnesses.

## Main declarations

* `Matrix.SpecialLinearGroup.twistedHermitianSL`,
  `Matrix.SpecialLinearGroup.closure_twistedHermitianGen_eq`,
  `Matrix.SpecialLinearGroup.twistedHermitianConjGL`,
  `Matrix.SpecialLinearGroup.conjGL_map_mem_twistedHermitianSL`,
  `Matrix.SpecialLinearGroup.twistedHermitianSLMulEquivOf`,
  `Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv`,
  `Matrix.SpecialLinearGroup.nonempty_twistedHermitianSL_mulEquiv`.
* `Matrix.ProjectiveSpecialLinearGroup.upperBorelPSL`,
  `Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL`,
  `Matrix.ProjectiveSpecialLinearGroup.nonSplitCartanPSL`,
  `Matrix.ProjectiveSpecialLinearGroup.isConj_nonSplitCartanPSL`,
  `Matrix.ProjectiveSpecialLinearGroup.IsAffineSubgroupIn`,
  `Matrix.ProjectiveSpecialLinearGroup.IsAffineSubgroup`,
  `Matrix.ProjectiveSpecialLinearGroup.isAffineSubgroup_iff_isAffineSubgroupIn`.
* `Matrix.ProjectiveSpecialLinearGroup.isAffineSubgroupIn_iff_exists_fixedPoint`,
  `Matrix.SpecialLinearGroup.exists_root_monic_deg_two_of_isQuadraticExtension`,
  `Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_exists_common_fixedPoint`,
  `Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_isAffineSubgroupIn`,
  `Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_isAffineSubgroup`.
* `Matrix.ProjectiveSpecialLinearGroup.not_isAffineSubgroup_top`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_mulAut_closure_inv_pair_of_not_isAffine`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_mulAut_inv_pair`.
-/

public section

open scoped MatrixGroups commutatorElement
open OnePoint

namespace Matrix.SpecialLinearGroup

/-! ### 1. Canonical quadratic Frobenius involution and twisted Hermitian subgroup -/

section TwistedHermitianHelpers

variable (F E : Type*) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

private noncomputable def quadFrob : E ≃ₐ[F] E :=
  let _ := Fintype.ofFinite F
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
    (Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom F E).injective)

private theorem quadFrob_apply (x : E) : quadFrob F E x = x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [quadFrob, AlgEquiv.ofBijective_apply, FiniteField.coe_frobeniusAlgHom,
    Nat.card_eq_fintype_card]

private theorem map_quadFrob_mul (A B : Matrix (Fin 2) (Fin 2) E) :
    (A * B).map (quadFrob F E) = A.map (quadFrob F E) * B.map (quadFrob F E) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

variable [Algebra.IsQuadraticExtension F E]

private theorem quadFrob_ne_one : quadFrob F E ≠ 1 := fun h ↦ by
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hmem : θ ∈ IntermediateField.frobeniusPow F E 1 := by
    rw [IntermediateField.mem_frobeniusPow, pow_one, ← quadFrob_apply]
    exact congrArg (fun φ : E ≃ₐ[F] E ↦ φ θ) h
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem; exact hθ hmem

private theorem quadFrob_involutive : Function.Involutive (quadFrob F E) := fun x ↦ by
  have h := DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E (quadFrob F E)) x
  rwa [AlgEquiv.mul_apply, AlgEquiv.one_apply] at h

private theorem pow_natCard_pow_natCard (x : E) : (x ^ Nat.card F) ^ Nat.card F = x := by
  simpa only [quadFrob_apply] using quadFrob_involutive F E x

private theorem mem_range_algebraMap_iff_pow_natCard {x : E} :
    x ∈ Set.range (algebraMap F E) ↔ x ^ Nat.card F = x := by
  simpa only [quadFrob_apply] using
    Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E (quadFrob_ne_one F E)

private theorem isQuadraticInvolution_quadFrob :
    FiniteField.IsQuadraticInvolution (quadFrob F E).toRingHom where
  involutive := quadFrob_involutive F E
  ne_id := fun h ↦ quadFrob_ne_one F E (AlgEquiv.ext fun x ↦ RingHom.congr_fun h x)

private theorem exists_mul_pow_natCard_eq (c : F) :
    ∃ z : E, z * z ^ Nat.card F = algebraMap F E c := by
  let σ : E →+* E := (quadFrob F E).toRingHom
  let _ : FiniteField.IsQuadraticInvolution σ := isQuadraticInvolution_quadFrob F E
  have hc : algebraMap F E c ∈ σ.eqLocusField (RingHom.id E) :=
    RingHom.mem_eqLocusField.mpr ((quadFrob F E).commutes c)
  obtain ⟨z, hz⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ) ⟨_, hc⟩
  have hz' := congrArg Subtype.val hz
  rw [RingHom.coe_relNorm_apply] at hz'
  change z * (quadFrob F E) z = algebraMap F E c at hz'
  exact ⟨z, by rwa [quadFrob_apply] at hz'⟩

end TwistedHermitianHelpers

section TwistedHermitian

private def swapMat (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

private theorem swapMat_mul_swapMat (R : Type*) [CommRing R] : swapMat R * swapMat R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem map_quadFrob_eq_swap_iff (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (M : Matrix (Fin 2) (Fin 2) E) :
    M.map (quadFrob F E) = swapMat E * M * swapMat E ↔
      M 1 1 = (M 0 0) ^ Nat.card F ∧ M 1 0 = (M 0 1) ^ Nat.card F := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0; have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.map_apply, quadFrob_apply, swapMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero,
      one_mul, mul_one, zero_add, add_zero] at h00 h01
    exact ⟨h00.symm, h01.symm⟩
  · rintro ⟨h11, h10⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, quadFrob_apply, swapMat, Matrix.mul_apply, Fin.sum_univ_two,
        h11, h10, pow_natCard_pow_natCard]

/-- The twisted Hermitian subgroup of `SL(2, E)` relative to a quadratic finite-field extension
`E / F`: matrices satisfying `M 1 1 = (M 0 0) ^ Nat.card F` and
`M 1 0 = (M 0 1) ^ Nat.card F`. -/
def twistedHermitianSL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : Subgroup SL(2, E) where
  carrier := {M : SL(2, E) |
    (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F ∧
    (M : Matrix (Fin 2) (Fin 2) E) 1 0 = ((M : Matrix (Fin 2) (Fin 2) E) 0 1) ^ Nat.card F}
  one_mem' := by simp [Nat.card_pos.ne']
  mul_mem' {A B} hA hB := by
    refine (map_quadFrob_eq_swap_iff F E ((A * B : SL(2, E)) : Matrix (Fin 2) (Fin 2) E)).mp ?_
    rw [coe_mul, map_quadFrob_mul, (map_quadFrob_eq_swap_iff F E _).mpr hA,
      (map_quadFrob_eq_swap_iff F E _).mpr hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (swapMat E) (swapMat E), swapMat_mul_swapMat, Matrix.one_mul]
  inv_mem' {A} hA := by
    change ((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 1 =
        (((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F ∧
      ((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 0 =
        (((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 0 1) ^ Nat.card F
    rw [inv_apply_one_one, inv_apply_zero_zero, inv_apply_one_zero, inv_apply_zero_one]
    exact ⟨by rw [hA.1, pow_natCard_pow_natCard],
      by rw [hA.2, ← quadFrob_apply F E, ← quadFrob_apply F E, map_neg]⟩

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.twistedHermitianSL`. -/
theorem twistedHermitianSL_def (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    (twistedHermitianSL F E : Set SL(2, E)) = {M : SL(2, E) |
      (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F ∧
      (M : Matrix (Fin 2) (Fin 2) E) 1 0 = ((M : Matrix (Fin 2) (Fin 2) E) 0 1) ^ Nat.card F} :=
  by rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.twistedHermitianSL`. -/
@[simp, grind =]
theorem mem_twistedHermitianSL_iff {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {M : SL(2, E)} :
    M ∈ twistedHermitianSL F E ↔
      (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F ∧
      (M : Matrix (Fin 2) (Fin 2) E) 1 0 = ((M : Matrix (Fin 2) (Fin 2) E) 0 1) ^ Nat.card F :=
  by rfl

/-- `twistedHermitianSL F E` equals the subgroup generated by all matrices
`![![a, b], ![b ^ |F|, a ^ |F|]]` with `a * a ^ |F| - b * b ^ |F| = 1`. -/
theorem closure_twistedHermitianGen_eq (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Subgroup.closure {M : SL(2, E) |
      ∃ a b : E, a * a ^ Nat.card F - b * b ^ Nat.card F = 1 ∧
        (M : Matrix (Fin 2) (Fin 2) E) = Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => a | 0, 1 => b | 1, 0 => b ^ Nat.card F | 1, 1 => a ^ Nat.card F} =
      twistedHermitianSL F E := by
  refine le_antisymm ?_ (fun M hM ↦ Subgroup.subset_closure ?_)
  · rw [Subgroup.closure_le]
    rintro M ⟨a, b, _, hM⟩; change M ∈ twistedHermitianSL F E
    rw [mem_twistedHermitianSL_iff, hM]; exact ⟨rfl, rfl⟩
  · rw [mem_twistedHermitianSL_iff] at hM
    have hdet : M 0 0 * (M 0 0) ^ Nat.card F - M 0 1 * (M 0 1) ^ Nat.card F = 1 := by
      have hm := M.det_coe; rwa [Matrix.det_fin_two, hM.1, hM.2] at hm
    refine ⟨M 0 0, M 0 1, hdet, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2]

/-- The invertible matrix `![![1, β], ![1, β ^ |F|]]` over `E` conjugating `SL(2, F)` onto
`twistedHermitianSL F E`. -/
noncomputable def twistedHermitianConjGL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) : GL (Fin 2) E :=
  GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => β | 1, 0 => 1 | 1, 1 => β ^ Nat.card F)
    (by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, one_mul, mul_one]
      exact sub_ne_zero.mpr fun h ↦ hβ ((mem_range_algebraMap_iff_pow_natCard F E).mpr h))

@[simp]
theorem coe_twistedHermitianConjGL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) :
    ((twistedHermitianConjGL F E hβ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => β | 1, 0 => 1 | 1, 1 => β ^ Nat.card F := by
  rfl

section

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

private theorem twistedHermitianConjGL_map_quadFrob {β : E}
    (hβ : β ∉ Set.range (algebraMap F E)) :
    ((twistedHermitianConjGL F E hβ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map
        (quadFrob F E) =
      swapMat E *
        ((twistedHermitianConjGL F E hβ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, quadFrob_apply, swapMat, Matrix.mul_apply, Fin.sum_univ_two,
      pow_natCard_pow_natCard]

private theorem twistedHermitianConjGL_inv_map_quadFrob {β : E}
    (hβ : β ∉ Set.range (algebraMap F E)) :
    (((twistedHermitianConjGL F E hβ)⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map
        (quadFrob F E) =
      (((twistedHermitianConjGL F E hβ)⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
        swapMat E := by
  let Q := twistedHermitianConjGL F E hβ
  have h1 : swapMat E * (Q : Matrix (Fin 2) (Fin 2) E) *
      (((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map (quadFrob F E)) = 1 := by
    rw [← twistedHermitianConjGL_map_quadFrob, ← map_quadFrob_mul, Units.mul_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  calc (((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map (quadFrob F E))
      = ((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * swapMat E * (swapMat E *
          (Q : Matrix (Fin 2) (Fin 2) E) *
            (((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).map (quadFrob F E))) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (swapMat E) (swapMat E), swapMat_mul_swapMat, Matrix.one_mul,
            ← Matrix.mul_assoc ((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E), Units.inv_mul,
            Matrix.one_mul]
    _ = ((Q⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * swapMat E := by rw [h1, Matrix.mul_one]

end

/-- Conjugating `Matrix.SpecialLinearGroup.map (algebraMap F E) N` by `twistedHermitianConjGL`
lands in `twistedHermitianSL F E`. -/
theorem conjGL_map_mem_twistedHermitianSL (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) (N : SL(2, F)) :
    conjGL (twistedHermitianConjGL F E hβ) (Matrix.SpecialLinearGroup.map (algebraMap F E) N) ∈
      twistedHermitianSL F E := by
  have hNE : (Matrix.SpecialLinearGroup.map (algebraMap F E) N : Matrix (Fin 2) (Fin 2) E).map
      (quadFrob F E) = Matrix.SpecialLinearGroup.map (algebraMap F E) N := by
    ext i j; simp only [Matrix.map_apply, map_apply_coe]
    exact (quadFrob F E).commutes _
  refine (map_quadFrob_eq_swap_iff F E _).mp ?_
  rw [coe_conjGL, map_quadFrob_mul, map_quadFrob_mul, twistedHermitianConjGL_map_quadFrob, hNE,
    twistedHermitianConjGL_inv_map_quadFrob]; simp only [Matrix.mul_assoc]

private theorem conjGL_inv_mem_range_map (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) {M : SL(2, E)}
    (hM : M ∈ twistedHermitianSL F E) :
    conjGL (twistedHermitianConjGL F E hβ)⁻¹ M ∈
      (Matrix.SpecialLinearGroup.map (algebraMap F E)).range := by
  let Q := twistedHermitianConjGL F E hβ
  have hM' := (map_quadFrob_eq_swap_iff F E (M : Matrix (Fin 2) (Fin 2) E)).mpr hM
  have hfix : (conjGL Q⁻¹ M : Matrix (Fin 2) (Fin 2) E).map (quadFrob F E) =
      (conjGL Q⁻¹ M : Matrix (Fin 2) (Fin 2) E) := by
    rw [coe_conjGL, inv_inv, map_quadFrob_mul, map_quadFrob_mul,
      twistedHermitianConjGL_inv_map_quadFrob, hM', twistedHermitianConjGL_map_quadFrob]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (swapMat E) (swapMat E), swapMat_mul_swapMat, Matrix.one_mul,
      ← Matrix.mul_assoc (swapMat E) (swapMat E), swapMat_mul_swapMat, Matrix.one_mul]
  refine (Matrix.SpecialLinearGroup.mem_range_map_iff (algebraMap F E).injective _).mpr fun i j ↦ ?_
  exact (mem_range_algebraMap_iff_pow_natCard F E).mpr (by
    simpa only [Matrix.map_apply, quadFrob_apply] using congrFun (congrFun hfix i) j)

/-- Conjugation by `twistedHermitianConjGL F E hβ` identifies `twistedHermitianSL F E` with
`SL(2, F)` as a group isomorphism, uniformly across all characteristics (including `2`). -/
noncomputable def twistedHermitianSLMulEquivOf (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) : twistedHermitianSL F E ≃* SL(2, F) :=
  let φ : SL(2, F) →* twistedHermitianSL F E :=
    { toFun := fun N ↦ ⟨conjGL (twistedHermitianConjGL F E hβ)
          (Matrix.SpecialLinearGroup.map (algebraMap F E) N),
        conjGL_map_mem_twistedHermitianSL F E hβ N⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun A B ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun A B h ↦ Matrix.SpecialLinearGroup.map_injective (algebraMap F E).injective
        ((conjGL (twistedHermitianConjGL F E hβ)).injective (congrArg Subtype.val h)), fun M ↦ ?_⟩
    obtain ⟨N, hN⟩ := conjGL_inv_mem_range_map F E hβ M.2
    refine ⟨N, Subtype.ext ?_⟩
    change conjGL (twistedHermitianConjGL F E hβ)
      (Matrix.SpecialLinearGroup.map (algebraMap F E) N) = M.1
    rw [hN, ← conjGL_mul, mul_inv_cancel, conjGL_one]
  (MulEquiv.ofBijective φ hbij).symm

@[simp]
theorem coe_twistedHermitianSLMulEquivOf_symm (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) (N : SL(2, F)) :
    ((twistedHermitianSLMulEquivOf F E hβ).symm N : SL(2, E)) =
      conjGL (twistedHermitianConjGL F E hβ) (Matrix.SpecialLinearGroup.map (algebraMap F E) N) :=
  by rfl

@[simp]
theorem map_twistedHermitianSLMulEquivOf (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) (M : twistedHermitianSL F E) :
    Matrix.SpecialLinearGroup.map (algebraMap F E) (twistedHermitianSLMulEquivOf F E hβ M) =
      conjGL (twistedHermitianConjGL F E hβ)⁻¹ M.1 := by
  have hs := congrArg Subtype.val ((twistedHermitianSLMulEquivOf F E hβ).symm_apply_apply M)
  rw [coe_twistedHermitianSLMulEquivOf_symm] at hs
  rw [← hs, ← conjGL_mul, inv_mul_cancel, conjGL_one]

@[simp]
theorem twistedHermitianSLMulEquivOf_conjGL_map (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) (N : SL(2, F)) :
    twistedHermitianSLMulEquivOf F E hβ
        ⟨conjGL (twistedHermitianConjGL F E hβ) (Matrix.SpecialLinearGroup.map (algebraMap F E) N),
          conjGL_map_mem_twistedHermitianSL F E hβ N⟩ = N :=
  (twistedHermitianSLMulEquivOf F E hβ).apply_symm_apply N

/-- Canonical isomorphism `twistedHermitianSL F E ≃* SL(2, F)` obtained from an arbitrary
non-base generator of `E / F`. -/
noncomputable def twistedHermitianSLMulEquiv (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    twistedHermitianSL F E ≃* SL(2, F) :=
  twistedHermitianSLMulEquivOf F E
    (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec

/-- Existence of a group isomorphism `twistedHermitianSL F E ≃* SL(2, F)` for any quadratic
extension `E / F` of finite fields. -/
theorem nonempty_twistedHermitianSL_mulEquiv (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nonempty (twistedHermitianSL F E ≃* SL(2, F)) :=
  ⟨twistedHermitianSLMulEquiv F E⟩

end TwistedHermitian

/-! ### 2. Upper Borel, non-split Cartan torus, and affine subgroups of `PSL(2, F)` -/

section NonSplitCartanSL

/-- The diagonal subgroup of `twistedHermitianSL F E`, consisting of matrices
`diag(u, u ^ |F|)` in `SL(2, E)` (so `u ^ (|F| + 1) = 1`). -/
def nonSplitCartanHermitianSL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : Subgroup SL(2, E) where
  carrier := {M : SL(2, E) |
    (M : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∧
    (M : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 ∧
    (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1,
      hB.1, hB.2.1, zero_mul, mul_zero, add_zero, zero_add] at hA hB ⊢
    exact ⟨trivial, trivial, by rw [hA.2.2, hB.2.2, mul_pow]⟩
  inv_mem' {A} hA := by
    change ((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∧
      ((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 ∧
      ((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 1 =
        (((A⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F
    rw [inv_apply_zero_one, inv_apply_one_zero, inv_apply_one_one, inv_apply_zero_zero,
      hA.1, hA.2.1, neg_zero, hA.2.2, pow_natCard_pow_natCard]
    exact ⟨rfl, rfl, rfl⟩

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL`. -/
theorem nonSplitCartanHermitianSL_def (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    (nonSplitCartanHermitianSL F E : Set SL(2, E)) = {M : SL(2, E) |
      (M : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F} :=
  by rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL`. -/
@[simp, grind =]
theorem mem_nonSplitCartanHermitianSL_iff {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {M : SL(2, E)} :
    M ∈ nonSplitCartanHermitianSL F E ↔
      (M : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) E) 1 1 = ((M : Matrix (Fin 2) (Fin 2) E) 0 0) ^ Nat.card F :=
  by rfl

/-- `nonSplitCartanHermitianSL F E` is a subgroup of `twistedHermitianSL F E`. -/
theorem nonSplitCartanHermitianSL_le_twistedHermitianSL (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    nonSplitCartanHermitianSL F E ≤ twistedHermitianSL F E := by
  intro M hM; rw [mem_nonSplitCartanHermitianSL_iff] at hM; rw [mem_twistedHermitianSL_iff]
  exact ⟨hM.2.2, by rw [hM.1, hM.2.1, zero_pow Nat.card_pos.ne']⟩

end NonSplitCartanSL

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

section AffineSubgroups

/-- The projective upper-triangular Borel subgroup of `PSL(2, F)`. -/
def upperBorelPSL (F : Type*) [Field F] : Subgroup PSL(2, F) :=
  (TauCeti.SL2Borel F).map (QuotientGroup.mk' (Subgroup.center SL(2, F)))

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.upperBorelPSL`. -/
theorem upperBorelPSL_def (F : Type*) [Field F] :
    upperBorelPSL F = (TauCeti.SL2Borel F).map (QuotientGroup.mk' (Subgroup.center SL(2, F))) :=
  by rfl

/-- Membership criterion for `Matrix.ProjectiveSpecialLinearGroup.upperBorelPSL`. -/
@[simp]
theorem mem_upperBorelPSL_iff {F : Type*} [Field F] {g : PSL(2, F)} :
    g ∈ upperBorelPSL F ↔
      ∃ M : SL(2, F), (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ (M : PSL(2, F)) = g := by
  simp only [upperBorelPSL_def, Subgroup.mem_map, TauCeti.SL2Borel.mem_iff,
    QuotientGroup.mk'_apply]

private noncomputable def nonSplitCartanPSLOf (F E : Type*) [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) : Subgroup PSL(2, F) :=
  (((Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL F E).subgroupOf
      (Matrix.SpecialLinearGroup.twistedHermitianSL F E)).map
    (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquivOf F E hβ).toMonoidHom).map
      (QuotientGroup.mk' (Subgroup.center SL(2, F)))

/-- The projective non-split Cartan torus of `PSL(2, F)` realized via the quadratic extension
`E / F`. -/
noncomputable def nonSplitCartanPSL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : Subgroup PSL(2, F) :=
  (((Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL F E).subgroupOf
      (Matrix.SpecialLinearGroup.twistedHermitianSL F E)).map
    (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).toMonoidHom).map
      (QuotientGroup.mk' (Subgroup.center SL(2, F)))

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.nonSplitCartanPSL`. -/
theorem nonSplitCartanPSL_def (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    nonSplitCartanPSL F E =
      (((Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL F E).subgroupOf
          (Matrix.SpecialLinearGroup.twistedHermitianSL F E)).map
        (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).toMonoidHom).map
          (QuotientGroup.mk' (Subgroup.center SL(2, F))) := by
  rfl

private theorem psl_conjGL_smul {E : Type*} [Field E] [DecidableEq E]
    (P : GL (Fin 2) E) (M : SL(2, E)) (w : OnePoint E) :
    ((Matrix.SpecialLinearGroup.conjGL P M : SL(2, E)) : PSL(2, E)) • w =
      P • ((M : PSL(2, E)) • (P⁻¹ • w)) := by
  rw [OnePoint.pslMk_smul, OnePoint.pslMk_smul, ← mul_smul, ← mul_smul]
  congr 1; apply Units.ext; simp [Matrix.SpecialLinearGroup.coe_conjGL, Matrix.mul_assoc]

private theorem conj_smul_eq_self_iff {G X : Type*} [Group G] [MulAction G X]
    (g h : G) (w : X) : (g⁻¹ * h * g) • w = w ↔ h • (g • w) = g • w := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

section

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [DecidableEq E]

private theorem twistedHermitianConjGL_smul_neg {β : E} (hβ : β ∉ Set.range (algebraMap F E)) :
    (Matrix.SpecialLinearGroup.twistedHermitianConjGL F E hβ : GL (Fin 2) E) •
        ((-β : E) : OnePoint E) = (0 : E) := by
  have hden : -β + β ^ Nat.card F ≠ 0 := fun h ↦ hβ
    ((Matrix.SpecialLinearGroup.mem_range_algebraMap_iff_pow_natCard F E).mpr
      (by linear_combination h))
  have hQ := Matrix.SpecialLinearGroup.coe_twistedHermitianConjGL F E hβ
  rw [OnePoint.smul_some_eq_ite]; simp only [hQ, Matrix.of_apply]
  change (if (1 : E) * (-β) + β ^ Nat.card F = 0 then (∞ : OnePoint E)
    else ↑(((1 : E) * (-β) + β) / ((1 : E) * (-β) + β ^ Nat.card F))) = (0 : E)
  simp [hden]

private theorem mem_nonSplitCartanPSLOf_iff_smul_neg_eq {β : E}
    (hβ : β ∉ Set.range (algebraMap F E)) {h : PSL(2, F)} :
    h ∈ nonSplitCartanPSLOf F E hβ ↔
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F E) h • ((-β : E) : OnePoint E) =
        ((-β : E) : OnePoint E) := by
  let Q := Matrix.SpecialLinearGroup.twistedHermitianConjGL F E hβ
  have hQ0 : Q • ((-β : E) : OnePoint E) = (0 : E) := twistedHermitianConjGL_smul_neg hβ
  have hQinv0 : Q⁻¹ • ((0 : E) : OnePoint E) = (-β : E) := by rw [inv_smul_eq_iff, hQ0]
  constructor
  · rintro ⟨N, ⟨D, hD, rfl⟩, rfl⟩
    rw [QuotientGroup.mk'_apply, TauCeti.SpecialLinear.projectiveMap_mk, MulEquiv.coe_toMonoidHom,
      Matrix.SpecialLinearGroup.map_twistedHermitianSLMulEquivOf, psl_conjGL_smul, inv_inv, hQ0]
    let DM : SL(2, E) := D.1
    have hD_mem := (Matrix.SpecialLinearGroup.mem_nonSplitCartanHermitianSL_iff).mp hD
    have hD11 : (DM : Matrix (Fin 2) (Fin 2) E) 1 1 ≠ 0 := fun h0 ↦ by
      have hd := DM.det_coe
      rw [Matrix.det_fin_two, h0, show DM 0 1 = 0 from hD_mem.1, mul_zero, zero_mul, sub_zero] at hd
      exact one_ne_zero hd.symm
    have hD_fix0 : (DM : PSL(2, E)) • ((0 : E) : OnePoint E) = (0 : E) :=
      mk_smul_zero_eq_coe_iff.mpr ⟨hD11, by simp [show DM 0 1 = 0 from hD_mem.1]⟩
    rw [hD_fix0, hQinv0]
  · intro hfix
    obtain ⟨N, rfl⟩ := QuotientGroup.mk_surjective h
    rw [TauCeti.SpecialLinear.projectiveMap_mk] at hfix
    let M := Matrix.SpecialLinearGroup.conjGL Q (Matrix.SpecialLinearGroup.map (algebraMap F E) N)
    have hM_tw := Matrix.SpecialLinearGroup.conjGL_map_mem_twistedHermitianSL F E hβ N
    have hM_fix0 : (M : PSL(2, E)) • ((0 : E) : OnePoint E) = (0 : E) := by
      rw [show M = Matrix.SpecialLinearGroup.conjGL Q _ from rfl, psl_conjGL_smul,
        hQinv0, hfix, hQ0]
    obtain ⟨_, hM01⟩ := mk_smul_zero_eq_coe_iff.mp hM_fix0
    rw [zero_mul] at hM01
    have hM_tw' := (Matrix.SpecialLinearGroup.mem_twistedHermitianSL_iff).mp hM_tw
    have hM10 : (M : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
      rw [hM_tw'.2, hM01, zero_pow Nat.card_pos.ne']
    exact ⟨N, ⟨⟨M, hM_tw⟩, ⟨hM01, hM10, hM_tw'.1⟩,
      Matrix.SpecialLinearGroup.twistedHermitianSLMulEquivOf_conjGL_map F E hβ N⟩, rfl⟩

private theorem exists_sl2_smul_notMem_range {β w : E}
    (hβ : β ∉ Set.range (algebraMap F E)) (hw : w ∉ Set.range (algebraMap F E)) :
    ∃ g : PSL(2, F),
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F E) g • (β : OnePoint E) = w := by
  have hβ_diff : β - β ^ Nat.card F ≠ 0 := sub_ne_zero.mpr fun h ↦
    hβ ((Matrix.SpecialLinearGroup.mem_range_algebraMap_iff_pow_natCard F E).mpr h.symm)
  have hw_diff : w - w ^ Nat.card F ≠ 0 := sub_ne_zero.mpr fun h ↦
    hw ((Matrix.SpecialLinearGroup.mem_range_algebraMap_iff_pow_natCard F E).mpr h.symm)
  let ι := algebraMap F E; let σ := Matrix.SpecialLinearGroup.quadFrob F E
  let u₀ : E := (w - w ^ Nat.card F) * (β - β ^ Nat.card F)⁻¹
  have hu₀_fix : σ u₀ = u₀ := by
    have hs (x : E) : σ (x - x ^ Nat.card F) = -(x - x ^ Nat.card F) := by
      rw [map_sub, ← Matrix.SpecialLinearGroup.quadFrob_apply,
        Matrix.SpecialLinearGroup.quadFrob_involutive F E x]; ring
    dsimp only [u₀]; rw [map_mul, map_inv₀, hs w, hs β, inv_neg, mul_neg, neg_mul, neg_neg]
  obtain ⟨r, hr⟩ : u₀ ∈ Set.range ι := by
    rw [Matrix.SpecialLinearGroup.mem_range_algebraMap_iff_pow_natCard,
      ← Matrix.SpecialLinearGroup.quadFrob_apply]; exact hu₀_fix
  have hr0 : r ≠ 0 := fun h0 ↦ (mul_ne_zero hw_diff (inv_ne_zero hβ_diff))
    (by dsimp only [u₀] at hr; rw [← hr, h0, map_zero])
  obtain ⟨z, hz⟩ := Matrix.SpecialLinearGroup.exists_mul_pow_natCard_eq F E r⁻¹
  obtain ⟨c, d, hcd⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E hβ z
  obtain ⟨a, b, hab⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E hβ (z * w)
  have hσ_aff (x y : F) : (ι y + ι x * β) ^ Nat.card F = ι y + ι x * (β ^ Nat.card F) := by
    rw [← Matrix.SpecialLinearGroup.quadFrob_apply]; change σ (ι y + ι x * β) = _
    rw [map_add, map_mul, (Matrix.SpecialLinearGroup.quadFrob F E).commutes,
      (Matrix.SpecialLinearGroup.quadFrob F E).commutes, Matrix.SpecialLinearGroup.quadFrob_apply]
  have hdet : a * d - b * c = 1 := by
    have hmul_eq : ι (a * d - b * c) * (β - β ^ Nat.card F) = β - β ^ Nat.card F := by
      calc ι (a * d - b * c) * (β - β ^ Nat.card F)
          = (ι b + ι a * β) * (ι d + ι c * (β ^ Nat.card F)) -
              (ι b + ι a * (β ^ Nat.card F)) * (ι d + ι c * β) := by
            simp only [map_sub, map_mul]; ring
        _ = (z * w) * z ^ Nat.card F - (z * w) ^ Nat.card F * z := by
            rw [← hσ_aff c d, ← hσ_aff a b, ← hab, ← hcd]
        _ = (z * z ^ Nat.card F) * (w - w ^ Nat.card F) := by rw [mul_pow]; ring
        _ = (β - β ^ Nat.card F) * ((w - w ^ Nat.card F)⁻¹ * (w - w ^ Nat.card F)) := by
            rw [hz, show (algebraMap F E) r⁻¹ = u₀⁻¹ by change ι r⁻¹ = _; rw [map_inv₀, hr]]
            dsimp only [u₀]; rw [mul_inv, inv_inv]; ring
        _ = β - β ^ Nat.card F := by rw [inv_mul_cancel₀ hw_diff, mul_one]
    exact ι.injective ((mul_right_cancel₀ hβ_diff (by rw [hmul_eq, one_mul])).trans
      (map_one ι).symm)
  let M : SL(2, F) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d, by rw [Matrix.det_fin_two]; simpa using hdet⟩
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    rw [hz0, zero_mul] at hz; exact inv_ne_zero hr0 (ι.injective (hz.symm.trans (map_zero ι).symm))
  have hden : ι c * β + ι d ≠ 0 := by rwa [add_comm (ι c * β), ← hcd]
  refine ⟨(M : PSL(2, F)), ?_⟩
  rw [TauCeti.SpecialLinear.projectiveMap_mk, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply]
  change (if ι c * β + ι d = 0 then (∞ : OnePoint E)
    else ↑((ι a * β + ι b) / (ι c * β + ι d))) = w
  simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [show ι a * β + ι b = z * w by rw [hab]; ring,
    show ι c * β + ι d = z by rw [hcd]; ring, mul_div_cancel_left₀ _ hz_ne]

end

/-- Different choices of non-base generator `β ∉ Set.range (algebraMap F E)` produce
`PSL(2, F)`-conjugate non-split Cartan subgroups. -/
theorem isConj_nonSplitCartanPSL (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {β : E} (hβ : β ∉ Set.range (algebraMap F E)) :
    ∃ g : PSL(2, F),
      (((Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL F E).subgroupOf
          (Matrix.SpecialLinearGroup.twistedHermitianSL F E)).map
        (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquivOf F E hβ).toMonoidHom).map
          (QuotientGroup.mk' (Subgroup.center SL(2, F))) =
        (nonSplitCartanPSL F E).map (MulAut.conj g).toMonoidHom := by
  classical
  let β₀ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hβ₀ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
  have hnegβ₀ : -β₀ ∉ Set.range (algebraMap F E) := fun ⟨a, ha⟩ ↦
    hβ₀ ⟨-a, by rw [map_neg, ha, neg_neg]⟩
  have hnegβ : -β ∉ Set.range (algebraMap F E) := fun ⟨a, ha⟩ ↦
    hβ ⟨-a, by rw [map_neg, ha, neg_neg]⟩
  obtain ⟨g, hg⟩ := exists_sl2_smul_notMem_range (F := F) (E := E) hnegβ₀ hnegβ
  refine ⟨g, ?_⟩; ext h
  change h ∈ nonSplitCartanPSLOf F E hβ ↔
    h ∈ (nonSplitCartanPSLOf F E hβ₀).map (MulAut.conj g).toMonoidHom
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_nonSplitCartanPSLOf_iff_smul_neg_eq hβ,
    mem_nonSplitCartanPSLOf_iff_smul_neg_eq hβ₀, map_mul, map_mul, map_inv,
    conj_smul_eq_self_iff, hg]

/-- A subgroup `H ≤ PSL(2, F)` is *affine relative to a quadratic extension `E / F`* if it is
contained in a `PSL(2, F)`-conjugate of `upperBorelPSL F` or `nonSplitCartanPSL F E`. -/
def IsAffineSubgroupIn (F E : Type*) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (H : Subgroup PSL(2, F)) : Prop :=
  (∃ g : PSL(2, F), H ≤ (upperBorelPSL F).map (MulAut.conj g).toMonoidHom) ∨
    (∃ g : PSL(2, F), H ≤ (nonSplitCartanPSL F E).map (MulAut.conj g).toMonoidHom)

/-- Characterization of `Matrix.ProjectiveSpecialLinearGroup.IsAffineSubgroupIn`. -/
theorem isAffineSubgroupIn_iff (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (H : Subgroup PSL(2, F)) :
    IsAffineSubgroupIn F E H ↔
      (∃ g : PSL(2, F), H ≤ (upperBorelPSL F).map (MulAut.conj g).toMonoidHom) ∨
        (∃ g : PSL(2, F), H ≤ (nonSplitCartanPSL F E).map (MulAut.conj g).toMonoidHom) := by
  rfl

/-- A subgroup `H ≤ PSL(2, F)` is *affine* if it is affine relative to the canonical quadratic
extension `FiniteField.Extension F (ringChar F) 2`. -/
def IsAffineSubgroup (F : Type*) [Field F] [Finite F] (H : Subgroup PSL(2, F)) : Prop :=
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : Algebra.IsQuadraticExtension F (FiniteField.Extension F (ringChar F) 2) :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := FiniteField.finrank_extension F (ringChar F) 2 }
  IsAffineSubgroupIn F (FiniteField.Extension F (ringChar F) 2) H

private theorem projectiveMap_smul_onePoint_map {K L : Type*} [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] (f : K →+* L) (h : PSL(2, K)) (x : OnePoint K) :
    TauCeti.SpecialLinear.projectiveMap 2 f h • OnePoint.map f x = OnePoint.map f (h • x) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective h
  rw [TauCeti.SpecialLinear.projectiveMap_mk, OnePoint.pslMk_smul, OnePoint.pslMk_smul,
    OnePoint.map_smul, Matrix.SpecialLinearGroup.toGL_map]

private theorem mem_upperBorelPSL_iff_smul_infty {F : Type*} [Field F] [DecidableEq F]
    {g : PSL(2, F)} : g ∈ upperBorelPSL F ↔ g • (∞ : OnePoint F) = ∞ := by
  rw [mem_upperBorelPSL_iff]
  exact ⟨fun ⟨M, hM, hMg⟩ ↦ hMg ▸ (mk_smul_infty_eq_infty_iff M).mpr hM,
    fun hinf ↦ let ⟨M, hM⟩ := QuotientGroup.mk_surjective g
      ⟨M, (mk_smul_infty_eq_infty_iff M).mp (hM ▸ hinf), hM⟩⟩

/-- **Geometric characterization of affine subgroups**: `H ≤ PSL(2, F)` is affine relative to a
quadratic extension `E / F` if and only if the elements of `H` share a common fixed point on
`OnePoint E`. -/
theorem isAffineSubgroupIn_iff_exists_fixedPoint {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] [DecidableEq E]
    (H : Subgroup PSL(2, F)) :
    IsAffineSubgroupIn F E H ↔
      ∃ w : OnePoint E, ∀ h ∈ H,
        TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F E) h • w = w := by
  classical
  let ι : F →+* E := algebraMap F E; let ιP := TauCeti.SpecialLinear.projectiveMap 2 ι
  let β₀ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hβ₀ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
  have hnegβ₀ : -β₀ ∉ Set.range ι := fun ⟨a, ha⟩ ↦ hβ₀ ⟨-a, by rw [map_neg, ha, neg_neg]⟩
  constructor
  · rintro (⟨g, hg⟩ | ⟨g, hg⟩)
    · refine ⟨ιP g • (∞ : OnePoint E), fun h hh ↦ ?_⟩
      have hconj := hg hh
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_upperBorelPSL_iff_smul_infty] at hconj
      have hfixE : ιP (g⁻¹ * h * g) • (∞ : OnePoint E) = ∞ := by
        change ιP (g⁻¹ * h * g) • OnePoint.map ι (∞ : OnePoint F) = OnePoint.map ι (∞ : OnePoint F)
        rw [projectiveMap_smul_onePoint_map, hconj]
      rwa [map_mul, map_mul, map_inv, conj_smul_eq_self_iff] at hfixE
    · refine ⟨ιP g • ((-β₀ : E) : OnePoint E), fun h hh ↦ ?_⟩
      have hconj := hg hh; rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hconj
      have hfix := (mem_nonSplitCartanPSLOf_iff_smul_neg_eq hβ₀).mp hconj
      rwa [map_mul, map_mul, map_inv, conj_smul_eq_self_iff] at hfix
  · rintro ⟨w, hw⟩
    by_cases hbase : ∃ w₀ : OnePoint F, OnePoint.map ι w₀ = w
    · obtain ⟨w₀, rfl⟩ := hbase
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, F) (∞ : OnePoint F) w₀
      refine Or.inl ⟨g, fun h hh ↦ ?_⟩
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_upperBorelPSL_iff_smul_infty]
      have hfix_map : OnePoint.map ι ((g⁻¹ * h * g) • (∞ : OnePoint F)) = OnePoint.map ι ∞ := by
        rw [← projectiveMap_smul_onePoint_map, map_mul, map_mul, map_inv, conj_smul_eq_self_iff,
          projectiveMap_smul_onePoint_map, hg, hw h hh]
      exact Option.map_injective ι.injective hfix_map
    · have hw_coe : ∃ z : E, (z : OnePoint E) = w ∧ z ∉ Set.range ι := by
        induction w using OnePoint.rec with
        | infty => exact absurd ⟨∞, rfl⟩ hbase
        | coe z => exact ⟨z, rfl, fun ⟨a, ha⟩ ↦
            hbase ⟨(a : OnePoint F), by change (ι a : OnePoint E) = z; rw [ha]⟩⟩
      obtain ⟨z, rfl, hz⟩ := hw_coe
      obtain ⟨g, hg⟩ := exists_sl2_smul_notMem_range (F := F) (E := E) hnegβ₀ hz
      refine Or.inr ⟨g, fun h hh ↦ ?_⟩
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      change g⁻¹ * h * g ∈ nonSplitCartanPSLOf F E hβ₀
      rw [mem_nonSplitCartanPSLOf_iff_smul_neg_eq hβ₀, map_mul, map_mul, map_inv,
        conj_smul_eq_self_iff, hg, hw h hh]

/-- Invariance of affine subgroups across arbitrary quadratic extensions of finite fields. -/
theorem isAffineSubgroup_iff_isAffineSubgroupIn (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (H : Subgroup PSL(2, F)) : IsAffineSubgroup F H ↔ IsAffineSubgroupIn F E H := by
  classical
  let p := ringChar F; let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F; let E₀ := FiniteField.Extension F p 2
  let _ : Algebra.IsQuadraticExtension F E₀ :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := FiniteField.finrank_extension F p 2 }
  let e₀ : E₀ ≃ₐ[F] E :=
    (FiniteField.algEquivExtension F p 2 E (Algebra.IsQuadraticExtension.finrank_eq_two F E)).symm
  have hcomp : e₀.toRingHom.comp (algebraMap F E₀) = algebraMap F E := by ext a; exact e₀.commutes a
  have hcomp_symm : e₀.symm.toRingHom.comp (algebraMap F E) = algebraMap F E₀ := by
    ext a; exact e₀.symm.commutes a
  change IsAffineSubgroupIn F E₀ H ↔ IsAffineSubgroupIn F E H
  rw [isAffineSubgroupIn_iff_exists_fixedPoint (F := F) (E := E₀) H,
    isAffineSubgroupIn_iff_exists_fixedPoint (F := F) (E := E) H]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨OnePoint.map e₀.toRingHom w, fun h hh ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨OnePoint.map e₀.symm.toRingHom w, fun h hh ↦ ?_⟩⟩
  · rw [← hcomp, ← TauCeti.SpecialLinear.projectiveMap_comp, MonoidHom.comp_apply,
      projectiveMap_smul_onePoint_map, hw h hh]
  · rw [← hcomp_symm, ← TauCeti.SpecialLinear.projectiveMap_comp, MonoidHom.comp_apply,
      projectiveMap_smul_onePoint_map, hw h hh]

end AffineSubgroups

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 3. Macbeath's Theorem 2: singularity iff projective subgroup is affine -/

namespace Matrix.SpecialLinearGroup

section MacbeathTheorem

/-- Every monic polynomial of degree `2` over a finite field `F` has a root in any quadratic
extension `E / F`. -/
theorem exists_root_monic_deg_two_of_isQuadraticExtension (F E : Type*) [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (f : Polynomial F) (hmon : f.Monic) (hdeg : f.natDegree = 2) :
    ∃ x : E, Polynomial.aeval x f = 0 := by
  by_cases hirr : Irreducible f
  · let p := ringChar F
    let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    let _ : CharP F p := ringChar.charP F
    let _ : Fact (Irreducible f) := ⟨hirr⟩
    have hdeg_adj : Module.finrank F (AdjoinRoot f) = 2 := by
      change Module.finrank F (Polynomial F ⧸ Ideal.span {f}) = 2
      rw [finrank_quotient_span_eq_natDegree, hdeg]
    let φ₁ : AdjoinRoot f ≃ₐ[F] FiniteField.Extension F p 2 :=
      FiniteField.algEquivExtension F p 2 (AdjoinRoot f) hdeg_adj
    let φ₂ : E ≃ₐ[F] FiniteField.Extension F p 2 :=
      FiniteField.algEquivExtension F p 2 E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
    let φ : AdjoinRoot f ≃ₐ[F] E := φ₁.trans φ₂.symm
    refine ⟨φ (AdjoinRoot.root f), ?_⟩
    rw [← AlgEquiv.coe_toAlgHom φ, Polynomial.aeval_algHom_apply φ.toAlgHom (AdjoinRoot.root f) f,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · have hnot_unit : ¬ IsUnit f := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    rw [irreducible_iff] at hirr; push Not at hirr
    obtain ⟨p, q, hfac, hp_nunit, hq_nunit⟩ := hirr hnot_unit
    have hp0 : p ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hfac, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hfac, h, mul_zero])
    have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero fun h ↦ hp_nunit
      (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hp0, h]; rfl))
    have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h ↦ hq_nunit
      (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hq0, h]; rfl))
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hfac, hdeg]
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : p.natDegree = 1)
    exact ⟨algebraMap F E r, by rw [Polynomial.aeval_def, Polynomial.eval₂_at_apply, hfac,
      Polynomial.eval_mul, hr.eq_zero, zero_mul, map_zero]⟩

private theorem exists_conj_upperTriangular_sl2 {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (M : SL(2, F)) :
    ∃ P : SL(2, E),
      ((P * Matrix.SpecialLinearGroup.map (algebraMap F E) M * P⁻¹ : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
  let A : SL(2, E) := Matrix.SpecialLinearGroup.map (algebraMap F E) M
  by_cases hc : (A : Matrix (Fin 2) (Fin 2) E) 1 0 = 0
  · exact ⟨1, by simpa [A] using hc⟩
  · let f : Polynomial F :=
      Polynomial.X ^ 2 - Polynomial.C (M : Matrix (Fin 2) (Fin 2) F).trace * Polynomial.X + 1
    have hmon : f.Monic := by dsimp only [f]; monicity!
    have hdeg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
    obtain ⟨r, hr⟩ := exists_root_monic_deg_two_of_isQuadraticExtension F E f hmon hdeg
    have hr' : r ^ 2 - (A : Matrix (Fin 2) (Fin 2) E).trace * r + 1 = 0 := by
      rw [trace_coe_map]
      simpa only [f, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C] using hr
    set a := (A : Matrix (Fin 2) (Fin 2) E) 0 0
    set b := (A : Matrix (Fin 2) (Fin 2) E) 0 1
    set c := (A : Matrix (Fin 2) (Fin 2) E) 1 0
    set d := (A : Matrix (Fin 2) (Fin 2) E) 1 1
    have hdetA : a * d - b * c = 1 := by have h := A.det_coe; rwa [Matrix.det_fin_two] at h
    have htrA : (A : Matrix (Fin 2) (Fin 2) E).trace = a + d := Matrix.trace_fin_two _
    let R : SL(2, E) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => r - d | 0, 1 => -c⁻¹ | 1, 0 => c | 1, 1 => 0, by
      rw [Matrix.det_fin_two]; simp [hc]⟩
    refine ⟨R⁻¹, ?_⟩; rw [inv_inv]
    have hbc : b * c = (a - r) * (d - r) := by
      have := htrA ▸ hr'; linear_combination -hdetA - this
    have hpoly : a * (r - d) + b * c = r * (r - d) := by linear_combination hbc
    have hR00 : (R : Matrix (Fin 2) (Fin 2) E) 0 0 = r - d := rfl
    have hR10' : (R : Matrix (Fin 2) (Fin 2) E) 1 0 = c := rfl
    have hR10 : (R⁻¹ : SL(2, E)) 1 0 = -(R 1 0) := inv_apply_one_zero R
    have hR11 : (R⁻¹ : SL(2, E)) 1 1 = R 0 0 := inv_apply_one_one R
    rw [coe_mul, coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hR10, hR11, hR00, hR10']
    calc (-c * a + (r - d) * c) * (r - d) + (-c * b + (r - d) * d) * c
        = -c * (a * (r - d) + b * c) + (r - d) * (c * (r - d) + d * c) := by ring
      _ = 0 := by rw [hpoly]; ring

private theorem smul_inv_of_conj_smul {E : Type*} [Field E] [DecidableEq E]
    (P M : SL(2, E)) {w : OnePoint E}
    (h : ((P * M * P⁻¹ : SL(2, E)) : PSL(2, E)) • w = w) :
    (M : PSL(2, E)) • ((P⁻¹ : PSL(2, E)) • w) = (P⁻¹ : PSL(2, E)) • w := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul, mul_smul] at h
  exact (inv_smul_eq_iff.mpr h.symm).symm

private theorem exists_fixedPoint_sl2 {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] [DecidableEq E]
    (M : SL(2, F)) :
    ∃ w : OnePoint E,
      (Matrix.SpecialLinearGroup.map (algebraMap F E) M : PSL(2, E)) • w = w := by
  obtain ⟨P, hP⟩ := exists_conj_upperTriangular_sl2 (E := E) M
  exact ⟨(P⁻¹ : PSL(2, E)) • (∞ : OnePoint E), smul_inv_of_conj_smul P _
    ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff _).mpr hP)⟩

private theorem frickeDisc_eq_trace_commutatorElement_sub_two {R : Type*} [CommRing R]
    (t : SL2Triple R) :
    frickeDisc (t.X : Matrix (Fin 2) (Fin 2) R).trace (t.Y : Matrix (Fin 2) (Fin 2) R).trace
        (t.Z : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅t.X, t.Y⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 := by
  rw [frickeDisc_def, ← t.trace_coe_mul_xy,
    Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two]
  ring

private theorem trace_commutator_eq_two_of_upperTriangular {E : Type*} [Field E]
    {X Y : SL(2, E)} (hX : (X : Matrix (Fin 2) (Fin 2) E) 1 0 = 0)
    (hY : (Y : Matrix (Fin 2) (Fin 2) E) 1 0 = 0) :
    ((⁅X, Y⁆ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E).trace = 2 := by
  let XB : TauCeti.SL2Borel E := ⟨X, TauCeti.SL2Borel.mem_iff.mpr hX⟩
  let YB : TauCeti.SL2Borel E := ⟨Y, TauCeti.SL2Borel.mem_iff.mpr hY⟩
  let CB : TauCeti.SL2Borel E := ⁅XB, YB⁆
  have hCB : (CB : SL(2, E)) = ⁅X, Y⁆ := rfl
  have hdiag0 : TauCeti.SL2Borel.diag CB = 1 := by
    rw [show CB = ⁅XB, YB⁆ from rfl, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv, mul_right_comm _ (TauCeti.SL2Borel.diag YB), mul_inv_cancel,
      one_mul, mul_inv_cancel]
  have h00 : ((⁅X, Y⁆ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 0 0 = 1 := by
    rw [← hCB, ← TauCeti.SL2Borel.diag_val, hdiag0, Units.val_one]
  have h10 : ((⁅X, Y⁆ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
    rw [← hCB]; exact TauCeti.SL2Borel.apply_one_zero CB
  have h11 : ((⁅X, Y⁆ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 1 = 1 := by
    have hd := (⁅X, Y⁆ : SL(2, E)).det_coe
    rwa [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero, one_mul] at hd
  rw [Matrix.trace_fin_two, h00, h11]; ring

private theorem conj_upper_diag_entries {E : Type*} [Field E]
    (X' : SL(2, E)) (hX'10 : (X' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0)
    (hX'11 : (X' : Matrix (Fin 2) (Fin 2) E) 1 1 = ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹)
    (hdiag : (X' : Matrix (Fin 2) (Fin 2) E) 0 0 ≠ ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹) :
    let α := (X' : Matrix (Fin 2) (Fin 2) E) 0 0
    let β := (X' : Matrix (Fin 2) (Fin 2) E) 0 1
    let u : SL(2, E) := transvection (zero_ne_one' (Fin 2)) (β * (α - α⁻¹)⁻¹)
    let X'' : SL(2, E) := u * X' * u⁻¹
    (X'' : Matrix (Fin 2) (Fin 2) E) 0 0 = α ∧ (X'' : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∧
      (X'' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 ∧ (X'' : Matrix (Fin 2) (Fin 2) E) 1 1 = α⁻¹ := by
  have hdiff : (X' : Matrix (Fin 2) (Fin 2) E) 0 0 -
      ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹ ≠ 0 := sub_ne_zero.mpr hdiag
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [coe_mul, transvection_coe, transvection_inv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, true_and, and_true, false_and, and_false, hX'10, hX'11, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul]
  calc (X' : Matrix (Fin 2) (Fin 2) E) 0 0 * -((X' : Matrix (Fin 2) (Fin 2) E) 0 1 *
        ((X' : Matrix (Fin 2) (Fin 2) E) 0 0 - ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹)⁻¹) +
      ((X' : Matrix (Fin 2) (Fin 2) E) 0 1 + (X' : Matrix (Fin 2) (Fin 2) E) 0 1 *
        ((X' : Matrix (Fin 2) (Fin 2) E) 0 0 - ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹)⁻¹ *
        ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹)
      = (X' : Matrix (Fin 2) (Fin 2) E) 0 1 * (1 - ((X' : Matrix (Fin 2) (Fin 2) E) 0 0 -
          ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹) * ((X' : Matrix (Fin 2) (Fin 2) E) 0 0 -
          ((X' : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹)⁻¹) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hdiff, sub_self, mul_zero]

private theorem exists_fixedPoint_of_diag_conj {E : Type*} [Field E] [DecidableEq E]
    (Q X Y X'' Y'' : SL(2, E)) (hX : Q * X * Q⁻¹ = X'') (hY : Q * Y * Q⁻¹ = Y'')
    (hX01 : (X'' : Matrix (Fin 2) (Fin 2) E) 0 1 = 0)
    (hX10 : (X'' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0)
    (hqr : (Y'' : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 ∨
      (Y'' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0) :
    ∃ w : OnePoint E, (X : PSL(2, E)) • w = w ∧ (Y : PSL(2, E)) • w = w := by
  rcases hqr with hY01 | hY10
  · have hnz (M : SL(2, E)) (h01 : (M : Matrix (Fin 2) (Fin 2) E) 0 1 = 0) :
        (M : Matrix (Fin 2) (Fin 2) E) 1 1 ≠ 0 := fun h0 ↦ by
      have hd := M.det_coe; rw [Matrix.det_fin_two, h0, h01, mul_zero, zero_mul, sub_zero] at hd
      exact one_ne_zero hd.symm
    exact ⟨(Q⁻¹ : PSL(2, E)) • ((0 : E) : OnePoint E),
      smul_inv_of_conj_smul Q X (hX ▸
        Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff.mpr
          ⟨hnz X'' hX01, by simp [hX01]⟩),
      smul_inv_of_conj_smul Q Y (hY ▸
        Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff.mpr
          ⟨hnz Y'' hY01, by simp [hY01]⟩)⟩
  · exact ⟨(Q⁻¹ : PSL(2, E)) • (∞ : OnePoint E),
      smul_inv_of_conj_smul Q X
        (hX ▸ (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff X'').mpr hX10),
      smul_inv_of_conj_smul Q Y
        (hY ▸ (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff Y'').mpr hY10)⟩

/-- **Macbeath's geometric singularity criterion**: an `SL2Triple F` is singular if and only if
its projective generators share a common fixed point in `OnePoint E` for a quadratic extension
`E / F`. Holds uniformly across all characteristics, including characteristic `2`. -/
theorem SL2Triple.isSingular_iff_exists_common_fixedPoint {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] [DecidableEq E]
    (t : SL2Triple F) :
    t.IsSingular ↔ ∃ w : OnePoint E,
      ∀ h ∈ (Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F))).map
        (QuotientGroup.mk' (Subgroup.center SL(2, F))),
        TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F E) h • w = w := by
  let ι : F →+* E := algebraMap F E
  let H : Subgroup PSL(2, F) := (Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F))).map
    (QuotientGroup.mk' (Subgroup.center SL(2, F)))
  have hH_iff (w : OnePoint E) :
      (∀ h ∈ H, TauCeti.SpecialLinear.projectiveMap 2 ι h • w = w) ↔
        (Matrix.SpecialLinearGroup.map ι t.X : PSL(2, E)) • w = w ∧
          (Matrix.SpecialLinearGroup.map ι t.Y : PSL(2, E)) • w = w := by
    constructor
    · intro hw
      have hx : (t.X : PSL(2, F)) ∈ H := ⟨t.X, Subgroup.subset_closure (by simp), rfl⟩
      have hy : (t.Y : PSL(2, F)) ∈ H := ⟨t.Y, Subgroup.subset_closure (by simp), rfl⟩
      exact ⟨by simpa [TauCeti.SpecialLinear.projectiveMap_mk] using hw _ hx,
        by simpa [TauCeti.SpecialLinear.projectiveMap_mk] using hw _ hy⟩
    · rintro ⟨hwX, hwY⟩ _ ⟨M, hM, rfl⟩
      rw [QuotientGroup.mk'_apply, TauCeti.SpecialLinear.projectiveMap_mk]
      have hsub : Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F)) ≤
          Subgroup.comap ((QuotientGroup.mk' (Subgroup.center SL(2, E))).comp
            (Matrix.SpecialLinearGroup.map ι)) (MulAction.stabilizer PSL(2, E) w) := by
        rw [Subgroup.closure_le]
        intro A hA; rcases hA with rfl | rfl | rfl
        · exact MulAction.mem_stabilizer_iff.mpr hwX
        · exact MulAction.mem_stabilizer_iff.mpr hwY
        · change (Matrix.SpecialLinearGroup.map ι t.Z : PSL(2, E)) • w = w
          rw [t.z_eq_inv_mul, map_inv, map_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
            inv_smul_eq_iff, mul_smul, hwY, hwX]
      exact hsub hM
  dsimp only [H, ι] at hH_iff; simp_rw [hH_iff]
  constructor
  · intro hsing
    rw [SL2Triple.isSingular_iff, frickeDisc_eq_trace_commutatorElement_sub_two] at hsing
    have htr_comm : ((⁅SpecialLinearGroup.map ι t.X, SpecialLinearGroup.map ι t.Y⁆ : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E).trace - 2 = 0 := by
      rw [← map_commutatorElement, trace_coe_map, ← map_ofNat ι 2, ← map_sub, hsing, map_zero]
    obtain ⟨P, hP⟩ := exists_conj_upperTriangular_sl2 (E := E) t.X
    let X' : SL(2, E) := P * SpecialLinearGroup.map ι t.X * P⁻¹
    let Y' : SL(2, E) := P * SpecialLinearGroup.map ι t.Y * P⁻¹
    have hcomm' : ⁅X', Y'⁆ =
        P * ⁅SpecialLinearGroup.map ι t.X, SpecialLinearGroup.map ι t.Y⁆ * P⁻¹ := by
      dsimp only [X', Y']; rw [commutatorElement_def, commutatorElement_def]; group
    have htr_comm' : ((X' : Matrix (Fin 2) (Fin 2) E) * Y' - Y' * X').det = 0 := by
      rw [← neg_eq_zero, ← trace_commutatorElement_sub_two_fin_two, hcomm', ← conjGL_toGL,
        trace_coe_conjGL]; exact htr_comm
    set α : E := (X' : Matrix (Fin 2) (Fin 2) E) 0 0
    set β : E := (X' : Matrix (Fin 2) (Fin 2) E) 0 1
    have hX'10 : (X' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := hP
    have hX'det : α * (X' : Matrix (Fin 2) (Fin 2) E) 1 1 = 1 := by
      have hd := X'.det_coe; rwa [Matrix.det_fin_two, hX'10, mul_zero, sub_zero] at hd
    have hα0 : α ≠ 0 := left_ne_zero_of_mul_eq_one hX'det
    have hX'11 : (X' : Matrix (Fin 2) (Fin 2) E) 1 1 = α⁻¹ := eq_inv_of_mul_eq_one_right hX'det
    by_cases hdiag : α = α⁻¹
    · have hC : ((X' : Matrix (Fin 2) (Fin 2) E) * Y' - Y' * X').det =
          -(β * (Y' : Matrix (Fin 2) (Fin 2) E) 1 0) ^ 2 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hX'10, hX'11, ← hdiag,
          zero_mul, mul_zero, add_zero, zero_add]
        change (α * Y' 0 0 + β * Y' 1 0 - Y' 0 0 * α) * (α * Y' 1 1 - (Y' 1 0 * β + Y' 1 1 * α)) -
          _ = -(β * Y' 1 0) ^ 2; ring
      rw [hC, neg_eq_zero, sq_eq_zero_iff, mul_eq_zero] at htr_comm'
      rcases htr_comm' with hβ0 | hY'10
      · have hX'01 : (X' : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 := hβ0
        have hX'_scalar : (X' : PSL(2, E)) = 1 := by
          rw [← QuotientGroup.mk_one, QuotientGroup.eq, mem_center_iff]
          refine ⟨α, by rw [Fintype.card_fin, sq]; nth_rw 2 [hdiag]; exact mul_inv_cancel₀ hα0, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.scalar_apply, hX'10, hX'11, ← hdiag, hX'01, α]
        obtain ⟨w₀, hw₀⟩ := exists_fixedPoint_sl2 (E := E) t.Y
        refine ⟨w₀, ?_, hw₀⟩
        have hP_eq : (P : PSL(2, E)) * (SpecialLinearGroup.map ι t.X : PSL(2, E)) *
            (P⁻¹ : PSL(2, E)) = 1 := by
          simpa [X', QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hX'_scalar
        have hX_eq : (SpecialLinearGroup.map ι t.X : PSL(2, E)) = 1 := by
          have := congrArg (fun z : PSL(2, E) ↦ (P⁻¹ : PSL(2, E)) * z * P) hP_eq
          simpa [mul_assoc] using this
        rw [hX_eq, one_smul]
      · exact ⟨(P⁻¹ : PSL(2, E)) • (∞ : OnePoint E),
          smul_inv_of_conj_smul P _
            ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff X').mpr hX'10),
          smul_inv_of_conj_smul P _
            ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff Y').mpr hY'10)⟩
    · let u : SL(2, E) := transvection (zero_ne_one' (Fin 2)) (β * (α - α⁻¹)⁻¹)
      let X'' : SL(2, E) := u * X' * u⁻¹; let Y'' : SL(2, E) := u * Y' * u⁻¹
      obtain ⟨hX''00, hX''01, hX''10, hX''11⟩ := conj_upper_diag_entries X' hX'10 hX'11 hdiag
      have h00 : (X'' : Matrix (Fin 2) (Fin 2) E) 0 0 = α := hX''00
      have h01 : (X'' : Matrix (Fin 2) (Fin 2) E) 0 1 = 0 := hX''01
      have h10 : (X'' : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := hX''10
      have h11 : (X'' : Matrix (Fin 2) (Fin 2) E) 1 1 = α⁻¹ := hX''11
      have hcomm'' : ⁅X'', Y''⁆ = u * ⁅X', Y'⁆ * u⁻¹ := by
        dsimp only [X'', Y'']; rw [commutatorElement_def, commutatorElement_def]; group
      have htr_comm'' : ((X'' : Matrix (Fin 2) (Fin 2) E) * Y'' - Y'' * X'').det = 0 := by
        rw [← neg_eq_zero, ← trace_commutatorElement_sub_two_fin_two, hcomm'', ← conjGL_toGL,
          trace_coe_conjGL, trace_commutatorElement_sub_two_fin_two, neg_eq_zero]; exact htr_comm'
      have hC'' : ((X'' : Matrix (Fin 2) (Fin 2) E) * Y'' - Y'' * X'').det =
          (Y'' : Matrix (Fin 2) (Fin 2) E) 0 1 * (Y'' : Matrix (Fin 2) (Fin 2) E) 1 0 *
            (α - α⁻¹) ^ 2 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h00, h11]; ring
      rw [hC'', mul_eq_zero, mul_eq_zero] at htr_comm''
      exact exists_fixedPoint_of_diag_conj (u * P) (SpecialLinearGroup.map ι t.X)
        (SpecialLinearGroup.map ι t.Y) X'' Y''
        (by dsimp only [X', X'']; group) (by dsimp only [Y', Y'']; group) h01 h10
        (htr_comm''.resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hdiag)))
  · rintro ⟨w, hwX, hwY⟩
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, E) w (∞ : OnePoint E)
    obtain ⟨P, rfl⟩ := QuotientGroup.mk_surjective σ
    have h10_of (M : SL(2, E)) (hw : (M : PSL(2, E)) • w = w) :
        ((P * M * P⁻¹ : SL(2, E)) : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
      rw [← Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul, mul_smul,
        ← hσ, inv_smul_smul, hw]
    have htr2 := trace_commutator_eq_two_of_upperTriangular (h10_of _ hwX) (h10_of _ hwY)
    have hcomm' : ⁅P * SpecialLinearGroup.map ι t.X * P⁻¹,
        P * SpecialLinearGroup.map ι t.Y * P⁻¹⁆ =
        P * ⁅SpecialLinearGroup.map ι t.X, SpecialLinearGroup.map ι t.Y⁆ * P⁻¹ := by
      rw [commutatorElement_def, commutatorElement_def]; group
    have htr_map : ((⁅SpecialLinearGroup.map ι t.X, SpecialLinearGroup.map ι t.Y⁆ : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E).trace = 2 := by
      rwa [hcomm', ← conjGL_toGL, trace_coe_conjGL] at htr2
    rw [← map_commutatorElement, trace_coe_map, ← map_ofNat ι 2] at htr_map
    rw [SL2Triple.isSingular_iff, frickeDisc_eq_trace_commutatorElement_sub_two, sub_eq_zero]
    exact ι.injective htr_map

/-- **Macbeath's Theorem 2 (relative form)**: an `SL2Triple F` is singular if and only if the
projective subgroup generated by `{t.X, t.Y, t.Z}` is affine relative to `E / F`. -/
theorem SL2Triple.isSingular_iff_isAffineSubgroupIn {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (t : SL2Triple F) :
    t.IsSingular ↔
      Matrix.ProjectiveSpecialLinearGroup.IsAffineSubgroupIn F E
        ((Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F))).map
          (QuotientGroup.mk' (Subgroup.center SL(2, F)))) := by
  classical
  exact (t.isSingular_iff_exists_common_fixedPoint (E := E)).trans
    (Matrix.ProjectiveSpecialLinearGroup.isAffineSubgroupIn_iff_exists_fixedPoint _).symm

/-- **Macbeath's Theorem 2**: an `SL2Triple F` is singular if and only if the projective subgroup
generated by `{t.X, t.Y, t.Z}` is affine in `PSL(2, F)`. -/
theorem SL2Triple.isSingular_iff_isAffineSubgroup {F : Type*} [Field F] [Finite F]
    (t : SL2Triple F) :
    t.IsSingular ↔
      Matrix.ProjectiveSpecialLinearGroup.IsAffineSubgroup F
        ((Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F))).map
          (QuotientGroup.mk' (Subgroup.center SL(2, F)))) := by
  let p := ringChar F
  let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F
  let _ : Algebra.IsQuadraticExtension F (FiniteField.Extension F p 2) :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := FiniteField.finrank_extension F p 2 }
  exact (t.isSingular_iff_isAffineSubgroupIn (E := FiniteField.Extension F p 2)).trans
    (Matrix.ProjectiveSpecialLinearGroup.isAffineSubgroup_iff_isAffineSubgroupIn F
      (FiniteField.Extension F p 2) _).symm

end MacbeathTheorem

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-! ### 4. Singerman's theorem: `PSL(2, F)` is reflexive for all finite fields `F` -/

section SingermanTheorem

/-- For every finite field `F` (of any characteristic, including `2`), `⊤ : Subgroup PSL(2, F)` is
never affine. -/
theorem not_isAffineSubgroup_top (F : Type*) [Field F] [Finite F] :
    ¬ IsAffineSubgroup F ⊤ := by
  classical
  let p := ringChar F; let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : CharP F p := ringChar.charP F; let E := FiniteField.Extension F p 2
  let _ : Algebra.IsQuadraticExtension F E :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := FiniteField.finrank_extension F p 2 }
  rw [isAffineSubgroup_iff_isAffineSubgroupIn F E, isAffineSubgroupIn_iff_exists_fixedPoint]
  rintro ⟨w, hw⟩
  have hw_trans := hw (upperRightHom 1) (Subgroup.mem_top _)
  have hmap_trans : TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F E)
      (upperRightHom (1 : F)) = upperRightHom (1 : E) := by
    rw [upperRightHom_apply, upperRightHom_apply, TauCeti.SpecialLinear.projectiveMap_mk]
    congr 1; apply Subtype.ext; ext i j
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    split_ifs <;> simp
  rw [hmap_trans] at hw_trans
  have hw_inf : w = ∞ := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      rw [upperRightHom_smul_coe, OnePoint.coe_eq_coe] at hw_trans
      exact absurd (by linear_combination hw_trans : (1 : E) = 0) one_ne_zero
  subst hw_inf
  let sMat : SL(2, F) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; simp⟩
  have hw_s := hw (sMat : PSL(2, F)) (Subgroup.mem_top _)
  rw [TauCeti.SpecialLinear.projectiveMap_mk, mk_smul_infty_eq_infty_iff,
    Matrix.SpecialLinearGroup.map_apply_coe] at hw_s
  simp [sMat] at hw_s

private theorem conj_closure_eq_of_inv_pair {G : Type*} [Group G] {X Y g : G}
    (hgX : g * X * g⁻¹ = X⁻¹) (hgY : g * Y * g⁻¹ = Y⁻¹) :
    (Subgroup.closure ({X, Y} : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.closure ({X, Y} : Set G) := by
  let H : Subgroup G := Subgroup.closure {X, Y}
  have inv_conj (Z : G) (hZ : g * Z * g⁻¹ = Z⁻¹) : g⁻¹ * Z * g = Z⁻¹ := by
    have h1 : g * Z⁻¹ * g⁻¹ = Z := by
      calc g * Z⁻¹ * g⁻¹ = (g * Z * g⁻¹)⁻¹ := by group
        _ = Z := by rw [hZ, inv_inv]
    calc g⁻¹ * Z * g = g⁻¹ * (g * Z⁻¹ * g⁻¹) * g := by rw [h1]
      _ = Z⁻¹ := by group
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro A (hA | hA) <;> rw [hA]
    · change g * X * g⁻¹ ∈ H; rw [hgX]; exact H.inv_mem (Subgroup.subset_closure (by simp))
    · change g * Y * g⁻¹ ∈ H; rw [hgY]; exact H.inv_mem (Subgroup.subset_closure (by simp))
  · intro M hM
    refine ⟨g⁻¹ * M * g, ?_, by simp [MulAut.conj_apply]; group⟩
    have hsub : H ≤ H.comap (MulAut.conj g⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]; rintro A (hA | hA) <;> rw [hA]
      · change (MulAut.conj g⁻¹) X ∈ H; rw [MulAut.conj_apply, inv_inv, inv_conj X hgX]
        exact H.inv_mem (Subgroup.subset_closure (by simp))
      · change (MulAut.conj g⁻¹) Y ∈ H; rw [MulAut.conj_apply, inv_inv, inv_conj Y hgY]
        exact H.inv_mem (Subgroup.subset_closure (by simp))
    simpa [MulAut.conj_apply] using hsub hM

private def mulAutSubgroupConj {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (hH : H.map (MulAut.conj g).toMonoidHom = H) : MulAut H where
  toFun M := ⟨MulAut.conj g M.1, by
    have hm : MulAut.conj g M.1 ∈ H.map (MulAut.conj g).toMonoidHom :=
      Subgroup.mem_map_of_mem _ M.2
    rwa [hH] at hm⟩
  invFun M := ⟨(MulAut.conj g).symm M.1, by
    have hM' : M.1 ∈ H.map (MulAut.conj g).toMonoidHom := by rw [hH]; exact M.2
    obtain ⟨N, hN, hNM⟩ := Subgroup.mem_map.mp hM'
    exact (by rw [← hNM]; exact (MulAut.conj g).symm_apply_apply N : (MulAut.conj g).symm M.1 = N) ▸
      hN⟩
  left_inv M := Subtype.ext ((MulAut.conj g).symm_apply_apply M.1)
  right_inv M := Subtype.ext ((MulAut.conj g).apply_symm_apply M.1)
  map_mul' A B := Subtype.ext ((MulAut.conj g).map_mul A.1 B.1)

/-- Any pair `x, y ∈ PSL(2, F)` generating a non-affine subgroup `H = Subgroup.closure {x, y}`
admits a group automorphism `φ : MulAut H` inverting both `x` and `y`. -/
theorem exists_mulAut_closure_inv_pair_of_not_isAffine {F : Type*} [Field F] [Finite F]
    {x y : PSL(2, F)} (hnot : ¬ IsAffineSubgroup F (Subgroup.closure {x, y})) :
    ∃ φ : MulAut (Subgroup.closure ({x, y} : Set PSL(2, F))),
      φ ⟨x, Subgroup.subset_closure (by simp)⟩ = ⟨x, Subgroup.subset_closure (by simp)⟩⁻¹ ∧
      φ ⟨y, Subgroup.subset_closure (by simp)⟩ = ⟨y, Subgroup.subset_closure (by simp)⟩⁻¹ := by
  obtain ⟨X, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨Y, rfl⟩ := QuotientGroup.mk_surjective y
  let t : Matrix.SpecialLinearGroup.SL2Triple F := ⟨X, Y, (X * Y)⁻¹, by simp⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(2, F))
  have hcl_eq : Subgroup.closure ({t.X, t.Y, t.Z} : Set SL(2, F)) =
      Subgroup.closure ({X, Y} : Set SL(2, F)) := by
    refine le_antisymm ?_ (Subgroup.closure_mono fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
    rw [Subgroup.closure_le]; rintro M (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.inv_mem _ (Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  let H_SL : Subgroup SL(2, F) := Subgroup.closure {X, Y}
  let H := Subgroup.closure ({(X : PSL(2, F)), (Y : PSL(2, F))} : Set PSL(2, F))
  have hmap_eq : H_SL.map π = H := by
    rw [show H_SL = Subgroup.closure ({X, Y} : Set SL(2, F)) from rfl, MonoidHom.map_closure,
      Set.image_insert_eq, Set.image_singleton]; rfl
  have ht_ns : ¬ t.IsSingular := by
    rw [t.isSingular_iff_isAffineSubgroup, hcl_eq]
    change ¬ IsAffineSubgroup F (H_SL.map π); rwa [hmap_eq]
  let K := AlgebraicClosure F; let ι : F →+* K := algebraMap F K
  have hdisc : Matrix.SpecialLinearGroup.frickeDisc
      (t.X : Matrix (Fin 2) (Fin 2) F).trace (t.Y : Matrix (Fin 2) (Fin 2) F).trace
      (t.Z : Matrix (Fin 2) (Fin 2) F).trace ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff] using ht_ns
  have ht_mem : t ∈ Matrix.SpecialLinearGroup.traceTripleSet F
      (t.X : Matrix (Fin 2) (Fin 2) F).trace (t.Y : Matrix (Fin 2) (Fin 2) F).trace
      (t.Z : Matrix (Fin 2) (Fin 2) F).trace := ⟨rfl, rfl, rfl⟩
  obtain ⟨g, hg⟩ := Matrix.SpecialLinearGroup.exists_sl2_algClosure_conj_of_mem_traceTripleSet
    hdisc ht_mem (Matrix.SpecialLinearGroup.invTriple_mem_traceTripleSet ht_mem)
  let ιSL := Matrix.SpecialLinearGroup.map (n := Fin 2) ι
  have hgX : g * ιSL X * g⁻¹ = (ιSL X)⁻¹ := by
    simpa [t, ιSL, map_inv] using congrArg Matrix.SpecialLinearGroup.SL2Triple.X hg
  have hgY : g * ιSL Y * g⁻¹ = (ιSL Y)⁻¹ := by
    simpa [t, ιSL, map_inv] using congrArg Matrix.SpecialLinearGroup.SL2Triple.Y hg
  let H_K : Subgroup SL(2, K) := Subgroup.closure {ιSL X, ιSL Y}
  have hH_K_eq : H_SL.map ιSL = H_K := by
    rw [show H_SL = Subgroup.closure ({X, Y} : Set SL(2, F)) from rfl, MonoidHom.map_closure,
      Set.image_insert_eq, Set.image_singleton]
  let e_K : H_SL ≃* H_K := (Subgroup.equivMapOfInjective H_SL ιSL
    (Matrix.SpecialLinearGroup.map_injective ι.injective)).trans (MulEquiv.subgroupCongr hH_K_eq)
  let conj_K : MulAut H_K := mulAutSubgroupConj H_K g (conj_closure_eq_of_inv_pair hgX hgY)
  let ψ : MulAut H_SL := e_K.trans (conj_K.trans e_K.symm)
  have hψ_conj (M : H_SL) (N : SL(2, F)) (hMN : g * ιSL M.1 * g⁻¹ = ιSL N) :
      ψ M = ⟨N, by
        have hmem : (conj_K (e_K M) : SL(2, K)) ∈ H_K := (conj_K (e_K M)).2
        have hval : (conj_K (e_K M) : SL(2, K)) = g * ιSL M.1 * g⁻¹ := by
          change MulAut.conj g (e_K M : SL(2, K)) = _; rw [MulAut.conj_apply]; rfl
        rw [hval, hMN, ← hH_K_eq] at hmem
        obtain ⟨M', hM', hEq⟩ := Subgroup.mem_map.mp hmem
        rwa [← (Matrix.SpecialLinearGroup.map_injective ι.injective) hEq]⟩ := by
    apply e_K.injective; apply Subtype.ext
    change (e_K ((e_K.trans (conj_K.trans e_K.symm)) M) : SL(2, K)) = (e_K ⟨N, _⟩ : SL(2, K))
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    change MulAut.conj g (e_K M : SL(2, K)) = ιSL N; rw [MulAut.conj_apply]; exact hMN
  have hψX := hψ_conj ⟨X, Subgroup.subset_closure (by simp)⟩ X⁻¹ (by rw [map_inv]; exact hgX)
  have hψY := hψ_conj ⟨Y, Subgroup.subset_closure (by simp)⟩ Y⁻¹ (by rw [map_inv]; exact hgY)
  let πH : H_SL →* H :=
    { toFun := fun M ↦ ⟨π M.1, hmap_eq ▸ Subgroup.mem_map_of_mem π M.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun A B ↦ Subtype.ext (map_mul π A.1 B.1) }
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨z, hz⟩; rw [← hmap_eq] at hz
    obtain ⟨M, hM, rfl⟩ := Subgroup.mem_map.mp hz; exact ⟨⟨M, hM⟩, rfl⟩
  have hker_fix : ∀ M ∈ πH.ker, ψ M = M := fun M hM ↦ by
    have hcent : M.1 ∈ Subgroup.center SL(2, F) := by
      have hm : π M.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hM)
      rwa [← QuotientGroup.ker_mk' (Subgroup.center SL(2, F))]
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hcent
    have hι_neg : ιSL (-1) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ιSL, Matrix.SpecialLinearGroup.map_apply_coe]
    rcases hcent with h1 | hneg
    · exact Subtype.ext (congrArg Subtype.val (hψ_conj M 1 (by rw [h1, map_one]; simp)) ▸ h1.symm)
    · exact Subtype.ext
        (congrArg Subtype.val (hψ_conj M (-1) (by rw [hneg, hι_neg]; simp)) ▸ hneg.symm)
  have hker_map : πH.ker.map ψ.toMonoidHom = πH.ker := by
    ext M; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨N, hN, hNM⟩ ↦ hNM ▸ (hker_fix N hN).symm ▸ hN, fun hM ↦ ⟨M, hM, hker_fix M hM⟩⟩
  let qEquiv : H_SL ⧸ πH.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj
  let qAut : MulAut (H_SL ⧸ πH.ker) := QuotientGroup.congr πH.ker πH.ker ψ hker_map
  refine ⟨qEquiv.symm.trans (qAut.trans qEquiv), ?_, ?_⟩
  · change qEquiv (qAut (qEquiv.symm (qEquiv (QuotientGroup.mk
      ⟨X, Subgroup.subset_closure (by simp)⟩)))) = _
    rw [qEquiv.symm_apply_apply]
    change qEquiv (QuotientGroup.mk (ψ ⟨X, Subgroup.subset_closure (by simp)⟩)) = _; rw [hψX]; rfl
  · change qEquiv (qAut (qEquiv.symm (qEquiv (QuotientGroup.mk
      ⟨Y, Subgroup.subset_closure (by simp)⟩)))) = _
    rw [qEquiv.symm_apply_apply]
    change qEquiv (QuotientGroup.mk (ψ ⟨Y, Subgroup.subset_closure (by simp)⟩)) = _; rw [hψY]; rfl

/-- **Singerman's theorem**: for every finite field `F` (of arbitrary characteristic, including
`2`), any generating pair `{x, y}` of `PSL(2, F)` admits an automorphism `φ : MulAut PSL(2, F)`
inverting both `x` and `y`. -/
theorem exists_mulAut_inv_pair {F : Type*} [Field F] [Finite F] {x y : PSL(2, F)}
    (hgen : Subgroup.closure ({x, y} : Set PSL(2, F)) = ⊤) :
    ∃ φ : MulAut PSL(2, F), φ x = x⁻¹ ∧ φ y = y⁻¹ := by
  have hnot : ¬ IsAffineSubgroup F (Subgroup.closure ({x, y} : Set PSL(2, F))) := by
    rw [hgen]; exact not_isAffineSubgroup_top F
  obtain ⟨φ₀, hφx, hφy⟩ := exists_mulAut_closure_inv_pair_of_not_isAffine hnot
  let e : Subgroup.closure ({x, y} : Set PSL(2, F)) ≃* PSL(2, F) :=
    (MulEquiv.subgroupCongr hgen).trans Subgroup.topEquiv
  refine ⟨e.symm.trans (φ₀.trans e), ?_, ?_⟩
  · have hx : e.symm x = ⟨x, Subgroup.subset_closure (by simp)⟩ := e.symm_apply_eq.mpr rfl
    change e (φ₀ (e.symm x)) = x⁻¹; rw [hx, hφx]; rfl
  · have hy : e.symm y = ⟨y, Subgroup.subset_closure (by simp)⟩ := e.symm_apply_eq.mpr rfl
    change e (φ₀ (e.symm y)) = y⁻¹; rw [hy, hφy]; rfl

end SingermanTheorem

/-! ### 5. Non-vacuity and sharpness witnesses over `ZMod 2`, `ZMod 3`, and `GaloisField 3 2` -/

section ConcreteWitnesses

/-- The nonsingular triple `witnessZMod3` maps to a non-affine subgroup of `PSL(2, ZMod 3)`. -/
theorem not_isAffineSubgroup_witnessZMod3 :
    ¬ IsAffineSubgroup (ZMod 3)
      ((Subgroup.closure ({Matrix.SpecialLinearGroup.witnessZMod3.X,
          Matrix.SpecialLinearGroup.witnessZMod3.Y,
          Matrix.SpecialLinearGroup.witnessZMod3.Z} : Set SL(2, ZMod 3))).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 3)))) :=
  (Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_isAffineSubgroup _).not.mp
    Matrix.SpecialLinearGroup.not_isSingular_witnessZMod3

/-- The nonsingular characteristic-`2` triple `witnessZMod2` maps to a non-affine subgroup of
`PSL(2, ZMod 2)`. -/
theorem not_isAffineSubgroup_witnessZMod2 :
    ¬ IsAffineSubgroup (ZMod 2)
      ((Subgroup.closure ({Matrix.SpecialLinearGroup.witnessZMod2.X,
          Matrix.SpecialLinearGroup.witnessZMod2.Y,
          Matrix.SpecialLinearGroup.witnessZMod2.Z} : Set SL(2, ZMod 2))).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 2)))) :=
  (Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_isAffineSubgroup _).not.mp
    Matrix.SpecialLinearGroup.not_isSingular_witnessZMod2

/-- The singular triple `singularWitnessAlt F` maps to an affine subgroup of `PSL(2, F)` for
every finite field `F`. -/
theorem isAffineSubgroup_singularWitnessAlt (F : Type*) [Field F] [Finite F] :
    IsAffineSubgroup F
      ((Subgroup.closure ({(Matrix.SpecialLinearGroup.singularWitnessAlt F).X,
          (Matrix.SpecialLinearGroup.singularWitnessAlt F).Y,
          (Matrix.SpecialLinearGroup.singularWitnessAlt F).Z} : Set SL(2, F))).map
        (QuotientGroup.mk' (Subgroup.center SL(2, F)))) :=
  (Matrix.SpecialLinearGroup.SL2Triple.isSingular_iff_isAffineSubgroup _).mp
    (Matrix.SpecialLinearGroup.isSingular_singularWitnessAlt F)

private theorem twistedHermitianSLMulEquiv_symm_neg_one (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    ((Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).symm (-1) : SL(2, E)) = -1 := by
  have hm : Matrix.SpecialLinearGroup.map (algebraMap F E) (-1 : SL(2, F)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.map_apply_coe]
  apply Subtype.ext
  have hs := Matrix.SpecialLinearGroup.coe_twistedHermitianSLMulEquivOf_symm F E
    (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec (-1)
  change (((Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).symm (-1) : SL(2, E)) :
    Matrix (Fin 2) (Fin 2) E) = ((-1 : SL(2, E)) : Matrix (Fin 2) (Fin 2) E)
  rw [show (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).symm (-1) =
    (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquivOf F E
      (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec).symm (-1)
    from rfl, hs, hm, Matrix.SpecialLinearGroup.coe_conjGL, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
    Units.mul_inv]

private theorem symm_eq_one_or_neg_one_of_psl_eq_one {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (D : Matrix.SpecialLinearGroup.twistedHermitianSL F E)
    (h : (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E D : PSL(2, F)) = 1) :
    D.1 = 1 ∨ D.1 = -1 := by
  rw [QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
  have hsym := (Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv F E).symm_apply_apply D
  rcases h with h1 | hneg
  · left; rw [h1, map_one] at hsym; exact congrArg Subtype.val hsym.symm
  · right; rw [hneg] at hsym
    exact (congrArg Subtype.val hsym.symm).trans (twistedHermitianSLMulEquiv_symm_neg_one F E)

/-- `nonSplitCartanPSL (ZMod 3) (GaloisField 3 2)` is a nontrivial affine subgroup of
`PSL(2, ZMod 3)` that is not contained in any `PSL(2, ZMod 3)`-conjugate of
`upperBorelPSL (ZMod 3)`. -/
theorem nonSplitCartanPSL_zmod3_isAffine_and_nontrivial :
    let _ : Algebra.IsQuadraticExtension (ZMod 3) (GaloisField 3 2) :=
      { toFree := Module.Free.of_divisionRing _ _
        finrank_eq_two' := GaloisField.finrank 3 (by decide) }
    IsAffineSubgroup (ZMod 3) (nonSplitCartanPSL (ZMod 3) (GaloisField 3 2)) ∧
      nonSplitCartanPSL (ZMod 3) (GaloisField 3 2) ≠ ⊥ ∧
      ∀ g : PSL(2, ZMod 3), ¬ nonSplitCartanPSL (ZMod 3) (GaloisField 3 2) ≤
        (upperBorelPSL (ZMod 3)).map (MulAut.conj g).toMonoidHom := by
  let _ : Algebra.IsQuadraticExtension (ZMod 3) (GaloisField 3 2) :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := GaloisField.finrank 3 (by decide) }
  refine ⟨?_, ?_, ?_⟩
  · rw [isAffineSubgroup_iff_isAffineSubgroupIn (ZMod 3) (GaloisField 3 2)]
    exact Or.inr ⟨1, fun _ h ↦ by simpa [MulAut.conj_apply] using h⟩
  all_goals
    let σ : GaloisField 3 2 →+* GaloisField 3 2 :=
      (Matrix.SpecialLinearGroup.quadFrob (ZMod 3) (GaloisField 3 2)).toRingHom
    let _ : FiniteField.IsQuadraticInvolution σ :=
      Matrix.SpecialLinearGroup.isQuadraticInvolution_quadFrob (ZMod 3) (GaloisField 3 2)
    obtain ⟨u, hu_norm, hu_ne⟩ :=
      FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self (σ := σ)
    have hu_rel : u * u ^ 3 = 1 := by
      have hval := congrArg Subtype.val hu_norm; rw [RingHom.coe_relNorm_apply] at hval
      change u * Matrix.SpecialLinearGroup.quadFrob (ZMod 3) (GaloisField 3 2) u = 1 at hval
      rwa [Matrix.SpecialLinearGroup.quadFrob_apply, Nat.card_zmod] at hval
    have hu_sq : u ^ 2 ≠ 1 := fun hsq ↦ hu_ne <| by
      change Matrix.SpecialLinearGroup.quadFrob (ZMod 3) (GaloisField 3 2) u = u
      rw [Matrix.SpecialLinearGroup.quadFrob_apply, Nat.card_zmod]
      have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu_rel
      calc u ^ 3 = u⁻¹ * (u * u ^ 3) := by field_simp [hu0]
        _ = u⁻¹ * u ^ 2 := by rw [hu_rel, mul_one, hsq, mul_one]
        _ = u := by field_simp [hu0]
    let D : SL(2, GaloisField 3 2) := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => u | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => u ^ 3, by
      rw [Matrix.det_fin_two]; simpa using hu_rel⟩
    have hD_mem : D ∈ Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL
        (ZMod 3) (GaloisField 3 2) := by
      rw [Matrix.SpecialLinearGroup.mem_nonSplitCartanHermitianSL_iff, Nat.card_zmod]
      exact ⟨rfl, rfl, rfl⟩
    have hD_tw := Matrix.SpecialLinearGroup.nonSplitCartanHermitianSL_le_twistedHermitianSL
      (ZMod 3) (GaloisField 3 2) hD_mem
    let M := Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv (ZMod 3) (GaloisField 3 2)
      ⟨D, hD_tw⟩
    have hM_mem : (M : PSL(2, ZMod 3)) ∈ nonSplitCartanPSL (ZMod 3) (GaloisField 3 2) :=
      ⟨M, ⟨⟨D, hD_tw⟩, hD_mem, rfl⟩, rfl⟩
  · intro hbot; rw [hbot, Subgroup.mem_bot] at hM_mem
    rcases symm_eq_one_or_neg_one_of_psl_eq_one ⟨D, hD_tw⟩ hM_mem with h1 | hneg
    · have hu1 : u = 1 := by
        simpa [D] using congrArg (fun A : SL(2, GaloisField 3 2) ↦
          (A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0) h1
      exact hu_sq (by rw [hu1, one_pow])
    · have hum1 : u = -1 := by
        simpa [D] using congrArg (fun A : SL(2, GaloisField 3 2) ↦
          (A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0) hneg
      exact hu_sq (by rw [hum1]; ring)
  · intro g hle
    have hgM := hle hM_mem
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_upperBorelPSL_iff] at hgM
    obtain ⟨B, hB10, hBg⟩ := hgM
    have hB_sq1 : (B 0 0 : ZMod 3) = B 1 1 := by
      have hd := B.det_coe; rw [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at hd
      rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) (B 0 0) with h0 | h0 | h0 <;>
        rw [h0] at hd ⊢
      · exfalso; simp at hd
      · simpa using hd.symm
      · exact (by decide : ∀ x : ZMod 3, 2 * x = 1 → 2 = x) (B 1 1) hd
    have hB_cube : (B : PSL(2, ZMod 3)) ^ 3 = 1 := by
      rw [mk_eq_upperRightHom B hB10 hB_sq1, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_mul, AddChar.map_zero_eq_one]
    have hM3_eq : ((Matrix.SpecialLinearGroup.twistedHermitianSLMulEquiv
        (ZMod 3) (GaloisField 3 2) (⟨D, hD_tw⟩ ^ 3) : SL(2, ZMod 3)) : PSL(2, ZMod 3)) = 1 := by
      rw [map_pow, QuotientGroup.mk_pow]
      have hc : g⁻¹ * (M : PSL(2, ZMod 3)) ^ 3 * g = 1 := by
        calc g⁻¹ * (M : PSL(2, ZMod 3)) ^ 3 * g = (g⁻¹ * (M : PSL(2, ZMod 3)) * g) ^ 3 := by
              rw [pow_three, pow_three]; group
          _ = 1 := by rw [← hBg, hB_cube]
      calc (M : PSL(2, ZMod 3)) ^ 3 = g * (g⁻¹ * (M : PSL(2, ZMod 3)) ^ 3 * g) * g⁻¹ := by group
        _ = 1 := by rw [hc]; group
    have hD3_00 : ((D ^ 3 : SL(2, GaloisField 3 2)) :
        Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0 = u ^ 3 := by
      rw [pow_three, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, pow_three]
    rcases symm_eq_one_or_neg_one_of_psl_eq_one (⟨D, hD_tw⟩ ^ 3) hM3_eq with h1 | hneg
    · have hu3 : u ^ 3 = 1 := by
        simpa [hD3_00] using congrArg (fun A : SL(2, GaloisField 3 2) ↦
          (A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0) h1
      rw [hu3, mul_one] at hu_rel; exact hu_sq (by rw [hu_rel, one_pow])
    · have hu3 : u ^ 3 = -1 := by
        simpa [hD3_00] using congrArg (fun A : SL(2, GaloisField 3 2) ↦
          (A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0) hneg
      rw [hu3] at hu_rel; exact hu_sq (by rw [show u = -1 by linear_combination -hu_rel]; ring)

end ConcreteWitnesses

end Matrix.ProjectiveSpecialLinearGroup
