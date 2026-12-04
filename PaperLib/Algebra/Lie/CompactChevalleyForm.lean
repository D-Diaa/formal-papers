/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.CompactRealForm
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange

import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicLie
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction
import TauCeti.Algebra.Lie.Killing.Perfect

/-!
# Compact Chevalley Real Forms of Split Simple Lie Algebras

Cartan-type dimensions (`PaperLib.LieAlgebra.dynkinDim`), Killing-form nondegeneracy and
simplicity over base change for split simple Lie algebras attached to `TauCeti.DynkinType`, and
the compact Chevalley real form `PaperLib.LieAlgebra.compactChevalleyForm` with strictly
negative-definite Killing form. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LieAlgebra.dynkinDim`: canonical Lie algebra dimension `t.rank + t.numRoots` of a
  Dynkin type `t`.
* `PaperLib.LieAlgebra.compactConjInvolution`: conjugate-linear Chevalley involution on
  `ℂ ⊗[ℚ] t.lieAlgebra ht`.
* `PaperLib.LieAlgebra.compactChevalleyForm`: compact Chevalley real form of
  `ℂ ⊗[ℚ] t.lieAlgebra ht`.

## Main results

* `PaperLib.LieAlgebra.finrank_dynkinTensor_eq_dynkinDim`,
  `PaperLib.LieAlgebra.finrank_dynkinBaseChange_eq_rank_add_numRoots`,
  `PaperLib.LieAlgebra.finrank_dynkinBaseChange_eq_dynkinDim`: dimension formulas across all
  classical and exceptional types `A`–`G`.
* `PaperLib.LieAlgebra.isKilling_dynkinTensor`, `PaperLib.LieAlgebra.isSimple_dynkinTensor`,
  `PaperLib.LieAlgebra.isSimple_dynkinBaseChange`,
  `PaperLib.LieAlgebra.isSimple_complex_dynkinTensor`,
  `PaperLib.LieAlgebra.isSimple_complex_dynkinBaseChange`: Killing-form nondegeneracy and
  simplicity under base change.
* `PaperLib.LieAlgebra.isRealForm_compactChevalleyForm`,
  `PaperLib.LieAlgebra.finrank_compactChevalleyForm`,
  `PaperLib.LieAlgebra.killingForm_compactChevalleyForm_self_neg`,
  `PaperLib.LieAlgebra.isCompactRealForm_compactChevalleyForm`,
  `PaperLib.LieAlgebra.isKilling_compactChevalleyForm`,
  `PaperLib.LieAlgebra.isSimple_compactChevalleyForm`: real-formness, dimension, strict
  negative definiteness of the Killing form, compactness, and simplicity of
  `compactChevalleyForm`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics **34**, American Mathematical Society, Providence, RI (2001),
  `doi:10.1090/gsm/034`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, Progress in Mathematics **140**, Birkhäuser,
  Boston, MA (1996), `doi:10.1007/978-1-4757-2453-0`.
* R. W. Carter, *Lie Algebras of Finite and Affine Type*, Cambridge Studies in Advanced
  Mathematics **96**, Cambridge University Press, Cambridge (2005),
  `doi:10.1017/cbo9780511614910`.

## Tags

Lie algebra, Chevalley basis, compact real form, Killing form, Dynkin type
-/

public section

open scoped TensorProduct
open LieAlgebra

namespace PaperLib.LieAlgebra

section ScopedComplexTensor

/-- Scoped real Lie algebra structure on `ℂ ⊗[ℚ] L` induced by its `ℂ`-Lie algebra structure. -/
@[instance_reducible]
noncomputable scoped instance instLieAlgebraRealComplexTensor {L : Type*} [LieRing L]
    [LieAlgebra ℚ L] : LieAlgebra ℝ (ℂ ⊗[ℚ] L) where
  lie_smul r x y := by rw [← algebraMap_smul ℂ r y, lie_smul, algebraMap_smul]

end ScopedComplexTensor

/-! ### 1. Cartan-type dimensions, `IsKilling`, and `IsSimple` -/

section DynkinDimensions

/-- The canonical Lie algebra dimension `t.rank + t.numRoots` of a Dynkin type `t`. -/
def dynkinDim (t : TauCeti.DynkinType) : ℕ := t.rank + t.numRoots

/-- Definitional formula for `PaperLib.LieAlgebra.dynkinDim`. -/
theorem dynkinDim_def (t : TauCeti.DynkinType) : dynkinDim t = t.rank + t.numRoots := by rfl

/-- Dimension formula for type `Aₙ`: `n * (n + 2)`. -/
@[simp] theorem dynkinDim_A (n : ℕ) : dynkinDim (TauCeti.DynkinType.A n) = n * (n + 2) := by
  simp only [dynkinDim_def, TauCeti.DynkinType.rank_A, TauCeti.DynkinType.numRoots_A]; ring

/-- Dimension formula for type `Bₙ`: `n * (2 * n + 1)`. -/
@[simp] theorem dynkinDim_B (n : ℕ) : dynkinDim (TauCeti.DynkinType.B n) = n * (2 * n + 1) := by
  simp only [dynkinDim_def, TauCeti.DynkinType.rank_B, TauCeti.DynkinType.numRoots_B]; ring

/-- Dimension formula for type `Cₙ`: `n * (2 * n + 1)`. -/
@[simp] theorem dynkinDim_C (n : ℕ) : dynkinDim (TauCeti.DynkinType.C n) = n * (2 * n + 1) := by
  simp only [dynkinDim_def, TauCeti.DynkinType.rank_C, TauCeti.DynkinType.numRoots_C]; ring

/-- Dimension formula for type `Dₙ`: `n * (2 * n - 1)`. -/
@[simp] theorem dynkinDim_D (n : ℕ) : dynkinDim (TauCeti.DynkinType.D n) = n * (2 * n - 1) := by
  simp only [dynkinDim_def, TauCeti.DynkinType.rank_D, TauCeti.DynkinType.numRoots_D]
  cases n with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring

/-- Dimension formula for type `E₆`: `78`. -/
@[simp] theorem dynkinDim_E6 : dynkinDim TauCeti.DynkinType.E6 = 78 := by simp [dynkinDim_def]

/-- Dimension formula for type `E₇`: `133`. -/
@[simp] theorem dynkinDim_E7 : dynkinDim TauCeti.DynkinType.E7 = 133 := by simp [dynkinDim_def]

/-- Dimension formula for type `E₈`: `248`. -/
@[simp] theorem dynkinDim_E8 : dynkinDim TauCeti.DynkinType.E8 = 248 := by simp [dynkinDim_def]

/-- Dimension formula for type `F₄`: `52`. -/
@[simp] theorem dynkinDim_F4 : dynkinDim TauCeti.DynkinType.F4 = 52 := by simp [dynkinDim_def]

/-- Dimension formula for type `G₂`: `14`. -/
@[simp] theorem dynkinDim_G2 : dynkinDim TauCeti.DynkinType.G2 = 14 := by simp [dynkinDim_def]

variable {t : TauCeti.DynkinType} (ht : t.Valid) (K : Type*) [Field K] [CharZero K]

/-- `Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = dynkinDim t`. -/
theorem finrank_dynkinTensor_eq_dynkinDim :
    Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) = dynkinDim t :=
  (TauCeti.DynkinType.finrank_lieAlgebra_baseChange t ht K).trans (dynkinDim_def t).symm

/-- `Module.finrank K (t.lieAlgebraBaseChange ht K) = t.rank + t.numRoots`. -/
theorem finrank_dynkinBaseChange_eq_rank_add_numRoots :
    Module.finrank K (t.lieAlgebraBaseChange ht K) = t.rank + t.numRoots := by
  rw [← (t.lieAlgebraBaseChangeEquiv ht K).toLinearEquiv.finrank_eq]
  exact TauCeti.DynkinType.finrank_lieAlgebra_baseChange t ht K

/-- `Module.finrank K (t.lieAlgebraBaseChange ht K) = dynkinDim t`. -/
theorem finrank_dynkinBaseChange_eq_dynkinDim :
    Module.finrank K (t.lieAlgebraBaseChange ht K) = dynkinDim t :=
  (finrank_dynkinBaseChange_eq_rank_add_numRoots ht K).trans (dynkinDim_def t).symm

/-- Dimension of `K ⊗[ℚ] (A n).lieAlgebra ht` equals `n * (n + 2)`. -/
theorem finrank_dynkinTensor_A {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid) :
    Module.finrank K (K ⊗[ℚ] (TauCeti.DynkinType.A n).lieAlgebra ht) = n * (n + 2) :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans (dynkinDim_A n)

/-- Dimension of `K ⊗[ℚ] (B n).lieAlgebra ht` equals `n * (2 * n + 1)`. -/
theorem finrank_dynkinTensor_B {n : ℕ} (ht : (TauCeti.DynkinType.B n).Valid) :
    Module.finrank K (K ⊗[ℚ] (TauCeti.DynkinType.B n).lieAlgebra ht) = n * (2 * n + 1) :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans (dynkinDim_B n)

/-- Dimension of `K ⊗[ℚ] (C n).lieAlgebra ht` equals `n * (2 * n + 1)`. -/
theorem finrank_dynkinTensor_C {n : ℕ} (ht : (TauCeti.DynkinType.C n).Valid) :
    Module.finrank K (K ⊗[ℚ] (TauCeti.DynkinType.C n).lieAlgebra ht) = n * (2 * n + 1) :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans (dynkinDim_C n)

/-- Dimension of `K ⊗[ℚ] (D n).lieAlgebra ht` equals `n * (2 * n - 1)`. -/
theorem finrank_dynkinTensor_D {n : ℕ} (ht : (TauCeti.DynkinType.D n).Valid) :
    Module.finrank K (K ⊗[ℚ] (TauCeti.DynkinType.D n).lieAlgebra ht) = n * (2 * n - 1) :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans (dynkinDim_D n)

/-- Dimension of `K ⊗[ℚ] E6.lieAlgebra ht` equals `78`. -/
theorem finrank_dynkinTensor_E6 (ht : TauCeti.DynkinType.E6.Valid) :
    Module.finrank K (K ⊗[ℚ] TauCeti.DynkinType.E6.lieAlgebra ht) = 78 :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans dynkinDim_E6

/-- Dimension of `K ⊗[ℚ] E7.lieAlgebra ht` equals `133`. -/
theorem finrank_dynkinTensor_E7 (ht : TauCeti.DynkinType.E7.Valid) :
    Module.finrank K (K ⊗[ℚ] TauCeti.DynkinType.E7.lieAlgebra ht) = 133 :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans dynkinDim_E7

/-- Dimension of `K ⊗[ℚ] E8.lieAlgebra ht` equals `248`. -/
theorem finrank_dynkinTensor_E8 (ht : TauCeti.DynkinType.E8.Valid) :
    Module.finrank K (K ⊗[ℚ] TauCeti.DynkinType.E8.lieAlgebra ht) = 248 :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans dynkinDim_E8

/-- Dimension of `K ⊗[ℚ] F4.lieAlgebra ht` equals `52`. -/
theorem finrank_dynkinTensor_F4 (ht : TauCeti.DynkinType.F4.Valid) :
    Module.finrank K (K ⊗[ℚ] TauCeti.DynkinType.F4.lieAlgebra ht) = 52 :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans dynkinDim_F4

/-- Dimension of `K ⊗[ℚ] G2.lieAlgebra ht` equals `14`. -/
theorem finrank_dynkinTensor_G2 (ht : TauCeti.DynkinType.G2.Valid) :
    Module.finrank K (K ⊗[ℚ] TauCeti.DynkinType.G2.lieAlgebra ht) = 14 :=
  (finrank_dynkinTensor_eq_dynkinDim ht K).trans dynkinDim_G2

/-- Dimension of `(A n).lieAlgebraBaseChange ht K` equals `n * (n + 2)`. -/
theorem finrank_dynkinBaseChange_A {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid) :
    Module.finrank K ((TauCeti.DynkinType.A n).lieAlgebraBaseChange ht K) = n * (n + 2) :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans (dynkinDim_A n)

/-- Dimension of `(B n).lieAlgebraBaseChange ht K` equals `n * (2 * n + 1)`. -/
theorem finrank_dynkinBaseChange_B {n : ℕ} (ht : (TauCeti.DynkinType.B n).Valid) :
    Module.finrank K ((TauCeti.DynkinType.B n).lieAlgebraBaseChange ht K) = n * (2 * n + 1) :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans (dynkinDim_B n)

/-- Dimension of `(C n).lieAlgebraBaseChange ht K` equals `n * (2 * n + 1)`. -/
theorem finrank_dynkinBaseChange_C {n : ℕ} (ht : (TauCeti.DynkinType.C n).Valid) :
    Module.finrank K ((TauCeti.DynkinType.C n).lieAlgebraBaseChange ht K) = n * (2 * n + 1) :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans (dynkinDim_C n)

/-- Dimension of `(D n).lieAlgebraBaseChange ht K` equals `n * (2 * n - 1)`. -/
theorem finrank_dynkinBaseChange_D {n : ℕ} (ht : (TauCeti.DynkinType.D n).Valid) :
    Module.finrank K ((TauCeti.DynkinType.D n).lieAlgebraBaseChange ht K) = n * (2 * n - 1) :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans (dynkinDim_D n)

/-- Dimension of `E6.lieAlgebraBaseChange ht K` equals `78`. -/
theorem finrank_dynkinBaseChange_E6 (ht : TauCeti.DynkinType.E6.Valid) :
    Module.finrank K (TauCeti.DynkinType.E6.lieAlgebraBaseChange ht K) = 78 :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans dynkinDim_E6

/-- Dimension of `E7.lieAlgebraBaseChange ht K` equals `133`. -/
theorem finrank_dynkinBaseChange_E7 (ht : TauCeti.DynkinType.E7.Valid) :
    Module.finrank K (TauCeti.DynkinType.E7.lieAlgebraBaseChange ht K) = 133 :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans dynkinDim_E7

/-- Dimension of `E8.lieAlgebraBaseChange ht K` equals `248`. -/
theorem finrank_dynkinBaseChange_E8 (ht : TauCeti.DynkinType.E8.Valid) :
    Module.finrank K (TauCeti.DynkinType.E8.lieAlgebraBaseChange ht K) = 248 :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans dynkinDim_E8

/-- Dimension of `F4.lieAlgebraBaseChange ht K` equals `52`. -/
theorem finrank_dynkinBaseChange_F4 (ht : TauCeti.DynkinType.F4.Valid) :
    Module.finrank K (TauCeti.DynkinType.F4.lieAlgebraBaseChange ht K) = 52 :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans dynkinDim_F4

/-- Dimension of `G2.lieAlgebraBaseChange ht K` equals `14`. -/
theorem finrank_dynkinBaseChange_G2 (ht : TauCeti.DynkinType.G2.Valid) :
    Module.finrank K (TauCeti.DynkinType.G2.lieAlgebraBaseChange ht K) = 14 :=
  (finrank_dynkinBaseChange_eq_dynkinDim ht K).trans dynkinDim_G2

end DynkinDimensions

section KillingAndSimplicity

/-- For valid `t` and `[CharZero K]`, `K ⊗[ℚ] t.lieAlgebra ht` satisfies `IsKilling K`. -/
theorem isKilling_dynkinTensor {t : TauCeti.DynkinType} (ht : t.Valid) (K : Type*) [Field K]
    [CharZero K] : IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) := by
  have _ : Module.Free ℚ (t.lieAlgebra ht) := Module.Free.of_basis (t.chevalleyBasis ht)
  exact (TauCeti.isKilling_baseChange_iff ℚ K (t.lieAlgebra ht)).mpr inferInstance

/-- For valid `t` and `[IsAlgClosed K] [CharZero K]`, `K ⊗[ℚ] t.lieAlgebra ht` is simple. -/
theorem isSimple_dynkinTensor {t : TauCeti.DynkinType} (ht : t.Valid) (K : Type*) [Field K]
    [IsAlgClosed K] [CharZero K] : IsSimple K (K ⊗[ℚ] t.lieAlgebra ht) :=
  TauCeti.PopovProof.isSimple_lieAlgebra_baseChange K

/-- For valid `t` and `[IsAlgClosed K] [CharZero K]`, `t.lieAlgebraBaseChange ht K` is simple. -/
theorem isSimple_dynkinBaseChange {t : TauCeti.DynkinType} (ht : t.Valid) (K : Type*) [Field K]
    [IsAlgClosed K] [CharZero K] : IsSimple K (t.lieAlgebraBaseChange ht K) :=
  have _ : IsSimple K (K ⊗[ℚ] t.lieAlgebra ht) := isSimple_dynkinTensor ht K
  isSimple_of_lieEquiv (t.lieAlgebraBaseChangeEquiv ht K)

/-- `ℂ ⊗[ℚ] t.lieAlgebra ht` is a simple complex Lie algebra for every valid Dynkin type `t`. -/
theorem isSimple_complex_dynkinTensor {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsSimple ℂ (ℂ ⊗[ℚ] t.lieAlgebra ht) := isSimple_dynkinTensor ht ℂ

/-- `t.lieAlgebraBaseChange ht ℂ` is a simple complex Lie algebra. -/
theorem isSimple_complex_dynkinBaseChange {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsSimple ℂ (t.lieAlgebraBaseChange ht ℂ) := isSimple_dynkinBaseChange ht ℂ

end KillingAndSimplicity

/-! ### 2. The compact Chevalley real form of `ℂ ⊗[ℚ] t.lieAlgebra ht` -/

section ChevalleyCompactForm

private noncomputable def conjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := star
  map_add' := star_add
  map_smul' q c := by
    simp only [Rat.smul_def, RingHom.id_apply, star_mul, Complex.star_def, map_ratCast]; ring

/-- The compact conjugate-linear Chevalley involution on `ℂ ⊗[ℚ] t.lieAlgebra ht`, acting as
`c ⊗ₜ x ↦ star c ⊗ₜ t.chevalleyInvolution ht x`. -/
noncomputable def compactConjInvolution {t : TauCeti.DynkinType} (ht : t.Valid) :
    ConjLieInvolution (ℂ ⊗[ℚ] t.lieAlgebra ht) where
  toLinearMap :=
    { toFun := TensorProduct.map conjQ (t.chevalleyInvolution ht).toLinearMap
      map_add' := map_add _
      map_smul' c x := by
        induction x using TensorProduct.inductionOn with
        | tmul a y =>
            simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, conjQ, LinearMap.coe_mk,
              AddHom.coe_mk, smul_eq_mul, Complex.star_def, map_mul]
        | add u v hu hv => simp only [smul_add, map_add, hu, hv] }
  map_lie' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LieAlgebra.ExtendScalars.bracket_tmul,
              TensorProduct.map_tmul, conjQ, star_mul, mul_comm]
            congr 1; exact (t.chevalleyInvolution ht).map_lie u v
        | add _ _ hy₁ hy₂ => simp only [lie_add, map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp only [add_lie, map_add, hx₁, hx₂]
  involutive' x := by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
        have hinv := (t.chevalleyInvolution ht).symm_apply_apply u
        rw [t.chevalleyInvolution_symm ht] at hinv
        simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul, conjQ, star_star]
        exact congrArg (a ⊗ₜ[ℚ] ·) hinv
    | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Evaluation of `compactConjInvolution ht` on a pure tensor `c ⊗ₜ x`. -/
@[simp] theorem compactConjInvolution_tmul {t : TauCeti.DynkinType} (ht : t.Valid) (c : ℂ)
    (x : t.lieAlgebra ht) :
    compactConjInvolution ht (c ⊗ₜ[ℚ] x) = star c ⊗ₜ[ℚ] t.chevalleyInvolution ht x := by rfl

/-- The **compact Chevalley real form** of `ℂ ⊗[ℚ] t.lieAlgebra ht`. -/
noncomputable def compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    LieSubalgebra ℝ (ℂ ⊗[ℚ] t.lieAlgebra ht) :=
  (compactConjInvolution ht).fixedRealSubalgebra

/-- Definitional characterization of `PaperLib.LieAlgebra.compactChevalleyForm`. -/
theorem compactChevalleyForm_def {t : TauCeti.DynkinType} (ht : t.Valid) :
    compactChevalleyForm ht = (compactConjInvolution ht).fixedRealSubalgebra := by rfl

/-- Membership in `compactChevalleyForm ht` means invariance under `compactConjInvolution ht`. -/
@[simp, grind =] theorem mem_compactChevalleyForm_iff {t : TauCeti.DynkinType} (ht : t.Valid)
    {x : ℂ ⊗[ℚ] t.lieAlgebra ht} :
    x ∈ compactChevalleyForm ht ↔ compactConjInvolution ht x = x :=
  ConjLieInvolution.mem_fixedRealSubalgebra_iff _

/-- `compactChevalleyForm ht` is a real form of `ℂ ⊗[ℚ] t.lieAlgebra ht`. -/
theorem isRealForm_compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsRealForm (compactChevalleyForm ht) :=
  ConjLieInvolution.isRealForm_fixedRealSubalgebra (compactConjInvolution ht)

/-- The real dimension of `compactChevalleyForm ht` equals `dynkinDim t`. -/
theorem finrank_compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    Module.finrank ℝ (compactChevalleyForm ht) = dynkinDim t :=
  (isRealForm_compactChevalleyForm ht).finrank_eq.trans (finrank_dynkinTensor_eq_dynkinDim ht ℂ)

instance instFiniteDimensionalCompactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    FiniteDimensional ℝ (compactChevalleyForm ht) :=
  let _ : FiniteDimensional ℂ (ℂ ⊗[ℚ] t.lieAlgebra ht) :=
    Module.Finite.of_basis (t.chevalleyBasisK ht ℂ)
  let _ : FiniteDimensional ℝ (ℂ ⊗[ℚ] t.lieAlgebra ht) :=
    Module.Finite.trans ℂ (ℂ ⊗[ℚ] t.lieAlgebra ht)
  Module.Finite.of_injective (compactChevalleyForm ht).incl.toLinearMap Subtype.val_injective

private theorem killingForm_root_neg_pos {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] (α : H.root) :
    0 < (α : LieModule.Weight K H L) ((IsKilling.cartanEquivDual H).symm α) := by
  have hα : (α : LieModule.Weight K H L).IsNonZero := LieSubalgebra.isNonZero_coe_root α
  have hval_eq : (α : LieModule.Weight K H L) ((IsKilling.cartanEquivDual H).symm α) =
      TauCeti.invForm ((α : LieModule.Weight K H L) : Module.Dual K H)
        ((α : LieModule.Weight K H L) : Module.Dual K H) :=
    (TauCeti.invForm_apply_apply ((α : LieModule.Weight K H L) : Module.Dual K H)
      ((α : LieModule.Weight K H L) : Module.Dual K H)).symm
  have hnonneg : 0 ≤ (α : LieModule.Weight K H L) ((IsKilling.cartanEquivDual H).symm α) := by
    rw [hval_eq, TauCeti.invForm_apply_apply_eq_traceForm, ← LieAlgebra.restrict_killingForm,
      LieAlgebra.IsKilling.restrict_killingForm_eq_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul,
      LieModule.Weight.toLinear_apply]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hne : (α : LieModule.Weight K H L) ((IsKilling.cartanEquivDual H).symm α) ≠ 0 := by
    rw [hval_eq]; exact TauCeti.invForm_self_ne_zero hα
  exact lt_of_le_of_ne hnonneg hne.symm

private theorem killingForm_chevalleySystem_pos_rat {t : TauCeti.DynkinType} (ht : t.Valid)
    (γ : Fin t.numRoots) :
    0 < killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)
      (t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) := by
  rw [← TauCeti.DynkinType.extendRootFamily_rootEquiv (t.chevalleySystem ht) γ,
    ← TauCeti.DynkinType.extendRootFamily_neg_rootEquiv (t.chevalleySystem ht) γ,
    (t.isChevalleySystem_chevalleySystem ht).toIsSl2System.killingForm_root_neg_eq
      (t.rootEquiv ht γ) (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht γ))]
  exact mul_pos two_pos (inv_pos.mpr (killingForm_root_neg_pos (t.rootEquiv ht γ)))

private theorem killingForm_cartan_eq_sum_sq_rat {t : TauCeti.DynkinType} (ht : t.Valid)
    (i j : Fin t.rank) :
    killingForm ℚ (t.lieAlgebra ht) ((t.lieBasis ht).h i) ((t.lieBasis ht).h j) =
      ∑ α ∈ (t.cartanSubalgebra ht).root,
        (α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) (t.cartanBasis ht i) *
          (α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht j) := by
  rw [← t.coe_cartanBasis ht i, ← t.coe_cartanBasis ht j]
  change ((killingForm ℚ (t.lieAlgebra ht)).restrict (t.cartanSubalgebra ht))
    (t.cartanBasis ht i) (t.cartanBasis ht j) = _
  rw [LieAlgebra.IsKilling.restrict_killingForm_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
  rfl

private theorem chevalleyBasisK_repr_conj {t : TauCeti.DynkinType} (ht : t.Valid)
    (x : ℂ ⊗[ℚ] t.lieAlgebra ht) :
    (∀ i : Fin t.rank, (t.chevalleyBasisK ht ℂ).repr (compactConjInvolution ht x) (.inl i) =
        -star ((t.chevalleyBasisK ht ℂ).repr x (.inl i))) ∧
      (∀ γ : Fin t.numRoots, (t.chevalleyBasisK ht ℂ).repr (compactConjInvolution ht x)
          (.inr ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) =
        -star ((t.chevalleyBasisK ht ℂ).repr x (.inr γ))) := by
  let b := t.chevalleyBasisK ht ℂ
  let σ : Fin t.numRoots → Fin t.numRoots :=
    fun γ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
  have hσ : Function.Involutive σ :=
    (t.simplyConnectedRootDatum ht).reflectionPerm_reflectionPerm_self
  have hexp : compactConjInvolution ht x =
      (∑ j : Fin t.rank, (-star (b.repr x (.inl j))) • b (.inl j)) +
        ∑ δ : Fin t.numRoots, (-star (b.repr x (.inr δ))) • b (.inr (σ δ)) := by
    conv_lhs => rw [← b.sum_repr x, Fintype.sum_sum_type]
    simp only [ConjLieInvolution.map_add, ConjLieInvolution.map_sum,
      ConjLieInvolution.map_smul, b, t.chevalleyBasisK_inl, t.chevalleyBasisK_inr,
      compactConjInvolution_tmul, star_one, t.chevalleyInvolution_lieBasis_h,
      t.chevalleyInvolution_chevalleySystem, TensorProduct.tmul_neg, smul_neg, neg_smul]
    rfl
  refine ⟨fun i ↦ ?_, fun γ ↦ ?_⟩ <;> rw [hexp, map_add, map_sum, map_sum] <;>
    simp only [b, map_smul, Finsupp.coe_add, Finset.sum_apply', Pi.add_apply, smul_eq_mul,
      (t.chevalleyBasisK ht ℂ).repr_self, Finsupp.single_apply, Finsupp.smul_apply,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · change (∑ δ : Fin t.numRoots,
        if σ δ = σ γ then -star ((t.chevalleyBasisK ht ℂ).repr x (.inr δ)) else 0) =
      -star ((t.chevalleyBasisK ht ℂ).repr x (.inr γ))
    simp only [hσ.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem killingForm_realForm_baseChange {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Module.Free ℚ L] [Module.Finite ℚ L] {k : LieSubalgebra ℝ (ℂ ⊗[ℚ] L)}
    (hk : IsRealForm k) [FiniteDimensional ℝ k] (u : k) :
    ((killingForm ℝ k u u : ℝ) : ℂ) = ((killingForm ℚ L).baseChange ℂ) u.1 u.1 := by
  have hform₁ : killingForm ℂ (ℂ ⊗[ℝ] k) = (killingForm ℝ k).baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ k k ℂ
  have hform₂ : killingForm ℂ (ℂ ⊗[ℚ] L) = (killingForm ℚ L).baseChange ℂ :=
    LieModule.traceForm_baseChange ℚ L L ℂ
  have hbc : killingForm ℂ (ℂ ⊗[ℝ] k) (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] u) =
      ((killingForm ℝ k u u : ℝ) : ℂ) := by
    rw [hform₁, LinearMap.BilinForm.baseChange_tmul, one_mul, Algebra.smul_def, mul_one,
      Complex.coe_algebraMap]
  rw [← hbc, ← LieAlgebra.killingForm_of_equiv_apply hk.lieEquiv (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] u),
    IsRealForm.lieEquiv_tmul, one_smul, hform₂]

private theorem eq_zero_of_sum_weight_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] [IsKilling ℚ L] {H : LieSubalgebra ℚ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℚ H L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ H)
    (r : ι → ℝ)
    (hroot : ∀ α ∈ H.root,
      ∑ i : ι, r i * ((α : LieModule.Weight ℚ H L) (b i) : ℝ) = 0)
    (j : ι) : r j = 0 := by
  classical
  have hmem : b.coord j ∈
      Submodule.span ℚ (LieModule.Weight.toLinear ℚ H L '' {α | α.IsNonZero}) := by
    rw [LieAlgebra.IsKilling.span_weight_isNonZero_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs, q, hq⟩ := (Submodule.mem_span_image_iff_exists_fun ℚ).mp hmem
  have hj_eval : ∀ i : ι, (if i = j then (1 : ℝ) else 0) =
      ∑ α : ↥s, (q α : ℝ) * (α.1 (b i) : ℝ) := fun i ↦ by
    have hiq := congrArg (fun f : Module.Dual ℚ H ↦ f (b i)) hq
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply] at hiq
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LieModule.Weight.toLinear_apply] at hiq
    have hcast := congrArg (Rat.cast (K := ℝ)) hiq
    push_cast at hcast
    simpa only [apply_ite, Rat.cast_one, Rat.cast_zero] using hcast.symm
  calc r j = ∑ i : ι, r i * (if i = j then (1 : ℝ) else 0) := by simp
    _ = ∑ i : ι, r i * ∑ α : ↥s, (q α : ℝ) * (α.1 (b i) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hj_eval i]
    _ = ∑ α : ↥s, (q α : ℝ) * ∑ i : ι, r i * (α.1 (b i) : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun α _ ↦ by
        have hmem_root : α.1 ∈ H.root := by
          simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs α.2
        rw [hroot α.1 hmem_root, mul_zero]

private theorem killingForm_h_chevalley_eq_zero {t : TauCeti.DynkinType} (ht : t.Valid)
    (i : Fin t.rank) (γ : Fin t.numRoots) :
    killingForm ℚ (t.lieAlgebra ht) ((t.lieBasis ht).h i) (t.chevalleySystem ht γ) = 0 := by
  refine LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℚ
    (t.lieAlgebra ht) (t.cartanSubalgebra ht) (α := (0 : t.cartanSubalgebra ht → ℚ)) ?_
    (t.chevalleySystem_mem_rootSpace ht γ) (by simp)
  rw [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule, ← t.coe_cartanBasis ht i]
  exact (t.cartanBasis ht i).2

private theorem killingForm_chevalley_eq_zero {t : TauCeti.DynkinType} (ht : t.Valid)
    (γ δ : Fin t.numRoots)
    (hne : δ ≠ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ) :
    killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ) (t.chevalleySystem ht δ) = 0 :=
  LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℚ
    (t.lieAlgebra ht) (t.cartanSubalgebra ht) (t.chevalleySystem_mem_rootSpace ht γ)
    (t.chevalleySystem_mem_rootSpace ht δ) fun hz ↦ by
      refine hne ((t.simplyConnectedRootDatum ht).root.injective ?_)
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      exact eq_neg_of_add_eq_zero_right (TauCeti.DynkinType.coe_rootEquiv_add_eq_zero_iff.mp hz)

private theorem killingForm_chevalley_root_sum {t : TauCeti.DynkinType} (ht : t.Valid)
    (d : Fin t.numRoots → ℂ)
    (hd : ∀ γ : Fin t.numRoots,
      d ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) = -star (d γ)) :
    (∑ γ : Fin t.numRoots, d γ * ∑ δ : Fin t.numRoots,
      d δ * (killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht δ)
        (t.chevalleySystem ht γ) : ℂ)) =
      -((∑ γ : Fin t.numRoots, Complex.normSq (d γ) *
        (killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)
          (t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) :
          ℝ) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
    (fun δ _ hne ↦ by
      rw [LieModule.traceForm_comm, killingForm_chevalley_eq_zero ht γ δ hne,
        Rat.cast_zero, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    LieModule.traceForm_comm, hd γ, ← mul_assoc, mul_neg, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_ratCast]
  ring

private theorem killingForm_chevalley_cartan_sum {t : TauCeti.DynkinType} (ht : t.Valid)
    (r : Fin t.rank → ℝ) (c : Fin t.rank → ℂ)
    (hc : ∀ i : Fin t.rank, c i = Complex.I * (r i : ℂ)) :
    (∑ i : Fin t.rank, c i * ∑ j : Fin t.rank,
      c j * (killingForm ℚ (t.lieAlgebra ht)
        ((t.lieBasis ht).h j) ((t.lieBasis ht).h i) : ℂ)) =
      -((∑ α ∈ (t.cartanSubalgebra ht).root, (∑ i : Fin t.rank, r i *
        ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
          (t.cartanBasis ht i) : ℝ)) ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i j : Fin t.rank,
      c i * (c j * (killingForm ℚ (t.lieAlgebra ht)
        ((t.lieBasis ht).h j) ((t.lieBasis ht).h i) : ℂ)) =
        -((∑ α ∈ (t.cartanSubalgebra ht).root,
          (r i * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht i) : ℝ)) *
          (r j * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht j) : ℝ)) : ℝ) : ℂ) := by
    intro i j
    rw [hc i, hc j, LieModule.traceForm_comm, killingForm_cartan_eq_sum_sq_rat ht i j]
    push_cast
    have hI : Complex.I * (r i : ℂ) * (Complex.I * (r j : ℂ)) =
        -((r i : ℂ) * (r j : ℂ)) := by
      calc _ = (Complex.I * Complex.I) * ((r i : ℂ) * (r j : ℂ)) := by ring
        _ = -((r i : ℂ) * (r j : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [← mul_assoc, hI, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [Finset.mul_sum, hterm, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  congr 2
  calc ∑ i : Fin t.rank, ∑ j : Fin t.rank, ∑ α ∈ (t.cartanSubalgebra ht).root,
        r i * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
          (t.cartanBasis ht i) : ℝ) *
          (r j * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht j) : ℝ))
      = ∑ i : Fin t.rank, ∑ α ∈ (t.cartanSubalgebra ht).root, ∑ j : Fin t.rank,
        r i * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
          (t.cartanBasis ht i) : ℝ) *
          (r j * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht j) : ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ α ∈ (t.cartanSubalgebra ht).root, ∑ i : Fin t.rank, ∑ j : Fin t.rank,
        r i * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
          (t.cartanBasis ht i) : ℝ) *
          (r j * ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht j) : ℝ)) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

private theorem chevalleyBasisK_expand {t : TauCeti.DynkinType} (ht : t.Valid)
    (x : ℂ ⊗[ℚ] t.lieAlgebra ht) :
    x = (∑ i : Fin t.rank,
        (t.chevalleyBasisK ht ℂ).repr x (.inl i) • ((1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) +
      ∑ γ : Fin t.numRoots,
        (t.chevalleyBasisK ht ℂ).repr x (.inr γ) • ((1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
  conv_lhs => rw [← (t.chevalleyBasisK ht ℂ).sum_repr x, Fintype.sum_sum_type]
  simp only [t.chevalleyBasisK_inl, t.chevalleyBasisK_inr]

private theorem killingForm_compactChevalleyForm_eq {t : TauCeti.DynkinType} (ht : t.Valid)
    (u : compactChevalleyForm ht) :
    killingForm ℝ (compactChevalleyForm ht) u u =
      -(∑ α ∈ (t.cartanSubalgebra ht).root, (∑ i : Fin t.rank,
        ((t.chevalleyBasisK ht ℂ).repr u.1 (.inl i)).im *
          ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
            (t.cartanBasis ht i) : ℝ)) ^ 2) -
      ∑ γ : Fin t.numRoots, Complex.normSq ((t.chevalleyBasisK ht ℂ).repr u.1 (.inr γ)) *
        (killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)
          (t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) : ℝ) := by
  let b := t.chevalleyBasisK ht ℂ
  let c : Fin t.rank → ℂ := fun i ↦ b.repr u.1 (.inl i)
  let d : Fin t.numRoots → ℂ := fun γ ↦ b.repr u.1 (.inr γ)
  let r : Fin t.rank → ℝ := fun i ↦ (c i).im
  -- Step 1: Expand `u` in the Chevalley basis and constrain coordinates by `θ(u) = u`.
  have hu_expand : u.1 = (∑ i : Fin t.rank, c i • ((1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) +
      ∑ γ : Fin t.numRoots, d γ • ((1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ) :=
    chevalleyBasisK_expand ht u.1
  have hconj := chevalleyBasisK_repr_conj ht u.1
  rw [(mem_compactChevalleyForm_iff ht).mp u.2] at hconj
  have hc_eq : ∀ i : Fin t.rank, c i = Complex.I * (r i : ℂ) := fun i ↦ by
    have hre := congrArg Complex.re (hconj.1 i)
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    exact Complex.ext (by simp; linarith) (by simp [r])
  have hd_conj : ∀ γ : Fin t.numRoots,
      d ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) = -star (d γ) := fun γ ↦ by
    change ((t.chevalleyBasisK ht ℂ).repr u.1)
        (.inr ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) =
      -star (((t.chevalleyBasisK ht ℂ).repr u.1) (.inr γ))
    exact hconj.2 γ
  -- Step 2: Transport the Killing form via `ℝ → ℂ ← ℚ` base change and root-space orthogonality.
  have hbase_real : ((killingForm ℝ (compactChevalleyForm ht) u u : ℝ) : ℂ) =
      ((killingForm ℚ (t.lieAlgebra ht)).baseChange ℂ) u.1 u.1 :=
    killingForm_realForm_baseChange (isRealForm_compactChevalleyForm ht) u
  have hkill_eh : ∀ (γ : Fin t.numRoots) (i : Fin t.rank),
      killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ) ((t.lieBasis ht).h i) = 0 :=
    fun γ i ↦ (LieModule.traceForm_comm ℚ (t.lieAlgebra ht) (t.lieAlgebra ht) _ _).trans
      (killingForm_h_chevalley_eq_zero ht i γ)
  have hcalc : ((killingForm ℝ (compactChevalleyForm ht) u u : ℝ) : ℂ) =
      -((∑ α ∈ (t.cartanSubalgebra ht).root, (∑ i : Fin t.rank, r i *
        ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
          (t.cartanBasis ht i) : ℝ)) ^ 2 : ℝ) : ℂ) -
      ((∑ γ : Fin t.numRoots, Complex.normSq (d γ) *
        (killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)
          (t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)) :
          ℝ) : ℝ) : ℂ) := by
    rw [hbase_real]
    conv_lhs => rw [hu_expand]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.baseChange_tmul,
      Algebra.smul_def, eq_ratCast, mul_one, killingForm_h_chevalley_eq_zero, hkill_eh,
      Rat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [killingForm_chevalley_cartan_sum ht r c hc_eq,
      killingForm_chevalley_root_sum ht d hd_conj]
    ring
  -- Step 3: Project onto the real part.
  rw [← Complex.ofReal_re (killingForm ℝ (compactChevalleyForm ht) u u), hcalc]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  rfl

/-- The Killing form on the compact Chevalley real form `compactChevalleyForm ht` is strictly
negative definite. -/
theorem killingForm_compactChevalleyForm_self_neg {t : TauCeti.DynkinType} (ht : t.Valid)
    {u : compactChevalleyForm ht} (hu : u ≠ 0) :
    killingForm ℝ (compactChevalleyForm ht) u u < 0 := by
  let σ : Fin t.numRoots → Fin t.numRoots :=
    fun γ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
  let b := t.chevalleyBasisK ht ℂ
  let c : Fin t.rank → ℂ := fun i ↦ b.repr u.1 (.inl i)
  let d : Fin t.numRoots → ℂ := fun γ ↦ b.repr u.1 (.inr γ)
  let r : Fin t.rank → ℝ := fun i ↦ (c i).im
  let S₁ : ℝ := ∑ α ∈ (t.cartanSubalgebra ht).root, (∑ i : Fin t.rank, r i *
    ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
      (t.cartanBasis ht i) : ℝ)) ^ 2
  let S₂ : ℝ := ∑ γ : Fin t.numRoots, Complex.normSq (d γ) *
    (killingForm ℚ (t.lieAlgebra ht) (t.chevalleySystem ht γ)
      (t.chevalleySystem ht (σ γ)) : ℝ)
  -- Step 1: Show `κ(u, u) = -S₁ - S₂ ≤ 0`.
  have hS1_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS2_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (Complex.normSq_nonneg _)
      (Rat.cast_nonneg.mpr (killingForm_chevalleySystem_pos_rat ht γ).le)
  have hreal : killingForm ℝ (compactChevalleyForm ht) u u = -S₁ - S₂ :=
    killingForm_compactChevalleyForm_eq ht u
  refine lt_of_le_of_ne (by linarith) fun hzero ↦ hu (Subtype.ext ?_)
  -- Step 2: Vanishing of `S₁` and `S₂` forces all root and Cartan coordinates to vanish.
  have hS1_zero : S₁ = 0 := by linarith
  have hS2_zero : S₂ = 0 := by linarith
  have hd_zero : ∀ γ : Fin t.numRoots, d γ = 0 := fun γ ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦
      mul_nonneg (Complex.normSq_nonneg _)
        (Rat.cast_nonneg.mpr (killingForm_chevalleySystem_pos_rat ht γ').le)).mp
        hS2_zero γ (Finset.mem_univ γ)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right
      (Rat.cast_pos.mpr (killingForm_chevalleySystem_pos_rat ht γ)).ne')
  have hroot_zero : ∀ α ∈ (t.cartanSubalgebra ht).root, ∑ i : Fin t.rank, r i *
      ((α : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
        (t.cartanBasis ht i) : ℝ) = 0 := fun α hα ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS1_zero α hα)
  have hr_zero : ∀ j : Fin t.rank, r j = 0 :=
    eq_zero_of_sum_weight_eq_zero (t.cartanBasis ht) r hroot_zero
  have hconj := chevalleyBasisK_repr_conj ht u.1
  rw [(mem_compactChevalleyForm_iff ht).mp u.2] at hconj
  have hc_zero : ∀ i : Fin t.rank, c i = 0 := fun i ↦ by
    have hre := congrArg Complex.re (hconj.1 i)
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    exact Complex.ext (by simp; linarith) (hr_zero i)
  have hu_expand : u.1 = (∑ i : Fin t.rank, c i • ((1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) +
      ∑ γ : Fin t.numRoots, d γ • ((1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ) :=
    chevalleyBasisK_expand ht u.1
  rw [hu_expand, Finset.sum_eq_zero fun i _ ↦ by rw [hc_zero i, zero_smul],
    Finset.sum_eq_zero fun γ _ ↦ by rw [hd_zero γ, zero_smul], add_zero]
  rfl

/-- `compactChevalleyForm ht` is a compact real form of `ℂ ⊗[ℚ] t.lieAlgebra ht`. -/
theorem isCompactRealForm_compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsCompactRealForm (compactChevalleyForm ht) :=
  isCompactRealForm_iff.mpr ⟨isRealForm_compactChevalleyForm ht,
    isCompactRealLieAlgebra_of_killingForm_negDef fun _ hu ↦
      killingForm_compactChevalleyForm_self_neg ht hu⟩

/-- `compactChevalleyForm ht` has nondegenerate real Killing form (`IsKilling ℝ`). -/
theorem isKilling_compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsKilling ℝ (compactChevalleyForm ht) :=
  (isRealForm_compactChevalleyForm ht).isKilling_iff.mpr (isKilling_dynkinTensor ht ℂ)

/-- `compactChevalleyForm ht` is a simple real Lie algebra for every valid Dynkin type `t`. -/
theorem isSimple_compactChevalleyForm {t : TauCeti.DynkinType} (ht : t.Valid) :
    IsSimple ℝ (compactChevalleyForm ht) :=
  have _ : IsSimple ℂ (ℂ ⊗[ℚ] t.lieAlgebra ht) := isSimple_complex_dynkinTensor ht
  (isRealForm_compactChevalleyForm ht).isSimple_of_isSimple_complex

example : ∃ (h : (TauCeti.DynkinType.A 1).Valid),
    Module.finrank ℝ (compactChevalleyForm h) = 3 ∧
      IsCompactRealForm (compactChevalleyForm h) ∧
      IsSimple ℝ (compactChevalleyForm h) ∧
      ∃ u : compactChevalleyForm h, u ≠ 0 ∧
        killingForm ℝ (compactChevalleyForm h) u u < 0 := by
  have h : (TauCeti.DynkinType.A 1).Valid := TauCeti.DynkinType.valid_A.mpr le_rfl
  have hdim : Module.finrank ℝ (compactChevalleyForm h) = 3 := by
    rw [finrank_compactChevalleyForm, dynkinDim_A]
  have : Nontrivial (compactChevalleyForm h) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (compactChevalleyForm h))
  obtain ⟨u, hu⟩ := exists_ne (0 : compactChevalleyForm h)
  exact ⟨h, hdim, isCompactRealForm_compactChevalleyForm h, isSimple_compactChevalleyForm h,
    u, hu, killingForm_compactChevalleyForm_self_neg h hu⟩

end ChevalleyCompactForm

end PaperLib.LieAlgebra
