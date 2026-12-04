/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Tropical.ConeComplex

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tropical Abelian Varieties and Their Voronoi Moduli Space

This module develops principally polarized tropical abelian varieties (PPTAVs), extended PPTAVs,
the rational-nullspace PSD cone $\Omega_g^{\mathrm{rt}}$, $\mathrm{GL}_g(\mathbb{Z})$ moduli spaces
$A_g^{\mathrm{trop}}$ and $A_g^{\mathrm{trop},\mathrm{V}}$, canonical Gram matrices and moduli
points, and a continuity criterion from `ConeComplex D` to $A_g^{\mathrm{trop},\mathrm{V}}$. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `IntegralTorus`, `dim`, `periodMap`, `realPairing`, `realPeriodMap`, `IsNondegenerate`,
  `realPoints`, `SemiPolarization`, `realLinearMap`, `IsPosDef`, `gramMatrix`, `Hom`,
  `directSumZero`: integral tori, real extensions, polarizations, and homomorphisms.
* `PPTAV`, `ExtendedPPTAV`, `ExtendedPPTAV.Iso`, `ExtendedPPTAV.gramMatrix`,
  `HasRationalNullspace`, `toModuliPoint`, `moduliPoint`, `blockDiagZero`, `intGLToReal`,
  `glCongruence`, `OmegaRT`, `OmegaPosDef`, `TropicalAbelianModuli`,
  `TropicalAbelianModuliVoronoi`, `tropicalAbelianModuliToVoronoi`, `coneComplexToModuli`,
  `intMatrixDiagMap`: PPTAVs, $\Omega_g^{\mathrm{rt}}$, moduli spaces, and glued maps.

## Main results

* `isNondegenerate_iff_bijective_realPeriodMap`, `isNondegenerate_iff_pairingMatrix_det_ne_zero`,
  `isNondegenerate_lattice`, `SemiPolarization.realPairing_symm`, `realPairing_posSemidef`,
  `gramMatrix_posSemidef`, `isPosDef_iff_gramMatrix_posDef`, `injective_of_isPosDef`,
  `injective_realLinearMap_of_isPosDef`, `Hom.isPosDef_pullbackSemiPolarization`,
  `dim_directSumZero`, `isPrincipal_directSumZero`: nondegeneracy and real polarization extensions.
* `hasRationalNullspace_of_posDef`, `posDef_iff_det_ne_zero_of_posSemidef`,
  `posSemidef_intMatrix_diag`, `hasRationalNullspace_intMatrix_diag`, `posSemidef_blockDiagZero`,
  `hasRationalNullspace_blockDiagZero`, `det_glCongruence`, `posSemidef_glCongruence`,
  `posDef_glCongruence`, `hasRationalNullspace_glCongruence`, `toModuliPoint_basis_indep`,
  `toModuliPoint_eq_of_iso`, `moduliPoint_eq_of_iso`, `tropicalAbelianModuliToVoronoi_moduliPoint`,
  `coneComplexToModuli_chart`, `coneComplexToModuli_unique`,
  `tropicalAbelianModuliToVoronoi_ne_of_det_eq_zero`, `moduliPoint_ne_extended_of_det_eq_zero`,
  `moduliPoint_diagTwo_ne_degTwo`: closure of $\Omega_g^{\mathrm{rt}}$, moduli invariance, chart
  compatibility, and moduli separation.

## References

* G. Mikhalkin and I. Zharkov, Contemp. Math. **465** (2008), `doi:10.1090/conm/465/09104`.
* S. Brannetti, M. Melo, and F. Viviani, Adv. Math. **226** (2011), 2546–2586,
  `doi:10.1016/j.aim.2010.09.011`.
* M. Chan, M. Melo, and F. Viviani, Contemp. Math. **589** (2013), `doi:10.1090/conm/589/11742`.
-/

public section

open CategoryTheory Matrix Set Topology
open scoped NNReal TensorProduct

namespace PaperLib.AlgebraicGeometry.Tropical

open _root_.AlgebraicGeometry.Tropical

universe w v u

private lemma clear_rat_denominators_real {n : Type*} [Fintype n] [DecidableEq n] (q : n → ℚ) :
    let D : ℕ := ∏ j : n, (q j).den
    let v : n → ℤ := fun i ↦ (q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den)
    0 < D ∧ ∀ i, (v i : ℝ) = (D : ℝ) * (q i : ℝ) := by
  intro D v; refine ⟨Finset.prod_pos fun j _ ↦ (q j).pos, fun i ↦ ?_⟩
  have hD : (D : ℚ) = ((q i).den : ℚ) * ↑(∏ j ∈ Finset.univ.erase i, (q j).den) := by
    dsimp only [D]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i), Nat.cast_mul]
  have hden : ((q i).den : ℚ) * q i = (q i).num :=
    (congrArg (((q i).den : ℚ) * ·) (q i).num_div_den.symm).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (q i).den_nz))
  have hq : ((v i : ℤ) : ℚ) = (D : ℚ) * q i := by
    dsimp only [v]; rw [hD, Int.cast_mul, Int.cast_natCast, ← hden]; ring
  simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
    congrArg (Rat.cast (K := ℝ)) hq

private lemma tmul_one_eq_zero_iff {M : Type*} [AddCommGroup M] [Module.Free ℤ M] (x : M) :
    (1 : ℝ) ⊗ₜ[ℤ] x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap ℤ ℝ) Int.cast_injective
  have h0 : LinearMap.rTensor M (Algebra.linearMap ℤ ℝ) ((1 : ℤ) ⊗ₜ[ℤ] x) =
      LinearMap.rTensor M (Algebra.linearMap ℤ ℝ) 0 := by simpa [map_zero] using h
  simpa using congrArg (TensorProduct.lid ℤ M) (hinj h0)

private noncomputable def homRealEquiv {g : ℕ} {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin g) ℤ M) : (M →ₗ[ℤ] ℝ) ≃ₗ[ℝ] (Fin g → ℝ) where
  toFun f i := f (b i)
  invFun v := { toFun := fun x ↦ ∑ i, (b.repr x i : ℝ) * v i
                map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun _ _ ↦ by simp [zsmul_eq_mul, mul_assoc, Finset.mul_sum] }
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := LinearMap.ext fun x ↦ by
    have hx := congrArg f (b.sum_repr x)
    simp only [map_sum, map_zsmul, zsmul_eq_mul] at hx; exact hx
  right_inv v := funext fun i ↦ by simp [Module.Basis.repr_self, Finsupp.single_apply]

private lemma mulVec_injective_iff_det_ne_zero {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) :
    Function.Injective M.mulVec ↔ M.det ≠ 0 := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-! ### 1. Integral Tori, Polarizations, Homomorphisms, PPTAVs, and Extended PPTAVs -/

section IntegralTorus

/-- An integral torus consisting of finite-rank free `ℤ`-modules of cocharacters `Λ` and
characters `Λ'` of equal rank equipped with a bilinear period pairing `Λ × Λ' → ℝ`. -/
structure IntegralTorus where
  /-- Cocharacter lattice `Λ`. -/
  Cochar : Type u
  /-- Additive group structure on `Cochar`. -/
  [addCommGroupCochar : AddCommGroup Cochar]
  /-- Freeness of `Cochar` as a `ℤ`-module. -/
  [freeCochar : Module.Free ℤ Cochar]
  /-- Finiteness of `Cochar` as a `ℤ`-module. -/
  [finiteCochar : Module.Finite ℤ Cochar]
  /-- Character lattice `Λ'`. -/
  Char : Type u
  /-- Additive group structure on `Char`. -/
  [addCommGroupChar : AddCommGroup Char]
  /-- Freeness of `Char` as a `ℤ`-module. -/
  [freeChar : Module.Free ℤ Char]
  /-- Finiteness of `Char` as a `ℤ`-module. -/
  [finiteChar : Module.Finite ℤ Char]
  /-- Equality of lattice ranks. -/
  rank_eq : Module.finrank ℤ Cochar = Module.finrank ℤ Char
  /-- Bilinear period pairing `Λ →ₗ[ℤ] Λ' →ₗ[ℤ] ℝ`. -/
  pairing : Cochar →ₗ[ℤ] Char →ₗ[ℤ] ℝ

attribute [instance] IntegralTorus.addCommGroupCochar IntegralTorus.freeCochar
  IntegralTorus.finiteCochar IntegralTorus.addCommGroupChar IntegralTorus.freeChar
  IntegralTorus.finiteChar

namespace IntegralTorus

/-- Dimension of an integral torus, equal to the `ℤ`-rank of its cocharacter lattice. -/
@[expose] noncomputable def dim (T : IntegralTorus.{u}) : ℕ := Module.finrank ℤ T.Cochar

/-- Definitional unfolding of `IntegralTorus.dim`. -/
theorem dim_def (T : IntegralTorus.{u}) : T.dim = Module.finrank ℤ T.Cochar := rfl

/-- The `ℤ`-rank of `T.Char` equals `T.dim`. -/
theorem finrank_char (T : IntegralTorus.{u}) : Module.finrank ℤ T.Char = T.dim := T.rank_eq.symm

/-- Period homomorphism `Λ' →ₗ[ℤ] Hom_ℤ(Λ, ℝ)` sending `y` to `x ↦ [x, y]`. -/
@[expose] def periodMap (T : IntegralTorus.{u}) : T.Char →ₗ[ℤ] (T.Cochar →ₗ[ℤ] ℝ) := T.pairing.flip

/-- Evaluation of `IntegralTorus.periodMap`. -/
@[simp, grind =] theorem periodMap_apply (T : IntegralTorus.{u}) (y : T.Char) (x : T.Cochar) :
    T.periodMap y x = T.pairing x y := rfl

/-- `ℝ`-bilinear extension of the period pairing `(ℝ ⊗[ℤ] Λ) →ₗ[ℝ] (ℝ ⊗[ℤ] Λ') →ₗ[ℝ] ℝ`. -/
@[expose] noncomputable def realPairing (T : IntegralTorus.{u}) :
    (ℝ ⊗[ℤ] T.Cochar) →ₗ[ℝ] (ℝ ⊗[ℤ] T.Char) →ₗ[ℝ] ℝ := TensorProduct.AlgebraTensorModule.lift
  ((LinearMap.lsmul ℝ (T.Cochar →ₗ[ℤ] ((ℝ ⊗[ℤ] T.Char) →ₗ[ℝ] ℝ))).flip
    { toFun := fun x ↦ TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton ℝ (T.Char →ₗ[ℤ] ℝ) (T.pairing x))
      map_add' := fun _ _ ↦ TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, TensorProduct.AlgebraTensorModule.lift_tmul,
          LinearMap.toSpanSingleton_apply, map_zsmul, zsmul_eq_mul, RingHom.id_apply]; ring })

/-- Evaluation of `IntegralTorus.realPairing` on pure tensors. -/
@[simp, grind =] theorem realPairing_tmul (T : IntegralTorus.{u}) (r s : ℝ) (x : T.Cochar)
    (y : T.Char) : T.realPairing (r ⊗ₜ[ℤ] x) (s ⊗ₜ[ℤ] y) = r * s * T.pairing x y := by
  simp [realPairing, mul_assoc]

/-- `ℝ`-linear extension of the period homomorphism `(ℝ ⊗[ℤ] Λ') →ₗ[ℝ] Hom_ℤ(Λ, ℝ)`. -/
@[expose] noncomputable def realPeriodMap (T : IntegralTorus.{u}) :
    (ℝ ⊗[ℤ] T.Char) →ₗ[ℝ] (T.Cochar →ₗ[ℤ] ℝ) := TensorProduct.AlgebraTensorModule.lift
  ((LinearMap.lsmul ℝ (T.Char →ₗ[ℤ] (T.Cochar →ₗ[ℤ] ℝ))).flip T.periodMap)

/-- Evaluation of `IntegralTorus.realPeriodMap` on pure tensors. -/
@[simp, grind =] theorem realPeriodMap_tmul (T : IntegralTorus.{u}) (s : ℝ) (y : T.Char) :
    T.realPeriodMap (s ⊗ₜ[ℤ] y) = s • T.periodMap y := by simp [realPeriodMap]

/-- `T.realPeriodMap y x` agrees with `T.realPairing (1 ⊗ₜ x) y`. -/
theorem realPeriodMap_apply_eq_realPairing (T : IntegralTorus.{u}) (y : ℝ ⊗[ℤ] T.Char)
    (x : T.Cochar) : T.realPeriodMap y x = T.realPairing ((1 : ℝ) ⊗ₜ[ℤ] x) y := by
  induction y using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Nondegeneracy of the `ℝ`-bilinear extension of the period pairing `[·, ·] : Λ × Λ' → ℝ`
on both sides. -/
@[expose] def IsNondegenerate (T : IntegralTorus.{u}) : Prop :=
  (∀ x : ℝ ⊗[ℤ] T.Cochar, (∀ y : ℝ ⊗[ℤ] T.Char, T.realPairing x y = 0) → x = 0) ∧
    (∀ y : ℝ ⊗[ℤ] T.Char, (∀ x : ℝ ⊗[ℤ] T.Cochar, T.realPairing x y = 0) → y = 0)

/-- Definitional unfolding of `IntegralTorus.IsNondegenerate`. -/
theorem isNondegenerate_def (T : IntegralTorus.{u}) : T.IsNondegenerate ↔
    (∀ x : ℝ ⊗[ℤ] T.Cochar, (∀ y : ℝ ⊗[ℤ] T.Char, T.realPairing x y = 0) → x = 0) ∧
      (∀ y : ℝ ⊗[ℤ] T.Char, (∀ x : ℝ ⊗[ℤ] T.Cochar, T.realPairing x y = 0) → y = 0) := Iff.rfl

private lemma realPairing_eq_dotProduct_mulVec {g : ℕ} (T : IntegralTorus.{u})
    (b₁ : Module.Basis (Fin g) ℤ T.Cochar) (b₂ : Module.Basis (Fin g) ℤ T.Char)
    (x : ℝ ⊗[ℤ] T.Cochar) (y : ℝ ⊗[ℤ] T.Char) : T.realPairing x y = ((b₁.baseChange ℝ).repr x) ⬝ᵥ
      (Matrix.of fun i j ↦ T.pairing (b₁ i) (b₂ j)) *ᵥ ((b₂.baseChange ℝ).repr y) := by
  conv_lhs => rw [← (b₁.baseChange ℝ).sum_repr x, ← (b₂.baseChange ℝ).sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.baseChange_apply, realPairing_tmul, one_mul, dotProduct, mulVec, Matrix.of_apply,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma basis_baseChange_repr_sum {g : ℕ} {M : Type*} [AddCommGroup M]
    (b : Module.Basis (Fin g) ℤ M) (u : Fin g → ℝ) :
    ((b.baseChange ℝ).repr (∑ i, u i • (b.baseChange ℝ) i) : Fin g → ℝ) = u := by
  ext j; simp [Finsupp.single_apply]

private lemma homRealEquiv_realPeriodMap {g : ℕ} (T : IntegralTorus.{u})
    (b₁ : Module.Basis (Fin g) ℤ T.Cochar) (b₂ : Module.Basis (Fin g) ℤ T.Char)
    (y : ℝ ⊗[ℤ] T.Char) : homRealEquiv b₁ (T.realPeriodMap y) =
      (Matrix.of fun i j ↦ T.pairing (b₁ i) (b₂ j)) *ᵥ ((b₂.baseChange ℝ).repr y) := by
  ext i; change T.realPeriodMap y (b₁ i) = _; rw [T.realPeriodMap_apply_eq_realPairing]
  conv_lhs => rw [← (b₂.baseChange ℝ).sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.baseChange_apply, realPairing_tmul,
    one_mul, mulVec, dotProduct, Matrix.of_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `T.IsNondegenerate` holds iff the pairing matrix in any pair of `Fin g`-bases of `T.Cochar`
and `T.Char` has nonzero determinant. -/
theorem isNondegenerate_iff_pairingMatrix_det_ne_zero {g : ℕ} (T : IntegralTorus.{u})
    (b₁ : Module.Basis (Fin g) ℤ T.Cochar) (b₂ : Module.Basis (Fin g) ℤ T.Char) :
    T.IsNondegenerate ↔ (Matrix.of fun i j ↦ T.pairing (b₁ i) (b₂ j)).det ≠ 0 := by
  let M : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j ↦ T.pairing (b₁ i) (b₂ j)
  let B₁ := b₁.baseChange ℝ; let B₂ := b₂.baseChange ℝ
  have hkerL : ∀ x, (∀ y, T.realPairing x y = 0) ↔ Mᵀ *ᵥ (B₁.repr x) = 0 := fun x ↦
    ⟨fun h ↦ funext fun j ↦ by
      have hj := h (B₂ j); rw [realPairing_eq_dotProduct_mulVec T b₁ b₂] at hj
      simpa [B₂, Module.Basis.repr_self, dotProduct, mulVec, Matrix.transpose_apply,
        Finsupp.single_apply, mul_comm, M] using hj, fun h y ↦ by
      rw [realPairing_eq_dotProduct_mulVec T b₁ b₂, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, h, zero_dotProduct]⟩
  have hkerR : ∀ y, (∀ x, T.realPairing x y = 0) ↔ M *ᵥ (B₂.repr y) = 0 := fun y ↦
    ⟨fun h ↦ funext fun i ↦ by
      have hi := h (B₁ i); rw [realPairing_eq_dotProduct_mulVec T b₁ b₂] at hi
      simpa [B₁, Module.Basis.repr_self, dotProduct, Finsupp.single_apply, M] using hi,
     fun h x ↦ by rw [realPairing_eq_dotProduct_mulVec T b₁ b₂, h, dotProduct_zero]⟩
  have hleft : (∀ x, (∀ y, T.realPairing x y = 0) → x = 0) ↔ M.det ≠ 0 := by
    rw [← Matrix.det_transpose M, ← mulVec_injective_iff_det_ne_zero Mᵀ]
    refine ⟨fun h ↦ ?_, fun hinj x hx ↦ B₁.repr.injective (Finsupp.ext fun i ↦
      congrFun (hinj (((hkerL x).mp hx).trans (Matrix.mulVec_zero Mᵀ).symm)) i)⟩
    change Function.Injective Mᵀ.mulVecLin; rw [injective_iff_map_eq_zero]; intro u hu
    have hx' := congrArg (fun z ↦ (B₁.repr z : Fin g → ℝ))
      (h (∑ i, u i • B₁ i) ((hkerL _).mpr (by rw [basis_baseChange_repr_sum]; exact hu)))
    rwa [basis_baseChange_repr_sum, map_zero] at hx'
  have hright : (∀ y, (∀ x, T.realPairing x y = 0) → y = 0) ↔ M.det ≠ 0 := by
    rw [← mulVec_injective_iff_det_ne_zero M]
    refine ⟨fun h ↦ ?_, fun hinj y hy ↦ B₂.repr.injective (Finsupp.ext fun j ↦
      congrFun (hinj (((hkerR y).mp hy).trans (Matrix.mulVec_zero M).symm)) j)⟩
    change Function.Injective M.mulVecLin; rw [injective_iff_map_eq_zero]; intro v hv
    have hy' := congrArg (fun z ↦ (B₂.repr z : Fin g → ℝ))
      (h (∑ i, v i • B₂ i) ((hkerR _).mpr (by rw [basis_baseChange_repr_sum]; exact hv)))
    rwa [basis_baseChange_repr_sum, map_zero] at hy'
  rw [isNondegenerate_def, hleft, hright, and_self]

/-- `T.IsNondegenerate` holds iff `T.realPeriodMap : ℝ ⊗[ℤ] T.Char →ₗ[ℝ] Hom_ℤ(T.Cochar, ℝ)` is
bijective. -/
theorem isNondegenerate_iff_bijective_realPeriodMap (T : IntegralTorus.{u}) :
    T.IsNondegenerate ↔ Function.Bijective T.realPeriodMap := by
  let b₁ : Module.Basis (Fin T.dim) ℤ T.Cochar := Module.finBasis ℤ T.Cochar
  let b₂ : Module.Basis (Fin T.dim) ℤ T.Char := Module.finBasisOfFinrankEq ℤ T.Char T.finrank_char
  let M : Matrix (Fin T.dim) (Fin T.dim) ℝ := Matrix.of fun i j ↦ T.pairing (b₁ i) (b₂ j)
  rw [T.isNondegenerate_iff_pairingMatrix_det_ne_zero b₁ b₂]
  have hcomp : (homRealEquiv b₁ : (T.Cochar →ₗ[ℤ] ℝ) → (Fin T.dim → ℝ)) ∘ T.realPeriodMap =
      M.mulVec ∘ ((b₂.baseChange ℝ).equivFun : (ℝ ⊗[ℤ] T.Char) → (Fin T.dim → ℝ)) :=
    funext fun y ↦ homRealEquiv_realPeriodMap T b₁ b₂ y
  rw [← Function.Bijective.of_comp_iff' (homRealEquiv b₁).bijective T.realPeriodMap, hcomp,
    Function.Bijective.of_comp_iff M.mulVec (b₂.baseChange ℝ).equivFun.bijective,
    ← mulVec_injective_iff_det_ne_zero M]
  refine ⟨fun hinj ↦ ⟨hinj, fun w ↦ ?_⟩, fun h ↦ h.1⟩
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨(u⁻¹ : Matrix _ _ ℝ) *ᵥ w, by rw [← hu, Matrix.mulVec_mulVec]; simp⟩

/-- Real nondegeneracy of an integral torus implies `ℤ`-lattice nondegeneracy on both sides. -/
theorem isNondegenerate_lattice {T : IntegralTorus.{u}} (hT : T.IsNondegenerate) :
    (∀ x, (∀ y, T.pairing x y = 0) → x = 0) ∧ (∀ y, (∀ x, T.pairing x y = 0) → y = 0) :=
  ⟨fun x hx ↦ (tmul_one_eq_zero_iff x).mp (hT.1 ((1 : ℝ) ⊗ₜ[ℤ] x) fun y' ↦ by
    induction y' using TensorProduct.inductionOn with
    | tmul _ _ => simp [hx _] | add _ _ h₁ h₂ => simp [h₁, h₂]),
   fun y hy ↦ (tmul_one_eq_zero_iff y).mp (hT.2 ((1 : ℝ) ⊗ₜ[ℤ] y) fun x' ↦ by
    induction x' using TensorProduct.inductionOn with
    | tmul _ _ => simp [hy _] | add _ _ h₁ h₂ => simp [h₁, h₂])⟩

/-- Real torus `Hom_ℤ(Λ, ℝ) / Λ'` associated to an integral torus. -/
@[expose] def realPoints (T : IntegralTorus.{u}) : Type u :=
  (T.Cochar →ₗ[ℤ] ℝ) ⧸ LinearMap.range T.periodMap

/-- Additive commutative group structure on `T.realPoints`. -/
instance instAddCommGroupRealPoints (T : IntegralTorus.{u}) : AddCommGroup T.realPoints :=
  inferInstanceAs <| AddCommGroup ((T.Cochar →ₗ[ℤ] ℝ) ⧸ LinearMap.range T.periodMap)

/-- A semipolarization on an integral torus `T` is a `ℤ`-linear map `ξ : Λ' → Λ` making
`(y₁, y₂) ↦ [ξ(y₁), y₂]` symmetric and positive semidefinite. -/
structure SemiPolarization (T : IntegralTorus.{u}) where
  /-- Underlying `ℤ`-linear map `Λ' →ₗ[ℤ] Λ`. -/
  toLinearMap : T.Char →ₗ[ℤ] T.Cochar
  /-- Symmetry of the induced bilinear form on `Λ'`. -/
  symm : ∀ y₁ y₂, T.pairing (toLinearMap y₁) y₂ = T.pairing (toLinearMap y₂) y₁
  /-- Positive semidefiniteness of the induced quadratic form on `Λ'`. -/
  posSemidef : ∀ y, 0 ≤ T.pairing (toLinearMap y) y

namespace SemiPolarization

/-- A semipolarization is principal if its underlying lattice map `Λ' → Λ` is bijective. -/
@[expose] def IsPrincipal {T : IntegralTorus.{u}} (ξ : T.SemiPolarization) : Prop :=
  Function.Bijective ξ.toLinearMap

/-- Definitional unfolding of `SemiPolarization.IsPrincipal`. -/
theorem isPrincipal_def {T : IntegralTorus.{u}} (ξ : T.SemiPolarization) :
    ξ.IsPrincipal ↔ Function.Bijective ξ.toLinearMap := Iff.rfl

/-- `ℝ`-linear extension `(ℝ ⊗[ℤ] Λ') →ₗ[ℝ] (ℝ ⊗[ℤ] Λ)` of a semipolarization. -/
@[expose] noncomputable def realLinearMap {T : IntegralTorus.{u}} (ξ : T.SemiPolarization) :
    (ℝ ⊗[ℤ] T.Char) →ₗ[ℝ] (ℝ ⊗[ℤ] T.Cochar) := ξ.toLinearMap.baseChange ℝ

/-- Evaluation of `SemiPolarization.realLinearMap` on pure tensors. -/
@[simp, grind =] theorem realLinearMap_tmul {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (s : ℝ) (y : T.Char) : ξ.realLinearMap (s ⊗ₜ[ℤ] y) = s ⊗ₜ[ℤ] ξ.toLinearMap y :=
  LinearMap.baseChange_tmul ξ.toLinearMap s y

/-- Gram matrix `Q_{ij} = [ξ(b_i), b_j]` of a semipolarization with respect to a `ℤ`-basis `b` of
`T.Char`. -/
@[expose] noncomputable def gramMatrix {g : ℕ} {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (b : Module.Basis (Fin g) ℤ T.Char) : Matrix (Fin g) (Fin g) ℝ :=
  fun i j ↦ T.pairing (ξ.toLinearMap (b i)) (b j)

/-- Definitional unfolding of `SemiPolarization.gramMatrix`. -/
theorem gramMatrix_def {g : ℕ} {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (b : Module.Basis (Fin g) ℤ T.Char) (i j : Fin g) :
    ξ.gramMatrix b i j = T.pairing (ξ.toLinearMap (b i)) (b j) := rfl

/-- Symmetry of `ξ.gramMatrix b`. -/
theorem gramMatrix_symm {g : ℕ} {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (b : Module.Basis (Fin g) ℤ T.Char) (i j : Fin g) :
    ξ.gramMatrix b i j = ξ.gramMatrix b j i := ξ.symm (b i) (b j)

/-- The Gram matrix of a semipolarization in any `ℤ`-basis is positive semidefinite. -/
theorem gramMatrix_posSemidef {g : ℕ} {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (b : Module.Basis (Fin g) ℤ T.Char) : (ξ.gramMatrix b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simpa [Matrix.conjTranspose_apply] using ξ.gramMatrix_symm b j i) fun x ↦ ?_
  have hint : ∀ v : Fin g → ℤ,
      0 ≤ (fun i ↦ (v i : ℝ)) ⬝ᵥ (ξ.gramMatrix b) *ᵥ (fun i ↦ (v i : ℝ)) := fun v ↦ by
    have heval : T.pairing (ξ.toLinearMap (∑ i : Fin g, v i • b i)) (∑ i : Fin g, v i • b i) =
        (fun i ↦ (v i : ℝ)) ⬝ᵥ (ξ.gramMatrix b) *ᵥ (fun i ↦ (v i : ℝ)) := by
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul,
        dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change (v j : ℝ) * ((v i : ℝ) * ξ.gramMatrix b i j) =
          (v i : ℝ) * (ξ.gramMatrix b i j * (v j : ℝ)); ring
    exact heval ▸ ξ.posSemidef _
  have hrat : ∀ q : Fin g → ℚ,
      0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ (ξ.gramMatrix b) *ᵥ (fun i ↦ (q i : ℝ)) := fun q ↦ by
    have hc := clear_rat_denominators_real q
    have hscale : (fun i ↦ (((q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den) : ℤ) : ℝ)) ⬝ᵥ
          (ξ.gramMatrix b) *ᵥ
          (fun i ↦ (((q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den) : ℤ) : ℝ)) =
        ((∏ j : Fin g, (q j).den : ℕ) : ℝ) ^ 2 *
          ((fun i ↦ (q i : ℝ)) ⬝ᵥ (ξ.gramMatrix b) *ᵥ (fun i ↦ (q i : ℝ))) := by
      simp only [dotProduct, mulVec, hc.2, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn := hint fun i ↦ (q i).num * ↑(∏ j ∈ Finset.univ.erase i, (q j).den)
    rw [hscale] at hnn; exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos (Nat.cast_pos.mpr hc.1))
  have hsub : closure (Set.range fun (q : Fin g → ℚ) (i : Fin g) ↦ (q i : ℝ)) ⊆
      {z : Fin g → ℝ | 0 ≤ z ⬝ᵥ (ξ.gramMatrix b) *ᵥ z} :=
    closure_minimal (by rintro _ ⟨q, rfl⟩; exact hrat q) (isClosed_le continuous_const
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
  exact hsub ((DenseRange.piMap fun _ ↦ Rat.denseRange_cast) x)

private lemma realPairing_eq_dotProduct_gramMatrix {g : ℕ} {T : IntegralTorus.{u}}
    (ξ : T.SemiPolarization) (b : Module.Basis (Fin g) ℤ T.Char) (y : ℝ ⊗[ℤ] T.Char) :
    T.realPairing (ξ.realLinearMap y) y = star ((b.baseChange ℝ).repr y : Fin g → ℝ) ⬝ᵥ
      (ξ.gramMatrix b) *ᵥ ((b.baseChange ℝ).repr y : Fin g → ℝ) := by
  conv_lhs => rw [← (b.baseChange ℝ).sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.baseChange_apply, realLinearMap_tmul, realPairing_tmul, one_mul, star_trivial,
    dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change ((b.baseChange ℝ).repr y j : ℝ) *
        (((b.baseChange ℝ).repr y i : ℝ) * ξ.gramMatrix b i j) =
      ((b.baseChange ℝ).repr y i : ℝ) * (ξ.gramMatrix b i j * ((b.baseChange ℝ).repr y j : ℝ))
    ring

/-- Symmetry of the `ℝ`-bilinear form `(y₁, y₂) ↦ T.realPairing (ξ.realLinearMap y₁) y₂`. -/
theorem realPairing_symm {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (y₁ y₂ : ℝ ⊗[ℤ] T.Char) :
    T.realPairing (ξ.realLinearMap y₁) y₂ = T.realPairing (ξ.realLinearMap y₂) y₁ := by
  induction y₁ using TensorProduct.inductionOn with
  | tmul _ _ => induction y₂ using TensorProduct.inductionOn with
    | tmul _ _ => simp only [realLinearMap_tmul, realPairing_tmul, ξ.symm]; ring
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Positive semidefiniteness of `y ↦ T.realPairing (ξ.realLinearMap y) y` on `ℝ ⊗[ℤ] T.Char`. -/
theorem realPairing_posSemidef {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (y : ℝ ⊗[ℤ] T.Char) : 0 ≤ T.realPairing (ξ.realLinearMap y) y := by
  let b := Module.finBasis ℤ T.Char; rw [realPairing_eq_dotProduct_gramMatrix ξ b y]
  exact (ξ.gramMatrix_posSemidef b).dotProduct_mulVec_nonneg _

/-- A semipolarization is positive definite if its `ℝ`-linear extension satisfies
`[ξ_ℝ(y), y] > 0` for all nonzero `y : ℝ ⊗[ℤ] Λ'`. -/
@[expose] def IsPosDef {T : IntegralTorus.{u}} (ξ : T.SemiPolarization) : Prop :=
  ∀ y : ℝ ⊗[ℤ] T.Char, y ≠ 0 → 0 < T.realPairing (ξ.realLinearMap y) y

/-- Definitional unfolding of `SemiPolarization.IsPosDef`. -/
theorem isPosDef_def {T : IntegralTorus.{u}} (ξ : T.SemiPolarization) :
    ξ.IsPosDef ↔ ∀ y : ℝ ⊗[ℤ] T.Char, y ≠ 0 → 0 < T.realPairing (ξ.realLinearMap y) y := Iff.rfl

/-- `ξ.IsPosDef` holds iff its Gram matrix in any `ℤ`-basis of `T.Char` is positive definite. -/
theorem isPosDef_iff_gramMatrix_posDef {g : ℕ} {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (b : Module.Basis (Fin g) ℤ T.Char) : ξ.IsPosDef ↔ (ξ.gramMatrix b).PosDef := by
  let B := b.baseChange ℝ
  refine ⟨fun hξ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; simpa [Matrix.conjTranspose_apply] using ξ.gramMatrix_symm b j i) fun x hx ↦ ?_,
    fun hQ y hy ↦ (realPairing_eq_dotProduct_gramMatrix ξ b y).symm ▸ hQ.dotProduct_mulVec_pos
      fun h0 ↦ hy (B.repr.injective (Finsupp.ext fun i ↦ congrFun h0 i))⟩
  let y := ∑ i, x i • B i
  have hy : y ≠ 0 := fun h0 ↦ hx <| by
    have h' := congrArg (fun z ↦ (B.repr z : Fin g → ℝ)) h0
    rwa [basis_baseChange_repr_sum, map_zero] at h'
  have hpos := hξ y hy
  rw [realPairing_eq_dotProduct_gramMatrix ξ b y, basis_baseChange_repr_sum] at hpos
  simpa using hpos

/-- A positive definite semipolarization is strictly positive on nonzero lattice characters. -/
theorem isPosDef_apply_of_ne_zero {T : IntegralTorus.{u}} {ξ : T.SemiPolarization}
    (hξ : ξ.IsPosDef) {y : T.Char} (hy : y ≠ 0) : 0 < T.pairing (ξ.toLinearMap y) y := by
  simpa using hξ ((1 : ℝ) ⊗ₜ[ℤ] y) (mt (tmul_one_eq_zero_iff y).mp hy)

/-- A positive definite semipolarization is injective on `T.Char`. -/
theorem injective_of_isPosDef {T : IntegralTorus.{u}} {ξ : T.SemiPolarization} (hξ : ξ.IsPosDef) :
    Function.Injective ξ.toLinearMap := (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
  by_contra hy0; have hpos := isPosDef_apply_of_ne_zero hξ hy0
  rw [hy, map_zero, LinearMap.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- The `ℝ`-linear extension of a positive definite semipolarization is injective. -/
theorem injective_realLinearMap_of_isPosDef {T : IntegralTorus.{u}} {ξ : T.SemiPolarization}
    (hξ : ξ.IsPosDef) : Function.Injective ξ.realLinearMap := (injective_iff_map_eq_zero _).mpr
  fun y hy ↦ by
    by_contra hy0; have hpos := hξ y hy0
    rw [hy, map_zero, LinearMap.zero_apply] at hpos; exact lt_irrefl 0 hpos

end SemiPolarization

/-- Homomorphism of integral tori `T₁ → T₂` given by adjoint maps `f^# : Λ₂ → Λ₁` and
`f_# : Λ₁' → Λ₂'` compatible with the period pairings. -/
structure Hom (T₁ T₂ : IntegralTorus.{u}) where
  /-- Contravariant map on cocharacters `f^# : Λ₂ →ₗ[ℤ] Λ₁`. -/
  cocharMap : T₂.Cochar →ₗ[ℤ] T₁.Cochar
  /-- Covariant map on characters `f_# : Λ₁' →ₗ[ℤ] Λ₂'`. -/
  charMap : T₁.Char →ₗ[ℤ] T₂.Char
  /-- Adjointness with respect to the period pairings. -/
  pairing_comm : ∀ x₂ y₁, T₁.pairing (cocharMap x₂) y₁ = T₂.pairing x₂ (charMap y₁)

namespace Hom

/-- Identity homomorphism of an integral torus. -/
@[expose] def id (T : IntegralTorus.{u}) : Hom T T := ⟨LinearMap.id, LinearMap.id, fun _ _ ↦ rfl⟩

/-- Composition of homomorphisms of integral tori. -/
@[expose] def comp {T₁ T₂ T₃ : IntegralTorus.{u}} (g : Hom T₂ T₃) (f : Hom T₁ T₂) : Hom T₁ T₃ :=
  ⟨f.cocharMap.comp g.cocharMap, g.charMap.comp f.charMap, fun _ _ ↦ by
    simp only [LinearMap.comp_apply]; rw [f.pairing_comm, g.pairing_comm]⟩

/-- A homomorphism of integral tori is an isomorphism iff both lattice maps are bijective. -/
@[expose] def IsIso {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂) : Prop :=
  Function.Bijective f.cocharMap ∧ Function.Bijective f.charMap

/-- Definitional unfolding of `IntegralTorus.Hom.IsIso`. -/
theorem isIso_def {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂) :
    f.IsIso ↔ Function.Bijective f.cocharMap ∧ Function.Bijective f.charMap := Iff.rfl

/-- Pullback of a semipolarization `ξ₂` along `f : T₁ → T₂`, defined by `f^# ∘ ξ₂ ∘ f_#`. -/
@[expose] def pullbackSemiPolarization {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂)
    (ξ₂ : T₂.SemiPolarization) : T₁.SemiPolarization where
  toLinearMap := (f.cocharMap.comp ξ₂.toLinearMap).comp f.charMap
  symm _ _ := by simp only [LinearMap.comp_apply]; rw [f.pairing_comm, f.pairing_comm, ξ₂.symm]
  posSemidef y := by simp only [LinearMap.comp_apply]; rw [f.pairing_comm]; exact ξ₂.posSemidef _

private lemma realPairing_comm {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂)
    (x₂ : ℝ ⊗[ℤ] T₂.Cochar) (y₁ : ℝ ⊗[ℤ] T₁.Char) :
    T₁.realPairing (f.cocharMap.baseChange ℝ x₂) y₁ =
      T₂.realPairing x₂ (f.charMap.baseChange ℝ y₁) := by
  induction x₂ using TensorProduct.inductionOn with
  | tmul _ _ => induction y₁ using TensorProduct.inductionOn with
    | tmul _ _ => simp [f.pairing_comm] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private lemma pullbackSemiPolarization_realLinearMap {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂)
    (ξ₂ : T₂.SemiPolarization) (y : ℝ ⊗[ℤ] T₁.Char) :
    (f.pullbackSemiPolarization ξ₂).realLinearMap y =
      f.cocharMap.baseChange ℝ (ξ₂.realLinearMap (f.charMap.baseChange ℝ y)) := by
  induction y using TensorProduct.inductionOn with
  | tmul _ _ => simp [pullbackSemiPolarization, SemiPolarization.realLinearMap]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Pullback along a homomorphism with injective `charMap` preserves positive definiteness. -/
theorem isPosDef_pullbackSemiPolarization {T₁ T₂ : IntegralTorus.{u}} (f : Hom T₁ T₂)
    {ξ₂ : T₂.SemiPolarization} (hξ : ξ₂.IsPosDef) (hinj : Function.Injective f.charMap) :
    (f.pullbackSemiPolarization ξ₂).IsPosDef := fun y hy ↦ by
  rw [f.pullbackSemiPolarization_realLinearMap, f.realPairing_comm]
  have hinjℝ : Function.Injective (f.charMap.baseChange ℝ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap f.charMap hinj
  exact hξ (f.charMap.baseChange ℝ y) fun h0 ↦
    hy (hinjℝ (h0.trans (map_zero (f.charMap.baseChange ℝ)).symm))

end Hom

/-- Direct sum of an integral torus `T` with a rank-`k` zero-pairing integral torus. -/
@[expose] def directSumZero (T : IntegralTorus.{u}) (k : ℕ) : IntegralTorus.{u} where
  Cochar := T.Cochar × ULift.{u} (Fin k → ℤ); Char := T.Char × ULift.{u} (Fin k → ℤ)
  rank_eq := by rw [Module.finrank_prod, Module.finrank_prod, T.rank_eq]
  pairing := ⟨⟨fun x ↦ ⟨⟨fun y ↦ T.pairing x.1 y.1,
    fun y₁ y₂ ↦ map_add (T.pairing x.1) y₁.1 y₂.1⟩,
    fun r y ↦ map_smul (T.pairing x.1) r y.1⟩,
    fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩,
    fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩

/-- Evaluation of the pairing on `T.directSumZero k`. -/
@[simp, grind =] theorem directSumZero_pairing (T : IntegralTorus.{u}) (k : ℕ)
    (x : (T.directSumZero k).Cochar) (y : (T.directSumZero k).Char) :
    (T.directSumZero k).pairing x y = T.pairing x.1 y.1 := rfl

/-- The dimension of `T.directSumZero k` is `T.dim + k`. -/
theorem dim_directSumZero (T : IntegralTorus.{u}) (k : ℕ) :
    (T.directSumZero k).dim = T.dim + k := by
  change Module.finrank ℤ (T.Cochar × ULift.{u} (Fin k → ℤ)) = Module.finrank ℤ T.Cochar + k
  rw [Module.finrank_prod, finrank_ulift, Module.finrank_pi, Fintype.card_fin]

/-- Extend a semipolarization `ξ` on `T` by the identity on the added rank-`k` summand. -/
@[expose] def SemiPolarization.directSumZero {T : IntegralTorus.{u}} (ξ : T.SemiPolarization)
    (k : ℕ) : (T.directSumZero k).SemiPolarization := ⟨LinearMap.prodMap ξ.toLinearMap LinearMap.id,
  fun y₁ y₂ ↦ ξ.symm y₁.1 y₂.1, fun y ↦ ξ.posSemidef y.1⟩

/-- Extending a principal semipolarization by the identity on a zero summand stays principal. -/
theorem SemiPolarization.isPrincipal_directSumZero {T : IntegralTorus.{u}} {ξ : T.SemiPolarization}
    (hξ : ξ.IsPrincipal) (k : ℕ) : (ξ.directSumZero k).IsPrincipal :=
  ⟨fun _ _ h ↦ Prod.ext
    (hξ.1 (congrArg (Prod.fst : T.Cochar × ULift.{u} (Fin k → ℤ) → T.Cochar) h))
    (congrArg (Prod.snd : T.Cochar × ULift.{u} (Fin k → ℤ) → ULift.{u} (Fin k → ℤ)) h),
   fun x ↦ let ⟨y₁, hy₁⟩ := hξ.2 x.1; ⟨(y₁, x.2), Prod.ext hy₁ rfl⟩⟩

end IntegralTorus

/-- A principally polarised tropical abelian variety (PPTAV): a nondegenerate integral torus with
a principal positive definite polarization. -/
structure PPTAV where
  /-- Underlying integral torus. -/
  torus : IntegralTorus.{u}
  /-- Nondegeneracy of the period pairing. -/
  nondegenerate : torus.IsNondegenerate
  /-- Principal positive definite polarization. -/
  polarization : torus.SemiPolarization
  /-- Positive definiteness of the polarization. -/
  posDef : polarization.IsPosDef
  /-- Principality of the polarization. -/
  principal : polarization.IsPrincipal

/-- An extended principally polarised tropical abelian variety (extended PPTAV): an integral torus
equipped with a principal semipolarization (allowing degenerate directions). -/
structure ExtendedPPTAV where
  /-- Underlying integral torus. -/
  torus : IntegralTorus.{u}
  /-- Principal semipolarization. -/
  polarization : torus.SemiPolarization
  /-- Principality of the semipolarization. -/
  principal : polarization.IsPrincipal

/-- Forget positive definiteness and nondegeneracy to view a `PPTAV` as an `ExtendedPPTAV`. -/
@[expose] def PPTAV.toExtended (A : PPTAV.{u}) : ExtendedPPTAV.{u} :=
  ⟨A.torus, A.polarization, A.principal⟩

/-- Direct sum of an `ExtendedPPTAV` with a rank-`k` totally degenerate summand. -/
@[expose] def ExtendedPPTAV.directSumZero (A : ExtendedPPTAV.{u}) (k : ℕ) : ExtendedPPTAV.{u} :=
  ⟨A.torus.directSumZero k, A.polarization.directSumZero k,
    A.polarization.isPrincipal_directSumZero A.principal k⟩

/-- Isomorphism of extended PPTAVs preserving the principal semipolarization. -/
structure ExtendedPPTAV.Iso (A₁ A₂ : ExtendedPPTAV.{u}) where
  /-- Underlying integral torus homomorphism. -/
  hom : A₁.torus.Hom A₂.torus
  /-- Bijectivity on cocharacters and characters. -/
  isIso : hom.IsIso
  /-- Compatibility with the principal semipolarizations. -/
  polarization_comm : ∀ y,
    hom.cocharMap (A₂.polarization.toLinearMap (hom.charMap y)) = A₁.polarization.toLinearMap y

end IntegralTorus

/-! ### 2. Rational-Nullspace PSD Cone `Ω_g^rt` -/

section RationalNullspace

/-- A real `g × g` matrix has rational nullspace if `ker (Q *ᵥ ·)` is the `ℝ`-span of a set of
integer vectors in `ℤ^g`. -/
@[expose] def HasRationalNullspace {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  ∃ S : Set (Fin g → ℤ),
    Submodule.span ℝ ((fun (v : Fin g → ℤ) (i : Fin g) ↦ (v i : ℝ)) '' S) =
      LinearMap.ker Q.mulVecLin

/-- Definitional unfolding of `HasRationalNullspace`. -/
theorem hasRationalNullspace_def {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ) :
    HasRationalNullspace Q ↔ ∃ S : Set (Fin g → ℤ),
      Submodule.span ℝ ((fun (v : Fin g → ℤ) (i : Fin g) ↦ (v i : ℝ)) '' S) =
        LinearMap.ker Q.mulVecLin := Iff.rfl

/-- Every positive definite real matrix has rational (trivial) nullspace. -/
theorem hasRationalNullspace_of_posDef {g : ℕ} {Q : Matrix (Fin g) (Fin g) ℝ} (hQ : Q.PosDef) :
    HasRationalNullspace Q := by
  refine ⟨∅, ?_⟩; simp only [Set.image_empty, Submodule.span_empty]; symm
  rw [Submodule.eq_bot_iff]
  exact fun v hv ↦ hQ.mulVec_injective (by simpa [LinearMap.mem_ker] using hv)

private lemma dotProduct_intMatrix_diag {ι : Type*} [Fintype ι] {g : ℕ}
    (M : Matrix ι (Fin g) ℤ) (ℓ : ι → ℝ) (x : Fin g → ℝ) :
    star x ⬝ᵥ (Matrix.of fun i j : Fin g ↦ ∑ e : ι, (M e i : ℝ) * (M e j : ℝ) * ℓ e) *ᵥ x =
      ∑ e : ι, ℓ e * (∑ i : Fin g, (M e i : ℝ) * x i) ^ 2 := by
  have h1 : star x ⬝ᵥ
      (Matrix.of fun i j : Fin g ↦ ∑ e : ι, (M e i : ℝ) * (M e j : ℝ) * ℓ e) *ᵥ x =
      ∑ i : Fin g, ∑ e : ι, ∑ j : Fin g, x i * ((M e i : ℝ) * (M e j : ℝ) * ℓ e * x j) := by
    simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any integer matrix `M : Matrix ι (Fin g) ℤ` and nonnegative weights `ℓ : ι → ℝ`, the
weighted Gram matrix `Q i j = ∑ e, M e i * M e j * ℓ e` is positive semidefinite. -/
theorem posSemidef_intMatrix_diag {ι : Type*} [Fintype ι] {g : ℕ}
    (M : Matrix ι (Fin g) ℤ) {ℓ : ι → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) :
    (Matrix.of fun i j : Fin g ↦ ∑ e : ι, (M e i : ℝ) * (M e j : ℝ) * ℓ e).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring) fun x ↦ by
      rw [dotProduct_intMatrix_diag]
      exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hℓ e) (sq_nonneg _)

private lemma linearIndependent_ratCast_real {n ι : Type*} [Finite n]
    {v : ι → (n → ℚ)} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun k i ↦ ((v k i : ℚ) : ℝ)) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hs : LinearIndepOn ℚ id (Set.range v) := (linearIndepOn_id_range_iff hv.injective).mpr hv
  let B := Module.Basis.extend hs
  have _ : Finite (hs.extend (Set.subset_univ _)) := Module.Finite.finite_basis B
  let _ : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let e : n ≃ hs.extend (Set.subset_univ _) := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans (Module.finrank_pi ℚ)).symm
  let B' := B.reindex e.symm; let Pℚ := (Pi.basisFun ℚ n).toMatrix B'
  let Pℝ : Matrix n n ℝ := Pℚ.map (Rat.castHom ℝ)
  have hPℝdet : Pℝ.det ≠ 0 := by
    let _ : Invertible Pℚ := Module.Basis.invertibleToMatrix (Pi.basisFun ℚ n) B'
    rw [show Pℝ = (Rat.castHom ℝ).mapMatrix Pℚ from rfl, ← RingHom.map_det]
    exact (map_ne_zero (Rat.castHom ℝ)).mpr
      (((Matrix.isUnit_iff_isUnit_det Pℚ).mp (isUnit_of_invertible Pℚ)).ne_zero)
  have hB'li : LinearIndependent ℝ (fun j i ↦ ((B' j i : ℚ) : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmul : Pℝ *ᵥ c = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct]; have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp [Pℝ, Pℚ, Module.Basis.toMatrix_apply, Pi.basisFun_repr, mul_comm]).trans hci
    exact fun j ↦ congrFun ((Matrix.mulVec_injective_of_det_ne_zero hPℝdet)
      (hmul.trans (Matrix.mulVec_zero Pℝ).symm)) j
  let emb : ι → n := fun k ↦ e.symm ⟨v k, hs.subset_extend (Set.subset_univ _) ⟨k, rfl⟩⟩
  rw [show (fun k i ↦ ((v k i : ℚ) : ℝ)) = (fun j i ↦ ((B' j i : ℚ) : ℝ)) ∘ emb by
    ext; simp [B', emb, B]]
  exact hB'li.comp emb fun _ _ hk ↦ hv.injective (congrArg Subtype.val (e.symm.injective hk))

private lemma hasRationalNullspace_of_ratMatrix {ι : Type*} [Finite ι] {g : ℕ}
    (M : Matrix ι (Fin g) ℚ) : ∃ S : Set (Fin g → ℤ),
      Submodule.span ℝ ((fun (v : Fin g → ℤ) (i : Fin g) ↦ (v i : ℝ)) '' S) =
        LinearMap.ker (M.map (Rat.castHom ℝ)).mulVecLin := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let Mℝ := M.map (Rat.castHom ℝ); let Kℚ := LinearMap.ker M.mulVecLin
  let Rℚ := LinearMap.range M.mulVecLin; let Kℝ := LinearMap.ker Mℝ.mulVecLin
  let Rℝ := LinearMap.range Mℝ.mulVecLin; let bK := Module.finBasis ℚ Kℚ
  let bR := Module.finBasis ℚ Rℚ
  let denom (k : Fin (Module.finrank ℚ Kℚ)) : ℕ := ∏ i : Fin g, ((bK k).1 i).den
  let w (k : Fin (Module.finrank ℚ Kℚ)) (i : Fin g) : ℤ :=
    ((bK k).1 i).num * ↑(∏ j ∈ Finset.univ.erase i, ((bK k).1 j).den)
  have hw_real : ∀ k i, ((w k i : ℤ) : ℝ) = (denom k : ℝ) * (((bK k).1 i : ℚ) : ℝ) :=
    fun k i ↦ (clear_rat_denominators_real (bK k).1).2 i
  let W := Submodule.span ℝ ((fun (v : Fin g → ℤ) (i : Fin g) ↦ (v i : ℝ)) '' Set.range w)
  have hle : W ≤ Kℝ := by
    rw [Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change Mℝ *ᵥ (fun i ↦ (w k i : ℝ)) = 0; ext e
    have hke : ∑ i : Fin g, M e i * (bK k).1 i = 0 := congrFun (bK k).2 e
    change ∑ i : Fin g, ((M e i : ℚ) : ℝ) * (w k i : ℝ) = 0
    calc ∑ i : Fin g, ((M e i : ℚ) : ℝ) * (w k i : ℝ)
        = (denom k : ℝ) * ∑ i : Fin g, ((M e i : ℚ) : ℝ) * (((bK k).1 i : ℚ) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_real]; ring
      _ = (denom k : ℝ) * (((∑ i : Fin g, M e i * (bK k).1 i : ℚ) : ℝ)) := by
          congr 1; simp [Rat.cast_sum, Rat.cast_mul]
      _ = 0 := by rw [hke, Rat.cast_zero, mul_zero]
  have hKli_r : LinearIndependent ℝ (fun k i ↦ (((bK k).1 i : ℚ) : ℝ)) :=
    linearIndependent_ratCast_real (bK.linearIndependent.map' Kℚ.subtype (Submodule.ker_subtype Kℚ))
  have hw_li : LinearIndependent ℝ (fun k i ↦ (w k i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : ∑ k, (c k * (denom k : ℝ)) • (fun i ↦ (((bK k).1 i : ℚ) : ℝ)) = 0 :=
      funext fun i ↦ by
        have hci := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci ⊢
        exact (Finset.sum_congr rfl fun k _ ↦ by rw [hw_real]; ring).trans hci
    exact fun k ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hKli_r _ hc' k)).resolve_right
      (Nat.cast_ne_zero.mpr (clear_rat_denominators_real (bK k).1).1.ne')
  have hfinW : Module.finrank ℚ Kℚ ≤ Module.finrank ℝ W := by
    rw [← Fintype.card_fin (Module.finrank ℚ Kℚ), ← finrank_span_eq_card hw_li]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨w k, ⟨k, rfl⟩, rfl⟩))
  have hRli_r : LinearIndependent ℝ (fun k e ↦ (((bR k).1 e : ℚ) : ℝ)) :=
    linearIndependent_ratCast_real (bR.linearIndependent.map' Rℚ.subtype (Submodule.ker_subtype Rℚ))
  have hfinR : Module.finrank ℚ Rℚ ≤ Module.finrank ℝ Rℝ := by
    rw [← Fintype.card_fin (Module.finrank ℚ Rℚ), ← finrank_span_eq_card hRli_r]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩; obtain ⟨u, hu⟩ := (bR k).2
    refine ⟨fun i ↦ ((u i : ℚ) : ℝ), funext fun e ↦ ?_⟩
    have hue : ∑ i : Fin g, M e i * u i = (bR k).1 e := congrFun hu e
    change ∑ i : Fin g, ((M e i : ℚ) : ℝ) * ((u i : ℚ) : ℝ) = (((bR k).1 e : ℚ) : ℝ)
    rw [← hue, Rat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Rat.cast_mul _ _).symm
  have hrnQ : Module.finrank ℚ Rℚ + Module.finrank ℚ Kℚ = g := by
    simpa [Rℚ, Kℚ, Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrnR : Module.finrank ℝ Rℝ + Module.finrank ℝ Kℝ = g := by
    simpa [Rℝ, Kℝ, Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker Mℝ.mulVecLin
  have hfinEq : Module.finrank ℝ W = Module.finrank ℝ Kℝ :=
    le_antisymm (Submodule.finrank_mono hle) (by omega)
  exact ⟨Set.range w, Submodule.eq_of_le_of_finrank_eq hle hfinEq⟩

/-- For any integer matrix `M : Matrix ι (Fin g) ℤ` and nonnegative weights `ℓ : ι → ℝ`, the
weighted Gram matrix `Q i j = ∑ e, M e i * M e j * ℓ e` has rational nullspace. -/
theorem hasRationalNullspace_intMatrix_diag {ι : Type*} [Fintype ι] {g : ℕ}
    (M : Matrix ι (Fin g) ℤ) {ℓ : ι → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) : HasRationalNullspace
      (Matrix.of fun i j : Fin g ↦ ∑ e : ι, (M e i : ℝ) * (M e j : ℝ) * ℓ e) := by
  classical
  let Q := Matrix.of fun i j : Fin g ↦ ∑ e : ι, (M e i : ℝ) * (M e j : ℝ) * ℓ e
  let Mℚ : Matrix {e : ι // 0 < ℓ e} (Fin g) ℚ := fun e i ↦ (M e.1 i : ℚ)
  have hker : LinearMap.ker Q.mulVecLin = LinearMap.ker (Mℚ.map (Rat.castHom ℝ)).mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [← (posSemidef_intMatrix_diag M hℓ).dotProduct_mulVec_zero_iff, dotProduct_intMatrix_diag,
      Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ mul_nonneg (hℓ e) (sq_nonneg _))]
    refine ⟨fun h ↦ funext fun ⟨e, he⟩ ↦ ?_, fun h e _ ↦ ?_⟩
    · have hlin :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (h e (Finset.mem_univ e))).resolve_left he.ne')
      change ∑ i : Fin g, ((M e i : ℚ) : ℝ) * x i = 0; simpa using hlin
    · rcases eq_or_lt_of_le (hℓ e) with h0 | hpos
      · rw [← h0, zero_mul]
      · have he0' : ((Mℚ.map (Rat.castHom ℝ)) *ᵥ x) ⟨e, hpos⟩ = 0 := congrFun h ⟨e, hpos⟩
        have he0 : ∑ i : Fin g, (M e i : ℝ) * x i = 0 := by
          change ∑ i : Fin g, ((M e i : ℚ) : ℝ) * x i = 0 at he0'; simpa using he0'
        rw [he0, sq, zero_mul, mul_zero]
  rw [HasRationalNullspace, hker]; exact hasRationalNullspace_of_ratMatrix Mℚ

/-- Direct sum of a `g × g` matrix `Q` with a `k × k` zero block, indexed by `Fin (g + k)`. -/
@[expose] def blockDiagZero {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ) (k : ℕ) :
    Matrix (Fin (g + k)) (Fin (g + k)) ℝ :=
  (Matrix.fromBlocks Q (0 : Matrix (Fin g) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin g) ℝ)
    (0 : Matrix (Fin k) (Fin k) ℝ)).reindex finSumFinEquiv finSumFinEquiv

/-- Evaluation of `blockDiagZero` on the upper-left `Fin g` block. -/
@[simp, grind =] theorem blockDiagZero_castAdd {g k : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ)
    (i j : Fin g) : blockDiagZero Q k (Fin.castAdd k i) (Fin.castAdd k j) = Q i j := by
  simp [blockDiagZero, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd]

/-- Evaluation of `blockDiagZero` when the row is in the zero block. -/
@[simp, grind =] theorem blockDiagZero_natAdd_left {g k : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ)
    (i : Fin k) (j : Fin (g + k)) : blockDiagZero Q k (Fin.natAdd g i) j = 0 := by
  simp only [blockDiagZero, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd]; rcases finSumFinEquiv.symm j with _ | _ <;> simp

/-- Evaluation of `blockDiagZero` when the column is in the zero block. -/
@[simp, grind =] theorem blockDiagZero_natAdd_right {g k : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ)
    (i : Fin (g + k)) (j : Fin k) : blockDiagZero Q k i (Fin.natAdd g j) = 0 := by
  simp only [blockDiagZero, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd]; rcases finSumFinEquiv.symm i with _ | _ <;> simp

/-- Direct sum of a positive semidefinite matrix with a zero block is positive semidefinite. -/
theorem posSemidef_blockDiagZero {g k : ℕ} {Q : Matrix (Fin g) (Fin g) ℝ} (hQ : Q.PosSemidef) :
    (blockDiagZero Q k).PosSemidef := by
  rw [blockDiagZero, Matrix.reindex_apply, Matrix.posSemidef_submatrix_equiv]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext (i | i) (j | j)
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian.eq i) j
    all_goals simp [Matrix.conjTranspose_apply]
  · rw [show star x ⬝ᵥ Matrix.fromBlocks Q 0 0 0 *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ Q *ᵥ (x ∘ Sum.inl) by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]]
    exact hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma castAdd_ne_natAdd {g k : ℕ} (i : Fin g) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd g j := fun h ↦ by
  have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

/-- Direct sum of a rational-nullspace matrix with a zero block has rational nullspace. -/
theorem hasRationalNullspace_blockDiagZero {g k : ℕ} {Q : Matrix (Fin g) (Fin g) ℝ}
    (hQ : HasRationalNullspace Q) : HasRationalNullspace (blockDiagZero Q k) := by
  classical
  obtain ⟨S, hS⟩ := hQ
  let emb : (Fin g → ℤ) → (Fin (g + k) → ℤ) := fun v ↦ Fin.append v (0 : Fin k → ℤ)
  let eBasis : Fin k → (Fin (g + k) → ℤ) := fun j ↦ Pi.single (Fin.natAdd g j) 1
  refine ⟨emb '' S ∪ Set.range eBasis, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨w, (⟨v, hv, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · change blockDiagZero Q k *ᵥ (fun i ↦ (emb v i : ℝ)) = 0
      have hvker : Q *ᵥ (fun i ↦ (v i : ℝ)) = 0 :=
        show (fun i ↦ (v i : ℝ)) ∈ LinearMap.ker Q.mulVecLin from
          hS ▸ Submodule.subset_span ⟨v, hv, rfl⟩
      ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp only [Pi.zero_apply, blockDiagZero_natAdd_right, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact Fin.addCases (fun i₁ ↦ by
        simpa [Matrix.mulVec, dotProduct, emb] using congrFun hvker i₁) (fun _ ↦ by simp) i
    · change blockDiagZero Q k *ᵥ (fun i ↦ (eBasis j i : ℝ)) = 0
      ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp only [Pi.zero_apply, blockDiagZero_natAdd_right, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact Finset.sum_eq_zero fun i₁ _ ↦ by
        simp [eBasis, Pi.single_eq_of_ne (castAdd_ne_natAdd i₁ j)]
  · intro x hx; have hx' : blockDiagZero Q k *ᵥ x = 0 := hx
    let x₁ : Fin g → ℝ := fun i ↦ x (Fin.castAdd k i)
    have hx₁ : x₁ ∈ LinearMap.ker Q.mulVecLin := by
      change Q *ᵥ x₁ = 0; ext i; have hi := congrFun hx' (Fin.castAdd k i)
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at hi
      simpa [Matrix.mulVec, dotProduct, x₁] using hi
    rw [← hS] at hx₁
    let ιL : (Fin g → ℝ) →ₗ[ℝ] (Fin (g + k) → ℝ) :=
      { toFun := fun u ↦ Fin.append u (0 : Fin k → ℝ)
        map_add' := fun _ _ ↦ funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
        map_smul' := fun _ _ ↦ funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
    have hsplit : x = ιL x₁ + ∑ j : Fin k, x (Fin.natAdd g j) • (fun i ↦ (eBasis j i : ℝ)) := by
      ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [Pi.add_apply, ιL, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, x₁,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          simp [eBasis, Pi.single_eq_of_ne (castAdd_ne_natAdd i₁ j)], add_zero]
      · simp only [Pi.add_apply, ιL, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right,
          Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₂ (fun j _ hji ↦ by
          simp [eBasis, Pi.single_eq_of_ne fun h ↦ hji (Fin.natAdd_injective k g h).symm])
          (fun h ↦ absurd (Finset.mem_univ i₂) h)]; simp [eBasis]
    rw [hsplit]; refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨eBasis j, Or.inr ⟨j, rfl⟩, rfl⟩))
    have hmap := Submodule.mem_map_of_mem (f := ιL) hx₁; rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap; rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨emb v, Or.inl ⟨v, hv, rfl⟩,
      funext fun i ↦ Fin.addCases (fun _ ↦ by simp [ιL, emb]) (fun _ ↦ by simp [ιL, emb]) i⟩

end RationalNullspace

/-! ### 3. `GL_g(ℤ)` Congruence Action and Moduli Spaces `A_g^trop`, `A_g^{trop,V}` -/

section ModuliSpaces

/-- Cast an element of `GL_g(ℤ)` to a real `g × g` matrix. -/
@[expose] def intGLToReal {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ) :
    Matrix (Fin g) (Fin g) ℝ := (U : Matrix (Fin g) (Fin g) ℤ).map Int.cast

/-- `intGLToReal` sends `1` to `1`. -/
@[simp, grind =] theorem intGLToReal_one {g : ℕ} :
    intGLToReal (1 : Matrix.GeneralLinearGroup (Fin g) ℤ) = 1 := by
  ext i j; simp only [intGLToReal, Matrix.map_apply, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply]; split_ifs <;> simp
/-- `intGLToReal` is multiplicative. -/
@[simp, grind =] theorem intGLToReal_mul {g : ℕ} (U V : Matrix.GeneralLinearGroup (Fin g) ℤ) :
    intGLToReal (U * V) = intGLToReal U * intGLToReal V := by
  ext i j; simp [intGLToReal, Matrix.mul_apply]
/-- `intGLToReal U` is a unit in `Matrix (Fin g) (Fin g) ℝ` with inverse `intGLToReal U⁻¹`. -/
theorem intGLToReal_isUnit {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ) :
    IsUnit (intGLToReal U) :=
  ⟨⟨intGLToReal U, intGLToReal U⁻¹, by rw [← intGLToReal_mul, mul_inv_cancel, intGLToReal_one],
    by rw [← intGLToReal_mul, inv_mul_cancel, intGLToReal_one]⟩, rfl⟩
/-- `|det (intGLToReal U)| = 1` for every `U ∈ GL_g(ℤ)`. -/
theorem abs_det_intGLToReal {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ) :
    |(intGLToReal U).det| = 1 := by
  have hdet : (intGLToReal U).det = (((U : Matrix (Fin g) (Fin g) ℤ).det : ℤ) : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (U : Matrix (Fin g) (Fin g) ℤ)).det = _
    rw [← RingHom.map_det]; rfl
  rw [hdet]
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit) with h1 | h1 <;> simp [h1]
/-- Left congruence action `(U, Q) ↦ U Q Uᵀ` of `GL_g(ℤ)` on `Matrix (Fin g) (Fin g) ℝ`. -/
@[expose] def glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    (Q : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  intGLToReal U * Q * (intGLToReal U)ᵀ
/-- Definitional unfolding of `glCongruence`. -/
theorem glCongruence_def {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    (Q : Matrix (Fin g) (Fin g) ℝ) : glCongruence U Q = intGLToReal U * Q * (intGLToReal U)ᵀ := rfl
/-- `glCongruence 1 Q = Q`. -/
@[simp, grind =] theorem glCongruence_one {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℝ) :
    glCongruence (1 : Matrix.GeneralLinearGroup (Fin g) ℤ) Q = Q := by simp [glCongruence]
/-- Associativity of `glCongruence`: `(U * V)` acts as `U` after `V`. -/
@[simp, grind =] theorem glCongruence_mul {g : ℕ}
    (U V : Matrix.GeneralLinearGroup (Fin g) ℤ) (Q : Matrix (Fin g) (Fin g) ℝ) :
    glCongruence (U * V) Q = glCongruence U (glCongruence V Q) := by
  simp only [glCongruence, intGLToReal_mul, Matrix.transpose_mul, Matrix.mul_assoc]
/-- `glCongruence` preserves the determinant of a real `g × g` matrix. -/
theorem det_glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    (Q : Matrix (Fin g) (Fin g) ℝ) : (glCongruence U Q).det = Q.det := by
  rw [glCongruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hsq : (intGLToReal U).det * (intGLToReal U).det = 1 := by
    rw [← sq, ← sq_abs, abs_det_intGLToReal, one_pow]
  linear_combination Q.det * hsq
/-- `glCongruence` preserves positive semidefiniteness. -/
theorem posSemidef_glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    {Q : Matrix (Fin g) (Fin g) ℝ} (hQ : Q.PosSemidef) : (glCongruence U Q).PosSemidef := by
  simpa [glCongruence, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.mul_mul_conjTranspose_same (intGLToReal U)
/-- `glCongruence` preserves positive definiteness. -/
theorem posDef_glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    {Q : Matrix (Fin g) (Fin g) ℝ} (hQ : Q.PosDef) : (glCongruence U Q).PosDef := by
  simpa [glCongruence, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr (intGLToReal_isUnit U))

/-- `glCongruence` preserves `HasRationalNullspace`. -/
theorem hasRationalNullspace_glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    {Q : Matrix (Fin g) (Fin g) ℝ} (hQ : HasRationalNullspace Q) :
    HasRationalNullspace (glCongruence U Q) := by
  obtain ⟨S, hS⟩ := hQ
  let A : Matrix (Fin g) (Fin g) ℤ := (U⁻¹ : Matrix.GeneralLinearGroup (Fin g) ℤ)ᵀ
  let Aℝ : Matrix (Fin g) (Fin g) ℝ := (intGLToReal U⁻¹)ᵀ
  have hinv : intGLToReal U⁻¹ * intGLToReal U = 1 := by
    rw [← intGLToReal_mul, inv_mul_cancel, intGLToReal_one]
  have hA : (intGLToReal U)ᵀ * Aℝ = 1 := by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hA' : Aℝ * (intGLToReal U)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← intGLToReal_mul, mul_inv_cancel, intGLToReal_one,
      Matrix.transpose_one]
  have hcast : ∀ v : Fin g → ℤ, (fun i ↦ ((A *ᵥ v) i : ℝ)) = Aℝ *ᵥ (fun i ↦ (v i : ℝ)) :=
    fun v ↦ funext fun i ↦ by simp [A, Aℝ, intGLToReal, Matrix.mulVec, dotProduct]
  have hker : LinearMap.ker (glCongruence U Q).mulVecLin =
      Submodule.map Aℝ.mulVecLin (LinearMap.ker Q.mulVecLin) := by
    ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨(intGLToReal U)ᵀ *ᵥ x, ?_,
      by rw [Matrix.mulVec_mulVec, hA', Matrix.one_mulVec]⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have h1 : (intGLToReal U)ᵀ *ᵥ (Aℝ *ᵥ y) = y := by
        rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
      rw [← hyx, glCongruence, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        h1, hy, Matrix.mulVec_zero]⟩
    simpa [glCongruence, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv] using
      congrArg (intGLToReal U⁻¹ *ᵥ ·) hx
  refine ⟨(fun v ↦ A *ᵥ v) '' S, ?_⟩
  rw [hker, ← hS, Submodule.map_span]; congr 1; ext x; simp only [Set.mem_image,
    Matrix.mulVecLin_apply]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hx⟩ ↦ ⟨fun i ↦ (v i : ℝ), ⟨v, hv, rfl⟩, (hcast v).symm.trans hx⟩,
    fun ⟨_, ⟨v, hv, rfl⟩, hx⟩ ↦ ⟨A *ᵥ v, ⟨v, hv, rfl⟩, (hcast v).trans hx⟩⟩

/-- Continuity of `Q ↦ glCongruence U Q` for fixed `U ∈ GL_g(ℤ)`. -/
theorem continuous_glCongruence {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ) :
    Continuous (glCongruence U) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- Rational-nullspace positive semidefinite cone `Ω_g^rt`. -/
@[expose] def OmegaRT (g : ℕ) : Type :=
  {Q : Matrix (Fin g) (Fin g) ℝ // Q.PosSemidef ∧ HasRationalNullspace Q}

/-- Positive definite cone `Ω_g`. -/
@[expose] def OmegaPosDef (g : ℕ) : Type := {Q : Matrix (Fin g) (Fin g) ℝ // Q.PosDef}

/-- Subtype topology on `OmegaRT g`. -/
instance instTopologicalSpaceOmegaRT (g : ℕ) :
    TopologicalSpace (OmegaRT g) := instTopologicalSpaceSubtype
/-- Subtype topology on `OmegaPosDef g`. -/
instance instTopologicalSpaceOmegaPosDef (g : ℕ) :
    TopologicalSpace (OmegaPosDef g) := instTopologicalSpaceSubtype

/-- Left `GL_g(ℤ)` congruence action on `OmegaRT g`. -/
instance instMulActionOmegaRT (g : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g) where
  smul U Q := ⟨glCongruence U Q.1, posSemidef_glCongruence U Q.2.1,
    hasRationalNullspace_glCongruence U Q.2.2⟩
  one_smul Q := Subtype.ext (glCongruence_one Q.1)
  mul_smul U V Q := Subtype.ext (glCongruence_mul U V Q.1)

/-- Evaluation of the `GL_g(ℤ)` action on `OmegaRT g`. -/
@[simp, grind =] theorem val_smul_omegaRT {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    (Q : OmegaRT g) : (U • Q).1 = glCongruence U Q.1 := rfl
/-- Continuity of the `GL_g(ℤ)` congruence action on `OmegaRT g`. -/
instance instContinuousConstSMulOmegaRT (g : ℕ) :
    ContinuousConstSMul (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g) where
  continuous_const_smul U := ((continuous_glCongruence U).comp continuous_subtype_val).subtype_mk _

/-- Left `GL_g(ℤ)` congruence action on `OmegaPosDef g`. -/
instance instMulActionOmegaPosDef (g : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaPosDef g) where
  smul U Q := ⟨glCongruence U Q.1, posDef_glCongruence U Q.2⟩
  one_smul Q := Subtype.ext (glCongruence_one Q.1)
  mul_smul U V Q := Subtype.ext (glCongruence_mul U V Q.1)

/-- Evaluation of the `GL_g(ℤ)` action on `OmegaPosDef g`. -/
@[simp, grind =] theorem val_smul_omegaPosDef {g : ℕ} (U : Matrix.GeneralLinearGroup (Fin g) ℤ)
    (Q : OmegaPosDef g) : (U • Q).1 = glCongruence U Q.1 := rfl
/-- Continuity of the `GL_g(ℤ)` congruence action on `OmegaPosDef g`. -/
instance instContinuousConstSMulOmegaPosDef (g : ℕ) :
    ContinuousConstSMul (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaPosDef g) where
  continuous_const_smul U := ((continuous_glCongruence U).comp continuous_subtype_val).subtype_mk _

/-- Moduli space `A_g^trop = Ω_g / GL_g(ℤ)` of principally polarised tropical abelian varieties. -/
@[expose] def TropicalAbelianModuli (g : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaPosDef g))
/-- Quotient topology on `TropicalAbelianModuli g`. -/
instance instTopologicalSpaceTropicalAbelianModuli (g : ℕ) :
    TopologicalSpace (TropicalAbelianModuli g) := instTopologicalSpaceQuotient
/-- Compactified Voronoi moduli space `A_g^{trop,V} = Ω_g^rt / GL_g(ℤ)` of extended PPTAVs. -/
@[expose] def TropicalAbelianModuliVoronoi (g : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
/-- Quotient topology on `TropicalAbelianModuliVoronoi g`. -/
instance instTopologicalSpaceTropicalAbelianModuliVoronoi (g : ℕ) :
    TopologicalSpace (TropicalAbelianModuliVoronoi g) := instTopologicalSpaceQuotient

/-- Continuous inclusion `A_g^trop → A_g^{trop,V}` induced by `Ω_g ⊆ Ω_g^rt`. -/
@[expose] def tropicalAbelianModuliToVoronoi (g : ℕ) :
    C(TropicalAbelianModuli g, TropicalAbelianModuliVoronoi g) where
  toFun := Quotient.map' (fun Q ↦ ⟨Q.1, Q.2.posSemidef, hasRationalNullspace_of_posDef Q.2⟩)
    fun _ _ h ↦ by obtain ⟨U, rfl⟩ := h; exact ⟨U, Subtype.ext rfl⟩
  continuous_toFun := Continuous.quotient_map' (continuous_subtype_val.subtype_mk _) _

/-- `tropicalAbelianModuliToVoronoi` acts on quotient classes by the subtype inclusion. -/
@[simp, grind =] theorem tropicalAbelianModuliToVoronoi_mk {g : ℕ} (Q : OmegaPosDef g) :
    tropicalAbelianModuliToVoronoi g
        (Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaPosDef g)) Q) =
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
        ⟨Q.1, Q.2.posSemidef, hasRationalNullspace_of_posDef Q.2⟩ := rfl

/-- A positive semidefinite real `g × g` matrix is positive definite iff its determinant is
nonzero. -/
theorem posDef_iff_det_ne_zero_of_posSemidef {g : ℕ} {Q : Matrix (Fin g) (Fin g) ℝ}
    (hQ : Q.PosSemidef) : Q.PosDef ↔ Q.det ≠ 0 := hQ.posDef_iff_det_ne_zero

/-- The image of `A_g^trop` inside `A_g^{trop,V}` avoids every point represented by a matrix
`Q ∈ Ω_g^rt` with `det Q = 0`. -/
theorem tropicalAbelianModuliToVoronoi_ne_of_det_eq_zero {g : ℕ} (p : TropicalAbelianModuli g)
    (Q : OmegaRT g) (hdet : Q.1.det = 0) : tropicalAbelianModuliToVoronoi g p ≠
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g)) Q := by
  induction p using Quotient.inductionOn with
  | h P => intro hEq; obtain ⟨U, hU⟩ := Quotient.exact hEq
           have hPdet := congrArg Matrix.det (congrArg Subtype.val hU)
           rw [val_smul_omegaRT, det_glCongruence, hdet] at hPdet; exact P.2.det_pos.ne' hPdet.symm

/-- The image of `A_g^trop` inside `A_g^{trop,V}` avoids every point represented by a matrix
`Q ∈ Ω_g^rt` that is not positive definite. -/
theorem tropicalAbelianModuliToVoronoi_ne_of_not_posDef {g : ℕ} (p : TropicalAbelianModuli g)
    (Q : OmegaRT g) (hnot : ¬ Q.1.PosDef) : tropicalAbelianModuliToVoronoi g p ≠
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g)) Q :=
  tropicalAbelianModuliToVoronoi_ne_of_det_eq_zero p Q (by
    by_contra hne; exact hnot ((posDef_iff_det_ne_zero_of_posSemidef Q.2.1).mpr hne))

end ModuliSpaces

/-! ### 4. Gram Matrix of an `ExtendedPPTAV` and `PPTAV`, and Canonical Moduli Points -/

section GramMatrix

namespace ExtendedPPTAV

/-- Gram matrix `Q_{ij} = [ξ(b_i), b_j]` of an `ExtendedPPTAV` with respect to a `ℤ`-basis `b` of
its character lattice `Λ'`. -/
@[expose] noncomputable def gramMatrix {g : ℕ} (A : ExtendedPPTAV.{u})
    (b : Module.Basis (Fin g) ℤ A.torus.Char) : Matrix (Fin g) (Fin g) ℝ :=
  A.polarization.gramMatrix b

/-- Definitional unfolding of `ExtendedPPTAV.gramMatrix`. -/
theorem gramMatrix_def {g : ℕ} (A : ExtendedPPTAV.{u}) (b : Module.Basis (Fin g) ℤ A.torus.Char)
    (i j : Fin g) :
    A.gramMatrix b i j = A.torus.pairing (A.polarization.toLinearMap (b i)) (b j) := rfl

/-- Symmetry of `A.gramMatrix b`. -/
theorem gramMatrix_symm {g : ℕ} (A : ExtendedPPTAV.{u}) (b : Module.Basis (Fin g) ℤ A.torus.Char)
    (i j : Fin g) : A.gramMatrix b i j = A.gramMatrix b j i := A.polarization.symm (b i) (b j)

/-- The Gram matrix of an `ExtendedPPTAV` in any basis is positive semidefinite. -/
theorem gramMatrix_posSemidef {g : ℕ} (A : ExtendedPPTAV.{u})
    (b : Module.Basis (Fin g) ℤ A.torus.Char) : (A.gramMatrix b).PosSemidef :=
  A.polarization.gramMatrix_posSemidef b

/-- Changing the `ℤ`-basis of `A.torus.Char` transforms the Gram matrix by `GL_g(ℤ)` congruence. -/
theorem gramMatrix_change_basis {g : ℕ} (A : ExtendedPPTAV.{u})
    (b₁ b₂ : Module.Basis (Fin g) ℤ A.torus.Char) : ∃ U : Matrix.GeneralLinearGroup (Fin g) ℤ,
      A.gramMatrix b₂ = glCongruence U (A.gramMatrix b₁) := by
  let U : Matrix.GeneralLinearGroup (Fin g) ℤ := ⟨(b₁.toMatrix b₂)ᵀ, (b₂.toMatrix b₁)ᵀ,
    by rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]⟩
  refine ⟨U, Matrix.ext fun i j ↦ ?_⟩
  calc A.gramMatrix b₂ i j
      = A.torus.pairing (A.polarization.toLinearMap (∑ k, b₁.toMatrix b₂ k i • b₁ k))
          (∑ l, b₁.toMatrix b₂ l j • b₁ l) := by
        rw [gramMatrix_def, b₁.sum_toMatrix_smul_self b₂ i, b₁.sum_toMatrix_smul_self b₂ j]
    _ = ∑ k : Fin g, ∑ l : Fin g,
          (b₁.toMatrix b₂ k i : ℝ) * A.gramMatrix b₁ k l * (b₁.toMatrix b₂ l j : ℝ) := by
        simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul,
          Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          change (b₁.toMatrix b₂ l j : ℝ) * ((b₁.toMatrix b₂ k i : ℝ) * A.gramMatrix b₁ k l) = _
          ring
    _ = glCongruence U (A.gramMatrix b₁) i j := by
        simp only [glCongruence, intGLToReal, U, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.map_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Having rational nullspace for the Gram matrix is independent of the choice of `ℤ`-basis. -/
theorem hasRationalNullspace_iff_of_basis {g : ℕ} (A : ExtendedPPTAV.{u})
    (b₁ b₂ : Module.Basis (Fin g) ℤ A.torus.Char) :
    HasRationalNullspace (A.gramMatrix b₁) ↔ HasRationalNullspace (A.gramMatrix b₂) :=
  ⟨fun h ↦ (A.gramMatrix_change_basis b₁ b₂).elim fun U hU ↦
     hU ▸ hasRationalNullspace_glCongruence U h,
   fun h ↦ (A.gramMatrix_change_basis b₂ b₁).elim fun U hU ↦
     hU ▸ hasRationalNullspace_glCongruence U h⟩

/-- Moduli point in `A_g^{trop,V}` of an `ExtendedPPTAV` computed with respect to a basis `b`. -/
@[expose] noncomputable def toModuliPoint {g : ℕ} (A : ExtendedPPTAV.{u})
    (b : Module.Basis (Fin g) ℤ A.torus.Char) (hr : HasRationalNullspace (A.gramMatrix b)) :
    TropicalAbelianModuliVoronoi g := Quotient.mk
  (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
  ⟨A.gramMatrix b, A.gramMatrix_posSemidef b, hr⟩

/-- `ExtendedPPTAV.toModuliPoint` is independent of the chosen `ℤ`-basis of `A.torus.Char`. -/
theorem toModuliPoint_basis_indep {g : ℕ} (A : ExtendedPPTAV.{u})
    (b₁ b₂ : Module.Basis (Fin g) ℤ A.torus.Char) (hr₁ : HasRationalNullspace (A.gramMatrix b₁))
    (hr₂ : HasRationalNullspace (A.gramMatrix b₂)) :
    A.toModuliPoint b₁ hr₁ = A.toModuliPoint b₂ hr₂ := by
  obtain ⟨U, hU⟩ := A.gramMatrix_change_basis b₁ b₂
  symm; exact Quotient.sound ⟨U, Subtype.ext hU.symm⟩

/-- Isomorphic extended PPTAVs map to the same point in `A_g^{trop,V}`. -/
theorem toModuliPoint_eq_of_iso {g : ℕ} {A₁ A₂ : ExtendedPPTAV.{u}} (φ : A₁.Iso A₂)
    (b₁ : Module.Basis (Fin g) ℤ A₁.torus.Char) (b₂ : Module.Basis (Fin g) ℤ A₂.torus.Char)
    (hr₁ : HasRationalNullspace (A₁.gramMatrix b₁))
    (hr₂ : HasRationalNullspace (A₂.gramMatrix b₂)) :
    A₁.toModuliPoint b₁ hr₁ = A₂.toModuliPoint b₂ hr₂ := by
  let b₂' := b₁.map (LinearEquiv.ofBijective φ.hom.charMap φ.isIso.2)
  have hgram : A₂.gramMatrix b₂' = A₁.gramMatrix b₁ := Matrix.ext fun i j ↦ by
    simp only [gramMatrix, IntegralTorus.SemiPolarization.gramMatrix, b₂', Module.Basis.map_apply,
      LinearEquiv.ofBijective_apply]; rw [← φ.hom.pairing_comm, φ.polarization_comm]
  exact (congrArg (Quotient.mk _) (Subtype.ext hgram.symm)).trans
    (A₂.toModuliPoint_basis_indep b₂' b₂ (hgram.symm ▸ hr₁) hr₂)

/-- Basis-independent rational-nullspace condition on an `ExtendedPPTAV`. -/
@[expose] def HasRationalNullspace (A : ExtendedPPTAV.{u}) : Prop := ∃ (g : ℕ)
  (b : Module.Basis (Fin g) ℤ A.torus.Char),
    PaperLib.AlgebraicGeometry.Tropical.HasRationalNullspace (A.gramMatrix b)

/-- Definitional unfolding of `ExtendedPPTAV.HasRationalNullspace`. -/
theorem hasRationalNullspace_def (A : ExtendedPPTAV.{u}) : A.HasRationalNullspace ↔ ∃ (g : ℕ)
    (b : Module.Basis (Fin g) ℤ A.torus.Char),
      PaperLib.AlgebraicGeometry.Tropical.HasRationalNullspace (A.gramMatrix b) := Iff.rfl

/-- If `A.HasRationalNullspace`, then the Gram matrix in every `Fin g`-basis has rational
nullspace. -/
theorem hasRationalNullspace_gramMatrix_of {g : ℕ} {A : ExtendedPPTAV.{u}}
    (hr : A.HasRationalNullspace) (b : Module.Basis (Fin g) ℤ A.torus.Char) :
    PaperLib.AlgebraicGeometry.Tropical.HasRationalNullspace (A.gramMatrix b) := by
  obtain ⟨g', b', hb'⟩ := hr
  have hg : g' = g := by
    have h1 := Module.finrank_eq_card_basis b'; have h2 := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at h1 h2; exact h1.symm.trans h2
  subst hg; exact (A.hasRationalNullspace_iff_of_basis b' b).mp hb'

/-- Canonical moduli point in `A_g^{trop,V}` of a `g`-dimensional `ExtendedPPTAV` with rational
nullspace. -/
@[expose] noncomputable def moduliPoint {g : ℕ} (A : ExtendedPPTAV.{u}) (hdim : A.torus.dim = g)
    (hr : A.HasRationalNullspace) : TropicalAbelianModuliVoronoi g :=
  let b := Module.finBasisOfFinrankEq ℤ A.torus.Char (A.torus.finrank_char.trans hdim)
  A.toModuliPoint b (A.hasRationalNullspace_gramMatrix_of hr b)

/-- `ExtendedPPTAV.moduliPoint` agrees with `toModuliPoint` in any `Fin g`-basis. -/
theorem moduliPoint_eq_toModuliPoint {g : ℕ} (A : ExtendedPPTAV.{u}) (hdim : A.torus.dim = g)
    (hr : A.HasRationalNullspace) (b : Module.Basis (Fin g) ℤ A.torus.Char) :
    A.moduliPoint hdim hr = A.toModuliPoint b (A.hasRationalNullspace_gramMatrix_of hr b) :=
  A.toModuliPoint_basis_indep _ b (A.hasRationalNullspace_gramMatrix_of hr _) _

/-- `ExtendedPPTAV.moduliPoint` is invariant under isomorphism of extended PPTAVs. -/
theorem moduliPoint_eq_of_iso {g : ℕ} {A₁ A₂ : ExtendedPPTAV.{u}} (φ : A₁.Iso A₂)
    (hdim₁ : A₁.torus.dim = g) (hdim₂ : A₂.torus.dim = g) (hr₁ : A₁.HasRationalNullspace)
    (hr₂ : A₂.HasRationalNullspace) : A₁.moduliPoint hdim₁ hr₁ = A₂.moduliPoint hdim₂ hr₂ :=
  toModuliPoint_eq_of_iso φ _ _ (A₁.hasRationalNullspace_gramMatrix_of hr₁ _)
    (A₂.hasRationalNullspace_gramMatrix_of hr₂ _)

end ExtendedPPTAV

namespace PPTAV

/-- The Gram matrix of a `PPTAV` in any `ℤ`-basis of `A.torus.Char` is positive definite. -/
theorem gramMatrix_posDef {g : ℕ} (A : PPTAV.{u}) (b : Module.Basis (Fin g) ℤ A.torus.Char) :
    (A.toExtended.gramMatrix b).PosDef :=
  (A.polarization.isPosDef_iff_gramMatrix_posDef b).mp A.posDef

/-- Every `PPTAV` automatically satisfies `ExtendedPPTAV.HasRationalNullspace`. -/
theorem hasRationalNullspace (A : PPTAV.{u}) : A.toExtended.HasRationalNullspace :=
  ⟨_, Module.finBasis ℤ A.torus.Char, hasRationalNullspace_of_posDef (A.gramMatrix_posDef _)⟩

/-- Moduli point in `A_g^trop` of a `PPTAV` computed with respect to a basis `b`. -/
@[expose] noncomputable def toModuliPoint {g : ℕ} (A : PPTAV.{u})
    (b : Module.Basis (Fin g) ℤ A.torus.Char) : TropicalAbelianModuli g := Quotient.mk
  (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaPosDef g))
  ⟨A.toExtended.gramMatrix b, A.gramMatrix_posDef b⟩

/-- `PPTAV.toModuliPoint` is independent of the chosen `ℤ`-basis of `A.torus.Char`. -/
theorem toModuliPoint_basis_indep {g : ℕ} (A : PPTAV.{u})
    (b₁ b₂ : Module.Basis (Fin g) ℤ A.torus.Char) : A.toModuliPoint b₁ = A.toModuliPoint b₂ := by
  obtain ⟨U, hU⟩ := A.toExtended.gramMatrix_change_basis b₁ b₂
  symm; exact Quotient.sound ⟨U, Subtype.ext hU.symm⟩

/-- Isomorphic PPTAVs map to the same point in `A_g^trop`. -/
theorem toModuliPoint_eq_of_iso {g : ℕ} {A₁ A₂ : PPTAV.{u}} (φ : A₁.toExtended.Iso A₂.toExtended)
    (b₁ : Module.Basis (Fin g) ℤ A₁.torus.Char) (b₂ : Module.Basis (Fin g) ℤ A₂.torus.Char) :
    A₁.toModuliPoint b₁ = A₂.toModuliPoint b₂ := by
  let b₂' := (b₁ : Module.Basis (Fin g) ℤ A₁.toExtended.torus.Char).map
    (LinearEquiv.ofBijective φ.hom.charMap φ.isIso.2)
  have hgram : A₂.toExtended.gramMatrix b₂' = A₁.toExtended.gramMatrix b₁ := Matrix.ext fun i j ↦ by
    simp only [ExtendedPPTAV.gramMatrix, IntegralTorus.SemiPolarization.gramMatrix, b₂']
    exact (φ.hom.pairing_comm
      (A₂.polarization.toLinearMap (φ.hom.charMap (b₁ i))) (b₁ j)).symm.trans
      (congrArg (fun x ↦ A₁.torus.pairing x (b₁ j)) (φ.polarization_comm (b₁ i)))
  exact (congrArg (Quotient.mk _) (Subtype.ext hgram.symm)).trans
    (A₂.toModuliPoint_basis_indep b₂' b₂)

/-- Canonical moduli point in `A_g^trop` of a `g`-dimensional `PPTAV`. -/
@[expose] noncomputable def moduliPoint {g : ℕ} (A : PPTAV.{u}) (hdim : A.torus.dim = g) :
    TropicalAbelianModuli g :=
  A.toModuliPoint (Module.finBasisOfFinrankEq ℤ A.torus.Char (A.torus.finrank_char.trans hdim))

/-- `PPTAV.moduliPoint` agrees with `PPTAV.toModuliPoint` in any `Fin g`-basis. -/
theorem moduliPoint_eq_toModuliPoint {g : ℕ} (A : PPTAV.{u}) (hdim : A.torus.dim = g)
    (b : Module.Basis (Fin g) ℤ A.torus.Char) : A.moduliPoint hdim = A.toModuliPoint b :=
  A.toModuliPoint_basis_indep _ b

/-- `PPTAV.moduliPoint` is invariant under isomorphism of underlying extended PPTAVs. -/
theorem moduliPoint_eq_of_iso {g : ℕ} {A₁ A₂ : PPTAV.{u}} (φ : A₁.toExtended.Iso A₂.toExtended)
    (hdim₁ : A₁.torus.dim = g) (hdim₂ : A₂.torus.dim = g) :
    A₁.moduliPoint hdim₁ = A₂.moduliPoint hdim₂ := toModuliPoint_eq_of_iso φ _ _

/-- The inclusion `A_g^trop → A_g^{trop,V}` sends `A.moduliPoint` to `A.toExtended.moduliPoint`. -/
theorem tropicalAbelianModuliToVoronoi_moduliPoint {g : ℕ} (A : PPTAV.{u})
    (hdim : A.torus.dim = g) : tropicalAbelianModuliToVoronoi g (A.moduliPoint hdim) =
      A.toExtended.moduliPoint hdim A.hasRationalNullspace := rfl

/-- A `g`-dimensional `PPTAV` cannot share a Voronoi moduli point with an extended `PPTAV` whose
Gram matrix has zero determinant. -/
theorem moduliPoint_ne_extended_of_det_eq_zero {g : ℕ} (A₁ : PPTAV.{u}) {A₂ : ExtendedPPTAV.{v}}
    (hdim₁ : A₁.torus.dim = g) (hdim₂ : A₂.torus.dim = g) (hr₂ : A₂.HasRationalNullspace)
    (b₂ : Module.Basis (Fin g) ℤ A₂.torus.Char) (hdet : (A₂.gramMatrix b₂).det = 0) :
    tropicalAbelianModuliToVoronoi g (A₁.moduliPoint hdim₁) ≠ A₂.moduliPoint hdim₂ hr₂ := by
  rw [A₂.moduliPoint_eq_toModuliPoint hdim₂ hr₂ b₂]
  exact tropicalAbelianModuliToVoronoi_ne_of_det_eq_zero (A₁.moduliPoint hdim₁)
    ⟨A₂.gramMatrix b₂, A₂.gramMatrix_posSemidef b₂, A₂.hasRationalNullspace_gramMatrix_of hr₂ b₂⟩
    hdet

end PPTAV

end GramMatrix

/-! ### 5. Continuity Criterion from Generalized Cone Complexes to `A_g^{trop,V}` -/

section ConeComplexModuli

/-- Continuous map `ConeComplex D → A_g^{trop,V}` glued from a compatible family of continuous
cone-level maps `Orthant (D.edge j) → Ω_g^rt`. -/
@[expose] noncomputable def coneComplexToModuli {J : Type u} [Category.{v} J]
    (D : OrthantDiagram.{w, v, u} J) (g : ℕ) (F : ∀ j : J, C(Orthant (D.edge j), OmegaRT g))
    (hcompat : ∀ {j k : J} (f : j ⟶ k) (x : Orthant (D.edge k)),
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F j (coneFaceMap (D.edgeEmbed f) x)) =
        Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F k x)) : C(ConeComplex D, TropicalAbelianModuliVoronoi g) where
  toFun := Quotient.lift (fun p : Σ j : J, Orthant (D.edge j) ↦ (Quotient.mk (MulAction.orbitRel
    (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g)) (F p.1 p.2) :
      TropicalAbelianModuliVoronoi g)) fun _ _ h ↦ by
    induction h with
    | rel a b hab =>
      obtain ⟨f, hf⟩ := hab
      change Quotient.mk _ (F a.1 a.2) = Quotient.mk _ (F b.1 b.2); rw [← hf, hcompat f a.2]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  continuous_toFun := Continuous.quotient_lift (continuous_sigma_iff.mpr fun j ↦
    (continuous_quotient_mk' (s := MulAction.orbitRel
      (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))).comp (F j).continuous) _

/-- Evaluation of `coneComplexToModuli` on canonical charts of `ConeComplex D`. -/
@[simp, grind =] theorem coneComplexToModuli_chart {J : Type u} [Category.{v} J]
    (D : OrthantDiagram.{w, v, u} J) (g : ℕ) (F : ∀ j : J, C(Orthant (D.edge j), OmegaRT g))
    (hcompat : ∀ {j k : J} (f : j ⟶ k) (x : Orthant (D.edge k)),
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F j (coneFaceMap (D.edgeEmbed f) x)) =
        Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F k x)) (j : J) (x : Orthant (D.edge j)) :
    coneComplexToModuli D g F hcompat (OrthantComplex.chart D j x) = (Quotient.mk
      (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g)) (F j x) :
      TropicalAbelianModuliVoronoi g) := rfl

/-- Uniqueness of `coneComplexToModuli`: any continuous map agreeing on all charts equals
`coneComplexToModuli D g F hcompat`. -/
theorem coneComplexToModuli_unique {J : Type u} [Category.{v} J]
    (D : OrthantDiagram.{w, v, u} J) (g : ℕ) (F : ∀ j : J, C(Orthant (D.edge j), OmegaRT g))
    (hcompat : ∀ {j k : J} (f : j ⟶ k) (x : Orthant (D.edge k)),
      Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F j (coneFaceMap (D.edgeEmbed f) x)) =
        Quotient.mk (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g))
          (F k x))
    (Φ : C(ConeComplex D, TropicalAbelianModuliVoronoi g))
    (hΦ : ∀ (j : J) (x : Orthant (D.edge j)), Φ (OrthantComplex.chart D j x) = (Quotient.mk
      (MulAction.orbitRel (Matrix.GeneralLinearGroup (Fin g) ℤ) (OmegaRT g)) (F j x) :
      TropicalAbelianModuliVoronoi g)) : Φ = coneComplexToModuli D g F hcompat := by
  ext p; obtain ⟨j, x, rfl⟩ := OrthantComplex.exists_chart_eq D p; exact hΦ j x

/-- Continuous map `Orthant E → Ω_g^rt` sending edge lengths `x : E → ℝ≥0` to the weighted Gram
matrix `∑ e, M e i * M e j * x e` associated to an integer incidence matrix `M`. -/
@[expose] def intMatrixDiagMap {E : Type*} [Fintype E] {g : ℕ} (M : Matrix E (Fin g) ℤ) :
    C(Orthant E, OmegaRT g) where
  toFun x := ⟨Matrix.of fun i j : Fin g ↦ ∑ e : E, (M e i : ℝ) * (M e j : ℝ) * (x e : ℝ),
    posSemidef_intMatrix_diag M (fun e ↦ (x e).2),
    hasRationalNullspace_intMatrix_diag M (fun e ↦ (x e).2)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun _ _ ↦ continuous_finsetSum
    Finset.univ fun e _ ↦ continuous_const.mul (NNReal.continuous_coe.comp (continuous_apply e))) _

/-- Coordinate evaluation of `intMatrixDiagMap`. -/
@[simp, grind =] theorem intMatrixDiagMap_apply {E : Type*} [Fintype E] {g : ℕ}
    (M : Matrix E (Fin g) ℤ) (x : Orthant E) (i j : Fin g) :
    (intMatrixDiagMap M x).1 i j = ∑ e : E, (M e i : ℝ) * (M e j : ℝ) * (x e : ℝ) := rfl

end ConeComplexModuli

/-! ### 6. Concrete Non-Degenerate and Degenerate 2-Dimensional Witnesses & Sharpness Checks -/

section Witness

/-- Concrete diagonal 2-dimensional `PPTAV` with Gram matrix `diag(1, 2)`. -/
@[expose] def diagTwoPPTAV : PPTAV.{0} where
  torus :=
    { Cochar := Fin 2 → ℤ, Char := Fin 2 → ℤ, rank_eq := rfl
      pairing := ⟨⟨fun x ↦ ⟨⟨fun y ↦ (x 0 : ℝ) * (y 0 : ℝ) + 2 * (x 1 : ℝ) * (y 1 : ℝ),
        fun _ _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring⟩,
        fun _ _ ↦ by simp [zsmul_eq_mul]; ring⟩,
        fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring⟩,
        fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [zsmul_eq_mul]; ring⟩ }
  nondegenerate := by rw [IntegralTorus.isNondegenerate_iff_pairingMatrix_det_ne_zero _
    (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2)), Matrix.det_fin_two]; simp [Pi.basisFun_apply]
  polarization :=
    { toLinearMap := LinearMap.id
      symm := fun x y ↦ by
        change (x 0 : ℝ) * (y 0 : ℝ) + 2 * (x 1 : ℝ) * (y 1 : ℝ) =
          (y 0 : ℝ) * (x 0 : ℝ) + 2 * (y 1 : ℝ) * (x 1 : ℝ); ring
      posSemidef := fun y ↦ by
        change 0 ≤ (y 0 : ℝ) * (y 0 : ℝ) + 2 * (y 1 : ℝ) * (y 1 : ℝ)
        linarith [mul_self_nonneg (y 0 : ℝ),
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_self_nonneg (y 1 : ℝ))] }
  posDef := by
    rw [IntegralTorus.SemiPolarization.isPosDef_iff_gramMatrix_posDef _ (Pi.basisFun ℤ (Fin 2))]
    convert Matrix.PosDef.diagonal (fun i : Fin 2 ↦ by fin_cases i <;> norm_num :
      ∀ i : Fin 2, 0 < if i = 0 then (1 : ℝ) else 2) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [IntegralTorus.SemiPolarization.gramMatrix,
      Pi.basisFun_apply]
  principal := Function.bijective_id

/-- Concrete 1-dimensional `PPTAV` with Gram matrix `(1)`. -/
@[expose] def unitOnePPTAV : PPTAV.{0} where
  torus :=
    { Cochar := Fin 1 → ℤ, Char := Fin 1 → ℤ, rank_eq := rfl
      pairing := ⟨⟨fun x ↦ ⟨⟨fun y ↦ (x 0 : ℝ) * (y 0 : ℝ),
        fun _ _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring⟩,
        fun _ _ ↦ by simp [zsmul_eq_mul]; ring⟩,
        fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring⟩,
        fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [zsmul_eq_mul]; ring⟩ }
  nondegenerate := by rw [IntegralTorus.isNondegenerate_iff_pairingMatrix_det_ne_zero _
    (Pi.basisFun ℤ (Fin 1)) (Pi.basisFun ℤ (Fin 1))]; simp [Matrix.det_unique, Pi.basisFun_apply]
  polarization := ⟨LinearMap.id, fun _ _ ↦ by simp [mul_comm], fun y ↦ mul_self_nonneg (y 0 : ℝ)⟩
  posDef := by
    rw [IntegralTorus.SemiPolarization.isPosDef_iff_gramMatrix_posDef _ (Pi.basisFun ℤ (Fin 1))]
    have hpos : (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).PosDef :=
      Matrix.PosDef.diagonal fun _ ↦ one_pos
    convert hpos using 1; ext i j; fin_cases i; fin_cases j
    simp [IntegralTorus.SemiPolarization.gramMatrix, Pi.basisFun_apply]
  principal := Function.bijective_id

/-- Degenerate 2-dimensional `ExtendedPPTAV` obtained as `unitOnePPTAV.toExtended.directSumZero 1`
with Gram matrix `diag(1, 0)`. -/
@[expose] def degTwoExtendedPPTAV : ExtendedPPTAV.{0} := unitOnePPTAV.toExtended.directSumZero 1

/-- `diagTwoPPTAV.toExtended` has dimension `2`. -/
theorem dim_diagTwoPPTAV : diagTwoPPTAV.toExtended.torus.dim = 2 := by
  change Module.finrank ℤ (Fin 2 → ℤ) = 2; rw [Module.finrank_pi, Fintype.card_fin]

/-- `degTwoExtendedPPTAV` has dimension `2`. -/
theorem dim_degTwoExtendedPPTAV : degTwoExtendedPPTAV.torus.dim = 2 := by
  change (unitOnePPTAV.torus.directSumZero 1).dim = 2; rw [IntegralTorus.dim_directSumZero]
  change Module.finrank ℤ (Fin 1 → ℤ) + 1 = 2; rw [Module.finrank_pi, Fintype.card_fin]

private def degTwoEquiv : degTwoExtendedPPTAV.torus.Char ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun p i := if i = 0 then p.1 0 else p.2.down 0; invFun f := (fun _ ↦ f 0, ⟨fun _ ↦ f 1⟩)
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  left_inv _ := Prod.ext (funext fun i ↦ by fin_cases i; rfl)
    (congrArg ULift.up (funext fun i ↦ by fin_cases i; rfl))
  right_inv _ := funext fun i ↦ by fin_cases i <;> rfl

private noncomputable def degTwoBasis : Module.Basis (Fin 2) ℤ degTwoExtendedPPTAV.torus.Char :=
  (Pi.basisFun ℤ (Fin 2)).map degTwoEquiv.symm

private lemma degTwoBasis_fst (i : Fin 2) :
    (degTwoBasis i : (Fin 1 → ℤ) × ULift.{0} (Fin 1 → ℤ)).1 0 = if i = 0 then 1 else 0 := by
  change Pi.basisFun ℤ (Fin 2) i 0 = _; fin_cases i <;> simp [Pi.basisFun_apply]

private lemma gramMatrix_degTwoExtendedPPTAV : degTwoExtendedPPTAV.gramMatrix degTwoBasis =
    blockDiagZero (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))) 1 := by
  let D1 := Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
  have h00 : blockDiagZero D1 1 0 0 = 1 :=
    (blockDiagZero_castAdd D1 (0 : Fin 1) (0 : Fin 1)).trans (Matrix.diagonal_apply_eq _ 0)
  have h01 : blockDiagZero D1 1 0 1 = 0 := blockDiagZero_natAdd_right D1 (0 : Fin 2) (0 : Fin 1)
  have h10 : blockDiagZero D1 1 1 0 = 0 := blockDiagZero_natAdd_left D1 (0 : Fin 1) (0 : Fin 2)
  have h11 : blockDiagZero D1 1 1 1 = 0 := blockDiagZero_natAdd_left D1 (0 : Fin 1) (1 : Fin 2)
  ext i j
  change (((degTwoBasis i : (Fin 1 → ℤ) × ULift.{0} (Fin 1 → ℤ)).1 0 : ℤ) : ℝ) *
      (((degTwoBasis j : (Fin 1 → ℤ) × ULift.{0} (Fin 1 → ℤ)).1 0 : ℤ) : ℝ) =
    blockDiagZero D1 1 i j
  rw [degTwoBasis_fst, degTwoBasis_fst]; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] <;> norm_num

/-- `diagTwoPPTAV.toExtended` has rational nullspace. -/
theorem hasRationalNullspace_diagTwoPPTAV : diagTwoPPTAV.toExtended.HasRationalNullspace :=
  diagTwoPPTAV.hasRationalNullspace

/-- `degTwoExtendedPPTAV` has rational nullspace. -/
theorem hasRationalNullspace_degTwoExtendedPPTAV : degTwoExtendedPPTAV.HasRationalNullspace := by
  refine ⟨2, degTwoBasis, ?_⟩; rw [gramMatrix_degTwoExtendedPPTAV]
  exact hasRationalNullspace_blockDiagZero
    (hasRationalNullspace_of_posDef (Matrix.PosDef.diagonal fun _ ↦ one_pos))

/-- The non-degenerate witness `diagTwoPPTAV` and the degenerate witness `degTwoExtendedPPTAV`
define distinct points of `A_2^{trop,V}`. -/
theorem moduliPoint_diagTwo_ne_degTwo :
    diagTwoPPTAV.toExtended.moduliPoint dim_diagTwoPPTAV hasRationalNullspace_diagTwoPPTAV ≠
      degTwoExtendedPPTAV.moduliPoint dim_degTwoExtendedPPTAV
        hasRationalNullspace_degTwoExtendedPPTAV := by
  rw [← diagTwoPPTAV.tropicalAbelianModuliToVoronoi_moduliPoint dim_diagTwoPPTAV]
  refine PPTAV.moduliPoint_ne_extended_of_det_eq_zero diagTwoPPTAV dim_diagTwoPPTAV
    dim_degTwoExtendedPPTAV hasRationalNullspace_degTwoExtendedPPTAV degTwoBasis ?_
  rw [gramMatrix_degTwoExtendedPPTAV]; let D1 := Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
  have h01 : blockDiagZero D1 1 0 1 = 0 := blockDiagZero_natAdd_right D1 (0 : Fin 2) (0 : Fin 1)
  have h11 : blockDiagZero D1 1 1 1 = 0 := blockDiagZero_natAdd_left D1 (0 : Fin 1) (1 : Fin 2)
  rw [Matrix.det_fin_two, h11, h01]; ring

/-! Negative sharpness check: the rank-1 symmetric matrix `[[1, √2], [√2, 2]]` on `ℤ²` with
`ξ = id` is positive on every nonzero lattice point `(m, n) ∈ ℤ² \ {0}`, yet its `ℝ`-linear
extensions fail both `IsNondegenerate` and `IsPosDef`. -/

example :
    let T : IntegralTorus.{0} :=
      { Cochar := Fin 2 → ℤ, Char := Fin 2 → ℤ, rank_eq := rfl
        pairing := ⟨⟨fun x ↦ ⟨⟨fun y ↦
          ((x 0 : ℝ) + Real.sqrt 2 * (x 1 : ℝ)) * ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ)),
          fun _ _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring⟩,
          fun _ _ ↦ by simp [zsmul_eq_mul]; ring⟩,
          fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring⟩,
          fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [zsmul_eq_mul]; ring⟩ }
    let ξ : T.SemiPolarization :=
      { toLinearMap := LinearMap.id
        symm := fun x y ↦ by
          change ((x 0 : ℝ) + Real.sqrt 2 * (x 1 : ℝ)) * ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ)) =
            ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ)) * ((x 0 : ℝ) + Real.sqrt 2 * (x 1 : ℝ)); ring
        posSemidef := fun y ↦ mul_self_nonneg ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ)) }
    (∀ y : T.Char, y ≠ 0 → 0 < T.pairing (ξ.toLinearMap y) y) ∧
      ¬ T.IsNondegenerate ∧ ¬ ξ.IsPosDef := by
  intro T ξ
  have hdet0 : (Matrix.of fun i j : Fin 2 ↦
      T.pairing (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j)).det = 0 := by
    rw [Matrix.det_fin_two]; simp [T, Pi.basisFun_apply]
  refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
  · change 0 < ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ)) * ((y 0 : ℝ) + Real.sqrt 2 * (y 1 : ℝ))
    refine mul_self_pos.mpr fun h0 ↦ ?_
    have hy1 : y 1 ≠ 0 := fun h1 ↦ hy (funext fun i ↦ match i with
      | ⟨0, _⟩ => by change y 0 = 0; simp only [h1, Int.cast_zero, mul_zero, add_zero,
          Int.cast_eq_zero] at h0; exact h0
      | ⟨1, _⟩ => h1)
    have hsq : (y 0).natAbs ^ 2 = 2 * (y 1).natAbs ^ 2 := (Nat.cast_inj (R := ℝ)).mp (by
      have ha : ((y 0 : ℤ) : ℝ) = -Real.sqrt 2 * (y 1 : ℝ) := by linarith
      have hcast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z ↦ by simp
      push_cast; rw [hcast, hcast, ha, mul_pow, neg_sq, Real.sq_sqrt (by norm_num)])
    have hpadic := congrArg (fun n : ℕ ↦ n.factorization 2) hsq
    rw [Nat.factorization_pow, Nat.factorization_mul (by norm_num)
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hy1)), Nat.factorization_pow] at hpadic
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two] at hpadic; omega
  · rw [T.isNondegenerate_iff_pairingMatrix_det_ne_zero (Pi.basisFun ℤ _) (Pi.basisFun ℤ _)]
    exact not_not.mpr hdet0
  · rw [ξ.isPosDef_iff_gramMatrix_posDef (Pi.basisFun ℤ (Fin 2))]; intro hpos
    change (Matrix.of fun i j : Fin 2 ↦
      T.pairing (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j)).PosDef at hpos
    exact hpos.det_pos.ne' hdet0

end Witness
end PaperLib.AlgebraicGeometry.Tropical
