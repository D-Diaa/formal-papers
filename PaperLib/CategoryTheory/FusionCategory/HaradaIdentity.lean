/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.FusionCategory.SubcategoryRestriction

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Harada's Identity and First Orthogonality for Weakly Integral Fusion Categories

Establishes two fundamental identities for complex fusion categories `C` with commutative
Grothendieck ring `SplitK0 C` under their canonical positive spherical pivotal structure
(`leftDim X = FPdim X • 𝟙`):

1. **First orthogonality (dual to Shimizu second orthogonality)**:
   `∑ j, (FPdim(C^j) / FPdim(C)) * μ_j(χ_{S*}) * μ_j(χ_T) = δ_{S, T}`,
   and in particular `∑ j, FPdim(C^j) = FPdim(C)`.
2. **Galois action on `ConjClassIndex ℂ C` and Harada's identity** (`[Bur24, Theorem 1]`):
   - Under weak integrality, any Galois automorphism `σ` of a finite Galois splitting field over
     `ℚ` permutes `ConjClassIndex ℂ C` while preserving `FPdim(C^j)`.
   - Consequently, `∏ j, FPdim(C^j)⁻¹ • C_j = ∑ S ∈ G(C), ε_S • E_S` with `ε_S ∈ {1, -1}`, and
     `(∏ j, FPdim(C^j)⁻¹ • C_j) ^ 2 = (FPdim(C_pt) / FPdim(C)) • ∑ j ∈ J_{C_pt}, C_j`.

## Main declarations

* `CategoryTheory.globalDim_ne_zero_of_leftDim_eq_fpDim`: `globalDim C ≠ 0` under canonical
  positive pivotal dimensions.
* `CategoryTheory.sum_conjClassDim_div_globalDim_mul_classFuncChar_mul`: first orthogonality.
* `CategoryTheory.sum_frobeniusPerronDim_conjClass`: `∑ j, FPdim(C^j) = FPdim(C)`.
* `CategoryTheory.prod_invDim_smul_conjClassSum_eq_sum_sign_centralIdempotent`: linear Harada
  product formula.
* `CategoryTheory.prod_invDim_smul_conjClassSum_sq`: Harada's squared identity (`[Bur24, Thm. 1]`).
* `CategoryTheory.prod_conjClassSum_sq`: denominator-cleared form of Harada's identity.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open scoped ComplexConjugate

universe w' v u

namespace CategoryTheory

section PosDimHelpers

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Finite (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

omit [MonoidalLinear ℂ C] in
private lemma leftDimScalar_eq_fpDim
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (X : C) :
    leftDimScalar ℂ X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) := by
  rw [leftDimScalar_def, hpos X]
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl

private lemma rightDimScalar_eq_fpDim_simple
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (S : SimpleClasses C) :
    rightDimScalar ℂ S.repr = (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
  have _ : SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  rw [← leftDimScalar_eq_rightDimScalar]
  exact leftDimScalar_eq_fpDim hpos S.repr

end PosDimHelpers

section FirstOrthogonality

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- Under canonical positive pivotal dimensions `leftDim X = FPdim X • 𝟙`,
`TauCeti.globalDim C ≠ 0`. -/
theorem globalDim_ne_zero_of_leftDim_eq_fpDim
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    TauCeti.globalDim C ≠ 0 := by
  have _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  exact Center.globalDim_ne_zero_of_isPseudoUnitary

private lemma globalDimScalar_eq_fpGlobalDim
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    Center.globalDimScalar ℂ C = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) := by
  have _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  rw [Center.globalDimScalar_def, TauCeti.IsPseudoUnitary.globalDim_eq.{w'}]
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl

/-- **First orthogonality relation for categorical conjugacy classes**:
`∑ j, (FPdim(C^j) / FPdim(C)) * μ_j(χ_{S*}) * μ_j(χ_T) = δ_{S, T}`. -/
theorem sum_conjClassDim_div_globalDim_mul_classFuncChar_mul
    [DecidableEq (SimpleClasses C)]
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (S T : SimpleClasses C) :
    ∑ j : ConjClassIndex ℂ C,
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
          classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) *
          classFuncChar ℂ C hcomm j (irredChar ℂ T) =
      if S = T then 1 else 0 := by
  classical
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  let M : Matrix (ConjClassIndex ℂ C) (SimpleClasses C) ℂ := fun i U ↦
    ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
      classFuncChar ℂ C hcomm i (irredChar ℂ U)
  let N : Matrix (SimpleClasses C) (ConjClassIndex ℂ C) ℂ := fun U j ↦
    classFuncChar ℂ C hcomm j (irredChar ℂ U.dual)
  have hgd_ne : (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 := shimizu_second_orthogonality ℂ C hdim hcomm i j
    rw [globalDimScalar_eq_fpGlobalDim hpos, leftDimScalar_eq_fpDim hpos j.1.repr.1] at h2
    have hfp_pos : (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [← Center.frobeniusPerronDim_center_eq_forget ℂ j.1.repr]
      exact (TauCeti.frobeniusPerronDim_pos_of_simple ℂ j.1.repr).ne'
    have hsum_eq :
        ∑ U : SimpleClasses C,
            (TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
              (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
              classFuncChar ℂ C hcomm i (irredChar ℂ U) *
              classFuncChar ℂ C hcomm j (irredChar ℂ U.dual) =
          ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
              (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
            ∑ U : SimpleClasses C,
              classFuncChar ℂ C hcomm i (irredChar ℂ U) *
                classFuncChar ℂ C hcomm j (irredChar ℂ U.dual) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ ↦ by ring
    change ∑ U : SimpleClasses C, M i U * N U j = _
    dsimp only [M, N]
    rw [hsum_eq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have horth : ∑ U : SimpleClasses C,
          classFuncChar ℂ C hcomm i (irredChar ℂ U) *
            classFuncChar ℂ C hcomm i (irredChar ℂ U.dual) =
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) :=
        (eq_div_iff hfp_pos).mpr (by rw [mul_comm]; exact h2)
      rw [horth, div_mul_div_cancel₀ hgd_ne, div_self hfp_pos]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at h2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have horth : ∑ U : SimpleClasses C,
          classFuncChar ℂ C hcomm i (irredChar ℂ U) *
            classFuncChar ℂ C hcomm j (irredChar ℂ U.dual) = 0 :=
        mul_left_cancel₀ hfp_pos (by simpa [mul_zero] using h2)
      rw [horth, mul_zero]
  have hcard : Fintype.card (ConjClassIndex ℂ C) = Fintype.card (SimpleClasses C) := by
    rw [← Module.finrank_eq_card_basis (primClassIdemBasis ℂ C hcomm),
      Module.finrank_eq_card_basis (irredCharBasis ℂ C)]
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard).some).mp hMN
  have hST := congrArg (fun A : Matrix (SimpleClasses C) (SimpleClasses C) ℂ ↦ A S T) hNM
  rw [Matrix.mul_apply, Matrix.one_apply] at hST
  have hre :
      ∑ j : ConjClassIndex ℂ C,
          (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
            (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
            classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) *
            classFuncChar ℂ C hcomm j (irredChar ℂ T) =
        ∑ j : ConjClassIndex ℂ C, N S j * M j T := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M, N]; ring
  rw [hre, hST]

/-- Sum of Frobenius–Perron dimensions of all conjugacy classes equals `FPdim(C)`. -/
theorem sum_frobeniusPerronDim_conjClass
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    ∑ j : ConjClassIndex ℂ C, TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C := by
  classical
  let u := SimpleClasses.classOf (𝟙_ C)
  have h1 := sum_conjClassDim_div_globalDim_mul_classFuncChar_mul hcomm hpos u u
  have hdual : u.dual = u :=
    (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
      ⟨SimpleClasses.dualReprIso u ≪≫ Center.unitClassReprRightDualIso ≪≫
        (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  have hu : irredChar ℂ u = 1 := irredChar_unit ℂ
  simp only [hdual, hu, map_one, mul_one, ↓reduceIte] at h1
  rw [← Finset.sum_div] at h1
  have hgd_ne : (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hC : ∑ j : ConjClassIndex ℂ C, (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) =
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) :=
    (div_eq_one_iff_eq hgd_ne).mp h1
  exact Complex.ofReal_injective (by simpa using hC)

end FirstOrthogonality

section HaradaSection

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

section HaradaPrivateHelpers

variable [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]

private lemma exists_pos_nat_of_fixed_field {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    [IsGalois ℚ E] {x : ℝ} (hpos : 0 < x) (hxE : (x : ℂ) ∈ E) (hint : _root_.IsIntegral ℤ (x : ℂ))
    (hfix : ∀ σ : E ≃ₐ[ℚ] E, σ ⟨(x : ℂ), hxE⟩ = ⟨(x : ℂ), hxE⟩) :
    ∃ n : ℕ, 0 < n ∧ x = (n : ℝ) := by
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨(x : ℂ), hxE⟩ : E)).mpr hfix
  have h1 := congrArg E.val hq; rw [AlgHom.commutes] at h1
  have hqC : (q : ℂ) = (x : ℂ) := by simpa [IntermediateField.coe_val] using h1
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_ratCast_iff (R := ℤ) (K := ℂ)).mp (hqC ▸ hint))
  have hreal : x = (z : ℝ) := Complex.ofReal_injective (by rw [← hqC, ← hz]; simp)
  have hzpos : (0 : ℤ) < z := by exact_mod_cast (hreal ▸ hpos)
  exact ⟨z.toNat, by omega, by rw [hreal]; exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm⟩

private lemma exists_int_of_fixed_field {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    [IsGalois ℚ E] {x : ℂ} (hxE : x ∈ E) (hint : _root_.IsIntegral ℤ x)
    (hfix : ∀ σ : E ≃ₐ[ℚ] E, σ ⟨x, hxE⟩ = ⟨x, hxE⟩) :
    ∃ z : ℤ, x = (z : ℂ) := by
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨x, hxE⟩ : E)).mpr hfix
  have h1 := congrArg E.val hq; rw [AlgHom.commutes] at h1
  have hqC : (q : ℂ) = x := by simpa [IntermediateField.coe_val] using h1
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_ratCast_iff (R := ℤ) (K := ℂ)).mp (hqC ▸ hint))
  exact ⟨z, hqC.symm.trans (by exact_mod_cast hz.symm)⟩

private def classFunctionsAlgHomOfSplitK0RingHom (ψ : SplitK0.{w'} C →+* ℂ) :
    ClassFunctions ℂ C →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap
    ((irredCharBasis ℂ C).constr ℂ fun S ↦ ψ (SplitK0.simpleBasis C S))
    (by
      rw [← irredChar_unit, ← irredCharBasis_apply ℂ (SimpleClasses.classOf (𝟙_ C)),
        Module.Basis.constr_basis, ← SplitK0.one_eq_simpleBasis, map_one])
    (by
      have hbilin : LinearMap.compr₂ (LinearMap.mul ℂ (ClassFunctions ℂ C))
            ((irredCharBasis ℂ C).constr ℂ fun S ↦ ψ (SplitK0.simpleBasis C S)) =
          LinearMap.compl₁₂ (LinearMap.mul ℂ ℂ)
            ((irredCharBasis ℂ C).constr ℂ fun S ↦ ψ (SplitK0.simpleBasis C S))
            ((irredCharBasis ℂ C).constr ℂ fun S ↦ ψ (SplitK0.simpleBasis C S)) := by
        refine (irredCharBasis ℂ C).ext fun S ↦ (irredCharBasis ℂ C).ext fun T ↦ ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          irredCharBasis_apply]
        rw [irredChar_mul, map_sum]
        have hK0 := congrArg ψ (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)
        simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast] at hK0
        rw [← irredCharBasis_apply ℂ S, ← irredCharBasis_apply ℂ T, Module.Basis.constr_basis,
          Module.Basis.constr_basis, hK0]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← irredCharBasis_apply ℂ U, Module.Basis.constr_basis]
      exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y)

omit [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))] in
private lemma classFunctionsAlgHomOfSplitK0RingHom_irredChar (ψ : SplitK0.{w'} C →+* ℂ)
    (S : SimpleClasses C) :
    classFunctionsAlgHomOfSplitK0RingHom ψ (irredChar ℂ S) = ψ (SplitK0.simpleBasis C S) := by
  change ((irredCharBasis ℂ C).constr ℂ _) (irredChar ℂ S) = _
  rw [← irredCharBasis_apply ℂ S, Module.Basis.constr_basis]

private lemma isIntegral_classFuncChar_irredChar
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (j : ConjClassIndex ℂ C) (S : SimpleClasses C) :
    _root_.IsIntegral ℤ (classFuncChar ℂ C hcomm j (irredChar ℂ S)) := by
  let eK0 := splitK0ScalarAlgEquiv ℂ C
  let ψ : SplitK0.{w'} C →+* ℂ :=
    { toFun := fun x ↦ classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] x))
      map_one' := by rw [← Algebra.TensorProduct.one_def, map_one, map_one]
      map_mul' := fun x y ↦ by
        conv_lhs => rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
        rw [map_mul, map_mul]
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add] }
  have hS : ψ (SplitK0.simpleBasis C S) = classFuncChar ℂ C hcomm j (irredChar ℂ S) := by
    change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.simpleBasis C S)) = _
    rw [SplitK0.simpleBasis_apply, splitK0ScalarAlgEquiv_tmul_of_repr]
  rw [← hS]
  exact SplitK0.isIntegral_ringHom_apply ψ (SplitK0.simpleBasis C S)

private lemma galois_conjClass_perm
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    ∃ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E) (_ : IsGalois ℚ E)
      (charE : ConjClassIndex ℂ C → SimpleClasses C → E),
      (∀ j S, ((charE j S : E) : ℂ) = classFuncChar ℂ C hcomm j (irredChar ℂ S)) ∧
      (∀ σ : E ≃ₐ[ℚ] E, ∃ τ : Equiv.Perm (ConjClassIndex ℂ C),
        ∀ j S, σ (charE j S) = charE (τ j) S) := by
  classical
  let s : Set ℂ := Set.range fun p : ConjClassIndex ℂ C × SimpleClasses C ↦
    classFuncChar ℂ C hcomm p.1 (irredChar ℂ p.2)
  have _ : Finite s := (Set.finite_range _).to_subtype
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ s
  have _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨⟨j, S⟩, rfl⟩
    exact (isIntegral_classFuncChar_irredChar hcomm j S).tower_top
  let E : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ K ℂ
  have hE_fd : FiniteDimensional ℚ E := normalClosure.is_finiteDimensional ℚ K ℂ
  have _ : Normal ℚ E := ((Algebra.IsAlgebraic.of_finite ℚ K).isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _).normal
  have _ : Algebra.IsSeparable ℚ E := Algebra.IsSeparable.of_integral ℚ E
  have hE_gal : IsGalois ℚ E := ⟨⟩
  have hmem (j : ConjClassIndex ℂ C) (S : SimpleClasses C) :
      classFuncChar ℂ C hcomm j (irredChar ℂ S) ∈ E :=
    IntermediateField.le_normalClosure K (IntermediateField.subset_adjoin ℚ s ⟨(j, S), rfl⟩)
  let charE (j : ConjClassIndex ℂ C) (S : SimpleClasses C) : E :=
    ⟨classFuncChar ℂ C hcomm j (irredChar ℂ S), hmem j S⟩
  let eK0 := splitK0ScalarAlgEquiv ℂ C
  let splitRing (j : ConjClassIndex ℂ C) : SplitK0.{w'} C →+* E :=
    { toFun := fun x ↦ ⟨classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] x)), by
        rw [← (SplitK0.simpleBasis C).sum_repr x, TensorProduct.tmul_sum, map_sum, map_sum]
        refine sum_mem fun S _ ↦ ?_
        have hterm : eK0 (1 ⊗ₜ[ℤ] (((SplitK0.simpleBasis C).repr x S) •
            SplitK0.simpleBasis C S)) =
            ((SplitK0.simpleBasis C).repr x S : ℂ) • irredChar ℂ S := by
          rw [TensorProduct.tmul_smul, map_zsmul, SplitK0.simpleBasis_apply,
            splitK0ScalarAlgEquiv_tmul_of_repr, ← Int.cast_smul_eq_zsmul ℂ]
        rw [hterm, map_smul, smul_eq_mul]
        exact mul_mem (intCast_mem E _) (hmem j S)⟩
      map_one' := Subtype.ext <| by
        change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] 1)) = 1
        rw [← Algebra.TensorProduct.one_def, map_one, map_one]
      map_mul' := fun x y ↦ Subtype.ext <| by
        change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] (x * y))) = _
        conv_lhs => rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
        rfl
      map_zero' := Subtype.ext <| by
        change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] 0)) = 0
        rw [TensorProduct.tmul_zero, map_zero, map_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] (x + y))) = _
        rw [TensorProduct.tmul_add, map_add, map_add]
        rfl }
  have hsplit_basis (j : ConjClassIndex ℂ C) (S : SimpleClasses C) :
      splitRing j (SplitK0.simpleBasis C S) = charE j S := Subtype.ext <| by
    change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.simpleBasis C S)) = _
    rw [SplitK0.simpleBasis_apply, splitK0ScalarAlgEquiv_tmul_of_repr]
  refine ⟨E, hE_fd, hE_gal, charE, fun _ _ ↦ rfl, fun σ ↦ ?_⟩
  let fσ (j : ConjClassIndex ℂ C) : ConjClassIndex ℂ C :=
    (existsUnique_conjClassIndex_of_algHom ℂ C hcomm
      (classFunctionsAlgHomOfSplitK0RingHom ((E.val.toRingHom.comp σ.toRingHom).comp
        (splitRing j)))).choose
  have hfσ_eq (j : ConjClassIndex ℂ C) (S : SimpleClasses C) :
      σ (charE j S) = charE (fσ j) S := Subtype.ext <| by
    have hu := (existsUnique_conjClassIndex_of_algHom ℂ C hcomm
      (classFunctionsAlgHomOfSplitK0RingHom ((E.val.toRingHom.comp σ.toRingHom).comp
        (splitRing j)))).choose_spec.1
    have hval := DFunLike.congr_fun hu (irredChar ℂ S)
    rw [classFunctionsAlgHomOfSplitK0RingHom_irredChar, RingHom.comp_apply, RingHom.comp_apply,
      hsplit_basis] at hval
    exact hval
  have hfσ_inj : Function.Injective fσ := fun j₁ j₂ h ↦ by
    have hch : classFuncChar ℂ C hcomm j₁ = classFuncChar ℂ C hcomm j₂ := by
      apply AlgHom.toLinearMap_injective
      refine (irredCharBasis ℂ C).ext fun S ↦ ?_
      simp only [AlgHom.toLinearMap_apply, irredCharBasis_apply]
      have heq := congrArg σ.symm (((hfσ_eq j₁ S).trans (congrArg (charE · S) h)).trans
        (hfσ_eq j₂ S).symm)
      rw [σ.symm_apply_apply, σ.symm_apply_apply] at heq
      exact congrArg Subtype.val heq
    have hu := existsUnique_conjClassIndex_of_algHom ℂ C hcomm (classFuncChar ℂ C hcomm j₁)
    exact (hu.unique rfl hch)
  exact ⟨Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj), hfσ_eq⟩

private lemma prod_classFuncChar_of_isWeaklyIntegral
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (S : SimpleClasses C) :
    (¬ IsInvertibleSimpleClass.{w'} ℂ S →
      ∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S) = 0) ∧
    (IsInvertibleSimpleClass.{w'} ℂ S →
      ∃ z : ℤ, (z = 1 ∨ z = -1) ∧
        ∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S) = (z : ℂ)) := by
  classical
  obtain ⟨E, hE_fd, hE_gal, charE, hcharE, hgal⟩ := galois_conjClass_perm hcomm
  let _ := hE_fd; let _ := hE_gal
  have hn_ex (j : ConjClassIndex ℂ C) :=
    exists_pos_nat_eq_frobeniusPerronDim_conjClass hWI j
  let n : ConjClassIndex ℂ C → ℕ := fun j ↦ (hn_ex j).choose
  have hn_pos (j : ConjClassIndex ℂ C) : 0 < n j := (hn_ex j).choose_spec.1
  have hn_eq (j : ConjClassIndex ℂ C) :
      TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 = (n j : ℝ) := (hn_ex j).choose_spec.2
  let N : ℕ := hWI.fpDimNat
  have hN_pos : 0 < N := hWI.fpDimNat_pos
  have hN_eq : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = (N : ℝ) := hWI.fpDimNat_spec
  have hN_div_eq (j : ConjClassIndex ℂ C) :
      ((N : ℝ) / (n j : ℝ) : ℂ) =
        ∑ T : SimpleClasses C,
          classFuncChar ℂ C hcomm j (irredChar ℂ T) *
            classFuncChar ℂ C hcomm j (irredChar ℂ T.dual) := by
    have hdiv := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcomm hpos j
    rw [hN_eq, hn_eq] at hdiv
    have hC := congrArg (Complex.ofReal : ℝ → ℂ) hdiv
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Complex.ofReal_sum] at hC
    refine hC.trans (Finset.sum_congr rfl fun T _ ↦ ?_)
    symm
    rw [classFuncChar_dual_irredChar, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hpi_mem : (∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S)) ∈ E := by
    have heq : ∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S) =
        ((∏ j : ConjClassIndex ℂ C, charE j S : E) : ℂ) := by
      push_cast; exact Finset.prod_congr rfl fun j _ ↦ (hcharE j S).symm
    rw [heq]; exact (∏ j, charE j S).2
  have hpi_int : _root_.IsIntegral ℤ
      (∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S)) :=
    Finset.prod_induction _ (fun x : ℂ ↦ _root_.IsIntegral ℤ x) (fun _ _ a b ↦ a.mul b)
      isIntegral_one fun j _ ↦ isIntegral_classFuncChar_irredChar hcomm j S
  have hpi_fix : ∀ σ : E ≃ₐ[ℚ] E,
      σ ⟨∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S), hpi_mem⟩ =
        ⟨∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S), hpi_mem⟩ := by
    intro σ
    obtain ⟨τ, hτ⟩ := hgal σ
    apply Subtype.ext
    have hin : (⟨∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S),
        hpi_mem⟩ : E) = ∏ j : ConjClassIndex ℂ C, charE j S := by
      apply Subtype.ext; push_cast
      exact Finset.prod_congr rfl fun j _ ↦ (hcharE j S).symm
    rw [hin, map_prod]
    simp_rw [hτ]
    rw [Equiv.prod_comp τ (fun j ↦ charE j S)]
  obtain ⟨zπ, hzπ⟩ := exists_int_of_fixed_field hpi_mem hpi_int hpi_fix
  constructor
  · intro hnot
    by_contra hnz
    have hgt : 1 < TauCeti.frobeniusPerronDim.{w'} ℂ S.repr := by
      have hge := one_le_frobeniusPerronDim ℂ (Simple.not_isZero S.repr)
      exact lt_of_le_of_ne hge fun heq ↦ hnot ((isInvertibleSimpleClass_iff _ _).mpr heq.symm)
    have hj_nz (j : ConjClassIndex ℂ C) : classFuncChar ℂ C hcomm j (irredChar ℂ S) ≠ 0 :=
      fun h0 ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    let Q : ℝ := ∏ j : ConjClassIndex ℂ C,
      (‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2) ^ (n j)
    have hQ_pos : 0 < Q :=
      Finset.prod_pos fun j _ ↦ pow_pos (pow_pos (norm_pos_iff.mpr (hj_nz j)) 2) (n j)
    have hQ_C : (Q : ℂ) = ∏ j : ConjClassIndex ℂ C,
        (classFuncChar ℂ C hcomm j (irredChar ℂ S) *
          classFuncChar ℂ C hcomm j (irredChar ℂ S.dual)) ^ (n j) := by
      dsimp only [Q]; push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      rw [classFuncChar_dual_irredChar, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hQ_mem : (Q : ℂ) ∈ E := by
      rw [hQ_C]
      have heq : ∏ j : ConjClassIndex ℂ C,
            (classFuncChar ℂ C hcomm j (irredChar ℂ S) *
              classFuncChar ℂ C hcomm j (irredChar ℂ S.dual)) ^ (n j) =
          ((∏ j : ConjClassIndex ℂ C, (charE j S * charE j S.dual) ^ (n j) : E) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hcharE j S, hcharE j S.dual]
      rw [heq]; exact (∏ j, (charE j S * charE j S.dual) ^ (n j)).2
    have hQ_int : _root_.IsIntegral ℤ (Q : ℂ) := by
      rw [hQ_C]
      refine Finset.prod_induction _ (fun x : ℂ ↦ _root_.IsIntegral ℤ x) (fun _ _ a b ↦ a.mul b)
        isIntegral_one fun j _ ↦ ?_
      exact ((isIntegral_classFuncChar_irredChar hcomm j S).mul
        (isIntegral_classFuncChar_irredChar hcomm j S.dual)).pow (n j)
    have hQ_fix : ∀ σ : E ≃ₐ[ℚ] E, σ ⟨(Q : ℂ), hQ_mem⟩ = ⟨(Q : ℂ), hQ_mem⟩ := by
      intro σ
      obtain ⟨τ, hτ⟩ := hgal σ
      have hn_τ (j : ConjClassIndex ℂ C) : n (τ j) = n j := by
        have hLHS_mem : ((N : ℂ) / (n j : ℂ)) ∈ E := by
          rw [show ((N : ℂ) / (n j : ℂ)) = ((N : ℝ) / (n j : ℝ) : ℂ) by push_cast; rfl,
            hN_div_eq]
          refine sum_mem fun T _ ↦ mul_mem (by rw [← hcharE j T]; exact (charE j T).2)
            (by rw [← hcharE j T.dual]; exact (charE j T.dual).2)
        have hLHS_E : (⟨((N : ℂ) / (n j : ℂ)), hLHS_mem⟩ : E) =
            ∑ T : SimpleClasses C, charE j T * charE j T.dual := Subtype.ext <| by
          push_cast
          have h1 := hN_div_eq j
          push_cast at h1
          rw [h1]; refine Finset.sum_congr rfl fun T _ ↦ by rw [hcharE j T, hcharE j T.dual]
        have hfix_q : σ ⟨((N : ℂ) / (n j : ℂ)), hLHS_mem⟩ =
            ⟨((N : ℂ) / (n j : ℂ)), hLHS_mem⟩ := by
          have hq : (⟨((N : ℂ) / (n j : ℂ)), hLHS_mem⟩ : E) =
              algebraMap ℚ E ((N : ℚ) / (n j : ℚ)) :=
            Subtype.ext <| by simp
          rw [hq, σ.commutes]
        have happ := congrArg (fun x : E ↦ (x : ℂ)) (hfix_q.symm.trans (congrArg σ hLHS_E))
        rw [map_sum] at happ
        simp_rw [map_mul, hτ] at happ
        have hsum_τ : ((∑ T : SimpleClasses C, charE (τ j) T * charE (τ j) T.dual : E) : ℂ) =
            ((N : ℂ) / (n (τ j) : ℂ)) := by
          push_cast
          have h1 := (hN_div_eq (τ j)).symm
          push_cast at h1
          refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans h1
          rw [hcharE (τ j) T, hcharE (τ j) T.dual]
        rw [hsum_τ] at happ
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hj_ne : (n j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
        have hτj_ne : (n (τ j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos (τ j)).ne'
        have heq_C : (n (τ j) : ℂ) = (n j : ℂ) := by
          rw [div_eq_div_iff hj_ne hτj_ne] at happ
          exact mul_left_cancel₀ hN_ne happ
        exact_mod_cast heq_C
      apply Subtype.ext
      have hQE : (⟨(Q : ℂ), hQ_mem⟩ : E) =
          ∏ j : ConjClassIndex ℂ C, (charE j S * charE j S.dual) ^ (n j) := by
        apply Subtype.ext
        refine hQ_C.trans (by
          push_cast; exact Finset.prod_congr rfl fun j _ ↦ by rw [hcharE, hcharE])
      rw [hQE, map_prod]
      have hterm_eq (j : ConjClassIndex ℂ C) :
          σ ((charE j S * charE j S.dual) ^ (n j)) =
            (charE (τ j) S * charE (τ j) S.dual) ^ (n (τ j)) := by
        rw [map_pow, map_mul, hτ j S, hτ j S.dual, hn_τ j]
      simp_rw [hterm_eq]
      rw [Equiv.prod_comp τ (fun j ↦ (charE j S * charE j S.dual) ^ (n j))]
    obtain ⟨qNat, hqNat_pos, hqNat_eq⟩ := exists_pos_nat_of_fixed_field hQ_pos hQ_mem hQ_int hQ_fix
    have hQ_ge_one : (1 : ℝ) ≤ Q := by
      rw [hqNat_eq]; exact_mod_cast hqNat_pos
    let w : ConjClassIndex ℂ C → ℝ := fun j ↦ (n j : ℝ) / (N : ℝ)
    let z : ConjClassIndex ℂ C → ℝ := fun j ↦ ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2
    have hw_pos : ∀ j ∈ (Finset.univ : Finset (ConjClassIndex ℂ C)), 0 < w j := fun j _ ↦
      div_pos (Nat.cast_pos.mpr (hn_pos j)) (Nat.cast_pos.mpr hN_pos)
    have hw_sum : ∑ j : ConjClassIndex ℂ C, w j = 1 := by
      have hsum := sum_frobeniusPerronDim_conjClass hcomm hpos
      simp_rw [hn_eq] at hsum
      rw [hN_eq] at hsum
      rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hN_pos.ne')]
      exact_mod_cast hsum
    have hz_nonneg : ∀ j ∈ (Finset.univ : Finset (ConjClassIndex ℂ C)), 0 ≤ z j := fun j _ ↦
      sq_nonneg _
    have ham_sum : ∑ j : ConjClassIndex ℂ C, w j * z j = 1 := by
      have h1 := sum_conjClassDim_div_globalDim_mul_classFuncChar_mul hcomm hpos S S
      simp only [↓reduceIte] at h1
      have hC : ((∑ j : ConjClassIndex ℂ C, w j * z j : ℝ) : ℂ) = (1 : ℂ) := by
        rw [Complex.ofReal_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
        dsimp only [w, z]
        have hmul_dual : (‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℂ) =
            classFuncChar ℂ C hcomm j (irredChar ℂ S) *
              classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
          symm
          rw [classFuncChar_dual_irredChar, Complex.mul_conj]
        have hnr : ((n j : ℝ) : ℂ) = (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) := by
          rw [hn_eq]
        have hNr : ((N : ℝ) : ℂ) = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) := by
          rw [hN_eq]
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
        calc ((n j : ℂ) / (N : ℂ)) * ((‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ 2 : ℝ) : ℂ)
            = ((TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
                (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
                (classFuncChar ℂ C hcomm j (irredChar ℂ S) *
                  classFuncChar ℂ C hcomm j (irredChar ℂ S.dual)) := by
              rw [← Complex.ofReal_natCast (n j), ← Complex.ofReal_natCast N, hnr, hNr,
                Complex.ofReal_pow, hmul_dual]
          _ = _ := by ring
      exact Complex.ofReal_injective (by simpa using hC)
    have hgm_eq_Q : ∏ j : ConjClassIndex ℂ C, z j ^ w j = Q ^ ((N : ℝ)⁻¹) := by
      dsimp only [Q]
      rw [← Real.finsetProd_rpow Finset.univ (fun j ↦ z j ^ (n j))
        (fun j _ ↦ pow_nonneg (sq_nonneg _) _) ((N : ℝ)⁻¹)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (z j) (n j), ← Real.rpow_mul (sq_nonneg _), ← div_eq_mul_inv]
    have hgm_ge_one : 1 ≤ ∏ j : ConjClassIndex ℂ C, z j ^ w j := by
      rw [hgm_eq_Q]
      exact Real.one_le_rpow hQ_ge_one (inv_nonneg.mpr (Nat.cast_nonneg N))
    have hgm_le : ∏ j : ConjClassIndex ℂ C, z j ^ w j ≤ ∑ j : ConjClassIndex ℂ C, w j * z j :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ w z (fun j hj ↦ (hw_pos j hj).le)
        hw_sum hz_nonneg
    have heq_amgm : ∏ j : ConjClassIndex ℂ C, z j ^ w j = ∑ j : ConjClassIndex ℂ C, w j * z j :=
      le_antisymm hgm_le (by rw [ham_sum]; exact hgm_ge_one)
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w z hw_pos
      hw_sum hz_nonneg).mp heq_amgm
    have hj0 := hall (unitConjClassIndex ℂ C) (Finset.mem_univ _)
    rw [ham_sum] at hj0
    have hunit_val : classFuncChar ℂ C hcomm (unitConjClassIndex ℂ C) (irredChar ℂ S) =
        (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
      rw [classFuncChar_unitConjClassIndex_irredChar, rightDimScalar_eq_fpDim_simple hpos S]
    have hz0 : z (unitConjClassIndex ℂ C) = TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 := by
      dsimp only [z]
      rw [hunit_val, Complex.norm_real,
        Real.norm_of_nonneg (frobeniusPerronDim_pos_of_simple ℂ S.repr).le]
    nlinarith
  · intro hinv
    let gS : InvertibleSimpleClasses.{w'} ℂ C := ⟨S, hinv⟩
    let kInv := Fintype.card (InvertibleSimpleClasses.{w'} ℂ C)
    have hk_pos : 0 < kInv := Fintype.card_pos
    have hpow_one : gS ^ kInv = 1 := pow_card_eq_one
    have hj_norm (j : ConjClassIndex ℂ C) :
        ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ = 1 := by
      let eK0 := splitK0ScalarAlgEquiv ℂ C
      let ψ : SplitK0.{w'} C →+* ℂ :=
        { toFun := fun x ↦ classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] x))
          map_one' := by rw [← Algebra.TensorProduct.one_def, map_one, map_one]
          map_mul' := fun x y ↦ by
            conv_lhs => rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
            rw [map_mul, map_mul]
          map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]
          map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, map_add] }
      let φG : InvertibleSimpleClasses.{w'} ℂ C →* ℂˣ :=
        { toFun := fun g ↦ Units.mk0 (ψ (SplitK0.of g.1.repr)) <| fun h0 ↦ by
            have hinv_iso := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ g.1).mp g.2
            obtain ⟨e⟩ := hinv_iso
            have h1 : SplitK0.of g.1.repr * SplitK0.of g.1.reprᘁ = (1 : SplitK0.{w'} C) := by
              rw [SplitK0.of_mul_of, (SplitK0.of_eq_of_iff_nonempty_iso _ _).mpr ⟨e⟩,
                ← SplitK0.one_def]
            have hm := congrArg ψ h1
            rw [map_mul, map_one, h0, zero_mul] at hm
            exact zero_ne_one hm
          map_one' := Units.ext <| by
            change ψ (SplitK0.of (SimpleClasses.classOf (𝟙_ C)).repr) = 1
            rw [(SplitK0.of_eq_of_iff_nonempty_iso _ _).mpr ⟨SimpleClasses.classOfReprIso (𝟙_ C)⟩,
              ← SplitK0.one_def, map_one]
          map_mul' := fun a b ↦ Units.ext <| by
            change ψ (SplitK0.of (a * b).1.repr) =
              ψ (SplitK0.of a.1.repr) * ψ (SplitK0.of b.1.repr)
            rw [(SplitK0.of_eq_of_iff_nonempty_iso _ _).mpr
                ⟨invertibleSimpleClassesMulReprIso ℂ a b⟩,
              ← SplitK0.of_mul_of, map_mul] }
      have hpowC : (classFuncChar ℂ C hcomm j (irredChar ℂ S)) ^ kInv = 1 := by
        have h1 : (φG gS : ℂ) = classFuncChar ℂ C hcomm j (irredChar ℂ S) := by
          change classFuncChar ℂ C hcomm j (eK0 (1 ⊗ₜ[ℤ] SplitK0.of S.repr)) = _
          rw [splitK0ScalarAlgEquiv_tmul_of_repr]
        rw [← h1, ← Units.val_pow_eq_pow_val, ← map_pow, hpow_one, map_one, Units.val_one]
      have hnp : ‖classFuncChar ℂ C hcomm j (irredChar ℂ S)‖ ^ kInv = 1 := by
        rw [← norm_pow, hpowC, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk_pos.ne').mp hnp
    have hpi_norm : ‖(zπ : ℂ)‖ = 1 := by
      rw [← hzπ, norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ hj_norm j
    rw [Complex.norm_intCast] at hpi_norm
    have hpi_abs : |zπ| = 1 := by exact_mod_cast hpi_norm
    exact ⟨zπ, abs_eq (by norm_num) |>.mp hpi_abs, hzπ⟩

end HaradaPrivateHelpers

/-- **Linear Harada identity**: in a weakly integral pivotal fusion category over `ℂ` with
commutative `SplitK0` and canonical positive spherical pivotal structure
(`leftDim X = FPdim X • 𝟙`), `∏ j, FPdim(C^j)⁻¹ • C_j = ∑ S ∈ G(C), ε_S • E_S`
with `ε_S ∈ {1, -1}`. -/
theorem prod_invDim_smul_conjClassSum_eq_sum_sign_centralIdempotent
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    ∃ ε : SimpleClasses C → ℤ,
      (∀ S, ε S = 1 ∨ ε S = -1) ∧
      (∏ j : ConjClassIndex ℂ C,
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ)⁻¹ •
          conjClassSum ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos) hcomm j) =
        ∑ S : InvertibleSimpleClasses.{w'} ℂ C, (ε S.1 : ℂ) • centralIdempotent ℂ S.1 := by
  classical
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  let P : CentralElements ℂ C :=
    ∏ j : ConjClassIndex ℂ C,
      (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ)⁻¹ • conjClassSum ℂ C hdim hcomm j
  have hval (S : SimpleClasses C) :
      centralElementChar ℂ S P =
        (∏ j : ConjClassIndex ℂ C, classFuncChar ℂ C hcomm j (irredChar ℂ S)) /
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) ^
            (Fintype.card (ConjClassIndex ℂ C)) := by
    dsimp only [P]
    rw [map_prod]
    have hterm (j : ConjClassIndex ℂ C) :
        centralElementChar ℂ S
            ((TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ)⁻¹ •
              conjClassSum ℂ C hdim hcomm j) =
          classFuncChar ℂ C hcomm j (irredChar ℂ S) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
      rw [map_smul, centralElementChar_conjClassSum, leftDimScalar_eq_fpDim hpos j.1.repr.1,
        rightDimScalar_eq_fpDim_simple hpos S, smul_eq_mul]
      have hj_ne : (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr ?_
        rw [← Center.frobeniusPerronDim_center_eq_forget ℂ j.1.repr]
        exact (TauCeti.frobeniusPerronDim_pos_of_simple ℂ j.1.repr).ne'
      field_simp [hj_ne]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have hspec (S : SimpleClasses C) :
      (¬ IsInvertibleSimpleClass.{w'} ℂ S → centralElementChar ℂ S P = 0) ∧
      (IsInvertibleSimpleClass.{w'} ℂ S →
        ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ centralElementChar ℂ S P = (z : ℂ)) := by
    have hprod := prod_classFuncChar_of_isWeaklyIntegral hcomm hpos hWI S
    refine ⟨fun hnot ↦ ?_, fun hinv ↦ ?_⟩
    · rw [hval S, hprod.1 hnot, zero_div]
    · obtain ⟨z, hz, hz_eq⟩ := hprod.2 hinv
      refine ⟨z, hz, ?_⟩
      have hd1 : (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) = 1 := by
        rw [(isInvertibleSimpleClass_iff _ _).mp hinv, Complex.ofReal_one]
      rw [hval S, hz_eq, hd1, one_pow, div_one]
  choose ε' hε' using fun S : InvertibleSimpleClasses.{w'} ℂ C ↦ (hspec S.1).2 S.2
  let ε : SimpleClasses C → ℤ := fun S ↦
    if hS : IsInvertibleSimpleClass.{w'} ℂ S then ε' ⟨S, hS⟩ else 1
  refine ⟨ε, fun S ↦ ?_, ?_⟩
  · by_cases hS : IsInvertibleSimpleClass.{w'} ℂ S
    · simp only [ε, hS, ↓reduceDIte]; exact (hε' ⟨S, hS⟩).1
    · left; dsimp only [ε]; simp only [hS, ↓reduceDIte]
  · change P = _
    conv_lhs => rw [eq_sum_centralElementChar_smul ℂ P]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : SimpleClasses C ↦ IsInvertibleSimpleClass.{w'} ℂ S)]
    have hzero :
        ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ ¬ IsInvertibleSimpleClass.{w'} ℂ S),
            centralElementChar ℂ S P • centralIdempotent ℂ S = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        rw [(hspec S).1 (Finset.mem_filter.mp hS).2, zero_smul]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      fun S _ ↦ ?_
    simp only [ε, S.2, ↓reduceDIte, (hε' S).2]

/-- **Harada's identity** (`[Bur24, Theorem 1]`): in a weakly integral pivotal fusion category
over `ℂ` with commutative `SplitK0` and canonical positive spherical pivotal structure,
`(∏ j, FPdim(C^j)⁻¹ • C_j) ^ 2 = (FPdim(C_pt) / FPdim(C)) • ∑ j ∈ J_{C_pt}, C_j`. -/
theorem prod_invDim_smul_conjClassSum_sq
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w'} ℂ C)
    (∏ j : ConjClassIndex ℂ C,
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ)⁻¹ •
          conjClassSum ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos) hcomm j) ^ 2 =
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (pointedSubcatProp.{w'} ℂ C).FullSubcategory /
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) •
        ∑ j ∈ subcatSupport ℂ (pointedSubcatProp.{w'} ℂ C) hcomm,
          conjClassSum ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos) hcomm j := by
  classical
  let P_sub := pointedSubcatProp.{w'} ℂ C
  let _ := fullSubcategoryRigidCategory P_sub
  let _ := fullSubcategoryPivotalCategory P_sub
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  obtain ⟨ε, hε, hlin⟩ := prod_invDim_smul_conjClassSum_eq_sum_sign_centralIdempotent hcomm hpos hWI
  let lhsSum : CentralElements ℂ C :=
    ∑ S : InvertibleSimpleClasses.{w'} ℂ C, (ε S.1 : ℂ) • centralIdempotent ℂ S.1
  have hsq_lhs : lhsSum ^ 2 =
      ∑ S : InvertibleSimpleClasses.{w'} ℂ C, centralIdempotent ℂ S.1 := by
    dsimp only [lhsSum]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single S]
    · rw [smul_mul_smul_comm, centralIdempotent_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rcases hε S.1 with h1 | h1 <;> simp [h1]
    · intro T _ hTS
      rw [smul_mul_smul_comm, centralIdempotent_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hTS.symm, smul_zero]
    · intro habs; exact absurd hS habs
  rw [hlin, hsq_lhs]
  have hposD : ∀ Y : P_sub.FullSubcategory,
      TauCeti.leftDim Y = (TauCeti.frobeniusPerronDim.{w'} ℂ Y : ℂ) • 𝟙 (𝟙_ _) := fun Y ↦ by
    have hY_obj : TauCeti.leftDim Y.obj =
        (TauCeti.frobeniusPerronDim.{w'} ℂ Y.obj : ℂ) • 𝟙 (𝟙_ C) := hpos Y.obj
    have h_l : P_sub.ι.map (TauCeti.leftDim Y) = TauCeti.leftDim Y.obj :=
      leftDim_fullSubcategory P_sub Y
    apply P_sub.ι.map_injective
    rw [h_l, hY_obj, P_sub.ι.map_smul, frobeniusPerronDim_fullSubcategory_eq P_sub ℂ Y]
    rfl
  have _ : TauCeti.IsPseudoUnitary.{w'} P_sub.FullSubcategory :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun Y _ ↦ hposD Y
  have hdimD : TauCeti.globalDim P_sub.FullSubcategory ≠ 0 :=
    Center.globalDim_ne_zero_of_isPseudoUnitary
  have hgdD : Center.globalDimScalar ℂ P_sub.FullSubcategory =
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P_sub.FullSubcategory : ℂ) := by
    rw [Center.globalDimScalar_def, TauCeti.IsPseudoUnitary.globalDim_eq.{w'}]
    exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
  have hgdD_ne : (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P_sub.FullSubcategory : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  apply (shimizuFourier ℂ C hdim).injective
  rw [map_sum, map_smul, map_sum]
  have hfourier_lhs :
      ∑ S : InvertibleSimpleClasses.{w'} ℂ C,
          (shimizuFourier ℂ C hdim) (centralIdempotent ℂ S.1) =
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ •
          ∑ S : InvertibleSimpleClasses.{w'} ℂ C, irredChar ℂ S.1 := by
    have hterm (S : InvertibleSimpleClasses.{w'} ℂ C) :
        (shimizuFourier ℂ C hdim) (centralIdempotent ℂ S.1) =
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ • irredChar ℂ S.1.dual := by
      rw [shimizuFourier_apply, shimizuFourierMap_centralIdempotent,
        rightDimScalar_eq_fpDim_simple hpos S.1, globalDimScalar_eq_fpGlobalDim hpos,
        (isInvertibleSimpleClass_iff _ _).mp S.2, Complex.ofReal_one, one_div]
    simp_rw [hterm, ← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.inv (InvertibleSimpleClasses.{w'} ℂ C))
      fun S : InvertibleSimpleClasses.{w'} ℂ C ↦ irredChar ℂ S.1
  have hfourier_rhs :
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P_sub.FullSubcategory /
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) •
        ∑ j ∈ subcatSupport ℂ P_sub hcomm,
          (shimizuFourier ℂ C hdim) (conjClassSum ℂ C hdim hcomm j) =
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ •
          ∑ S : InvertibleSimpleClasses.{w'} ℂ C, irredChar ℂ S.1 := by
    have hfourier_conj (j : ConjClassIndex ℂ C) :
        (shimizuFourier ℂ C hdim) (conjClassSum ℂ C hdim hcomm j) =
          primClassIdem ℂ C hcomm j := by
      have hconj : conjClassSum ℂ C hdim hcomm j =
          ∑ S : SimpleClasses C,
            ((leftDimScalar ℂ j.1.repr.1 / rightDimScalar ℂ S.repr) *
              classFuncChar ℂ C hcomm j (irredChar ℂ S)) • centralIdempotent ℂ S := by
        conv_lhs => rw [eq_sum_centralElementChar_smul ℂ (conjClassSum ℂ C hdim hcomm j)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [centralElementChar_conjClassSum ℂ C hdim hcomm]
      rw [hconj, map_sum, primClassIdem_eq_sum_irredChar ℂ C hdim hcomm j]
      let dualEquiv : SimpleClasses C ≃ SimpleClasses C :=
        ⟨SimpleClasses.dual, SimpleClasses.dual, SimpleClasses.dual_dual, SimpleClasses.dual_dual⟩
      refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans
        (Equiv.sum_comp dualEquiv fun S : SimpleClasses C ↦
          (leftDimScalar ℂ j.1.repr.1 * classFuncChar ℂ C hcomm j (irredChar ℂ S.dual) /
            Center.globalDimScalar ℂ C) • irredChar ℂ S)
      rw [map_smul, shimizuFourier_apply, shimizuFourierMap_centralIdempotent, smul_smul]
      dsimp only [dualEquiv, Equiv.coe_fn_mk]
      rw [SimpleClasses.dual_dual]
      congr 1
      have hrd := rightDimScalar_ne_zero_of_simple ℂ S.repr
      field_simp [hrd]
    have hsum_cf :
        ∑ j ∈ subcatSupport ℂ P_sub hcomm,
            (shimizuFourier ℂ C hdim) (conjClassSum ℂ C hdim hcomm j) =
          cfResHom ℂ P_sub (normalizedCointegral ℂ P_sub.FullSubcategory) := by
      refine (Finset.sum_congr rfl fun j _ ↦ hfourier_conj j).trans
        (cfResHom_normalizedCointegral ℂ P_sub hdimD hcomm).symm
    rw [hsum_cf, normalizedCointegral_def, map_smul, smul_smul, hgdD,
      div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hgdD_ne, one_mul]
    congr 1
    have heq_sub :
        cfResHom ℂ P_sub
            (∑ T : SimpleClasses P_sub.FullSubcategory,
              leftDimScalar ℂ T.repr • irredChar ℂ T) =
          ∑ T : SimpleClasses P_sub.FullSubcategory,
            irredChar ℂ (simpleClassesFullSubcategoryEquiv P_sub T).1 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_smul]
      have hld : leftDimScalar ℂ T.repr = 1 := by
        rw [leftDimScalar_def, hposD T.repr]
        have hfp : TauCeti.frobeniusPerronDim.{w'} ℂ T.repr = 1 := by
          rw [frobeniusPerronDim_fullSubcategory_eq P_sub ℂ T.repr,
            frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso P_sub T).symm]
          exact (isInvertibleSimpleClass_iff _ _).mp
            ((simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv P_sub T).2)
        rw [hfp, Complex.ofReal_one]
        exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
      rw [hld, one_smul, cfResHom_irredChar]
    rw [heq_sub]
    let eInv : SimpleClasses P_sub.FullSubcategory ≃ InvertibleSimpleClasses.{w'} ℂ C :=
      (simpleClassesFullSubcategoryEquiv P_sub).trans
        (Equiv.subtypeEquivRight fun S ↦ by
          simp only [P_sub, pointedSubcatProp_def, simpleSetObjProp_repr_iff, Set.mem_ofPred_eq])
    exact Fintype.sum_equiv eInv _ (fun S : InvertibleSimpleClasses.{w'} ℂ C ↦ irredChar ℂ S.1)
      fun _ ↦ rfl
  exact hfourier_lhs.trans hfourier_rhs.symm

/-- Denominator-cleared form of Harada's identity:
`(∏ j, C_j) ^ 2 = ((∏ j, FPdim(C^j))^2 * FPdim(C_pt) / FPdim(C)) • ∑ j ∈ J_{C_pt}, C_j`. -/
theorem prod_conjClassSum_sq
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w'} ℂ C)
    (∏ j : ConjClassIndex ℂ C,
        conjClassSum ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos) hcomm j) ^ 2 =
      (((∏ j : ConjClassIndex ℂ C, TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1) ^ 2 *
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (pointedSubcatProp.{w'} ℂ C).FullSubcategory /
          TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℝ) : ℂ) •
        ∑ j ∈ subcatSupport ℂ (pointedSubcatProp.{w'} ℂ C) hcomm,
          conjClassSum ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos) hcomm j := by
  classical
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w'} ℂ C)
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  have hhar := prod_invDim_smul_conjClassSum_sq hcomm hpos hWI
  let w : ℝ := ∏ j : ConjClassIndex ℂ C, TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1
  have hw_pos : 0 < w := Finset.prod_pos fun j _ ↦ by
    rw [← Center.frobeniusPerronDim_center_eq_forget ℂ j.1.repr]
    exact TauCeti.frobeniusPerronDim_pos_of_simple ℂ j.1.repr
  have hwC : (w : ℂ) = ∏ j : ConjClassIndex ℂ C,
      (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) := by
    dsimp only [w]; push_cast; rfl
  have hprod_smul :
      ∏ j : ConjClassIndex ℂ C,
          (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ)⁻¹ •
            conjClassSum ℂ C hdim hcomm j =
        (w : ℂ)⁻¹ • ∏ j : ConjClassIndex ℂ C,
          conjClassSum ℂ C hdim hcomm j := by
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def]
    congr 1
    rw [Finset.prod_inv_distrib, ← hwC]
  rw [hprod_smul, smul_pow] at hhar
  have hmul := congrArg (((w : ℂ) ^ 2) • ·) hhar
  rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hw_pos.ne')),
    one_smul, smul_smul] at hmul
  refine hmul.trans (congrArg (· • _) ?_)
  push_cast
  have hw_C : (w : ℂ) = ∏ j : ConjClassIndex ℂ C,
      (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) := hwC
  rw [← hw_C, mul_div_assoc]

end HaradaSection

end CategoryTheory
