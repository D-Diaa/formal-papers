/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.VectorSchwartz
public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Continuous Sesquilinear Forms, Canonical Extensions, and Riesz Representation

Jointly continuous sesquilinear forms on Schwartz spaces `𝓢(E, F)` (`ℂ`-linear in the first slot
and conjugate-linear in the second slot), Hermitian symmetry, `L²` form norms, canonical extensions
via double Hermite expansions, Riesz representation on `L²(ℝ^d; K)`, and projective tensor lifting
to `𝓢(ℝ^{2d}, ℂ)`.

## Main declarations

- `PhaseSpace.ContSesqForm` (`mk'`, `ofBound`, `toLinearMap`, `ext`, `ext_iff`,
  `continuous_uncurry_iff_exists_seminorm_bound`, `exists_seminorm_bound`, `continuous_apply`,
  `continuous_left`, `continuous_right`, `compCLM`, `precompLeft`, `precompRight`, `commutator`,
  `postcomp`)
- `PhaseSpace.ContSesqForm.IsHermitian` (`isHermitian_def`, `isHermitian_iff`, `IsHermitian.add`,
  `IsHermitian.sub`, `IsHermitian.neg`, `IsHermitian.smul_real`, `IsHermitian.compCLM`,
  `IsHermitian.I_smul_commutator`)
- `PhaseSpace.ContSesqForm.lpNorm` (`lpNorm_def`, `enorm_apply_le_lpNorm`, `lpNorm_le_iff`,
  `lpNorm_lt_top_iff`, `lpNorm_zero`, `lpNorm_neg`, `lpNorm_add_le`, `lpNorm_sub_le`, `lpNorm_smul`,
  `lpNorm_postcomp_le`)
- `PhaseSpace.ContSesqForm.extendVec` (`extendVec_smulVec`, `eq_of_smulVec`,
  `extendVec_eq_of_smulVec`, `extendVec_compCLM_smulVec`, `extendVec_precompLeft_smulVec`,
  `extendVec_precompRight_smulVec`, `extendVec_commutator_smulVec`, `isHermitian_extendVec`,
  `lpNorm_le_lpNorm_extendVec`, `lpNorm_extendVec_le_of_finiteDimensional`,
  `lpNorm_extendVec_complex`)
- `PhaseSpace.ContSesqForm.lpBoundedCLM` (`inner_lpBoundedCLM`, `norm_lpBoundedCLM_le`,
  `norm_lpBoundedCLM_eq`, `isSelfAdjoint_lpBoundedCLM`, `lpBoundedCLM_unique`)
- `SchwartzMap.phaseTensorMul`, `SchwartzMap.seminorm_phaseTensorMul_le`,
  `PhaseSpace.ContSesqForm.liftTensor`, `PhaseSpace.ContSesqForm.liftTensor_phaseTensorMul`,
  `PhaseSpace.ContSesqForm.liftTensor_unique`, `PhaseSpace.ContSesqForm.innerForm_lp_witness`
-/

@[expose] public section

open Filter LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal SchwartzMap TensorProduct

/-! ### 1. Continuous sesquilinear forms on Schwartz space -/

namespace PhaseSpace

/-- A jointly continuous sesquilinear form on `𝓢(E, F)` with values in `G`: `ℂ`-linear in the
first slot and conjugate-linear in the second slot. -/
def ContSesqForm (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] : Type _ :=
  { A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G //
    Continuous (fun p : 𝓢(E, F) × 𝓢(E, F) ↦ A p.1 p.2) }

namespace ContSesqForm

section Basic
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]

/-- View a `ContSesqForm` as a two-argument map `𝓢(E, F) → 𝓢(E, F) → G`. -/
noncomputable instance : CoeFun (ContSesqForm E F G) (fun _ ↦ 𝓢(E, F) → 𝓢(E, F) → G) :=
  ⟨fun A φ ψ ↦ A.1 φ ψ⟩
/-- Extensionality for continuous sesquilinear forms. -/
@[ext] theorem ext {A B : ContSesqForm E F G} (h : ∀ φ ψ, A φ ψ = B φ ψ) : A = B :=
  Subtype.ext (LinearMap.ext fun φ ↦ LinearMap.ext fun ψ ↦ h φ ψ)

/-- Construct a `ContSesqForm` from a sesquilinear map and joint continuity. -/
noncomputable def mk' (A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G)
    (hcont : Continuous (fun p : 𝓢(E, F) × 𝓢(E, F) ↦ A p.1 p.2)) : ContSesqForm E F G :=
  ⟨A, hcont⟩

@[simp, grind =] theorem mk'_apply (A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G)
    (hcont : Continuous (fun p : 𝓢(E, F) × 𝓢(E, F) ↦ A p.1 p.2)) (φ ψ : 𝓢(E, F)) :
    mk' A hcont φ ψ = A φ ψ := rfl
/-- Joint continuity of evaluation `(φ, ψ) ↦ A φ ψ`. -/
@[fun_prop] theorem continuous_apply (A : ContSesqForm E F G) :
    Continuous (fun p : 𝓢(E, F) × 𝓢(E, F) ↦ A p.1 p.2) := A.2
/-- Continuity in the first (linear) argument. -/
@[fun_prop] theorem continuous_left (A : ContSesqForm E F G) (ψ : 𝓢(E, F)) :
    Continuous (fun φ ↦ A φ ψ) := A.continuous_apply.comp (continuous_id.prodMk continuous_const)
/-- Continuity in the second (conjugate-linear) argument. -/
@[fun_prop] theorem continuous_right (A : ContSesqForm E F G) (φ : 𝓢(E, F)) :
    Continuous (fun ψ ↦ A φ ψ) := A.continuous_apply.comp (continuous_const.prodMk continuous_id)

@[grind =] theorem map_add_left (A : ContSesqForm E F G) (φ₁ φ₂ ψ : 𝓢(E, F)) :
    A (φ₁ + φ₂) ψ = A φ₁ ψ + A φ₂ ψ := DFunLike.congr_fun (A.1.map_add φ₁ φ₂) ψ
@[grind =] theorem map_smul_left (A : ContSesqForm E F G) (c : ℂ) (φ ψ : 𝓢(E, F)) :
    A (c • φ) ψ = c • A φ ψ := DFunLike.congr_fun (A.1.map_smul c φ) ψ
@[grind =] theorem map_sub_left (A : ContSesqForm E F G) (φ₁ φ₂ ψ : 𝓢(E, F)) :
    A (φ₁ - φ₂) ψ = A φ₁ ψ - A φ₂ ψ := DFunLike.congr_fun (A.1.map_sub φ₁ φ₂) ψ
@[grind =] theorem map_neg_left (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    A (-φ) ψ = -A φ ψ := DFunLike.congr_fun (A.1.map_neg φ) ψ
@[grind =] theorem map_zero_left (A : ContSesqForm E F G) (ψ : 𝓢(E, F)) :
    A 0 ψ = 0 := DFunLike.congr_fun A.1.map_zero ψ
@[simp, grind =] theorem map_add_right (A : ContSesqForm E F G) (φ ψ₁ ψ₂ : 𝓢(E, F)) :
    A φ (ψ₁ + ψ₂) = A φ ψ₁ + A φ ψ₂ := (A.1 φ).map_add ψ₁ ψ₂
@[grind =] theorem map_smul_right (A : ContSesqForm E F G) (φ : 𝓢(E, F)) (c : ℂ)
    (ψ : 𝓢(E, F)) : A φ (c • ψ) = star c • A φ ψ := (A.1 φ).map_smulₛₗ c ψ
@[simp, grind =] theorem map_sub_right (A : ContSesqForm E F G) (φ ψ₁ ψ₂ : 𝓢(E, F)) :
    A φ (ψ₁ - ψ₂) = A φ ψ₁ - A φ ψ₂ := (A.1 φ).map_sub ψ₁ ψ₂
@[simp, grind =] theorem map_neg_right (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    A φ (-ψ) = -A φ ψ := (A.1 φ).map_neg ψ
@[simp, grind =] theorem map_zero_right (A : ContSesqForm E F G) (φ : 𝓢(E, F)) :
    A φ 0 = 0 := (A.1 φ).map_zero

/-- The zero continuous sesquilinear form. -/
noncomputable instance : Zero (ContSesqForm E F G) := ⟨⟨0, continuous_const⟩⟩
@[simp, grind =] theorem zero_apply (φ ψ : 𝓢(E, F)) : (0 : ContSesqForm E F G) φ ψ = 0 := rfl

section Algebraic
variable [IsTopologicalAddGroup G]
/-- Pointwise addition of continuous sesquilinear forms. -/
noncomputable instance : Add (ContSesqForm E F G) := ⟨fun A B ↦ ⟨A.1 + B.1, A.2.add B.2⟩⟩
/-- Pointwise negation of a continuous sesquilinear form. -/
noncomputable instance : Neg (ContSesqForm E F G) := ⟨fun A ↦ ⟨-A.1, A.2.neg⟩⟩
/-- Pointwise subtraction of continuous sesquilinear forms. -/
noncomputable instance : Sub (ContSesqForm E F G) := ⟨fun A B ↦ ⟨A.1 - B.1, A.2.sub B.2⟩⟩
@[simp, grind =] theorem add_apply (A B : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (A + B) φ ψ = A φ ψ + B φ ψ := rfl
@[simp, grind =] theorem neg_apply (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (-A) φ ψ = -A φ ψ := rfl
@[simp, grind =] theorem sub_apply (A B : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (A - B) φ ψ = A φ ψ - B φ ψ := rfl
/-- Additive commutative group structure on `ContSesqForm E F G`. -/
noncomputable instance : AddCommGroup (ContSesqForm E F G) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _; neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
end Algebraic

section ModuleComplex
variable [ContinuousConstSMul ℂ G]
/-- Complex scalar multiplication on `ContSesqForm E F G`. -/
noncomputable instance : SMul ℂ (ContSesqForm E F G) := ⟨fun c A ↦ ⟨c • A.1, A.2.const_smul c⟩⟩
@[simp, grind =] theorem smul_apply (c : ℂ) (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (c • A) φ ψ = c • A φ ψ := rfl
/-- Complex vector space structure on `ContSesqForm E F G`. -/
noncomputable instance [IsTopologicalAddGroup G] : Module ℂ (ContSesqForm E F G) where
  one_smul _ := ext fun _ _ ↦ one_smul ℂ _; mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero c := ext fun _ _ ↦ smul_zero c; smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_smul ℂ _
/-- Forget joint continuity and view a `ContSesqForm` as a sesquilinear map, `ℂ`-linearly. -/
noncomputable def toLinearMap [IsTopologicalAddGroup G] :
    ContSesqForm E F G →ₗ[ℂ] (𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G) where
  toFun A := A.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem toLinearMap_apply [IsTopologicalAddGroup G]
    (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) : A.toLinearMap φ ψ = A φ ψ := rfl
end ModuleComplex

section ModuleReal
variable [Module ℝ G] [SMulCommClass ℂ ℝ G] [ContinuousConstSMul ℝ G]
/-- Real scalar multiplication on `ContSesqForm E F G`. -/
noncomputable instance : SMul ℝ (ContSesqForm E F G) := ⟨fun r A ↦ ⟨r • A.1, A.2.const_smul r⟩⟩
@[simp, grind =] theorem real_smul_apply (r : ℝ) (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (r • A) φ ψ = r • A φ ψ := rfl
/-- Real vector space structure on `ContSesqForm E F G`. -/
noncomputable instance [IsTopologicalAddGroup G] : Module ℝ (ContSesqForm E F G) where
  one_smul _ := ext fun _ _ ↦ one_smul ℝ _; mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero r := ext fun _ _ ↦ smul_zero r; smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_smul ℝ _
/-- Compatibility between real and complex scalar actions on `ContSesqForm E F G`. -/
noncomputable instance [ContinuousConstSMul ℂ G] [IsScalarTower ℝ ℂ G] :
    IsScalarTower ℝ ℂ (ContSesqForm E F G) := ⟨fun r c A ↦ ext fun φ ψ ↦ smul_assoc r c (A φ ψ)⟩
end ModuleReal

/-- Simultaneous precomposition of both arguments of `A` by `T`. -/
noncomputable def compCLM (A : ContSesqForm E F G) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) :
    ContSesqForm E F G :=
  mk' { toFun := fun φ ↦ (A.1 (T φ)).comp T.toLinearMap, map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp }
    (A.continuous_apply.comp (T.continuous.prodMap T.continuous))
@[simp, grind =] theorem compCLM_apply (A : ContSesqForm E F G) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F))
    (φ ψ : 𝓢(E, F)) : A.compCLM T φ ψ = A (T φ) (T ψ) := rfl

/-- Precomposition of the first (linear) argument of `A` by `T`. -/
noncomputable def precompLeft (A : ContSesqForm E F G) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) :
    ContSesqForm E F G :=
  mk' (A.1.comp T.toLinearMap) (A.continuous_apply.comp (T.continuous.prodMap continuous_id))
@[simp, grind =] theorem precompLeft_apply (A : ContSesqForm E F G) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F))
    (φ ψ : 𝓢(E, F)) : A.precompLeft T φ ψ = A (T φ) ψ := rfl

/-- Precomposition of the second (conjugate-linear) argument of `A` by `T`. -/
noncomputable def precompRight (A : ContSesqForm E F G) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) :
    ContSesqForm E F G :=
  mk' { toFun := fun φ ↦ (A.1 φ).comp T.toLinearMap, map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp }
    (A.continuous_apply.comp (continuous_id.prodMap T.continuous))
@[simp, grind =] theorem precompRight_apply (A : ContSesqForm E F G)
    (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) (φ ψ : 𝓢(E, F)) : A.precompRight T φ ψ = A φ (T ψ) := rfl

/-- Form commutator `(φ, ψ) ↦ A φ (T ψ) - A (T φ) ψ`. -/
noncomputable def commutator [IsTopologicalAddGroup G] (A : ContSesqForm E F G)
    (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) : ContSesqForm E F G := A.precompRight T - A.precompLeft T
@[simp, grind =] theorem commutator_apply [IsTopologicalAddGroup G] (A : ContSesqForm E F G)
    (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) (φ ψ : 𝓢(E, F)) :
    A.commutator T φ ψ = A φ (T ψ) - A (T φ) ψ := rfl

/-- Postcomposition of `A` by `L : G →L[ℂ] G'`. -/
noncomputable def postcomp {G' : Type*} [AddCommGroup G'] [Module ℂ G'] [TopologicalSpace G']
    (A : ContSesqForm E F G) (L : G →L[ℂ] G') : ContSesqForm E F G' :=
  mk' { toFun := fun φ ↦ L.toLinearMap.comp (A.1 φ), map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp } (L.continuous.comp A.continuous_apply)
@[simp, grind =] theorem postcomp_apply {G' : Type*} [AddCommGroup G'] [Module ℂ G']
    [TopologicalSpace G'] (A : ContSesqForm E F G) (L : G →L[ℂ] G') (φ ψ : 𝓢(E, F)) :
    A.postcomp L φ ψ = L (A φ ψ) := rfl

end Basic

section SeminormBound
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G] [NormedSpace ℂ G]

private theorem sup_schwartzSeminormFamily_real_eq (s : Finset (ℕ × ℕ)) (f : 𝓢(E, F)) :
    (s.sup (schwartzSeminormFamily ℝ E F)) f = (s.sup (schwartzSeminormFamily ℂ E F)) f := by
  have hpt : ∀ k n : ℕ, SchwartzMap.seminorm ℝ k n f = SchwartzMap.seminorm ℂ k n f := fun k n ↦ by
    rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]
  refine le_antisymm ?_ ?_ <;> refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦ ?_
  · rw [SchwartzMap.schwartzSeminormFamily_apply, hpt]
    exact (Finset.le_sup (f := schwartzSeminormFamily ℂ E F) hp) f
  · rw [SchwartzMap.schwartzSeminormFamily_apply, ← hpt]
    exact (Finset.le_sup (f := schwartzSeminormFamily ℝ E F) hp) f

/-- A sesquilinear map into a seminormed complex space is jointly continuous iff it is bounded by a
finite supremum of Schwartz seminorms in each slot. -/
theorem continuous_uncurry_iff_exists_seminorm_bound (A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G) :
    Continuous (fun p : 𝓢(E, F) × 𝓢(E, F) ↦ A p.1 p.2) ↔
      ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ ψ : 𝓢(E, F), ‖A φ ψ‖ ≤ C *
        (s₁.sup (schwartzSeminormFamily ℂ E F)) φ * (s₂.sup (schwartzSeminormFamily ℂ E F)) ψ := by
  constructor
  · intro hcont
    let B : 𝓢(E, F) →ₗ[ℝ] 𝓢(E, F) →ₗ[ℝ] G :=
      { toFun := fun φ ↦
          { toFun := fun ψ ↦ A φ ψ, map_add' := fun ψ₁ ψ₂ ↦ (A φ).map_add ψ₁ ψ₂
            map_smul' := fun r ψ ↦ by
              change A φ ((r : ℝ) • ψ) = r • A φ ψ
              rw [show (r : ℝ) • ψ = (r : ℂ) • ψ from by ext x; simp, (A φ).map_smulₛₗ (r : ℂ) ψ]
              simp [Complex.conj_ofReal] }
        map_add' := fun φ₁ φ₂ ↦ by ext ψ; exact DFunLike.congr_fun (A.map_add φ₁ φ₂) ψ
        map_smul' := fun r φ ↦ by
          ext ψ; change A ((r : ℝ) • φ) ψ = r • A φ ψ
          rw [show (r : ℝ) • φ = (r : ℂ) • φ from by ext x; simp,
            DFunLike.congr_fun (A.map_smul (r : ℂ) φ) ψ]; simp }
    obtain ⟨s₁, s₂, C, hbound⟩ := TauCeti.exists_bilinearMap_seminorm_bound
      (schwartzSeminormFamily ℝ E F) (schwartzSeminormFamily ℝ E F)
      (schwartz_withSeminorms ℝ E F) (schwartz_withSeminorms ℝ E F)
      (normSeminorm ℝ G) continuous_norm B hcont
    refine ⟨s₁, s₂, (C : ℝ), C.coe_nonneg, fun φ ψ ↦ ?_⟩
    change ‖B φ ψ‖ ≤ _; simpa only [coe_normSeminorm, sup_schwartzSeminormFamily_real_eq] using
      hbound φ ψ
  · rintro ⟨s₁, s₂, C, _, hbound⟩
    let p := s₁.sup (schwartzSeminormFamily ℂ E F); let q := s₂.sup (schwartzSeminormFamily ℂ E F)
    have hp : Continuous p := (schwartz_withSeminorms ℂ E F).continuous_finsetSup_seminorm s₁
    have hq : Continuous q := (schwartz_withSeminorms ℂ E F).continuous_finsetSup_seminorm s₂
    rw [continuous_iff_continuousAt]; intro ⟨φ₀, ψ₀⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hrhs : Continuous fun z : 𝓢(E, F) × 𝓢(E, F) ↦
        C * p (z.1 - φ₀) * q (z.2 - ψ₀) + C * p (z.1 - φ₀) * q ψ₀ +
          C * p φ₀ * q (z.2 - ψ₀) := by fun_prop
    have hval0 : C * p (φ₀ - φ₀) * q (ψ₀ - ψ₀) + C * p (φ₀ - φ₀) * q ψ₀ +
        C * p φ₀ * q (ψ₀ - ψ₀) = 0 := by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hval0 ▸ hrhs.tendsto (φ₀, ψ₀)) (fun _ ↦ norm_nonneg _) fun z ↦ ?_
    rw [show A z.1 z.2 - A φ₀ ψ₀ = A (z.1 - φ₀) (z.2 - ψ₀) + A (z.1 - φ₀) ψ₀ + A φ₀ (z.2 - ψ₀)
      from by simp only [map_sub, LinearMap.sub_apply, (A φ₀).map_sub]; abel]
    calc ‖A (z.1 - φ₀) (z.2 - ψ₀) + A (z.1 - φ₀) ψ₀ + A φ₀ (z.2 - ψ₀)‖
        ≤ ‖A (z.1 - φ₀) (z.2 - ψ₀)‖ + ‖A (z.1 - φ₀) ψ₀‖ + ‖A φ₀ (z.2 - ψ₀)‖ := by
          grw [norm_add_le, norm_add_le]
      _ ≤ C * p (z.1 - φ₀) * q (z.2 - ψ₀) + C * p (z.1 - φ₀) * q ψ₀ +
            C * p φ₀ * q (z.2 - ψ₀) := by gcongr <;> exact hbound _ _

/-- Every continuous sesquilinear form on `𝓢(E, F)` admits a joint Schwartz seminorm bound. -/
theorem exists_seminorm_bound (A : ContSesqForm E F G) :
    ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ ψ : 𝓢(E, F), ‖A φ ψ‖ ≤ C *
      (s₁.sup (schwartzSeminormFamily ℂ E F)) φ * (s₂.sup (schwartzSeminormFamily ℂ E F)) ψ :=
  (continuous_uncurry_iff_exists_seminorm_bound A.1).mp A.continuous_apply

/-- Construct a `ContSesqForm` from a sesquilinear map and a joint Schwartz seminorm bound. -/
noncomputable def ofBound (A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G)
    (hbound : ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ ψ : 𝓢(E, F), ‖A φ ψ‖ ≤ C *
      (s₁.sup (schwartzSeminormFamily ℂ E F)) φ * (s₂.sup (schwartzSeminormFamily ℂ E F)) ψ) :
    ContSesqForm E F G := mk' A ((continuous_uncurry_iff_exists_seminorm_bound A).mpr hbound)

@[simp, grind =] theorem ofBound_apply (A : 𝓢(E, F) →ₗ[ℂ] 𝓢(E, F) →ₗ⋆[ℂ] G)
    (hbound : ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ ψ : 𝓢(E, F), ‖A φ ψ‖ ≤ C *
      (s₁.sup (schwartzSeminormFamily ℂ E F)) φ * (s₂.sup (schwartzSeminormFamily ℂ E F)) ψ)
    (φ ψ : 𝓢(E, F)) : ofBound A hbound φ ψ = A φ ψ := rfl
end SeminormBound

/-! ### 2. Hermitian symmetry and complex polarization -/

section Hermitian
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]

/-- A continuous sesquilinear form `A` is Hermitian if `IsSelfAdjoint (A ψ ψ)` for all `ψ`. -/
def IsHermitian [Star G] (A : ContSesqForm E F G) : Prop := ∀ ψ : 𝓢(E, F), IsSelfAdjoint (A ψ ψ)
theorem isHermitian_def [Star G] (A : ContSesqForm E F G) :
    A.IsHermitian ↔ ∀ ψ : 𝓢(E, F), IsSelfAdjoint (A ψ ψ) := Iff.rfl
/-- Simultaneous precomposition preserves Hermitian symmetry. -/
theorem IsHermitian.compCLM [Star G] {A : ContSesqForm E F G} (hA : A.IsHermitian)
    (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) : (A.compCLM T).IsHermitian := fun ψ ↦ hA (T ψ)

/-- Complex polarization identity expressing `4 • A φ ψ` via diagonal evaluations. -/
theorem polarization (A : ContSesqForm E F G) (φ ψ : 𝓢(E, F)) :
    (4 : ℂ) • A φ ψ = (A (φ + ψ) (φ + ψ) - A (φ - ψ) (φ - ψ)) +
      Complex.I • (A (φ + Complex.I • ψ) (φ + Complex.I • ψ) -
        A (φ - Complex.I • ψ) (φ - Complex.I • ψ)) := by
  have h1 : A (φ + ψ) (φ + ψ) - A (φ - ψ) (φ - ψ) = (A φ ψ + A φ ψ) + (A ψ φ + A ψ φ) := by
    simp only [map_add_left, map_add_right, map_sub_left, map_sub_right]; abel
  have h2 : A (φ + Complex.I • ψ) (φ + Complex.I • ψ) -
      A (φ - Complex.I • ψ) (φ - Complex.I • ψ) =
      -(Complex.I • (A φ ψ + A φ ψ)) + Complex.I • (A ψ φ + A ψ φ) := by
    simp only [map_add_left, map_add_right, map_sub_left, map_sub_right, map_smul_left,
      map_smul_right, Complex.star_def, Complex.conj_I, neg_smul, smul_add, smul_sub]; abel
  symm; rw [h1, h2, smul_add, smul_neg]
  simp_rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; abel

section StarAdd
variable [StarAddMonoid G] [IsTopologicalAddGroup G]
/-- Sum of Hermitian continuous sesquilinear forms is Hermitian. -/
theorem IsHermitian.add {A B : ContSesqForm E F G} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian := fun ψ ↦ (hA ψ).add (hB ψ)
/-- Difference of Hermitian continuous sesquilinear forms is Hermitian. -/
theorem IsHermitian.sub {A B : ContSesqForm E F G} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A - B).IsHermitian := fun ψ ↦ (hA ψ).sub (hB ψ)
/-- Negation of a Hermitian continuous sesquilinear form is Hermitian. -/
theorem IsHermitian.neg {A : ContSesqForm E F G} (hA : A.IsHermitian) : (-A).IsHermitian :=
  fun ψ ↦ (hA ψ).neg
end StarAdd

section StarModule
variable [StarAddMonoid G] [StarModule ℂ G]

/-- By complex polarization, a form is Hermitian iff `star (A φ ψ) = A ψ φ`. -/
theorem isHermitian_iff (A : ContSesqForm E F G) :
    A.IsHermitian ↔ ∀ φ ψ : 𝓢(E, F), star (A φ ψ) = A ψ φ := by
  refine ⟨fun hA φ ψ ↦ ?_, fun h ψ ↦ h ψ ψ⟩
  have hminus : A (ψ - φ) (ψ - φ) = A (φ - ψ) (φ - ψ) := by
    rw [← neg_sub φ ψ, map_neg_left, map_neg_right, neg_neg]
  have hIplus : A (ψ + Complex.I • φ) (ψ + Complex.I • φ) =
      A (φ - Complex.I • ψ) (φ - Complex.I • ψ) := by
    rw [show ψ + Complex.I • φ = Complex.I • (φ - Complex.I • ψ) from by
        simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm],
      map_smul_left, map_smul_right, smul_smul, Complex.star_def, Complex.conj_I,
      mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hIminus : A (ψ - Complex.I • φ) (ψ - Complex.I • φ) =
      A (φ + Complex.I • ψ) (φ + Complex.I • ψ) := by
    rw [show ψ - Complex.I • φ = (-Complex.I) • (φ + Complex.I • ψ) from by
        simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
          add_comm, sub_eq_add_neg],
      map_smul_left, map_smul_right, smul_smul, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h4 : (4 : ℂ) • star (A φ ψ) = (4 : ℂ) • A ψ φ := by
    calc (4 : ℂ) • star (A φ ψ) = star ((4 : ℂ) • A φ ψ) := by rw [star_smul]; simp
      _ = (star (A (φ + ψ) (φ + ψ)) - star (A (φ - ψ) (φ - ψ))) +
            (-Complex.I) • (star (A (φ + Complex.I • ψ) (φ + Complex.I • ψ)) -
              star (A (φ - Complex.I • ψ) (φ - Complex.I • ψ))) := by
            rw [A.polarization]
            simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I]
      _ = (4 : ℂ) • A ψ φ := by
            rw [(hA _).star_eq, (hA _).star_eq, (hA _).star_eq, (hA _).star_eq,
              add_comm φ ψ, ← hminus, ← hIplus, ← hIminus, neg_smul, ← smul_neg, neg_sub,
              ← A.polarization ψ φ]
  calc star (A φ ψ) = ((4 : ℂ)⁻¹ * (4 : ℂ)) • star (A φ ψ) := by norm_num
    _ = (4 : ℂ)⁻¹ • ((4 : ℂ) • A ψ φ) := by rw [mul_smul, h4]
    _ = A ψ φ := by rw [← mul_smul]; norm_num

/-- Real scalar multiple of a Hermitian continuous sesquilinear form is Hermitian. -/
theorem IsHermitian.smul_real [Module ℝ G] [SMulCommClass ℂ ℝ G] [ContinuousConstSMul ℝ G]
    [IsScalarTower ℝ ℂ G] {A : ContSesqForm E F G} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := fun ψ ↦ by
  rw [isSelfAdjoint_iff, real_smul_apply, ← algebraMap_smul ℂ r (A ψ ψ), star_smul,
    (hA ψ).star_eq, show (algebraMap ℝ ℂ r) = (r : ℂ) from rfl,
    Complex.star_def, Complex.conj_ofReal]

/-- Multiplying by `i` turns the commutator of a Hermitian form against `T` into a Hermitian
form. -/
theorem IsHermitian.I_smul_commutator [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]
    {A : ContSesqForm E F G} (hA : A.IsHermitian) (T : 𝓢(E, F) →L[ℂ] 𝓢(E, F)) :
    (Complex.I • A.commutator T).IsHermitian := fun ψ ↦ by
  rw [isSelfAdjoint_iff, smul_apply, commutator_apply, star_smul, star_sub,
    (isHermitian_iff A).mp hA ψ (T ψ), (isHermitian_iff A).mp hA (T ψ) ψ,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
end StarModule
end Hermitian

/-! ### 3. `L²` form norms -/

section LpNorm
variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [SeminormedAddCommGroup G] [NormedSpace ℂ G]

/-- The `L²` form norm of `A` on `𝓢(EuclideanSpace ℝ (Fin d), F)` in `ℝ≥0∞`. -/
noncomputable def lpNorm (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F),
    ‖A φ ψ‖ₑ ≤ c * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ *
      ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ }

theorem lpNorm_def (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    A.lpNorm = sInf { c : ℝ≥0∞ | ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F),
      ‖A φ ψ‖ₑ ≤ c * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ *
        ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ } := rfl

private theorem eq_zero_of_toLp_eq_zero {φ : 𝓢(EuclideanSpace ℝ (Fin d), F)}
    (h : φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) = 0) : φ = 0 :=
  SchwartzMap.injective_toLp 2 volume <| by
    simpa only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)] using
      h.trans (map_zero (SchwartzMap.toLpCLM ℂ F 2 volume)).symm

/-- Fundamental `L²`-form bound for `ContSesqForm.lpNorm`. -/
theorem enorm_apply_le_lpNorm (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    ‖A φ ψ‖ₑ ≤ A.lpNorm * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ *
      ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ := by
  let a : ℝ≥0∞ := ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ *
    ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ
  by_cases ha0 : a = 0
  · rcases mul_eq_zero.mp ha0 with hφ | hψ
    · simp [eq_zero_of_toLp_eq_zero (eNorm_eq_zero.mp hφ)]
    · simp [eq_zero_of_toLp_eq_zero (eNorm_eq_zero.mp hψ)]
  · have hatop : a ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
    have hdiv : ‖A φ ψ‖ₑ / a ≤ A.lpNorm := le_sInf fun c hc ↦
      (ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop)).mpr <| by
        simpa only [a, mul_assoc] using hc φ ψ
    calc ‖A φ ψ‖ₑ ≤ A.lpNorm * a := (ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop)).mp hdiv
      _ = A.lpNorm * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ := (mul_assoc _ _ _).symm

theorem lpNorm_le_iff (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) {c : ℝ≥0∞} :
    A.lpNorm ≤ c ↔ ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F),
      ‖A φ ψ‖ₑ ≤ c * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ *
        ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ :=
  ⟨fun h φ ψ ↦ (A.enorm_apply_le_lpNorm φ ψ).trans (by gcongr), fun h ↦ sInf_le h⟩

private theorem lpNorm_le_ofReal (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F),
      ‖A φ ψ‖ ≤ C * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ *
        ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖) :
    A.lpNorm ≤ ENNReal.ofReal C := A.lpNorm_le_iff.mpr fun φ ψ ↦ by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (mul_nonneg hC (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hbound φ ψ)

private theorem norm_apply_le_of_lpNorm_lt_top (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G)
    (hlt : A.lpNorm < ⊤) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    ‖A φ ψ‖ ≤ A.lpNorm.toReal * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ *
      ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  simpa only [ofReal_norm] using A.enorm_apply_le_lpNorm φ ψ

theorem lpNorm_lt_top_iff (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    A.lpNorm < ⊤ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), F),
      ‖A φ ψ‖ ≤ C * ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ *
        ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ :=
  ⟨fun hlt ↦ ⟨A.lpNorm.toReal, ENNReal.toReal_nonneg, A.norm_apply_le_of_lpNorm_lt_top hlt⟩,
    fun ⟨_, hC, hb⟩ ↦ (A.lpNorm_le_ofReal hC hb).trans_lt ENNReal.ofReal_lt_top⟩

@[simp, grind =] theorem lpNorm_zero :
    (0 : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G).lpNorm = 0 :=
  le_antisymm (lpNorm_le_iff _ |>.mpr fun _ _ ↦ by simp) (by positivity)
@[simp, grind =] theorem lpNorm_neg (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    (-A).lpNorm = A.lpNorm := by simp [lpNorm_def]

/-- Triangle inequality for `ContSesqForm.lpNorm`. -/
theorem lpNorm_add_le (A B : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    (A + B).lpNorm ≤ A.lpNorm + B.lpNorm := lpNorm_le_iff _ |>.mpr fun φ ψ ↦ by
  calc ‖(A + B) φ ψ‖ₑ ≤ ‖A φ ψ‖ₑ + ‖B φ ψ‖ₑ := eNorm_add_le _ _
    _ ≤ A.lpNorm * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ +
        B.lpNorm * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ :=
        add_le_add (A.enorm_apply_le_lpNorm φ ψ) (B.enorm_apply_le_lpNorm φ ψ)
    _ = (A.lpNorm + B.lpNorm) * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ := by ring

/-- Subadditivity of `ContSesqForm.lpNorm` for differences. -/
theorem lpNorm_sub_le (A B : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    (A - B).lpNorm ≤ A.lpNorm + B.lpNorm := by
  rw [sub_eq_add_neg]; exact (lpNorm_add_le A (-B)).trans_eq (by rw [lpNorm_neg])

@[simp, grind =] theorem lpNorm_smul (c : ℂ) (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) :
    (c • A).lpNorm = ‖c‖ₑ * A.lpNorm := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc0 : ‖c‖ₑ ≠ 0 := by simp [hc]
    have hctop : ‖c‖ₑ ≠ ⊤ := eNorm_ne_top
    refine le_antisymm (lpNorm_le_iff _ |>.mpr fun φ ψ ↦ ?_) ?_
    · rw [smul_apply, eNorm_smul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using A.enorm_apply_le_lpNorm φ ψ)
        (by positivity)
    · rw [mul_comm ‖c‖ₑ, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), lpNorm_le_iff]
      intro φ ψ; have h := (c • A).enorm_apply_le_lpNorm φ ψ; rw [smul_apply, eNorm_smul] at h
      calc ‖A φ ψ‖ₑ = (‖c‖ₑ * ‖A φ ψ‖ₑ) * ‖c‖ₑ⁻¹ := by
            rw [mul_comm ‖c‖ₑ, mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, mul_one]
        _ ≤ ((c • A).lpNorm * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ) * ‖c‖ₑ⁻¹ := by gcongr
        _ = (c • A).lpNorm / ‖c‖ₑ * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ := by
            simp only [ENNReal.div_eq_inv_mul]; ring

/-- Postcomposition with a bounded linear map `L` scales `lpNorm` by at most `‖L‖ₑ`. -/
theorem lpNorm_postcomp_le {G' : Type*} [SeminormedAddCommGroup G'] [NormedSpace ℂ G']
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) F G) (L : G →L[ℂ] G') :
    (A.postcomp L).lpNorm ≤ ‖L‖ₑ * A.lpNorm := lpNorm_le_iff _ |>.mpr fun φ ψ ↦ by
  have hL : ‖L (A φ ψ)‖ₑ ≤ ‖L‖ₑ * ‖A φ ψ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg L)]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm _)
  calc ‖(A.postcomp L) φ ψ‖ₑ ≤ ‖L‖ₑ * ‖A φ ψ‖ₑ := hL
    _ ≤ ‖L‖ₑ * (A.lpNorm * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ) :=
        mul_le_mul_of_nonneg_left (A.enorm_apply_le_lpNorm φ ψ) (by positivity)
    _ = (‖L‖ₑ * A.lpNorm) * ‖φ.toLp 2 volume‖ₑ * ‖ψ.toLp 2 volume‖ₑ := by ring

end LpNorm

/-! ### 4. Canonical vector extension `ContSesqForm.extendVec` -/

section ExtendVec

private theorem hasSum_continuous_add {E G ι : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [TopologicalSpace G] [AddCommMonoid G] {f : E →+ G} (hf : Continuous f)
    {u : ι → E} {x : E} (hu : HasSum u x) : HasSum (fun i ↦ f (u i)) (f x) := by
  simpa only [HasSum, Function.comp_def, map_sum] using (hf.tendsto x).comp hu

private theorem exists_finset_hermitePiSchwartz_le {d : ℕ} (s : Finset (ℕ × ℕ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ α : Fin d → ℕ,
      (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
          (SchwartzMap.hermitePiSchwartz d α) ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N := by
  choose Cp hCp Np hpp using
    fun p : ℕ × ℕ ↦ SchwartzMap.exists_seminorm_hermitePiSchwartz_le d p.1 p.2
  let C : ℝ := ∑ p ∈ s, Cp p; have hC0 : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨C, s.sup Np, hC0, fun α ↦ Seminorm.finset_sup_apply_le (mul_nonneg hC0 (by positivity))
    fun p hp ↦ ?_⟩
  have hW1 : 1 ≤ 1 + ∑ i : Fin d, (α i : ℝ) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  exact (hpp p α).trans <| (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)

private theorem summable_inv_weight_prod (d : ℕ) :
    Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      ((1 + ∑ i : Fin d, (p.1 i : ℝ)) ^ (2 * d))⁻¹ *
        ((1 + ∑ j : Fin d, (p.2 j : ℝ)) ^ (2 * d))⁻¹ :=
  (SchwartzMap.summable_inv_one_add_sum_pow d).mul_of_nonneg
    (SchwartzMap.summable_inv_one_add_sum_pow d) (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private theorem extendVec_term_bound {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)) :
    ∃ (t₁ t₂ : Finset (ℕ × ℕ)) (M : ℝ), 0 ≤ M ∧
      ∀ (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (p : (Fin d → ℕ) × (Fin d → ℕ)),
        ‖⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
            A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
              (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ‖ ≤
          (M * (t₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) Ψ *
            (t₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) Φ) *
          (((1 + ∑ i : Fin d, (p.1 i : ℝ)) ^ (2 * d))⁻¹ *
            ((1 + ∑ j : Fin d, (p.2 j : ℝ)) ^ (2 * d))⁻¹) := by
  obtain ⟨s₁, s₂, C, hC, hA⟩ := A.exists_seminorm_bound
  obtain ⟨C₁, N₁, _, hH₁⟩ := exists_finset_hermitePiSchwartz_le (d := d) s₁
  obtain ⟨C₂, N₂, _, hH₂⟩ := exists_finset_hermitePiSchwartz_le (d := d) s₂
  obtain ⟨t₁, D₁, _, hcoeff₁⟩ :=
    SchwartzMap.exists_pow_mul_norm_hermiteVecCoeffCLM_le d (N₁ + 2 * d) K
  obtain ⟨t₂, D₂, _, hcoeff₂⟩ :=
    SchwartzMap.exists_pow_mul_norm_hermiteVecCoeffCLM_le d (N₂ + 2 * d) K
  refine ⟨t₁, t₂, C * C₁ * C₂ * D₁ * D₂, by positivity, fun Ψ Φ ⟨α, β⟩ ↦ ?_⟩
  let W₁ : ℝ := 1 + ∑ i : Fin d, (α i : ℝ); let W₂ : ℝ := 1 + ∑ j : Fin d, (β j : ℝ)
  have hW₁ : 0 < W₁ := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hW₂ : 0 < W₂ := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (β j)]
  have hc₁ : ‖SchwartzMap.hermiteVecCoeffCLM d K α Ψ‖ ≤
      (D₁ * (t₁.sup (schwartzSeminormFamily ℂ _ K)) Ψ) * (W₁ ^ (N₁ + 2 * d))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hW₁ _), mul_comm]; exact hcoeff₁ Ψ α
  have hc₂ : ‖SchwartzMap.hermiteVecCoeffCLM d K β Φ‖ ≤
      (D₂ * (t₂.sup (schwartzSeminormFamily ℂ _ K)) Φ) * (W₂ ^ (N₂ + 2 * d))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hW₂ _), mul_comm]; exact hcoeff₂ Φ β
  have hA_op : ‖A (SchwartzMap.hermitePiSchwartz d α) (SchwartzMap.hermitePiSchwartz d β)‖ ≤
      C * (C₁ * W₁ ^ N₁) * (C₂ * W₂ ^ N₂) :=
    (hA _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hH₁ α) hC) (hH₂ β)
      (apply_nonneg _ _) (by positivity))
  have hinner := (@norm_inner_le_norm ℂ K _ _ _ (SchwartzMap.hermiteVecCoeffCLM d K β Φ)
      (A (SchwartzMap.hermitePiSchwartz d α) (SchwartzMap.hermitePiSchwartz d β)
        (SchwartzMap.hermiteVecCoeffCLM d K α Ψ))).trans
    (mul_le_mul_of_nonneg_left ((A (SchwartzMap.hermitePiSchwartz d α)
      (SchwartzMap.hermitePiSchwartz d β)).le_opNorm _) (norm_nonneg _))
  refine hinner.trans ?_
  have h1 : W₁ ^ N₁ ≠ 0 := (pow_pos hW₁ N₁).ne'
  have h2 : W₂ ^ N₂ ≠ 0 := (pow_pos hW₂ N₂).ne'
  calc _ ≤ ((D₂ * (t₂.sup (schwartzSeminormFamily ℂ _ K)) Φ) * (W₂ ^ (N₂ + 2 * d))⁻¹) *
        ((C * (C₁ * W₁ ^ N₁) * (C₂ * W₂ ^ N₂)) *
          ((D₁ * (t₁.sup (schwartzSeminormFamily ℂ _ K)) Ψ) * (W₁ ^ (N₁ + 2 * d))⁻¹)) := by gcongr
    _ = ((C * C₁ * C₂ * D₁ * D₂) * (t₁.sup (schwartzSeminormFamily ℂ _ K)) Ψ *
          (t₂.sup (schwartzSeminormFamily ℂ _ K)) Φ) *
        ((W₁ ^ N₁ * (W₁ ^ (N₁ + 2 * d))⁻¹) * (W₂ ^ N₂ * (W₂ ^ (N₂ + 2 * d))⁻¹)) := by ring
    _ = _ := by
      rw [pow_add W₁ N₁ (2 * d), mul_inv, pow_add W₂ N₂ (2 * d), mul_inv]
      dsimp only [W₁, W₂] at *; field_simp [h1, h2]

private theorem summable_extendVec_series {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
        A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
          (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ := by
  obtain ⟨_, _, _, _, hbound⟩ := extendVec_term_bound A
  exact (((summable_inv_weight_prod d).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (hbound Ψ Φ)).of_norm

private theorem extendVecApply_bound {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)) :
    ∃ (t₁ t₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
      ‖∑' p : (Fin d → ℕ) × (Fin d → ℕ), ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
          A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
            (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ‖ ≤
        C * (t₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) Ψ *
          (t₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) Φ := by
  obtain ⟨t₁, t₂, M, hM, hbound⟩ := extendVec_term_bound A
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ((1 + ∑ i : Fin d, (p.1 i : ℝ)) ^ (2 * d))⁻¹ *
      ((1 + ∑ j : Fin d, (p.2 j : ℝ)) ^ (2 * d))⁻¹
  have hg := summable_inv_weight_prod d
  refine ⟨t₁, t₂, M * ∑' p, g p, mul_nonneg hM (tsum_nonneg fun _ ↦ by positivity), fun Ψ Φ ↦ ?_⟩
  let Q := M * (t₁.sup (schwartzSeminormFamily ℂ _ K)) Ψ * (t₂.sup (schwartzSeminormFamily ℂ _ K)) Φ
  have hn : Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      ‖⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
        A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
          (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ‖ :=
    (hg.mul_left Q).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound Ψ Φ)
  exact ((norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum (hbound Ψ Φ) (hg.mul_left Q)).trans_eq tsum_mul_left)).trans_eq (by ring)

section ExtendVecAPI
variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Canonical extension of `A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)` to
`ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ` via the double Hermite expansion. -/
@[no_expose] noncomputable def extendVec :
    ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K) →ₗ[ℂ]
      ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ where
  toFun A := ofBound
    { toFun := fun Ψ ↦
        { toFun := fun Φ ↦ ∑' p : (Fin d → ℕ) × (Fin d → ℕ),
            ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
              A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
                (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ
          map_add' := fun Φ₁ Φ₂ ↦ by
            simp only [map_add, inner_add_left]
            exact (summable_extendVec_series A Ψ Φ₁).tsum_add (summable_extendVec_series A Ψ Φ₂)
          map_smul' := fun c Φ ↦ by
            simp only [map_smul, inner_smul_left, smul_eq_mul]
            exact (summable_extendVec_series A Ψ Φ).tsum_mul_left (starRingEnd ℂ c) }
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        ext Φ; simp only [LinearMap.add_apply, map_add, inner_add_right]
        exact (summable_extendVec_series A Ψ₁ Φ).tsum_add (summable_extendVec_series A Ψ₂ Φ)
      map_smul' := fun c Ψ ↦ by
        ext Φ; simp only [RingHom.id_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
          inner_smul_right]
        exact (summable_extendVec_series A Ψ Φ).tsum_mul_left c }
    (extendVecApply_bound A)
  map_add' A₁ A₂ := by
    ext Ψ Φ
    change ∑' p, ⟪_, (A₁ _ _ + A₂ _ _) _⟫_ℂ = (∑' p, ⟪_, A₁ _ _ _⟫_ℂ) + ∑' p, ⟪_, A₂ _ _ _⟫_ℂ
    simp only [_root_.add_apply, inner_add_right]
    exact (summable_extendVec_series A₁ Ψ Φ).tsum_add (summable_extendVec_series A₂ Ψ Φ)
  map_smul' c A := by
    ext Ψ Φ; change ∑' p, ⟪_, (c • A _ _) _⟫_ℂ = c * ∑' p, ⟪_, A _ _ _⟫_ℂ
    simp only [_root_.smul_apply, inner_smul_right]
    exact (summable_extendVec_series A Ψ Φ).tsum_mul_left c

private theorem extendVec_apply_tsum
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    A.extendVec Ψ Φ = ∑' p : (Fin d → ℕ) × (Fin d → ℕ),
      ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Φ,
        A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
          (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ := rfl

@[simp, grind =] theorem extendVec_smulVec
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (ψ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v w : K) :
    A.extendVec (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) = ⟪w, A ψ φ v⟫_ℂ := by
  rw [extendVec_apply_tsum, (summable_extendVec_series A _ _).tsum_prod]
  have hinner : ∀ α : Fin d → ℕ,
      (∑' β : Fin d → ℕ,
        ⟪SchwartzMap.hermiteVecCoeffCLM d K β (SchwartzMap.smulVec φ w),
          A (SchwartzMap.hermitePiSchwartz d α) (SchwartzMap.hermitePiSchwartz d β)
            (SchwartzMap.hermiteVecCoeffCLM d K α (SchwartzMap.smulVec ψ v))⟫_ℂ) =
      ⟪w, A (SchwartzMap.hermiteCoeffCLM d α ψ • SchwartzMap.hermitePiSchwartz d α) φ v⟫_ℂ := by
    intro α
    let L : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →+ ℂ :=
      { toFun := fun g ↦
          ⟪w, A (SchwartzMap.hermiteCoeffCLM d α ψ • SchwartzMap.hermitePiSchwartz d α) g v⟫_ℂ
        map_zero' := by simp, map_add' := fun _ _ ↦ by simp [inner_add_right] }
    have hLcont : Continuous L := continuous_const.inner
      (((ContinuousLinearMap.apply ℂ K v).continuous).comp (A.continuous_right _))
    have hpt : ∀ β : Fin d → ℕ,
        ⟪SchwartzMap.hermiteVecCoeffCLM d K β (SchwartzMap.smulVec φ w),
          A (SchwartzMap.hermitePiSchwartz d α) (SchwartzMap.hermitePiSchwartz d β)
            (SchwartzMap.hermiteVecCoeffCLM d K α (SchwartzMap.smulVec ψ v))⟫_ℂ =
        L (SchwartzMap.hermiteCoeffCLM d β φ • SchwartzMap.hermitePiSchwartz d β) := fun β ↦ by
      change _ = ⟪w, A (SchwartzMap.hermiteCoeffCLM d α ψ • SchwartzMap.hermitePiSchwartz d α)
        (SchwartzMap.hermiteCoeffCLM d β φ • SchwartzMap.hermitePiSchwartz d β) v⟫_ℂ
      simp only [SchwartzMap.hermiteVecCoeffCLM_smulVec, A.map_smul_left, A.map_smul_right,
        _root_.smul_apply, ContinuousLinearMap.map_smul, inner_smul_right, inner_smul_left,
        starRingEnd_apply]
    simp_rw [hpt]
    exact (hasSum_continuous_add hLcont (SchwartzMap.hasSum_hermite_expansion φ)).tsum_eq
  simp_rw [hinner]
  let M : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →+ ℂ :=
    { toFun := fun f ↦ ⟪w, A f φ v⟫_ℂ, map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp [inner_add_right] }
  have hMcont : Continuous M :=
    continuous_const.inner (((ContinuousLinearMap.apply ℂ K v).continuous).comp
      (A.continuous_left φ))
  exact (hasSum_continuous_add hMcont (SchwartzMap.hasSum_hermite_expansion ψ)).tsum_eq

/-- Uniqueness of continuous sesquilinear forms on `𝓢(EuclideanSpace ℝ (Fin d), K)` determined on
elementary tensors `smulVec ψ v`. -/
theorem eq_of_smulVec {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [T2Space G] {B₁ B₂ : ContSesqForm (EuclideanSpace ℝ (Fin d)) K G}
    (h : ∀ (ψ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v w : K),
      B₁ (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) =
        B₂ (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w)) : B₁ = B₂ := by
  have hleft : ∀ (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (w : K), B₁ Ψ (SchwartzMap.smulVec φ w) = B₂ Ψ (SchwartzMap.smulVec φ w) := fun Ψ φ w ↦
    (hasSum_continuous_add (f := ⟨⟨fun x ↦ B₁ x (SchwartzMap.smulVec φ w), by simp⟩,
        fun _ _ ↦ by simp⟩) (B₁.continuous_left _)
      (SchwartzMap.hasSum_hermite_expansion_vec Ψ)).unique
      ((hasSum_continuous_add (f := ⟨⟨fun x ↦ B₂ x (SchwartzMap.smulVec φ w), by simp⟩,
        fun _ _ ↦ by simp⟩) (B₂.continuous_left _)
        (SchwartzMap.hasSum_hermite_expansion_vec Ψ)).congr_fun fun α ↦ h _ _ _ _)
  ext Ψ Φ
  exact (hasSum_continuous_add (f := ⟨⟨fun y ↦ B₁ Ψ y, by simp⟩, fun _ _ ↦ by simp⟩)
      (B₁.continuous_right _) (SchwartzMap.hasSum_hermite_expansion_vec Φ)).unique
    ((hasSum_continuous_add (f := ⟨⟨fun y ↦ B₂ Ψ y, by simp⟩, fun _ _ ↦ by simp⟩)
      (B₂.continuous_right _) (SchwartzMap.hasSum_hermite_expansion_vec Φ)).congr_fun
      fun β ↦ hleft Ψ _ _)

/-- Uniqueness of `A.extendVec` via its action on elementary tensors `smulVec ψ v`, `smulVec φ w`.
-/
theorem extendVec_eq_of_smulVec (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    {B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ}
    (h : ∀ (ψ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v w : K),
      B (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w) = ⟪w, A ψ φ v⟫_ℂ) :
    B = A.extendVec :=
  eq_of_smulVec fun ψ φ v w ↦ (h ψ φ v w).trans (A.extendVec_smulVec ψ φ v w).symm

/-- `extendVec` intertwines `compCLM` when `T_K` acts on elementary tensors via `T`. -/
theorem extendVec_compCLM_smulVec (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (T_K : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hT : ∀ ψ v, T_K (SchwartzMap.smulVec ψ v) = SchwartzMap.smulVec (T ψ) v) :
    (A.compCLM T).extendVec = A.extendVec.compCLM T_K :=
  eq_of_smulVec fun _ _ _ _ ↦ by simp only [extendVec_smulVec, compCLM_apply, hT]

/-- `extendVec` intertwines `precompLeft` when `T_K` acts on elementary tensors via `T`. -/
theorem extendVec_precompLeft_smulVec (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (T_K : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hT : ∀ ψ v, T_K (SchwartzMap.smulVec ψ v) = SchwartzMap.smulVec (T ψ) v) :
    (A.precompLeft T).extendVec = A.extendVec.precompLeft T_K :=
  eq_of_smulVec fun _ _ _ _ ↦ by simp only [extendVec_smulVec, precompLeft_apply, hT]

/-- `extendVec` intertwines `precompRight` when `T_K` acts on elementary tensors via `T`. -/
theorem extendVec_precompRight_smulVec (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (T_K : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hT : ∀ ψ v, T_K (SchwartzMap.smulVec ψ v) = SchwartzMap.smulVec (T ψ) v) :
    (A.precompRight T).extendVec = A.extendVec.precompRight T_K :=
  eq_of_smulVec fun _ _ _ _ ↦ by simp only [extendVec_smulVec, precompRight_apply, hT]

/-- `extendVec` intertwines `commutator` when `T_K` acts on elementary tensors via `T`. -/
theorem extendVec_commutator_smulVec (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K))
    (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (T_K : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hT : ∀ ψ v, T_K (SchwartzMap.smulVec ψ v) = SchwartzMap.smulVec (T ψ) v) :
    (A.commutator T).extendVec = A.extendVec.commutator T_K :=
  eq_of_smulVec fun _ _ _ _ ↦ by
    simp only [extendVec_smulVec, commutator_apply, _root_.sub_apply, inner_sub_right, hT]

/-- `ContSesqForm.extendVec` preserves Hermitian symmetry. -/
theorem isHermitian_extendVec {A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)}
    (hA : A.IsHermitian) : A.extendVec.IsHermitian := by
  intro Ψ; rw [isSelfAdjoint_iff, extendVec_apply_tsum]
  have hstar : star (∑' p : (Fin d → ℕ) × (Fin d → ℕ),
      ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ,
        A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
          (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ) =
      ∑' p : (Fin d → ℕ) × (Fin d → ℕ),
        star ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ,
          A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
            (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ := by
    simpa only [Complex.conjCLE_apply, Complex.star_def] using
      Complex.conjCLE.map_tsum (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
        ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ,
          A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
            (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ)
  rw [hstar]
  have hterm : (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      star ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ,
        A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
          (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ) =
      fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
        ⟪SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ,
          A (SchwartzMap.hermitePiSchwartz d p.2) (SchwartzMap.hermitePiSchwartz d p.1)
            (SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ)⟫_ℂ := by
    funext ⟨α, β⟩
    rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right]
    have hsym := (isHermitian_iff A).mp hA (SchwartzMap.hermitePiSchwartz d α)
      (SchwartzMap.hermitePiSchwartz d β)
    rw [ContinuousLinearMap.star_eq_adjoint] at hsym; rw [hsym]
  rw [hterm]
  exact (Equiv.prodComm (Fin d → ℕ) (Fin d → ℕ)).tsum_eq (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    ⟪SchwartzMap.hermiteVecCoeffCLM d K p.2 Ψ,
      A (SchwartzMap.hermitePiSchwartz d p.1) (SchwartzMap.hermitePiSchwartz d p.2)
        (SchwartzMap.hermiteVecCoeffCLM d K p.1 Ψ)⟫_ℂ)

/-- The scalar-pair `L²` norm is bounded above by the `L²(ℝ^d; K)` form norm of `extendVec`. -/
theorem lpNorm_le_lpNorm_extendVec
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)) :
    A.lpNorm ≤ A.extendVec.lpNorm := by
  by_cases htop : A.extendVec.lpNorm = ⊤
  · rw [htop]; exact le_top
  · have hlt : A.extendVec.lpNorm < ⊤ := lt_top_iff_ne_top.mpr htop
    let C : ℝ := A.extendVec.lpNorm.toReal
    have hreal : ∀ ψ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        ‖A ψ φ‖ ≤ C * ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ *
          ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := fun ψ φ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let w : K := A ψ φ v
      have hsq : ‖w‖ ^ 2 ≤ C * ‖ψ.toLp 2 volume‖ * ‖φ.toLp 2 volume‖ * ‖v‖ * ‖w‖ := by
        rw [show ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ from by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq],
          ← A.extendVec_smulVec ψ φ v w]
        calc ‖A.extendVec (SchwartzMap.smulVec ψ v) (SchwartzMap.smulVec φ w)‖
            ≤ C * ‖(SchwartzMap.smulVec ψ v).toLp 2 volume‖ *
                ‖(SchwartzMap.smulVec φ w).toLp 2 volume‖ :=
              A.extendVec.norm_apply_le_of_lpNorm_lt_top hlt _ _
          _ = C * ‖ψ.toLp 2 volume‖ * ‖φ.toLp 2 volume‖ * ‖v‖ * ‖w‖ := by
              rw [SchwartzMap.norm_toLp_smulVec, SchwartzMap.norm_toLp_smulVec]; ring
      by_cases hw : ‖w‖ = 0
      · rw [hw]; positivity
      · rw [sq] at hsq
        exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
    exact (ENNReal.ofReal_toReal htop) ▸ A.lpNorm_le_ofReal ENNReal.toReal_nonneg hreal

private theorem norm_toLp_sq_eq_integral {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F')) :
    ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), h2, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

/-- In finite dimensions, the `L²(ℝ^d; K)` form norm of `A.extendVec` is bounded by
`dim_ℂ(K) * A.lpNorm`. -/
theorem lpNorm_extendVec_le_of_finiteDimensional [FiniteDimensional ℂ K]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K)) :
    A.extendVec.lpNorm ≤ (Module.finrank ℂ K : ℝ≥0∞) * A.lpNorm := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have h0 : A.extendVec = 0 := ext fun Ψ _ ↦ by
      have hΨ : Ψ = 0 := by ext x; exact Subsingleton.elim _ _
      simp [hΨ]
    simp [h0]
  · by_cases htop : A.lpNorm = ⊤
    · have hfin : (Module.finrank ℂ K : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℂ) (M := K)).ne'
      rw [htop, ENNReal.mul_top hfin]; exact le_top
    · have hlt : A.lpNorm < ⊤ := lt_top_iff_ne_top.mpr htop
      let C : ℝ := A.lpNorm.toReal; have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
      let m : ℕ := Module.finrank ℂ K; let b := stdOrthonormalBasis ℂ K
      let coord : Fin m → 𝓢(EuclideanSpace ℝ (Fin d), K) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        fun i Ψ ↦ Ψ.postcompCLM (innerSL ℂ (b i))
      have hdecomp : ∀ Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K),
          ∑ i : Fin m, SchwartzMap.smulVec (coord i Ψ) (b i) = Ψ := fun Ψ ↦ by
        ext x; simp only [sum_apply, SchwartzMap.smulVec_apply, coord,
          SchwartzMap.postcompCLM_apply, innerSL_apply_apply]; exact b.sum_repr' (Ψ x)
      have hsum_cs : ∀ Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K),
          (∑ i : Fin m, ‖(coord i Ψ).toLp 2 (volume : Measure _)‖) ^ 2 ≤
            (m : ℝ) * ‖Ψ.toLp 2 (volume : Measure _)‖ ^ 2 := fun Ψ ↦ by
        have hpar : ∑ i : Fin m, ‖(coord i Ψ).toLp 2 (volume : Measure _)‖ ^ 2 =
            ‖Ψ.toLp 2 (volume : Measure _)‖ ^ 2 := by
          simp_rw [norm_toLp_sq_eq_integral]
          rw [← integral_finsetSum Finset.univ fun i _ ↦
            (memLp_two_iff_integrable_sq_norm (coord i Ψ).continuous.aestronglyMeasurable).mp
              ((coord i Ψ).memLp 2 volume)]
          exact integral_congr_ae (.of_forall fun x ↦ by
            simpa only [coord, SchwartzMap.postcompCLM_apply, innerSL_apply_apply] using
              b.sum_sq_norm_inner_right (Ψ x))
        simpa [hpar] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin m ↦ ‖(coord i Ψ).toLp 2 (volume : Measure _)‖)
      have hreal : ∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
          ‖A.extendVec Ψ Φ‖ ≤ (m : ℝ) * C * ‖Ψ.toLp 2 volume‖ * ‖Φ.toLp 2 volume‖ := by
        intro Ψ Φ
        have hexp : A.extendVec Ψ Φ =
            ∑ i : Fin m, ∑ j : Fin m, ⟪b j, A (coord i Ψ) (coord j Φ) (b i)⟫_ℂ := by
          conv_lhs => rw [← hdecomp Ψ, ← hdecomp Φ]
          rw [show ∀ Φ', A.extendVec (∑ i, SchwartzMap.smulVec (coord i Ψ) (b i)) Φ' =
              ∑ i, A.extendVec (SchwartzMap.smulVec (coord i Ψ) (b i)) Φ' from fun Φ' ↦ by
            simp only [← toLinearMap_apply, map_sum, LinearMap.sum_apply]]
          simp_rw [show ∀ i, A.extendVec (SchwartzMap.smulVec (coord i Ψ) (b i))
              (∑ j, SchwartzMap.smulVec (coord j Φ) (b j)) =
              ∑ j, A.extendVec (SchwartzMap.smulVec (coord i Ψ) (b i))
                (SchwartzMap.smulVec (coord j Φ) (b j)) from fun i ↦
            map_sum (A.extendVec.1 _).toAddMonoidHom _ Finset.univ, extendVec_smulVec]
        rw [hexp]
        have hstep : ‖∑ i : Fin m, ∑ j : Fin m, ⟪b j, A (coord i Ψ) (coord j Φ) (b i)⟫_ℂ‖ ≤
            C * ((∑ i : Fin m, ‖(coord i Ψ).toLp 2 volume‖) *
              (∑ j : Fin m, ‖(coord j Φ).toLp 2 volume‖)) := by
          calc _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖⟪b j, A (coord i Ψ) (coord j Φ) (b i)⟫_ℂ‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
            _ ≤ ∑ i : Fin m, ∑ j : Fin m,
                  C * ‖(coord i Ψ).toLp 2 volume‖ * ‖(coord j Φ).toLp 2 volume‖ :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  calc ‖⟪b j, A (coord i Ψ) (coord j Φ) (b i)⟫_ℂ‖
                      ≤ ‖b j‖ * (‖A (coord i Ψ) (coord j Φ)‖ * ‖b i‖) :=
                        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                          ((A (coord i Ψ) (coord j Φ)).le_opNorm _) (norm_nonneg _))
                    _ = ‖A (coord i Ψ) (coord j Φ)‖ := by
                        rw [b.norm_eq_one j, b.norm_eq_one i, mul_one, one_mul]
                    _ ≤ C * ‖(coord i Ψ).toLp 2 volume‖ * ‖(coord j Φ).toLp 2 volume‖ :=
                        A.norm_apply_le_of_lpNorm_lt_top hlt _ _
            _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        have hprod : (∑ i : Fin m, ‖(coord i Ψ).toLp 2 volume‖) *
            (∑ j : Fin m, ‖(coord j Φ).toLp 2 volume‖) ≤
            (m : ℝ) * ‖Ψ.toLp 2 volume‖ * ‖Φ.toLp 2 volume‖ :=
          le_of_sq_le_sq (by rw [mul_pow]; exact (mul_le_mul (hsum_cs Ψ) (hsum_cs Φ)
            (sq_nonneg _) (by positivity)).trans_eq (by ring)) (by positivity)
        exact (hstep.trans (mul_le_mul_of_nonneg_left hprod hC0)).trans_eq (by ring)
      calc A.extendVec.lpNorm ≤ ENNReal.ofReal ((m : ℝ) * C) :=
            A.extendVec.lpNorm_le_ofReal (mul_nonneg (Nat.cast_nonneg m) hC0) hreal
        _ = (m : ℝ≥0∞) * A.lpNorm := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal htop]

@[simp, grind =] theorem lpNorm_extendVec_complex
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (ℂ →L[ℂ] ℂ)) :
    A.extendVec.lpNorm = A.lpNorm :=
  le_antisymm (by simpa using lpNorm_extendVec_le_of_finiteDimensional A)
    (lpNorm_le_lpNorm_extendVec A)

end ExtendVecAPI
end ExtendVec

/-! ### 5. Riesz representation on `L²(ℝ^d; K)` -/

section Riesz
variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem denseRange_toLpCLM_complex :
    DenseRange (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hr : Set.range (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (SchwartzMap.schwartzSubmodule d K : Set _) := by
    ext u; simp [SchwartzMap.mem_schwartzSubmodule_iff]
  simpa [DenseRange, hr] using SchwartzMap.dense_schwartzSubmodule d K

private theorem riesz_bound (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤)
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    ‖star (B Ψ Φ)‖ ≤ (B.lpNorm.toReal *
        ‖(SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) Ψ‖) *
      ‖(SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) Φ‖ := by
  simpa only [norm_star, SchwartzMap.toLpCLM_apply] using B.norm_apply_le_of_lpNorm_lt_top hB Ψ Φ

private noncomputable def rieszDualMap
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    StrongDual ℂ (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.extendOfNorm
    { toFun := fun Φ ↦ star (B Ψ Φ), map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
    (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap

private theorem rieszDualMap_apply_toLp
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤)
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    rieszDualMap B Ψ (Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = star (B Ψ Φ) :=
  LinearMap.extendOfNorm_eq (denseRange_toLpCLM_complex (d := d) (K := K))
    ⟨_, riesz_bound B hB Ψ⟩ Φ

private theorem norm_rieszDualMap_le
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    ‖rieszDualMap B Ψ‖ ≤ B.lpNorm.toReal *
      ‖Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toLpCLM_complex (d := d) (K := K))
    (by positivity) (riesz_bound B hB Ψ)

private theorem eq_of_dense_inner
    {f g : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) → ℂ}
    (hf₁ : ∀ v, Continuous fun u ↦ f u v) (hg₁ : ∀ v, Continuous fun u ↦ g u v)
    (hf₂ : ∀ u, Continuous fun v ↦ f u v) (hg₂ : ∀ u, Continuous fun v ↦ g u v)
    (h : ∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
      f (Ψ.toLp 2 volume) (Φ.toLp 2 volume) = g (Ψ.toLp 2 volume) (Φ.toLp 2 volume))
    (u v : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : f u v = g u v := by
  have hv : ∀ Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K), f (Ψ.toLp 2 volume) v = g (Ψ.toLp 2 volume) v :=
    fun Ψ ↦ denseRange_toLpCLM_complex.induction (by
      rintro _ ⟨Φ, rfl⟩; simp only [SchwartzMap.toLpCLM_apply]; exact h Ψ Φ)
      (isClosed_eq (hf₂ _) (hg₂ _)) v
  exact denseRange_toLpCLM_complex.induction (by
    rintro _ ⟨Ψ, rfl⟩; simp only [SchwartzMap.toLpCLM_apply]; exact hv Ψ)
    (isClosed_eq (hf₁ _) (hg₁ _)) u

variable [CompleteSpace K]

private noncomputable def rieszPreCLM
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤) :
    𝓢(EuclideanSpace ℝ (Fin d), K) →ₗ[ℂ] Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun Ψ := (InnerProductSpace.toDual ℂ _).symm (rieszDualMap B Ψ)
  map_add' Ψ₁ Ψ₂ := by
    rw [← map_add]; congr 1
    refine ContinuousLinearMap.ext fun u ↦ denseRange_toLpCLM_complex.induction ?_
      (isClosed_eq (rieszDualMap B (Ψ₁ + Ψ₂)).continuous
        ((rieszDualMap B Ψ₁ + rieszDualMap B Ψ₂).continuous)) u
    rintro _ ⟨Φ, rfl⟩
    simp only [SchwartzMap.toLpCLM_apply, _root_.add_apply, rieszDualMap_apply_toLp B hB,
      map_add_left, star_add]
  map_smul' c Ψ := by
    have hdual : rieszDualMap B (c • Ψ) = star c • rieszDualMap B Ψ := by
      refine ContinuousLinearMap.ext fun u ↦ denseRange_toLpCLM_complex.induction ?_
        (isClosed_eq (rieszDualMap B (c • Ψ)).continuous
          ((star c • rieszDualMap B Ψ).continuous)) u
      rintro _ ⟨Φ, rfl⟩
      simp only [SchwartzMap.toLpCLM_apply, _root_.smul_apply, rieszDualMap_apply_toLp B hB,
        map_smul_left, smul_eq_mul, star_mul']
    rw [RingHom.id_apply, hdual, map_smulₛₗ]; simp

/-- **Fréchet–Riesz representation**: every `L²`-bounded continuous sesquilinear form `B` on
`𝓢(EuclideanSpace ℝ (Fin d), K)` is represented by a bounded operator `B.lpBoundedCLM hB` on
`Lp K 2 volume`. -/
@[no_expose] noncomputable def lpBoundedCLM
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤) :
    Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (rieszPreCLM B hB).extendOfNorm
    (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap

@[simp, grind =] theorem inner_lpBoundedCLM
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤)
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    ⟪Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      B.lpBoundedCLM hB (Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))⟫_ℂ = B Ψ Φ := by
  have hnorm : ∃ C : ℝ, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), K),
      ‖rieszPreCLM B hB f‖ ≤ C * ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ :=
    ⟨B.lpNorm.toReal, fun f ↦ by
      simpa only [rieszPreCLM, LinearMap.coe_mk, AddHom.coe_mk,
        LinearIsometryEquiv.norm_map] using norm_rieszDualMap_le B hB f⟩
  have hact : B.lpBoundedCLM hB (Ψ.toLp 2 volume) = rieszPreCLM B hB Ψ :=
    LinearMap.extendOfNorm_eq (denseRange_toLpCLM_complex (d := d) (K := K)) hnorm Ψ
  rw [hact, ← inner_conj_symm]
  change starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ _).symm (rieszDualMap B Ψ),
    Φ.toLp 2 volume⟫_ℂ = B Ψ Φ
  rw [InnerProductSpace.toDual_symm_apply, rieszDualMap_apply_toLp B hB]; simp

/-- Operator-norm upper bound `‖B.lpBoundedCLM hB‖ ≤ B.lpNorm.toReal`. -/
theorem norm_lpBoundedCLM_le
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤) :
    ‖B.lpBoundedCLM hB‖ ≤ B.lpNorm.toReal :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toLpCLM_complex (d := d) (K := K))
    ENNReal.toReal_nonneg fun f ↦ by
      change ‖(InnerProductSpace.toDual ℂ _).symm (rieszDualMap B f)‖ ≤
        B.lpNorm.toReal * ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖
      rw [LinearIsometryEquiv.norm_map]; exact norm_rieszDualMap_le B hB f

@[simp, grind =] theorem norm_lpBoundedCLM_eq
    (B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ) (hB : B.lpNorm < ⊤) :
    ‖B.lpBoundedCLM hB‖ = B.lpNorm.toReal := by
  refine le_antisymm (B.norm_lpBoundedCLM_le hB) ?_
  have hle : B.lpNorm ≤ ENNReal.ofReal ‖B.lpBoundedCLM hB‖ :=
    B.lpNorm_le_ofReal (norm_nonneg (B.lpBoundedCLM hB)) fun Ψ Φ ↦ by
      rw [← B.inner_lpBoundedCLM hB Ψ Φ]
      calc ‖⟪Φ.toLp 2 volume, B.lpBoundedCLM hB (Ψ.toLp 2 volume)⟫_ℂ‖
          ≤ ‖Φ.toLp 2 volume‖ * (‖B.lpBoundedCLM hB‖ * ‖Ψ.toLp 2 volume‖) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              ((B.lpBoundedCLM hB).le_opNorm _) (norm_nonneg _))
        _ = ‖B.lpBoundedCLM hB‖ * ‖Ψ.toLp 2 volume‖ * ‖Φ.toLp 2 volume‖ := by ring
  calc B.lpNorm.toReal ≤ (ENNReal.ofReal ‖B.lpBoundedCLM hB‖).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
    _ = ‖B.lpBoundedCLM hB‖ := ENNReal.toReal_ofReal (norm_nonneg _)

/-- The Riesz operator `B.lpBoundedCLM hB` of a Hermitian form `B` is self-adjoint on
`Lp K 2 volume`. -/
theorem isSelfAdjoint_lpBoundedCLM
    {B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ} (hB : B.lpNorm < ⊤) (hHerm : B.IsHermitian) :
    ContinuousLinearMap.adjoint (B.lpBoundedCLM hB) = B.lpBoundedCLM hB := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  exact eq_of_dense_inner (f := fun u v ↦ ⟪B.lpBoundedCLM hB u, v⟫_ℂ)
    (g := fun u v ↦ ⟪u, B.lpBoundedCLM hB v⟫_ℂ)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun Ψ Φ ↦ by
      rw [← inner_conj_symm (B.lpBoundedCLM hB (Ψ.toLp 2 volume)) (Φ.toLp 2 volume),
        B.inner_lpBoundedCLM hB Ψ Φ, B.inner_lpBoundedCLM hB Φ Ψ, starRingEnd_apply,
        (isHermitian_iff B).mp hHerm Ψ Φ]) u v

/-- Uniqueness of the bounded operator `B.lpBoundedCLM hB` representing `B` on `Lp K 2 volume`. -/
theorem lpBoundedCLM_unique
    {B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ} (hB : B.lpNorm < ⊤)
    {T : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hT : ∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
      ⟪Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        T (Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))⟫_ℂ = B Ψ Φ) :
    T = B.lpBoundedCLM hB := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  exact eq_of_dense_inner (f := fun v u ↦ ⟪v, T u⟫_ℂ) (g := fun v u ↦ ⟪v, B.lpBoundedCLM hB u⟫_ℂ)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun Φ Ψ ↦ by rw [hT Ψ Φ, B.inner_lpBoundedCLM hB Ψ Φ]) v u

end Riesz

end ContSesqForm

end PhaseSpace

/-! ### 6. Projective tensor lifting and non-vacuity witness -/

namespace SchwartzMap

section PhaseTensorMul

private noncomputable def twoMulCastCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (2 * d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul d))).toContinuousLinearEquiv

private theorem twoMulCastCLE_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (2 * d))) (k : Fin (d + d)) :
    twoMulCastCLE d z k = z (Fin.cast (two_mul d).symm k) := by
  simp [twoMulCastCLE, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Phase-space tensor multiplication `(φ, ψ) ↦ (z ↦ φ x * ψ ξ)` for `phaseCoordCLE d z = (x, ξ)`.
-/
noncomputable def phaseTensorMul {d : ℕ}
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) (prodMul φ ψ)

@[simp, grind =] theorem phaseTensorMul_apply {d : ℕ}
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    phaseTensorMul φ ψ z = φ (phaseCoordCLE d z).1 * ψ (phaseCoordCLE d z).2 := by
  rw [phaseTensorMul, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, prodMul_apply]

private theorem phaseTensorMul_eq_comp_tensorMul {d : ℕ}
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    phaseTensorMul φ ψ = compCLMOfContinuousLinearEquiv ℂ (twoMulCastCLE d) (tensorMul φ ψ) := by
  ext z
  rw [phaseTensorMul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    tensorMul_apply, phaseCoordCLE_apply]
  simp only [twoMulCastCLE_apply]

/-- Uniform bilinear Schwartz seminorm bound for `SchwartzMap.phaseTensorMul`. -/
theorem seminorm_phaseTensorMul_le (d k r : ℕ) :
    ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        SchwartzMap.seminorm ℂ k r (phaseTensorMul φ ψ) ≤
          C * (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ *
            (s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) ψ := by
  let L : 𝓢(EuclideanSpace ℝ (Fin (d + d)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (twoMulCastCLE d)
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (d + d))) ℂ)
    ((SchwartzMap.seminorm ℂ k r).comp L.toLinearMap)
    (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (2 * d))) ℂ).continuous_seminorm
      (k, r)).comp L.continuous)
  choose Sa Sb Cq hCq hq using fun q : ℕ × ℕ ↦ seminorm_tensorMul_le d d q.1 q.2
  let s₁ := s.biUnion Sa; let s₂ := s.biUnion Sb; let M : ℝ := (D : ℝ) * ∑ q ∈ s, Cq q
  refine ⟨s₁, s₂, M, mul_nonneg D.coe_nonneg (Finset.sum_nonneg fun q _ ↦ hCq q), fun φ ψ ↦ ?_⟩
  let pf := s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  let pg := s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (d + d))) ℂ))
      (tensorMul φ ψ) ≤ (∑ q ∈ s, Cq q) * (pf φ * pg ψ) := by
    refine Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hCq q)
      (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) fun q hqs ↦ ?_
    have h1 : (Sa q).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) φ ≤ pf φ :=
      (Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_biUnion_of_mem Sa hqs)) φ)
    have h2 : (Sb q).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) ψ ≤ pg ψ :=
      (Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_biUnion_of_mem Sb hqs)) ψ)
    calc SchwartzMap.seminorm ℂ q.1 q.2 (tensorMul φ ψ)
        ≤ Cq q * (pf φ * pg ψ) := (hq q φ ψ).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (apply_nonneg _ _) (apply_nonneg _ _)) (hCq q)
      _ ≤ (∑ r' ∈ s, Cq r') * (pf φ * pg ψ) :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r' _ ↦ hCq r') hqs)
            (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  rw [phaseTensorMul_eq_comp_tensorMul]
  exact ((hs _).trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)).trans_eq (by
    dsimp only [M]; ring)

end PhaseTensorMul

end SchwartzMap

namespace PhaseSpace

namespace ContSesqForm

section LiftTensor

private theorem seminorm_conjCLE_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : 𝓢(E, ℂ)) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.conjCLE E ψ) ≤ SchwartzMap.seminorm ℂ k m ψ := by
  refine (SchwartzMap.conjCLE E ψ).seminorm_le_bound ℂ k m (apply_nonneg _ _) fun x ↦ ?_
  have hcomp : ⇑(SchwartzMap.conjCLE E ψ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ⇑ψ := by
    funext y; exact SchwartzMap.conjCLE_apply ψ y
  rw [hcomp, (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left
    (ψ.smooth ⊤).contDiffAt (mod_cast le_top)]
  calc ‖x‖ ^ k * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m ψ x)‖
      ≤ ‖x‖ ^ k * (‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ m ψ x‖) := by
        gcongr; exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖ := by rw [Complex.conjCLE_norm, one_mul]
    _ ≤ SchwartzMap.seminorm ℂ k m ψ := ψ.le_seminorm ℂ k m x

private noncomputable def phaseCompletedTensorCLE (d : ℕ) :
    CompletedProjectiveTensor ℂ
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
  (SchwartzMap.completedProjectiveTensorCLE d d).trans
    { toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (SchwartzMap.twoMulCastCLE d)).toLinearMap
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.twoMulCastCLE d).symm
      left_inv := fun f ↦ by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      right_inv := fun g ↦ by ext y; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (SchwartzMap.twoMulCastCLE d)).continuous
      continuous_invFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (SchwartzMap.twoMulCastCLE d).symm).continuous }

private theorem phaseCompletedTensorCLE_tmul (d : ℕ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    phaseCompletedTensorCLE d (CompletedProjectiveTensor.tmul ℂ _ _ φ ψ) =
      SchwartzMap.phaseTensorMul φ ψ := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.twoMulCastCLE d)
    (SchwartzMap.completedProjectiveTensorCLE d d
      (CompletedProjectiveTensor.tmul ℂ _ _ φ ψ)) = SchwartzMap.phaseTensorMul φ ψ
  rw [SchwartzMap.completedProjectiveTensorCLE_tmul,
    SchwartzMap.phaseTensorMul_eq_comp_tensorMul]

private theorem liftTensor_continuous {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ G)
    (B : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] G)
    (hB : ∀ φ ψ, B φ ψ = A φ (SchwartzMap.conjCLE (EuclideanSpace ℝ (Fin d)) ψ)) :
    Continuous ((TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine WithSeminorms.continuous_of_isBounded
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ)))
    (norm_withSeminorms ℂ G) _ fun _ ↦ ?_
  obtain ⟨s₁, s₂, C, hC, hbound⟩ := A.exists_seminorm_bound
  let p := s₁.sup (schwartzSeminormFamily ℂ E ℂ); let q := s₂.sup (schwartzSeminormFamily ℂ E ℂ)
  have hp : Continuous p := (schwartz_withSeminorms ℂ E ℂ).continuous_finsetSup_seminorm s₁
  have hq : Continuous q := (schwartz_withSeminorms ℂ E ℂ).continuous_finsetSup_seminorm s₂
  refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, ⟨C, hC⟩, ?_⟩
  rw [Finset.sup_singleton]; refine Seminorm.le_def.2 fun u ↦ ?_
  change ‖TensorProduct.lift B u.toTensorProduct‖ ≤
    (C : ℝ) * (p.projectiveTensor q) u.toTensorProduct
  refine Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm ℂ G) B (fun φ ψ ↦ ?_)
    u.toTensorProduct
  have hq_conj : q (SchwartzMap.conjCLE E ψ) ≤ q ψ :=
    Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun ⟨k, m⟩ hm ↦
      (seminorm_conjCLE_le ψ k m).trans
        ((Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) hm) ψ)
  rw [coe_normSeminorm, hB φ ψ]
  exact (hbound φ (SchwartzMap.conjCLE E ψ)).trans
    (mul_le_mul_of_nonneg_left hq_conj (mul_nonneg hC (apply_nonneg _ _)))

/-- Lift a jointly continuous sesquilinear form `A` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` into a
complex Banach space `G` to a continuous `ℂ`-linear map on `𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ)`
satisfying `A.liftTensor (phaseTensorMul φ ψ) = A φ (conjCLE _ ψ)`. -/
@[no_expose] noncomputable def liftTensor {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ G) :
    𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) →L[ℂ] G :=
  let E := EuclideanSpace ℝ (Fin d)
  let B : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) →ₗ[ℂ] G :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ A φ (SchwartzMap.conjCLE E ψ)
          map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, map_add_right]
          map_smul' := fun c ψ ↦ by
            rw [RingHom.id_apply, SchwartzMap.conjCLE_smul_complex, map_smul_right, star_star] }
      map_add' := fun φ₁ φ₂ ↦ by ext ψ; simp
      map_smul' := fun c φ ↦ by ext ψ; simp }
  let f₀ : ProjectiveTensor ℂ 𝓢(E, ℂ) 𝓢(E, ℂ) →ₗ[ℂ] G :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ 𝓢(E, ℂ) 𝓢(E, ℂ)).toLinearMap
  ((ContinuousLinearMap.mk f₀ (liftTensor_continuous A B fun _ _ ↦ rfl)).fromCompletion).comp
    (phaseCompletedTensorCLE d).symm.toContinuousLinearMap

@[simp, grind =] theorem liftTensor_phaseTensorMul {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ G)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    A.liftTensor (SchwartzMap.phaseTensorMul φ ψ) =
      A φ (SchwartzMap.conjCLE (EuclideanSpace ℝ (Fin d)) ψ) := by
  rw [liftTensor, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← phaseCompletedTensorCLE_tmul d φ ψ, ContinuousLinearEquiv.symm_apply_apply,
    CompletedProjectiveTensor.tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- Uniqueness of the projective tensor lift `ContSesqForm.liftTensor`. -/
theorem liftTensor_unique {d : ℕ} {G : Type*}
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {L₁ L₂ : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) →L[ℂ] G}
    (h : ∀ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      L₁ (SchwartzMap.phaseTensorMul φ ψ) = L₂ (SchwartzMap.phaseTensorMul φ ψ)) : L₁ = L₂ := by
  have hcomp : L₁.comp (phaseCompletedTensorCLE d).toContinuousLinearMap =
      L₂.comp (phaseCompletedTensorCLE d).toContinuousLinearMap := by
    refine CompletedProjectiveTensor.continuousLinearMap_ext fun φ ψ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      phaseCompletedTensorCLE_tmul]
    exact h φ ψ
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 := DFunLike.congr_fun hcomp ((phaseCompletedTensorCLE d).symm f)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h1

end LiftTensor

section NonVacuity

private theorem norm_hermitePiSchwartz_zero_toLp (d : ℕ) :
    ‖(SchwartzMap.hermitePiSchwartz d 0).toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), h2]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hint : ∫ x : EuclideanSpace ℝ (Fin d), ‖SchwartzMap.hermitePiSchwartz d 0 x‖ ^ (2 : ℝ) =
      1 := by
    rw [← hmp.integral_comp']
    have hfun : (fun x : Fin d → ℝ ↦
        ‖SchwartzMap.hermitePiSchwartz d 0 (WithLp.toLp 2 x)‖ ^ (2 : ℝ)) =
        fun x : Fin d → ℝ ↦ ∏ i : Fin d, TauCeti.hermiteFunction 0 (x i) ^ 2 := by
      funext x
      have hval : SchwartzMap.hermitePiSchwartz d 0 (WithLp.toLp 2 x) =
          ((∏ i : Fin d, TauCeti.hermiteFunction 0 (x i) : ℝ) : ℂ) := by
        rw [SchwartzMap.hermitePiSchwartz_apply, Complex.ofReal_prod]; rfl
      rw [hval, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs, Finset.prod_pow]
    change ∫ x : Fin d → ℝ,
        ‖SchwartzMap.hermitePiSchwartz d 0 (WithLp.toLp 2 x)‖ ^ (2 : ℝ) ∂volume = 1
    rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun t : ℝ ↦ TauCeti.hermiteFunction 0 t ^ 2)]
    have h1d : ∫ t : ℝ, TauCeti.hermiteFunction 0 t ^ 2 = 1 := by
      simpa only [sq, ↓reduceIte] using TauCeti.integral_hermiteFunction_mul_hermiteFunction 0 0
    rw [h1d, one_pow]
  rw [hint, Real.one_rpow]

private theorem innerForm_witness_of_nontrivial (d : ℕ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] :
    ∃ A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K),
      (∀ φ ψ, A φ ψ =
        ⟪ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ • 1) ∧
      A.IsHermitian ∧
      (∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
        A.extendVec Ψ Φ =
          ⟪Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
            Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ) ∧
      A.lpNorm = 1 ∧ A.extendVec.lpNorm = 1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let toL2K := SchwartzMap.toLpCLM ℂ K 2 μ; let toL2C := SchwartzMap.toLpCLM ℂ ℂ 2 μ
  let A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ (K →L[ℂ] K) :=
    mk'
      { toFun := fun φ ↦
          { toFun := fun ψ ↦ ⟪toL2C ψ, toL2C φ⟫_ℂ • (1 : K →L[ℂ] K)
            map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, inner_add_left, add_smul]
            map_smul' := fun c ψ ↦ by
              change ⟪toL2C (c • ψ), toL2C φ⟫_ℂ • (1 : K →L[ℂ] K) =
                starRingEnd ℂ c • (⟪toL2C ψ, toL2C φ⟫_ℂ • (1 : K →L[ℂ] K))
              rw [map_smul, inner_smul_left, smul_smul] }
        map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun v ↦ by
          change (⟪toL2C ψ, toL2C (φ₁ + φ₂)⟫_ℂ • (1 : K →L[ℂ] K)) v =
            (⟪toL2C ψ, toL2C φ₁⟫_ℂ • (1 : K →L[ℂ] K)) v +
              (⟪toL2C ψ, toL2C φ₂⟫_ℂ • (1 : K →L[ℂ] K)) v
          rw [map_add, inner_add_right, add_smul]; rfl
        map_smul' := fun c φ ↦ LinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun v ↦ by
          change (⟪toL2C ψ, toL2C (c • φ)⟫_ℂ • (1 : K →L[ℂ] K)) v =
            (c • (⟪toL2C ψ, toL2C φ⟫_ℂ • (1 : K →L[ℂ] K))) v
          rw [map_smul, inner_smul_right, mul_smul] }
      (((toL2C.continuous.comp continuous_snd).inner (𝕜 := ℂ)
        (toL2C.continuous.comp continuous_fst)).smul
        (continuous_const : Continuous fun _ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ×
          𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ (1 : K →L[ℂ] K)))
  let B : ContSesqForm (EuclideanSpace ℝ (Fin d)) K ℂ :=
    mk'
      { toFun := fun Ψ ↦
          { toFun := fun Φ ↦ ⟪toL2K Φ, toL2K Ψ⟫_ℂ
            map_add' := fun Φ₁ Φ₂ ↦ by
              change ⟪toL2K (Φ₁ + Φ₂), toL2K Ψ⟫_ℂ = ⟪toL2K Φ₁, toL2K Ψ⟫_ℂ + ⟪toL2K Φ₂, toL2K Ψ⟫_ℂ
              rw [map_add, inner_add_left]
            map_smul' := fun c Φ ↦ by
              change ⟪toL2K (c • Φ), toL2K Ψ⟫_ℂ = starRingEnd ℂ c • ⟪toL2K Φ, toL2K Ψ⟫_ℂ
              rw [map_smul, inner_smul_left]; rfl }
        map_add' := fun Ψ₁ Ψ₂ ↦ LinearMap.ext fun Φ ↦ by
          change ⟪toL2K Φ, toL2K (Ψ₁ + Ψ₂)⟫_ℂ = ⟪toL2K Φ, toL2K Ψ₁⟫_ℂ + ⟪toL2K Φ, toL2K Ψ₂⟫_ℂ
          rw [map_add, inner_add_right]
        map_smul' := fun c Ψ ↦ LinearMap.ext fun Φ ↦ by
          change ⟪toL2K Φ, toL2K (c • Ψ)⟫_ℂ = c • ⟪toL2K Φ, toL2K Ψ⟫_ℂ
          rw [map_smul, inner_smul_right]; rfl }
      ((toL2K.continuous.comp continuous_snd).inner (toL2K.continuous.comp continuous_fst))
  have hA_eq : ∀ φ ψ, A φ ψ = ⟪ψ.toLp 2 μ, φ.toLp 2 μ⟫_ℂ • (1 : K →L[ℂ] K) := fun _ _ ↦ rfl
  have hHerm : A.IsHermitian := fun ψ ↦ by
    rw [isSelfAdjoint_iff, hA_eq, star_smul, star_one, ← starRingEnd_apply, inner_self_conj]
  have hB_eq : A.extendVec = B :=
    A.extendVec_eq_of_smulVec (fun ψ φ v w ↦ by
      change ⟪toL2K (SchwartzMap.smulVec φ w), toL2K (SchwartzMap.smulVec ψ v)⟫_ℂ =
        ⟪w, (⟪φ.toLp 2 μ, ψ.toLp 2 μ⟫_ℂ • (1 : K →L[ℂ] K)) v⟫_ℂ
      simp only [toL2K, SchwartzMap.toLpCLM_apply, _root_.smul_apply, one_apply_eq_self,
        inner_smul_right, SchwartzMap.inner_toLp_smulVec, mul_comm]) |>.symm
  have hnorm_one : ‖(1 : K →L[ℂ] K)‖ = 1 := ContinuousLinearMap.norm_id
  have hA_le : A.lpNorm ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using A.lpNorm_le_ofReal zero_le_one fun φ ψ ↦ by
      rw [hA_eq, norm_smul, hnorm_one, mul_one, one_mul, mul_comm ‖φ.toLp 2 μ‖]
      exact norm_inner_le_norm _ _
  have hB_le : A.extendVec.lpNorm ≤ 1 := by
    rw [hB_eq]
    simpa only [ENNReal.ofReal_one] using B.lpNorm_le_ofReal zero_le_one fun Ψ Φ ↦ by
      change ‖⟪Φ.toLp 2 μ, Ψ.toLp 2 μ⟫_ℂ‖ ≤ 1 * ‖Ψ.toLp 2 μ‖ * ‖Φ.toLp 2 μ‖
      rw [one_mul, mul_comm ‖Ψ.toLp 2 μ‖]; exact norm_inner_le_norm _ _
  have hA_ge : 1 ≤ A.lpNorm := by
    let ψ₀ := SchwartzMap.hermitePiSchwartz d 0
    have h1 : ‖A ψ₀ ψ₀‖ₑ ≤ A.lpNorm * ‖ψ₀.toLp 2 μ‖ₑ * ‖ψ₀.toLp 2 μ‖ₑ :=
      A.enorm_apply_le_lpNorm ψ₀ ψ₀
    have hn : ‖ψ₀.toLp 2 μ‖ₑ = 1 := by
      rw [← ofReal_norm, norm_hermitePiSchwartz_zero_toLp d, ENNReal.ofReal_one]
    have hinner1 : ⟪ψ₀.toLp 2 μ, ψ₀.toLp 2 μ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_hermitePiSchwartz_zero_toLp d]; simp
    have hval : ‖A ψ₀ ψ₀‖ₑ = 1 := by
      rw [hA_eq, hinner1, one_smul, ← ofReal_norm, hnorm_one, ENNReal.ofReal_one]
    simpa only [hn, hval, mul_one] using h1
  have hA_norm : A.lpNorm = 1 := le_antisymm hA_le hA_ge
  refine ⟨A, hA_eq, hHerm, fun Ψ Φ ↦ ?_, hA_norm,
    le_antisymm hB_le (hA_norm ▸ lpNorm_le_lpNorm_extendVec A)⟩
  rw [hB_eq]; rfl

/-- Non-vacuity witness on `K = ℓ²(ℕ, ℂ)`: `(φ, ψ) ↦ ⟪ψ.toLp 2, φ.toLp 2⟫_ℂ • 1` is Hermitian,
extends to `(Ψ, Φ) ↦ ⟪Φ.toLp 2, Ψ.toLp 2⟫_ℂ`, and has `lpNorm = 1` and `extendVec.lpNorm = 1`. -/
theorem innerForm_lp_witness (d : ℕ) :
    ∃ A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ φ ψ, A φ ψ =
        ⟪ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ • 1) ∧
      A.IsHermitian ∧
      (∀ Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin d), lp (fun _ : ℕ ↦ ℂ) 2),
        A.extendVec Ψ Φ =
          ⟪Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
            Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ) ∧
      A.lpNorm = 1 ∧ A.extendVec.lpNorm = 1 :=
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h; simp at h0⟩⟩
  innerForm_witness_of_nontrivial d

end NonVacuity

end ContSesqForm

end PhaseSpace
