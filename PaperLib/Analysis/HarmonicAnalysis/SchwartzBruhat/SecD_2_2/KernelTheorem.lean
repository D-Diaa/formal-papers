/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.HardySobolev
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.SchwartzRange

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Nuclearity, Completed Projective Tensor Products, Kernel Theorem, and Hardy–Sobolev Embeddings

This module establishes the nuclear Fréchet structure of `SchwartzPosReal`, constructs the product
Schwartz space `SchwartzPosRealProd` on `ℝ≥0ˣ × ℝ≥0ˣ`, identifies its completed projective tensor
product `CompletedProjectiveTensor ℂ SchwartzPosReal SchwartzPosReal ≃L[ℂ] SchwartzPosRealProd`,
proves the bilinear Schwartz kernel theorem on `SchwartzPosReal` and its transfer to any
topologically isomorphic spaces (in particular `ℝ_{>0}`-modulated isotypes), and constructs the
canonical dense, injective, equivariant continuous embedding
`schwartzPosRealToHardySobolev s : SchwartzPosReal →L[ℂ] HardySobolevSpace ofPosReal μ 0 s`.

## Main declarations

* `SchwartzBruhat.euclidFinOneCLE`, `SchwartzBruhat.schwartzRealEquivFinOne`,
  `SchwartzBruhat.schwartzPosRealEquivFinOne`, `SchwartzBruhat.schwartzPosReal_isNuclearSpace`,
  `SchwartzBruhat.schwartzPosReal_isSchwartzSpace`,
  `SchwartzBruhat.schwartzPosReal_isFrechetSpace`: nuclear Fréchet and Schwartz space structures
  on `SchwartzPosReal`.
* `SchwartzBruhat.SchwartzPosRealProd`, `SchwartzBruhat.SchwartzPosRealProd.prodMul`,
  `SchwartzBruhat.euclidFinTwoEquivProd`, `SchwartzBruhat.schwartzPosRealProdEquivFinTwo`,
  `SchwartzBruhat.schwartzPosRealCompletedTensorEquiv`,
  `SchwartzBruhat.schwartzPosRealCompletedTensorEquiv_tmul`,
  `SchwartzBruhat.schwartzPosRealProd_isNuclearSpace`: product Schwartz space on `ℝ≥0ˣ × ℝ≥0ˣ`,
  completed projective tensor isomorphism, and nuclearity.
* `SchwartzBruhat.existsUnique_kernel_of_continuous_bilinear`,
  `SchwartzBruhat.completedProjectiveTensorEquivOfSchwartzPosReal`,
  `SchwartzBruhat.completedProjectiveTensorEquivOfSchwartzPosReal_tmul`,
  `SchwartzBruhat.existsUnique_kernel_of_continuous_bilinear_of_equiv`,
  `SchwartzBruhat.isNuclearSpace_of_continuousLinearEquiv_schwartzPosReal`: bilinear Schwartz
  kernel theorem on `SchwartzPosReal` and transfer along topological isomorphisms.
* `SchwartzBruhat.sobolevWeightedVolume`, `SchwartzBruhat.memLp_hardySobolev_of_schwartzPosReal`,
  `SchwartzBruhat.schwartzPosRealToHardySobolev`,
  `SchwartzBruhat.schwartzPosRealToHardySobolev_injective`,
  `SchwartzBruhat.schwartzPosRealToHardySobolev_equivariant`,
  `SchwartzBruhat.schwartzPosRealToHardySobolev_denseRange`: dense equivariant continuous
  embedding of `SchwartzPosReal` into `HardySobolevSpace ModulatedGroup.ofPosReal
  posRealHaarMeasure 0 s` for every `s : ℝ`.

## Source correspondence

* Nuclearity, completed projective tensor products, bilinear kernel theorem, and dense equivariant
  Hardy–Sobolev embeddings for `SchwartzPosReal` on `ℝ≥0ˣ`.
-/

@[expose] public section

open Filter LocallyConvex MeasureTheory Set Topology
open scoped ENNReal NNReal SchwartzMap TensorProduct Uniformity

namespace SchwartzBruhat

open PaperLib.SchwartzBruhat
open scoped PaperLib.SchwartzBruhat

/-! ### Section 1: Nuclearity and Fréchet structure of `SchwartzPosReal` -/

section NuclearAndFrechet

/-- Canonical continuous `ℝ`-linear equivalence `ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclidFinOneCLE : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x
     invFun := fun v ↦ v 0
     left_inv := fun _ ↦ rfl
     right_inv := fun v ↦ by ext i; rw [Fin.eq_zero i]
     map_add' := fun _ _ ↦ by ext i; rfl
     map_smul' := fun _ _ ↦ by ext i; rfl } :
    ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearEquiv

/-- Evaluation of `euclidFinOneCLE` at any coordinate `i : Fin 1`. -/
@[simp] theorem euclidFinOneCLE_apply (x : ℝ) (i : Fin 1) :
    euclidFinOneCLE x i = x := rfl

/-- Evaluation of `euclidFinOneCLE.symm`. -/
@[simp] theorem euclidFinOneCLE_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclidFinOneCLE.symm v = v 0 := rfl

/-- Continuous `ℂ`-linear equivalence on Schwartz spaces induced by a real continuous linear
equivalence `e : E ≃L[ℝ] F` of domains. -/
noncomputable def schwartzCompCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    𝓢(F, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  left_inv f := by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  right_inv g := by ext y; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).continuous
  continuous_invFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm).continuous

/-- Evaluation of `schwartzCompCLE`. -/
@[simp] theorem schwartzCompCLE_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : 𝓢(F, ℂ)) (x : E) :
    schwartzCompCLE e f x = f (e x) := rfl

/-- Evaluation of `(schwartzCompCLE e).symm`. -/
@[simp] theorem schwartzCompCLE_symm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (g : 𝓢(E, ℂ)) (y : F) :
    (schwartzCompCLE e).symm g y = g (e.symm y) := rfl

/-- Canonical continuous `ℂ`-linear equivalence `𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
noncomputable def schwartzRealEquivFinOne :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  schwartzCompCLE euclidFinOneCLE.symm

/-- Evaluation of `schwartzRealEquivFinOne`. -/
@[simp] theorem schwartzRealEquivFinOne_apply (f : 𝓢(ℝ, ℂ)) (v : EuclideanSpace ℝ (Fin 1)) :
    schwartzRealEquivFinOne f v = f (v 0) := rfl

/-- Evaluation of `schwartzRealEquivFinOne.symm`. -/
@[simp] theorem schwartzRealEquivFinOne_symm_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : ℝ) :
    schwartzRealEquivFinOne.symm g x = g (euclidFinOneCLE x) := rfl

/-- Canonical continuous `ℂ`-linear equivalence
`SchwartzPosReal ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
noncomputable def schwartzPosRealEquivFinOne :
    SchwartzPosReal ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  schwartzPosRealEquiv.trans schwartzRealEquivFinOne

/-- Evaluation of `schwartzPosRealEquivFinOne`. -/
@[simp] theorem schwartzPosRealEquivFinOne_apply (f : SchwartzPosReal)
    (v : EuclideanSpace ℝ (Fin 1)) :
    schwartzPosRealEquivFinOne f v = f.toSchwartz (v 0) := rfl

/-- Evaluation of `schwartzPosRealEquivFinOne.symm` on `ℝ≥0ˣ`. -/
theorem schwartzPosRealEquivFinOne_symm_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (t : ℝ≥0ˣ) :
    schwartzPosRealEquivFinOne.symm g t = g (euclidFinOneCLE (posRealLogEquiv t)) := rfl

/-- The defining family of complex seminorms on `SchwartzPosReal`. -/
noncomputable def schwartzPosRealComplexSeminormFamily :
    SeminormFamily ℂ SchwartzPosReal (ℕ × ℕ) :=
  (schwartzSeminormFamily ℂ ℝ ℂ).comp schwartzPosRealEquiv.toLinearMap

/-- The topology of `SchwartzPosReal` is generated by `schwartzPosRealComplexSeminormFamily`. -/
theorem schwartzPosReal_withSeminormsComplex :
    WithSeminorms schwartzPosRealComplexSeminormFamily := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hS := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (schwartz_withSeminorms ℂ ℝ ℂ)
  rw [show 𝓝 (0 : SchwartzPosReal) = Filter.comap SchwartzPosReal.toSchwartz (𝓝 0) from
    schwartzPosRealUniformEquiv.toHomeomorph.isInducing.nhds_eq_comap 0, hS, Filter.comap_iInf]
  refine iInf_congr fun m ↦ ?_
  rw [Filter.comap_comap]
  rfl

/-- `SchwartzPosReal` is a nuclear locally convex `ℂ`-vector space. -/
theorem schwartzPosReal_isNuclearSpace : IsNuclearSpace ℂ SchwartzPosReal :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.isNuclearSpace 1
  IsNuclearSpace.of_continuousLinearEquiv schwartzPosRealEquivFinOne

/-- `SchwartzPosReal` is a Schwartz locally convex `ℂ`-vector space. -/
theorem schwartzPosReal_isSchwartzSpace : IsSchwartzSpace ℂ SchwartzPosReal :=
  let _ : IsNuclearSpace ℂ SchwartzPosReal := schwartzPosReal_isNuclearSpace
  IsNuclearSpace.toIsSchwartzSpace

/-- `SchwartzPosReal` is a complex Fréchet space. -/
theorem schwartzPosReal_isFrechetSpace : IsFrechetSpace ℂ SchwartzPosReal :=
  IsFrechetSpace.of_withSeminorms schwartzPosReal_withSeminormsComplex

end NuclearAndFrechet

/-! ### Section 2: Product Schwartz space `SchwartzPosRealProd` and completed tensor product -/

/-- The product Schwartz space on `ℝ≥0ˣ × ℝ≥0ˣ`, representing
`(s, t) ↦ toSchwartz (posRealLogEquiv s, posRealLogEquiv t)`. -/
structure SchwartzPosRealProd where
  /-- The underlying Schwartz function on `(ℝ × ℝ, +)` obtained via `posRealLogEquiv`. -/
  toSchwartz : 𝓢(ℝ × ℝ, ℂ)

namespace SchwartzPosRealProd

/-- Coerce `f : SchwartzPosRealProd` to `(s, t) ↦ f.toSchwartz (log s, log t)` on
`ℝ≥0ˣ × ℝ≥0ˣ`. -/
noncomputable instance instFunLike : FunLike SchwartzPosRealProd (ℝ≥0ˣ × ℝ≥0ˣ) ℂ where
  coe f p := f.toSchwartz (posRealLogEquiv p.1, posRealLogEquiv p.2)
  coe_injective f g h := by
    cases f; cases g; congr 1; ext ⟨x, y⟩
    simpa only [Homeomorph.apply_symm_apply] using
      congr_fun h (posRealLogEquiv.symm x, posRealLogEquiv.symm y)

/-- Evaluation formula for `SchwartzPosRealProd`. -/
@[simp] theorem coe_apply (f : SchwartzPosRealProd) (p : ℝ≥0ˣ × ℝ≥0ˣ) :
    f p = f.toSchwartz (posRealLogEquiv p.1, posRealLogEquiv p.2) := rfl

/-- Evaluation of the underlying Schwartz function on `ℝ × ℝ`. -/
theorem toSchwartz_apply (f : SchwartzPosRealProd) (x y : ℝ) :
    f.toSchwartz (x, y) = f (posRealLogEquiv.symm x, posRealLogEquiv.symm y) := by
  simp only [coe_apply, Homeomorph.apply_symm_apply]

/-- Extensionality for `SchwartzPosRealProd`. -/
@[ext] theorem ext {f g : SchwartzPosRealProd} (h : ∀ p : ℝ≥0ˣ × ℝ≥0ˣ, f p = g p) : f = g :=
  DFunLike.ext f g h

/-- Every element of `SchwartzPosRealProd` is continuous on `ℝ≥0ˣ × ℝ≥0ˣ`. -/
instance instContinuousMapClass : ContinuousMapClass SchwartzPosRealProd (ℝ≥0ˣ × ℝ≥0ˣ) ℂ where
  map_continuous f :=
    f.toSchwartz.continuous.comp
      ((posRealLogEquiv.continuous.comp continuous_fst).prodMk
        (posRealLogEquiv.continuous.comp continuous_snd))

noncomputable instance instZero : Zero SchwartzPosRealProd := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add SchwartzPosRealProd :=
  ⟨fun f g ↦ ⟨f.toSchwartz + g.toSchwartz⟩⟩

noncomputable instance instNeg : Neg SchwartzPosRealProd := ⟨fun f ↦ ⟨-f.toSchwartz⟩⟩

noncomputable instance instSub : Sub SchwartzPosRealProd :=
  ⟨fun f g ↦ ⟨f.toSchwartz - g.toSchwartz⟩⟩

noncomputable instance instNSMul : SMul ℕ SchwartzPosRealProd := ⟨fun n f ↦ ⟨n • f.toSchwartz⟩⟩

noncomputable instance instZSMul : SMul ℤ SchwartzPosRealProd := ⟨fun n f ↦ ⟨n • f.toSchwartz⟩⟩

noncomputable instance instSMulReal : SMul ℝ SchwartzPosRealProd := ⟨fun c f ↦ ⟨c • f.toSchwartz⟩⟩

noncomputable instance instSMulComplex : SMul ℂ SchwartzPosRealProd :=
  ⟨fun c f ↦ ⟨c • f.toSchwartz⟩⟩

instance : IsZeroApply SchwartzPosRealProd where

instance : IsAddApply SchwartzPosRealProd where

instance : IsNegApply SchwartzPosRealProd where

instance : IsSubApply SchwartzPosRealProd where

instance : IsSMulApply ℕ SchwartzPosRealProd where

instance : IsSMulApply ℤ SchwartzPosRealProd where

instance : IsSMulApply ℝ SchwartzPosRealProd where

instance : IsSMulApply ℂ SchwartzPosRealProd where

/-- `toSchwartz` preserves `0`. -/
@[simp] theorem zero_toSchwartz : (0 : SchwartzPosRealProd).toSchwartz = 0 := rfl

/-- `toSchwartz` preserves addition. -/
@[simp] theorem add_toSchwartz (f g : SchwartzPosRealProd) :
    (f + g).toSchwartz = f.toSchwartz + g.toSchwartz := rfl

/-- `toSchwartz` preserves negation. -/
@[simp] theorem neg_toSchwartz (f : SchwartzPosRealProd) : (-f).toSchwartz = -f.toSchwartz := rfl

/-- `toSchwartz` preserves subtraction. -/
@[simp] theorem sub_toSchwartz (f g : SchwartzPosRealProd) :
    (f - g).toSchwartz = f.toSchwartz - g.toSchwartz := rfl

/-- `toSchwartz` preserves real scalar multiplication. -/
@[simp] theorem smul_real_toSchwartz (c : ℝ) (f : SchwartzPosRealProd) :
    (c • f).toSchwartz = c • f.toSchwartz := rfl

/-- `toSchwartz` preserves complex scalar multiplication. -/
@[simp] theorem smul_complex_toSchwartz (c : ℂ) (f : SchwartzPosRealProd) :
    (c • f).toSchwartz = c • f.toSchwartz := rfl

/-- Additive commutative group structure on `SchwartzPosRealProd`. -/
noncomputable instance instAddCommGroup : AddCommGroup SchwartzPosRealProd :=
  fast_instance% FunLike.addCommGroup

/-- Real vector space structure on `SchwartzPosRealProd`. -/
noncomputable instance instModuleReal : Module ℝ SchwartzPosRealProd :=
  fast_instance% FunLike.module

/-- Complex vector space structure on `SchwartzPosRealProd`. -/
noncomputable instance instModuleComplex : Module ℂ SchwartzPosRealProd :=
  fast_instance% FunLike.module

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `SchwartzPosRealProd`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ SchwartzPosRealProd := FunLike.isScalarTower

/-- Uniform structure on `SchwartzPosRealProd` induced by `toSchwartz`. -/
noncomputable instance instUniformSpace : UniformSpace SchwartzPosRealProd :=
  UniformSpace.comap SchwartzPosRealProd.toSchwartz inferInstance

/-- The canonical uniform equivalence `SchwartzPosRealProd ≃ᵤ 𝓢(ℝ × ℝ, ℂ)`. -/
noncomputable def toUniformEquiv : SchwartzPosRealProd ≃ᵤ 𝓢(ℝ × ℝ, ℂ) where
  toFun := SchwartzPosRealProd.toSchwartz
  invFun := SchwartzPosRealProd.mk
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- The canonical continuous `ℂ`-linear equivalence `SchwartzPosRealProd ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)`. -/
noncomputable def toContinuousLinearEquiv : SchwartzPosRealProd ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) where
  toFun := SchwartzPosRealProd.toSchwartz
  invFun := SchwartzPosRealProd.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := toUniformEquiv.continuous
  continuous_invFun := toUniformEquiv.symm.continuous

/-- The `ℝ`-linear map `SchwartzPosRealProd →ₗ[ℝ] 𝓢(ℝ × ℝ, ℂ)` underlying `toSchwartz`. -/
noncomputable def toSchwartzLinearMapReal : SchwartzPosRealProd →ₗ[ℝ] 𝓢(ℝ × ℝ, ℂ) :=
  ⟨⟨SchwartzPosRealProd.toSchwartz, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- The defining family of real seminorms on `SchwartzPosRealProd`. -/
noncomputable def seminormFamily : SeminormFamily ℝ SchwartzPosRealProd (ℕ × ℕ) :=
  (schwartzSeminormFamily ℝ (ℝ × ℝ) ℂ).comp toSchwartzLinearMapReal

/-- Evaluation of `SchwartzPosRealProd.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (m : ℕ × ℕ) (f : SchwartzPosRealProd) :
    seminormFamily m f = schwartzSeminormFamily ℝ (ℝ × ℝ) ℂ m f.toSchwartz := rfl

/-- `SchwartzPosRealProd` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup SchwartzPosRealProd :=
  ⟨toUniformEquiv.symm.uniformContinuous.comp (uniformContinuous_sub.comp
    (toUniformEquiv.uniformContinuous.prodMap toUniformEquiv.uniformContinuous))⟩

/-- `SchwartzPosRealProd` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup SchwartzPosRealProd := inferInstance

/-- Scalar multiplication by `ℝ` is jointly continuous on `SchwartzPosRealProd`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ SchwartzPosRealProd :=
  ⟨toUniformEquiv.symm.continuous.comp
    (continuous_fst.smul (toUniformEquiv.continuous.comp continuous_snd))⟩

/-- Scalar multiplication by `ℂ` is jointly continuous on `SchwartzPosRealProd`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ SchwartzPosRealProd :=
  ⟨toUniformEquiv.symm.continuous.comp
    (continuous_fst.smul (toUniformEquiv.continuous.comp continuous_snd))⟩

/-- The topology on `SchwartzPosRealProd` is induced by `SchwartzPosRealProd.seminormFamily`. -/
theorem withSeminorms : WithSeminorms seminormFamily := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hS := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
    (schwartz_withSeminorms ℝ (ℝ × ℝ) ℂ)
  rw [show 𝓝 (0 : SchwartzPosRealProd) = Filter.comap SchwartzPosRealProd.toSchwartz (𝓝 0) from
    toUniformEquiv.toHomeomorph.isInducing.nhds_eq_comap 0, hS, Filter.comap_iInf]
  refine iInf_congr fun m ↦ ?_
  rw [Filter.comap_comap]
  rfl

/-- `SchwartzPosRealProd` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ SchwartzPosRealProd :=
  withSeminorms.toLocallyConvexSpace

/-- `SchwartzPosRealProd` is Hausdorff. -/
instance instT2Space : T2Space SchwartzPosRealProd :=
  toUniformEquiv.toHomeomorph.isEmbedding.t2Space

/-- `SchwartzPosRealProd` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace SchwartzPosRealProd :=
  toUniformEquiv.completeSpace_iff.mpr inferInstance

/-- Pointwise bilinear tensor product `(f, g) ↦ ((s, t) ↦ f s * g t)` from `SchwartzPosReal`
into `SchwartzPosRealProd`. -/
noncomputable def prodMul : SchwartzPosReal →ₗ[ℂ] SchwartzPosReal →ₗ[ℂ] SchwartzPosRealProd where
  toFun f :=
    { toFun := fun g ↦ ⟨SchwartzMap.prodMul f.toSchwartz g.toSchwartz⟩
      map_add' := fun g₁ g₂ ↦ by
        ext ⟨s, t⟩
        simp only [coe_apply, SchwartzMap.prodMul_apply, add_apply,
          SchwartzPosReal.add_toSchwartz, mul_add]
      map_smul' := fun c g ↦ by
        ext ⟨s, t⟩
        simp only [coe_apply, RingHom.id_apply, SchwartzMap.prodMul_apply, smul_apply,
          SchwartzPosReal.smul_complex_toSchwartz, smul_eq_mul, mul_left_comm] }
  map_add' f₁ f₂ := by
    ext g ⟨s, t⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, coe_apply,
      SchwartzMap.prodMul_apply, add_apply, SchwartzPosReal.add_toSchwartz, add_mul]
  map_smul' c f := by
    ext g ⟨s, t⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, coe_apply,
      SchwartzMap.prodMul_apply, smul_apply, SchwartzPosReal.smul_complex_toSchwartz,
      smul_eq_mul, mul_assoc]

/-- Underlying Schwartz function of `SchwartzPosRealProd.prodMul f g`. -/
@[simp] theorem prodMul_toSchwartz (f g : SchwartzPosReal) :
    (prodMul f g).toSchwartz = SchwartzMap.prodMul f.toSchwartz g.toSchwartz := rfl

/-- Pointwise evaluation formula for `SchwartzPosRealProd.prodMul`. -/
theorem prodMul_apply (f g : SchwartzPosReal) (s t : ℝ≥0ˣ) :
    prodMul f g (s, t) = f s * g t := by
  simp only [coe_apply, prodMul_toSchwartz, SchwartzMap.prodMul_apply, SchwartzPosReal.coe_apply]

end SchwartzPosRealProd

section CompletedTensorIso

/-- Continuous `ℝ`-linear equivalence `EuclideanSpace ℝ (Fin (1 + 1)) ≃L[ℝ] ℝ × ℝ`. -/
noncomputable def euclidFinTwoEquivProd : EuclideanSpace ℝ (Fin (1 + 1)) ≃L[ℝ] ℝ × ℝ :=
  ({ toFun := fun x ↦ (x 0, x 1)
     invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
     left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
     right_inv := fun ⟨_, _⟩ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗ[ℝ] ℝ × ℝ).toContinuousLinearEquiv

/-- Evaluation of `euclidFinTwoEquivProd`. -/
@[simp] theorem euclidFinTwoEquivProd_apply (x : EuclideanSpace ℝ (Fin (1 + 1))) :
    euclidFinTwoEquivProd x = (x 0, x 1) := rfl

/-- First coordinate of `euclidFinTwoEquivProd.symm`. -/
@[simp] theorem euclidFinTwoEquivProd_symm_apply_zero (p : ℝ × ℝ) :
    euclidFinTwoEquivProd.symm p 0 = p.1 := rfl

/-- Second coordinate of `euclidFinTwoEquivProd.symm`. -/
@[simp] theorem euclidFinTwoEquivProd_symm_apply_one (p : ℝ × ℝ) :
    euclidFinTwoEquivProd.symm p 1 = p.2 := rfl

/-- Canonical continuous `ℂ`-linear equivalence
`SchwartzPosRealProd ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (1 + 1)), ℂ)`. -/
noncomputable def schwartzPosRealProdEquivFinTwo :
    SchwartzPosRealProd ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (1 + 1)), ℂ) :=
  SchwartzPosRealProd.toContinuousLinearEquiv.trans (schwartzCompCLE euclidFinTwoEquivProd)

/-- Evaluation of `schwartzPosRealProdEquivFinTwo`. -/
@[simp] theorem schwartzPosRealProdEquivFinTwo_apply (f : SchwartzPosRealProd)
    (x : EuclideanSpace ℝ (Fin (1 + 1))) :
    schwartzPosRealProdEquivFinTwo f x = f.toSchwartz (x 0, x 1) := rfl

/-- `schwartzPosRealProdEquivFinTwo` intertwines `SchwartzPosRealProd.prodMul` with
`SchwartzMap.tensorMul`. -/
theorem schwartzPosRealProdEquivFinTwo_prodMul (f g : SchwartzPosReal) :
    schwartzPosRealProdEquivFinTwo (SchwartzPosRealProd.prodMul f g) =
      SchwartzMap.tensorMul (schwartzPosRealEquivFinOne f) (schwartzPosRealEquivFinOne g) := by
  ext x
  rw [schwartzPosRealProdEquivFinTwo_apply, SchwartzPosRealProd.prodMul_toSchwartz,
    SchwartzMap.prodMul_apply, SchwartzMap.tensorMul_apply,
    schwartzPosRealEquivFinOne_apply, schwartzPosRealEquivFinOne_apply]
  rfl

/-- Functorial equivalence on `CompletedProjectiveTensor` induced by continuous linear equivalences
on both factors. -/
noncomputable def completedProjectiveTensorCongr
    {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂) :
    CompletedProjectiveTensor ℂ E₁ F₁ ≃L[ℂ] CompletedProjectiveTensor ℂ E₂ F₂ where
  toLinearMap :=
    (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).toLinearMap
  invFun :=
    CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap
  left_inv u := by
    have h1 : e₁.symm.toContinuousLinearMap.comp e₁.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ E₁ := by ext x; simp
    have h2 : e₂.symm.toContinuousLinearMap.comp e₂.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ F₁ := by ext y; simp
    have hcomp :
        (CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap
          e₂.symm.toContinuousLinearMap).comp
          (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ (CompletedProjectiveTensor ℂ E₁ F₁) := by
      rw [← CompletedProjectiveTensor.map_comp, h1, h2, CompletedProjectiveTensor.map_id]
    exact DFunLike.congr_fun hcomp u
  right_inv v := by
    have h1 : e₁.toContinuousLinearMap.comp e₁.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ E₂ := by ext x; simp
    have h2 : e₂.toContinuousLinearMap.comp e₂.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ F₂ := by ext y; simp
    have hcomp :
        (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).comp
          (CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap
            e₂.symm.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ (CompletedProjectiveTensor ℂ E₂ F₂) := by
      rw [← CompletedProjectiveTensor.map_comp, h1, h2, CompletedProjectiveTensor.map_id]
    exact DFunLike.congr_fun hcomp v
  continuous_toFun :=
    (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).continuous
  continuous_invFun :=
    (CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap
      e₂.symm.toContinuousLinearMap).continuous

/-- Action of `completedProjectiveTensorCongr` on pure tensors. -/
theorem completedProjectiveTensorCongr_tmul
    {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂) (x : E₁) (y : F₁) :
    completedProjectiveTensorCongr e₁ e₂ (CompletedProjectiveTensor.tmul ℂ E₁ F₁ x y) =
      CompletedProjectiveTensor.tmul ℂ E₂ F₂ (e₁ x) (e₂ y) :=
  CompletedProjectiveTensor.map_tmul e₁.toContinuousLinearMap e₂.toContinuousLinearMap x y

/-- Canonical completed projective tensor product isomorphism
`CompletedProjectiveTensor ℂ SchwartzPosReal SchwartzPosReal ≃L[ℂ] SchwartzPosRealProd`. -/
noncomputable def schwartzPosRealCompletedTensorEquiv :
    CompletedProjectiveTensor ℂ SchwartzPosReal SchwartzPosReal ≃L[ℂ] SchwartzPosRealProd :=
  (completedProjectiveTensorCongr schwartzPosRealEquivFinOne schwartzPosRealEquivFinOne).trans
    ((SchwartzMap.completedProjectiveTensorCLE 1 1).trans schwartzPosRealProdEquivFinTwo.symm)

/-- `schwartzPosRealCompletedTensorEquiv` sends pure tensors `tmul f g` to
`SchwartzPosRealProd.prodMul f g`. -/
theorem schwartzPosRealCompletedTensorEquiv_tmul (f g : SchwartzPosReal) :
    schwartzPosRealCompletedTensorEquiv
        (CompletedProjectiveTensor.tmul ℂ SchwartzPosReal SchwartzPosReal f g) =
      SchwartzPosRealProd.prodMul f g := by
  apply schwartzPosRealProdEquivFinTwo.injective
  simp only [schwartzPosRealCompletedTensorEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, completedProjectiveTensorCongr_tmul,
    SchwartzMap.completedProjectiveTensorCLE_tmul, schwartzPosRealProdEquivFinTwo_prodMul]

/-- `SchwartzPosRealProd` is a nuclear locally convex `ℂ`-vector space. -/
theorem schwartzPosRealProd_isNuclearSpace : IsNuclearSpace ℂ SchwartzPosRealProd :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (1 + 1)), ℂ) :=
    SchwartzMap.isNuclearSpace (1 + 1)
  IsNuclearSpace.of_continuousLinearEquiv schwartzPosRealProdEquivFinTwo

/-- `SchwartzPosRealProd` is a Schwartz locally convex `ℂ`-vector space. -/
theorem schwartzPosRealProd_isSchwartzSpace : IsSchwartzSpace ℂ SchwartzPosRealProd :=
  let _ : IsNuclearSpace ℂ SchwartzPosRealProd := schwartzPosRealProd_isNuclearSpace
  IsNuclearSpace.toIsSchwartzSpace

end CompletedTensorIso

/-! ### Section 3: Bilinear kernel theorem on `SchwartzPosReal` and transfer to isotypes -/

section KernelTheorem

private theorem exists_seminorm_bound_of_continuous_bilinear
    (B : SchwartzPosReal →ₗ[ℂ] SchwartzPosReal →ₗ[ℂ] ℂ)
    (hB : Continuous (fun p : SchwartzPosReal × SchwartzPosReal ↦ B p.1 p.2)) :
    ∃ (p q : Seminorm ℂ SchwartzPosReal) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ f g : SchwartzPosReal, ‖B f g‖ ≤ (C : ℝ) * p f * q g := by
  have hpre : (fun p : SchwartzPosReal × SchwartzPosReal ↦ B p.1 p.2) ⁻¹' Metric.ball 0 1 ∈
      𝓝 ((0 : SchwartzPosReal), (0 : SchwartzPosReal)) := by
    refine hB.continuousAt.preimage_mem_nhds ?_
    simp [Metric.ball_mem_nhds]
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := hpre
  obtain ⟨s₁, r₁, hr₁, hs₁⟩ := (schwartzPosReal_withSeminormsComplex.mem_nhds_iff 0 U).mp hU
  obtain ⟨s₂, r₂, hr₂, hs₂⟩ := (schwartzPosReal_withSeminormsComplex.mem_nhds_iff 0 V).mp hV
  let p : Seminorm ℂ SchwartzPosReal := s₁.sup schwartzPosRealComplexSeminormFamily
  let q : Seminorm ℂ SchwartzPosReal := s₂.sup schwartzPosRealComplexSeminormFamily
  have hp : Continuous p := schwartzPosReal_withSeminormsComplex.continuous_finsetSup_seminorm s₁
  have hq : Continuous q := schwartzPosReal_withSeminormsComplex.continuous_finsetSup_seminorm s₂
  have hCnonneg : 0 ≤ 4 / (r₁ * r₂) := by positivity
  refine ⟨p, q, ⟨4 / (r₁ * r₂), hCnonneg⟩, hp, hq, fun f g ↦ ?_⟩
  change ‖B f g‖ ≤ 4 / (r₁ * r₂) * p f * q g
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ‖B f g‖ ≤ 4 / (r₁ * r₂) * (p f + ε) * (q g + ε) := by
    intro ε hε
    have hpf : 0 < p f + ε := add_pos_of_nonneg_of_pos (apply_nonneg p f) hε
    have hqg : 0 < q g + ε := add_pos_of_nonneg_of_pos (apply_nonneg q g) hε
    let a : ℝ := (r₁ / 2) / (p f + ε)
    let b : ℝ := (r₂ / 2) / (q g + ε)
    have ha : 0 < a := div_pos (half_pos hr₁) hpf
    have hb : 0 < b := div_pos (half_pos hr₂) hqg
    have hfU : ((a : ℂ) • f) ∈ U := hs₁ <| by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      calc a * p f = (r₁ / 2) * (p f / (p f + ε)) := by dsimp only [a]; ring
        _ < (r₁ / 2) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one hpf).mpr (lt_add_of_pos_right _ hε)) (half_pos hr₁)
        _ < r₁ := by linarith
    have hgV : ((b : ℂ) • g) ∈ V := hs₂ <| by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      calc b * q g = (r₂ / 2) * (q g / (q g + ε)) := by dsimp only [b]; ring
        _ < (r₂ / 2) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one hqg).mpr (lt_add_of_pos_right _ hε)) (half_pos hr₂)
        _ < r₂ := by linarith
    have hlt : ‖B ((a : ℂ) • f) ((b : ℂ) • g)‖ < 1 := by
      have hmem : ((a : ℂ) • f, (b : ℂ) • g) ∈
          (fun p : SchwartzPosReal × SchwartzPosReal ↦ B p.1 p.2) ⁻¹' Metric.ball 0 1 :=
        hUV (Set.mk_mem_prod hfU hgV)
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hmem
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le] at hlt
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hmul : a * b * ‖B f g‖ ≤ 1 := by linarith
    have hinv : ‖B f g‖ ≤ 1 / (a * b) := (le_div_iff₀' hab_pos).mpr hmul
    refine hinv.trans_eq ?_
    dsimp only [a, b]
    field_simp
    ring
  have htend : Tendsto (fun ε : ℝ ↦ 4 / (r₁ * r₂) * (p f + ε) * (q g + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (4 / (r₁ * r₂) * p f * q g)) := by
    have hcont : Continuous (fun ε : ℝ ↦ 4 / (r₁ * r₂) * (p f + ε) * (q g + ε)) := by fun_prop
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound_eps ε hε)

/-- **Bilinear Schwartz Kernel Theorem on `SchwartzPosReal`**: every jointly continuous
`ℂ`-bilinear form `B` on `SchwartzPosReal × SchwartzPosReal` corresponds uniquely to a continuous
linear functional `K : SchwartzPosRealProd →L[ℂ] ℂ` satisfying
`K (SchwartzPosRealProd.prodMul f g) = B f g` for all `f, g : SchwartzPosReal`. -/
theorem existsUnique_kernel_of_continuous_bilinear
    (B : SchwartzPosReal →ₗ[ℂ] SchwartzPosReal →ₗ[ℂ] ℂ)
    (hB : Continuous (fun p : SchwartzPosReal × SchwartzPosReal ↦ B p.1 p.2)) :
    ∃! K : SchwartzPosRealProd →L[ℂ] ℂ,
      ∀ f g : SchwartzPosReal, K (SchwartzPosRealProd.prodMul f g) = B f g := by
  obtain ⟨p, q, C, hp, hq, hbound⟩ := exists_seminorm_bound_of_continuous_bilinear B hB
  let L₀ : ProjectiveTensor ℂ SchwartzPosReal SchwartzPosReal →ₗ[ℂ] ℂ :=
    (TensorProduct.lift B).comp
      (ProjectiveTensor.equiv ℂ SchwartzPosReal SchwartzPosReal).toLinearMap
  have hcont₀ : Continuous L₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := SchwartzPosReal) (F := SchwartzPosReal))
      (norm_withSeminorms ℂ ℂ) L₀ fun _ ↦ ?_
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, C, ?_⟩
    rw [Finset.sup_singleton]
    refine Seminorm.le_def.mpr fun u ↦ ?_
    change ‖TensorProduct.lift B u.toTensorProduct‖ ≤
      (C : ℝ) * (p.projectiveTensor q) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm ℂ ℂ) B hbound
      u.toTensorProduct
  let L : CompletedProjectiveTensor ℂ SchwartzPosReal SchwartzPosReal →L[ℂ] ℂ :=
    (ContinuousLinearMap.mk L₀ hcont₀).fromCompletion
  let K : SchwartzPosRealProd →L[ℂ] ℂ :=
    L.comp schwartzPosRealCompletedTensorEquiv.symm.toContinuousLinearMap
  refine ⟨K, fun f g ↦ ?_, fun K' hK' ↦ ?_⟩
  · change L (schwartzPosRealCompletedTensorEquiv.symm (SchwartzPosRealProd.prodMul f g)) = B f g
    rw [← schwartzPosRealCompletedTensorEquiv_tmul f g, ContinuousLinearEquiv.symm_apply_apply]
    simp [L, L₀, CompletedProjectiveTensor.tmul_apply,
      ContinuousLinearMap.fromCompletion_apply_coe]
  · have hcomp :
        K'.comp schwartzPosRealCompletedTensorEquiv.toContinuousLinearMap =
          K.comp schwartzPosRealCompletedTensorEquiv.toContinuousLinearMap :=
      CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          schwartzPosRealCompletedTensorEquiv_tmul]
        rw [hK' f g]
        change B f g = L (schwartzPosRealCompletedTensorEquiv.symm
          (SchwartzPosRealProd.prodMul f g))
        rw [← schwartzPosRealCompletedTensorEquiv_tmul f g, ContinuousLinearEquiv.symm_apply_apply]
        simp [L, L₀, CompletedProjectiveTensor.tmul_apply,
          ContinuousLinearMap.fromCompletion_apply_coe]
    ext h
    have h1 := DFunLike.congr_fun hcomp (schwartzPosRealCompletedTensorEquiv.symm h)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using h1

section Transfer

variable {E₁ E₂ : Type*}
  [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]

/-- Completed projective tensor product identification `CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ]
SchwartzPosRealProd` transferred along topological isomorphisms `e₁ : SchwartzPosReal ≃L[ℂ] E₁`
and `e₂ : SchwartzPosReal ≃L[ℂ] E₂`. -/
noncomputable def completedProjectiveTensorEquivOfSchwartzPosReal
    (e₁ : SchwartzPosReal ≃L[ℂ] E₁) (e₂ : SchwartzPosReal ≃L[ℂ] E₂) :
    CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] SchwartzPosRealProd :=
  (completedProjectiveTensorCongr e₁.symm e₂.symm).trans schwartzPosRealCompletedTensorEquiv

/-- Action of `completedProjectiveTensorEquivOfSchwartzPosReal` on transferred pure tensors. -/
theorem completedProjectiveTensorEquivOfSchwartzPosReal_tmul
    (e₁ : SchwartzPosReal ≃L[ℂ] E₁) (e₂ : SchwartzPosReal ≃L[ℂ] E₂)
    (f g : SchwartzPosReal) :
    completedProjectiveTensorEquivOfSchwartzPosReal e₁ e₂
        (CompletedProjectiveTensor.tmul ℂ E₁ E₂ (e₁ f) (e₂ g)) =
      SchwartzPosRealProd.prodMul f g := by
  simp only [completedProjectiveTensorEquivOfSchwartzPosReal, ContinuousLinearEquiv.trans_apply,
    completedProjectiveTensorCongr_tmul, ContinuousLinearEquiv.symm_apply_apply,
    schwartzPosRealCompletedTensorEquiv_tmul]

/-- **Transferred Bilinear Kernel Theorem**: for spaces `E₁, E₂` topologically isomorphic to
`SchwartzPosReal` via `e₁, e₂`, every jointly continuous `ℂ`-bilinear form `B : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ℂ`
admits a unique kernel `K : SchwartzPosRealProd →L[ℂ] ℂ` with
`K (SchwartzPosRealProd.prodMul f g) = B (e₁ f) (e₂ g)` for all `f, g : SchwartzPosReal`. -/
theorem existsUnique_kernel_of_continuous_bilinear_of_equiv
    (e₁ : SchwartzPosReal ≃L[ℂ] E₁) (e₂ : SchwartzPosReal ≃L[ℂ] E₂)
    (B : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ℂ)
    (hB : Continuous (fun p : E₁ × E₂ ↦ B p.1 p.2)) :
    ∃! K : SchwartzPosRealProd →L[ℂ] ℂ,
      ∀ f g : SchwartzPosReal, K (SchwartzPosRealProd.prodMul f g) = B (e₁ f) (e₂ g) := by
  let B' : SchwartzPosReal →ₗ[ℂ] SchwartzPosReal →ₗ[ℂ] ℂ :=
    (LinearMap.lcomp ℂ ℂ e₂.toLinearMap).comp (B.comp e₁.toLinearMap)
  have hB' : Continuous (fun p : SchwartzPosReal × SchwartzPosReal ↦ B' p.1 p.2) :=
    hB.comp (e₁.continuous.prodMap e₂.continuous)
  simpa [B'] using existsUnique_kernel_of_continuous_bilinear B' hB'

/-- Every topological `ℂ`-vector space topologically isomorphic to `SchwartzPosReal` is nuclear. -/
theorem isNuclearSpace_of_continuousLinearEquiv_schwartzPosReal
    (e : SchwartzPosReal ≃L[ℂ] E₁) : IsNuclearSpace ℂ E₁ :=
  let _ : IsNuclearSpace ℂ SchwartzPosReal := schwartzPosReal_isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv e.symm

end Transfer

end KernelTheorem

/-! ### Section 4: Dense equivariant embedding `SchwartzPosReal →L[ℂ] HardySobolevSpace` -/

section HardySobolevEmbedding

/-- Weighted Lebesgue measure `(1 + x ^ 2) ^ (s / 2) dx` on `ℝ`, pulling back
`hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s` along `Real.exp`. -/
noncomputable def sobolevWeightedVolume (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2)))

private theorem continuous_sobolevWeightReal (s : ℝ) :
    Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ (s / 2)) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun _ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + _ ^ 2).ne'

/-- `sobolevWeightedVolume s` is locally finite for every `s : ℝ`. -/
theorem isLocallyFiniteMeasure_sobolevWeightedVolume (s : ℝ) :
    IsLocallyFiniteMeasure (sobolevWeightedVolume s) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_sobolevWeightReal s)

/-- `sobolevWeightedVolume s` charges every nonempty open subset of `ℝ`. -/
theorem isOpenPosMeasure_sobolevWeightedVolume (s : ℝ) :
    (sobolevWeightedVolume s).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 ↦ ?_⟩
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2))) :=
    (continuous_sobolevWeightReal s).measurable.ennreal_ofReal
  rw [sobolevWeightedVolume, withDensity_apply _ hU.measurableSet,
    lintegral_eq_zero_iff hmeas, EventuallyEq, ae_iff] at h0
  have huniv : {x : ℝ | ¬ ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2)) = (0 : ℝ → ℝ≥0∞) x} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [huniv, Measure.restrict_apply_univ] at h0
  exact hU.measure_ne_zero volume hne h0

/-- `sobolevWeightedVolume s` has temperate growth for every `s : ℝ`. -/
theorem hasTemperateGrowth_sobolevWeightedVolume (s : ℝ) :
    (sobolevWeightedVolume s).HasTemperateGrowth := by
  refine ⟨⟨⌈s⌉₊ + 2, ?_⟩⟩
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2))) :=
    (continuous_sobolevWeightReal s).measurable.ennreal_ofReal
  have hlt : ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [sobolevWeightedVolume, integrable_withDensity_iff hmeas hlt]
  have hdom : Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 : ℝ))) volume := by
    have hfin : (Module.finrank ℝ ℝ : ℝ) < (2 : ℝ) := by simp
    exact integrable_one_add_norm hfin
  have hto : ∀ x : ℝ, (ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2))).toReal = (1 + x ^ 2) ^ (s / 2) :=
    fun x ↦ ENNReal.toReal_ofReal (by positivity)
  have hcont_g : Continuous (fun x : ℝ ↦ (1 + ‖x‖) ^ (-((⌈s⌉₊ + 2 : ℕ) : ℝ)) *
      (ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2))).toReal) := by
    simp_rw [hto]
    exact ((continuous_const.add continuous_norm).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖).ne').mul (continuous_sobolevWeightReal s)
  refine hdom.mono' hcont_g.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (by positivity)]
  set k : ℕ := ⌈s⌉₊
  have h1 : (1 + x ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ (k : ℝ) := by
    have hsq : 1 + x ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [sq_abs x, abs_nonneg x]
    calc (1 + x ^ 2) ^ (s / 2)
        ≤ (1 + x ^ 2) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [Nat.le_ceil s])
      _ ≤ ((1 + ‖x‖) ^ 2) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = (1 + ‖x‖) ^ (k : ℝ) := by
          rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  calc (1 + ‖x‖) ^ (-((k + 2 : ℕ) : ℝ)) * (1 + x ^ 2) ^ (s / 2)
      ≤ (1 + ‖x‖) ^ (-((k + 2 : ℕ) : ℝ)) * (1 + ‖x‖) ^ (k : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + ‖x‖) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring

private theorem expNNRealUnitsHomeomorph_eq_posRealLogEquiv_symm (x : ℝ) :
    expNNRealUnitsHomeomorph x = posRealLogEquiv.symm x := by
  apply Units.ext; apply NNReal.coe_injective; rfl

private theorem posRealLogEquiv_comp_expNNRealUnitsHomeomorph :
    (posRealLogEquiv : ℝ≥0ˣ → ℝ) ∘ (expNNRealUnitsHomeomorph : ℝ → ℝ≥0ˣ) = id := by
  funext x
  rw [Function.comp_apply, expNNRealUnitsHomeomorph_eq_posRealLogEquiv_symm,
    posRealLogEquiv.apply_symm_apply, id_eq]

private theorem expNNRealUnitsHomeomorph_comp_posRealLogEquiv :
    (expNNRealUnitsHomeomorph : ℝ → ℝ≥0ˣ) ∘ (posRealLogEquiv : ℝ≥0ˣ → ℝ) = id := by
  funext t
  rw [Function.comp_apply, expNNRealUnitsHomeomorph_eq_posRealLogEquiv_symm,
    posRealLogEquiv.symm_apply_apply, id_eq]

/-- Pushing `sobolevWeightedVolume s` forward along `expNNRealUnitsHomeomorph` yields
`hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s`. -/
theorem map_exp_sobolevWeightedVolume (s : ℝ) :
    Measure.map expNNRealUnitsHomeomorph (sobolevWeightedVolume s) =
      hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s := by
  ext A hA
  have hexp_meas : Measurable (expNNRealUnitsHomeomorph : ℝ → ℝ≥0ˣ) :=
    expNNRealUnitsHomeomorph.continuous.measurable
  rw [Measure.map_apply hexp_meas hA, sobolevWeightedVolume, withDensity_apply _ (hexp_meas hA),
    hardySobolevMeasure_def, withDensity_apply _ hA, posRealHaarMeasure_def,
    setLIntegral_map hA
      (measurable_hardySobolevWeight ModulatedGroup.ofPosReal 0 s).ennreal_ofReal hexp_meas]
  refine setLIntegral_congr_fun (hexp_meas hA) fun x _ ↦ ?_
  congr 1
  rw [hardySobolevWeight_def]
  have hval : ((ModulatedGroup.ofPosReal.moduleHom (expNNRealUnitsHomeomorph x) : ℝ≥0ˣ) : ℝ) =
      Real.exp x := rfl
  rw [hval]
  simp only [mul_zero, Real.rpow_zero, max_self, one_mul, Real.log_exp]

/-- `expNNRealUnitsHomeomorph` is measure-preserving from `sobolevWeightedVolume s` to
`hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s`. -/
theorem measurePreserving_exp_sobolevWeightedVolume (s : ℝ) :
    MeasurePreserving expNNRealUnitsHomeomorph (sobolevWeightedVolume s)
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :=
  ⟨expNNRealUnitsHomeomorph.continuous.measurable, map_exp_sobolevWeightedVolume s⟩

/-- `posRealLogEquiv` is measure-preserving from
`hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s` to
`sobolevWeightedVolume s`. -/
theorem measurePreserving_log_sobolevWeightedVolume (s : ℝ) :
    MeasurePreserving posRealLogEquiv
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s)
      (sobolevWeightedVolume s) := by
  refine ⟨posRealLogEquiv.continuous.measurable, ?_⟩
  rw [← map_exp_sobolevWeightedVolume s,
    Measure.map_map posRealLogEquiv.continuous.measurable
      expNNRealUnitsHomeomorph.continuous.measurable,
    posRealLogEquiv_comp_expNNRealUnitsHomeomorph, Measure.map_id]

/-- Every element of `SchwartzPosReal` belongs to
`L²(ℝ≥0ˣ, hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s)` for every
`s : ℝ`. -/
theorem memLp_hardySobolev_of_schwartzPosReal (s : ℝ) (f : SchwartzPosReal) :
    MemLp f 2 (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
  have : (sobolevWeightedVolume s).HasTemperateGrowth :=
    hasTemperateGrowth_sobolevWeightedVolume s
  exact (f.toSchwartz.memLp 2 (sobolevWeightedVolume s)).comp_measurePreserving
    (measurePreserving_log_sobolevWeightedVolume s)

/-- Canonical `ℂ`-linear isometry equivalence identifying `Lp ℂ 2 (sobolevWeightedVolume s)` with
`HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s`. -/
noncomputable def hardySobolevPosRealEquivLp (s : ℝ) :
    Lp ℂ 2 (sobolevWeightedVolume s) ≃ₗᵢ[ℂ]
      HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s where
  toLinearMap :=
    (Lp.compMeasurePreservingₗ ℂ posRealLogEquiv (measurePreserving_log_sobolevWeightedVolume s))
  invFun :=
    Lp.compMeasurePreservingₗ ℂ expNNRealUnitsHomeomorph
      (measurePreserving_exp_sobolevWeightedVolume s)
  left_inv u := by
    change Lp.compMeasurePreserving expNNRealUnitsHomeomorph
      (measurePreserving_exp_sobolevWeightedVolume s)
      (Lp.compMeasurePreserving posRealLogEquiv
        (measurePreserving_log_sobolevWeightedVolume s) u) = u
    have h := Lp.compMeasurePreserving_comp_apply u
      (measurePreserving_log_sobolevWeightedVolume s)
      (measurePreserving_exp_sobolevWeightedVolume s)
    rw [← h]
    simpa only [posRealLogEquiv_comp_expNNRealUnitsHomeomorph] using
      Lp.compMeasurePreserving_id_apply u
  right_inv v := by
    change Lp.compMeasurePreserving posRealLogEquiv
      (measurePreserving_log_sobolevWeightedVolume s)
      (Lp.compMeasurePreserving expNNRealUnitsHomeomorph
        (measurePreserving_exp_sobolevWeightedVolume s) v) = v
    have h := Lp.compMeasurePreserving_comp_apply v
      (measurePreserving_exp_sobolevWeightedVolume s)
      (measurePreserving_log_sobolevWeightedVolume s)
    rw [← h]
    simpa only [expNNRealUnitsHomeomorph_comp_posRealLogEquiv] using
      Lp.compMeasurePreserving_id_apply v
  norm_map' u := Lp.norm_compMeasurePreserving u (measurePreserving_log_sobolevWeightedVolume s)

/-- Canonical continuous `ℂ`-linear embedding of `SchwartzPosReal` into
`HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s` for arbitrary `s : ℝ`. -/
noncomputable def schwartzPosRealToHardySobolev (s : ℝ) :
    SchwartzPosReal →L[ℂ] HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s :=
  let _ : (sobolevWeightedVolume s).HasTemperateGrowth :=
    hasTemperateGrowth_sobolevWeightedVolume s
  (hardySobolevPosRealEquivLp s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (sobolevWeightedVolume s)).comp
      schwartzPosRealEquiv.toContinuousLinearMap)

/-- `schwartzPosRealToHardySobolev s f` is the `L²` class of `f`. -/
theorem schwartzPosRealToHardySobolev_eq_toLp (s : ℝ) (f : SchwartzPosReal) :
    schwartzPosRealToHardySobolev s f = (memLp_hardySobolev_of_schwartzPosReal s f).toLp f := by
  have : (sobolevWeightedVolume s).HasTemperateGrowth :=
    hasTemperateGrowth_sobolevWeightedVolume s
  rfl

/-- Pointwise a.e. representative of `schwartzPosRealToHardySobolev s f`. -/
theorem coeFn_schwartzPosRealToHardySobolev (s : ℝ) (f : SchwartzPosReal) :
    schwartzPosRealToHardySobolev s f =ᵐ[hardySobolevMeasure ModulatedGroup.ofPosReal
      posRealHaarMeasure 0 s] f := by
  rw [schwartzPosRealToHardySobolev_eq_toLp]
  exact MemLp.coeFn_toLp (memLp_hardySobolev_of_schwartzPosReal s f)

/-- `schwartzPosRealToHardySobolev s` is injective for every `s : ℝ`. -/
theorem schwartzPosRealToHardySobolev_injective (s : ℝ) :
    Function.Injective (schwartzPosRealToHardySobolev s) := by
  have : (sobolevWeightedVolume s).HasTemperateGrowth :=
    hasTemperateGrowth_sobolevWeightedVolume s
  have : (sobolevWeightedVolume s).IsOpenPosMeasure :=
    isOpenPosMeasure_sobolevWeightedVolume s
  exact (hardySobolevPosRealEquivLp s).injective.comp
    ((SchwartzMap.injective_toLp (E := ℝ) (F := ℂ) 2 (sobolevWeightedVolume s)).comp
      schwartzPosRealEquiv.injective)

/-- `schwartzPosRealToHardySobolev s` intertwines the left translation actions on `SchwartzPosReal`
and `HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s`. -/
theorem schwartzPosRealToHardySobolev_equivariant (s : ℝ) (g : ℝ≥0ˣ) (f : SchwartzPosReal) :
    schwartzPosRealToHardySobolev s (schwartzPosRealLeftAction g f) =
      hardySobolevLeftAction ModulatedGroup.ofPosReal posRealHaarMeasure 0 s g
        (schwartzPosRealToHardySobolev s f) := by
  apply Lp.ext
  rw [hardySobolevLeftAction_apply]
  filter_upwards [coeFn_schwartzPosRealToHardySobolev s (schwartzPosRealLeftAction g f),
    coeFn_hardySobolevLeftTranslate ModulatedGroup.ofPosReal posRealHaarMeasure 0 s g
      (schwartzPosRealToHardySobolev s f),
    QuasiMeasurePreserving.ae_eq_comp
      (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure ModulatedGroup.ofPosReal
        posRealHaarMeasure 0 s g)
      (coeFn_schwartzPosRealToHardySobolev s f)] with t ht1 ht2 ht3
  dsimp only [Function.comp_apply] at ht3
  rw [ht1, ht2, ht3, schwartzPosRealLeftAction_apply]

/-- `schwartzPosRealToHardySobolev s` has dense range for every `s : ℝ`. -/
theorem schwartzPosRealToHardySobolev_denseRange (s : ℝ) :
    DenseRange (schwartzPosRealToHardySobolev s) := by
  have : (sobolevWeightedVolume s).HasTemperateGrowth :=
    hasTemperateGrowth_sobolevWeightedVolume s
  have : IsLocallyFiniteMeasure (sobolevWeightedVolume s) :=
    isLocallyFiniteMeasure_sobolevWeightedVolume s
  have hdense_real :
      DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (sobolevWeightedVolume s)) :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hdense_mid :
      DenseRange (fun f : SchwartzPosReal ↦
        (SchwartzMap.toLpCLM ℂ ℂ 2 (sobolevWeightedVolume s)) (schwartzPosRealEquiv f)) := by
    have hfun :
        (fun f : SchwartzPosReal ↦
          (SchwartzMap.toLpCLM ℂ ℂ 2 (sobolevWeightedVolume s)) (schwartzPosRealEquiv f)) =
        (SchwartzMap.toLpCLM ℝ ℂ 2 (sobolevWeightedVolume s)) ∘ schwartzPosRealEquiv := rfl
    rw [hfun]
    exact hdense_real.comp schwartzPosRealEquiv.surjective.denseRange
      (SchwartzMap.toLpCLM ℝ ℂ 2 (sobolevWeightedVolume s)).continuous
  exact (hardySobolevPosRealEquivLp s).surjective.denseRange.comp hdense_mid
    (hardySobolevPosRealEquivLp s).continuous

end HardySobolevEmbedding

end SchwartzBruhat
