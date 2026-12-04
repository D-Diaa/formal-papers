/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SchurAgler.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# $\Psi$-Colligations, Transfer Functions, Defect Identities, and Lurking-Isometry Extensions

Operator-theoretic colligation and realization machinery for $\Psi$-Schur--Agler function
theory on an abstract domain `Ω : Type*`, following Dritschel--McCullough (2007),
Ball--Guerra Huamán (2013), and Bhattacharyya--Biswas--Chandel (2020):

1. **Canonical $L^2$-product block operators and $C^*$-contractivity**: canonical inclusions
   `inlL`, `inrL` into `WithLp 2 (E × F)`, adjoint and projection relations, and norm
   contractivity `norm_starAlgHom_le` of unital $C^*$-algebra $*$-homomorphisms.
2. **$\Psi$-colligations and block decomposition**: `PsiColligation Ψ U Y` packaging a Hilbert
   state space `State`, a unital $*$-representation `rep : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (State →L[ℂ] State)`,
   and a unitary block operator `unitaryOp : WithLp 2 (State × U) ≃ₗᵢ[ℂ] WithLp 2 (State × Y)`,
   together with block operators `blockA`, `blockB`, `blockC`, `blockD` and the eight unitary
   isometry/coisometry block identities.
3. **Resolvent invertibility and transfer functions**: Neumann-series invertibility of
   `1 - A ∘L ρ(E x)` and `1 - ρ(E x) ∘L A`, the transfer function
   `PsiColligation.transferFunction`, the right-resolvent formula `transferFunction_eq_right`,
   and the adjoint formula `adjoint_transferFunction`.
4. **Transfer-function defect identities**: `one_sub_transferFunction_comp_adjoint` and
   `one_sub_adjoint_comp_transferFunction`.
5. **Lurking-isometry unitary extension**: `l2ShiftEquiv`, `extendStarAlgHomByCharacter`, and
   `exists_unitary_extension_of_isometry`.

## Main declarations

* `PaperLib.SchurAgler.inlL`, `PaperLib.SchurAgler.inrL`,
  `PaperLib.SchurAgler.norm_starAlgHom_le`
* `PaperLib.SchurAgler.PsiColligation`, `PaperLib.SchurAgler.PsiColligation.blockA`,
  `PaperLib.SchurAgler.PsiColligation.blockB`, `PaperLib.SchurAgler.PsiColligation.blockC`,
  `PaperLib.SchurAgler.PsiColligation.blockD`
* `PaperLib.SchurAgler.PsiColligation.transferFunction`,
  `PaperLib.SchurAgler.PsiColligation.transferFunction_eq_right`,
  `PaperLib.SchurAgler.PsiColligation.adjoint_transferFunction`
* `PaperLib.SchurAgler.PsiColligation.leftDefectOp`,
  `PaperLib.SchurAgler.PsiColligation.rightDefectOp`,
  `PaperLib.SchurAgler.PsiColligation.one_sub_transferFunction_comp_adjoint`,
  `PaperLib.SchurAgler.PsiColligation.one_sub_adjoint_comp_transferFunction`
* `PaperLib.SchurAgler.l2ShiftEquiv`, `PaperLib.SchurAgler.extendStarAlgHomByCharacter`,
  `PaperLib.SchurAgler.exists_unitary_extension_of_isometry`
-/

public section

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal InnerProduct lp

section ProductOperators

/-- Canonical first-factor continuous linear inclusion `E →L[ℂ] WithLp 2 (E × F)`. -/
@[expose]
noncomputable def inlL (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : E →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E F)

/-- Canonical second-factor continuous linear inclusion `F →L[ℂ] WithLp 2 (E × F)`. -/
@[expose]
noncomputable def inrL (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : F →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ E F)

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Evaluation of `PaperLib.SchurAgler.inlL`. -/
@[simp, grind =]
theorem inlL_apply (x : E) : inlL E F x = WithLp.toLp 2 (x, (0 : F)) := rfl

/-- Evaluation of `PaperLib.SchurAgler.inrL`. -/
@[simp, grind =]
theorem inrL_apply (y : F) : inrL E F y = WithLp.toLp 2 ((0 : E), y) := rfl

/-- `PaperLib.SchurAgler.inlL` is isometric. -/
theorem norm_inlL_apply (x : E) : ‖inlL E F x‖ = ‖x‖ := by
  simp

/-- `PaperLib.SchurAgler.inrL` is isometric. -/
theorem norm_inrL_apply (y : F) : ‖inrL E F y‖ = ‖y‖ := by
  simp

/-- Operator norm bound `‖inlL E F‖ ≤ 1`. -/
theorem norm_inlL_le : ‖inlL E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- Operator norm bound `‖inrL E F‖ ≤ 1`. -/
theorem norm_inrL_le : ‖inrL E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp

private theorem norm_fstL_le : ‖WithLp.fstL 2 ℂ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using z.norm_fst_le

private theorem norm_sndL_le : ‖WithLp.sndL 2 ℂ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using z.norm_snd_le

/-- Projection-inclusion identity `fstL ∘L inlL = id`. -/
@[simp]
theorem fstL_comp_inlL :
    (WithLp.fstL 2 ℂ E F).comp (inlL E F) = ContinuousLinearMap.id ℂ E := by
  ext; simp

/-- Projection-inclusion identity `sndL ∘L inrL = id`. -/
@[simp]
theorem sndL_comp_inrL :
    (WithLp.sndL 2 ℂ E F).comp (inrL E F) = ContinuousLinearMap.id ℂ F := by
  ext; simp

/-- Off-diagonal projection-inclusion identity `fstL ∘L inrL = 0`. -/
@[simp]
theorem fstL_comp_inrL :
    (WithLp.fstL 2 ℂ E F).comp (inrL E F) = 0 := by
  ext; simp

/-- Off-diagonal projection-inclusion identity `sndL ∘L inlL = 0`. -/
@[simp]
theorem sndL_comp_inlL :
    (WithLp.sndL 2 ℂ E F).comp (inlL E F) = 0 := by
  ext; simp

/-- Completeness of orthogonal projections `inlL ∘L fstL + inrL ∘L sndL = id`. -/
@[simp]
theorem inlL_comp_fstL_add_inrL_comp_sndL :
    (inlL E F).comp (WithLp.fstL 2 ℂ E F) + (inrL E F).comp (WithLp.sndL 2 ℂ E F) =
      ContinuousLinearMap.id ℂ (WithLp 2 (E × F)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  apply WithLp.ofLp_injective
  ext <;> simp

/-- Adjoint of `inlL E F` is `WithLp.fstL 2 ℂ E F`. -/
@[simp]
theorem adjoint_inlL [CompleteSpace E] [CompleteSpace F] :
    (inlL E F).adjoint = WithLp.fstL 2 ℂ E F := by
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [WithLp.prod_inner_apply]

/-- Adjoint of `inrL E F` is `WithLp.sndL 2 ℂ E F`. -/
@[simp]
theorem adjoint_inrL [CompleteSpace E] [CompleteSpace F] :
    (inrL E F).adjoint = WithLp.sndL 2 ℂ E F := by
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [WithLp.prod_inner_apply]

/-- Adjoint of `WithLp.fstL 2 ℂ E F` is `inlL E F`. -/
theorem adjoint_fstL [CompleteSpace E] [CompleteSpace F] :
    (WithLp.fstL 2 ℂ E F).adjoint = inlL E F := by
  rw [← adjoint_inlL, ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint of `WithLp.sndL 2 ℂ E F` is `inrL E F`. -/
theorem adjoint_sndL [CompleteSpace E] [CompleteSpace F] :
    (WithLp.sndL 2 ℂ E F).adjoint = inrL E F := by
  rw [← adjoint_inrL, ContinuousLinearMap.adjoint_adjoint]

/-- Every unital $C^*$-algebra $*$-homomorphism is norm-contractive: `‖φ a‖ ≤ ‖a‖`. -/
theorem norm_starAlgHom_le {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  have hx : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have hφx : IsSelfAdjoint (φ (star a * a)) := hx.map φ
  have hsub : spectrum ℝ (φ (star a * a)) ⊆ spectrum ℝ (star a * a) :=
    AlgHom.spectrum_apply_subset (φ.toAlgHom.restrictScalars ℝ) (star a * a)
  have hrad : spectralRadius ℝ (φ (star a * a)) ≤ spectralRadius ℝ (star a * a) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    exact iSup_le_iSup_of_subset hsub
  have hlt : spectralRadius ℝ (star a * a) < ⊤ := by
    rw [hx.spectrumRestricts.spectralRadius_eq, hx.spectralRadius_eq_nnNorm]
    exact ENNReal.coe_lt_top
  have hnorm_sq : ‖φ (star a * a)‖ ≤ ‖star a * a‖ := by
    rw [← hφx.toReal_spectralRadius_eq_norm, ← hx.toReal_spectralRadius_eq_norm]
    exact ENNReal.toReal_mono hlt.ne hrad
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self,
    ← sq, ← sq] at hnorm_sq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

end ProductOperators

section ColligationDefs

/-- A unitary $\Psi$-colligation with input space `U` and output space `Y`, consisting of a
Hilbert state space `State`, a unital $C^*$-representation `rep : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] B(State)`,
and a unitary block operator `unitaryOp : State ⊕₂ U ≃ₗᵢ[ℂ] State ⊕₂ Y`. -/
structure PsiColligation {Ω : Type*} (Ψ : Set (Ω → ℂ)) (U Y : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] where
  /-- Auxiliary Hilbert state space. -/
  State : Type*
  [instNormedAddCommGroup : NormedAddCommGroup State]
  [instInnerProductSpace : InnerProductSpace ℂ State]
  [instCompleteSpace : CompleteSpace State]
  /-- Unital $*$-representation of `Ψ →ᵇ ℂ` on `State`. -/
  rep : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (State →L[ℂ] State)
  /-- Unitary colligation operator from `State ⊕₂ U` to `State ⊕₂ Y`. -/
  unitaryOp : WithLp 2 (State × U) ≃ₗᵢ[ℂ] WithLp 2 (State × Y)

attribute [instance]
  PsiColligation.instNormedAddCommGroup
  PsiColligation.instInnerProductSpace
  PsiColligation.instCompleteSpace

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace PsiColligation

variable {Ψ : Set (Ω → ℂ)} (C : PsiColligation Ψ U Y)

/-- State-to-state block `A : State →L[ℂ] State` of `C.unitaryOp`. -/
@[expose]
noncomputable def blockA : C.State →L[ℂ] C.State :=
  (WithLp.fstL 2 ℂ C.State Y).comp
    (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap.comp (inlL C.State U))

/-- Input-to-state block `B : U →L[ℂ] State` of `C.unitaryOp`. -/
@[expose]
noncomputable def blockB : U →L[ℂ] C.State :=
  (WithLp.fstL 2 ℂ C.State Y).comp
    (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap.comp (inrL C.State U))

/-- State-to-output block `C : State →L[ℂ] Y` of `C.unitaryOp`. -/
@[expose]
noncomputable def blockC : C.State →L[ℂ] Y :=
  (WithLp.sndL 2 ℂ C.State Y).comp
    (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap.comp (inlL C.State U))

/-- Input-to-output block `D : U →L[ℂ] Y` of `C.unitaryOp`. -/
@[expose]
noncomputable def blockD : U →L[ℂ] Y :=
  (WithLp.sndL 2 ℂ C.State Y).comp
    (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap.comp (inrL C.State U))

/-- Pointwise evaluation of `blockA`. -/
@[simp, grind =]
theorem blockA_apply (h : C.State) :
    C.blockA h = (C.unitaryOp (WithLp.toLp 2 (h, (0 : U)))).fst := rfl

/-- Pointwise evaluation of `blockB`. -/
@[simp, grind =]
theorem blockB_apply (u : U) :
    C.blockB u = (C.unitaryOp (WithLp.toLp 2 ((0 : C.State), u))).fst := rfl

/-- Pointwise evaluation of `blockC`. -/
@[simp, grind =]
theorem blockC_apply (h : C.State) :
    C.blockC h = (C.unitaryOp (WithLp.toLp 2 (h, (0 : U)))).snd := rfl

/-- Pointwise evaluation of `blockD`. -/
@[simp, grind =]
theorem blockD_apply (u : U) :
    C.blockD u = (C.unitaryOp (WithLp.toLp 2 ((0 : C.State), u))).snd := rfl

/-- Block-matrix action of `C.unitaryOp` on `WithLp.toLp 2 (h, u)`. -/
theorem unitaryOp_apply_toLp (h : C.State) (u : U) :
    C.unitaryOp (WithLp.toLp 2 (h, u)) =
      WithLp.toLp 2 (C.blockA h + C.blockB u, C.blockC h + C.blockD u) := by
  have hsplit : WithLp.toLp 2 (h, u) =
      WithLp.toLp 2 (h, (0 : U)) + WithLp.toLp 2 ((0 : C.State), u) := by
    apply WithLp.ofLp_injective; ext <;> simp
  rw [hsplit, map_add]
  apply WithLp.ofLp_injective; ext <;> simp

/-- The adjoint of `C.unitaryOp` as a continuous linear map is `C.unitaryOp.symm`. -/
theorem adjoint_unitaryOp_toCLM :
    (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
      C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa using C.unitaryOp.inner_map_map (C.unitaryOp.symm y) x

/-- Adjoint formula for `blockA`. -/
theorem adjoint_blockA :
    C.blockA.adjoint =
      (WithLp.fstL 2 ℂ C.State U).comp
        (C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (inlL C.State Y)) := by
  simp [blockA, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, adjoint_fstL]

/-- Adjoint formula for `blockB`. -/
theorem adjoint_blockB :
    C.blockB.adjoint =
      (WithLp.sndL 2 ℂ C.State U).comp
        (C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (inlL C.State Y)) := by
  simp [blockB, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, adjoint_fstL]

/-- Adjoint formula for `blockC`. -/
theorem adjoint_blockC :
    C.blockC.adjoint =
      (WithLp.fstL 2 ℂ C.State U).comp
        (C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (inrL C.State Y)) := by
  simp [blockC, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, adjoint_sndL]

/-- Adjoint formula for `blockD`. -/
theorem adjoint_blockD :
    C.blockD.adjoint =
      (WithLp.sndL 2 ℂ C.State U).comp
        (C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (inrL C.State Y)) := by
  simp [blockD, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, adjoint_sndL]

private lemma unitary_col_block_eq {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]
    (P : WithLp 2 (C.State × U) →L[ℂ] X₁) (I : X₂ →L[ℂ] WithLp 2 (C.State × U)) :
    let W := C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap
    let W' := C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (P.comp (W'.comp (inlL C.State Y))).comp ((WithLp.fstL 2 ℂ C.State Y).comp (W.comp I)) +
      (P.comp (W'.comp (inrL C.State Y))).comp ((WithLp.sndL 2 ℂ C.State Y).comp (W.comp I)) =
      P.comp I := by
  intro W W'
  have hWW' : W'.comp W = ContinuousLinearMap.id ℂ (WithLp 2 (C.State × U)) := by
    ext x; simp [W, W']
  calc
    (P.comp (W'.comp (inlL C.State Y))).comp ((WithLp.fstL 2 ℂ C.State Y).comp (W.comp I)) +
        (P.comp (W'.comp (inrL C.State Y))).comp ((WithLp.sndL 2 ℂ C.State Y).comp (W.comp I))
      = P.comp (W'.comp (((inlL C.State Y).comp (WithLp.fstL 2 ℂ C.State Y) +
          (inrL C.State Y).comp (WithLp.sndL 2 ℂ C.State Y)).comp (W.comp I))) := by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.comp_add]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = P.comp ((W'.comp W).comp I) := by
        rw [inlL_comp_fstL_add_inrL_comp_sndL, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_assoc]
    _ = P.comp I := by rw [hWW', ContinuousLinearMap.id_comp]

private lemma coisometry_row_block_eq {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [InnerProductSpace ℂ Z₁]
    [NormedAddCommGroup Z₂] [InnerProductSpace ℂ Z₂]
    (P : WithLp 2 (C.State × Y) →L[ℂ] Z₁) (I : Z₂ →L[ℂ] WithLp 2 (C.State × Y)) :
    let W := C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap
    let W' := C.unitaryOp.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (P.comp (W.comp (inlL C.State U))).comp ((WithLp.fstL 2 ℂ C.State U).comp (W'.comp I)) +
      (P.comp (W.comp (inrL C.State U))).comp ((WithLp.sndL 2 ℂ C.State U).comp (W'.comp I)) =
      P.comp I := by
  intro W W'
  have hWW' : W.comp W' = ContinuousLinearMap.id ℂ (WithLp 2 (C.State × Y)) := by
    ext y; simp [W, W']
  calc
    (P.comp (W.comp (inlL C.State U))).comp ((WithLp.fstL 2 ℂ C.State U).comp (W'.comp I)) +
        (P.comp (W.comp (inrL C.State U))).comp ((WithLp.sndL 2 ℂ C.State U).comp (W'.comp I))
      = P.comp (W.comp (((inlL C.State U).comp (WithLp.fstL 2 ℂ C.State U) +
          (inrL C.State U).comp (WithLp.sndL 2 ℂ C.State U)).comp (W'.comp I))) := by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.comp_add]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = P.comp ((W.comp W').comp I) := by
        rw [inlL_comp_fstL_add_inrL_comp_sndL, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_assoc]
    _ = P.comp I := by rw [hWW', ContinuousLinearMap.id_comp]

/-- Unitary column-1 isometry identity `A† ∘L A + C† ∘L C = id`. -/
theorem adjoint_blockA_comp_blockA_add_adjoint_blockC_comp_blockC :
    C.blockA.adjoint.comp C.blockA + C.blockC.adjoint.comp C.blockC =
      ContinuousLinearMap.id ℂ C.State := by
  rw [adjoint_blockA, adjoint_blockC, blockA, blockC,
    C.unitary_col_block_eq (WithLp.fstL 2 ℂ C.State U) (inlL C.State U), fstL_comp_inlL]

/-- Unitary orthogonality identity `A† ∘L B + C† ∘L D = 0`. -/
theorem adjoint_blockA_comp_blockB_add_adjoint_blockC_comp_blockD :
    C.blockA.adjoint.comp C.blockB + C.blockC.adjoint.comp C.blockD = 0 := by
  rw [adjoint_blockA, adjoint_blockC, blockB, blockD,
    C.unitary_col_block_eq (WithLp.fstL 2 ℂ C.State U) (inrL C.State U), fstL_comp_inrL]

/-- Unitary orthogonality identity `B† ∘L A + D† ∘L C = 0`. -/
theorem adjoint_blockB_comp_blockA_add_adjoint_blockD_comp_blockC :
    C.blockB.adjoint.comp C.blockA + C.blockD.adjoint.comp C.blockC = 0 := by
  rw [adjoint_blockB, adjoint_blockD, blockA, blockC,
    C.unitary_col_block_eq (WithLp.sndL 2 ℂ C.State U) (inlL C.State U), sndL_comp_inlL]

/-- Unitary column-2 isometry identity `B† ∘L B + D† ∘L D = id`. -/
theorem adjoint_blockB_comp_blockB_add_adjoint_blockD_comp_blockD :
    C.blockB.adjoint.comp C.blockB + C.blockD.adjoint.comp C.blockD =
      ContinuousLinearMap.id ℂ U := by
  rw [adjoint_blockB, adjoint_blockD, blockB, blockD,
    C.unitary_col_block_eq (WithLp.sndL 2 ℂ C.State U) (inrL C.State U), sndL_comp_inrL]

/-- Coisometry row-1 identity `A ∘L A† + B ∘L B† = id`. -/
theorem blockA_comp_adjoint_blockA_add_blockB_comp_adjoint_blockB :
    C.blockA.comp C.blockA.adjoint + C.blockB.comp C.blockB.adjoint =
      ContinuousLinearMap.id ℂ C.State := by
  rw [adjoint_blockA, adjoint_blockB, blockA, blockB,
    C.coisometry_row_block_eq (WithLp.fstL 2 ℂ C.State Y) (inlL C.State Y), fstL_comp_inlL]

/-- Coisometry row-orthogonality identity `A ∘L C† + B ∘L D† = 0`. -/
theorem blockA_comp_adjoint_blockC_add_blockB_comp_adjoint_blockD :
    C.blockA.comp C.blockC.adjoint + C.blockB.comp C.blockD.adjoint = 0 := by
  rw [adjoint_blockC, adjoint_blockD, blockA, blockB,
    C.coisometry_row_block_eq (WithLp.fstL 2 ℂ C.State Y) (inrL C.State Y), fstL_comp_inrL]

/-- Coisometry row-orthogonality identity `C ∘L A† + D ∘L B† = 0`. -/
theorem blockC_comp_adjoint_blockA_add_blockD_comp_adjoint_blockB :
    C.blockC.comp C.blockA.adjoint + C.blockD.comp C.blockB.adjoint = 0 := by
  rw [adjoint_blockA, adjoint_blockB, blockC, blockD,
    C.coisometry_row_block_eq (WithLp.sndL 2 ℂ C.State Y) (inlL C.State Y), sndL_comp_inlL]

/-- Coisometry row-2 identity `C ∘L C† + D ∘L D† = id`. -/
theorem blockC_comp_adjoint_blockC_add_blockD_comp_adjoint_blockD :
    C.blockC.comp C.blockC.adjoint + C.blockD.comp C.blockD.adjoint =
      ContinuousLinearMap.id ℂ Y := by
  rw [adjoint_blockC, adjoint_blockD, blockC, blockD,
    C.coisometry_row_block_eq (WithLp.sndL 2 ℂ C.State Y) (inrL C.State Y), sndL_comp_inrL]

end PsiColligation

end ColligationDefs

section TransferFunction

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {Ψ : Set (Ω → ℂ)} (C : PsiColligation Ψ U Y)

namespace PsiColligation

/-- Contractivity of the representation `C.rep : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (State →L[ℂ] State)`. -/
theorem norm_rep_le (g : Ψ →ᵇ ℂ) : ‖C.rep g‖ ≤ ‖g‖ :=
  norm_starAlgHom_le C.rep g

/-- Norm bound `‖C.rep (evalElt hΨ x)‖ ≤ testRadius Ψ x`. -/
theorem norm_rep_evalElt_le_testRadius (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖C.rep (evalElt hΨ x)‖ ≤ testRadius Ψ x :=
  (C.norm_rep_le (evalElt hΨ x)).trans_eq (norm_evalElt hΨ x)

/-- Strict contraction `‖C.rep (evalElt hΨ x)‖ < 1`. -/
theorem norm_rep_evalElt_lt_one (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖C.rep (evalElt hΨ x)‖ < 1 :=
  (C.norm_rep_evalElt_le_testRadius hΨ x).trans_lt (hΨ.testRadius_lt_one x)

/-- Contraction bound `‖C.blockA‖ ≤ 1` for the state-to-state block. -/
theorem norm_blockA_le_one : ‖C.blockA‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  calc
    ‖C.blockA h‖ = ‖(C.unitaryOp (WithLp.toLp 2 (h, (0 : U)))).fst‖ := rfl
    _ ≤ ‖C.unitaryOp (WithLp.toLp 2 (h, (0 : U)))‖ :=
        (C.unitaryOp (WithLp.toLp 2 (h, (0 : U)))).norm_fst_le
    _ = ‖WithLp.toLp 2 (h, (0 : U))‖ := C.unitaryOp.norm_map _
    _ = 1 * ‖h‖ := by simp

/-- Strict norm bound `‖C.blockA.comp (C.rep (evalElt hΨ x))‖ < 1`. -/
theorem norm_blockA_comp_rep_evalElt_lt_one (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖C.blockA.comp (C.rep (evalElt hΨ x))‖ < 1 := by
  calc
    ‖C.blockA.comp (C.rep (evalElt hΨ x))‖
      ≤ ‖C.blockA‖ * ‖C.rep (evalElt hΨ x)‖ := opNorm_comp_le _ _
    _ ≤ 1 * ‖C.rep (evalElt hΨ x)‖ :=
        mul_le_mul_of_nonneg_right C.norm_blockA_le_one (norm_nonneg _)
    _ = ‖C.rep (evalElt hΨ x)‖ := one_mul _
    _ < 1 := C.norm_rep_evalElt_lt_one hΨ x

/-- Strict norm bound `‖(C.rep (evalElt hΨ x)).comp C.blockA‖ < 1`. -/
theorem norm_rep_evalElt_comp_blockA_lt_one (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖(C.rep (evalElt hΨ x)).comp C.blockA‖ < 1 := by
  calc
    ‖(C.rep (evalElt hΨ x)).comp C.blockA‖
      ≤ ‖C.rep (evalElt hΨ x)‖ * ‖C.blockA‖ := opNorm_comp_le _ _
    _ ≤ ‖C.rep (evalElt hΨ x)‖ * 1 :=
        mul_le_mul_of_nonneg_left C.norm_blockA_le_one (norm_nonneg _)
    _ = ‖C.rep (evalElt hΨ x)‖ := mul_one _
    _ < 1 := C.norm_rep_evalElt_lt_one hΨ x

/-- Strict norm bound `‖C.blockA.adjoint.comp (C.rep (star (evalElt hΨ x)))‖ < 1`. -/
theorem norm_blockA_adjoint_comp_rep_star_evalElt_lt_one
    (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖C.blockA.adjoint.comp (C.rep (star (evalElt hΨ x)))‖ < 1 := by
  have hadj : C.blockA.adjoint.comp (C.rep (star (evalElt hΨ x))) =
      ((C.rep (evalElt hΨ x)).comp C.blockA).adjoint := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
  rw [hadj, ContinuousLinearMap.adjoint.norm_map]
  exact C.norm_rep_evalElt_comp_blockA_lt_one hΨ x

/-- Neumann-series invertibility of `1 - A ∘L ρ(E x)`. -/
theorem isUnit_one_sub_blockA_comp_rep_evalElt (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    IsUnit (1 - C.blockA.comp (C.rep (evalElt hΨ x))) :=
  isUnit_one_sub_of_norm_lt_one (C.norm_blockA_comp_rep_evalElt_lt_one hΨ x)

/-- Neumann-series invertibility of `1 - ρ(E x) ∘L A`. -/
theorem isUnit_one_sub_rep_evalElt_comp_blockA (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    IsUnit (1 - (C.rep (evalElt hΨ x)).comp C.blockA) :=
  isUnit_one_sub_of_norm_lt_one (C.norm_rep_evalElt_comp_blockA_lt_one hΨ x)

/-- Neumann-series invertibility of `1 - A† ∘L ρ(star (E x))`. -/
theorem isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt
    (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    IsUnit (1 - C.blockA.adjoint.comp (C.rep (star (evalElt hΨ x)))) :=
  isUnit_one_sub_of_norm_lt_one
    (C.norm_blockA_adjoint_comp_rep_star_evalElt_lt_one hΨ x)

/-- Transfer function `f(x) = D + C ∘L ρ(E x) ∘L (1 - A ∘L ρ(E x))⁻¹ ∘L B` of a
$\Psi$-colligation `C`. -/
@[expose]
noncomputable def transferFunction (hΨ : IsTestFunctionFamily Ψ) (x : Ω) : U →L[ℂ] Y :=
  C.blockD + C.blockC.comp ((C.rep (evalElt hΨ x)).comp
    ((C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val.comp C.blockB))

/-- Definitional formula for `PaperLib.SchurAgler.PsiColligation.transferFunction`. -/
theorem transferFunction_def (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    C.transferFunction hΨ x =
      C.blockD + C.blockC.comp ((C.rep (evalElt hΨ x)).comp
        ((C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val.comp C.blockB)) := rfl

private lemma rep_evalElt_comp_leftResolvent_eq (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    (C.rep (evalElt hΨ x)).comp
        (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val =
      (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit⁻¹.val.comp
        (C.rep (evalElt hΨ x)) := by
  set E := C.rep (evalElt hΨ x)
  set uL := (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit
  set uR := (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit
  have hinter : E * uL.val = uR.val * E := by
    change E * (1 - C.blockA * E) = (1 - E * C.blockA) * E
    noncomm_ring
  calc
    E.comp uL⁻¹.val = 1 * (E * uL⁻¹.val) := by rw [one_mul]; rfl
    _ = (uR⁻¹.val * uR.val) * (E * uL⁻¹.val) := by rw [Units.inv_mul uR]
    _ = uR⁻¹.val * ((uR.val * E) * uL⁻¹.val) := by simp [mul_assoc]
    _ = uR⁻¹.val * (E * (uL.val * uL⁻¹.val)) := by rw [← hinter, mul_assoc]
    _ = uR⁻¹.val * E := by rw [Units.mul_inv uL, mul_one]

/-- Right-resolvent formula
`f(x) = D + C ∘L (1 - ρ(E x) ∘L A)⁻¹ ∘L ρ(E x) ∘L B`. -/
theorem transferFunction_eq_right (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    C.transferFunction hΨ x =
      C.blockD + C.blockC.comp
        ((C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit⁻¹.val.comp
          ((C.rep (evalElt hΨ x)).comp C.blockB)) := by
  rw [transferFunction_def, ← ContinuousLinearMap.comp_assoc]
  exact congrArg (fun T ↦ C.blockD + C.blockC.comp (T.comp C.blockB))
    (C.rep_evalElt_comp_leftResolvent_eq hΨ x)

private lemma adjoint_inv_one_sub_rep_evalElt_comp_blockA
    (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ((C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit⁻¹.val).adjoint =
      (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit⁻¹.val := by
  set u := (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit
  set v := (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit
  have hv : v.val = u.val.adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change 1 - C.blockA.adjoint * C.rep (star (evalElt hΨ x)) =
      star (1 - C.rep (evalElt hΨ x) * C.blockA)
    simp only [star_sub, star_one, star_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  have hmul : v.val * u⁻¹.val.adjoint = 1 := by
    rw [hv, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← star_mul, Units.inv_mul u, star_one]
  calc
    u⁻¹.val.adjoint = (v⁻¹.val * v.val) * u⁻¹.val.adjoint := by rw [Units.inv_mul v, one_mul]
    _ = v⁻¹.val := by rw [mul_assoc, hmul, mul_one]

/-- Adjoint formula for the transfer function:
`(f x)† = D† + B† ∘L ρ(star (E x)) ∘L (1 - A† ∘L ρ(star (E x)))⁻¹ ∘L C†`. -/
theorem adjoint_transferFunction (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    (C.transferFunction hΨ x).adjoint =
      C.blockD.adjoint + C.blockB.adjoint.comp
        ((C.rep (star (evalElt hΨ x))).comp
          ((C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit⁻¹.val.comp
            C.blockC.adjoint)) := by
  rw [transferFunction_eq_right, map_add]
  congr 1
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_inv_one_sub_rep_evalElt_comp_blockA]
  simp only [ContinuousLinearMap.comp_assoc]
  congr 2
  rw [map_star, ContinuousLinearMap.star_eq_adjoint]

/-- Left defect factor `G(x) = (1 - A† ∘L ρ(star (E x)))⁻¹ ∘L C† : Y →L[ℂ] State`. -/
@[expose]
noncomputable def leftDefectOp (hΨ : IsTestFunctionFamily Ψ) (x : Ω) : Y →L[ℂ] C.State :=
  (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit⁻¹.val.comp
    C.blockC.adjoint

/-- Definitional formula for `PaperLib.SchurAgler.PsiColligation.leftDefectOp`. -/
theorem leftDefectOp_def (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    C.leftDefectOp hΨ x =
      (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit⁻¹.val.comp
        C.blockC.adjoint := rfl

/-- Right defect factor `H(x) = (1 - A ∘L ρ(E x))⁻¹ ∘L B : U →L[ℂ] State`. -/
@[expose]
noncomputable def rightDefectOp (hΨ : IsTestFunctionFamily Ψ) (x : Ω) : U →L[ℂ] C.State :=
  (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val.comp C.blockB

/-- Definitional formula for `PaperLib.SchurAgler.PsiColligation.rightDefectOp`. -/
theorem rightDefectOp_def (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    C.rightDefectOp hΨ x =
      (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val.comp C.blockB := rfl

/-- Adjoint of `leftDefectOp`: `(G x)† = C ∘L (1 - ρ(E x) ∘L A)⁻¹`. -/
theorem adjoint_leftDefectOp (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    (C.leftDefectOp hΨ x).adjoint =
      C.blockC.comp (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit⁻¹.val := by
  rw [leftDefectOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  congr 1
  have h := congrArg ContinuousLinearMap.adjoint
    (C.adjoint_inv_one_sub_rep_evalElt_comp_blockA hΨ x)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  exact h.symm

private lemma resolvent_middle_identity {R : Type*} [Ring R]
    (E₁ A₁ A₂ E₂ L R' : R)
    (hL : L * (1 - E₁ * A₁) = 1) (hR : (1 - A₂ * E₂) * R' = 1) :
    1 + A₂ * E₂ * R' + L * E₁ * A₁ + L * E₁ * (A₁ * A₂ - 1) * E₂ * R' =
      L * (1 - E₁ * E₂) * R' := by
  have h1 : L * ((1 - E₁ * A₁) * (1 - A₂ * E₂)) * R' = 1 := by
    calc
      L * ((1 - E₁ * A₁) * (1 - A₂ * E₂)) * R'
        = (L * (1 - E₁ * A₁)) * ((1 - A₂ * E₂) * R') := by simp [mul_assoc]
      _ = 1 := by rw [hL, hR, mul_one]
  have h2 : L * ((1 - E₁ * A₁) * A₂ * E₂) * R' = A₂ * E₂ * R' := by
    calc
      L * ((1 - E₁ * A₁) * A₂ * E₂) * R'
        = (L * (1 - E₁ * A₁)) * A₂ * E₂ * R' := by simp [mul_assoc]
      _ = A₂ * E₂ * R' := by rw [hL, one_mul]
  have h3 : L * (E₁ * A₁ * (1 - A₂ * E₂)) * R' = L * E₁ * A₁ := by
    calc
      L * (E₁ * A₁ * (1 - A₂ * E₂)) * R'
        = L * E₁ * A₁ * ((1 - A₂ * E₂) * R') := by simp [mul_assoc]
      _ = L * E₁ * A₁ := by rw [hR, mul_one]
  have hsum :
      (1 - E₁ * A₁) * (1 - A₂ * E₂) + (1 - E₁ * A₁) * A₂ * E₂ +
        E₁ * A₁ * (1 - A₂ * E₂) + E₁ * (A₁ * A₂ - 1) * E₂ =
      1 - E₁ * E₂ := by
    noncomm_ring
  calc
    1 + A₂ * E₂ * R' + L * E₁ * A₁ + L * E₁ * (A₁ * A₂ - 1) * E₂ * R'
      = L * ((1 - E₁ * A₁) * (1 - A₂ * E₂)) * R' +
          L * ((1 - E₁ * A₁) * A₂ * E₂) * R' +
          L * (E₁ * A₁ * (1 - A₂ * E₂)) * R' +
          L * (E₁ * (A₁ * A₂ - 1) * E₂) * R' := by
        rw [h1, h2, h3]; simp [mul_assoc]
    _ = L * ((1 - E₁ * A₁) * (1 - A₂ * E₂) + (1 - E₁ * A₁) * A₂ * E₂ +
          E₁ * A₁ * (1 - A₂ * E₂) + E₁ * (A₁ * A₂ - 1) * E₂) * R' := by
        simp only [mul_add, add_mul]
    _ = L * (1 - E₁ * E₂) * R' := by rw [hsum]

/-- Left transfer-function defect identity (`\label{lem:sa-transfer-defect}`):
`id_Y - f x ∘L (f y)† = (G x)† ∘L ρ(1 - E x * star (E y)) ∘L G y`. -/
theorem one_sub_transferFunction_comp_adjoint (hΨ : IsTestFunctionFamily Ψ) (x y : Ω) :
    ContinuousLinearMap.id ℂ Y -
        (C.transferFunction hΨ x).comp (C.transferFunction hΨ y).adjoint =
      (C.leftDefectOp hΨ x).adjoint.comp
        ((C.rep (1 - evalElt hΨ x * star (evalElt hΨ y))).comp (C.leftDefectOp hΨ y)) := by
  set Ex := C.rep (evalElt hΨ x)
  set Ey' := C.rep (star (evalElt hΨ y))
  set Lx := (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit⁻¹.val
  set Ry' := (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ y).unit⁻¹.val
  have hDD : ContinuousLinearMap.id ℂ Y - C.blockD.comp C.blockD.adjoint =
      C.blockC.comp C.blockC.adjoint := by
    have h := C.blockC_comp_adjoint_blockC_add_blockD_comp_adjoint_blockD
    rw [add_comm] at h
    exact sub_eq_of_eq_add' h.symm
  have hDB : -(C.blockD.comp C.blockB.adjoint) = C.blockC.comp C.blockA.adjoint := by
    have h := C.blockC_comp_adjoint_blockA_add_blockD_comp_adjoint_blockB
    rw [add_comm] at h
    exact neg_eq_of_add_eq_zero_right h
  have hBD : -(C.blockB.comp C.blockD.adjoint) = C.blockA.comp C.blockC.adjoint := by
    have h := C.blockA_comp_adjoint_blockC_add_blockB_comp_adjoint_blockD
    rw [add_comm] at h
    exact neg_eq_of_add_eq_zero_right h
  have hBB : -(C.blockB.comp C.blockB.adjoint) =
      C.blockA.comp C.blockA.adjoint - ContinuousLinearMap.id ℂ C.State := by
    have h := C.blockA_comp_adjoint_blockA_add_blockB_comp_adjoint_blockB
    calc
      -(C.blockB.comp C.blockB.adjoint)
        = C.blockA.comp C.blockA.adjoint -
            (C.blockA.comp C.blockA.adjoint + C.blockB.comp C.blockB.adjoint) := by abel
      _ = C.blockA.comp C.blockA.adjoint - ContinuousLinearMap.id ℂ C.State := by rw [h]
  have hmid := resolvent_middle_identity Ex C.blockA C.blockA.adjoint Ey' Lx Ry'
    (Units.inv_mul (C.isUnit_one_sub_rep_evalElt_comp_blockA hΨ x).unit)
    (Units.mul_inv (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ y).unit)
  rw [transferFunction_eq_right, adjoint_transferFunction, adjoint_leftDefectOp, leftDefectOp_def]
  have hrep : C.rep (1 - evalElt hΨ x * star (evalElt hΨ y)) = 1 - Ex * Ey' := by
    simp [Ex, Ey', map_sub, map_mul]
  rw [hrep]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have h1 :
      (ContinuousLinearMap.id ℂ Y -
        (C.blockD + C.blockC.comp (Lx.comp (Ex.comp C.blockB))).comp
          (C.blockD.adjoint + C.blockB.adjoint.comp (Ey'.comp (Ry'.comp C.blockC.adjoint)))) z =
      ((ContinuousLinearMap.id ℂ Y - C.blockD.comp C.blockD.adjoint) +
        (-(C.blockD.comp C.blockB.adjoint)).comp (Ey'.comp (Ry'.comp C.blockC.adjoint)) +
        C.blockC.comp (Lx.comp (Ex.comp ((-(C.blockB.comp C.blockD.adjoint)) +
          (-(C.blockB.comp C.blockB.adjoint)).comp
            (Ey'.comp (Ry'.comp C.blockC.adjoint)))))) z := by
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add, map_neg]
    abel_nf
  rw [h1, hDD, hDB, hBD, hBB]
  have h2 :
      (C.blockC.comp C.blockC.adjoint +
        (C.blockC.comp C.blockA.adjoint).comp (Ey'.comp (Ry'.comp C.blockC.adjoint)) +
        C.blockC.comp (Lx.comp (Ex.comp (C.blockA.comp C.blockC.adjoint +
          (C.blockA.comp C.blockA.adjoint - ContinuousLinearMap.id ℂ C.State).comp
            (Ey'.comp (Ry'.comp C.blockC.adjoint)))))) z =
      C.blockC ((1 + C.blockA.adjoint * Ey' * Ry' + Lx * Ex * C.blockA +
        Lx * Ex * (C.blockA * C.blockA.adjoint - 1) * Ey' * Ry') (C.blockC.adjoint z)) := by
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      one_apply_eq_self, ContinuousLinearMap.id_apply, map_add, map_sub]
    abel_nf
  rw [h2, hmid]
  rfl

/-- Right transfer-function defect identity (`\label{lem:sa-transfer-defect}`):
`id_U - (f x)† ∘L f y = (H x)† ∘L ρ(1 - star (E x) * E y) ∘L H y`. -/
theorem one_sub_adjoint_comp_transferFunction (hΨ : IsTestFunctionFamily Ψ) (x y : Ω) :
    ContinuousLinearMap.id ℂ U -
        (C.transferFunction hΨ x).adjoint.comp (C.transferFunction hΨ y) =
      (C.rightDefectOp hΨ x).adjoint.comp
        ((C.rep (1 - star (evalElt hΨ x) * evalElt hΨ y)).comp (C.rightDefectOp hΨ y)) := by
  set Ex' := C.rep (star (evalElt hΨ x))
  set Ey := C.rep (evalElt hΨ y)
  set Rx' := (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit⁻¹.val
  set Ry := (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ y).unit⁻¹.val
  set Mx' := ((C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val).adjoint
  have hMx'_mul : Mx' * (1 - Ex' * C.blockA.adjoint) = 1 := by
    have h := congrArg star
      (Units.mul_inv (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit)
    rw [star_mul, star_one] at h
    have hu : star (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit.val =
        1 - Ex' * C.blockA.adjoint := by
      change star (1 - C.blockA * C.rep (evalElt hΨ x)) =
        1 - C.rep (star (evalElt hΨ x)) * C.blockA.adjoint
      simp only [star_sub, star_one, star_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    have hinv : star (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val = Mx' :=
      ContinuousLinearMap.star_eq_adjoint _
    rwa [hu, hinv] at h
  have hRx' : (1 - C.blockA.adjoint * Ex') * Rx' = 1 :=
    Units.mul_inv (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x).unit
  have hMx' : Ex'.comp Rx' = Mx'.comp Ex' := by
    change Ex' * Rx' = Mx' * Ex'
    have hinter : Ex' * (1 - C.blockA.adjoint * Ex') =
        (1 - Ex' * C.blockA.adjoint) * Ex' := by noncomm_ring
    calc
      Ex' * Rx' = (Mx' * (1 - Ex' * C.blockA.adjoint)) * (Ex' * Rx') := by
          rw [hMx'_mul, one_mul]
      _ = Mx' * (((1 - Ex' * C.blockA.adjoint) * Ex') * Rx') := by simp [mul_assoc]
      _ = Mx' * (Ex' * ((1 - C.blockA.adjoint * Ex') * Rx')) := by rw [← hinter, mul_assoc]
      _ = Mx' * Ex' := by rw [hRx', mul_one]
  have hDD : ContinuousLinearMap.id ℂ U - C.blockD.adjoint.comp C.blockD =
      C.blockB.adjoint.comp C.blockB := by
    have h := C.adjoint_blockB_comp_blockB_add_adjoint_blockD_comp_blockD
    rw [add_comm] at h
    exact sub_eq_of_eq_add' h.symm
  have hDC : -(C.blockD.adjoint.comp C.blockC) = C.blockB.adjoint.comp C.blockA := by
    have h := C.adjoint_blockB_comp_blockA_add_adjoint_blockD_comp_blockC
    rw [add_comm] at h
    exact neg_eq_of_add_eq_zero_right h
  have hCD : -(C.blockC.adjoint.comp C.blockD) = C.blockA.adjoint.comp C.blockB := by
    have h := C.adjoint_blockA_comp_blockB_add_adjoint_blockC_comp_blockD
    rw [add_comm] at h
    exact neg_eq_of_add_eq_zero_right h
  have hCC : -(C.blockC.adjoint.comp C.blockC) =
      C.blockA.adjoint.comp C.blockA - ContinuousLinearMap.id ℂ C.State := by
    have h := C.adjoint_blockA_comp_blockA_add_adjoint_blockC_comp_blockC
    calc
      -(C.blockC.adjoint.comp C.blockC)
        = C.blockA.adjoint.comp C.blockA -
            (C.blockA.adjoint.comp C.blockA + C.blockC.adjoint.comp C.blockC) := by abel
      _ = C.blockA.adjoint.comp C.blockA - ContinuousLinearMap.id ℂ C.State := by rw [h]
  have hmid := resolvent_middle_identity Ex' C.blockA.adjoint C.blockA Ey Mx' Ry hMx'_mul
    (Units.mul_inv (C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ y).unit)
  rw [adjoint_transferFunction, transferFunction_def, rightDefectOp_def, rightDefectOp_def]
  have hrep : C.rep (1 - star (evalElt hΨ x) * evalElt hΨ y) = 1 - Ex' * Ey := by
    simp [Ex', Ey, map_sub, map_mul]
  rw [hrep]
  have hHad :
      ((C.isUnit_one_sub_blockA_comp_rep_evalElt hΨ x).unit⁻¹.val.comp C.blockB).adjoint =
        C.blockB.adjoint.comp Mx' := by
    rw [ContinuousLinearMap.adjoint_comp]
  rw [hHad]
  have hEx'Rx' : Ex'.comp (Rx'.comp C.blockC.adjoint) =
      Mx'.comp (Ex'.comp C.blockC.adjoint) := by
    rw [← ContinuousLinearMap.comp_assoc, hMx', ContinuousLinearMap.comp_assoc]
  rw [hEx'Rx']
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have h1 :
      (ContinuousLinearMap.id ℂ U -
        (C.blockD.adjoint + C.blockB.adjoint.comp (Mx'.comp (Ex'.comp C.blockC.adjoint))).comp
          (C.blockD + C.blockC.comp (Ey.comp (Ry.comp C.blockB)))) z =
      ((ContinuousLinearMap.id ℂ U - C.blockD.adjoint.comp C.blockD) +
        (-(C.blockD.adjoint.comp C.blockC)).comp (Ey.comp (Ry.comp C.blockB)) +
        C.blockB.adjoint.comp (Mx'.comp (Ex'.comp ((-(C.blockC.adjoint.comp C.blockD)) +
          (-(C.blockC.adjoint.comp C.blockC)).comp (Ey.comp (Ry.comp C.blockB)))))) z := by
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add, map_neg]
    abel_nf
  rw [h1, hDD, hDC, hCD, hCC]
  have h2 :
      (C.blockB.adjoint.comp C.blockB +
        (C.blockB.adjoint.comp C.blockA).comp (Ey.comp (Ry.comp C.blockB)) +
        C.blockB.adjoint.comp (Mx'.comp (Ex'.comp (C.blockA.adjoint.comp C.blockB +
          (C.blockA.adjoint.comp C.blockA - ContinuousLinearMap.id ℂ C.State).comp
            (Ey.comp (Ry.comp C.blockB)))))) z =
      C.blockB.adjoint ((1 + C.blockA * Ey * Ry + Mx' * Ex' * C.blockA.adjoint +
        Mx' * Ex' * (C.blockA.adjoint * C.blockA - 1) * Ey * Ry) (C.blockB z)) := by
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      one_apply_eq_self, ContinuousLinearMap.id_apply, map_add, map_sub]
    abel_nf
  rw [h2, hmid]
  rfl

end PsiColligation

end TransferFunction

section LurkingIsometry

/-- Square-summability of `Nat.rec g (fun k _ ↦ f k)` for `g : G` and `f : lp (fun _ : ℕ ↦ G) 2`. -/
theorem l2Shift_prepend_mem {G : Type*} [NormedAddCommGroup G]
    (g : G) (f : lp (fun _ : ℕ ↦ G) 2) :
    Memℓp (Nat.rec g (fun k _ ↦ f k) : ℕ → G) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have htail : Summable (fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp f).summable (by norm_num)
  exact (summable_nat_add_iff 1).mp (by simpa using htail)

/-- Square-summability of the shifted tail `fun k : ℕ ↦ f (k + 1)` for
`f : lp (fun _ : ℕ ↦ G) 2`. -/
theorem l2Shift_tail_mem {G : Type*} [NormedAddCommGroup G]
    (f : lp (fun _ : ℕ ↦ G) 2) :
    Memℓp (fun k : ℕ ↦ f (k + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact (summable_nat_add_iff 1).mpr ((lp.memℓp f).summable (by norm_num))

/-- Unitary shift equivalence `G ⊕₂ ℓ²(ℕ; G) ≃ₗᵢ[ℂ] ℓ²(ℕ; G)` prepending a head coordinate. -/
@[expose]
noncomputable def l2ShiftEquiv (G : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] :
    WithLp 2 (G × lp (fun _ : ℕ ↦ G) 2) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ G) 2 where
  toFun p :=
    ⟨Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1 (fun k _ ↦ (WithLp.ofLp p).2 k),
      l2Shift_prepend_mem (WithLp.ofLp p).1 (WithLp.ofLp p).2⟩
  invFun f :=
    WithLp.toLp 2 (f 0, ⟨fun k ↦ f (k + 1), l2Shift_tail_mem f⟩)
  left_inv p := by
    apply WithLp.ofLp_injective; ext1
    · rfl
    · ext _; rfl
  right_inv f := by ext n; cases n <;> rfl
  map_add' p q := by ext n; cases n <;> rfl
  map_smul' c p := by ext n; cases n <;> rfl
  norm_map' p := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let q : lp (fun _ : ℕ ↦ G) 2 :=
      ⟨Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1 (fun k _ ↦ (WithLp.ofLp p).2 k),
        l2Shift_prepend_mem (WithLp.ofLp p).1 (WithLp.ofLp p).2⟩
    suffices ‖q‖ ^ (2 : ℝ≥0∞).toReal = ‖p‖ ^ (2 : ℝ≥0∞).toReal from
      Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) this
    have htail : Summable (fun k : ℕ ↦ ‖(WithLp.ofLp p).2 k‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp (WithLp.ofLp p).2).summable h2
    have hsum : Summable (fun n : ℕ ↦
        ‖(Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1
          (fun k _ ↦ (WithLp.ofLp p).2 k) : ℕ → G) n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (summable_nat_add_iff 1).mp (by simpa using htail)
    rw [lp.norm_rpow_eq_tsum h2]
    change ∑' n : ℕ,
      ‖(Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1
        (fun k _ ↦ (WithLp.ofLp p).2 k) : ℕ → G) n‖ ^
        (2 : ℝ≥0∞).toReal = ‖p‖ ^ (2 : ℝ≥0∞).toReal
    rw [hsum.tsum_eq_zero_add]
    have h0 : (Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1
        (fun k _ ↦ (WithLp.ofLp p).2 k) 0) = (WithLp.ofLp p).1 := rfl
    have hsucc : ∀ b : ℕ, (Nat.rec (motive := fun _ ↦ G) (WithLp.ofLp p).1
        (fun k _ ↦ (WithLp.ofLp p).2 k) (b + 1)) = (WithLp.ofLp p).2 b := fun _ ↦ rfl
    simp_rw [h0, hsucc]
    rw [← lp.norm_rpow_eq_tsum h2]
    have h2' : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2', Real.rpow_two, Real.rpow_two, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    rfl

/-- Forward evaluation of `PaperLib.SchurAgler.l2ShiftEquiv`. -/
@[simp, grind =]
theorem l2ShiftEquiv_apply {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (g : G) (f : lp (fun _ : ℕ ↦ G) 2) (n : ℕ) :
    l2ShiftEquiv G (WithLp.toLp 2 (g, f)) n = Nat.rec g (fun k _ ↦ f k) n := rfl

/-- Head coordinate of `(PaperLib.SchurAgler.l2ShiftEquiv G).symm f`. -/
@[simp, grind =]
theorem l2ShiftEquiv_symm_fst {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (f : lp (fun _ : ℕ ↦ G) 2) :
    ((l2ShiftEquiv G).symm f).fst = f 0 := rfl

/-- Tail coordinates of `(PaperLib.SchurAgler.l2ShiftEquiv G).symm f`. -/
@[simp, grind =]
theorem l2ShiftEquiv_symm_snd_apply {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (f : lp (fun _ : ℕ ↦ G) 2) (k : ℕ) :
    ((l2ShiftEquiv G).symm f).snd k = f (k + 1) := rfl

/-- Extend a unital $*$-representation `ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)` to `WithLp 2 (H × H')` via a
character `χ : A →⋆ₐ[ℂ] ℂ` acting as scalar multiplication on `H'`. -/
@[expose]
noncomputable def extendStarAlgHomByCharacter {A H H' : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (χ : A →⋆ₐ[ℂ] ℂ) :
    A →⋆ₐ[ℂ] (WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H')) where
  toFun a :=
    (inlL H H').comp ((ρ a).comp (WithLp.fstL 2 ℂ H H')) +
      (inrL H H').comp ((χ a • ContinuousLinearMap.id ℂ H').comp (WithLp.sndL 2 ℂ H H'))
  map_one' := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply WithLp.ofLp_injective
    ext <;> simp
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply WithLp.ofLp_injective
    ext <;> simp [map_mul, mul_smul]
  map_zero' := by simp
  map_add' a b := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply WithLp.ofLp_injective
    ext <;> simp [map_add, add_smul]
  commutes' c := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply WithLp.ofLp_injective
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, inlL_apply, inrL_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    rw [map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_left, inner_smul_right,
      ← RCLike.star_def, star_star]
    rfl

/-- Evaluation of `extendStarAlgHomByCharacter` on `WithLp.toLp 2 (h, h')`. -/
@[simp, grind =]
theorem extendStarAlgHomByCharacter_apply_toLp {A H H' : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (χ : A →⋆ₐ[ℂ] ℂ) (a : A) (h : H) (h' : H') :
    extendStarAlgHomByCharacter ρ χ a (WithLp.toLp 2 (h, h')) =
      WithLp.toLp 2 (ρ a h, χ a • h') := by
  apply WithLp.ofLp_injective; ext <;> simp [extendStarAlgHomByCharacter]

/-- `extendStarAlgHomByCharacter` restricts to `ρ` on the first summand `H × {0}`. -/
@[simp]
theorem extendStarAlgHomByCharacter_comp_inlL {A H H' : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (χ : A →⋆ₐ[ℂ] ℂ) (a : A) :
    (extendStarAlgHomByCharacter ρ χ a).comp (inlL H H') = (inlL H H').comp (ρ a) := by
  ext; simp

private lemma denseRange_inclusion_topologicalClosure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Submodule ℂ E) :
    DenseRange (Submodule.inclusion M.le_topologicalClosure) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  rintro ⟨x, hx⟩
  change x ∈ closure (M : Set E) at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hyM, hxy⟩ := hx ε hε
  exact ⟨⟨y, M.le_topologicalClosure hyM⟩, ⟨⟨y, hyM⟩, rfl⟩, hxy⟩

private noncomputable def isometryClosureEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (M₀ : Submodule ℂ E₁) (V₀ : M₀ →ₗᵢ[ℂ] E₂) :
    M₀.topologicalClosure ≃ₗᵢ[ℂ] (LinearMap.range V₀.toLinearMap).topologicalClosure := by
  let R₀ := LinearMap.range V₀.toLinearMap
  let f : M₀ ≃ₗ[ℂ] R₀ := LinearEquiv.ofInjective V₀.toLinearMap V₀.injective
  let e₁ : M₀ →ₗ[ℂ] M₀.topologicalClosure := Submodule.inclusion M₀.le_topologicalClosure
  let e₂ : R₀ →ₗ[ℂ] R₀.topologicalClosure := Submodule.inclusion R₀.le_topologicalClosure
  have hd₁ := denseRange_inclusion_topologicalClosure M₀
  have hd₂ := denseRange_inclusion_topologicalClosure R₀
  have hn₁ : ∃ C : ℝ, ∀ x : M₀, ‖e₂ (f x)‖ ≤ C * ‖e₁ x‖ :=
    ⟨1, fun x ↦ by
      have hx : ‖e₂ (f x)‖ = ‖e₁ x‖ := V₀.norm_map x
      exact hx ▸ (one_mul ‖e₁ x‖).ge⟩
  have hn₂ : ∃ C : ℝ, ∀ y : R₀, ‖e₁ (f.symm y)‖ ≤ C * ‖e₂ y‖ :=
    ⟨1, fun y ↦ by
      have hfy : V₀ (f.symm y) = y.1 := congrArg Subtype.val (f.apply_symm_apply y)
      have hy : ‖e₁ (f.symm y)‖ = ‖e₂ y‖ := by
        change ‖f.symm y‖ = ‖y‖
        rw [← V₀.norm_map, hfy]; rfl
      exact hy ▸ (one_mul ‖e₂ y‖).ge⟩
  let Φ := f.extend e₁ e₂ hd₁ hn₁ hd₂ hn₂
  refine { toLinearEquiv := Φ.toLinearEquiv, norm_map' := fun x ↦ ?_ }
  refine hd₁.induction (fun _ ⟨w, hw⟩ ↦ ?_)
    (isClosed_eq (continuous_norm.comp Φ.continuous) continuous_norm) x
  have hΦw : Φ (e₁ w) = e₂ (f w) := LinearEquiv.extend_eq f e₁ e₂ hd₁ hn₁ hd₂ hn₂ w
  rw [← hw]
  change ‖Φ (e₁ w)‖ = ‖e₁ w‖
  rw [hΦw]
  exact V₀.norm_map w

private lemma isometryClosureEquiv_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (M₀ : Submodule ℂ E₁) (V₀ : M₀ →ₗᵢ[ℂ] E₂) (w : M₀) :
    (isometryClosureEquiv M₀ V₀ (Submodule.inclusion M₀.le_topologicalClosure w) : E₂) =
      V₀ w := by
  let R₀ := LinearMap.range V₀.toLinearMap
  let f : M₀ ≃ₗ[ℂ] R₀ := LinearEquiv.ofInjective V₀.toLinearMap V₀.injective
  let e₁ : M₀ →ₗ[ℂ] M₀.topologicalClosure := Submodule.inclusion M₀.le_topologicalClosure
  let e₂ : R₀ →ₗ[ℂ] R₀.topologicalClosure := Submodule.inclusion R₀.le_topologicalClosure
  have h := LinearEquiv.extend_eq f e₁ e₂
    (denseRange_inclusion_topologicalClosure M₀)
    ⟨1, fun x ↦ by
      have hx : ‖e₂ (f x)‖ = ‖e₁ x‖ := V₀.norm_map x
      exact hx ▸ (one_mul ‖e₁ x‖).ge⟩
    (denseRange_inclusion_topologicalClosure R₀)
    ⟨1, fun y ↦ by
      have hfy : V₀ (f.symm y) = y.1 := congrArg Subtype.val (f.apply_symm_apply y)
      have hy : ‖e₁ (f.symm y)‖ = ‖e₂ y‖ := by
        change ‖f.symm y‖ = ‖y‖
        rw [← V₀.norm_map, hfy]; rfl
      exact hy ▸ (one_mul ‖e₂ y‖).ge⟩
    w
  exact congrArg Subtype.val h

private noncomputable def prodCongrL2 {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (e₁ : A ≃ₗᵢ[ℂ] C) (e₂ : B ≃ₗᵢ[ℂ] D) :
    WithLp 2 (A × B) ≃ₗᵢ[ℂ] WithLp 2 (C × D) where
  toFun p := WithLp.toLp 2 (e₁ (WithLp.ofLp p).1, e₂ (WithLp.ofLp p).2)
  invFun q := WithLp.toLp 2 (e₁.symm (WithLp.ofLp q).1, e₂.symm (WithLp.ofLp q).2)
  left_inv p := by apply WithLp.ofLp_injective; ext <;> simp
  right_inv q := by apply WithLp.ofLp_injective; ext <;> simp
  map_add' p q := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' c p := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private noncomputable def assocSwapL2 (H H₁ H₂ Y : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    WithLp 2 (WithLp 2 (H × WithLp 2 (H₁ × H₂)) × Y) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × Y) × WithLp 2 (H₁ × H₂)) where
  toFun p :=
    let hy := WithLp.ofLp (WithLp.ofLp p).1
    WithLp.toLp 2 (WithLp.toLp 2 (hy.1, (WithLp.ofLp p).2), hy.2)
  invFun q :=
    let hy := WithLp.ofLp (WithLp.ofLp q).1
    WithLp.toLp 2 (WithLp.toLp 2 (hy.1, (WithLp.ofLp q).2), hy.2)
  left_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  right_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2
        (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1, (WithLp.ofLp p).2),
          (WithLp.ofLp (WithLp.ofLp p).1).2)‖ ^ 2 = ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp p).1).2).1‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp p).1).2).2‖ ^ 2) =
      (‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp p).1).2).1‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp p).1).2).2‖ ^ 2)) + ‖(WithLp.ofLp p).2‖ ^ 2
    ring

private lemma assocSwapL2_apply {H H₁ H₂ Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (h : H) (x : WithLp 2 (H₁ × H₂)) (y : Y) :
    assocSwapL2 H H₁ H₂ Y (WithLp.toLp 2 (WithLp.toLp 2 (h, x), y)) =
      WithLp.toLp 2 (WithLp.toLp 2 (h, y), x) := rfl

private lemma assocSwapL2_symm_apply {H H₁ H₂ Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (h : H) (y : Y) (x : WithLp 2 (H₁ × H₂)) :
    (assocSwapL2 H H₁ H₂ Y).symm (WithLp.toLp 2 (WithLp.toLp 2 (h, y), x)) =
      WithLp.toLp 2 (WithLp.toLp 2 (h, x), y) := rfl

private noncomputable def regroupL2 (K₁ K₁' L₁ L₂ : Type*)
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₁'] [InnerProductSpace ℂ K₁']
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] :
    WithLp 2 (WithLp 2 (K₁ × K₁') × WithLp 2 (L₁ × L₂)) ≃ₗᵢ[ℂ]
      WithLp 2 (K₁ × WithLp 2 (WithLp 2 (K₁' × L₁) × L₂)) where
  toFun p :=
    let a := WithLp.ofLp (WithLp.ofLp p).1
    let b := WithLp.ofLp (WithLp.ofLp p).2
    WithLp.toLp 2 (a.1, WithLp.toLp 2 (WithLp.toLp 2 (a.2, b.1), b.2))
  invFun q :=
    let r := WithLp.ofLp (WithLp.ofLp q).2
    let s := WithLp.ofLp r.1
    WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp q).1, s.1), WithLp.toLp 2 (s.2, r.2))
  left_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  right_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1,
        WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).2,
          (WithLp.ofLp (WithLp.ofLp p).2).1), (WithLp.ofLp (WithLp.ofLp p).2).2))‖ ^ 2 =
      ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp p).1).2‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp p).2).1‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp p).2).2‖ ^ 2) =
      ‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 +
        ‖(WithLp.ofLp (WithLp.ofLp p).1).2‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp p).2).1‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp p).2).2‖ ^ 2)
    ring

private noncomputable def regroupRightL2 (K₂ K₂' L₁ L₂ : Type*)
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [NormedAddCommGroup K₂'] [InnerProductSpace ℂ K₂']
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] :
    WithLp 2 (K₂ × WithLp 2 (L₁ × WithLp 2 (K₂' × L₂))) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (K₂ × K₂') × WithLp 2 (L₁ × L₂)) where
  toFun q :=
    let r := WithLp.ofLp (WithLp.ofLp q).2
    let s := WithLp.ofLp r.2
    WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp q).1, s.1), WithLp.toLp 2 (r.1, s.2))
  invFun p :=
    let a := WithLp.ofLp (WithLp.ofLp p).1
    let b := WithLp.ofLp (WithLp.ofLp p).2
    WithLp.toLp 2 (a.1, WithLp.toLp 2 (b.1, WithLp.toLp 2 (a.2, b.2)))
  left_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  right_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> rfl
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp q).1,
          (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).1),
        WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp q).2).1,
          (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).2))‖ ^ 2 = ‖q‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp q).1‖ ^ 2 +
        ‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).1‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp q).2).1‖ ^ 2 +
          ‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).2‖ ^ 2) =
      ‖(WithLp.ofLp q).1‖ ^ 2 +
        (‖(WithLp.ofLp (WithLp.ofLp q).2).1‖ ^ 2 +
          (‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).1‖ ^ 2 +
            ‖(WithLp.ofLp (WithLp.ofLp (WithLp.ofLp q).2).2).2‖ ^ 2))
    ring

private noncomputable def combineSubmoduleEquiv {E₁ E₂ L₁ L₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (K₁ : Submodule ℂ E₁) [K₁.HasOrthogonalProjection]
    (K₂ : Submodule ℂ E₂) [K₂.HasOrthogonalProjection]
    (Φ : K₁ ≃ₗᵢ[ℂ] K₂)
    (σ₁ : WithLp 2 (K₁ᗮ × L₁) ≃ₗᵢ[ℂ] L₁)
    (σ₂ : L₂ ≃ₗᵢ[ℂ] WithLp 2 (K₂ᗮ × L₂)) :
    WithLp 2 (E₁ × WithLp 2 (L₁ × L₂)) ≃ₗᵢ[ℂ]
      WithLp 2 (E₂ × WithLp 2 (L₁ × L₂)) :=
  ((prodCongrL2 K₁.orthogonalDecomposition
      (LinearIsometryEquiv.refl ℂ (WithLp 2 (L₁ × L₂)))).trans
    (regroupL2 K₁ K₁ᗮ L₁ L₂)).trans
    ((prodCongrL2 Φ (prodCongrL2 σ₁ σ₂)).trans
      ((regroupRightL2 K₂ K₂ᗮ L₁ L₂).trans
        (prodCongrL2 K₂.orthogonalDecomposition.symm
          (LinearIsometryEquiv.refl ℂ (WithLp 2 (L₁ × L₂))))))

private lemma combineSubmoduleEquiv_apply_mem {E₁ E₂ L₁ L₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (K₁ : Submodule ℂ E₁) [K₁.HasOrthogonalProjection]
    (K₂ : Submodule ℂ E₂) [K₂.HasOrthogonalProjection]
    (Φ : K₁ ≃ₗᵢ[ℂ] K₂)
    (σ₁ : WithLp 2 (K₁ᗮ × L₁) ≃ₗᵢ[ℂ] L₁)
    (σ₂ : L₂ ≃ₗᵢ[ℂ] WithLp 2 (K₂ᗮ × L₂))
    {x : E₁} (hx : x ∈ K₁) :
    combineSubmoduleEquiv K₁ K₂ Φ σ₁ σ₂
        (WithLp.toLp 2 (x, (0 : WithLp 2 (L₁ × L₂)))) =
      WithLp.toLp 2 ((Φ ⟨x, hx⟩ : E₂), (0 : WithLp 2 (L₁ × L₂))) := by
  have hproj₁ : K₁.orthogonalDecomposition x = WithLp.toLp 2 (⟨x, hx⟩, (0 : K₁ᗮ)) := by
    apply WithLp.ofLp_injective
    ext1
    · simp [Submodule.orthogonalDecomposition_apply,
        K₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    · simp [Submodule.orthogonalDecomposition_apply,
        K₁.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx]
  have hproj₂ : K₂.orthogonalDecomposition.symm (WithLp.toLp 2 (Φ ⟨x, hx⟩, (0 : K₂ᗮ))) =
      (Φ ⟨x, hx⟩ : E₂) := by
    simp [Submodule.orthogonalDecomposition_symm_apply]
  change WithLp.toLp 2
      (K₂.orthogonalDecomposition.symm
        (WithLp.toLp 2 (Φ (WithLp.ofLp (K₁.orthogonalDecomposition x)).1,
          (WithLp.ofLp (σ₂ 0)).1)),
      WithLp.toLp 2
        (σ₁ (WithLp.toLp 2 ((WithLp.ofLp (K₁.orthogonalDecomposition x)).2, (0 : L₁))),
          (WithLp.ofLp (σ₂ 0)).2)) =
    WithLp.toLp 2 ((Φ ⟨x, hx⟩ : E₂), (0 : WithLp 2 (L₁ × L₂)))
  rw [hproj₁, map_zero σ₂]
  change WithLp.toLp 2
      (K₂.orthogonalDecomposition.symm (WithLp.toLp 2 (Φ ⟨x, hx⟩, (0 : K₂ᗮ))),
      WithLp.toLp 2 (σ₁ 0, (0 : L₂))) = _
  rw [hproj₂, map_zero σ₁]
  rfl

private noncomputable def abstractLurkingEquiv {H U Y L₁ L₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (K₁ : Submodule ℂ (WithLp 2 (H × Y))) [K₁.HasOrthogonalProjection]
    (K₂ : Submodule ℂ (WithLp 2 (H × U))) [K₂.HasOrthogonalProjection]
    (Φ : K₁ ≃ₗᵢ[ℂ] K₂)
    (σ₁ : WithLp 2 (K₁ᗮ × L₁) ≃ₗᵢ[ℂ] L₁)
    (σ₂ : L₂ ≃ₗᵢ[ℂ] WithLp 2 (K₂ᗮ × L₂)) :
    WithLp 2 (WithLp 2 (H × WithLp 2 (L₁ × L₂)) × Y) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × WithLp 2 (L₁ × L₂)) × U) :=
  (assocSwapL2 H L₁ L₂ Y).trans
    ((combineSubmoduleEquiv K₁ K₂ Φ σ₁ σ₂).trans
      (assocSwapL2 H L₁ L₂ U).symm)

private lemma abstractLurkingEquiv_apply_mem {H U Y L₁ L₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (K₁ : Submodule ℂ (WithLp 2 (H × Y))) [K₁.HasOrthogonalProjection]
    (K₂ : Submodule ℂ (WithLp 2 (H × U))) [K₂.HasOrthogonalProjection]
    (Φ : K₁ ≃ₗᵢ[ℂ] K₂)
    (σ₁ : WithLp 2 (K₁ᗮ × L₁) ≃ₗᵢ[ℂ] L₁)
    (σ₂ : L₂ ≃ₗᵢ[ℂ] WithLp 2 (K₂ᗮ × L₂))
    {w : WithLp 2 (H × Y)} (hw : w ∈ K₁) :
    abstractLurkingEquiv K₁ K₂ Φ σ₁ σ₂
        (WithLp.toLp 2
          (WithLp.toLp 2 ((WithLp.ofLp w).1, (0 : WithLp 2 (L₁ × L₂))),
            (WithLp.ofLp w).2)) =
      WithLp.toLp 2
        (WithLp.toLp 2 ((WithLp.ofLp (Φ ⟨w, hw⟩ : WithLp 2 (H × U))).1,
          (0 : WithLp 2 (L₁ × L₂))),
          (WithLp.ofLp (Φ ⟨w, hw⟩ : WithLp 2 (H × U))).2) := by
  dsimp only [abstractLurkingEquiv]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    assocSwapL2_apply, WithLp.toLp_ofLp,
    combineSubmoduleEquiv_apply_mem K₁ K₂ Φ σ₁ σ₂ hw,
    ← WithLp.toLp_ofLp (p := 2) (Φ ⟨w, hw⟩ : WithLp 2 (H × U)),
    assocSwapL2_symm_apply]

private noncomputable def lurkingExtensionEquiv {H U Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (M₀ : Submodule ℂ (WithLp 2 (H × Y)))
    (V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U)) :
    WithLp 2
      (WithLp 2 (H × WithLp 2
        (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
          lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2)) × Y) ≃ₗᵢ[ℂ]
    WithLp 2
      (WithLp 2 (H × WithLp 2
        (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
          lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2)) × U) :=
  abstractLurkingEquiv
    M₀.topologicalClosure
    (LinearMap.range V₀.toLinearMap).topologicalClosure
    (isometryClosureEquiv M₀ V₀)
    (l2ShiftEquiv M₀.topologicalClosureᗮ)
    (l2ShiftEquiv (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ).symm

private lemma lurkingExtensionEquiv_apply_mem {H U Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (M₀ : Submodule ℂ (WithLp 2 (H × Y)))
    (V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U))
    (w : M₀) :
    lurkingExtensionEquiv M₀ V₀
        (WithLp.toLp 2
          (WithLp.toLp 2 ((WithLp.ofLp w.1).1,
            (0 : WithLp 2
              (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
                lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2))),
            (WithLp.ofLp w.1).2)) =
      WithLp.toLp 2
        (WithLp.toLp 2 ((WithLp.ofLp (V₀ w)).1,
          (0 : WithLp 2
            (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
              lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2))),
          (WithLp.ofLp (V₀ w)).2) := by
  have h1 := abstractLurkingEquiv_apply_mem
    M₀.topologicalClosure
    (LinearMap.range V₀.toLinearMap).topologicalClosure
    (isometryClosureEquiv M₀ V₀)
    (l2ShiftEquiv M₀.topologicalClosureᗮ)
    (l2ShiftEquiv (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ).symm
    (M₀.le_topologicalClosure w.2)
  have h2 := isometryClosureEquiv_apply M₀ V₀ w
  exact h1.trans (congrArg
    (fun z : WithLp 2 (H × U) ↦
      WithLp.toLp 2
        (WithLp.toLp 2 ((WithLp.ofLp z).1,
          (0 : WithLp 2
            (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
              lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2))),
          (WithLp.ofLp z).2))
    h2)

/-- Lurking-isometry unitary extension (`\label{lem:sa-lurking-isometry}`): any linear isometry
`V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U)` defined on a submodule `M₀ : Submodule ℂ (WithLp 2 (H × Y))`
dilates, after enlarging `H` to `WithLp 2 (H × H')`, to a unitary equivalence
`W : WithLp 2 (WithLp 2 (H × H') × Y) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (H × H') × U)` agreeing with
`V₀` on `M₀` embedded in the first coordinate, and every unital $*$-representation `ρ` on `H`
extends to `WithLp 2 (H × H')` via any character `χ`. -/
theorem exists_unitary_extension_of_isometry {H U Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (M₀ : Submodule ℂ (WithLp 2 (H × Y)))
    (V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U)) :
    let H' := WithLp 2
      (lp (fun _ : ℕ ↦ M₀.topologicalClosureᗮ) 2 ×
        lp (fun _ : ℕ ↦ (LinearMap.range V₀.toLinearMap).topologicalClosureᗮ) 2)
    ∃ W : WithLp 2 (WithLp 2 (H × H') × Y) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (H × H') × U),
      (∀ w : M₀,
        W (WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp w.1).1, (0 : H')), (WithLp.ofLp w.1).2)) =
          WithLp.toLp 2
            (WithLp.toLp 2 ((WithLp.ofLp (V₀ w)).1, (0 : H')), (WithLp.ofLp (V₀ w)).2)) ∧
      (∀ {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
        (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)), (A →⋆ₐ[ℂ] ℂ) →
        ∃ ρ' : A →⋆ₐ[ℂ] (WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H')),
          ∀ (a : A) (h : H),
            ρ' a (WithLp.toLp 2 (h, (0 : H'))) = WithLp.toLp 2 (ρ a h, (0 : H'))) := by
  intro H'
  refine ⟨lurkingExtensionEquiv M₀ V₀, fun w ↦ lurkingExtensionEquiv_apply_mem M₀ V₀ w, ?_⟩
  intro A _ _ _ ρ χ
  exact ⟨extendStarAlgHomByCharacter ρ χ, fun a h ↦ by simp⟩

end LurkingIsometry

end PaperLib.SchurAgler
