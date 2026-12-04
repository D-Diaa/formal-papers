/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.ElementaryGroup
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.NuclearDual
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.NuclearTensor
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.RapidSeq
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.TorusSmooth

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Schwartz–Bruhat Space of Elementary LCA Lie Groups: Tensor Decomposition and Duality

This module assembles the completed projective tensor product decomposition, algebraic tensor
embedding and density, iterated tensor power identifications, binary tensor products of tempered
distributions, and Fréchet–nuclear–Montel–reflexive–barrelled duality structure for the
Schwartz–Bruhat space `ElementarySchwartz m n r F` on an elementary locally compact abelian Lie
group `G = ℝ^m × 𝕋^n × ℤ^r × F` (with `m, n, r : ℕ` and `[Fintype F]`).

## Main declarations

- **Canonical completed projective tensor decomposition (`ElementarySchwartz`)**:
  - `ElementarySchwartz.tensorPure`: pure-tensor element
    `(x, θ, z, γ) ↦ f₁ x * f₂ θ * a z * c γ` in `ElementarySchwartz m n r F`.
  - `ElementarySchwartz.tensorEquiv`: canonical topological linear isomorphism
    `(((𝓢(ℝ^m, ℂ) ⊗̂_π C^∞(𝕋^n, ℂ)) ⊗̂_π s(ℤ^r)) ⊗̂_π (F → ℂ)) ≃L[ℂ] ElementarySchwartz m n r F`,
    with `ElementarySchwartz.tensorEquiv_tmul` and uniqueness
    `ElementarySchwartz.tensorEquiv_unique`.
  - `ElementarySchwartz.algebraicTensorCLM`: canonical continuous linear map from the algebraic
    4-fold projective tensor product `AlgebraicFactorTensor m n r F` into
    `ElementarySchwartz m n r F`, proved to be a dense uniform embedding
    (`ElementarySchwartz.isUniformEmbedding_algebraicTensorCLM`,
    `ElementarySchwartz.isEmbedding_algebraicTensorCLM`,
    `ElementarySchwartz.injective_algebraicTensorCLM`,
    `ElementarySchwartz.denseRange_algebraicTensorCLM`) extending uniquely to `tensorEquiv`.
- **Iterated completed projective tensor power isomorphisms**:
  - `SchwartzMap.completedProjectiveTensorPowCLE` (re-exported from `NuclearTensor`),
  - `UnitAddTorus.SmoothMap.completedProjectiveTensorPowCLE`
    (`CompletedProjectiveTensorPow ℂ (SmoothMap 1) n ≃L[ℂ] SmoothMap n`),
  - `LocallyConvex.RapidSeq.completedProjectiveTensorPowCLE`
    (`CompletedProjectiveTensorPow ℂ (RapidSeq 1) r ≃L[ℂ] RapidSeq r`).
- **Binary tensor products of tempered distributions**:
  - `SchwartzMap.dualTensorProd`, `UnitAddTorus.SmoothMap.dualTensorProd`,
    `LocallyConvex.RapidSeq.dualTensorProd`: continuous bilinear tensor products of strong dual
    elements on `𝓢(ℝ^m, ℂ)`, `C^∞(𝕋^n, ℂ)`, and `s(ℤ^r)`, with pure-tensor evaluation formulas,
    Fubini symmetry (`*_dualTensorProd_symm`), joint continuity, continuous linear extensions from
    completed projective tensor products of strong duals (`*_dualTensorProdCLM`), and preservation
    of equicontinuity (`*_equicontinuous_image2_dualTensorProd`).
- **Nuclearity, completeness, Montel, reflexivity, and barrelledness**:
  - `ElementarySchwartz.instIsNuclearSpace`, `ElementarySchwartz.instMontelSpace`,
    `ElementarySchwartz.instBarrelledSpace`, `ElementarySchwartz.canonicalEvalCLE`,
  - `ElementarySchwartz.strongDual_completeSpace`, `ElementarySchwartz.strongDual_isNuclearSpace`,
    `ElementarySchwartz.strongDual_montelSpace`, `ElementarySchwartz.strongDual_barrelledSpace`,
    `ElementarySchwartz.strongDualReflexiveCLE`.
- **Non-vacuity witness**:
  - `ElementarySchwartz.nontrivial_witness`: explicit nonzero element on the genuine non-degenerate
    elementary group `ℝ¹ × 𝕋¹ × ℤ¹ × ZMod 2` (`m = n = r = 1`, `F = ZMod 2`), witnessing
    nontriviality of `ElementarySchwartz`, its tensor decomposition, and its strong dual.
-/

open Bornology Filter LocallyConvex Set Topology UniformSpace
open scoped BigOperators ContDiff NNReal Real SchwartzMap TensorProduct Uniformity

public section

/-! ### Part 1: Iterated completed projective tensor power isomorphisms for `𝕋^n` and `ℤ^r` -/

namespace UnitAddTorus

namespace SmoothMap

/-- Iterated completed projective tensor equivalence identifying the `n`-th completed projective
tensor power of `SmoothMap 1` with `SmoothMap n`. -/
noncomputable def completedProjectiveTensorPowCLE :
    ∀ n : ℕ, CompletedProjectiveTensorPow ℂ (SmoothMap 1) n ≃L[ℂ] SmoothMap n
  | 0 => (CompletedProjectiveTensorPow.powZeroCLE ℂ (SmoothMap 1)).trans zeroCLE.symm
  | n + 1 =>
    (CompletedProjectiveTensorPow.powSuccCLE ℂ (SmoothMap 1) n).trans
      ((CompletedProjectiveTensor.congrCLE
          (completedProjectiveTensorPowCLE n) (ContinuousLinearEquiv.refl ℂ (SmoothMap 1))).trans
        (completedProjectiveTensorCLE n 1))

/-- Evaluation of `UnitAddTorus.SmoothMap.completedProjectiveTensorPowCLE 0`. -/
@[simp]
theorem completedProjectiveTensorPowCLE_zero
    (u : CompletedProjectiveTensorPow ℂ (SmoothMap 1) 0) (z : UnitAddTorus (Fin 0)) :
    completedProjectiveTensorPowCLE 0 u z =
      CompletedProjectiveTensorPow.powZeroCLE ℂ (SmoothMap 1) u := by
  change zeroCLE.symm (CompletedProjectiveTensorPow.powZeroCLE ℂ (SmoothMap 1) u) z = _
  simp

/-- Action of `UnitAddTorus.SmoothMap.completedProjectiveTensorPowCLE (n + 1)` on pure tensors. -/
@[grind =]
theorem completedProjectiveTensorPowCLE_succ_tmul (n : ℕ)
    (u : CompletedProjectiveTensorPow ℂ (SmoothMap 1) n) (g : SmoothMap 1) :
    completedProjectiveTensorPowCLE (n + 1)
        ((CompletedProjectiveTensorPow.powSuccCLE ℂ (SmoothMap 1) n).symm
          (CompletedProjectiveTensor.tmul ℂ _ _ u g)) =
      tensorMul (completedProjectiveTensorPowCLE n u) g := by
  change completedProjectiveTensorCLE n 1
      (CompletedProjectiveTensor.congrCLE
        (completedProjectiveTensorPowCLE n) (ContinuousLinearEquiv.refl ℂ (SmoothMap 1))
        (CompletedProjectiveTensorPow.powSuccCLE ℂ (SmoothMap 1) n
          ((CompletedProjectiveTensorPow.powSuccCLE ℂ (SmoothMap 1) n).symm
            (CompletedProjectiveTensor.tmul ℂ _ _ u g)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, CompletedProjectiveTensor.congrCLE_tmul,
    ContinuousLinearEquiv.refl_apply, completedProjectiveTensorCLE_tmul]

end SmoothMap

end UnitAddTorus

namespace LocallyConvex

namespace RapidSeq

/-- Iterated completed projective tensor equivalence identifying the `r`-th completed projective
tensor power of `RapidSeq 1` with `RapidSeq r`. -/
noncomputable def completedProjectiveTensorPowCLE :
    ∀ r : ℕ, CompletedProjectiveTensorPow ℂ (RapidSeq 1) r ≃L[ℂ] RapidSeq r
  | 0 => (CompletedProjectiveTensorPow.powZeroCLE ℂ (RapidSeq 1)).trans zeroCLE.symm
  | r + 1 =>
    (CompletedProjectiveTensorPow.powSuccCLE ℂ (RapidSeq 1) r).trans
      ((CompletedProjectiveTensor.congrCLE
          (completedProjectiveTensorPowCLE r) (ContinuousLinearEquiv.refl ℂ (RapidSeq 1))).trans
        (completedProjectiveTensorCLE r 1))

/-- Evaluation of `LocallyConvex.RapidSeq.completedProjectiveTensorPowCLE 0`. -/
@[simp]
theorem completedProjectiveTensorPowCLE_zero
    (u : CompletedProjectiveTensorPow ℂ (RapidSeq 1) 0) (z : Fin 0 → ℤ) :
    completedProjectiveTensorPowCLE 0 u z =
      CompletedProjectiveTensorPow.powZeroCLE ℂ (RapidSeq 1) u := by
  change zeroCLE.symm (CompletedProjectiveTensorPow.powZeroCLE ℂ (RapidSeq 1) u) z = _
  simp

/-- Action of `LocallyConvex.RapidSeq.completedProjectiveTensorPowCLE (r + 1)` on pure tensors. -/
@[grind =]
theorem completedProjectiveTensorPowCLE_succ_tmul (r : ℕ)
    (u : CompletedProjectiveTensorPow ℂ (RapidSeq 1) r) (b : RapidSeq 1)
    (z₁ : Fin r → ℤ) (z₂ : Fin 1 → ℤ) :
    completedProjectiveTensorPowCLE (r + 1)
        ((CompletedProjectiveTensorPow.powSuccCLE ℂ (RapidSeq 1) r).symm
          (CompletedProjectiveTensor.tmul ℂ _ _ u b))
        (Fin.append z₁ z₂) =
      completedProjectiveTensorPowCLE r u z₁ * b z₂ := by
  change completedProjectiveTensorCLE r 1
      (CompletedProjectiveTensor.congrCLE
        (completedProjectiveTensorPowCLE r) (ContinuousLinearEquiv.refl ℂ (RapidSeq 1))
        (CompletedProjectiveTensorPow.powSuccCLE ℂ (RapidSeq 1) r
          ((CompletedProjectiveTensorPow.powSuccCLE ℂ (RapidSeq 1) r).symm
            (CompletedProjectiveTensor.tmul ℂ _ _ u b))))
      (Fin.append z₁ z₂) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, CompletedProjectiveTensor.congrCLE_tmul,
    ContinuousLinearEquiv.refl_apply, completedProjectiveTensorCLE_tmul]

end RapidSeq

end LocallyConvex

/-! ### Part 2: Binary tensor products of strong dual elements -/

section DualTensorTransport

variable {E₁ E₂ E₁₂ : Type*}
  [AddCommGroup E₁] [Module ℂ E₁] [UniformSpace E₁] [IsFrechetSpace ℂ E₁] [IsNuclearSpace ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [UniformSpace E₂] [IsFrechetSpace ℂ E₂]
  [AddCommGroup E₁₂] [Module ℂ E₁₂] [UniformSpace E₁₂] [IsFrechetSpace ℂ E₁₂]

private noncomputable def dualTensorOfCLE
    (e : CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] E₁₂)
    (T : StrongDual ℂ E₁) (S : StrongDual ℂ E₂) : StrongDual ℂ E₁₂ :=
  (StrongDual.tensorProd T S).comp e.symm.toContinuousLinearMap

private noncomputable def dualPrecompCLE (e : CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] E₁₂) :
    StrongDual ℂ (CompletedProjectiveTensor ℂ E₁ E₂) ≃L[ℂ] StrongDual ℂ E₁₂ := by
  let fwd : StrongDual ℂ (CompletedProjectiveTensor ℂ E₁ E₂) →ₗ[ℂ] StrongDual ℂ E₁₂ :=
    { toFun := fun φ ↦ φ.comp e.symm.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  let bwd : StrongDual ℂ E₁₂ →ₗ[ℂ] StrongDual ℂ (CompletedProjectiveTensor ℂ E₁ E₂) :=
    { toFun := fun ψ ↦ ψ.comp e.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  have hfwd : Continuous fwd := by
    refine WithSeminorms.continuous_of_isBounded
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := CompletedProjectiveTensor ℂ E₁ E₂))
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := E₁₂)) fwd fun ⟨B, hB⟩ ↦ ?_
    have hB' : IsVonNBounded ℂ (e.symm '' B) := hB.image e.symm.toContinuousLinearMap
    refine ⟨{⟨e.symm '' B, hB'⟩}, 1, fun φ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, StrongDual.boundedSeminorm_le_iff]
    exact ⟨apply_nonneg _ _, fun x hx ↦
      StrongDual.norm_apply_le_boundedSeminorm hB' φ (mem_image_of_mem _ hx)⟩
  have hbwd : Continuous bwd := by
    refine WithSeminorms.continuous_of_isBounded
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := E₁₂))
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := CompletedProjectiveTensor ℂ E₁ E₂))
      bwd fun ⟨B, hB⟩ ↦ ?_
    have hB' : IsVonNBounded ℂ (e '' B) := hB.image e.toContinuousLinearMap
    refine ⟨{⟨e '' B, hB'⟩}, 1, fun ψ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, StrongDual.boundedSeminorm_le_iff]
    exact ⟨apply_nonneg _ _, fun x hx ↦
      StrongDual.norm_apply_le_boundedSeminorm hB' ψ (mem_image_of_mem _ hx)⟩
  exact ContinuousLinearEquiv.equivOfInverse ⟨fwd, hfwd⟩ ⟨bwd, hbwd⟩
    (fun φ ↦ ContinuousLinearMap.ext fun z ↦ by
      change φ (e.symm (e z)) = φ z; rw [e.symm_apply_apply])
    (fun ψ ↦ ContinuousLinearMap.ext fun x ↦ by
      change ψ (e (e.symm x)) = ψ x; rw [e.apply_symm_apply])

omit [IsFrechetSpace ℂ E₁₂] in
private theorem continuous_dualTensorOfCLE
    (e : CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] E₁₂) :
    Continuous (fun p : StrongDual ℂ E₁ × StrongDual ℂ E₂ ↦ dualTensorOfCLE e p.1 p.2) :=
  (dualPrecompCLE e).continuous.comp StrongDual.continuous_tensorProd

private noncomputable def dualTensorCLMOfCLE
    (e : CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] E₁₂) :
    CompletedProjectiveTensor ℂ (StrongDual ℂ E₁) (StrongDual ℂ E₂) →L[ℂ] StrongDual ℂ E₁₂ :=
  (dualPrecompCLE e).toContinuousLinearMap.comp StrongDual.tensorProdCompletedCLM

omit [IsNuclearSpace ℂ E₁] in
private theorem equicontinuous_image2_dualTensorOfCLE
    (e : CompletedProjectiveTensor ℂ E₁ E₂ ≃L[ℂ] E₁₂)
    {A : Set (StrongDual ℂ E₁)} {B : Set (StrongDual ℂ E₂)}
    (hA : Equicontinuous (fun T : A ↦ (T.1 : E₁ → ℂ)))
    (hB : Equicontinuous (fun S : B ↦ (S.1 : E₂ → ℂ))) :
    Equicontinuous (fun φ : Set.image2 (dualTensorOfCLE e) A B ↦ (φ.1 : E₁₂ → ℂ)) := by
  have heq := StrongDual.equicontinuous_image2_tensorProd hA hB
  rw [equicontinuous_iff_continuous] at heq ⊢
  let _ := (‹IsFrechetSpace ℂ E₁›).isUniformAddGroup
  let _ := (‹IsFrechetSpace ℂ E₂›).isUniformAddGroup
  let _ := (‹IsFrechetSpace ℂ E₁₂›).isUniformAddGroup
  let pick : Set.image2 (dualTensorOfCLE e) A B →
      Set.image2 (StrongDual.tensorProd (𝕜 := ℂ) (E₁ := E₁) (E₂ := E₂)) A B :=
    fun φ ↦
      ⟨StrongDual.tensorProd φ.2.choose φ.2.choose_spec.2.choose,
        ⟨φ.2.choose, φ.2.choose_spec.1, φ.2.choose_spec.2.choose,
          φ.2.choose_spec.2.choose_spec.1, rfl⟩⟩
  have hpick : ∀ (φ : Set.image2 (dualTensorOfCLE e) A B) (x : E₁₂),
      φ.1 x = (pick φ).1 (e.symm x) := fun φ x ↦ by
    have hφ := φ.2.choose_spec.2.choose_spec.2
    rw [← hφ]; rfl
  have hfun : (UniformFun.ofFun ∘ Function.swap fun φ : Set.image2 (dualTensorOfCLE e) A B ↦
        (φ.1 : E₁₂ → ℂ)) =
      (fun g : UniformFun
          (Set.image2 (StrongDual.tensorProd (𝕜 := ℂ) (E₁ := E₁) (E₂ := E₂)) A B) ℂ ↦
        UniformFun.ofFun (fun φ ↦ UniformFun.toFun g (pick φ))) ∘
      ((UniformFun.ofFun ∘ Function.swap fun f : Set.image2 (StrongDual.tensorProd (𝕜 := ℂ)
          (E₁ := E₁) (E₂ := E₂)) A B ↦ (f.1 : CompletedProjectiveTensor ℂ E₁ E₂ → ℂ)) ∘
        e.symm) := by
    funext x
    change UniformFun.ofFun (fun φ ↦ φ.1 x) =
      UniformFun.ofFun (fun φ ↦ (pick φ).1 (e.symm x))
    congr 1; funext φ; exact hpick φ x
  rw [hfun]
  exact (UniformFun.precomp_uniformContinuous (f := pick)).continuous.comp
    (heq.comp e.symm.continuous)

end DualTensorTransport

namespace SchwartzMap

/-- Binary tensor product of tempered distributions `T ∈ 𝓢(ℝ^m, ℂ)'_β` and `S ∈ 𝓢(ℝ^{m'}, ℂ)'_β`
yielding a tempered distribution `T ⊗ S ∈ 𝓢(ℝ^{m + m'}, ℂ)'_β` via
`SchwartzMap.completedProjectiveTensorCLE m m'`. -/
noncomputable def dualTensorProd {m m' : ℕ}
    (T : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (S : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  dualTensorOfCLE (completedProjectiveTensorCLE m m') T S

/-- On a pure tensor `tensorMul f g`, `SchwartzMap.dualTensorProd T S` evaluates to `T f * S g`. -/
@[simp]
theorem dualTensorProd_tensorMul {m m' : ℕ}
    (T : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (S : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    dualTensorProd T S (tensorMul f g) = T f * S g := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  change StrongDual.tensorProd T S ((completedProjectiveTensorCLE m m').symm (tensorMul f g)) =
    T f * S g
  rw [← completedProjectiveTensorCLE_tmul, ContinuousLinearEquiv.symm_apply_apply,
    StrongDual.tensorProd_tmul]

/-- Fubini symmetry of `SchwartzMap.dualTensorProd`: `T ⊗ S` equals contracting on the left with
`T` and then pairing with `S`. -/
theorem dualTensorProd_symm {m m' : ℕ}
    (T : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (S : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ)) :
    let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
    let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
    dualTensorProd T S h =
      S (CompletedProjectiveTensor.contractLeft T
        ((completedProjectiveTensorCLE m m').symm h)) := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  exact DFunLike.congr_fun (StrongDual.tensorProd_eq_comp_contractLeft T S)
    ((completedProjectiveTensorCLE m m').symm h)

/-- Joint continuity of `(T, S) ↦ SchwartzMap.dualTensorProd T S` on strong duals. -/
theorem continuous_dualTensorProd (m m' : ℕ) :
    Continuous (fun p : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) ×
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) ↦ dualTensorProd p.1 p.2) := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  exact continuous_dualTensorOfCLE (completedProjectiveTensorCLE m m')

/-- Continuous linear extension
`𝓢(ℝ^m, ℂ)'_β ⊗̂_π 𝓢(ℝ^{m'}, ℂ)'_β →L[ℂ] 𝓢(ℝ^{m + m'}, ℂ)'_β` of `SchwartzMap.dualTensorProd`. -/
noncomputable def dualTensorProdCLM (m m' : ℕ) :
    CompletedProjectiveTensor ℂ
      (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) →L[ℂ]
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  dualTensorCLMOfCLE (completedProjectiveTensorCLE m m')

/-- Action of `SchwartzMap.dualTensorProdCLM` on a pure tensor `T ⊗ S`. -/
@[grind =]
theorem dualTensorProdCLM_tmul {m m' : ℕ}
    (T : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (S : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    dualTensorProdCLM m m' (CompletedProjectiveTensor.tmul ℂ _ _ T S) = dualTensorProd T S := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  change dualPrecompCLE (completedProjectiveTensorCLE m m')
    (StrongDual.tensorProdCompletedCLM (CompletedProjectiveTensor.tmul ℂ _ _ T S)) = _
  rw [StrongDual.tensorProdCompletedCLM_tmul]; rfl

/-- Tensor products of equicontinuous subsets of `𝓢(ℝ^m, ℂ)'` and `𝓢(ℝ^{m'}, ℂ)'` form an
equicontinuous subset of `𝓢(ℝ^{m + m'}, ℂ)'`. -/
theorem equicontinuous_image2_dualTensorProd {m m' : ℕ}
    {A : Set (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))}
    {B : Set (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ))}
    (hA : Equicontinuous (fun T : A ↦ (T.1 : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) → ℂ)))
    (hB : Equicontinuous (fun S : B ↦ (S.1 : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) → ℂ))) :
    Equicontinuous (fun φ : Set.image2 dualTensorProd A B ↦
      (φ.1 : 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) → ℂ)) := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m'), ℂ) := isFrechetSpace
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (m + m')), ℂ) := isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := isNuclearSpace m
  exact equicontinuous_image2_dualTensorOfCLE (completedProjectiveTensorCLE m m') hA hB

end SchwartzMap

namespace UnitAddTorus

namespace SmoothMap

/-- Binary tensor product of distributions on tori `T ∈ C^∞(𝕋^n)'_β` and `S ∈ C^∞(𝕋^{n'})'_β`,
yielding `T ⊗ S ∈ C^∞(𝕋^{n + n'})'_β`. -/
noncomputable def dualTensorProd {n n' : ℕ}
    (T : StrongDual ℂ (SmoothMap n)) (S : StrongDual ℂ (SmoothMap n')) :
    StrongDual ℂ (SmoothMap (n + n')) :=
  dualTensorOfCLE (completedProjectiveTensorCLE n n') T S

/-- On a pure tensor `tensorMul f g`, `UnitAddTorus.SmoothMap.dualTensorProd T S` equals
`T f * S g`. -/
@[simp]
theorem dualTensorProd_tensorMul {n n' : ℕ}
    (T : StrongDual ℂ (SmoothMap n)) (S : StrongDual ℂ (SmoothMap n'))
    (f : SmoothMap n) (g : SmoothMap n') :
    dualTensorProd T S (tensorMul f g) = T f * S g := by
  change StrongDual.tensorProd T S ((completedProjectiveTensorCLE n n').symm (tensorMul f g)) =
    T f * S g
  rw [← completedProjectiveTensorCLE_tmul, ContinuousLinearEquiv.symm_apply_apply,
    StrongDual.tensorProd_tmul]

/-- Fubini symmetry of `UnitAddTorus.SmoothMap.dualTensorProd`. -/
theorem dualTensorProd_symm {n n' : ℕ}
    (T : StrongDual ℂ (SmoothMap n)) (S : StrongDual ℂ (SmoothMap n'))
    (h : SmoothMap (n + n')) :
    dualTensorProd T S h =
      S (CompletedProjectiveTensor.contractLeft T ((completedProjectiveTensorCLE n n').symm h)) :=
  DFunLike.congr_fun (StrongDual.tensorProd_eq_comp_contractLeft T S)
    ((completedProjectiveTensorCLE n n').symm h)

/-- Joint continuity of `(T, S) ↦ UnitAddTorus.SmoothMap.dualTensorProd T S`. -/
theorem continuous_dualTensorProd (n n' : ℕ) :
    Continuous (fun p : StrongDual ℂ (SmoothMap n) × StrongDual ℂ (SmoothMap n') ↦
      dualTensorProd p.1 p.2) :=
  continuous_dualTensorOfCLE (completedProjectiveTensorCLE n n')

/-- Continuous linear extension
`C^∞(𝕋^n)'_β ⊗̂_π C^∞(𝕋^{n'})'_β →L[ℂ] C^∞(𝕋^{n + n'})'_β`. -/
noncomputable def dualTensorProdCLM (n n' : ℕ) :
    CompletedProjectiveTensor ℂ (StrongDual ℂ (SmoothMap n)) (StrongDual ℂ (SmoothMap n')) →L[ℂ]
      StrongDual ℂ (SmoothMap (n + n')) :=
  dualTensorCLMOfCLE (completedProjectiveTensorCLE n n')

/-- Action of `UnitAddTorus.SmoothMap.dualTensorProdCLM` on a pure tensor `T ⊗ S`. -/
@[grind =]
theorem dualTensorProdCLM_tmul {n n' : ℕ}
    (T : StrongDual ℂ (SmoothMap n)) (S : StrongDual ℂ (SmoothMap n')) :
    dualTensorProdCLM n n' (CompletedProjectiveTensor.tmul ℂ _ _ T S) = dualTensorProd T S := by
  change dualPrecompCLE (completedProjectiveTensorCLE n n')
    (StrongDual.tensorProdCompletedCLM (CompletedProjectiveTensor.tmul ℂ _ _ T S)) = _
  rw [StrongDual.tensorProdCompletedCLM_tmul]; rfl

/-- Tensor products of equicontinuous subsets of `C^∞(𝕋^n)'` and `C^∞(𝕋^{n'})'` form an
equicontinuous subset of `C^∞(𝕋^{n + n'})'`. -/
theorem equicontinuous_image2_dualTensorProd {n n' : ℕ}
    {A : Set (StrongDual ℂ (SmoothMap n))} {B : Set (StrongDual ℂ (SmoothMap n'))}
    (hA : Equicontinuous (fun T : A ↦ (T.1 : SmoothMap n → ℂ)))
    (hB : Equicontinuous (fun S : B ↦ (S.1 : SmoothMap n' → ℂ))) :
    Equicontinuous (fun φ : Set.image2 dualTensorProd A B ↦
      (φ.1 : SmoothMap (n + n') → ℂ)) :=
  equicontinuous_image2_dualTensorOfCLE (completedProjectiveTensorCLE n n') hA hB

end SmoothMap

end UnitAddTorus

namespace LocallyConvex

namespace RapidSeq

/-- Binary tensor product of continuous dual functionals `T ∈ s(ℤ^r)'_β` and `S ∈ s(ℤ^{r'})'_β`,
yielding `T ⊗ S ∈ s(ℤ^{r + r'})'_β`. -/
noncomputable def dualTensorProd {r r' : ℕ}
    (T : StrongDual ℂ (RapidSeq r)) (S : StrongDual ℂ (RapidSeq r')) :
    StrongDual ℂ (RapidSeq (r + r')) :=
  dualTensorOfCLE (completedProjectiveTensorCLE r r') T S

/-- On a pure tensor image `completedProjectiveTensorCLE r r' (tmul a b)`,
`RapidSeq.dualTensorProd T S` equals `T a * S b`. -/
@[grind =]
theorem dualTensorProd_tmul {r r' : ℕ}
    (T : StrongDual ℂ (RapidSeq r)) (S : StrongDual ℂ (RapidSeq r'))
    (a : RapidSeq r) (b : RapidSeq r') :
    dualTensorProd T S
      (completedProjectiveTensorCLE r r' (CompletedProjectiveTensor.tmul ℂ _ _ a b)) =
      T a * S b := by
  change StrongDual.tensorProd T S
    ((completedProjectiveTensorCLE r r').symm
      (completedProjectiveTensorCLE r r' (CompletedProjectiveTensor.tmul ℂ _ _ a b))) = T a * S b
  rw [ContinuousLinearEquiv.symm_apply_apply, StrongDual.tensorProd_tmul]

/-- Fubini symmetry of `LocallyConvex.RapidSeq.dualTensorProd`. -/
theorem dualTensorProd_symm {r r' : ℕ}
    (T : StrongDual ℂ (RapidSeq r)) (S : StrongDual ℂ (RapidSeq r'))
    (h : RapidSeq (r + r')) :
    dualTensorProd T S h =
      S (CompletedProjectiveTensor.contractLeft T ((completedProjectiveTensorCLE r r').symm h)) :=
  DFunLike.congr_fun (StrongDual.tensorProd_eq_comp_contractLeft T S)
    ((completedProjectiveTensorCLE r r').symm h)

/-- Joint continuity of `(T, S) ↦ LocallyConvex.RapidSeq.dualTensorProd T S`. -/
theorem continuous_dualTensorProd (r r' : ℕ) :
    Continuous (fun p : StrongDual ℂ (RapidSeq r) × StrongDual ℂ (RapidSeq r') ↦
      dualTensorProd p.1 p.2) :=
  continuous_dualTensorOfCLE (completedProjectiveTensorCLE r r')

/-- Continuous linear extension
`s(ℤ^r)'_β ⊗̂_π s(ℤ^{r'})'_β →L[ℂ] s(ℤ^{r + r'})'_β`. -/
noncomputable def dualTensorProdCLM (r r' : ℕ) :
    CompletedProjectiveTensor ℂ (StrongDual ℂ (RapidSeq r)) (StrongDual ℂ (RapidSeq r')) →L[ℂ]
      StrongDual ℂ (RapidSeq (r + r')) :=
  dualTensorCLMOfCLE (completedProjectiveTensorCLE r r')

/-- Action of `LocallyConvex.RapidSeq.dualTensorProdCLM` on a pure tensor `T ⊗ S`. -/
@[grind =]
theorem dualTensorProdCLM_tmul {r r' : ℕ}
    (T : StrongDual ℂ (RapidSeq r)) (S : StrongDual ℂ (RapidSeq r')) :
    dualTensorProdCLM r r' (CompletedProjectiveTensor.tmul ℂ _ _ T S) = dualTensorProd T S := by
  change dualPrecompCLE (completedProjectiveTensorCLE r r')
    (StrongDual.tensorProdCompletedCLM (CompletedProjectiveTensor.tmul ℂ _ _ T S)) = _
  rw [StrongDual.tensorProdCompletedCLM_tmul]; rfl

/-- Tensor products of equicontinuous subsets of `s(ℤ^r)'` and `s(ℤ^{r'})'` form an
equicontinuous subset of `s(ℤ^{r + r'})'`. -/
theorem equicontinuous_image2_dualTensorProd {r r' : ℕ}
    {A : Set (StrongDual ℂ (RapidSeq r))} {B : Set (StrongDual ℂ (RapidSeq r'))}
    (hA : Equicontinuous (fun T : A ↦ (T.1 : RapidSeq r → ℂ)))
    (hB : Equicontinuous (fun S : B ↦ (S.1 : RapidSeq r' → ℂ))) :
    Equicontinuous (fun φ : Set.image2 dualTensorProd A B ↦
      (φ.1 : RapidSeq (r + r') → ℂ)) :=
  equicontinuous_image2_dualTensorOfCLE (completedProjectiveTensorCLE r r') hA hB

end RapidSeq

end LocallyConvex

/-! ### Part 3: Tensor product decomposition of `ElementarySchwartz m n r F` -/

namespace ElementarySchwartz

section TensorDecomposition

/-- Pure-tensor element `(x, θ, z, γ) ↦ f₁ x * f₂ θ * a z * c γ` in `ElementarySchwartz m n r F`,
built from `f₁ : 𝓢(ℝ^m, ℂ)`, `f₂ : C^∞(𝕋^n, ℂ)`, `a : s(ℤ^r)`, and `c : F → ℂ`. -/
noncomputable def tensorPure {m n r : ℕ} {F : Type*} [Fintype F]
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : UnitAddTorus.SmoothMap n)
    (a : RapidSeq r) (c : F → ℂ) : ElementarySchwartz m n r F :=
  ofProd f₁ (f₂.toSmoothFunctions) a c

@[simp]
theorem tensorPure_apply {m n r : ℕ} {F : Type*} [Fintype F]
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : UnitAddTorus.SmoothMap n)
    (a : RapidSeq r) (c : F → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (θ : UnitAddTorus (Fin n)) (z : Fin r → ℤ) (γ : F) :
    tensorPure f₁ f₂ a c (x, θ, z, γ) = f₁ x * f₂ θ * a z * c γ :=
  ofProd_apply f₁ f₂.toSmoothFunctions a c x θ z γ

/-- The iterated completed projective tensor product
`(((𝓢(ℝ^m, ℂ) ⊗̂_π C^∞(𝕋^n, ℂ)) ⊗̂_π s(ℤ^r)) ⊗̂_π (F → ℂ))`. -/
abbrev CompletedFactorTensor (m n r : ℕ) (F : Type*) :=
  CompletedProjectiveTensor ℂ
    (CompletedProjectiveTensor ℂ
      (CompletedProjectiveTensor ℂ
        𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r))
    (F → ℂ)

/-- The iterated algebraic projective tensor product
`(((𝓢(ℝ^m, ℂ) ⊗_π C^∞(𝕋^n, ℂ)) ⊗_π s(ℤ^r)) ⊗_π (F → ℂ))`. -/
abbrev AlgebraicFactorTensor (m n r : ℕ) (F : Type*) :=
  ProjectiveTensor ℂ
    (ProjectiveTensor ℂ
      (ProjectiveTensor ℂ
        𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r))
    (F → ℂ)

private noncomputable def rapidSeqValuedSwapAddCLE
    (n r : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [UniformSpace E] [hE : IsFrechetSpace ℂ E] :
    RapidSeqValued r (RapidSeqValued n E) ≃L[ℂ] RapidSeqValued (n + r) E := by
  have := hE.isUniformAddGroup; have := hE.t2Space; have := hE.completeSpace
  have : ContinuousSMul ℂ E := (PolynormableSpace.withSeminorms ℂ E).continuousSMul
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let toRN : RapidSeqValued r (RapidSeqValued n E) ≃L[ℂ] RapidSeqValued (r + n) E :=
    RapidSeqValued.addCLE r n
  let swapIdx : (Fin (n + r) → ℤ) ≃ (Fin (r + n) → ℤ) :=
    Equiv.arrowCongr (finAddFlip (m := n) (n := r)) (Equiv.refl ℤ)
  have hnorm_swap : ∀ w : Fin (n + r) → ℤ, ‖swapIdx w‖ = ‖w‖ := fun w ↦ by
    simp only [Pi.norm_def]; congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ ↦ ?_
      exact Finset.le_sup (f := fun j : Fin (n + r) ↦ ‖w j‖₊) (Finset.mem_univ _)
    · refine Finset.sup_le fun j _ ↦ ?_
      have h := Finset.le_sup (f := fun i : Fin (r + n) ↦ ‖swapIdx w i‖₊)
        (Finset.mem_univ ((finAddFlip (m := n) (n := r)) j))
      simpa [swapIdx] using h
  have hnorm_symm : ∀ w : Fin (r + n) → ℤ, ‖swapIdx.symm w‖ = ‖w‖ := fun w ↦ by
    simpa [Equiv.apply_symm_apply] using (hnorm_swap (swapIdx.symm w)).symm
  let fwdL : RapidSeqValued (r + n) E →ₗ[ℂ] RapidSeqValued (n + r) E :=
    { toFun := fun a ↦ ⟨fun w ↦ a (swapIdx w), fun p hp k ↦ by
        obtain ⟨C, hC⟩ := a.decay hp k
        exact ⟨C, fun w ↦ by rw [← hnorm_swap w]; exact hC (swapIdx w)⟩⟩
      map_add' := fun _ _ ↦ RapidSeqValued.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ RapidSeqValued.ext fun _ ↦ rfl }
  let bwdL : RapidSeqValued (n + r) E →ₗ[ℂ] RapidSeqValued (r + n) E :=
    { toFun := fun b ↦ ⟨fun w ↦ b (swapIdx.symm w), fun p hp k ↦ by
        obtain ⟨C, hC⟩ := b.decay hp k
        exact ⟨C, fun w ↦ by rw [← hnorm_symm w]; exact hC (swapIdx.symm w)⟩⟩
      map_add' := fun _ _ ↦ RapidSeqValued.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ RapidSeqValued.ext fun _ ↦ rfl }
  have hfwd : Continuous fwdL :=
    WithSeminorms.continuous_of_isBounded RapidSeqValued.withSeminorms RapidSeqValued.withSeminorms
      fwdL fun ⟨⟨p, hp⟩, k⟩ ↦ ⟨{(⟨p, hp⟩, k)}, 1, fun a ↦ by
        rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
          RapidSeqValued.seminormFamily_apply, RapidSeqValued.seminormFamily_apply,
          RapidSeqValued.seminorm_le_iff]
        intro w
        change (1 + ‖w‖) ^ k * p (a (swapIdx w)) ≤ RapidSeqValued.seminorm hp k a
        rw [← hnorm_swap w]
        exact RapidSeqValued.pow_mul_seminorm_le_seminorm hp k a (swapIdx w)⟩
  have hbwd : Continuous bwdL :=
    WithSeminorms.continuous_of_isBounded RapidSeqValued.withSeminorms RapidSeqValued.withSeminorms
      bwdL fun ⟨⟨p, hp⟩, k⟩ ↦ ⟨{(⟨p, hp⟩, k)}, 1, fun b ↦ by
        rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
          RapidSeqValued.seminormFamily_apply, RapidSeqValued.seminormFamily_apply,
          RapidSeqValued.seminorm_le_iff]
        intro w
        change (1 + ‖w‖) ^ k * p (b (swapIdx.symm w)) ≤ RapidSeqValued.seminorm hp k b
        rw [← hnorm_symm w]
        exact RapidSeqValued.pow_mul_seminorm_le_seminorm hp k b (swapIdx.symm w)⟩
  let swapCLE : RapidSeqValued (r + n) E ≃L[ℂ] RapidSeqValued (n + r) E :=
    ContinuousLinearEquiv.equivOfInverse ⟨fwdL, hfwd⟩ ⟨bwdL, hbwd⟩
      (fun a ↦ RapidSeqValued.ext fun w ↦ by change a (swapIdx (swapIdx.symm w)) = a w; simp)
      (fun b ↦ RapidSeqValued.ext fun w ↦ by change b (swapIdx.symm (swapIdx w)) = b w; simp)
  exact toRN.trans swapCLE

private theorem rapidSeqValuedSwapAddCLE_apply_append
    (n r : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsFrechetSpace ℂ E]
    (u : RapidSeqValued r (RapidSeqValued n E)) (l : Fin n → ℤ) (z : Fin r → ℤ) :
    rapidSeqValuedSwapAddCLE n r E u (Fin.append l z) = u z l := by
  have heq : (fun i : Fin (r + n) ↦ Fin.append l z (finAddFlip i)) = Fin.append z l := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · simp [finAddFlip]
    · simp [finAddFlip]
  change RapidSeqValued.addCLE r n u (fun i : Fin (r + n) ↦ Fin.append l z (finAddFlip i)) = u z l
  rw [heq, RapidSeqValued.addCLE_apply_append]

private noncomputable def factorStep1 (m n : ℕ) :
    CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n) ≃L[ℂ]
      RapidSeqValued n 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  (CompletedProjectiveTensor.congrCLE
      (ContinuousLinearEquiv.refl ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      (UnitAddTorus.SmoothMap.fourierCLE n)).trans
    (RapidSeqValued.completedProjectiveTensorCLE n 𝓢(EuclideanSpace ℝ (Fin m), ℂ))

private theorem factorStep1_tmul {m n : ℕ}
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (f₂ : UnitAddTorus.SmoothMap n) (l : Fin n → ℤ) :
    factorStep1 m n (CompletedProjectiveTensor.tmul ℂ _ _ f₁ f₂) l =
      UnitAddTorus.mFourierCoeff f₂ l • f₁ := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  rw [factorStep1, ContinuousLinearEquiv.trans_apply, CompletedProjectiveTensor.congrCLE_tmul,
    ContinuousLinearEquiv.refl_apply, RapidSeqValued.completedProjectiveTensorCLE_tmul,
    UnitAddTorus.SmoothMap.fourierCLE_apply]

private noncomputable def factorStep2 (m n r : ℕ) :
    CompletedProjectiveTensor ℂ
      (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r) ≃L[ℂ]
      RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  (CompletedProjectiveTensor.congrCLE
      (factorStep1 m n) (ContinuousLinearEquiv.refl ℂ (RapidSeq r))).trans
    ((RapidSeqValued.completedProjectiveTensorCLE r
        (RapidSeqValued n 𝓢(EuclideanSpace ℝ (Fin m), ℂ))).trans
      (rapidSeqValuedSwapAddCLE n r 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))

private theorem factorStep2_tmul {m n r : ℕ}
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (f₂ : UnitAddTorus.SmoothMap n) (a : RapidSeq r)
    (l : Fin n → ℤ) (z : Fin r → ℤ) :
    factorStep2 m n r
      (CompletedProjectiveTensor.tmul ℂ _ _
        (CompletedProjectiveTensor.tmul ℂ _ _ f₁ f₂) a) (Fin.append l z) =
      (UnitAddTorus.mFourierCoeff f₂ l * a z) • f₁ := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  rw [factorStep2, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    CompletedProjectiveTensor.congrCLE_tmul, ContinuousLinearEquiv.refl_apply,
    rapidSeqValuedSwapAddCLE_apply_append, RapidSeqValued.completedProjectiveTensorCLE_tmul,
    RapidSeqValued.coe_smul, factorStep1_tmul, smul_smul, mul_comm]

private noncomputable def factorStep3 (m n r : ℕ) (F : Type*) [Fintype F] :
    CompletedFactorTensor m n r F ≃L[ℂ]
      (F → RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  (CompletedProjectiveTensor.congrCLE
      (factorStep2 m n r) (ContinuousLinearEquiv.refl ℂ (F → ℂ))).trans
    (CompletedProjectiveTensor.piFiniteCLE ℂ
      (RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ι := F))

private theorem factorStep3_tmul {m n r : ℕ} {F : Type*} [Fintype F]
    (u : CompletedProjectiveTensor ℂ
      (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r))
    (c : F → ℂ) (γ : F) :
    factorStep3 m n r F (CompletedProjectiveTensor.tmul ℂ _ (F → ℂ) u c) γ =
      c γ • factorStep2 m n r u := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  rw [factorStep3, ContinuousLinearEquiv.trans_apply, CompletedProjectiveTensor.congrCLE_tmul,
    ContinuousLinearEquiv.refl_apply, CompletedProjectiveTensor.piFiniteCLE_tmul]

/-- **Canonical completed projective tensor decomposition of `ElementarySchwartz m n r F`**:
`(((𝓢(ℝ^m, ℂ) ⊗̂_π C^∞(𝕋^n, ℂ)) ⊗̂_π s(ℤ^r)) ⊗̂_π (F → ℂ)) ≃L[ℂ] ElementarySchwartz m n r F`,
mapping pure tensors `((f₁ ⊗ f₂) ⊗ a) ⊗ c` to `tensorPure f₁ f₂ a c`. -/
noncomputable def tensorEquiv (m n r : ℕ) (F : Type*) [Fintype F] :
    CompletedFactorTensor m n r F ≃L[ℂ] ElementarySchwartz m n r F :=
  (factorStep3 m n r F).trans partialFourierCLE.symm

/-- Action of `ElementarySchwartz.tensorEquiv` on a pure tensor `((f₁ ⊗ f₂) ⊗ a) ⊗ c`. -/
@[grind =]
theorem tensorEquiv_tmul {m n r : ℕ} {F : Type*} [Fintype F]
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : UnitAddTorus.SmoothMap n)
    (a : RapidSeq r) (c : F → ℂ) :
    tensorEquiv m n r F
      (CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)
        (CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
          (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c) =
      tensorPure f₁ f₂ a c := by
  apply partialFourierCLE.injective
  rw [tensorEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  funext γ
  rw [factorStep3_tmul]
  apply RapidSeqValued.ext
  intro w
  have hw : w = Fin.append (fun i ↦ w (Fin.castAdd r i)) (fun j ↦ w (Fin.natAdd n j)) := by
    ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [hw, tensorPure, partialFourierCLE_ofProd, RapidSeqValued.coe_smul, factorStep2_tmul,
    smul_smul]
  have hf₂ : (f₂.toSmoothFunctions : UnitAddTorus (Fin n) → ℂ) = ⇑f₂ := rfl
  rw [hf₂]
  congr 1; ring

/-- Uniqueness of the continuous linear extension `ElementarySchwartz.tensorEquiv`: any continuous
linear map agreeing with `tensorPure` on pure tensors equals `tensorEquiv m n r F`. -/
theorem tensorEquiv_unique {m n r : ℕ} {F : Type*} [Fintype F]
    (Φ : CompletedFactorTensor m n r F →L[ℂ] ElementarySchwartz m n r F)
    (hΦ : ∀ (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (f₂ : UnitAddTorus.SmoothMap n)
        (a : RapidSeq r) (c : F → ℂ),
      Φ (CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)
          (CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
            (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c) =
        tensorPure f₁ f₂ a c) :
    Φ = (tensorEquiv m n r F).toContinuousLinearMap := by
  refine CompletedProjectiveTensor.continuousLinearMap_ext fun u c ↦ ?_
  let Φ₁ : CompletedProjectiveTensor ℂ
      (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r) →L[ℂ] ElementarySchwartz m n r F :=
    Φ.comp ⟨(CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)).flip c,
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left c)⟩
  let Ψ₁ : CompletedProjectiveTensor ℂ
      (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r) →L[ℂ] ElementarySchwartz m n r F :=
    (tensorEquiv m n r F).toContinuousLinearMap.comp
      ⟨(CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)).flip c,
        (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left c)⟩
  suffices h : Φ₁ = Ψ₁ from DFunLike.congr_fun h u
  refine CompletedProjectiveTensor.continuousLinearMap_ext fun w a ↦ ?_
  let Φ₂ : CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
      (UnitAddTorus.SmoothMap n) →L[ℂ] ElementarySchwartz m n r F :=
    Φ₁.comp ⟨(CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)).flip a,
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left a)⟩
  let Ψ₂ : CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
      (UnitAddTorus.SmoothMap n) →L[ℂ] ElementarySchwartz m n r F :=
    Ψ₁.comp ⟨(CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)).flip a,
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left a)⟩
  suffices h2 : Φ₂ = Ψ₂ from DFunLike.congr_fun h2 w
  refine CompletedProjectiveTensor.continuousLinearMap_ext fun f₁ f₂ ↦ ?_
  change Φ (CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)
      (CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
        (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c) =
    tensorEquiv m n r F (CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)
      (CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
        (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c)
  rw [hΦ f₁ f₂ a c, tensorEquiv_tmul]

/-! ### Algebraic 4-fold projective tensor embedding and density -/

private noncomputable def algToCompleted1 (m n : ℕ) :
    ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n) →L[ℂ]
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n) :=
  UniformSpace.Completion.toComplL (S := ℂ)

private noncomputable def algToCompleted2 (m n r : ℕ) :
    ProjectiveTensor ℂ
      (ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r) →L[ℂ]
      CompletedProjectiveTensor ℂ
        (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
        (RapidSeq r) :=
  (UniformSpace.Completion.toComplL (S := ℂ)).comp
    (ProjectiveTensor.map (algToCompleted1 m n) (ContinuousLinearMap.id ℂ (RapidSeq r)))

/-- Canonical embedding of the algebraic 4-fold projective tensor product into the completed
4-fold projective tensor product `CompletedFactorTensor m n r F`. -/
noncomputable def algToCompleted (m n r : ℕ) (F : Type*) :
    AlgebraicFactorTensor m n r F →L[ℂ] CompletedFactorTensor m n r F :=
  (UniformSpace.Completion.toComplL (S := ℂ)).comp
    (ProjectiveTensor.map (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ (F → ℂ)))

/-- Canonical continuous linear map from the algebraic 4-fold projective tensor product
`AlgebraicFactorTensor m n r F` into `ElementarySchwartz m n r F`, sending
`((f₁ ⊗ f₂) ⊗ a) ⊗ c` to `tensorPure f₁ f₂ a c`. -/
noncomputable def algebraicTensorCLM (m n r : ℕ) (F : Type*) [Fintype F] :
    AlgebraicFactorTensor m n r F →L[ℂ] ElementarySchwartz m n r F :=
  (tensorEquiv m n r F).toContinuousLinearMap.comp (algToCompleted m n r F)

private theorem algToCompleted_tmul {m n r : ℕ} {F : Type*}
    (u : ProjectiveTensor ℂ
      (ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r))
    (c : F → ℂ) :
    algToCompleted m n r F (ProjectiveTensor.tmul ℂ _ (F → ℂ) u c) =
      CompletedProjectiveTensor.tmul ℂ _ (F → ℂ) (algToCompleted2 m n r u) c := by
  have hmap : ProjectiveTensor.map (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ (F → ℂ))
      (ProjectiveTensor.tmul ℂ _ (F → ℂ) u c) =
      ProjectiveTensor.tmul ℂ _ (F → ℂ) (algToCompleted2 m n r u) c := by
    simpa only [ContinuousLinearMap.id_apply] using
      ProjectiveTensor.map_tmul (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ (F → ℂ)) u c
  change (UniformSpace.Completion.toComplL (S := ℂ))
    (ProjectiveTensor.map (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ (F → ℂ))
      (ProjectiveTensor.tmul ℂ _ (F → ℂ) u c)) = _
  rw [hmap]
  rfl

private theorem algToCompleted2_tmul {m n r : ℕ}
    (u : ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
    (a : RapidSeq r) :
    algToCompleted2 m n r (ProjectiveTensor.tmul ℂ _ (RapidSeq r) u a) =
      CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r) (algToCompleted1 m n u) a := by
  have hmap : ProjectiveTensor.map (algToCompleted1 m n) (ContinuousLinearMap.id ℂ (RapidSeq r))
      (ProjectiveTensor.tmul ℂ _ (RapidSeq r) u a) =
      ProjectiveTensor.tmul ℂ _ (RapidSeq r) (algToCompleted1 m n u) a := by
    simpa only [ContinuousLinearMap.id_apply] using
      ProjectiveTensor.map_tmul (algToCompleted1 m n) (ContinuousLinearMap.id ℂ (RapidSeq r)) u a
  change (UniformSpace.Completion.toComplL (S := ℂ))
    (ProjectiveTensor.map (algToCompleted1 m n) (ContinuousLinearMap.id ℂ (RapidSeq r))
      (ProjectiveTensor.tmul ℂ _ (RapidSeq r) u a)) = _
  rw [hmap]
  rfl

/-- Evaluation of `ElementarySchwartz.algebraicTensorCLM` on a pure algebraic 4-fold tensor. -/
@[grind =]
theorem algebraicTensorCLM_tmul {m n r : ℕ} {F : Type*} [Fintype F]
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : UnitAddTorus.SmoothMap n)
    (a : RapidSeq r) (c : F → ℂ) :
    algebraicTensorCLM m n r F
      (ProjectiveTensor.tmul ℂ _ (F → ℂ)
        (ProjectiveTensor.tmul ℂ _ (RapidSeq r)
          (ProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c) =
      tensorPure f₁ f₂ a c := by
  have h1 : algToCompleted1 m n (ProjectiveTensor.tmul ℂ _ _ f₁ f₂) =
      CompletedProjectiveTensor.tmul ℂ _ _ f₁ f₂ := rfl
  have h2 : algToCompleted2 m n r
      (ProjectiveTensor.tmul ℂ _ (RapidSeq r)
        (ProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) =
      CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
        (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a :=
    (algToCompleted2_tmul _ a).trans (by rw [h1])
  have h3 : algToCompleted m n r F
      (ProjectiveTensor.tmul ℂ _ (F → ℂ)
        (ProjectiveTensor.tmul ℂ _ (RapidSeq r)
          (ProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c) =
      CompletedProjectiveTensor.tmul ℂ _ (F → ℂ)
        (CompletedProjectiveTensor.tmul ℂ _ (RapidSeq r)
          (CompletedProjectiveTensor.tmul ℂ _ (UnitAddTorus.SmoothMap n) f₁ f₂) a) c :=
    (algToCompleted_tmul _ c).trans (by rw [h2])
  exact (congrArg (tensorEquiv m n r F) h3).trans (tensorEquiv_tmul f₁ f₂ a c)

private noncomputable def completedAlg2CLE (m n r : ℕ) :
    UniformSpace.Completion
        (ProjectiveTensor ℂ
          (ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
          (RapidSeq r)) ≃L[ℂ]
      CompletedProjectiveTensor ℂ
        (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
        (RapidSeq r) := by
  let E₁ := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  let E₂ := UnitAddTorus.SmoothMap n
  let E₃ := RapidSeq r
  let _ : IsNuclearSpace ℂ E₁ := SchwartzMap.isNuclearSpace m
  have : IsNuclearSpace ℂ (ProjectiveTensor ℂ E₁ E₂) :=
    IsNuclearSpace.projectiveTensor (𝕜 := ℂ) (E := E₁) (F := E₂)
  have : T2Space (ProjectiveTensor ℂ E₁ E₂) := ProjectiveTensor.t2Space
  have h12_u : IsUniformEmbedding (algToCompleted2 m n r) :=
    ProjectiveTensor.isUniformEmbedding_toCompleted_left
      (𝕜 := ℂ) (E := ProjectiveTensor ℂ E₁ E₂) (F := E₃)
  have h12_d : DenseRange (algToCompleted2 m n r) :=
    ProjectiveTensor.denseRange_toCompleted_left
      (𝕜 := ℂ) (E := ProjectiveTensor ℂ E₁ E₂) (F := E₃)
  let ext2 := (algToCompleted2 m n r).fromCompletion
  have hext2_eq : (ext2 : UniformSpace.Completion _ → _) =
      UniformSpace.Completion.extension (algToCompleted2 m n r) := by
    refine (UniformSpace.Completion.extension_unique
      (uniformContinuous_of_continuousAt_zero (algToCompleted2 m n r).toAddMonoidHom
        (algToCompleted2 m n r).continuous.continuousAt)
      (uniformContinuous_of_continuousAt_zero ext2.toAddMonoidHom ext2.continuous.continuousAt)
      fun a ↦ ?_).symm
    exact (ContinuousLinearMap.fromCompletion_apply_coe (algToCompleted2 m n r) a).symm
  have hext2_ui : IsUniformInducing ext2 := by
    rw [hext2_eq]
    exact UniformSpace.Completion.isUniformInducing_extension h12_u.isUniformInducing
  have hext2_u : IsUniformEmbedding ext2 := ⟨hext2_ui, hext2_ui.isInducing.injective⟩
  have hext2_d : DenseRange ext2 := by
    have hcomp : (ext2 : _ → _) ∘
        (UniformSpace.Completion.toComplL (S := ℂ) (α := ProjectiveTensor ℂ
          (ProjectiveTensor ℂ E₁ E₂) E₃)) = algToCompleted2 m n r := by
      funext a
      exact ContinuousLinearMap.fromCompletion_apply_coe (algToCompleted2 m n r) a
    rw [← hcomp] at h12_d
    exact h12_d.of_comp
  have hext2_surj : Function.Surjective ext2 := by
    have hclosed : IsClosed (Set.range ext2) := hext2_u.isComplete_range.isClosed
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hext2_d.closure_eq]
  let hHomeo := hext2_u.isEmbedding.toHomeomorphOfSurjective hext2_surj
  let linE := LinearEquiv.ofBijective ext2.toLinearMap ⟨hext2_u.injective, hext2_surj⟩
  exact
    { toLinearEquiv := linE
      continuous_toFun := ext2.continuous
      continuous_invFun := by
        have hinv : (linE.symm : _ → _) = (hHomeo.symm : _ → _) := by
          funext y
          apply hext2_u.injective
          have h1 : linE (linE.symm y) = y := linE.apply_symm_apply y
          have h2 : hHomeo (hHomeo.symm y) = y := hHomeo.apply_symm_apply y
          exact h1.trans h2.symm
        change Continuous (linE.symm : _ → _)
        rw [hinv]
        exact hHomeo.continuous_invFun }

private theorem completedAlg2CLE_coe (m n r : ℕ)
    (u : ProjectiveTensor ℂ
      (ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
      (RapidSeq r)) :
    completedAlg2CLE m n r (UniformSpace.Completion.toComplL (S := ℂ) u) =
      algToCompleted2 m n r u :=
  ContinuousLinearMap.fromCompletion_apply_coe (algToCompleted2 m n r) u

private theorem isUniformEmbedding_algToCompleted (m n r : ℕ) (F : Type*) :
    IsUniformEmbedding (algToCompleted m n r F) := by
  let E₁ := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  let E₂ := UnitAddTorus.SmoothMap n
  let E₃ := RapidSeq r
  let E₄ := F → ℂ
  let _ : IsNuclearSpace ℂ E₁ := SchwartzMap.isNuclearSpace m
  have : IsNuclearSpace ℂ (ProjectiveTensor ℂ E₁ E₂) :=
    IsNuclearSpace.projectiveTensor (𝕜 := ℂ) (E := E₁) (F := E₂)
  have : IsNuclearSpace ℂ (ProjectiveTensor ℂ (ProjectiveTensor ℂ E₁ E₂) E₃) :=
    IsNuclearSpace.projectiveTensor (𝕜 := ℂ) (E := ProjectiveTensor ℂ E₁ E₂) (F := E₃)
  have : T2Space (ProjectiveTensor ℂ E₁ E₂) := ProjectiveTensor.t2Space
  have : T2Space (ProjectiveTensor ℂ (ProjectiveTensor ℂ E₁ E₂) E₃) := ProjectiveTensor.t2Space
  let ι2 := UniformSpace.Completion.toComplL (S := ℂ)
    (α := ProjectiveTensor ℂ (ProjectiveTensor ℂ E₁ E₂) E₃)
  let Φ : AlgebraicFactorTensor m n r F →L[ℂ]
      CompletedProjectiveTensor ℂ
        (UniformSpace.Completion (ProjectiveTensor ℂ (ProjectiveTensor ℂ E₁ E₂) E₃)) E₄ :=
    (UniformSpace.Completion.toComplL (S := ℂ)).comp
      (ProjectiveTensor.map ι2 (ContinuousLinearMap.id ℂ E₄))
  have hmap_u : IsUniformEmbedding Φ :=
    ProjectiveTensor.isUniformEmbedding_toCompleted_left
      (𝕜 := ℂ) (E := ProjectiveTensor ℂ (ProjectiveTensor ℂ E₁ E₂) E₃) (F := E₄)
  let cE := CompletedProjectiveTensor.congrCLE (completedAlg2CLE m n r)
    (ContinuousLinearEquiv.refl ℂ E₄)
  have hcE_u : IsUniformEmbedding cE :=
    UniformEquiv.isUniformEmbedding
      { toEquiv := cE.toEquiv
        uniformContinuous_toFun :=
          uniformContinuous_of_continuousAt_zero cE.toAddMonoidHom cE.continuous.continuousAt
        uniformContinuous_invFun :=
          uniformContinuous_of_continuousAt_zero cE.symm.toAddMonoidHom
            cE.symm.continuous.continuousAt }
  have hclm : algToCompleted m n r F = cE.toContinuousLinearMap.comp Φ := by
    refine ProjectiveTensor.continuousLinearMap_ext fun u c ↦ ?_
    have hΦ : Φ (ProjectiveTensor.tmul ℂ _ E₄ u c) =
        CompletedProjectiveTensor.tmul ℂ _ E₄ (ι2 u) c := by
      have hmap2 : ProjectiveTensor.map ι2 (ContinuousLinearMap.id ℂ E₄)
          (ProjectiveTensor.tmul ℂ _ E₄ u c) =
          ProjectiveTensor.tmul ℂ _ E₄ (ι2 u) c := by
        simpa only [ContinuousLinearMap.id_apply] using
          ProjectiveTensor.map_tmul ι2 (ContinuousLinearMap.id ℂ E₄) u c
      exact congrArg (UniformSpace.Completion.toComplL (S := ℂ)) hmap2
    have hR : cE (Φ (ProjectiveTensor.tmul ℂ _ E₄ u c)) =
        CompletedProjectiveTensor.tmul ℂ _ E₄ (algToCompleted2 m n r u) c := by
      calc cE (Φ (ProjectiveTensor.tmul ℂ _ E₄ u c))
          = cE (CompletedProjectiveTensor.tmul ℂ _ E₄ (ι2 u) c) := congrArg cE hΦ
        _ = CompletedProjectiveTensor.tmul ℂ _ E₄ (completedAlg2CLE m n r (ι2 u)) c := by
              simpa only [ContinuousLinearEquiv.refl_apply] using
                CompletedProjectiveTensor.congrCLE_tmul (completedAlg2CLE m n r)
                  (ContinuousLinearEquiv.refl ℂ E₄) (ι2 u) c
        _ = CompletedProjectiveTensor.tmul ℂ _ E₄ (algToCompleted2 m n r u) c := by
              rw [completedAlg2CLE_coe]
    exact (algToCompleted_tmul u c).trans hR.symm
  have hcomp_eq : (algToCompleted m n r F : AlgebraicFactorTensor m n r F → _) = cE ∘ Φ :=
    congrArg DFunLike.coe hclm
  rw [hcomp_eq]
  exact hcE_u.comp hmap_u

private theorem denseRange_algToCompleted (m n r : ℕ) (F : Type*) :
    DenseRange (algToCompleted m n r F) := by
  let E₁ := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  let E₂ := UnitAddTorus.SmoothMap n
  let E₃ := RapidSeq r
  let E₄ := F → ℂ
  have h12_d : DenseRange (algToCompleted2 m n r) :=
    ProjectiveTensor.denseRange_toCompleted_left
      (𝕜 := ℂ) (E := ProjectiveTensor ℂ E₁ E₂) (F := E₃)
  have hmap_d : DenseRange
      (ProjectiveTensor.map (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ E₄)) := by
    let T := ProjectiveTensor.map (algToCompleted2 m n r) (ContinuousLinearMap.id ℂ E₄)
    let S : Submodule ℂ (ProjectiveTensor ℂ
        (CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃) E₄) :=
      (LinearMap.range T.toLinearMap).topologicalClosure
    have hpure : ∀ (u : CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃)
        (c : E₄), ProjectiveTensor.tmul ℂ _ E₄ u c ∈ S := fun u c ↦ by
      let g : CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃ →
          ProjectiveTensor ℂ
            (CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃) E₄ :=
        fun w ↦ ProjectiveTensor.tmul ℂ _ E₄ w c
      have hg_cont : Continuous g := ProjectiveTensor.continuous_tmul_left c
      have hpre : Set.range (algToCompleted2 m n r) ⊆ g ⁻¹' (S : Set _) := by
        rintro _ ⟨v, rfl⟩
        exact Submodule.le_topologicalClosure _
          ⟨ProjectiveTensor.tmul ℂ _ E₄ v c, by simp [T, g]⟩
      have hcl : g ⁻¹' (S : Set _) = Set.univ := by
        rw [← Set.univ_subset_iff, ← h12_d.closure_eq]
        exact closure_minimal hpre ((Submodule.isClosed_topologicalClosure _).preimage hg_cont)
      have hu : u ∈ g ⁻¹' (S : Set _) := by rw [hcl]; trivial
      exact hu
    have hmem_all : ∀ z : CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃
        ⊗[ℂ] E₄, ProjectiveTensor.mk z ∈ S := fun z ↦ by
      induction z with
      | tmul u c => exact hpure u c
      | add a b ha hb => exact S.add_mem ha hb
    have hS : S = ⊤ := eq_top_iff.2 fun x _ ↦ hmem_all x.toTensorProduct
    rw [DenseRange, dense_iff_closure_eq]
    have hcoe : (S : Set (ProjectiveTensor ℂ
        (CompletedProjectiveTensor ℂ (CompletedProjectiveTensor ℂ E₁ E₂) E₃) E₄)) = Set.univ := by
      rw [hS]; rfl
    exact hcoe
  exact (UniformSpace.Completion.denseRange_coe).comp hmap_d
    (UniformSpace.Completion.continuous_coe _)

/-- **Uniform embedding of the algebraic 4-fold tensor product**:
the canonical map `ElementarySchwartz.algebraicTensorCLM` from `AlgebraicFactorTensor m n r F` into
`ElementarySchwartz m n r F` is a uniform embedding. -/
theorem isUniformEmbedding_algebraicTensorCLM (m n r : ℕ) (F : Type*) [Fintype F] :
    IsUniformEmbedding (algebraicTensorCLM m n r F) := by
  let e := tensorEquiv m n r F
  have he_u : IsUniformEmbedding e :=
    UniformEquiv.isUniformEmbedding
      { toEquiv := e.toEquiv
        uniformContinuous_toFun :=
          uniformContinuous_of_continuousAt_zero e.toAddMonoidHom e.continuous.continuousAt
        uniformContinuous_invFun :=
          uniformContinuous_of_continuousAt_zero e.symm.toAddMonoidHom
            e.symm.continuous.continuousAt }
  exact he_u.comp (isUniformEmbedding_algToCompleted m n r F)

/-- **Injectivity of the algebraic 4-fold tensor product map**. -/
theorem injective_algebraicTensorCLM (m n r : ℕ) (F : Type*) [Fintype F] :
    Function.Injective (algebraicTensorCLM m n r F) :=
  (isUniformEmbedding_algebraicTensorCLM m n r F).injective

/-- **Dense range of the algebraic 4-fold tensor product map**:
finite linear combinations of pure tensors `tensorPure f₁ f₂ a c` are dense in
`ElementarySchwartz m n r F`. -/
theorem denseRange_algebraicTensorCLM (m n r : ℕ) (F : Type*) [Fintype F] :
    DenseRange (algebraicTensorCLM m n r F) :=
  (tensorEquiv m n r F).surjective.denseRange.comp (denseRange_algToCompleted m n r F)
    (tensorEquiv m n r F).continuous

/-- **Topological embedding of the algebraic 4-fold tensor product**:
`ElementarySchwartz.algebraicTensorCLM` is a topological embedding (`IsEmbedding`). -/
theorem isEmbedding_algebraicTensorCLM (m n r : ℕ) (F : Type*) [Fintype F] :
    Topology.IsEmbedding (algebraicTensorCLM m n r F) :=
  (isUniformEmbedding_algebraicTensorCLM m n r F).isEmbedding

end TensorDecomposition

/-! ### Part 4: Nuclearity, Montel, reflexivity, and barrelledness of `𝓢(G)` and `𝓢(G)'_β` -/

section NuclearMontelDuality

/-- `ElementarySchwartz m n r F` is nuclear, deduced from the completed projective tensor
decomposition `ElementarySchwartz.tensorEquiv` and nuclearity of each factor
`𝓢(ℝ^m, ℂ)`, `C^∞(𝕋^n, ℂ)`, `s(ℤ^r)`, and `F → ℂ`. -/
instance instIsNuclearSpace {m n r : ℕ} {F : Type*} [Fintype F] :
    IsNuclearSpace ℂ (ElementarySchwartz m n r F) := by
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  have : IsNuclearSpace ℂ
      (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n)) :=
    IsNuclearSpace.completedProjectiveTensor
  have : IsNuclearSpace ℂ
      (CompletedProjectiveTensor ℂ
        (CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) (UnitAddTorus.SmoothMap n))
        (RapidSeq r)) :=
    IsNuclearSpace.completedProjectiveTensor
  have : IsNuclearSpace ℂ (F → ℂ) := IsNuclearSpace.of_finiteDimensional
  have : IsNuclearSpace ℂ (CompletedFactorTensor m n r F) :=
    IsNuclearSpace.completedProjectiveTensor
  exact IsNuclearSpace.of_continuousLinearEquiv (tensorEquiv m n r F).symm

/-- `ElementarySchwartz m n r F` is a Montel space (every closed von Neumann bounded subset is
compact). -/
instance instMontelSpace {m n r : ℕ} {F : Type*} [Fintype F] :
    MontelSpace ℂ (ElementarySchwartz m n r F) :=
  IsNuclearSpace.montelSpace_of_frechet

/-- `ElementarySchwartz m n r F` is a barrelled locally convex space. -/
instance instBarrelledSpace {m n r : ℕ} {F : Type*} [Fintype F] :
    BarrelledSpace ℂ (ElementarySchwartz m n r F) :=
  IsFrechetSpace.barrelledSpace

/-- `ElementarySchwartz m n r F` is reflexive: canonical evaluation is a topological linear
isomorphism
`ElementarySchwartz m n r F ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ElementarySchwartz m n r F))`. -/
noncomputable def canonicalEvalCLE (m n r : ℕ) (F : Type*) [Fintype F] :
    ElementarySchwartz m n r F ≃L[ℂ]
      StrongDual ℂ (StrongDual ℂ (ElementarySchwartz m n r F)) :=
  StrongDual.canonicalEvalCLE

/-- The strong dual `StrongDual ℂ (ElementarySchwartz m n r F)` is complete. -/
theorem strongDual_completeSpace (m n r : ℕ) (F : Type*) [Fintype F] :
    CompleteSpace (StrongDual ℂ (ElementarySchwartz m n r F)) :=
  StrongDual.completeSpace_of_frechet

/-- The strong dual `StrongDual ℂ (ElementarySchwartz m n r F)` is nuclear. -/
theorem strongDual_isNuclearSpace (m n r : ℕ) (F : Type*) [Fintype F] :
    IsNuclearSpace ℂ (StrongDual ℂ (ElementarySchwartz m n r F)) :=
  StrongDual.isNuclearSpace_of_frechet_nuclear

/-- The strong dual `StrongDual ℂ (ElementarySchwartz m n r F)` is a Montel space. -/
theorem strongDual_montelSpace (m n r : ℕ) (F : Type*) [Fintype F] :
    MontelSpace ℂ (StrongDual ℂ (ElementarySchwartz m n r F)) :=
  StrongDual.montelSpace_of_frechet_montel

/-- The strong dual `StrongDual ℂ (ElementarySchwartz m n r F)` is a barrelled space. -/
theorem strongDual_barrelledSpace (m n r : ℕ) (F : Type*) [Fintype F] :
    BarrelledSpace ℂ (StrongDual ℂ (ElementarySchwartz m n r F)) :=
  StrongDual.barrelledSpace_of_frechet_montel

/-- The strong dual `StrongDual ℂ (ElementarySchwartz m n r F)` is reflexive: the canonical
evaluation map into its strong bidual is a topological linear isomorphism. -/
noncomputable def strongDualReflexiveCLE (m n r : ℕ) (F : Type*) [Fintype F] :
    StrongDual ℂ (ElementarySchwartz m n r F) ≃L[ℂ]
      StrongDual ℂ (StrongDual ℂ (StrongDual ℂ (ElementarySchwartz m n r F))) := by
  let E := ElementarySchwartz m n r F
  let J := StrongDual.canonicalEvalCLE (𝕜 := ℂ) (E := E)
  let evalAt (φ : StrongDual ℂ E) : StrongDual ℂ (StrongDual ℂ E) →ₗ[ℂ] ℂ :=
    { toFun := fun Φ ↦ Φ φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : StrongDual ℂ E →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ (StrongDual ℂ E)) :=
    { toFun := fun φ ↦
        { toLinearMap := evalAt φ
          cont := by
            refine WithSeminorms.continuous_of_isBounded
              (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := StrongDual ℂ E))
              (norm_withSeminorms ℂ ℂ) (evalAt φ) fun _ ↦ ?_
            have hφ : IsVonNBounded ℂ ({φ} : Set (StrongDual ℂ E)) := isVonNBounded_singleton φ
            refine ⟨{⟨{φ}, hφ⟩}, 1, fun Φ ↦ ?_⟩
            rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, coe_normSeminorm]
            exact StrongDual.norm_apply_le_boundedSeminorm hφ Φ (mem_singleton φ) }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun Φ ↦ by
        change Φ (_ + _) = Φ _ + Φ _; exact map_add Φ _ _
      map_smul' := fun c φ ↦ ContinuousLinearMap.ext fun Φ ↦ by
        change Φ (c • φ) = c • Φ φ; exact map_smul Φ c φ }
  let bwd : StrongDual ℂ (StrongDual ℂ (StrongDual ℂ E)) →ₗ[ℂ] StrongDual ℂ E :=
    { toFun := fun Ψ ↦ Ψ.comp J.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  have hfwd : Continuous fwd := by
    refine WithSeminorms.continuous_of_isBounded
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := E))
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := StrongDual ℂ (StrongDual ℂ E)))
      fwd fun ⟨B, hB⟩ ↦ ?_
    have hB' : IsVonNBounded ℂ (J.symm '' B) := hB.image J.symm.toContinuousLinearMap
    refine ⟨{⟨J.symm '' B, hB'⟩}, 1, fun φ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, StrongDual.boundedSeminorm_le_iff]
    refine ⟨apply_nonneg _ _, fun Φ hΦ ↦ ?_⟩
    have heq : Φ φ = φ (J.symm Φ) := by
      have h1 : J (J.symm Φ) = Φ := J.apply_symm_apply Φ
      have h2 := DFunLike.congr_fun h1 φ
      rw [StrongDual.canonicalEvalCLE_apply] at h2
      exact h2.symm
    change ‖Φ φ‖ ≤ _
    rw [heq]
    exact StrongDual.norm_apply_le_boundedSeminorm hB' φ (mem_image_of_mem _ hΦ)
  have hbwd : Continuous bwd := by
    refine WithSeminorms.continuous_of_isBounded
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := StrongDual ℂ (StrongDual ℂ E)))
      (StrongDual.withSeminorms_bounded (𝕜 := ℂ) (E := E))
      bwd fun ⟨B, hB⟩ ↦ ?_
    have hB' : IsVonNBounded ℂ (J '' B) := hB.image J.toContinuousLinearMap
    refine ⟨{⟨J '' B, hB'⟩}, 1, fun Ψ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, StrongDual.boundedSeminorm_le_iff]
    exact ⟨apply_nonneg _ _, fun x hx ↦
      StrongDual.norm_apply_le_boundedSeminorm hB' Ψ (mem_image_of_mem _ hx)⟩
  exact ContinuousLinearEquiv.equivOfInverse ⟨fwd, hfwd⟩ ⟨bwd, hbwd⟩
    (fun φ ↦ ContinuousLinearMap.ext fun x ↦ by
      change J x φ = φ x; exact StrongDual.canonicalEvalCLE_apply x φ)
    (fun Ψ ↦ ContinuousLinearMap.ext fun Φ ↦ by
      change Φ (Ψ.comp J.toContinuousLinearMap) = Ψ Φ
      have h1 : J (J.symm Φ) = Φ := J.apply_symm_apply Φ
      have h2 := DFunLike.congr_fun h1 (Ψ.comp J.toContinuousLinearMap)
      rw [StrongDual.canonicalEvalCLE_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, h1] at h2
      exact h2.symm)

end NuclearMontelDuality

/-! ### Part 5: Concrete intended-domain non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness on the genuine non-degenerate elementary LCA Lie group
`ℝ¹ × 𝕋¹ × ℤ¹ × ZMod 2`: the pure tensor of the `0`-th Hermite function on `ℝ¹`, the constant
character `1` on `𝕋¹`, the delta sequence at `0 ∈ ℤ¹`, and the constant `1` on `ZMod 2` is a
nonzero element of `ElementarySchwartz 1 1 1 (ZMod 2)` separated from `0` by evaluation at the
identity element. -/
theorem nontrivial_witness :
    ∃ (f : ElementarySchwartz 1 1 1 (ZMod 2))
      (T : StrongDual ℂ (ElementarySchwartz 1 1 1 (ZMod 2))),
      f ≠ 0 ∧ T f ≠ 0 := by
  let f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.hermitePiSchwartz 1 0
  let f₂ : UnitAddTorus.SmoothMap 1 := UnitAddTorus.SmoothMap.mFourierSmooth 0
  let a : RapidSeq 1 := RapidSeqValued.singleCLM (0 : Fin 1 → ℤ) (1 : ℂ)
  let c : ZMod 2 → ℂ := fun _ ↦ 1
  let f : ElementarySchwartz 1 1 1 (ZMod 2) := tensorPure f₁ f₂ a c
  have hf_val : f (0, 0, 0, 0) ≠ 0 := by
    rw [show f (0, 0, 0, 0) = f₁ 0 * f₂ 0 * a 0 * c 0 from tensorPure_apply f₁ f₂ a c 0 0 0 0]
    have h1 : f₁ 0 ≠ 0 := by
      have h0 : f₁ 0 = ((TauCeti.hermiteFunction 0 0 : ℝ) : ℂ) := by
        simp [f₁, SchwartzMap.hermitePiSchwartz_apply]
      rw [h0, ne_eq, Complex.ofReal_eq_zero]
      intro h
      rw [TauCeti.hermiteFunction_zero] at h
      have hpos : (0 : ℝ) < Real.exp (-(0 ^ 2 / 2)) / √√Real.pi := by positivity
      linarith
    have h2 : f₂ 0 = 1 := by simp [f₂, UnitAddTorus.mFourier_zero]
    have h3 : a 0 = 1 := by simp [a]
    have h4 : c 0 = 1 := rfl
    rw [h2, h3, h4, mul_one, mul_one, mul_one]
    exact h1
  let ev0LM : ElementarySchwartz 1 1 1 (ZMod 2) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ g (0, 0, 0, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ev0 : StrongDual ℂ (ElementarySchwartz 1 1 1 (ZMod 2)) :=
    { toLinearMap := ev0LM
      cont := by
        refine WithSeminorms.continuous_of_isBounded ElementarySchwartz.withSeminorms
          (norm_withSeminorms ℂ ℂ) ev0LM fun _ ↦ ⟨{(0, 0, 0)}, 1, fun g ↦ ?_⟩
        rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, coe_normSeminorm]
        change ‖g (0, 0, 0, 0)‖ ≤ seminorm 0 0 0 g
        have h := pow_mul_iteratedFDeriv_le_seminorm 0 0 0 g 0 0 0 (0 : ZMod 2)
        have h0 : ((fun i : Fin 1 ↦ ((0 : Fin 1 → ℝ) i : UnitAddCircle)) :
            UnitAddTorus (Fin 1)) = 0 := by
          ext i; simp
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        simpa only [h0] using h }
  refine ⟨f, ev0, fun h0 ↦ hf_val (by rw [h0]; rfl), hf_val⟩

end NonVacuity

end ElementarySchwartz
