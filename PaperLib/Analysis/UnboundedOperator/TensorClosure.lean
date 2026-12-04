/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.UnboundedOperator.BanachAdjoint
public import PaperLib.Analysis.UnboundedOperator.PiInjectiveTensor

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.UnboundedOperator.Hille

/-!
# Tensor Products and Closures of Partial Linear Maps on Injective Tensor Completions

Constructs binary (`injTensor`, `injTensorLeft`, `injTensorRight`) and finite-family
(`piInjTensor`, `piInjTensorSubset`) completed injective tensor product operators for densely
defined closable partial linear maps over `[RCLike 𝕜]`, proves closability via dual-adjoint point
separation and `peelOff_eq_zero`, establishes compatibility with `partitionAssemble` across
independent universes, proves Bochner integrability under `MemLp`, and gives a sharpness
counterexample on `ℓ²(ℕ, ℝ)`.

## Main definitions

* `PaperLib.LinearPMap.injTensorGraph`, `PaperLib.LinearPMap.injTensor`,
  `PaperLib.LinearPMap.injTensorLeft`, `PaperLib.LinearPMap.injTensorRight`: binary completed
  injective tensor operators.
* `PaperLib.LinearPMap.piInjTensorGraph`, `PaperLib.LinearPMap.piInjTensor`,
  `PaperLib.LinearPMap.piInjTensorSubset`: finite-family and subset-indexed tensor operators.
* `PaperLib.LinearPMap.finSuppSeqSubmodule`, `PaperLib.LinearPMap.finSuppSumOp`: finitely
  supported sequence operator on `ℓ²(ℕ, ℝ)`.

## Main results

* `PaperLib.LinearPMap.IsClosable.injTensor_isClosable`,
  `PaperLib.LinearPMap.injTensorLeft_isClosable`, `PaperLib.LinearPMap.injTensorRight_isClosable`,
  `PaperLib.LinearPMap.injTensorLeft_closure_injTensorRight_closure_tmulL`: closability,
  density, dual pairing, and closure commutativity for binary tensor operators.
* `PaperLib.LinearPMap.piInjTensor_isClosable`,
  `PaperLib.LinearPMap.piInjTensorSubset_isClosable`,
  `PaperLib.LinearPMap.partitionAssemble_mem_piInjTensor_closure_domain`,
  `PaperLib.LinearPMap.piInjTensor_closure_partitionAssemble`: closability, density, and
  `partitionAssemble` compatibility for finite-family tensor operators.
* `PaperLib.LinearPMap.integrable_tmulL_of_memLp`,
  `PaperLib.LinearPMap.integrable_tprodL_of_memLp`: Bochner integrability under `MemLp`.
* `PaperLib.LinearPMap.not_isClosable_finSuppSumOp_injTensorLeft`,
  `PaperLib.LinearPMap.not_forall_dense_injTensorLeft_isClosable_without_isClosable`: sharpness
  counterexample on `ℓ²(ℕ, ℝ)`.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983.
-/

public section

noncomputable section

open scoped TensorProduct ENNReal
open UniformSpace MeasureTheory TauCeti PaperLib.PiTensorProduct

namespace PaperLib.LinearPMap

/-! ## Binary completed injective tensor operators -/

section BinaryDef

open PaperLib.CompletedInjectiveTensor

variable {𝕜 E₁ F₁ E₂ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
/-- Algebraic graph submodule for `A ⊗_ε B`, spanned by `(tmulL x y, tmulL (A x) (B y))`. -/
def injTensorGraph (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂) :
    Submodule 𝕜 (CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂) :=
  Submodule.span 𝕜 {p | ∃ (x : A.domain) (y : B.domain),
    p = (tmulL (x : E₁) (y : E₂), tmulL (A x) (B y))}
/-- Definitional unfolding of `PaperLib.LinearPMap.injTensorGraph`. -/
theorem injTensorGraph_def (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂) :
    injTensorGraph A B = Submodule.span 𝕜 {p | ∃ (x : A.domain) (y : B.domain),
      p = (tmulL (x : E₁) (y : E₂), tmulL (A x) (B y))} := by rfl
/-- Completed injective tensor product `A ⊗_ε B` of `A : E₁ →ₗ.[𝕜] F₁` and `B : E₂ →ₗ.[𝕜] F₂`. -/
def injTensor (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂) :
    CompletedInjectiveTensor 𝕜 E₁ E₂ →ₗ.[𝕜] CompletedInjectiveTensor 𝕜 F₁ F₂ :=
  (injTensorGraph A B).toLinearPMap
/-- Definitional unfolding of `PaperLib.LinearPMap.injTensor`. -/
theorem injTensor_def (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂) :
    injTensor A B = (injTensorGraph A B).toLinearPMap := by rfl

end BinaryDef

section BinaryLeftRightDef

variable {𝕜 : Type*} [RCLike 𝕜]
/-- Left completed injective tensor product `A ⊗_ε I_{E₂}`. -/
def injTensorLeft {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] (A : E₁ →ₗ.[𝕜] F₁) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] :
    CompletedInjectiveTensor 𝕜 E₁ E₂ →ₗ.[𝕜] CompletedInjectiveTensor 𝕜 F₁ E₂ :=
  injTensor A (LinearMap.id.toPMap ⊤)
/-- Definitional unfolding of `PaperLib.LinearPMap.injTensorLeft`. -/
theorem injTensorLeft_def {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] (A : E₁ →ₗ.[𝕜] F₁) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] :
    injTensorLeft A E₂ = injTensor A (LinearMap.id.toPMap ⊤) := by rfl
/-- Right completed injective tensor product `I_{E₁} ⊗_ε B`. -/
def injTensorRight (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {E₂ F₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] (B : E₂ →ₗ.[𝕜] F₂) :
    CompletedInjectiveTensor 𝕜 E₁ E₂ →ₗ.[𝕜] CompletedInjectiveTensor 𝕜 E₁ F₂ :=
  injTensor (LinearMap.id.toPMap ⊤) B
/-- Definitional unfolding of `PaperLib.LinearPMap.injTensorRight`. -/
theorem injTensorRight_def (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {E₂ F₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] (B : E₂ →ₗ.[𝕜] F₂) :
    injTensorRight E₁ B = injTensor (LinearMap.id.toPMap ⊤) B := by rfl

end BinaryLeftRightDef

section BinaryGraph

open PaperLib.CompletedInjectiveTensor

variable {𝕜 E₁ F₁ E₂ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

private lemma injTensorGraph_fst_eq_zero_snd (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂)
    {p : CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂}
    (hp : p ∈ injTensorGraph A B) (hp1 : p.1 = 0) : p.2 = 0 := by
  obtain ⟨fA, hfA⟩ := A.toFun.exists_extend; obtain ⟨fB, hfB⟩ := B.toFun.exists_extend
  let M : E₁ ⊗[𝕜] E₂ →ₗ[𝕜] F₁ ⊗[𝕜] F₂ := _root_.TensorProduct.map fA fB
  let P : Set (CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂) :=
    {q | ∃ u : E₁ ⊗[𝕜] E₂, q =
      (((⟨u⟩ : InjectiveTensor 𝕜 E₁ E₂) : CompletedInjectiveTensor 𝕜 E₁ E₂),
        ((⟨M u⟩ : InjectiveTensor 𝕜 F₁ F₂) : CompletedInjectiveTensor 𝕜 F₁ F₂))}
  have hP : injTensorGraph A B ≤ Submodule.span 𝕜 P := by
    rw [injTensorGraph_def]; refine Submodule.span_mono ?_; rintro _ ⟨x, y, rfl⟩
    have hxA : fA (x : E₁) = A x := LinearMap.congr_fun hfA x
    have hyB : fB (y : E₂) = B y := LinearMap.congr_fun hfB y
    have hM : M ((x : E₁) ⊗ₜ (y : E₂)) = (A x) ⊗ₜ (B y) := by
      dsimp only [M]; rw [_root_.TensorProduct.map_tmul, hxA, hyB]
    exact ⟨(x : E₁) ⊗ₜ (y : E₂),
      Prod.ext (tmulL_apply (x : E₁) (y : E₂)) (by rw [hM]; exact tmulL_apply (A x) (B y))⟩
  have hsub : (injTensorGraph A B : Set _) ⊆ P := fun q hq ↦
    Submodule.span_induction (p := fun q _ ↦ q ∈ P) (fun _ h ↦ h)
      ⟨0, Prod.ext (by simp [InjectiveTensor.mk_zero]) (by simp [InjectiveTensor.mk_zero])⟩
      (by rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, Prod.ext (by simp [InjectiveTensor.mk_add, Completion.coe_add])
            (by simp [InjectiveTensor.mk_add, Completion.coe_add])⟩)
      (by rintro c _ _ ⟨u, rfl⟩
          exact ⟨c • u, Prod.ext (by simp [InjectiveTensor.mk_smul, Completion.coe_smul])
            (by simp [InjectiveTensor.mk_smul, Completion.coe_smul])⟩) (hP hq)
  obtain ⟨u, hpu⟩ := hsub hp
  have hu0 : u = 0 := (congrArg InjectiveTensor.toTensorProduct (Completion.coe_inj.mp
    ((congrArg Prod.fst hpu).symm.trans (hp1.trans Completion.coe_zero.symm)))).trans
    InjectiveTensor.toTensorProduct_zero
  rw [congrArg Prod.snd hpu, hu0, LinearMap.map_zero]
  exact (congrArg (fun z : InjectiveTensor 𝕜 F₁ F₂ ↦ (z : CompletedInjectiveTensor 𝕜 F₁ F₂))
    InjectiveTensor.mk_zero).trans Completion.coe_zero
/-- The graph of `injTensor A B` equals `injTensorGraph A B`. -/
@[simp]
theorem injTensor_graph (A : E₁ →ₗ.[𝕜] F₁) (B : E₂ →ₗ.[𝕜] F₂) :
    (injTensor A B).graph = injTensorGraph A B :=
  injTensor_def A B ▸ Submodule.toLinearPMap_graph_eq (injTensorGraph A B)
    fun _ hp hp1 ↦ injTensorGraph_fst_eq_zero_snd A B hp hp1

private noncomputable def dualEvalBinaryPairCLM
    {A : E₁ →ₗ.[𝕜] F₁} {B : E₂ →ₗ.[𝕜] F₂}
    (hA : Dense (A.domain : Set E₁)) (hB : Dense (B.domain : Set E₂))
    (ψ₁ : (dualAdjoint A.closure (hA.mono A.le_closure.1)).domain)
    (ψ₂ : (dualAdjoint B.closure (hB.mono B.le_closure.1)).domain) :
    (CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂) →L[𝕜] 𝕜 :=
  (dualEvalL (dualAdjoint A.closure (hA.mono A.le_closure.1) ψ₁)
      (dualAdjoint B.closure (hB.mono B.le_closure.1) ψ₂)).comp (ContinuousLinearMap.fst 𝕜 _ _) -
  (dualEvalL (ψ₁ : StrongDual 𝕜 F₁) (ψ₂ : StrongDual 𝕜 F₂)).comp (ContinuousLinearMap.snd 𝕜 _ _)

private lemma dualEvalBinaryPairCLM_eq_zero_on_closure
    {A : E₁ →ₗ.[𝕜] F₁} {B : E₂ →ₗ.[𝕜] F₂}
    (hA : Dense (A.domain : Set E₁)) (hB : Dense (B.domain : Set E₂))
    (ψ₁ : (dualAdjoint A.closure (hA.mono A.le_closure.1)).domain)
    (ψ₂ : (dualAdjoint B.closure (hB.mono B.le_closure.1)).domain)
    {p : CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂}
    (hp : p ∈ (injTensorGraph A B).topologicalClosure) :
    dualEvalL (ψ₁ : StrongDual 𝕜 F₁) (ψ₂ : StrongDual 𝕜 F₂) p.2 =
      dualEvalL (dualAdjoint A.closure (hA.mono A.le_closure.1) ψ₁)
        (dualAdjoint B.closure (hB.mono B.le_closure.1) ψ₂) p.1 := by
  let Φ := dualEvalBinaryPairCLM hA hB ψ₁ ψ₂
  have hker : injTensorGraph A B ≤ LinearMap.ker Φ.toLinearMap := by
    rw [injTensorGraph_def, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
    have h1 := (dualAdjoint_apply (hA.mono A.le_closure.1) ψ₁ ⟨(x : E₁), A.le_closure.1 x.2⟩).trans
      (congrArg (ψ₁ : StrongDual 𝕜 F₁) (A.le_closure.2 rfl).symm)
    have h2 := (dualAdjoint_apply (hB.mono B.le_closure.1) ψ₂ ⟨(y : E₂), B.le_closure.1 y.2⟩).trans
      (congrArg (ψ₂ : StrongDual 𝕜 F₂) (B.le_closure.2 rfl).symm)
    change Φ (tmulL (x : E₁) (y : E₂), tmulL (A x) (B y)) = 0
    simp [Φ, dualEvalBinaryPairCLM, h1, h2]
  have h0 : Φ p = 0 := Submodule.topologicalClosure_minimal _ hker
    (isClosed_singleton.preimage Φ.continuous) hp
  dsimp only [Φ, dualEvalBinaryPairCLM] at h0
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_eq_zero] at h0
  exact h0.symm
/-- For closable, densely defined `A`, `B` into Banach spaces `F₁`, `F₂`,
`(injTensorGraph A B).topologicalClosure` is single-valued. -/
theorem injTensorGraph_topologicalClosure_fst_eq_zero_snd [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    {p : CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂}
    (hp : p ∈ (injTensorGraph A B).topologicalClosure) (hp1 : p.1 = 0) : p.2 = 0 := by
  refine peelOff_eq_zero
    (LE := ((dualAdjoint A.closure (hA.mono A.le_closure.1)).domain : Set (StrongDual 𝕜 F₁)))
    (LF := ((dualAdjoint B.closure (hB.mono B.le_closure.1)).domain : Set (StrongDual 𝕜 F₂)))
    (IsClosed.dualAdjoint_domain_separatesPoints hAc.closure_isClosed (hA.mono A.le_closure.1))
    (IsClosed.dualAdjoint_domain_separatesPoints hBc.closure_isClosed (hB.mono B.le_closure.1))
    fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_
  have heq := dualEvalBinaryPairCLM_eq_zero_on_closure hA hB ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩ hp
  rw [hp1] at heq; exact heq.trans (ContinuousLinearMap.map_zero _)
/-- If `A` and `B` are closable and densely defined into Banach spaces `F₁`, `F₂`, then
`injTensor A B` is closable. -/
theorem IsClosable.injTensor_isClosable [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂)) :
    (injTensor A B).IsClosable :=
  ⟨(injTensorGraph A B).topologicalClosure.toLinearPMap, by
    rw [injTensor_graph, Submodule.toLinearPMap_graph_eq]
    exact fun _ hp hp1 ↦ injTensorGraph_topologicalClosure_fst_eq_zero_snd hAc hA hBc hB hp hp1⟩
/-- The closure of `injTensor A B` is closed when `A`, `B` are closable and densely defined. -/
theorem injTensor_closure_isClosed [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂)) :
    (injTensor A B).closure.IsClosed :=
  (IsClosable.injTensor_isClosable hAc hA hBc hB).closure_isClosed

/-- Pure tensors `tmulL x y` with `x ∈ A.domain`, `y ∈ B.domain` lie in
`(injTensor A B).domain`. -/
theorem tmulL_mem_injTensor_domain {A : E₁ →ₗ.[𝕜] F₁} {B : E₂ →ₗ.[𝕜] F₂}
    (x : A.domain) (y : B.domain) : tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensor A B).domain :=
  _root_.LinearPMap.mem_domain_iff.mpr ⟨tmulL (A x) (B y),
    by rw [injTensor_graph, injTensorGraph_def]; exact Submodule.subset_span ⟨x, y, rfl⟩⟩

/-- Evaluation of `injTensor A B` on `tmulL x y` for `x ∈ A.domain`, `y ∈ B.domain`. -/
@[simp, grind =]
theorem injTensor_tmulL {A : E₁ →ₗ.[𝕜] F₁} {B : E₂ →ₗ.[𝕜] F₂} (x : A.domain) (y : B.domain)
    (hw : tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensor A B).domain :=
      tmulL_mem_injTensor_domain x y) :
    (injTensor A B) ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hw⟩ = tmulL (A x) (B y) := by
  symm; rw [_root_.LinearPMap.image_iff, injTensor_graph, injTensorGraph_def]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-- If `A` and `B` are densely defined, `(injTensor A B).domain` is dense. -/
theorem dense_injTensor_domain {A : E₁ →ₗ.[𝕜] F₁} (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hB : Dense (B.domain : Set E₂)) :
    Dense ((injTensor A B).domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) := by
  let M := (injTensor A B).domain.topologicalClosure
  have hM : _root_.IsClosed (M : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
    (injTensor A B).domain.isClosed_topologicalClosure
  have h_left : ∀ (x : A.domain) (y : E₂), tmulL (𝕜 := 𝕜) (x : E₁) y ∈ M := fun x y ↦ by
    let f : E₂ →L[𝕜] CompletedInjectiveTensor 𝕜 E₁ E₂ := tmulL (𝕜 := 𝕜) (x : E₁)
    have him : f y ∈ _root_.closure (f '' (B.domain : Set E₂)) :=
      mem_closure_image f.continuous.continuousAt (hB y)
    refine closure_minimal ?_ hM him
    rintro _ ⟨z, hz, rfl⟩
    exact (injTensor A B).domain.le_topologicalClosure (tmulL_mem_injTensor_domain x ⟨z, hz⟩)
  have h_pure : ∀ (x : E₁) (y : E₂), tmulL (𝕜 := 𝕜) x y ∈ M := fun x y ↦ by
    let g : E₁ →L[𝕜] CompletedInjectiveTensor 𝕜 E₁ E₂ :=
      (tmulL (𝕜 := 𝕜) (E := E₁) (F := E₂)).flip y
    have him : g x ∈ _root_.closure (g '' (A.domain : Set E₁)) :=
      mem_closure_image g.continuous.continuousAt (hA x)
    refine closure_minimal ?_ hM him; rintro _ ⟨z, hz, rfl⟩; exact h_left ⟨z, hz⟩ y
  have h_coe : ∀ u : InjectiveTensor 𝕜 E₁ E₂, (u : CompletedInjectiveTensor 𝕜 E₁ E₂) ∈ M := by
    rintro ⟨u⟩; induction u using _root_.TensorProduct.inductionOn with
    | tmul x y => rw [← tmulL_apply]; exact h_pure x y
    | add u v hu hv => rw [InjectiveTensor.mk_add, Completion.coe_add]; exact M.add_mem hu hv
  have htop : M = ⊤ := Submodule.eq_top_iff'.mpr fun w ↦
    closure_minimal (Set.range_subset_iff.mpr h_coe) hM (Completion.denseRange_coe w)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (M : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) = Set.univ; rw [htop, Submodule.top_coe]

/-- `(injTensor A B).closure` is densely defined whenever `A` and `B` are. -/
theorem dense_injTensor_closure_domain {A : E₁ →ₗ.[𝕜] F₁} (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hB : Dense (B.domain : Set E₂)) :
    Dense ((injTensor A B).closure.domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
  (dense_injTensor_domain hA hB).mono (injTensor A B).le_closure.1

private lemma tmulL_mem_injTensor_closure_graph [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    (x : A.closure.domain) (y : B.closure.domain) :
    (tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), tmulL (A.closure x) (B.closure y)) ∈
      (injTensor A B).closure.graph := by
  have hcl : (injTensor A B).closure.IsClosed := injTensor_closure_isClosed hAc hA hBc hB
  have h_left : ∀ (x₀ : A.domain) (y₀ : B.closure.domain),
      (tmulL (𝕜 := 𝕜) (x₀ : E₁) (y₀ : E₂), tmulL (A x₀) (B.closure y₀)) ∈
        (injTensor A B).closure.graph := fun x₀ y₀ ↦ by
    let f : E₂ × F₂ → CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂ :=
      fun q ↦ (tmulL (x₀ : E₁) q.1, tmulL (A x₀) q.2)
    have hf : Continuous f := ((tmulL (x₀ : E₁)).continuous.comp continuous_fst).prodMk
      ((tmulL (A x₀)).continuous.comp continuous_snd)
    have hy_cl : ((y₀ : E₂), B.closure y₀) ∈ _root_.closure (B.graph : Set (E₂ × F₂)) := by
      have hm := B.closure.mem_graph y₀
      rwa [← hBc.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe] at hm
    have him : f ((y₀ : E₂), B.closure y₀) ∈ _root_.closure (f '' (B.graph : Set (E₂ × F₂))) :=
      mem_closure_image hf.continuousAt hy_cl
    refine closure_minimal ?_ hcl him
    rintro _ ⟨q, hq, rfl⟩; obtain ⟨z, rfl, rfl⟩ := B.mem_graph_iff'.mp hq
    exact _root_.LinearPMap.le_graph_of_le (injTensor A B).le_closure
      (by rw [injTensor_graph, injTensorGraph_def]; exact Submodule.subset_span ⟨x₀, z, rfl⟩)
  let g : E₁ × F₁ → CompletedInjectiveTensor 𝕜 E₁ E₂ × CompletedInjectiveTensor 𝕜 F₁ F₂ :=
    fun q ↦ (tmulL q.1 (y : E₂), tmulL q.2 (B.closure y))
  have hg : Continuous g :=
    (((tmulL (𝕜 := 𝕜) (E := E₁) (F := E₂)).flip (y : E₂)).continuous.comp continuous_fst).prodMk
      (((tmulL (𝕜 := 𝕜) (E := F₁) (F := F₂)).flip (B.closure y)).continuous.comp continuous_snd)
  have hx_cl : ((x : E₁), A.closure x) ∈ _root_.closure (A.graph : Set (E₁ × F₁)) := by
    have hm := A.closure.mem_graph x
    rwa [← hAc.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hm
  have him : g ((x : E₁), A.closure x) ∈ _root_.closure (g '' (A.graph : Set (E₁ × F₁))) :=
    mem_closure_image hg.continuousAt hx_cl
  refine closure_minimal ?_ hcl him
  rintro _ ⟨q, hq, rfl⟩; obtain ⟨z, rfl, rfl⟩ := A.mem_graph_iff'.mp hq; exact h_left z y

/-- For `x ∈ A.closure.domain`, `y ∈ B.closure.domain`,
`tmulL x y ∈ (injTensor A B).closure.domain`. -/
theorem tmulL_mem_injTensor_closure_domain [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    (x : A.closure.domain) (y : B.closure.domain) :
    tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensor A B).closure.domain :=
  _root_.LinearPMap.mem_domain_of_mem_graph (tmulL_mem_injTensor_closure_graph hAc hA hBc hB x y)

/-- Evaluation of `(injTensor A B).closure` on `tmulL x y` for `x ∈ A.closure.domain`,
`y ∈ B.closure.domain`. -/
theorem injTensor_closure_tmulL [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    (x : A.closure.domain) (y : B.closure.domain)
    (hw : tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensor A B).closure.domain :=
      tmulL_mem_injTensor_closure_domain hAc hA hBc hB x y) :
    (injTensor A B).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hw⟩ =
      tmulL (A.closure x) (B.closure y) :=
  ((_root_.LinearPMap.image_iff _).mpr
    (tmulL_mem_injTensor_closure_graph hAc hA hBc hB x y)).symm

/-- Dual pairing identity for `(injTensor A B).closure`. -/
theorem dualEvalL_injTensor_closure_apply [CompleteSpace F₁] [CompleteSpace F₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    {w : CompletedInjectiveTensor 𝕜 E₁ E₂} (hw : w ∈ (injTensor A B).closure.domain)
    (ψ₁ : (dualAdjoint A.closure (hA.mono A.le_closure.1)).domain)
    (ψ₂ : (dualAdjoint B.closure (hB.mono B.le_closure.1)).domain) :
    dualEvalL (ψ₁ : StrongDual 𝕜 F₁) (ψ₂ : StrongDual 𝕜 F₂) ((injTensor A B).closure ⟨w, hw⟩) =
      dualEvalL (dualAdjoint A.closure (hA.mono A.le_closure.1) ψ₁)
        (dualAdjoint B.closure (hB.mono B.le_closure.1) ψ₂) w := by
  have hmem : (w, (injTensor A B).closure ⟨w, hw⟩) ∈ (injTensorGraph A B).topologicalClosure := by
    rw [← injTensor_graph A B,
      (IsClosable.injTensor_isClosable hAc hA hBc hB).graph_closure_eq_closure_graph]
    exact (injTensor A B).closure.mem_graph ⟨w, hw⟩
  exact dualEvalBinaryPairCLM_eq_zero_on_closure hA hB ψ₁ ψ₂ hmem

end BinaryGraph

section BinaryLeftRight

open PaperLib.CompletedInjectiveTensor

variable {𝕜 E₁ F₁ E₂ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

private lemma isClosed_id_toPMap (E : Type*) [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    [Module 𝕜 E] : (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).IsClosed := by
  rw [_root_.LinearPMap.IsClosed,
    show ((LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).graph : Set (E × E)) =
      {p | p.2 = p.1} by ext ⟨x, y⟩; simp [LinearMap.toPMap_apply, eq_comm]]
  exact isClosed_eq continuous_snd continuous_fst

private lemma dense_id_toPMap_domain (E : Type*) [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜 E] : Dense ((LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).domain : Set E) := by
  simpa only [LinearMap.toPMap_domain, Submodule.top_coe] using dense_univ

private lemma closure_id_toPMap_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).closure.domain) :
    (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).closure x = (x : E) := by
  have hid : (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).closure = LinearMap.id.toPMap ⊤ :=
    _root_.LinearPMap.eq_of_eq_graph <| by
      rw [← (isClosed_id_toPMap (𝕜 := 𝕜) E).isClosable.graph_closure_eq_closure_graph,
        (isClosed_id_toPMap (𝕜 := 𝕜) E).submodule_topologicalClosure_eq]
  rw [_root_.LinearPMap.dExt_iff] at hid; exact hid.2 (y := ⟨(x : E), Submodule.mem_top⟩) rfl

private lemma mem_dualAdjoint_closure_id_toPMap_domain (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ψ : StrongDual 𝕜 E) :
    ψ ∈ (dualAdjoint (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).closure
      ((dense_id_toPMap_domain (𝕜 := 𝕜) E).mono
        (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).le_closure.1)).domain :=
  (mem_dualAdjoint_domain_iff _ _ _).mpr ⟨ψ, fun x ↦ by rw [closure_id_toPMap_apply E x]⟩

private lemma dualAdjoint_closure_id_toPMap_apply (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ψ : StrongDual 𝕜 E) :
    dualAdjoint (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).closure
      ((dense_id_toPMap_domain (𝕜 := 𝕜) E).mono
        (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E)).le_closure.1)
      ⟨ψ, mem_dualAdjoint_closure_id_toPMap_domain E ψ⟩ = ψ :=
  dualAdjoint_apply_eq _ _ fun x ↦ by rw [closure_id_toPMap_apply E x]

/-- Closability of `injTensorLeft A E₂` for closable densely defined `A`. -/
theorem injTensorLeft_isClosable [CompleteSpace F₁] [CompleteSpace E₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁)) :
    (injTensorLeft A E₂).IsClosable :=
  injTensorLeft_def A E₂ ▸ IsClosable.injTensor_isClosable hAc hA
    (isClosed_id_toPMap (𝕜 := 𝕜) E₂).isClosable (dense_id_toPMap_domain (𝕜 := 𝕜) E₂)

/-- Closedness of `(injTensorLeft A E₂).closure`. -/
theorem injTensorLeft_closure_isClosed [CompleteSpace F₁] [CompleteSpace E₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁)) :
    (injTensorLeft A E₂).closure.IsClosed := (injTensorLeft_isClosable hAc hA).closure_isClosed

/-- Density of `(injTensorLeft A E₂).domain` when `A` is densely defined. -/
theorem dense_injTensorLeft_domain {A : E₁ →ₗ.[𝕜] F₁} (hA : Dense (A.domain : Set E₁)) :
    Dense ((injTensorLeft A E₂).domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
  injTensorLeft_def A E₂ ▸ dense_injTensor_domain hA (dense_id_toPMap_domain (𝕜 := 𝕜) E₂)

/-- Density of `(injTensorLeft A E₂).closure.domain` when `A` is densely defined. -/
theorem dense_injTensorLeft_closure_domain {A : E₁ →ₗ.[𝕜] F₁} (hA : Dense (A.domain : Set E₁)) :
    Dense ((injTensorLeft A E₂).closure.domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
  (dense_injTensorLeft_domain hA).mono (injTensorLeft A E₂).le_closure.1

/-- Pure tensors `tmulL x y` with `x ∈ A.domain` belong to `(injTensorLeft A E₂).domain`. -/
theorem tmulL_mem_injTensorLeft_domain {A : E₁ →ₗ.[𝕜] F₁} (x : A.domain) (y : E₂) :
    tmulL (𝕜 := 𝕜) (x : E₁) y ∈ (injTensorLeft A E₂).domain :=
  injTensorLeft_def A E₂ ▸ tmulL_mem_injTensor_domain x ⟨y, Submodule.mem_top⟩

/-- Evaluation of `injTensorLeft A E₂` on `tmulL x y` for `x ∈ A.domain`. -/
@[simp, grind =]
theorem injTensorLeft_tmulL {A : E₁ →ₗ.[𝕜] F₁} (x : A.domain) (y : E₂)
    (hw : tmulL (𝕜 := 𝕜) (x : E₁) y ∈ (injTensorLeft A E₂).domain :=
      tmulL_mem_injTensorLeft_domain x y) :
    (injTensorLeft A E₂) ⟨tmulL (𝕜 := 𝕜) (x : E₁) y, hw⟩ = tmulL (A x) y := by
  revert hw; rw [injTensorLeft_def]; intro hw; rw [injTensor_tmulL x ⟨y, Submodule.mem_top⟩]; rfl

/-- Pure tensors `tmulL x y` with `x ∈ A.closure.domain` lie in
`(injTensorLeft A E₂).closure.domain`. -/
theorem tmulL_mem_injTensorLeft_closure_domain [CompleteSpace F₁] [CompleteSpace E₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    (x : A.closure.domain) (y : E₂) :
    tmulL (𝕜 := 𝕜) (x : E₁) y ∈ (injTensorLeft A E₂).closure.domain :=
  injTensorLeft_def A E₂ ▸ tmulL_mem_injTensor_closure_domain hAc hA
    (isClosed_id_toPMap (𝕜 := 𝕜) E₂).isClosable (dense_id_toPMap_domain (𝕜 := 𝕜) E₂) x
    ⟨y, (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₂)).le_closure.1 Submodule.mem_top⟩

/-- Evaluation of `(injTensorLeft A E₂).closure` on `tmulL x y` for `x ∈ A.closure.domain`. -/
theorem injTensorLeft_closure_tmulL [CompleteSpace F₁] [CompleteSpace E₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    (x : A.closure.domain) (y : E₂)
    (hw : tmulL (𝕜 := 𝕜) (x : E₁) y ∈ (injTensorLeft A E₂).closure.domain :=
      tmulL_mem_injTensorLeft_closure_domain hAc hA x y) :
    (injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) y, hw⟩ = tmulL (A.closure x) y := by
  revert hw; rw [injTensorLeft_def]; intro hw
  let hy_cl : y ∈ (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₂)).closure.domain :=
    (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₂)).le_closure.1 Submodule.mem_top
  rw [injTensor_closure_tmulL hAc hA (isClosed_id_toPMap (𝕜 := 𝕜) E₂).isClosable
    (dense_id_toPMap_domain (𝕜 := 𝕜) E₂) x ⟨y, hy_cl⟩, closure_id_toPMap_apply E₂ ⟨y, hy_cl⟩]

/-- Dual pairing identity for `(injTensorLeft A E₂).closure`. -/
theorem dualEvalL_injTensorLeft_closure_apply [CompleteSpace F₁] [CompleteSpace E₂]
    {A : E₁ →ₗ.[𝕜] F₁} (hAc : A.IsClosable) (hA : Dense (A.domain : Set E₁))
    {w : CompletedInjectiveTensor 𝕜 E₁ E₂} (hw : w ∈ (injTensorLeft A E₂).closure.domain)
    (ψ₁ : (dualAdjoint A.closure (hA.mono A.le_closure.1)).domain) (ψ₂ : StrongDual 𝕜 E₂) :
    dualEvalL (ψ₁ : StrongDual 𝕜 F₁) ψ₂ ((injTensorLeft A E₂).closure ⟨w, hw⟩) =
      dualEvalL (dualAdjoint A.closure (hA.mono A.le_closure.1) ψ₁) ψ₂ w := by
  revert hw; rw [injTensorLeft_def]; intro hw
  rw [dualEvalL_injTensor_closure_apply hAc hA (isClosed_id_toPMap (𝕜 := 𝕜) E₂).isClosable
    (dense_id_toPMap_domain (𝕜 := 𝕜) E₂) hw ψ₁
    ⟨ψ₂, mem_dualAdjoint_closure_id_toPMap_domain E₂ ψ₂⟩,
    dualAdjoint_closure_id_toPMap_apply E₂ ψ₂]

/-- Closability of `injTensorRight E₁ B` for closable densely defined `B`. -/
theorem injTensorRight_isClosable [CompleteSpace E₁] [CompleteSpace F₂]
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂)) :
    (injTensorRight E₁ B).IsClosable :=
  injTensorRight_def E₁ B ▸ IsClosable.injTensor_isClosable
    (isClosed_id_toPMap (𝕜 := 𝕜) E₁).isClosable (dense_id_toPMap_domain (𝕜 := 𝕜) E₁) hBc hB

/-- Closedness of `(injTensorRight E₁ B).closure`. -/
theorem injTensorRight_closure_isClosed [CompleteSpace E₁] [CompleteSpace F₂]
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂)) :
    (injTensorRight E₁ B).closure.IsClosed := (injTensorRight_isClosable hBc hB).closure_isClosed

/-- Density of `(injTensorRight E₁ B).domain` when `B` is densely defined. -/
theorem dense_injTensorRight_domain {B : E₂ →ₗ.[𝕜] F₂} (hB : Dense (B.domain : Set E₂)) :
    Dense ((injTensorRight E₁ B).domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
  injTensorRight_def E₁ B ▸ dense_injTensor_domain (dense_id_toPMap_domain (𝕜 := 𝕜) E₁) hB

/-- Density of `(injTensorRight E₁ B).closure.domain` when `B` is densely defined. -/
theorem dense_injTensorRight_closure_domain {B : E₂ →ₗ.[𝕜] F₂} (hB : Dense (B.domain : Set E₂)) :
    Dense ((injTensorRight E₁ B).closure.domain : Set (CompletedInjectiveTensor 𝕜 E₁ E₂)) :=
  (dense_injTensorRight_domain hB).mono (injTensorRight E₁ B).le_closure.1

/-- Pure tensors `tmulL x y` with `y ∈ B.domain` belong to `(injTensorRight E₁ B).domain`. -/
theorem tmulL_mem_injTensorRight_domain (x : E₁) {B : E₂ →ₗ.[𝕜] F₂} (y : B.domain) :
    tmulL (𝕜 := 𝕜) x (y : E₂) ∈ (injTensorRight E₁ B).domain :=
  injTensorRight_def E₁ B ▸ tmulL_mem_injTensor_domain ⟨x, Submodule.mem_top⟩ y

/-- Evaluation of `injTensorRight E₁ B` on `tmulL x y` for `y ∈ B.domain`. -/
@[simp, grind =]
theorem injTensorRight_tmulL (x : E₁) {B : E₂ →ₗ.[𝕜] F₂} (y : B.domain)
    (hw : tmulL (𝕜 := 𝕜) x (y : E₂) ∈ (injTensorRight E₁ B).domain :=
      tmulL_mem_injTensorRight_domain x y) :
    (injTensorRight E₁ B) ⟨tmulL (𝕜 := 𝕜) x (y : E₂), hw⟩ = tmulL x (B y) := by
  revert hw; rw [injTensorRight_def]; intro hw; rw [injTensor_tmulL ⟨x, Submodule.mem_top⟩ y]; rfl

/-- Pure tensors `tmulL x y` with `y ∈ B.closure.domain` lie in
`(injTensorRight E₁ B).closure.domain`. -/
theorem tmulL_mem_injTensorRight_closure_domain [CompleteSpace E₁] [CompleteSpace F₂]
    (x : E₁) {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    (y : B.closure.domain) :
    tmulL (𝕜 := 𝕜) x (y : E₂) ∈ (injTensorRight E₁ B).closure.domain :=
  injTensorRight_def E₁ B ▸ tmulL_mem_injTensor_closure_domain
    (isClosed_id_toPMap (𝕜 := 𝕜) E₁).isClosable (dense_id_toPMap_domain (𝕜 := 𝕜) E₁) hBc hB
    ⟨x, (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₁)).le_closure.1 Submodule.mem_top⟩ y

/-- Evaluation of `(injTensorRight E₁ B).closure` on `tmulL x y` for `y ∈ B.closure.domain`. -/
theorem injTensorRight_closure_tmulL [CompleteSpace E₁] [CompleteSpace F₂]
    (x : E₁) {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    (y : B.closure.domain)
    (hw : tmulL (𝕜 := 𝕜) x (y : E₂) ∈ (injTensorRight E₁ B).closure.domain :=
      tmulL_mem_injTensorRight_closure_domain x hBc hB y) :
    (injTensorRight E₁ B).closure ⟨tmulL (𝕜 := 𝕜) x (y : E₂), hw⟩ = tmulL x (B.closure y) := by
  revert hw; rw [injTensorRight_def]; intro hw
  let hx_cl : x ∈ (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₁)).closure.domain :=
    (LinearMap.id.toPMap (⊤ : Submodule 𝕜 E₁)).le_closure.1 Submodule.mem_top
  rw [injTensor_closure_tmulL (isClosed_id_toPMap (𝕜 := 𝕜) E₁).isClosable
    (dense_id_toPMap_domain (𝕜 := 𝕜) E₁) hBc hB ⟨x, hx_cl⟩ y,
    closure_id_toPMap_apply E₁ ⟨x, hx_cl⟩]

/-- Dual pairing identity for `(injTensorRight E₁ B).closure`. -/
theorem dualEvalL_injTensorRight_closure_apply [CompleteSpace E₁] [CompleteSpace F₂]
    {B : E₂ →ₗ.[𝕜] F₂} (hBc : B.IsClosable) (hB : Dense (B.domain : Set E₂))
    {w : CompletedInjectiveTensor 𝕜 E₁ E₂} (hw : w ∈ (injTensorRight E₁ B).closure.domain)
    (ψ₁ : StrongDual 𝕜 E₁) (ψ₂ : (dualAdjoint B.closure (hB.mono B.le_closure.1)).domain) :
    dualEvalL ψ₁ (ψ₂ : StrongDual 𝕜 F₂) ((injTensorRight E₁ B).closure ⟨w, hw⟩) =
      dualEvalL ψ₁ (dualAdjoint B.closure (hB.mono B.le_closure.1) ψ₂) w := by
  revert hw; rw [injTensorRight_def]; intro hw
  rw [dualEvalL_injTensor_closure_apply (isClosed_id_toPMap (𝕜 := 𝕜) E₁).isClosable
    (dense_id_toPMap_domain (𝕜 := 𝕜) E₁) hBc hB hw
    ⟨ψ₁, mem_dualAdjoint_closure_id_toPMap_domain E₁ ψ₁⟩ ψ₂,
    dualAdjoint_closure_id_toPMap_apply E₁ ψ₁]

/-- Commutativity of the closures of `injTensorLeft` and `injTensorRight` on pure tensors
`tmulL x y` for `x ∈ A.domain` and `y ∈ B.domain`. -/
theorem injTensorLeft_closure_injTensorRight_closure_tmulL
    {A : E₁ →ₗ.[𝕜] F₁} {B : E₂ →ₗ.[𝕜] F₂} (x : A.domain) (y : B.domain) :
    ∃ (hL₁ : tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensorLeft A E₂).closure.domain)
      (hR₂ : (injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hL₁⟩ ∈
        (injTensorRight F₁ B).closure.domain)
      (hR₁ : tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂) ∈ (injTensorRight E₁ B).closure.domain)
      (hL₂ : (injTensorRight E₁ B).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hR₁⟩ ∈
        (injTensorLeft A F₂).closure.domain),
      (injTensorRight F₁ B).closure
          ⟨(injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hL₁⟩, hR₂⟩ =
        (injTensorLeft A F₂).closure
          ⟨(injTensorRight E₁ B).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hR₁⟩, hL₂⟩ ∧
      (injTensorRight F₁ B).closure
          ⟨(injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hL₁⟩, hR₂⟩ =
        tmulL (A x) (B y) := by
  have hL₁ := (injTensorLeft A E₂).le_closure.1 (tmulL_mem_injTensorLeft_domain x (y : E₂))
  have hL₁_eq : (injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hL₁⟩ =
      tmulL (A x) (y : E₂) :=
    ((injTensorLeft A E₂).le_closure.2 (x := ⟨_, tmulL_mem_injTensorLeft_domain x (y : E₂)⟩)
      rfl).symm.trans (injTensorLeft_tmulL x (y : E₂))
  have hR₂ := hL₁_eq ▸ (injTensorRight F₁ B).le_closure.1 (tmulL_mem_injTensorRight_domain (A x) y)
  have hR₁ := (injTensorRight E₁ B).le_closure.1 (tmulL_mem_injTensorRight_domain (x : E₁) y)
  have hR₁_eq : (injTensorRight E₁ B).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hR₁⟩ =
      tmulL (x : E₁) (B y) :=
    ((injTensorRight E₁ B).le_closure.2 (x := ⟨_, tmulL_mem_injTensorRight_domain (x : E₁) y⟩)
      rfl).symm.trans (injTensorRight_tmulL (x : E₁) y)
  have hL₂ := hR₁_eq ▸ (injTensorLeft A F₂).le_closure.1 (tmulL_mem_injTensorLeft_domain x (B y))
  have h_lhs : (injTensorRight F₁ B).closure
      ⟨(injTensorLeft A E₂).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hL₁⟩, hR₂⟩ =
      tmulL (A x) (B y) := by
    rw [show (⟨_, hR₂⟩ : (injTensorRight F₁ B).closure.domain) = ⟨tmulL (A x) (y : E₂),
        (injTensorRight F₁ B).le_closure.1 (tmulL_mem_injTensorRight_domain (A x) y)⟩ from
      Subtype.ext hL₁_eq, ← (injTensorRight F₁ B).le_closure.2
        (x := ⟨_, tmulL_mem_injTensorRight_domain (A x) y⟩) rfl, injTensorRight_tmulL]
  have h_rhs : (injTensorLeft A F₂).closure
      ⟨(injTensorRight E₁ B).closure ⟨tmulL (𝕜 := 𝕜) (x : E₁) (y : E₂), hR₁⟩, hL₂⟩ =
      tmulL (A x) (B y) := by
    rw [show (⟨_, hL₂⟩ : (injTensorLeft A F₂).closure.domain) = ⟨tmulL (x : E₁) (B y),
        (injTensorLeft A F₂).le_closure.1 (tmulL_mem_injTensorLeft_domain x (B y))⟩ from
      Subtype.ext hR₁_eq, ← (injTensorLeft A F₂).le_closure.2
        (x := ⟨_, tmulL_mem_injTensorLeft_domain x (B y)⟩) rfl, injTensorLeft_tmulL]
  exact ⟨hL₁, hR₂, hR₁, hL₂, h_lhs.trans h_rhs.symm, h_lhs⟩

end BinaryLeftRight

/-! ## Finite-family completed injective tensor operators and `partitionAssemble` -/

section PiDef

open CompletedPiInjectiveTensor

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

/-- Algebraic graph submodule for the finite-family completed injective tensor product `⨂_ε L i`. -/
def piInjTensorGraph (L : ∀ i, E i →ₗ.[𝕜] F i) :
    Submodule 𝕜 (CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F) :=
  Submodule.span 𝕜 {p | ∃ x : ∀ i, (L i).domain,
    p = (tprodL 𝕜 E (fun i ↦ (x i : E i)), tprodL 𝕜 F (fun i ↦ L i (x i)))}

/-- Definitional unfolding of `PaperLib.LinearPMap.piInjTensorGraph`. -/
theorem piInjTensorGraph_def (L : ∀ i, E i →ₗ.[𝕜] F i) :
    piInjTensorGraph L = Submodule.span 𝕜 {p | ∃ x : ∀ i, (L i).domain,
      p = (tprodL 𝕜 E (fun i ↦ (x i : E i)), tprodL 𝕜 F (fun i ↦ L i (x i)))} := by rfl

/-- Finite-family completed injective tensor product `⨂_ε L i` of partial linear maps. -/
def piInjTensor (L : ∀ i, E i →ₗ.[𝕜] F i) :
    CompletedPiInjectiveTensor 𝕜 E →ₗ.[𝕜] CompletedPiInjectiveTensor 𝕜 F :=
  (piInjTensorGraph L).toLinearPMap

/-- Definitional unfolding of `PaperLib.LinearPMap.piInjTensor`. -/
theorem piInjTensor_def (L : ∀ i, E i →ₗ.[𝕜] F i) :
    piInjTensor L = (piInjTensorGraph L).toLinearPMap := by rfl

end PiDef

section PiGraph

open CompletedPiInjectiveTensor

private lemma continuous_tprodL_update' (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (x : ∀ i, G i) (j : ι) : Continuous (fun y : G j ↦ tprodL 𝕜 G (Function.update x j y)) :=
  (tprodL 𝕜 G).cont.comp (continuous_pi fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hij] using continuous_const)

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

private lemma piInjTensorGraph_fst_eq_zero_snd (L : ∀ i, E i →ₗ.[𝕜] F i)
    {p : CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F}
    (hp : p ∈ piInjTensorGraph L) (hp1 : p.1 = 0) : p.2 = 0 := by
  choose f hf using fun i ↦ (L i).toFun.exists_extend
  let M : (⨂[𝕜] i, E i) →ₗ[𝕜] (⨂[𝕜] i, F i) := _root_.PiTensorProduct.map f
  let P : Set (CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F) :=
    {q | ∃ u : ⨂[𝕜] i, E i, q =
      (((⟨u⟩ : PiInjectiveTensor 𝕜 E) : CompletedPiInjectiveTensor 𝕜 E),
        ((⟨M u⟩ : PiInjectiveTensor 𝕜 F) : CompletedPiInjectiveTensor 𝕜 F))}
  have hP : piInjTensorGraph L ≤ Submodule.span 𝕜 P := by
    rw [piInjTensorGraph_def]; refine Submodule.span_mono ?_; rintro _ ⟨x, rfl⟩
    have hM : M (⨂ₜ[𝕜] i, (x i : E i)) = ⨂ₜ[𝕜] i, L i (x i) := by
      dsimp only [M]; rw [_root_.PiTensorProduct.map_tprod]
      exact congrArg _ (funext fun i ↦ LinearMap.congr_fun (hf i) (x i))
    exact ⟨⨂ₜ[𝕜] i, (x i : E i),
      Prod.ext (tprodL_apply fun i ↦ (x i : E i)) (by rw [hM]; exact tprodL_apply _)⟩
  have hsub : (piInjTensorGraph L : Set _) ⊆ P := fun q hq ↦
    Submodule.span_induction (p := fun q _ ↦ q ∈ P) (fun _ h ↦ h)
      ⟨0, Prod.ext (by simp [PiInjectiveTensor.mk_zero]) (by simp [PiInjectiveTensor.mk_zero])⟩
      (by rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, Prod.ext (by simp [PiInjectiveTensor.mk_add, Completion.coe_add])
            (by simp [PiInjectiveTensor.mk_add, Completion.coe_add])⟩)
      (by rintro c _ _ ⟨u, rfl⟩
          exact ⟨c • u, Prod.ext (by simp [PiInjectiveTensor.mk_smul, Completion.coe_smul])
            (by simp [PiInjectiveTensor.mk_smul, Completion.coe_smul])⟩) (hP hq)
  obtain ⟨u, hpu⟩ := hsub hp
  have hu0 : u = 0 := (congrArg PiInjectiveTensor.toPiTensorProduct (Completion.coe_inj.mp
    ((congrArg Prod.fst hpu).symm.trans (hp1.trans Completion.coe_zero.symm)))).trans
    ((PiInjectiveTensor.linearEquiv_apply (𝕜 := 𝕜) (E := E) 0).symm.trans
      (LinearEquiv.map_zero (PiInjectiveTensor.linearEquiv 𝕜 E)))
  rw [congrArg Prod.snd hpu, hu0, LinearMap.map_zero]
  exact (congrArg (fun z : PiInjectiveTensor 𝕜 F ↦ (z : CompletedPiInjectiveTensor 𝕜 F))
    PiInjectiveTensor.mk_zero).trans Completion.coe_zero

/-- The graph of `piInjTensor L` equals `piInjTensorGraph L`. -/
@[simp]
theorem piInjTensor_graph (L : ∀ i, E i →ₗ.[𝕜] F i) :
    (piInjTensor L).graph = piInjTensorGraph L :=
  piInjTensor_def L ▸ Submodule.toLinearPMap_graph_eq (piInjTensorGraph L)
    fun _ hp hp1 ↦ piInjTensorGraph_fst_eq_zero_snd L hp hp1

private noncomputable def toDualMultilinearPairCLM
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hL : ∀ i, Dense ((L i).domain : Set (E i)))
    (ψ : ∀ i, (dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1)).domain) :
    (CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F) →L[𝕜] 𝕜 :=
  ((ContinuousMultilinearMap.apply 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) 𝕜
      (fun i ↦ dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1) (ψ i))).comp
      toDualMultilinearL.toContinuousLinearMap).comp (ContinuousLinearMap.fst 𝕜 _ _) -
  ((ContinuousMultilinearMap.apply 𝕜 (fun i ↦ StrongDual 𝕜 (F i)) 𝕜
      (fun i ↦ (ψ i : StrongDual 𝕜 (F i)))).comp
      toDualMultilinearL.toContinuousLinearMap).comp (ContinuousLinearMap.snd 𝕜 _ _)

private lemma toDualMultilinearPairCLM_eq_zero_on_closure
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hL : ∀ i, Dense ((L i).domain : Set (E i)))
    (ψ : ∀ i, (dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1)).domain)
    {p : CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F}
    (hp : p ∈ (piInjTensorGraph L).topologicalClosure) :
    toDualMultilinearL p.2 (fun i ↦ (ψ i : StrongDual 𝕜 (F i))) =
      toDualMultilinearL p.1
        (fun i ↦ dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1) (ψ i)) := by
  let Φ := toDualMultilinearPairCLM hL ψ
  have hker : piInjTensorGraph L ≤ LinearMap.ker Φ.toLinearMap := by
    rw [piInjTensorGraph_def, Submodule.span_le]; rintro _ ⟨x, rfl⟩
    have hprod : (∏ i, dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1) (ψ i)
        (x i : E i)) = ∏ i, (ψ i : StrongDual 𝕜 (F i)) (L i (x i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [dualAdjoint_apply ((hL i).mono (L i).le_closure.1) (ψ i)
          ⟨(x i : E i), (L i).le_closure.1 (x i).2⟩, ← (L i).le_closure.2 rfl]
    change Φ (tprodL 𝕜 E (fun i ↦ (x i : E i)), tprodL 𝕜 F (fun i ↦ L i (x i))) = 0
    simp [Φ, toDualMultilinearPairCLM, hprod]
  have h0 : Φ p = 0 := Submodule.topologicalClosure_minimal _ hker
    (isClosed_singleton.preimage Φ.continuous) hp
  dsimp only [Φ, toDualMultilinearPairCLM] at h0
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', LinearIsometry.coe_toContinuousLinearMap,
    ContinuousMultilinearMap.apply_apply, sub_eq_zero] at h0
  exact h0.symm

/-- For closable, densely defined `L i` into Banach spaces `F i`,
`(piInjTensorGraph L).topologicalClosure` is single-valued. -/
theorem piInjTensorGraph_topologicalClosure_fst_eq_zero_snd [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i)))
    {p : CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F}
    (hp : p ∈ (piInjTensorGraph L).topologicalClosure) (hp1 : p.1 = 0) : p.2 = 0 := by
  have hLc' := fun i ↦ (hL i).mono (L i).le_closure.1
  refine peelOff_eq_zero
    (L := fun i ↦ ((dualAdjoint (L i).closure (hLc' i)).domain : Set (StrongDual 𝕜 (F i))))
    (fun i ↦ IsClosed.dualAdjoint_domain_separatesPoints (hLc i).closure_isClosed (hLc' i))
    fun φ hφ ↦ ?_
  have heq := toDualMultilinearPairCLM_eq_zero_on_closure hL (fun i ↦ ⟨φ i, hφ i⟩) hp
  rw [hp1] at heq; exact heq.trans (by rw [map_zero, _root_.zero_apply])

/-- If each `L i` is closable and densely defined into a Banach space `F i`, `piInjTensor L` is
closable. -/
theorem piInjTensor_isClosable [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) : (piInjTensor L).IsClosable :=
  ⟨(piInjTensorGraph L).topologicalClosure.toLinearPMap, by
    rw [piInjTensor_graph, Submodule.toLinearPMap_graph_eq]
    exact fun _ hp hp1 ↦ piInjTensorGraph_topologicalClosure_fst_eq_zero_snd hLc hL hp hp1⟩

/-- `(piInjTensor L).closure` is closed when each `L i` is closable and densely defined
into `F i`. -/
theorem piInjTensor_closure_isClosed [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) : (piInjTensor L).closure.IsClosed :=
  (piInjTensor_isClosable hLc hL).closure_isClosed

/-- Pure tensors `tprodL 𝕜 E (fun i ↦ (x i : E i))` lie in `(piInjTensor L).domain`. -/
theorem tprodL_mem_piInjTensor_domain {L : ∀ i, E i →ₗ.[𝕜] F i} (x : ∀ i, (L i).domain) :
    tprodL 𝕜 E (fun i ↦ (x i : E i)) ∈ (piInjTensor L).domain :=
  _root_.LinearPMap.mem_domain_iff.mpr ⟨tprodL 𝕜 F (fun i ↦ L i (x i)),
    by rw [piInjTensor_graph, piInjTensorGraph_def]; exact Submodule.subset_span ⟨x, rfl⟩⟩

/-- Evaluation of `piInjTensor L` on `tprodL 𝕜 E (fun i ↦ (x i : E i))`. -/
@[simp, grind =]
theorem piInjTensor_tprodL {L : ∀ i, E i →ₗ.[𝕜] F i} (x : ∀ i, (L i).domain)
    (hw : tprodL 𝕜 E (fun i ↦ (x i : E i)) ∈ (piInjTensor L).domain :=
      tprodL_mem_piInjTensor_domain x) :
    piInjTensor L ⟨tprodL 𝕜 E (fun i ↦ (x i : E i)), hw⟩ = tprodL 𝕜 F (fun i ↦ L i (x i)) := by
  symm; rw [_root_.LinearPMap.image_iff, piInjTensor_graph, piInjTensorGraph_def]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- If each `L i` is densely defined, `(piInjTensor L).domain` is dense. -/
theorem dense_piInjTensor_domain {L : ∀ i, E i →ₗ.[𝕜] F i}
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) :
    Dense ((piInjTensor L).domain : Set (CompletedPiInjectiveTensor 𝕜 E)) := by
  classical
  let M := (piInjTensor L).domain.topologicalClosure
  have hM : _root_.IsClosed (M : Set (CompletedPiInjectiveTensor 𝕜 E)) :=
    (piInjTensor L).domain.isClosed_topologicalClosure
  have h_ind : ∀ (s : Finset ι) (x : ∀ i, E i),
      (∀ i, i ∉ s → x i ∈ (L i).domain) → tprodL 𝕜 E x ∈ M := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      intro x hx; exact (piInjTensor L).domain.le_topologicalClosure
        (tprodL_mem_piInjTensor_domain fun i ↦ ⟨x i, hx i (Finset.notMem_empty i)⟩)
    | insert j s _ ih =>
      intro x hx; rw [← Function.update_eq_self j x]
      let f : E j → CompletedPiInjectiveTensor 𝕜 E := fun y ↦ tprodL 𝕜 E (Function.update x j y)
      have him : f (x j) ∈ _root_.closure (f '' ((L j).domain : Set (E j))) :=
        mem_closure_image (continuous_tprodL_update' 𝕜 x j).continuousAt (hL j (x j))
      refine closure_minimal ?_ hM him
      rintro _ ⟨y, hy, rfl⟩; refine ih (Function.update x j y) fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa only [Function.update_self] using SetLike.mem_coe.mp hy
      · rw [Function.update_of_ne hij]; exact hx i fun hm ↦ (Finset.mem_insert.mp hm).elim hij hi
  have h_pure : ∀ x : ∀ i, E i, tprodL 𝕜 E x ∈ M := fun x ↦
    h_ind Finset.univ x fun i hi ↦ absurd (Finset.mem_univ i) hi
  have h_coe : ∀ u : PiInjectiveTensor 𝕜 E, (u : CompletedPiInjectiveTensor 𝕜 E) ∈ M := by
    rintro ⟨u⟩; induction u using _root_.PiTensorProduct.induction_on with
    | smul_tprod c x => rw [PiInjectiveTensor.mk_smul, Completion.coe_smul]
                        exact M.smul_mem c (by rw [← tprodL_apply]; exact h_pure x)
    | add u v hu hv => rw [PiInjectiveTensor.mk_add, Completion.coe_add]; exact M.add_mem hu hv
  have htop : M = ⊤ := Submodule.eq_top_iff'.mpr fun w ↦
    closure_minimal (Set.range_subset_iff.mpr h_coe) hM (Completion.denseRange_coe w)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (M : Set (CompletedPiInjectiveTensor 𝕜 E)) = Set.univ; rw [htop, Submodule.top_coe]

/-- The domain of `(piInjTensor L).closure` is dense whenever each `L i` is densely defined. -/
theorem dense_piInjTensor_closure_domain {L : ∀ i, E i →ₗ.[𝕜] F i}
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) :
    Dense ((piInjTensor L).closure.domain : Set (CompletedPiInjectiveTensor 𝕜 E)) :=
  (dense_piInjTensor_domain hL).mono (piInjTensor L).le_closure.1

private lemma tprodL_mem_piInjTensor_closure_graph [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) (x : ∀ i, (L i).closure.domain) :
    (tprodL 𝕜 E (fun i ↦ (x i : E i)), tprodL 𝕜 F (fun i ↦ (L i).closure (x i))) ∈
      (piInjTensor L).closure.graph := by
  classical
  have hcl : (piInjTensor L).closure.IsClosed := piInjTensor_closure_isClosed hLc hL
  suffices ∀ (s : Finset ι) (y : ∀ i, (L i).closure.domain),
      (∀ i, i ∉ s → (y i : E i) ∈ (L i).domain) →
      (tprodL 𝕜 E (fun i ↦ (y i : E i)), tprodL 𝕜 F (fun i ↦ (L i).closure (y i))) ∈
        (piInjTensor L).closure.graph from
    this Finset.univ x fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro s; induction s using Finset.induction with
  | empty =>
    intro y hy
    let y₀ : ∀ i, (L i).domain := fun i ↦ ⟨(y i : E i), hy i (Finset.notMem_empty i)⟩
    rw [show (fun i ↦ (L i).closure (y i)) = fun i ↦ L i (y₀ i) from
      funext fun i ↦ ((L i).le_closure.2 (x := y₀ i) rfl).symm]
    exact _root_.LinearPMap.le_graph_of_le (piInjTensor L).le_closure
      (by rw [piInjTensor_graph, piInjTensorGraph_def]; exact Submodule.subset_span ⟨y₀, rfl⟩)
  | insert j s _ ih =>
    intro y hy
    let f : E j × F j → CompletedPiInjectiveTensor 𝕜 E × CompletedPiInjectiveTensor 𝕜 F :=
      fun q ↦ (tprodL 𝕜 E (Function.update (fun i ↦ (y i : E i)) j q.1),
        tprodL 𝕜 F (Function.update (fun i ↦ (L i).closure (y i)) j q.2))
    have hf : Continuous f :=
      ((continuous_tprodL_update' 𝕜 (fun i ↦ (y i : E i)) j).comp continuous_fst).prodMk
        ((continuous_tprodL_update' 𝕜 (fun i ↦ (L i).closure (y i)) j).comp continuous_snd)
    have hy_cl := (L j).closure.mem_graph (y j)
    rw [← (hLc j).graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hy_cl
    have hsub : f '' ((L j).graph : Set (E j × F j)) ⊆ (piInjTensor L).closure.graph := by
      rintro _ ⟨q, hq, rfl⟩; obtain ⟨z, rfl, rfl⟩ := (L j).mem_graph_iff'.mp hq
      let y' : ∀ i, (L i).closure.domain :=
        Function.update y j ⟨(z : E j), (L j).le_closure.1 z.2⟩
      have h1 : Function.update (fun i ↦ (y i : E i)) j (z : E j) = fun i ↦ (y' i : E i) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [y']
        · simp [y', hij]
      have h2 : Function.update (fun i ↦ (L i).closure (y i)) j (L j z) =
          fun i ↦ (L i).closure (y' i) := by
        ext i; by_cases hij : i = j
        · subst hij; simp only [Function.update_self]
          exact (L i).le_closure.2 (x := z) (y := y' i) (by simp [y'])
        · simp [y', hij]
      change (tprodL 𝕜 E (Function.update (fun i ↦ (y i : E i)) j (z : E j)),
        tprodL 𝕜 F (Function.update (fun i ↦ (L i).closure (y i)) j (L j z))) ∈ _
      rw [h1, h2]
      refine ih y' fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa only [y', Function.update_self] using z.2
      · rw [show y' i = y i from Function.update_of_ne hij _ y]
        exact hy i fun hm ↦ (Finset.mem_insert.mp hm).elim hij hi
    simpa [f] using closure_minimal hsub hcl (mem_closure_image hf.continuousAt hy_cl)

/-- For `x : ∀ i, (L i).closure.domain`, `tprodL 𝕜 E (fun i ↦ (x i : E i))` lies in
`(piInjTensor L).closure.domain`. -/
theorem tprodL_mem_piInjTensor_closure_domain [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) (x : ∀ i, (L i).closure.domain) :
    tprodL 𝕜 E (fun i ↦ (x i : E i)) ∈ (piInjTensor L).closure.domain :=
  _root_.LinearPMap.mem_domain_of_mem_graph (tprodL_mem_piInjTensor_closure_graph hLc hL x)

/-- Evaluation of `(piInjTensor L).closure` on `tprodL 𝕜 E (fun i ↦ (x i : E i))`. -/
theorem piInjTensor_closure_tprodL [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i))) (x : ∀ i, (L i).closure.domain)
    (hw : tprodL 𝕜 E (fun i ↦ (x i : E i)) ∈ (piInjTensor L).closure.domain :=
      tprodL_mem_piInjTensor_closure_domain hLc hL x) :
    (piInjTensor L).closure ⟨tprodL 𝕜 E (fun i ↦ (x i : E i)), hw⟩ =
      tprodL 𝕜 F (fun i ↦ (L i).closure (x i)) :=
  ((_root_.LinearPMap.image_iff _).mpr (tprodL_mem_piInjTensor_closure_graph hLc hL x)).symm

/-- Dual multilinear pairing identity for `(piInjTensor L).closure`. -/
theorem toDualMultilinearL_piInjTensor_closure_apply [∀ i, CompleteSpace (F i)]
    {L : ∀ i, E i →ₗ.[𝕜] F i} (hLc : ∀ i, (L i).IsClosable)
    (hL : ∀ i, Dense ((L i).domain : Set (E i)))
    {w : CompletedPiInjectiveTensor 𝕜 E} (hw : w ∈ (piInjTensor L).closure.domain)
    (ψ : ∀ i, (dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1)).domain) :
    toDualMultilinearL ((piInjTensor L).closure ⟨w, hw⟩) (fun i ↦ (ψ i : StrongDual 𝕜 (F i))) =
      toDualMultilinearL w
        (fun i ↦ dualAdjoint (L i).closure ((hL i).mono (L i).le_closure.1) (ψ i)) := by
  have hmem : (w, (piInjTensor L).closure ⟨w, hw⟩) ∈ (piInjTensorGraph L).topologicalClosure := by
    rw [← piInjTensor_graph L, (piInjTensor_isClosable hLc hL).graph_closure_eq_closure_graph]
    exact (piInjTensor L).closure.mem_graph ⟨w, hw⟩
  exact toDualMultilinearPairCLM_eq_zero_on_closure hL ψ hmem

end PiGraph

section PiSubset

open CompletedPiInjectiveTensor

universe u

/-- Normed additive group structure on `if p then V else U`. -/
noncomputable scoped instance instNormedAddCommGroupIte (U V : Type u) (p : Prop)
    [inst : Decidable p] [NormedAddCommGroup U] [NormedAddCommGroup V] :
    NormedAddCommGroup (if p then V else U) :=
  match inst with | isTrue _ => ‹NormedAddCommGroup V› | isFalse _ => ‹NormedAddCommGroup U›

/-- Normed space structure on `if p then V else U`. -/
noncomputable scoped instance instNormedSpaceIte (𝕜 : Type*) (U V : Type u) (p : Prop)
    [inst : Decidable p] [NormedField 𝕜] [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace 𝕜 U] [NormedSpace 𝕜 V] : NormedSpace 𝕜 (if p then V else U) :=
  match inst with | isTrue _ => ‹NormedSpace 𝕜 V› | isFalse _ => ‹NormedSpace 𝕜 U›

/-- Completeness instance on `if p then V else U`. -/
scoped instance instCompleteSpaceIte (U V : Type u) (p : Prop)
    [inst : Decidable p] [NormedAddCommGroup U] [NormedAddCommGroup V]
    [CompleteSpace U] [CompleteSpace V] : CompleteSpace (if p then V else U) :=
  match inst with | isTrue _ => ‹CompleteSpace V› | isFalse _ => ‹CompleteSpace U›

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U V : Type u} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Dependent branch selection producing a value of type `if p then V else U` without casts. -/
def iteFactorVal {U V : Type u} (p : Prop) [inst : Decidable p] (a : p → V) (b : ¬ p → U) :
    if p then V else U := match inst with | isTrue h => a h | isFalse h => b h

/-- Unfolding lemma for `PaperLib.LinearPMap.iteFactorVal`. -/
theorem iteFactorVal_def {U V : Type u} (p : Prop) [inst : Decidable p] (a : p → V)
    (b : ¬ p → U) :
    iteFactorVal p a b = match inst with | isTrue h => a h | isFalse h => b h := by rfl

/-- Partial linear map selecting `T : U →ₗ.[𝕜] V` on `p` and `id : U →ₗ.[𝕜] U` on `¬ p`. -/
def iteFactorOp (p : Prop) [inst : Decidable p] (T : U →ₗ.[𝕜] V) : U →ₗ.[𝕜] (if p then V else U) :=
  match inst with | isTrue _ => T | isFalse _ => LinearMap.id.toPMap ⊤

/-- Unfolding lemma for `PaperLib.LinearPMap.iteFactorOp`. -/
theorem iteFactorOp_def (p : Prop) [inst : Decidable p] (T : U →ₗ.[𝕜] V) :
    iteFactorOp p T = match inst with | isTrue _ => T | isFalse _ => LinearMap.id.toPMap ⊤ := by rfl

/-- Finite-family completed injective tensor operator acting as `T` on `S` and `id` off `S`. -/
def piInjTensorSubset (T : U →ₗ.[𝕜] V) (S : Finset ι) :
    CompletedPiInjectiveTensor 𝕜 (fun _ : ι ↦ U) →ₗ.[𝕜]
      CompletedPiInjectiveTensor 𝕜 (fun i ↦ if i ∈ S then V else U) :=
  piInjTensor fun i ↦ iteFactorOp (i ∈ S) T

/-- Definitional unfolding of `PaperLib.LinearPMap.piInjTensorSubset`. -/
theorem piInjTensorSubset_def (T : U →ₗ.[𝕜] V) (S : Finset ι) :
    piInjTensorSubset T S = piInjTensor fun i ↦ iteFactorOp (i ∈ S) T := by rfl

private lemma iteFactorOp_isClosable (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    (hTc : T.IsClosable) : (iteFactorOp p T).IsClosable := by
  cases inst with | isTrue _ => exact hTc | isFalse _ => exact (isClosed_id_toPMap U).isClosable

private lemma dense_iteFactorOp_domain (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    (hT : Dense (T.domain : Set U)) : Dense ((iteFactorOp p T).domain : Set U) := by
  cases inst with | isTrue _ => exact hT | isFalse _ => exact dense_id_toPMap_domain U

/-- Closability of `piInjTensorSubset T S` for closable densely defined `T` on Banach spaces. -/
theorem piInjTensorSubset_isClosable [CompleteSpace U] [CompleteSpace V]
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U)) (S : Finset ι) :
    (piInjTensorSubset T S).IsClosable :=
  piInjTensorSubset_def T S ▸ piInjTensor_isClosable
    (fun i ↦ iteFactorOp_isClosable (i ∈ S) hTc) (fun i ↦ dense_iteFactorOp_domain (i ∈ S) hT)

/-- Closedness of `(piInjTensorSubset T S).closure`. -/
theorem piInjTensorSubset_closure_isClosed [CompleteSpace U] [CompleteSpace V]
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U)) (S : Finset ι) :
    (piInjTensorSubset T S).closure.IsClosed :=
  (piInjTensorSubset_isClosable hTc hT S).closure_isClosed

/-- Density of `(piInjTensorSubset T S).domain` when `T` is densely defined. -/
theorem dense_piInjTensorSubset_domain {T : U →ₗ.[𝕜] V} (hT : Dense (T.domain : Set U))
    (S : Finset ι) :
    Dense ((piInjTensorSubset T S).domain :
      Set (CompletedPiInjectiveTensor 𝕜 (fun _ : ι ↦ U))) :=
  piInjTensorSubset_def T S ▸ dense_piInjTensor_domain fun i ↦ dense_iteFactorOp_domain (i ∈ S) hT

/-- Density of `(piInjTensorSubset T S).closure.domain` when `T` is densely defined. -/
theorem dense_piInjTensorSubset_closure_domain {T : U →ₗ.[𝕜] V} (hT : Dense (T.domain : Set U))
    (S : Finset ι) :
    Dense ((piInjTensorSubset T S).closure.domain :
      Set (CompletedPiInjectiveTensor 𝕜 (fun _ : ι ↦ U))) :=
  (dense_piInjTensorSubset_domain hT S).mono (piInjTensorSubset T S).le_closure.1

private lemma mem_iteFactorOp_domain (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    {x : U} (hx : p → x ∈ T.domain) : x ∈ (iteFactorOp p T).domain := by
  cases inst with | isTrue h => exact hx h | isFalse _ => exact Submodule.mem_top

private lemma iteFactorOp_apply_eq (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    {x : U} (hx : p → x ∈ T.domain) : iteFactorOp p T ⟨x, mem_iteFactorOp_domain p hx⟩ =
      iteFactorVal p (fun h ↦ T ⟨x, hx h⟩) (fun _ ↦ x) := by
  cases inst with | isTrue _ => rfl | isFalse _ => rfl

/-- Pure tensors `tprodL 𝕜 _ x` with `∀ i ∈ S, x i ∈ T.domain` lie in
`(piInjTensorSubset T S).domain`. -/
theorem tprodL_mem_piInjTensorSubset_domain {T : U →ₗ.[𝕜] V} (S : Finset ι)
    {x : ∀ _ : ι, U} (hx : ∀ i ∈ S, x i ∈ T.domain) :
    tprodL 𝕜 (fun _ : ι ↦ U) x ∈ (piInjTensorSubset T S).domain :=
  piInjTensorSubset_def T S ▸ tprodL_mem_piInjTensor_domain fun i ↦
    ⟨x i, mem_iteFactorOp_domain (i ∈ S) (hx i)⟩

/-- Evaluation of `piInjTensorSubset T S` on a pure tensor `tprodL 𝕜 _ x`. -/
theorem piInjTensorSubset_tprodL {T : U →ₗ.[𝕜] V} (S : Finset ι)
    {x : ∀ _ : ι, U} (hx : ∀ i ∈ S, x i ∈ T.domain)
    (hw : tprodL 𝕜 (fun _ : ι ↦ U) x ∈ (piInjTensorSubset T S).domain :=
      tprodL_mem_piInjTensorSubset_domain S hx) :
    piInjTensorSubset T S ⟨tprodL 𝕜 (fun _ : ι ↦ U) x, hw⟩ =
      tprodL 𝕜 (fun i ↦ if i ∈ S then V else U)
        (fun i ↦ iteFactorVal (i ∈ S) (fun hi ↦ T ⟨x i, hx i hi⟩) (fun _ ↦ x i)) := by
  revert hw; rw [piInjTensorSubset_def]; intro hw
  rw [show (⟨tprodL 𝕜 _ x, hw⟩ : (piInjTensor fun i ↦ iteFactorOp (i ∈ S) T).domain) =
      ⟨tprodL 𝕜 _ (fun i ↦ ((⟨x i, mem_iteFactorOp_domain (i ∈ S) (hx i)⟩ :
        (iteFactorOp (i ∈ S) T).domain) : U)), hw⟩ from rfl,
    piInjTensor_tprodL (fun i ↦ ⟨x i, mem_iteFactorOp_domain (i ∈ S) (hx i)⟩)]
  exact congrArg (tprodL 𝕜 _) (funext fun i ↦ iteFactorOp_apply_eq (i ∈ S) (hx i))

private lemma mem_iteFactorOp_closure_domain (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    {x : U} (hx : p → x ∈ T.closure.domain) : x ∈ (iteFactorOp p T).closure.domain := by
  cases inst with
  | isTrue h => exact hx h
  | isFalse _ => exact (LinearMap.id.toPMap (⊤ : Submodule 𝕜 U)).le_closure.1 Submodule.mem_top

private lemma iteFactorOp_closure_apply_eq (p : Prop) [inst : Decidable p] {T : U →ₗ.[𝕜] V}
    {x : U} (hx : p → x ∈ T.closure.domain) :
    (iteFactorOp p T).closure ⟨x, mem_iteFactorOp_closure_domain p hx⟩ =
      iteFactorVal p (fun h ↦ T.closure ⟨x, hx h⟩) (fun _ ↦ x) := by
  cases inst with | isTrue _ => rfl | isFalse _ => exact closure_id_toPMap_apply U ⟨x, _⟩

/-- Pure tensors `tprodL 𝕜 _ x` with `∀ i ∈ S, x i ∈ T.closure.domain` lie in
`(piInjTensorSubset T S).closure.domain`. -/
theorem tprodL_mem_piInjTensorSubset_closure_domain [CompleteSpace U] [CompleteSpace V]
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U)) (S : Finset ι)
    {x : ∀ _ : ι, U} (hx : ∀ i ∈ S, x i ∈ T.closure.domain) :
    tprodL 𝕜 (fun _ : ι ↦ U) x ∈ (piInjTensorSubset T S).closure.domain :=
  piInjTensorSubset_def T S ▸ tprodL_mem_piInjTensor_closure_domain
    (fun i ↦ iteFactorOp_isClosable (i ∈ S) hTc) (fun i ↦ dense_iteFactorOp_domain (i ∈ S) hT)
    fun i ↦ ⟨x i, mem_iteFactorOp_closure_domain (i ∈ S) (hx i)⟩

/-- Evaluation of `(piInjTensorSubset T S).closure` on a pure tensor `tprodL 𝕜 _ x`. -/
theorem piInjTensorSubset_closure_tprodL [CompleteSpace U] [CompleteSpace V]
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U)) (S : Finset ι)
    {x : ∀ _ : ι, U} (hx : ∀ i ∈ S, x i ∈ T.closure.domain)
    (hw : tprodL 𝕜 (fun _ : ι ↦ U) x ∈ (piInjTensorSubset T S).closure.domain :=
      tprodL_mem_piInjTensorSubset_closure_domain hTc hT S hx) :
    (piInjTensorSubset T S).closure ⟨tprodL 𝕜 (fun _ : ι ↦ U) x, hw⟩ =
      tprodL 𝕜 (fun i ↦ if i ∈ S then V else U)
        (fun i ↦ iteFactorVal (i ∈ S) (fun hi ↦ T.closure ⟨x i, hx i hi⟩) (fun _ ↦ x i)) := by
  revert hw; rw [piInjTensorSubset_def]; intro hw
  rw [show (⟨tprodL 𝕜 _ x, hw⟩ :
      (piInjTensor fun i ↦ iteFactorOp (i ∈ S) T).closure.domain) =
      ⟨tprodL 𝕜 _ (fun i ↦ ((⟨x i, mem_iteFactorOp_closure_domain (i ∈ S) (hx i)⟩ :
        (iteFactorOp (i ∈ S) T).closure.domain) : U)), hw⟩ from rfl,
    piInjTensor_closure_tprodL (fun i ↦ iteFactorOp_isClosable (i ∈ S) hTc)
      (fun i ↦ dense_iteFactorOp_domain (i ∈ S) hT)
      (fun i ↦ ⟨x i, mem_iteFactorOp_closure_domain (i ∈ S) (hx i)⟩)]
  exact congrArg (tprodL 𝕜 _) (funext fun i ↦ iteFactorOp_closure_apply_eq (i ∈ S) (hx i))

end PiSubset

section PartitionAssemble

open CompletedPiInjectiveTensor

universe u v

private noncomputable def updatePartCLM (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    {E : Fin n → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (P : Finpartition (Finset.univ : Finset (Fin n))) [DecidableEq P.parts]
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun i : S.1 ↦ E i.1)) (S₀ : P.parts) :
    CompletedPiInjectiveTensor 𝕜 (fun i : S₀.1 ↦ E i.1) →L[𝕜] CompletedPiInjectiveTensor 𝕜 E where
  toFun z := partitionAssemble P (Function.update w S₀ z)
  map_add' z₁ z₂ := (partitionAssemble P).map_update_add w S₀ z₁ z₂
  map_smul' c z := (partitionAssemble P).map_update_smul w S₀ c z
  cont := (partitionAssemble P).cont.comp (continuous_pi fun S ↦ by
    by_cases hSS₀ : S = S₀
    · subst hSS₀; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hSS₀] using continuous_const)

variable {𝕜 : Type*} [RCLike 𝕜] {U : Type u} {V : Type v}
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

private lemma partitionAssemble_graph_aux
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U))
    {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ U))
    (y : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ V))
    (hwy : ∀ S : P.parts, (w S, y S) ∈ (piInjTensor (fun _ : S.1 ↦ T)).closure.graph) :
    (partitionAssemble P w, partitionAssemble P y) ∈
      (piInjTensor (fun _ : Fin n ↦ T)).closure.graph := by
  classical
  let G := (piInjTensor (fun _ : Fin n ↦ T)).closure.graph
  have hG : _root_.IsClosed (G : Set (CompletedPiInjectiveTensor 𝕜 (fun _ : Fin n ↦ U) ×
      CompletedPiInjectiveTensor 𝕜 (fun _ : Fin n ↦ V))) :=
    piInjTensor_closure_isClosed (fun _ ↦ hTc) (fun _ ↦ hT)
  suffices ∀ (s : Finset P.parts)
      (w' : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ U))
      (y' : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ V)),
      (∀ S ∈ s, (w' S, y' S) ∈ (piInjTensor (fun _ : S.1 ↦ T)).closure.graph) →
      (∀ S, S ∉ s → ∃ x : ∀ _ : S.1, T.domain,
        w' S = tprodL 𝕜 (fun _ : S.1 ↦ U) (fun i ↦ (x i : U)) ∧
        y' S = tprodL 𝕜 (fun _ : S.1 ↦ V) (fun i ↦ T (x i))) →
      (partitionAssemble P w', partitionAssemble P y') ∈ G from
    this Finset.univ w y (fun S _ ↦ hwy S) fun S hS ↦ absurd (Finset.mem_univ S) hS
  intro s; induction s using Finset.induction with
  | empty =>
    intro w' y' _ hprod; choose x hx using fun S ↦ hprod S (Finset.notMem_empty S)
    let xFull : ∀ _ : Fin n, T.domain := fun i ↦
      x ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ ⟨i, P.mem_part (Finset.mem_univ i)⟩
    have hx_part : ∀ (S : P.parts) (i : S.1), xFull i.1 = x S i := fun S i ↦ by
      have heq : ∀ {S₁ S₂ : P.parts}, S₁ = S₂ →
          ∀ (hi₁ : i.1 ∈ S₁.1) (hi₂ : i.1 ∈ S₂.1), x S₁ ⟨i.1, hi₁⟩ = x S₂ ⟨i.1, hi₂⟩ := by
        rintro S₁ S₂ rfl _ _; rfl
      exact heq (Subtype.ext (P.part_eq_of_mem S.2 i.2)) _ i.2
    rw [show partitionAssemble P w' = tprodL 𝕜 (fun _ : Fin n ↦ U) (fun i ↦ (xFull i : U)) from by
        rw [show w' = fun S : P.parts ↦ tprodL 𝕜 (fun _ : S.1 ↦ U) (fun i ↦ (xFull i.1 : U)) from by
          ext S : 1; rw [(hx S).1]
          exact congrArg (tprodL 𝕜 _) (funext fun i ↦ congrArg Subtype.val (hx_part S i).symm),
          partitionAssemble_tprodL (E := fun _ : Fin n ↦ U) P (fun i ↦ (xFull i : U))],
      show partitionAssemble P y' = tprodL 𝕜 (fun _ : Fin n ↦ V) (fun i ↦ T (xFull i)) from by
        rw [show y' = fun S : P.parts ↦ tprodL 𝕜 (fun _ : S.1 ↦ V) (fun i ↦ T (xFull i.1)) from by
          ext S : 1; rw [(hx S).2]
          exact congrArg (tprodL 𝕜 _) (funext fun i ↦ congrArg (T ·) (hx_part S i).symm),
          partitionAssemble_tprodL (E := fun _ : Fin n ↦ V) P (fun i ↦ T (xFull i))]]
    exact _root_.LinearPMap.le_graph_of_le (piInjTensor (fun _ : Fin n ↦ T)).le_closure
      (by rw [piInjTensor_graph, piInjTensorGraph_def]; exact Submodule.subset_span ⟨xFull, rfl⟩)
  | insert S₀ s _ ih =>
    intro w' y' hmem hprod
    let Φ := (updatePartCLM 𝕜 (E := fun _ : Fin n ↦ U) P w' S₀).prodMap
      (updatePartCLM 𝕜 (E := fun _ : Fin n ↦ V) P y' S₀)
    have hspan : piInjTensorGraph (fun _ : S₀.1 ↦ T) ≤ G.comap Φ.toLinearMap := by
      rw [piInjTensorGraph_def, Submodule.span_le]; rintro _ ⟨x₀, rfl⟩
      refine ih (Function.update w' S₀ (tprodL 𝕜 (fun _ : S₀.1 ↦ U) (fun i ↦ (x₀ i : U))))
        (Function.update y' S₀ (tprodL 𝕜 (fun _ : S₀.1 ↦ V) (fun i ↦ T (x₀ i))))
        (fun S hS ↦ ?_) (fun S hS ↦ ?_)
      · have hne : S ≠ S₀ := fun h ↦ by subst h; exact ‹S ∉ s› hS
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hmem S (Finset.mem_insert_of_mem hS)
      · by_cases hSS₀ : S = S₀
        · subst hSS₀; exact ⟨x₀, Function.update_self _ _ _, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hSS₀, Function.update_of_ne hSS₀]
          exact hprod S fun hm ↦ (Finset.mem_insert.mp hm).elim hSS₀ hS
    have hcl : (piInjTensor (fun _ : S₀.1 ↦ T)).closure.graph ≤ G.comap Φ.toLinearMap := by
      rw [← (piInjTensor_isClosable (fun _ : S₀.1 ↦ hTc)
        (fun _ : S₀.1 ↦ hT)).graph_closure_eq_closure_graph, piInjTensor_graph]
      exact Submodule.topologicalClosure_minimal _ hspan (hG.preimage Φ.continuous)
    have hp := hcl (hmem S₀ (Finset.mem_insert_self S₀ s))
    change (updatePartCLM 𝕜 (E := fun _ : Fin n ↦ U) P w' S₀ (w' S₀),
      updatePartCLM 𝕜 (E := fun _ : Fin n ↦ V) P y' S₀ (y' S₀)) ∈ G at hp
    simpa only [updatePartCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Function.update_eq_self] using hp

/-- **Partition-assembly domain compatibility** across independent universes `U : Type u` and
`V : Type v`. -/
theorem partitionAssemble_mem_piInjTensor_closure_domain
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U))
    {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ U))
    (hw : ∀ S : P.parts, w S ∈ (piInjTensor (fun _ : S.1 ↦ T)).closure.domain) :
    partitionAssemble P w ∈ (piInjTensor (fun _ : Fin n ↦ T)).closure.domain :=
  _root_.LinearPMap.mem_domain_of_mem_graph <| partitionAssemble_graph_aux hTc hT P w
    (fun S ↦ (piInjTensor (fun _ : S.1 ↦ T)).closure ⟨w S, hw S⟩)
    fun S ↦ (piInjTensor (fun _ : S.1 ↦ T)).closure.mem_graph ⟨w S, hw S⟩

/-- **Partition-assembly commutation** across independent universes `U : Type u` and `V : Type v`:
`(piInjTensor (fun _ : Fin n ↦ T)).closure` commutes with `partitionAssemble P`. -/
theorem piInjTensor_closure_partitionAssemble
    {T : U →ₗ.[𝕜] V} (hTc : T.IsClosable) (hT : Dense (T.domain : Set U))
    {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : ∀ S : P.parts, CompletedPiInjectiveTensor 𝕜 (fun _ : S.1 ↦ U))
    (hw : ∀ S : P.parts, w S ∈ (piInjTensor (fun _ : S.1 ↦ T)).closure.domain)
    (h_mem : partitionAssemble P w ∈ (piInjTensor (fun _ : Fin n ↦ T)).closure.domain :=
      partitionAssemble_mem_piInjTensor_closure_domain hTc hT P w hw) :
    (piInjTensor (fun _ : Fin n ↦ T)).closure ⟨partitionAssemble P w, h_mem⟩ =
      partitionAssemble P (fun S ↦ (piInjTensor (fun _ : S.1 ↦ T)).closure ⟨w S, hw S⟩) :=
  ((_root_.LinearPMap.image_iff _).mpr <| partitionAssemble_graph_aux hTc hT P w
    (fun S ↦ (piInjTensor (fun _ : S.1 ↦ T)).closure ⟨w S, hw S⟩)
    fun S ↦ (piInjTensor (fun _ : S.1 ↦ T)).closure.mem_graph ⟨w S, hw S⟩).symm

end PartitionAssemble

/-! ## Bochner integrability of `tmulL` and `tprodL` under `MemLp` -/

section Integrability

open PaperLib.CompletedInjectiveTensor CompletedPiInjectiveTensor

/-- If `u : α → E` and `v : α → F` both lie in `L²(μ)`, `ω ↦ tmulL (u ω) (v ω)` is integrable. -/
theorem integrable_tmulL_of_memLp {α 𝕜 E F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u : α → E} {v : α → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ tmulL (𝕜 := 𝕜) (u ω) (v ω)) μ :=
  memLp_one_iff_integrable.mp <|
    (tmulL (𝕜 := 𝕜) (E := E) (F := F)).memLp_of_bilin 1 hu hv

/-- For a finite measure `μ` and `u i ∈ L^{|ι|}(μ)`, `ω ↦ tprodL 𝕜 E (fun i ↦ u i ω)` is
integrable. -/
theorem integrable_tprodL_of_memLp {α 𝕜 ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] [RCLike 𝕜] [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {u : ∀ i, α → E i} (hu : ∀ i, MemLp (u i) (Fintype.card ι) μ) :
    Integrable (fun ω ↦ tprodL 𝕜 E (fun i ↦ u i ω)) μ := by
  by_cases h0 : Fintype.card ι = 0
  · let : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hconst : (fun ω ↦ tprodL 𝕜 E (fun i ↦ u i ω)) = fun _ ↦ tprodL 𝕜 E isEmptyElim := by
      ext ω; exact congrArg (tprodL 𝕜 E) (funext isEmptyElim)
    rw [hconst]; exact integrable_const _
  · have hmeas : AEStronglyMeasurable (fun ω ↦ tprodL 𝕜 E (fun i ↦ u i ω)) μ := by
      let v : ∀ i, α → E i := fun i ↦ (hu i).aestronglyMeasurable.mk (u i)
      have hv_str : ∀ i, StronglyMeasurable (v i) :=
        fun i ↦ (hu i).aestronglyMeasurable.stronglyMeasurable_mk
      let sf : ℕ → SimpleFunc α (∀ i, E i) := fun n ↦
        { toFun := fun ω i ↦ (hv_str i).approx n ω
          measurableSet_fiber' := fun y ↦ by
            rw [show (fun ω i ↦ (hv_str i).approx n ω) ⁻¹' {y} =
                ⋂ i : ι, {ω | (hv_str i).approx n ω = y i} from by ext ω; simp [funext_iff]]
            exact MeasurableSet.iInter fun i ↦ ((hv_str i).approx n).measurableSet_fiber (y i)
          finite_range' := (Set.Finite.pi' fun i ↦ ((hv_str i).approx n).finite_range).subset
            fun y hy ↦ by rcases hy with ⟨ω, rfl⟩; exact fun i ↦ ⟨ω, rfl⟩ }
      have h_ae : (fun ω ↦ tprodL 𝕜 E (fun i ↦ v i ω)) =ᵐ[μ]
          fun ω ↦ tprodL 𝕜 E (fun i ↦ u i ω) := by
        have hall : ∀ᵐ ω ∂μ, ∀ i, v i ω = u i ω :=
          ae_all_iff.mpr fun i ↦ (hu i).aestronglyMeasurable.ae_eq_mk.symm
        filter_upwards [hall] with ω hω; simp [funext hω]
      have hv_pi : StronglyMeasurable (fun ω i ↦ v i ω) :=
        ⟨sf, fun ω ↦ tendsto_pi_nhds.mpr fun i ↦ (hv_str i).tendsto_approx ω⟩
      exact ((tprodL 𝕜 E).cont.comp_stronglyMeasurable hv_pi).aestronglyMeasurable.congr h_ae
    have hnorm_mem : MemLp (fun ω ↦ ∏ i : ι, ‖u i ω‖) 1 μ := by
      have hexp : (∑ _i : ι, ((Fintype.card ι : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _), inv_one]
      simpa only [hexp] using MemLp.fun_prod (μ := μ) (s := Finset.univ)
        (f := fun i ω ↦ ‖u i ω‖) (p := fun _ ↦ (Fintype.card ι : ℝ≥0∞)) fun i _ ↦ (hu i).norm
    have heq_norm : eLpNorm (fun ω ↦ tprodL 𝕜 E (fun i ↦ u i ω)) 1 μ =
        eLpNorm (fun ω ↦ ∏ i : ι, ‖u i ω‖) 1 μ := by
      refine eLpNorm_congr_norm_ae hmeas hnorm_mem.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [norm_tprodL_apply, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (u i ω))]
    exact memLp_one_iff_integrable.mp (by rw [MemLp, heq_norm]; exact hnorm_mem.eLpNorm_lt_top)

end Integrability

/-! ## Concrete `[Nontrivial]` infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses and sharpness -/

section Witnesses

open PaperLib.CompletedInjectiveTensor CompletedPiInjectiveTensor

private lemma nontrivial_lp_two_real : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h; simp [lp.single_apply] at h0⟩⟩

private lemma natSuccMul_single_smul (k : ℕ) :
    natSuccMul ℝ ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1, single_mem_natSuccMul_domain ℝ k 1⟩ =
      ((k : ℝ) + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 := by
  rw [natSuccMul_single, mul_one]; ext m
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem natSuccMul_injTensorLeft_injTensorRight_witness (n m : ℕ) :
    let ℓ2 := lp (fun _ : ℕ ↦ ℝ) 2
    let e : ℕ → ℓ2 := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
    let L := injTensorLeft (natSuccMul ℝ) ℓ2
    let R := injTensorRight ℓ2 (natSuccMul ℝ)
    Nontrivial ℓ2 ∧ tmulL (𝕜 := ℝ) (e n) (e m) ≠ 0 ∧ L.IsClosable ∧ R.IsClosable ∧
      ∃ (hL₁ : tmulL (𝕜 := ℝ) (e n) (e m) ∈ L.closure.domain)
        (hR₂ : L.closure ⟨tmulL (𝕜 := ℝ) (e n) (e m), hL₁⟩ ∈ R.closure.domain)
        (hR₁ : tmulL (𝕜 := ℝ) (e n) (e m) ∈ R.closure.domain)
        (hL₂ : R.closure ⟨tmulL (𝕜 := ℝ) (e n) (e m), hR₁⟩ ∈ L.closure.domain),
        R.closure ⟨L.closure ⟨tmulL (𝕜 := ℝ) (e n) (e m), hL₁⟩, hR₂⟩ =
          L.closure ⟨R.closure ⟨tmulL (𝕜 := ℝ) (e n) (e m), hR₁⟩, hL₂⟩ ∧
        R.closure ⟨L.closure ⟨tmulL (𝕜 := ℝ) (e n) (e m), hL₁⟩, hR₂⟩ =
          (((n : ℝ) + 1) * ((m : ℝ) + 1)) • tmulL (𝕜 := ℝ) (e n) (e m) := by
  intro ℓ2 e L R
  have hne : tmulL (𝕜 := ℝ) (e n) (e m) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖tmulL (𝕜 := ℝ) (e n) (e m)‖ = 1 := by
      simp [norm_tmulL_apply, e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hTc := (isClosed_natSuccMul ℝ).isClosable
  have hT : Dense ((natSuccMul ℝ).domain : Set ℓ2) := dense_natSuccMul_domain ℝ
  have hres := injTensorLeft_closure_injTensorRight_closure_tmulL
    (⟨e n, single_mem_natSuccMul_domain ℝ n 1⟩ : (natSuccMul ℝ).domain)
    (⟨e m, single_mem_natSuccMul_domain ℝ m 1⟩ : (natSuccMul ℝ).domain)
  dsimp only at hres; obtain ⟨hL₁, hR₂, hR₁, hL₂, hcomm, heval⟩ := hres
  have hscale : tmulL (𝕜 := ℝ) (natSuccMul ℝ ⟨e n, single_mem_natSuccMul_domain ℝ n 1⟩)
      (natSuccMul ℝ ⟨e m, single_mem_natSuccMul_domain ℝ m 1⟩) =
      (((n : ℝ) + 1) * ((m : ℝ) + 1)) • tmulL (𝕜 := ℝ) (e n) (e m) := by
    rw [natSuccMul_single_smul n, natSuccMul_single_smul m, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, _root_.smul_apply, smul_smul, mul_comm ((m : ℝ) + 1)]
  exact ⟨nontrivial_lp_two_real, hne, injTensorLeft_isClosable (E₂ := lp (fun _ : ℕ ↦ ℝ) 2) hTc hT,
    injTensorRight_isClosable (E₁ := lp (fun _ : ℕ ↦ ℝ) 2) hTc hT,
    hL₁, hR₂, hR₁, hL₂, hcomm, heval.trans hscale⟩

private theorem natSuccMul_piInjTensor_closure_partitionAssemble_witness (n m : ℕ) :
    let ℓ2 := lp (fun _ : ℕ ↦ ℝ) 2
    let e : ℕ → ℓ2 := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
    let P : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
    let x : Fin 2 → ℓ2 := ![e n, e m]
    let w : ∀ S : P.parts, CompletedPiInjectiveTensor ℝ (fun _ : S.1 ↦ ℓ2) :=
      fun S ↦ tprodL ℝ (fun _ : S.1 ↦ ℓ2) (fun i ↦ x i.1)
    tprodL ℝ (fun _ : Fin 2 ↦ ℓ2) x ≠ 0 ∧
      (∀ S : P.parts, w S ∈ (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).closure.domain) ∧
      ∃ h_mem : partitionAssemble P w ∈
          (piInjTensor (fun _ : Fin 2 ↦ natSuccMul ℝ)).closure.domain,
        (piInjTensor (fun _ : Fin 2 ↦ natSuccMul ℝ)).closure ⟨partitionAssemble P w, h_mem⟩ =
          (((n : ℝ) + 1) * ((m : ℝ) + 1)) • tprodL ℝ (fun _ : Fin 2 ↦ ℓ2) x := by
  intro ℓ2 e P x w
  have hx_ne : tprodL ℝ (fun _ : Fin 2 ↦ ℓ2) x ≠ 0 := fun h0 ↦ by
    have hnorm : ‖tprodL ℝ (fun _ : Fin 2 ↦ ℓ2) x‖ = 1 := by
      rw [norm_tprodL_apply, Fin.prod_univ_two]
      simp [x, e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hTc := (isClosed_natSuccMul ℝ).isClosable
  have hT : Dense ((natSuccMul ℝ).domain : Set ℓ2) := dense_natSuccMul_domain ℝ
  have hx_dom : ∀ i : Fin 2, x i ∈ (natSuccMul ℝ).domain := fun i ↦ by
    fin_cases i
    · exact single_mem_natSuccMul_domain ℝ n 1
    · exact single_mem_natSuccMul_domain ℝ m 1
  have hw : ∀ S : P.parts, w S ∈ (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).closure.domain :=
    fun S ↦ (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).le_closure.1
      (tprodL_mem_piInjTensor_domain fun (i : S.1) ↦ ⟨x i.1, hx_dom i.1⟩)
  have h_mem := partitionAssemble_mem_piInjTensor_closure_domain hTc hT P w hw
  have heval_rhs : partitionAssemble P
      (fun S ↦ (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).closure ⟨w S, hw S⟩) =
      (((n : ℝ) + 1) * ((m : ℝ) + 1)) • tprodL ℝ (fun _ : Fin 2 ↦ ℓ2) x := by
    rw [show (fun S : P.parts ↦
        (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).closure ⟨w S, hw S⟩) =
        fun S : P.parts ↦
          tprodL ℝ (fun _ : S.1 ↦ ℓ2) (fun i ↦ natSuccMul ℝ ⟨x i.1, hx_dom i.1⟩) from
      funext fun S ↦ by rw [← (piInjTensor (fun _ : S.1 ↦ natSuccMul ℝ)).le_closure.2
        (x := ⟨_, tprodL_mem_piInjTensor_domain fun (i : S.1) ↦ ⟨x i.1, hx_dom i.1⟩⟩) rfl,
        piInjTensor_tprodL (fun (i : S.1) ↦ (⟨x i.1, hx_dom i.1⟩ : (natSuccMul ℝ).domain))],
      partitionAssemble_tprodL (E := fun _ : Fin 2 ↦ ℓ2) P (fun i ↦ natSuccMul ℝ ⟨x i, hx_dom i⟩)]
    have hfun : (fun i : Fin 2 ↦ natSuccMul ℝ ⟨x i, hx_dom i⟩) =
        fun i : Fin 2 ↦ (if i = 0 then (n : ℝ) + 1 else (m : ℝ) + 1) • x i := by
      funext i; fin_cases i <;> [exact natSuccMul_single_smul n; exact natSuccMul_single_smul m]
    rw [hfun, (tprodL ℝ (fun _ : Fin 2 ↦ ℓ2)).map_smul_univ]; simp [Fin.prod_univ_two]
  exact ⟨hx_ne, hw, h_mem,
    (piInjTensor_closure_partitionAssemble hTc hT P w hw h_mem).trans heval_rhs⟩

/-- Submodule of finitely supported sequences in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def finSuppSeqSubmodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | Set.Finite {n : ℕ | x n ≠ 0}}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun n hn ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at hn ⊢
    by_contra hboth; push Not at hboth; exact hn (by simp [hboth.1, hboth.2])
  smul_mem' c x hx := hx.subset fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn ⊢
    exact right_ne_zero_of_mul hn

/-- Set-level unfolding of `PaperLib.LinearPMap.finSuppSeqSubmodule`. -/
theorem finSuppSeqSubmodule_def :
    (finSuppSeqSubmodule : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = {x | Set.Finite {n : ℕ | x n ≠ 0}} := by
  rfl

/-- Membership characterization for `PaperLib.LinearPMap.finSuppSeqSubmodule`. -/
@[simp, grind =]
theorem mem_finSuppSeqSubmodule_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ finSuppSeqSubmodule ↔ Set.Finite {n : ℕ | x n ≠ 0} := by exact Iff.rfl

/-- Concrete non-closable densely defined operator `x ↦ (∑' n, x n) • e₀` on finitely supported
sequences in `ℓ²(ℕ, ℝ)`. -/
def finSuppSumOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  domain := finSuppSeqSubmodule
  toFun :=
    { toFun x := (∑' n : ℕ, (x : lp (fun _ : ℕ ↦ ℝ) 2) n) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
      map_add' x y := by
        have htsum := (summable_of_hasFiniteSupport (L := SummationFilter.unconditional ℕ)
          x.2).tsum_add (summable_of_hasFiniteSupport (L := SummationFilter.unconditional ℕ) y.2)
        rw [show (fun n : ℕ ↦ ((x + y : finSuppSeqSubmodule) : lp (fun _ : ℕ ↦ ℝ) 2) n) =
          fun n : ℕ ↦ (x : lp (fun _ : ℕ ↦ ℝ) 2) n + (y : lp (fun _ : ℕ ↦ ℝ) 2) n from
            funext fun n ↦ by simp [Submodule.coe_add], htsum, add_smul]
      map_smul' c x := by
        rw [show (fun n : ℕ ↦ ((c • x : finSuppSeqSubmodule) : lp (fun _ : ℕ ↦ ℝ) 2) n) =
          fun n : ℕ ↦ c * (x : lp (fun _ : ℕ ↦ ℝ) 2) n from
            funext fun n ↦ by simp [SetLike.val_smul, lp.coeFn_smul], tsum_mul_left,
          RingHom.id_apply, mul_smul] }

/-- Domain unfolding of `PaperLib.LinearPMap.finSuppSumOp`. -/
theorem finSuppSumOp_def : finSuppSumOp.domain = finSuppSeqSubmodule := by rfl

/-- Evaluation formula for `PaperLib.LinearPMap.finSuppSumOp`. -/
@[simp, grind =]
theorem finSuppSumOp_apply (x : finSuppSumOp.domain) :
    finSuppSumOp x = (∑' n : ℕ, (x : lp (fun _ : ℕ ↦ ℝ) 2) n) •
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) := by rfl

private lemma single_mem_finSuppSumOp_domain (n : ℕ) (a : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a ∈ finSuppSumOp.domain := by
  rw [finSuppSumOp_def, mem_finSuppSeqSubmodule_iff]
  exact (Set.finite_singleton n).subset fun m hm ↦ by
    by_contra hmn; exact hm (lp.single_apply_ne _ _ _ hmn)

/-- `PaperLib.LinearPMap.finSuppSumOp` is densely defined on `ℓ²(ℕ, ℝ)`. -/
theorem dense_finSuppSumOp_domain :
    Dense (finSuppSumOp.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := fun x ↦
  mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x)
    (Filter.Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun n _ ↦ single_mem_finSuppSumOp_domain n (x n))

/-- **Sharpness witness (`IsClosable` cannot be omitted).** `injTensorLeft finSuppSumOp ℓ²`
fails `IsClosable` even though `finSuppSumOp` is densely defined on `ℓ²(ℕ, ℝ)`. -/
theorem not_isClosable_finSuppSumOp_injTensorLeft :
    ¬ (injTensorLeft finSuppSumOp (lp (fun _ : ℕ ↦ ℝ) 2)).IsClosable := by
  let ℓ2 := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → ℓ2 := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
  let seq : ℕ → ℓ2 := fun k ↦ ((k : ℝ) + 1)⁻¹ • ∑ n ∈ Finset.range (k + 1), e n
  have hseq_mem : ∀ k, seq k ∈ finSuppSumOp.domain := fun k ↦
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ single_mem_finSuppSumOp_domain n 1)
  have hseq_eval_coord : ∀ k m : ℕ,
      (seq k) m = if m < k + 1 then ((k : ℝ) + 1)⁻¹ else 0 := fun k m ↦ by
    have hev : (∑ n ∈ Finset.range (k + 1), e n) m = ∑ n ∈ Finset.range (k + 1), e n m :=
      map_sum (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m) e _
    change ((k : ℝ) + 1)⁻¹ * (∑ n ∈ Finset.range (k + 1), e n) m = _; rw [hev]
    by_cases hm : m < k + 1
    · rw [ite_eq_left hm, Finset.sum_eq_single m (fun n _ hnm ↦ by simp [e, hnm.symm])
        (fun h ↦ absurd (Finset.mem_range.mpr hm) h)]; simp [e]
    · rw [ite_eq_right hm, Finset.sum_eq_zero fun n hn ↦ by
        simp [e, Pi.single_eq_of_ne (fun h : m = n ↦ hm (h ▸ Finset.mem_range.mp hn))]]; ring
  have hseq_apply : ∀ k, finSuppSumOp ⟨seq k, hseq_mem k⟩ = e 0 := fun k ↦ by
    rw [finSuppSumOp_apply, tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
      simp [hseq_eval_coord k m, Finset.mem_range.not.mp hm],
      Finset.sum_congr rfl fun m hm ↦ by
        rw [hseq_eval_coord k m, ite_eq_left (Finset.mem_range.mp hm)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (k + 1 : ℕ) * ((k : ℝ) + 1)⁻¹ = 1 by push_cast; exact mul_inv_cancel₀ (by positivity),
      one_smul]
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds 0) := by
    have hnorm_sq : ∀ k, ‖seq k‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (seq k)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h; simp_rw [Real.rpow_two] at h
      rw [h, tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
        simp [hseq_eval_coord k m, Finset.mem_range.not.mp hm],
        Finset.sum_congr rfl fun m hm ↦ by
          rw [hseq_eval_coord k m, ite_eq_left (Finset.mem_range.mp hm),
            Real.norm_of_nonneg (by positivity)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rw [sq ((k : ℝ) + 1)⁻¹, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact hsqrt.congr fun k ↦ by rw [← hnorm_sq k, Real.sqrt_sq (norm_nonneg _)]
  have hpair_tendsto : Filter.Tendsto
      (fun k : ℕ ↦ (tmulL (𝕜 := ℝ) (seq k) (e 0), tmulL (𝕜 := ℝ) (e 0) (e 0)))
      Filter.atTop (nhds (0, tmulL (𝕜 := ℝ) (e 0) (e 0))) := by
    have h1 := ((tmulL (𝕜 := ℝ) (E := ℓ2) (F := ℓ2)).flip (e 0)).continuous.continuousAt.tendsto
      |>.comp hseq_tendsto
    change Filter.Tendsto (fun k ↦ tmulL (𝕜 := ℝ) (seq k) (e 0)) Filter.atTop
      (nhds (tmulL (𝕜 := ℝ) 0 (e 0))) at h1
    rw [ContinuousLinearMap.map_zero, _root_.zero_apply] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have h0_mem : ((0 : CompletedInjectiveTensor ℝ ℓ2 ℓ2), tmulL (𝕜 := ℝ) (e 0) (e 0)) ∈
      (injTensorLeft finSuppSumOp ℓ2).graph.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hpair_tendsto (Filter.Eventually.of_forall fun k ↦ ?_)
    have hmem := tmulL_mem_injTensorLeft_domain (E₂ := ℓ2) ⟨seq k, hseq_mem k⟩ (e 0)
    exact (_root_.LinearPMap.image_iff hmem).mp
      (by rw [injTensorLeft_tmulL ⟨seq k, hseq_mem k⟩ (e 0), hseq_apply k])
  intro ⟨f', hf'⟩; rw [hf'] at h0_mem
  have hnorm : ‖tmulL (𝕜 := ℝ) (e 0) (e 0)‖ = 1 := by
    rw [norm_tmulL_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
  rw [f'.graph_fst_eq_zero_snd h0_mem rfl, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- The closability hypothesis `A.IsClosable` in `injTensorLeft_isClosable` (and
`IsClosable.injTensor_isClosable`) cannot be dropped, even for a densely defined operator on
`ℓ²(ℕ, ℝ)`. -/
theorem not_forall_dense_injTensorLeft_isClosable_without_isClosable :
    ¬ (∀ (E₁ F₁ E₂ : Type)
        [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
        [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
        [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
        (A : E₁ →ₗ.[ℝ] F₁), Dense (A.domain : Set E₁) → (injTensorLeft A E₂).IsClosable) :=
  fun h ↦ not_isClosable_finSuppSumOp_injTensorLeft <|
    h (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)
      finSuppSumOp dense_finSuppSumOp_domain

end Witnesses

end PaperLib.LinearPMap

end
