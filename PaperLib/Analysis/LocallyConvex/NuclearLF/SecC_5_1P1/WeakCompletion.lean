/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.UniformMulAction

/-!
# Grothendieck's Weak Completion and Canonical Embedding from the TVS Completion

This module formalizes Grothendieck's weak completion `(E')^*` equipped with the weak topology
`σ((E')^*, E')` (`AlgebraicDualWeak 𝕜 E`), its completeness, its identification with the separated
uniform completion of `WeakSpace 𝕜 E`, and the canonical continuous linear injection
`completionToAlgebraicDualWeak : UniformSpace.Completion E →L[𝕜] AlgebraicDualWeak 𝕜 E`, together
with sharpness witnesses on `ℓ²(ℕ; ℂ)`.

## Main declarations

- **Diamond-free uniform structures on `WeakBilin` and `WeakSpace`**:
  - `WeakBilin.instUniformSpace`, `WeakBilin.isUniformInducing_coeFn`,
    `WeakBilin.isUniformEmbedding`, `WeakBilin.instIsUniformAddGroup`,
    `WeakBilin.instUniformContinuousConstSMul`.
  - `WeakSpace.instUniformSpace`, `WeakSpace.instIsUniformAddGroup`,
    `WeakSpace.instUniformContinuousConstSMul`, `uniformContinuous_toWeakSpaceCLM`.
- **Algebraic dual of the topological dual `AlgebraicDualWeak 𝕜 E`**:
  - `StrongDual.algebraicDualPairing`, `AlgebraicDualWeak`, `AlgebraicDualWeak.ofLinear`,
    `AlgebraicDualWeak.toLinear`, `AlgebraicDualWeak.evalCLM`,
    `AlgebraicDualWeak.tendsto_iff_forall_eval`, `AlgebraicDualWeak.continuous_iff_forall_eval`,
    `AlgebraicDualWeak.withSeminorms`, and `CompleteSpace (AlgebraicDualWeak 𝕜 E)`.
- **Canonical evaluation and Grothendieck's Weak Completion Theorem**:
  - `toAlgebraicDualWeak`, `toAlgebraicDualWeak_injective`,
    `AlgebraicDualWeak.exists_eval_eq_on_finset`, `denseRange_toAlgebraicDualWeak`,
    `weakSpaceToAlgebraicDualWeak`, `denseRange_weakSpaceToAlgebraicDualWeak`,
    `isUniformEmbedding_weakSpaceToAlgebraicDualWeak`, `weakCompletionEquiv`,
    `weakCompletionUniformEquiv`.
- **Induced map from the TVS completion and sharpness witnesses**:
  - `completionToAlgebraicDualWeak`, `completionToAlgebraicDualWeak_injective`,
    `not_isInducing_toAlgebraicDualWeak_lp_two`,
    `not_isInducing_completionToAlgebraicDualWeak_lp_two`.

## Source correspondence

- Grothendieck, *Produits tensoriels topologiques et espaces nucléaires* (`[Gro-a]`);
  Section C.5.1, Remark C.5.1.9, Lemma C.4.1.2, and Remark C.4.1.3.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Uniformity

noncomputable section

/-! ### Section 1: Diamond-free `UniformSpace` on `WeakBilin B` and `WeakSpace 𝕜 E` -/

namespace WeakBilin

section UniformSemiring

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]

/-- The weak uniform structure on `WeakBilin B` induced by `(x, y) ↦ B x y : WeakBilin B → (F → 𝕜)`,
with `toTopologicalSpace` definitionally equal to `WeakBilin.instTopologicalSpace`. -/
instance instUniformSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : UniformSpace (WeakBilin B) :=
  UniformSpace.replaceTopology
    (UniformSpace.comap (fun (x : WeakBilin B) y ↦ B x y) (Pi.uniformSpace fun _ : F ↦ 𝕜)) rfl

/-- The evaluation coercion `(fun x y ↦ B x y) : WeakBilin B → (F → 𝕜)` is uniform-inducing. -/
theorem isUniformInducing_coeFn (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    IsUniformInducing (fun (x : WeakBilin B) y ↦ B x y) :=
  ⟨rfl⟩

/-- When `B` is injective, `(fun x y ↦ B x y) : WeakBilin B → (F → 𝕜)` is a uniform embedding. -/
theorem isUniformEmbedding {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} (hB : Function.Injective B) :
    IsUniformEmbedding (fun (x : WeakBilin B) y ↦ B x y) :=
  ⟨isUniformInducing_coeFn B, LinearMap.coe_injective.comp hB⟩

/-- Scalar multiplication by constants in `𝕜` is uniformly continuous on `WeakBilin B`. -/
instance instUniformContinuousConstSMul [UniformContinuousConstSMul 𝕜 𝕜]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : UniformContinuousConstSMul 𝕜 (WeakBilin B) where
  uniformContinuous_const_smul c := by
    rw [(isUniformInducing_coeFn B).uniformContinuous_iff]
    refine uniformContinuous_pi.mpr fun y ↦ ?_
    change UniformContinuous fun x : WeakBilin B ↦ B (c • x : E) y
    have hsmul : (fun x : WeakBilin B ↦ B (c • x : E) y) = fun x : WeakBilin B ↦ c • B x y := by
      ext x
      exact LinearMap.map_smul₂ B c x y
    rw [hsmul]
    exact (uniformContinuous_const_smul c).comp
      ((uniformContinuous_pi.mp (isUniformInducing_coeFn B).uniformContinuous) y)

end UniformSemiring

section UniformRing

variable {𝕜 E F : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- `WeakBilin B` is a uniform additive group whenever `𝕜` is a uniform additive group. -/
instance instIsUniformAddGroup (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : IsUniformAddGroup (WeakBilin B) := by
  let coeHom : WeakBilin B →+ (F → 𝕜) :=
    { toFun x y := B x y
      map_zero' := by
        ext y
        exact LinearMap.map_zero₂ B y
      map_add' x₁ x₂ := by
        ext y
        exact LinearMap.map_add₂ B x₁ x₂ y }
  exact (isUniformInducing_coeFn B).isUniformAddGroup coeHom

end UniformRing

end WeakBilin

namespace WeakSpace

section UniformSemiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The weak uniform structure on `WeakSpace 𝕜 E`, inherited from
`WeakBilin (topDualPairing 𝕜 E).flip` with definitionally matching topology. -/
instance instUniformSpace : UniformSpace (WeakSpace 𝕜 E) :=
  WeakBilin.instUniformSpace (topDualPairing 𝕜 E).flip

/-- Scalar multiplication by constants in `𝕜` is uniformly continuous on `WeakSpace 𝕜 E`. -/
instance instUniformContinuousConstSMul [UniformContinuousConstSMul 𝕜 𝕜] :
    UniformContinuousConstSMul 𝕜 (WeakSpace 𝕜 E) :=
  WeakBilin.instUniformContinuousConstSMul (topDualPairing 𝕜 E).flip

end UniformSemiring

section UniformRing

variable {𝕜 E : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- `WeakSpace 𝕜 E` is a uniform additive group whenever `𝕜` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (WeakSpace 𝕜 E) :=
  WeakBilin.instIsUniformAddGroup (topDualPairing 𝕜 E).flip

end UniformRing

end WeakSpace

section UniformContinuousToWeakSpace

variable (𝕜 E : Type*) [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E]

/-- The canonical continuous linear map `toWeakSpaceCLM 𝕜 E : E →L[𝕜] WeakSpace 𝕜 E` is uniformly
continuous. -/
theorem uniformContinuous_toWeakSpaceCLM : UniformContinuous (toWeakSpaceCLM 𝕜 E) :=
  (toWeakSpaceCLM 𝕜 E).uniformContinuous

end UniformContinuousToWeakSpace

/-! ### Section 2: Algebraic dual of the topological dual `AlgebraicDualWeak 𝕜 E` -/

/-- The canonical evaluation pairing `(E')^* × E' → 𝕜` between the algebraic dual
`Module.Dual 𝕜 (StrongDual 𝕜 E)` and the topological dual `StrongDual 𝕜 E`. -/
def StrongDual.algebraicDualPairing (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] :
    Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
  LinearMap.id

@[simp, grind =]
theorem StrongDual.algebraicDualPairing_apply {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (Φ : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    StrongDual.algebraicDualPairing 𝕜 E Φ φ = Φ φ :=
  rfl

/-- The algebraic dual `(E')^* = Module.Dual 𝕜 (StrongDual 𝕜 E)` of the topological dual `E'`,
endowed with Grothendieck's weak topology `σ((E')^*, E')`. -/
def AlgebraicDualWeak (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] :=
  WeakBilin (StrongDual.algebraicDualPairing 𝕜 E)

namespace AlgebraicDualWeak

section Semiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- `AlgebraicDualWeak 𝕜 E` inherits its weak `σ((E')^*, E')` topology from `WeakBilin`. -/
instance instTopologicalSpace : TopologicalSpace (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instTopologicalSpace (StrongDual.algebraicDualPairing 𝕜 E)

/-- `AlgebraicDualWeak 𝕜 E` is an additive commutative monoid. -/
instance instAddCommMonoid : AddCommMonoid (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| AddCommMonoid (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- `AlgebraicDualWeak 𝕜 E` is inhabited by the zero functional. -/
instance instInhabited : Inhabited (AlgebraicDualWeak 𝕜 E) := ⟨0⟩

/-- Scalar action on `AlgebraicDualWeak 𝕜 E` inherited from `Module.Dual 𝕜 (StrongDual 𝕜 E)`. -/
instance instSMul {R : Type*} [CommSemiring R] [Module R 𝕜] [SMulCommClass 𝕜 R 𝕜] :
    SMul R (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| SMul R (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Module structure on `AlgebraicDualWeak 𝕜 E` over any scalar semiring `R` acting compatibly on
`𝕜`. -/
instance (priority := 950) instModule' {R : Type*} [CommSemiring R] [Module R 𝕜]
    [SMulCommClass 𝕜 R 𝕜] : Module R (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| Module R (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Canonical `𝕜`-module structure on `AlgebraicDualWeak 𝕜 E`. -/
instance instModule : Module 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| Module 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Scalar tower compatibility on `AlgebraicDualWeak 𝕜 E`. -/
instance instIsScalarTower {R : Type*} [CommSemiring R] [Module R 𝕜] [SMulCommClass 𝕜 R 𝕜]
    [IsScalarTower R 𝕜 𝕜] : IsScalarTower R 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| IsScalarTower R 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Elements of `AlgebraicDualWeak 𝕜 E` coerce to functions `StrongDual 𝕜 E → 𝕜`. -/
instance instFunLike : FunLike (AlgebraicDualWeak 𝕜 E) (StrongDual 𝕜 E) 𝕜 :=
  inferInstanceAs <| FunLike (Module.Dual 𝕜 (StrongDual 𝕜 E)) (StrongDual 𝕜 E) 𝕜

/-- Elements of `AlgebraicDualWeak 𝕜 E` are `𝕜`-linear functionals on `StrongDual 𝕜 E`. -/
instance instLinearMapClass : LinearMapClass (AlgebraicDualWeak 𝕜 E) 𝕜 (StrongDual 𝕜 E) 𝕜 :=
  inferInstanceAs <| LinearMapClass (Module.Dual 𝕜 (StrongDual 𝕜 E)) 𝕜 (StrongDual 𝕜 E) 𝕜

@[ext]
theorem ext {Φ Ψ : AlgebraicDualWeak 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Φ φ = Ψ φ) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Addition is continuous on `AlgebraicDualWeak 𝕜 E`. -/
instance instContinuousAdd : ContinuousAdd (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instContinuousAdd (StrongDual.algebraicDualPairing 𝕜 E)

/-- Scalar multiplication by `𝕜` is jointly continuous on `AlgebraicDualWeak 𝕜 E`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 𝕜] : ContinuousSMul 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instContinuousSMul (StrongDual.algebraicDualPairing 𝕜 E)

/-- `AlgebraicDualWeak 𝕜 E` is Hausdorff whenever `𝕜` is Hausdorff. -/
instance instT2Space [T2Space 𝕜] : T2Space (AlgebraicDualWeak 𝕜 E) :=
  (WeakBilin.isEmbedding (B := StrongDual.algebraicDualPairing 𝕜 E) Function.injective_id).t2Space

/-- Canonical `𝕜`-linear equivalence identifying `Module.Dual 𝕜 (StrongDual 𝕜 E)` with
`AlgebraicDualWeak 𝕜 E`. -/
def ofLinear : Module.Dual 𝕜 (StrongDual 𝕜 E) ≃ₗ[𝕜] AlgebraicDualWeak 𝕜 E :=
  LinearEquiv.refl 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Canonical `𝕜`-linear equivalence forgetting the topology from `AlgebraicDualWeak 𝕜 E` to
`Module.Dual 𝕜 (StrongDual 𝕜 E)`. -/
def toLinear : AlgebraicDualWeak 𝕜 E ≃ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) :=
  ofLinear.symm

@[simp, grind =]
theorem ofLinear_apply (Φ : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    ofLinear Φ φ = Φ φ :=
  rfl

@[simp, grind =]
theorem toLinear_apply (Φ : AlgebraicDualWeak 𝕜 E) (φ : StrongDual 𝕜 E) :
    toLinear Φ φ = Φ φ :=
  rfl

@[simp]
theorem ofLinear_symm : (ofLinear (𝕜 := 𝕜) (E := E)).symm = toLinear :=
  rfl

@[simp]
theorem toLinear_symm : (toLinear (𝕜 := 𝕜) (E := E)).symm = ofLinear :=
  rfl

@[simp]
theorem toLinear_ofLinear (Φ : Module.Dual 𝕜 (StrongDual 𝕜 E)) :
    toLinear (ofLinear Φ) = Φ :=
  rfl

@[simp]
theorem ofLinear_toLinear (Φ : AlgebraicDualWeak 𝕜 E) :
    ofLinear (toLinear Φ) = Φ :=
  rfl

/-- Pointwise evaluation at `φ : StrongDual 𝕜 E` as a continuous `𝕜`-linear functional on
`AlgebraicDualWeak 𝕜 E`. -/
def evalCLM (φ : StrongDual 𝕜 E) : AlgebraicDualWeak 𝕜 E →L[𝕜] 𝕜 :=
  WeakBilin.eval (StrongDual.algebraicDualPairing 𝕜 E) φ

@[simp, grind =]
theorem evalCLM_apply (φ : StrongDual 𝕜 E) (Φ : AlgebraicDualWeak 𝕜 E) :
    evalCLM φ Φ = Φ φ :=
  rfl

/-- A filter tends to `Φ` in `AlgebraicDualWeak 𝕜 E` if and only if it tends to `Φ φ` at every
`φ : StrongDual 𝕜 E`. -/
theorem tendsto_iff_forall_eval {α : Type*} {l : Filter α} {f : α → AlgebraicDualWeak 𝕜 E}
    {Φ : AlgebraicDualWeak 𝕜 E} :
    Tendsto f l (𝓝 Φ) ↔ ∀ φ : StrongDual 𝕜 E, Tendsto (fun a ↦ f a φ) l (𝓝 (Φ φ)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto (StrongDual.algebraicDualPairing 𝕜 E)
    Function.injective_id

/-- A map into `AlgebraicDualWeak 𝕜 E` is continuous if and only if all of its compositions with
evaluation at `φ : StrongDual 𝕜 E` are continuous. -/
theorem continuous_iff_forall_eval {α : Type*} [TopologicalSpace α]
    {g : α → AlgebraicDualWeak 𝕜 E} :
    Continuous g ↔ ∀ φ : StrongDual 𝕜 E, Continuous (fun a ↦ g a φ) :=
  ⟨fun hg φ ↦ (evalCLM φ).continuous.comp hg,
    WeakBilin.continuous_of_continuous_eval (StrongDual.algebraicDualPairing 𝕜 E)⟩

end Semiring

section UniformSemiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Diamond-free `UniformSpace` instance on `AlgebraicDualWeak 𝕜 E` whose underlying topology is
definitionally `AlgebraicDualWeak.instTopologicalSpace`. -/
instance instUniformSpace : UniformSpace (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instUniformSpace (StrongDual.algebraicDualPairing 𝕜 E)

/-- Scalar multiplication by constants in `𝕜` is uniformly continuous on `AlgebraicDualWeak 𝕜 E`. -/
instance instUniformContinuousConstSMul [UniformContinuousConstSMul 𝕜 𝕜] :
    UniformContinuousConstSMul 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instUniformContinuousConstSMul (StrongDual.algebraicDualPairing 𝕜 E)

end UniformSemiring

section Ring

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Additive commutative group structure on `AlgebraicDualWeak 𝕜 E`. -/
instance instAddCommGroup : AddCommGroup (AlgebraicDualWeak 𝕜 E) :=
  inferInstanceAs <| AddCommGroup (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- `AlgebraicDualWeak 𝕜 E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instIsTopologicalAddGroup (StrongDual.algebraicDualPairing 𝕜 E)

end Ring

section UniformRing

variable {𝕜 E : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- `AlgebraicDualWeak 𝕜 E` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (AlgebraicDualWeak 𝕜 E) :=
  WeakBilin.instIsUniformAddGroup (StrongDual.algebraicDualPairing 𝕜 E)

end UniformRing

section NormedField

/-- The topology of `AlgebraicDualWeak 𝕜 E` is generated by the seminorms `Φ ↦ ‖Φ φ‖` indexed by
`φ : StrongDual 𝕜 E`. -/
theorem withSeminorms (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    WithSeminorms (fun φ : StrongDual 𝕜 E ↦ (evalCLM φ).toLinearMap.toSeminorm) :=
  LinearMap.weakBilin_withSeminorms (StrongDual.algebraicDualPairing 𝕜 E)

/-- `AlgebraicDualWeak 𝕜 E` is polynormable over `𝕜`. -/
instance instPolynormableSpace {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : PolynormableSpace 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  (withSeminorms 𝕜 E).toPolynormableSpace

end NormedField

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Over `ℝ` or `ℂ`, `AlgebraicDualWeak 𝕜 E` is locally convex as a real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (AlgebraicDualWeak 𝕜 E) :=
  (withSeminorms 𝕜 E).toLocallyConvexSpace

/-- Over `ℝ` or `ℂ`, `AlgebraicDualWeak 𝕜 E` is locally convex over `𝕜`. -/
instance instLocallyConvexSpace : LocallyConvexSpace 𝕜 (AlgebraicDualWeak 𝕜 E) :=
  (locallyConvexSpace_iff_exists_convex_subset 𝕜 (AlgebraicDualWeak 𝕜 E)).mpr fun x U hU ↦
    let ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ (AlgebraicDualWeak 𝕜 E)).mp
        inferInstance x U hU
    ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩

end RCLike

section Complete

variable {𝕜 E : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜] [ContinuousMul 𝕜]
  [T2Space 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The algebraic dual `(E')^*` equipped with the weak topology `σ((E')^*, E')` is complete, as its
uniform embedding into the product `StrongDual 𝕜 E → 𝕜` has closed image cut out by additivity and
`𝕜`-homogeneity. -/
instance instCompleteSpace : CompleteSpace (AlgebraicDualWeak 𝕜 E) := by
  let emb : AlgebraicDualWeak 𝕜 E → (StrongDual 𝕜 E → 𝕜) := fun Φ φ ↦ Φ φ
  have hemb : IsUniformEmbedding emb :=
    WeakBilin.isUniformEmbedding (B := StrongDual.algebraicDualPairing 𝕜 E) Function.injective_id
  rw [completeSpace_iff_isComplete_range hemb.isUniformInducing]
  suffices hclosed : IsClosed (Set.range emb) from hclosed.isComplete
  let S_add : Set (StrongDual 𝕜 E → 𝕜) :=
    ⋂ p : StrongDual 𝕜 E × StrongDual 𝕜 E, {g | g (p.1 + p.2) = g p.1 + g p.2}
  let S_smul : Set (StrongDual 𝕜 E → 𝕜) :=
    ⋂ p : 𝕜 × StrongDual 𝕜 E, {g | g (p.1 • p.2) = p.1 • g p.2}
  have hrange : Set.range emb = S_add ∩ S_smul := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, S_add, S_smul, Set.mem_iInter, Set.mem_ofPred_eq,
      Prod.forall]
    constructor
    · rintro ⟨Φ, rfl⟩
      exact ⟨fun φ ψ ↦ map_add Φ φ ψ, fun c φ ↦ map_smul Φ c φ⟩
    · rintro ⟨hadd, hsmul⟩
      refine ⟨ofLinear
        { toFun := g
          map_add' := hadd
          map_smul' := hsmul }, ?_⟩
      ext φ
      rfl
  rw [hrange]
  refine IsClosed.inter (isClosed_iInter fun p ↦ ?_) (isClosed_iInter fun p ↦ ?_)
  · exact isClosed_eq (continuous_apply (p.1 + p.2))
      ((continuous_apply p.1).add (continuous_apply p.2))
  · exact isClosed_eq (continuous_apply (p.1 • p.2))
      (continuous_const.mul (continuous_apply p.2))

end Complete

end AlgebraicDualWeak

/-! ### Section 3: Canonical evaluation `toAlgebraicDualWeak` and Grothendieck's Weak Completion -/

section ToAlgebraicDualWeak

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Canonical continuous `𝕜`-linear evaluation map `E →L[𝕜] AlgebraicDualWeak 𝕜 E` sending `x : E`
to `φ ↦ φ x`. -/
def toAlgebraicDualWeak : E →L[𝕜] AlgebraicDualWeak 𝕜 E where
  toFun x := AlgebraicDualWeak.ofLinear (WeakBilin.eval (topDualPairing 𝕜 E) x).toLinearMap
  map_add' x y := by ext φ; exact φ.map_add x y
  map_smul' c x := by ext φ; exact φ.map_smul c x
  cont := AlgebraicDualWeak.continuous_iff_forall_eval.mpr fun φ ↦ φ.continuous

@[simp, grind =]
theorem toAlgebraicDualWeak_apply (x : E) (φ : StrongDual 𝕜 E) :
    toAlgebraicDualWeak 𝕜 E x φ = φ x := rfl

variable {𝕜 E} in
@[simp]
theorem evalCLM_comp_toAlgebraicDualWeak (φ : StrongDual 𝕜 E) :
    (AlgebraicDualWeak.evalCLM φ).comp (toAlgebraicDualWeak 𝕜 E) = φ := by ext x; rfl

/-- Canonical continuous `𝕜`-linear map `WeakSpace 𝕜 E →L[𝕜] AlgebraicDualWeak 𝕜 E` sending `x` to
pointwise evaluation `φ ↦ φ x`. -/
def weakSpaceToAlgebraicDualWeak : WeakSpace 𝕜 E →L[𝕜] AlgebraicDualWeak 𝕜 E where
  toFun x := toAlgebraicDualWeak 𝕜 E ((toWeakSpace 𝕜 E).symm x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by rw [map_smul, map_smul, RingHom.id_apply]
  cont := AlgebraicDualWeak.continuous_iff_forall_eval.mpr fun φ ↦
    WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ

@[simp, grind =]
theorem weakSpaceToAlgebraicDualWeak_apply (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) :
    weakSpaceToAlgebraicDualWeak 𝕜 E x φ = φ ((toWeakSpace 𝕜 E).symm x) := rfl

@[simp]
theorem weakSpaceToAlgebraicDualWeak_comp_toWeakSpaceCLM :
    (weakSpaceToAlgebraicDualWeak 𝕜 E).comp (toWeakSpaceCLM 𝕜 E) = toAlgebraicDualWeak 𝕜 E := by
  ext x φ; rfl

end ToAlgebraicDualWeak

section InjectiveAndDense

/-- For `[RCLike 𝕜]` and a Hausdorff real locally convex space `E`, the canonical evaluation map
`toAlgebraicDualWeak 𝕜 E : E →L[𝕜] AlgebraicDualWeak 𝕜 E` is injective by Hahn–Banach point
separation. -/
theorem toAlgebraicDualWeak_injective {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] :
    Function.Injective (toAlgebraicDualWeak 𝕜 E) := by
  intro x y hxy
  by_contra hne
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hne
  have heq : φ x = φ y := by
    simpa only [toAlgebraicDualWeak_apply] using DFunLike.congr_fun hxy φ
  exact hφ.ne (congr_arg RCLike.re heq)

/-- **Exact finite-functional interpolation**: for any algebraic linear functional
`Φ : AlgebraicDualWeak 𝕜 E` on `StrongDual 𝕜 E` and any finite set `s : Finset (StrongDual 𝕜 E)`,
there exists `x : E` agreeing with `Φ` on every `φ ∈ s`. -/
theorem AlgebraicDualWeak.exists_eval_eq_on_finset {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (Φ : AlgebraicDualWeak 𝕜 E) (s : Finset (StrongDual 𝕜 E)) :
    ∃ x : E, ∀ φ ∈ s, φ x = Φ φ := by
  classical
  have haux : ∀ t : Finset (StrongDual 𝕜 E),
      ∀ Ψ : Module.Dual 𝕜 (StrongDual 𝕜 E), ∃ x : E, ∀ φ ∈ t, φ x = Ψ φ := by
    intro t
    refine Finset.induction_on t
      (fun _ ↦ ⟨0, fun _ hφ ↦ False.elim (Finset.notMem_empty _ hφ)⟩) ?_
    intro φ₀ t _ ih Ψ
    obtain ⟨x₀, hx₀⟩ := ih Ψ
    by_cases hker : (⨅ φ : t, LinearMap.ker (φ.1 : E →ₗ[𝕜] 𝕜)) ≤ LinearMap.ker (φ₀ : E →ₗ[𝕜] 𝕜)
    · have hspan : (φ₀ : E →ₗ[𝕜] 𝕜) ∈
          Submodule.span 𝕜 (Set.range fun φ : t ↦ (φ.1 : E →ₗ[𝕜] 𝕜)) :=
        mem_span_of_iInf_ker_le_ker hker
      have hΨ_eq : φ₀ x₀ = Ψ φ₀ := by
        let F : StrongDual 𝕜 E →ₗ[𝕜] E →ₗ[𝕜] 𝕜 := ContinuousLinearMap.coeLM 𝕜
        have himg : Submodule.span 𝕜 (Set.range fun φ : t ↦ (φ.1 : E →ₗ[𝕜] 𝕜)) =
            Submodule.map F (Submodule.span 𝕜 (t : Set (StrongDual 𝕜 E))) := by
          rw [LinearMap.map_span]
          congr 1
          ext f
          simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, exists_prop, Set.mem_image, F,
            ContinuousLinearMap.coeLM_apply]
        rw [himg, Submodule.mem_map] at hspan
        obtain ⟨ψ', hψ'_mem, hψ'_eq⟩ := hspan
        have hEqCLM : ψ' = φ₀ := ContinuousLinearMap.coe_inj.mp hψ'_eq
        subst hEqCLM
        refine Submodule.span_induction (fun φ hφ ↦ hx₀ φ hφ)
          (by simp only [map_zero, zero_apply])
          (fun f₁ f₂ _ _ hf₁ hf₂ ↦ by simp only [add_apply, map_add, hf₁, hf₂])
          (fun c f _ hf ↦ by simp only [smul_apply, smul_eq_mul, map_smul, hf]) hψ'_mem
      refine ⟨x₀, fun φ hφ ↦ ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hφt
      · exact hΨ_eq
      · exact hx₀ φ hφt
    · obtain ⟨y, hy_mem, hy_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp hker
      have hy_t : ∀ φ ∈ t, φ y = 0 := fun φ hφ ↦
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hy_mem ⟨φ, hφ⟩)
      have hy_ne : φ₀ y ≠ 0 := fun h0 ↦ hy_nmem (LinearMap.mem_ker.mpr h0)
      let c : 𝕜 := (Ψ φ₀ - φ₀ x₀) * (φ₀ y)⁻¹
      refine ⟨x₀ + c • y, fun φ hφ ↦ ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hφt
      · simp only [map_add, map_smul, smul_eq_mul, c]
        rw [mul_assoc, inv_mul_cancel₀ hy_ne, mul_one, add_sub_cancel]
      · simp only [map_add, map_smul, smul_eq_mul, hx₀ φ hφt, hy_t φ hφt, mul_zero, add_zero]
  exact haux s (AlgebraicDualWeak.toLinear Φ)

/-- `toAlgebraicDualWeak 𝕜 E` has dense range in `AlgebraicDualWeak 𝕜 E`. -/
theorem denseRange_toAlgebraicDualWeak (𝕜 E : Type*) [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    DenseRange (toAlgebraicDualWeak 𝕜 E) := by
  classical
  let emb : AlgebraicDualWeak 𝕜 E → (StrongDual 𝕜 E → 𝕜) := fun Φ φ ↦ Φ φ
  have hind : Topology.IsInducing emb :=
    (WeakBilin.isEmbedding (B := StrongDual.algebraicDualPairing 𝕜 E)
      Function.injective_id).isInducing
  intro Φ
  rw [mem_closure_iff_nhds, hind.nhds_eq_comap]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  rw [nhds_pi] at hV
  obtain ⟨s, t, ht_nhds, hst⟩ := Filter.mem_pi'.mp hV
  obtain ⟨x, hx⟩ := AlgebraicDualWeak.exists_eval_eq_on_finset Φ s
  refine ⟨toAlgebraicDualWeak 𝕜 E x, hVU (hst fun φ hφ ↦ ?_), x, rfl⟩
  change toAlgebraicDualWeak 𝕜 E x φ ∈ t φ
  rw [toAlgebraicDualWeak_apply, hx φ hφ]
  exact mem_of_mem_nhds (ht_nhds φ)

/-- `weakSpaceToAlgebraicDualWeak 𝕜 E` has dense range in `AlgebraicDualWeak 𝕜 E`. -/
theorem denseRange_weakSpaceToAlgebraicDualWeak (𝕜 E : Type*) [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    DenseRange (weakSpaceToAlgebraicDualWeak 𝕜 E) := by
  have hrange : Set.range (weakSpaceToAlgebraicDualWeak 𝕜 E) =
      Set.range (toAlgebraicDualWeak 𝕜 E) := by
    ext Φ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(toWeakSpace 𝕜 E).symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨toWeakSpace 𝕜 E x, rfl⟩
  rw [denseRange_iff_closure_range, hrange, ← denseRange_iff_closure_range]
  exact denseRange_toAlgebraicDualWeak 𝕜 E

/-- For `[RCLike 𝕜]` and a Hausdorff locally convex space `E`, `weakSpaceToAlgebraicDualWeak 𝕜 E`
is a uniform embedding of `WeakSpace 𝕜 E` into `AlgebraicDualWeak 𝕜 E`. -/
theorem isUniformEmbedding_weakSpaceToAlgebraicDualWeak (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] :
    IsUniformEmbedding (weakSpaceToAlgebraicDualWeak 𝕜 E) := by
  let embA : AlgebraicDualWeak 𝕜 E → (StrongDual 𝕜 E → 𝕜) := fun Φ φ ↦ Φ φ
  let embW : WeakSpace 𝕜 E → (StrongDual 𝕜 E → 𝕜) :=
    fun x φ ↦ (topDualPairing 𝕜 E).flip x φ
  have hembA : IsUniformInducing embA :=
    WeakBilin.isUniformInducing_coeFn (StrongDual.algebraicDualPairing 𝕜 E)
  have hembW : IsUniformInducing embW :=
    WeakBilin.isUniformInducing_coeFn (topDualPairing 𝕜 E).flip
  have hcomp : embA ∘ weakSpaceToAlgebraicDualWeak 𝕜 E = embW := by
    ext x φ
    rfl
  refine ⟨hembA.of_comp_iff.mp (hcomp.symm ▸ hembW), ?_⟩
  intro x y hxy
  apply (toWeakSpace 𝕜 E).symm.injective
  exact toAlgebraicDualWeak_injective (𝕜 := 𝕜) (E := E) hxy

/-- **Grothendieck's Weak Completion Theorem (`[Gro-a]`)**: for `[RCLike 𝕜]` and any Hausdorff
locally convex space `E`, the separated uniform completion of `WeakSpace 𝕜 E` is canonically
toplinearly isomorphic (`≃L[𝕜]`) to `AlgebraicDualWeak 𝕜 E`. -/
def weakCompletionEquiv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] :
    UniformSpace.Completion (WeakSpace 𝕜 E) ≃L[𝕜] AlgebraicDualWeak 𝕜 E := by
  let j : WeakSpace 𝕜 E →L[𝕜] AlgebraicDualWeak 𝕜 E := weakSpaceToAlgebraicDualWeak 𝕜 E
  have hj_uemb : IsUniformEmbedding j := isUniformEmbedding_weakSpaceToAlgebraicDualWeak 𝕜 E
  have hj_dense : DenseRange j := denseRange_weakSpaceToAlgebraicDualWeak 𝕜 E
  let pkg' : AbstractCompletion (WeakSpace 𝕜 E) :=
    { space := AlgebraicDualWeak 𝕜 E
      coe := j
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := hj_uemb.isUniformInducing
      dense := hj_dense }
  let uEquiv : UniformSpace.Completion (WeakSpace 𝕜 E) ≃ᵤ AlgebraicDualWeak 𝕜 E :=
    UniformSpace.Completion.cPkg.compareEquiv pkg'
  let fwd : UniformSpace.Completion (WeakSpace 𝕜 E) →L[𝕜] AlgebraicDualWeak 𝕜 E := j.fromCompletion
  have hfwd_eq : (fwd : UniformSpace.Completion (WeakSpace 𝕜 E) → AlgebraicDualWeak 𝕜 E) =
      uEquiv := by
    refine funext fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq fwd.continuous uEquiv.continuous) fun x ↦ ?_
    exact (j.fromCompletion_apply_coe x).trans
      (UniformSpace.Completion.cPkg.compare_coe pkg' x).symm
  have hleft : Function.LeftInverse uEquiv.symm fwd := fun z ↦ by
    rw [hfwd_eq]
    exact uEquiv.left_inv z
  have hright : Function.RightInverse uEquiv.symm fwd := fun Φ ↦ by
    rw [hfwd_eq]
    exact uEquiv.right_inv Φ
  let linEquiv : UniformSpace.Completion (WeakSpace 𝕜 E) ≃ₗ[𝕜] AlgebraicDualWeak 𝕜 E :=
    { toLinearMap := fwd.toLinearMap
      invFun := uEquiv.symm
      left_inv := hleft
      right_inv := hright }
  exact
    { linEquiv with
      continuous_toFun := fwd.continuous
      continuous_invFun := uEquiv.continuous_symm }

@[simp, grind =]
theorem weakCompletionEquiv_coe {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] (x : WeakSpace 𝕜 E) :
    weakCompletionEquiv 𝕜 E (x : UniformSpace.Completion (WeakSpace 𝕜 E)) =
      weakSpaceToAlgebraicDualWeak 𝕜 E x :=
  (weakSpaceToAlgebraicDualWeak 𝕜 E).fromCompletion_apply_coe x

/-- Uniform equivalence `UniformSpace.Completion (WeakSpace 𝕜 E) ≃ᵤ AlgebraicDualWeak 𝕜 E`
underlying `weakCompletionEquiv`. -/
def weakCompletionUniformEquiv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] :
    UniformSpace.Completion (WeakSpace 𝕜 E) ≃ᵤ AlgebraicDualWeak 𝕜 E where
  toEquiv := (weakCompletionEquiv 𝕜 E).toEquiv
  uniformContinuous_toFun := (weakCompletionEquiv 𝕜 E).toContinuousLinearMap.uniformContinuous
  uniformContinuous_invFun :=
    (weakCompletionEquiv 𝕜 E).symm.toContinuousLinearMap.uniformContinuous

@[simp]
theorem weakCompletionUniformEquiv_apply {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    (z : UniformSpace.Completion (WeakSpace 𝕜 E)) :
    weakCompletionUniformEquiv 𝕜 E z = weakCompletionEquiv 𝕜 E z :=
  rfl

end InjectiveAndDense

/-! ### Section 4: Induced map `Ê → (E')^*` from the TVS completion and sharpness witnesses -/

section CompletionToAlgebraicDualWeak

variable (𝕜 E : Type*) [NormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E]

/-- Continuous `𝕜`-linear extension `UniformSpace.Completion E →L[𝕜] AlgebraicDualWeak 𝕜 E` of the
canonical evaluation map `toAlgebraicDualWeak 𝕜 E`. -/
def completionToAlgebraicDualWeak : UniformSpace.Completion E →L[𝕜] AlgebraicDualWeak 𝕜 E :=
  (toAlgebraicDualWeak 𝕜 E).fromCompletion

@[simp, grind =]
theorem completionToAlgebraicDualWeak_coe (x : E) :
    completionToAlgebraicDualWeak 𝕜 E (x : UniformSpace.Completion E) =
      toAlgebraicDualWeak 𝕜 E x :=
  (toAlgebraicDualWeak 𝕜 E).fromCompletion_apply_coe x

variable {𝕜 E} in
@[grind =]
theorem completionToAlgebraicDualWeak_coe_apply (x : E) (φ : StrongDual 𝕜 E) :
    completionToAlgebraicDualWeak 𝕜 E (x : UniformSpace.Completion E) φ = φ x := by
  rw [completionToAlgebraicDualWeak_coe, toAlgebraicDualWeak_apply]

variable {𝕜 E} in
/-- For every `z : UniformSpace.Completion E` and `φ : StrongDual 𝕜 E`, evaluating
`completionToAlgebraicDualWeak 𝕜 E z` at `φ` agrees with `φ.fromCompletion z`. -/
theorem completionToAlgebraicDualWeak_apply_eq_fromCompletion
    (z : UniformSpace.Completion E) (φ : StrongDual 𝕜 E) :
    completionToAlgebraicDualWeak 𝕜 E z φ = φ.fromCompletion z := by
  have hcomp :
      (AlgebraicDualWeak.evalCLM φ).comp (completionToAlgebraicDualWeak 𝕜 E) =
        φ.fromCompletion := by
    symm
    refine ContinuousLinearMap.fromCompletion_unique φ
      ((AlgebraicDualWeak.evalCLM φ).comp (completionToAlgebraicDualWeak 𝕜 E)) fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, completionToAlgebraicDualWeak_coe,
      AlgebraicDualWeak.evalCLM_apply, toAlgebraicDualWeak_apply]
  exact DFunLike.congr_fun hcomp z

end CompletionToAlgebraicDualWeak

section CompletionInjective

/-- **Injectivity of `completionToAlgebraicDualWeak` (Remark C.5.1.9)**: for `[RCLike 𝕜]` and any
locally convex uniform topological `𝕜`-vector space `E`, the induced map
`completionToAlgebraicDualWeak 𝕜 E : UniformSpace.Completion E →L[𝕜] AlgebraicDualWeak 𝕜 E` is
injective. -/
theorem completionToAlgebraicDualWeak_injective {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul 𝕜 E] [UniformContinuousConstSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    Function.Injective (completionToAlgebraicDualWeak 𝕜 E) := by
  have hsmul_real : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have huc_real : UniformContinuousConstSMul ℝ E :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ E
  have hLC_K : LocallyConvexSpace 𝕜 E :=
    (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).mpr fun x U hU ↦
      let ⟨S, hS, hSc, hSU⟩ :=
        (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp inferInstance x U hU
      ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩
  have hp : WithSeminorms (gaugeSeminormFamily 𝕜 E) := with_gaugeSeminormFamily
  have hLC_compl : LocallyConvexSpace ℝ (UniformSpace.Completion E) :=
    hp.completion.toLocallyConvexSpace
  refine (injective_iff_map_eq_zero (completionToAlgebraicDualWeak 𝕜 E)).mpr fun y hy ↦ ?_
  by_contra hy_ne
  have h0y : (0 : UniformSpace.Completion E) ≠ y := Ne.symm hy_ne
  obtain ⟨ψ, hψ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) h0y
  let φ : StrongDual 𝕜 E := ψ.comp (UniformSpace.Completion.toComplL (α := E) (S := 𝕜))
  have hφ_ext : φ.fromCompletion = ψ :=
    ContinuousLinearMap.fromCompletion_unique φ ψ fun _ ↦ rfl
  have heval : ψ y = 0 := by
    rw [← hφ_ext, ← completionToAlgebraicDualWeak_apply_eq_fromCompletion y φ, hy]
    rfl
  rw [map_zero, heval] at hψ
  exact lt_irrefl _ hψ

end CompletionInjective

section SharpnessWitnesses

/-- **Sharpness witness on `ℓ²(ℕ; ℂ)`**: the canonical continuous `ℂ`-linear injection
`toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` is **not** a topological embedding
(`¬ Topology.IsInducing`), witnessed by the standard orthonormal basis
`u n := lp.single 2 n (1 : ℂ)`, which converges to `0` in `AlgebraicDualWeak` while `‖u n‖ = 1`. -/
theorem not_isInducing_toAlgebraicDualWeak_lp_two :
    ¬ Topology.IsInducing (toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hind
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have hu_weak : Tendsto (fun n ↦ toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (u n))
      atTop (𝓝 0) := by
    rw [AlgebraicDualWeak.tendsto_iff_forall_eval]
    intro φ
    obtain ⟨g, rfl⟩ := (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).surjective φ
    have hnorm_inner : ∀ n : ℕ,
        ‖toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (u n)
          (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) g)‖ = ‖g n‖ := by
      intro n
      rw [toAlgebraicDualWeak_apply]
      change ‖inner ℂ g (lp.single 2 n (1 : ℂ))‖ = ‖g n‖
      rw [lp.inner_single_right]
      simp only [RCLike.inner_apply, one_mul, RCLike.norm_conj]
    have hsum : Summable fun n : ℕ ↦ ‖g n‖ ^ (2 : ℝ) := by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      have hs := (lp.hasSum_norm hp g).summable
      have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
      rwa [htoReal] at hs
    have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖g n‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ ‖g n‖ ^ 2) atTop (𝓝 0) := by
        have hpow : (fun n : ℕ ↦ ‖g n‖ ^ 2) = fun n : ℕ ↦ ‖g n‖ ^ (2 : ℝ) := by
          ext n
          exact (Real.rpow_two ‖g n‖).symm
        rw [hpow]
        exact hsum.tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hzero_eval : (0 : AlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) g) = 0 :=
      rfl
    rw [hzero_eval, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm_inner] using hnorm_zero
  have hu_norm : Tendsto u atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [hind.tendsto_nhds_iff]
    simpa only [Function.comp_def, map_zero] using hu_weak
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hu_norm
  have hnorm_one : (fun n : ℕ ↦ ‖u n‖) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hp : (0 : ENNReal) < 2 := by norm_num
    simp only [u, lp.norm_single hp, norm_one]
  rw [hnorm_one] at hnorm_tendsto
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_tendsto
  norm_num at h01

/-- **Sharpness witness for `completionToAlgebraicDualWeak` on `ℓ²(ℕ; ℂ)` (Remark C.5.1.9)**:
although `completionToAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` is a continuous `ℂ`-linear
injection, it is **not** a topological embedding (`¬ Topology.IsInducing`). -/
theorem not_isInducing_completionToAlgebraicDualWeak_lp_two :
    ¬ Topology.IsInducing (completionToAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hind
  have hcoe : Topology.IsInducing
      ((↑) : lp (fun _ : ℕ ↦ ℂ) 2 → UniformSpace.Completion (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    (UniformSpace.Completion.isUniformInducing_coe (lp (fun _ : ℕ ↦ ℂ) 2)).isInducing
  have hcomp :
      completionToAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∘
        ((↑) : lp (fun _ : ℕ ↦ ℂ) 2 → UniformSpace.Completion (lp (fun _ : ℕ ↦ ℂ) 2)) =
        toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    ext x φ
    exact completionToAlgebraicDualWeak_coe_apply x φ
  have hind_E : Topology.IsInducing (toAlgebraicDualWeak ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [← hcomp]
    exact hind.comp hcoe
  exact not_isInducing_toAlgebraicDualWeak_lp_two hind_E

end SharpnessWitnesses

end
