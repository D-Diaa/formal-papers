/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.BanachModule

/-!
# Banach Module and Bimodule Morphism Spaces and Quantitative Retractions

Bundled contractive Banach `(A, B)`-bimodules and bounded module/bimodule morphism spaces
`BanachLeftModuleHom`, `BanachRightModuleHom`, and `BanachBimoduleHom` under standard Lean axioms:

1. **Contractive Banach `(A, B)`-bimodules** (`IsBanachBimodule`): `Prop`-valued compatibility mixin
   `a · (x · b) = (a · x) · b` over `BanachLeftModule` and `BanachRightModule`, with canonical
   instances for `A`, `WithLp 1 (Unitization 𝕜 A)`, operator spaces `X →L[𝕜] E` (in particular
   `StrongDual 𝕜 X`), and `CompletedProjectiveTensor 𝕜 X Y`.
2. **Bundled morphism spaces** (`BanachLeftModuleHom`, `BanachRightModuleHom`, `BanachBimoduleHom`):
   Banach-space structures, isometric identification with `X →L[𝕜] Y` on annihilator modules,
   adjoint linear isometries `precompDualLI`, quantitative module `c`-retractions,
   `c`-coretractions, and `c`-isomorphisms, and canonical algebra multiplication bimodule morphisms
   `algebraMulBimoduleHom` and `unitizationMulBimoduleHom`.

## Main declarations

* `BanachAlgebra.IsBanachBimodule`, `BanachAlgebra.BanachLeftModuleHom`,
  `BanachAlgebra.BanachRightModuleHom`, `BanachAlgebra.BanachBimoduleHom`.
* `BanachAlgebra.BanachLeftModuleHom.precompDualLI`,
  `BanachAlgebra.BanachRightModuleHom.precompDualLI`,
  `BanachAlgebra.BanachBimoduleHom.precompDualLI`.
* `BanachAlgebra.BanachLeftModuleHom.equivCLMOfAnnihilator`,
  `BanachAlgebra.BanachRightModuleHom.equivCLMOfAnnihilator`.
* `BanachAlgebra.BanachLeftModuleHom.IsRetractionWith`,
  `BanachAlgebra.BanachRightModuleHom.IsRetractionWith`,
  `BanachAlgebra.BanachBimoduleHom.IsRetractionWith`,
  `BanachAlgebra.algebraMulBimoduleHom`, `BanachAlgebra.unitizationMulBimoduleHom`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp TensorProduct

namespace BanachAlgebra

/-! ### 1. Contractive Banach `(A, B)`-bimodules -/

/-- Compatibility mixin making a seminormed `𝕜`-space `X` equipped with a contractive left
`A`-action and contractive right `B`-action into a contractive Banach `(A, B)`-bimodule:
`a · (x · b) = (a · x) · b`. -/
class IsBanachBimodule (𝕜 A B X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] [BanachRightModule 𝕜 B X] : Prop where
  /-- Associativity of the left `A`-action and right `B`-action. -/
  actLeft_actRight (a : A) (x : X) (b : B) :
    actLeft 𝕜 a (actRight 𝕜 x b) = actRight 𝕜 (actLeft 𝕜 a x) b

export IsBanachBimodule (actLeft_actRight)

namespace IsBanachBimodule

/-- Every non-unital normed `𝕜`-algebra `A` is a contractive `(A, A)`-bimodule. -/
instance instSelf {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsBanachBimodule 𝕜 A A A where
  actLeft_actRight a x b := (mul_assoc a x b).symm

/-- The `ℓ^1`-unitization `WithLp 1 (Unitization 𝕜 A)` is a contractive `(A, A)`-bimodule. -/
instance instUnitizationSelf {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsBanachBimodule 𝕜 A A (WithLp 1 (Unitization 𝕜 A)) where
  actLeft_actRight _ u _ := (mul_assoc _ u _).symm

/-- Operator spaces `X →L[𝕜] E` (in particular `StrongDual 𝕜 X`) switch `(A, B)`-bimodules to
`(B, A)`-bimodules via precomposition. -/
instance instPrecompCLM {𝕜 A B X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] [BanachRightModule 𝕜 B X] [IsBanachBimodule 𝕜 A B X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsBanachBimodule 𝕜 B A (X →L[𝕜] E) where
  actLeft_actRight b T a := by
    ext x
    change T (actLeft 𝕜 a (actRight 𝕜 x b)) = T (actRight 𝕜 (actLeft 𝕜 a x) b)
    rw [actLeft_actRight]

/-- Completed projective tensor product `CompletedProjectiveTensor 𝕜 X Y` of a contractive left
`A`-module `X` and a contractive right `B`-module `Y` is a contractive `(A, B)`-bimodule. -/
instance instCompletedProjectiveTensor {𝕜 A B X Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 B Y] :
    IsBanachBimodule 𝕜 A B (TauCeti.CompletedProjectiveTensor 𝕜 X Y) where
  actLeft_actRight a u b := by
    have h : TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 a) (.id 𝕜 Y) ∘L
        TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 X) ((actRight 𝕜).flip b) =
      TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 X) ((actRight 𝕜).flip b) ∘L
        TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 a) (.id 𝕜 Y) := by
      ext x y; simp
    exact congr($h u)

end IsBanachBimodule

/-! ### 7. Bundled Banach `A`-module morphisms and quantitative retractions -/

/-- A **bounded left `A`-module morphism** (`φ ∈ {}_A ℬ(X, Y)`): a continuous `𝕜`-linear map
`X →L[𝕜] Y` satisfying `φ (a · x) = a · φ x` for all `a : A` and `x : X`. -/
@[ext]
structure BanachLeftModuleHom (𝕜 A X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] where
  /-- Underlying continuous `𝕜`-linear operator. -/
  toCLM : X →L[𝕜] Y
  /-- Equivariance with respect to the left `A`-actions. -/
  map_actLeft' (a : A) (x : X) : toCLM (actLeft 𝕜 a x) = actLeft 𝕜 a (toCLM x)

/-- A **bounded right `A`-module morphism** (`φ ∈ ℬ_A(X, Y)`): a continuous `𝕜`-linear map
`X →L[𝕜] Y` satisfying `φ (x · a) = (φ x) · a` for all `x : X` and `a : A`. -/
@[ext]
structure BanachRightModuleHom (𝕜 A X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y] where
  /-- Underlying continuous `𝕜`-linear operator. -/
  toCLM : X →L[𝕜] Y
  /-- Equivariance with respect to the right `A`-actions. -/
  map_actRight' (x : X) (a : A) : toCLM (actRight 𝕜 x a) = actRight 𝕜 (toCLM x) a

namespace BanachLeftModuleHom

section AlgebraAndNorm

variable {𝕜 A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [BanachLeftModule 𝕜 A Z]

instance : FunLike (BanachLeftModuleHom 𝕜 A X Y) X Y where
  coe φ := φ.toCLM
  coe_injective _ _ h := BanachLeftModuleHom.ext (DFunLike.coe_injective h)

@[simp]
theorem coe_toCLM (φ : BanachLeftModuleHom 𝕜 A X Y) : (φ.toCLM : X → Y) = φ := rfl

@[simp]
theorem toCLM_apply (φ : BanachLeftModuleHom 𝕜 A X Y) (x : X) : φ.toCLM x = φ x := rfl

@[simp]
theorem map_actLeft (φ : BanachLeftModuleHom 𝕜 A X Y) (a : A) (x : X) :
    φ (actLeft 𝕜 a x) = actLeft 𝕜 a (φ x) :=
  φ.map_actLeft' a x

instance : Zero (BanachLeftModuleHom 𝕜 A X Y) := ⟨⟨0, fun _ _ ↦ (map_zero _).symm⟩⟩

instance : Add (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM + ψ.toCLM, fun a x ↦ by simp [map_add]⟩⟩

instance : Neg (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun φ ↦ ⟨-φ.toCLM, fun a x ↦ by simp⟩⟩

instance : Sub (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM - ψ.toCLM, fun a x ↦ by simp [map_sub]⟩⟩

instance : SMul ℕ (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun a x ↦ by simp⟩⟩

instance : SMul ℤ (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun a x ↦ by simp⟩⟩

instance : SMul 𝕜 (BanachLeftModuleHom 𝕜 A X Y) :=
  ⟨fun c φ ↦ ⟨c • φ.toCLM, fun a x ↦ by simp [map_smul]⟩⟩

instance : Norm (BanachLeftModuleHom 𝕜 A X Y) := ⟨fun φ ↦ ‖φ.toCLM‖⟩

instance : Dist (BanachLeftModuleHom 𝕜 A X Y) := ⟨fun φ ψ ↦ dist φ.toCLM ψ.toCLM⟩

@[simp] theorem zero_toCLM : (0 : BanachLeftModuleHom 𝕜 A X Y).toCLM = 0 := rfl

@[simp] theorem add_toCLM (φ ψ : BanachLeftModuleHom 𝕜 A X Y) :
    (φ + ψ).toCLM = φ.toCLM + ψ.toCLM := rfl

@[simp] theorem neg_toCLM (φ : BanachLeftModuleHom 𝕜 A X Y) : (-φ).toCLM = -φ.toCLM := rfl

@[simp] theorem sub_toCLM (φ ψ : BanachLeftModuleHom 𝕜 A X Y) :
    (φ - ψ).toCLM = φ.toCLM - ψ.toCLM := rfl

@[simp] theorem smul_toCLM (c : 𝕜) (φ : BanachLeftModuleHom 𝕜 A X Y) :
    (c • φ).toCLM = c • φ.toCLM := rfl

@[simp] theorem norm_toCLM (φ : BanachLeftModuleHom 𝕜 A X Y) : ‖φ.toCLM‖ = ‖φ‖ := rfl

instance : SeminormedAddCommGroup (BanachLeftModuleHom 𝕜 A X Y) where
  add_assoc _ _ _ := BanachLeftModuleHom.ext (add_assoc _ _ _)
  zero_add _ := BanachLeftModuleHom.ext (zero_add _)
  add_zero _ := BanachLeftModuleHom.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := BanachLeftModuleHom.ext (zero_smul ℕ _)
  nsmul_succ n _ := BanachLeftModuleHom.ext (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := BanachLeftModuleHom.ext (zero_smul ℤ _)
  zsmul_succ' n _ := BanachLeftModuleHom.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BanachLeftModuleHom.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := BanachLeftModuleHom.ext (neg_add_cancel _)
  add_comm _ _ := BanachLeftModuleHom.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BanachLeftModuleHom.ext (sub_eq_add_neg _ _)
  dist_self φ := dist_self φ.toCLM
  dist_comm φ ψ := dist_comm φ.toCLM ψ.toCLM
  dist_triangle φ ψ χ := dist_triangle φ.toCLM ψ.toCLM χ.toCLM
  dist_eq φ ψ := dist_eq_norm_neg_add φ.toCLM ψ.toCLM

instance {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] [BanachLeftModule 𝕜 A Y'] :
    NormedAddCommGroup (BanachLeftModuleHom 𝕜 A X Y') :=
  { (inferInstance : SeminormedAddCommGroup (BanachLeftModuleHom 𝕜 A X Y')) with
    eq_of_dist_eq_zero {φ ψ} h := by
      apply BanachLeftModuleHom.ext; ext x
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      have h0 : ‖φ.toCLM - ψ.toCLM‖ = 0 := (dist_eq_norm φ.toCLM ψ.toCLM).symm.trans h
      simpa [h0] using (φ.toCLM - ψ.toCLM).le_opNorm x }

instance : NormedSpace 𝕜 (BanachLeftModuleHom 𝕜 A X Y) where
  one_smul _ := BanachLeftModuleHom.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := BanachLeftModuleHom.ext (mul_smul _ _ _)
  smul_zero _ := BanachLeftModuleHom.ext (smul_zero _)
  smul_add _ _ _ := BanachLeftModuleHom.ext (smul_add _ _ _)
  add_smul _ _ _ := BanachLeftModuleHom.ext (add_smul _ _ _)
  zero_smul _ := BanachLeftModuleHom.ext (zero_smul 𝕜 _)
  norm_smul_le c φ := norm_smul_le c φ.toCLM

variable (𝕜 A X Y) in
/-- Closed subspace of `X →L[𝕜] Y` cut out by left `A`-equivariance. -/
def rangeSubmodule : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | ∀ (a : A) (x : X), T (actLeft 𝕜 a x) = actLeft 𝕜 a (T x)}
  add_mem' h₁ h₂ a x := by simp [h₁ a x, h₂ a x]
  zero_mem' _ _ := by simp
  smul_mem' _ _ h a x := by simp [h a x]

instance [T2Space Y] [CompleteSpace (X →L[𝕜] Y)] :
    CompleteSpace (BanachLeftModuleHom 𝕜 A X Y) := by
  have hcl : IsClosed (rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) := by
    have heq : (rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) =
        ⋂ (a : A) (x : X), {T : X →L[𝕜] Y | T (actLeft 𝕜 a x) = actLeft 𝕜 a (T x)} := by
      ext T; simp [rangeSubmodule]
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
    · exact ContinuousLinearMap.apply 𝕜 Y (actLeft 𝕜 a x) |>.continuous
    · exact (actLeft 𝕜 a).continuous.comp (ContinuousLinearMap.apply 𝕜 Y x).continuous
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toCLM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu'
  have hTmem : T ∈ rangeSubmodule 𝕜 A X Y :=
    hcl.mem_of_tendsto hT (Eventually.of_forall fun n a x ↦ (u n).map_actLeft a x)
  refine ⟨⟨T, hTmem⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hT ⊢; exact hT

variable (𝕜 A X) in
/-- Identity morphism of a contractive left Banach `A`-module. -/
def id : BanachLeftModuleHom 𝕜 A X X where
  toCLM := ContinuousLinearMap.id 𝕜 X
  map_actLeft' _ _ := rfl

@[simp] theorem id_toCLM : (id 𝕜 A X).toCLM = ContinuousLinearMap.id 𝕜 X := rfl

@[simp] theorem id_apply (x : X) : id 𝕜 A X x = x := rfl

/-- Composition of bounded left `A`-module morphisms. -/
def comp (ψ : BanachLeftModuleHom 𝕜 A Y Z) (φ : BanachLeftModuleHom 𝕜 A X Y) :
    BanachLeftModuleHom 𝕜 A X Z where
  toCLM := ψ.toCLM.comp φ.toCLM
  map_actLeft' a x := by simp

@[simp]
theorem comp_toCLM (ψ : BanachLeftModuleHom 𝕜 A Y Z) (φ : BanachLeftModuleHom 𝕜 A X Y) :
    (ψ.comp φ).toCLM = ψ.toCLM.comp φ.toCLM := rfl

@[simp]
theorem comp_apply (ψ : BanachLeftModuleHom 𝕜 A Y Z) (φ : BanachLeftModuleHom 𝕜 A X Y) (x : X) :
    ψ.comp φ x = ψ (φ x) := rfl

theorem norm_comp_le (ψ : BanachLeftModuleHom 𝕜 A Y Z) (φ : BanachLeftModuleHom 𝕜 A X Y) :
    ‖ψ.comp φ‖ ≤ ‖ψ‖ * ‖φ‖ :=
  ψ.toCLM.opNorm_comp_le φ.toCLM

/-- When `X` and `Y` are annihilator left `A`-modules, `BanachLeftModuleHom 𝕜 A X Y` is linearly
isometric to `X →L[𝕜] Y`. -/
def equivCLMOfAnnihilator (hX : IsAnnihilatorLeftModule 𝕜 A X)
    (hY : IsAnnihilatorLeftModule 𝕜 A Y) :
    BanachLeftModuleHom 𝕜 A X Y ≃ₗᵢ[𝕜] (X →L[𝕜] Y) where
  toFun φ := φ.toCLM
  invFun T := ⟨T, fun a x ↦ by rw [hX a x, map_zero, hY a (T x)]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end AlgebraAndNorm

end BanachLeftModuleHom

namespace BanachRightModuleHom

section AlgebraAndNorm

variable {𝕜 A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [BanachRightModule 𝕜 A Z]

instance : FunLike (BanachRightModuleHom 𝕜 A X Y) X Y where
  coe φ := φ.toCLM
  coe_injective _ _ h := BanachRightModuleHom.ext (DFunLike.coe_injective h)

@[simp]
theorem coe_toCLM (φ : BanachRightModuleHom 𝕜 A X Y) : (φ.toCLM : X → Y) = φ := rfl

@[simp]
theorem toCLM_apply (φ : BanachRightModuleHom 𝕜 A X Y) (x : X) : φ.toCLM x = φ x := rfl

@[simp]
theorem map_actRight (φ : BanachRightModuleHom 𝕜 A X Y) (x : X) (a : A) :
    φ (actRight 𝕜 x a) = actRight 𝕜 (φ x) a :=
  φ.map_actRight' x a

instance : Zero (BanachRightModuleHom 𝕜 A X Y) := ⟨⟨0, fun _ _ ↦ by simp⟩⟩

instance : Add (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM + ψ.toCLM, fun x a ↦ by simp [map_add]⟩⟩

instance : Neg (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun φ ↦ ⟨-φ.toCLM, fun x a ↦ by simp⟩⟩

instance : Sub (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM - ψ.toCLM, fun x a ↦ by simp [map_sub]⟩⟩

instance : SMul ℕ (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun x a ↦ by simp⟩⟩

instance : SMul ℤ (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun x a ↦ by simp⟩⟩

instance : SMul 𝕜 (BanachRightModuleHom 𝕜 A X Y) :=
  ⟨fun c φ ↦ ⟨c • φ.toCLM, fun x a ↦ by simp [map_smul]⟩⟩

instance : Norm (BanachRightModuleHom 𝕜 A X Y) := ⟨fun φ ↦ ‖φ.toCLM‖⟩

instance : Dist (BanachRightModuleHom 𝕜 A X Y) := ⟨fun φ ψ ↦ dist φ.toCLM ψ.toCLM⟩

@[simp] theorem zero_toCLM : (0 : BanachRightModuleHom 𝕜 A X Y).toCLM = 0 := rfl

@[simp] theorem add_toCLM (φ ψ : BanachRightModuleHom 𝕜 A X Y) :
    (φ + ψ).toCLM = φ.toCLM + ψ.toCLM := rfl

@[simp] theorem neg_toCLM (φ : BanachRightModuleHom 𝕜 A X Y) : (-φ).toCLM = -φ.toCLM := rfl

@[simp] theorem sub_toCLM (φ ψ : BanachRightModuleHom 𝕜 A X Y) :
    (φ - ψ).toCLM = φ.toCLM - ψ.toCLM := rfl

@[simp] theorem smul_toCLM (c : 𝕜) (φ : BanachRightModuleHom 𝕜 A X Y) :
    (c • φ).toCLM = c • φ.toCLM := rfl

@[simp] theorem norm_toCLM (φ : BanachRightModuleHom 𝕜 A X Y) : ‖φ.toCLM‖ = ‖φ‖ := rfl

instance : SeminormedAddCommGroup (BanachRightModuleHom 𝕜 A X Y) where
  add_assoc _ _ _ := BanachRightModuleHom.ext (add_assoc _ _ _)
  zero_add _ := BanachRightModuleHom.ext (zero_add _)
  add_zero _ := BanachRightModuleHom.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := BanachRightModuleHom.ext (zero_smul ℕ _)
  nsmul_succ n _ := BanachRightModuleHom.ext (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := BanachRightModuleHom.ext (zero_smul ℤ _)
  zsmul_succ' n _ := BanachRightModuleHom.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BanachRightModuleHom.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := BanachRightModuleHom.ext (neg_add_cancel _)
  add_comm _ _ := BanachRightModuleHom.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BanachRightModuleHom.ext (sub_eq_add_neg _ _)
  dist_self φ := dist_self φ.toCLM
  dist_comm φ ψ := dist_comm φ.toCLM ψ.toCLM
  dist_triangle φ ψ χ := dist_triangle φ.toCLM ψ.toCLM χ.toCLM
  dist_eq φ ψ := dist_eq_norm_neg_add φ.toCLM ψ.toCLM

instance {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] [BanachRightModule 𝕜 A Y'] :
    NormedAddCommGroup (BanachRightModuleHom 𝕜 A X Y') :=
  { (inferInstance : SeminormedAddCommGroup (BanachRightModuleHom 𝕜 A X Y')) with
    eq_of_dist_eq_zero {φ ψ} h := by
      apply BanachRightModuleHom.ext; ext x
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      have h0 : ‖φ.toCLM - ψ.toCLM‖ = 0 := (dist_eq_norm φ.toCLM ψ.toCLM).symm.trans h
      simpa [h0] using (φ.toCLM - ψ.toCLM).le_opNorm x }

instance : NormedSpace 𝕜 (BanachRightModuleHom 𝕜 A X Y) where
  one_smul _ := BanachRightModuleHom.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := BanachRightModuleHom.ext (mul_smul _ _ _)
  smul_zero _ := BanachRightModuleHom.ext (smul_zero _)
  smul_add _ _ _ := BanachRightModuleHom.ext (smul_add _ _ _)
  add_smul _ _ _ := BanachRightModuleHom.ext (add_smul _ _ _)
  zero_smul _ := BanachRightModuleHom.ext (zero_smul 𝕜 _)
  norm_smul_le c φ := norm_smul_le c φ.toCLM

variable (𝕜 A X Y) in
/-- Closed subspace of `X →L[𝕜] Y` cut out by right `A`-equivariance. -/
def rangeSubmodule : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | ∀ (x : X) (a : A), T (actRight 𝕜 x a) = actRight 𝕜 (T x) a}
  add_mem' h₁ h₂ x a := by simp [h₁ x a, h₂ x a]
  zero_mem' _ _ := by simp
  smul_mem' _ _ h x a := by simp [h x a]

instance [T2Space Y] [CompleteSpace (X →L[𝕜] Y)] :
    CompleteSpace (BanachRightModuleHom 𝕜 A X Y) := by
  have hcl : IsClosed (rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) := by
    have heq : (rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) =
        ⋂ (x : X) (a : A), {T : X →L[𝕜] Y | T (actRight 𝕜 x a) = actRight 𝕜 (T x) a} := by
      ext T; simp [rangeSubmodule]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun a ↦ isClosed_eq ?_ ?_
    · exact ContinuousLinearMap.apply 𝕜 Y (actRight 𝕜 x a) |>.continuous
    · exact ((actRight 𝕜).flip a).continuous.comp (ContinuousLinearMap.apply 𝕜 Y x).continuous
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toCLM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu'
  have hTmem : T ∈ rangeSubmodule 𝕜 A X Y :=
    hcl.mem_of_tendsto hT (Eventually.of_forall fun n x a ↦ (u n).map_actRight x a)
  refine ⟨⟨T, hTmem⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hT ⊢; exact hT

variable (𝕜 A X) in
/-- Identity morphism of a contractive right Banach `A`-module. -/
def id : BanachRightModuleHom 𝕜 A X X where
  toCLM := ContinuousLinearMap.id 𝕜 X
  map_actRight' _ _ := rfl

@[simp] theorem id_toCLM : (id 𝕜 A X).toCLM = ContinuousLinearMap.id 𝕜 X := rfl

@[simp] theorem id_apply (x : X) : id 𝕜 A X x = x := rfl

/-- Composition of bounded right `A`-module morphisms. -/
def comp (ψ : BanachRightModuleHom 𝕜 A Y Z) (φ : BanachRightModuleHom 𝕜 A X Y) :
    BanachRightModuleHom 𝕜 A X Z where
  toCLM := ψ.toCLM.comp φ.toCLM
  map_actRight' x a := by simp

@[simp]
theorem comp_toCLM (ψ : BanachRightModuleHom 𝕜 A Y Z) (φ : BanachRightModuleHom 𝕜 A X Y) :
    (ψ.comp φ).toCLM = ψ.toCLM.comp φ.toCLM := rfl

@[simp]
theorem comp_apply (ψ : BanachRightModuleHom 𝕜 A Y Z) (φ : BanachRightModuleHom 𝕜 A X Y) (x : X) :
    ψ.comp φ x = ψ (φ x) := rfl

theorem norm_comp_le (ψ : BanachRightModuleHom 𝕜 A Y Z) (φ : BanachRightModuleHom 𝕜 A X Y) :
    ‖ψ.comp φ‖ ≤ ‖ψ‖ * ‖φ‖ :=
  ψ.toCLM.opNorm_comp_le φ.toCLM

/-- When `X` and `Y` are annihilator right `A`-modules, `BanachRightModuleHom 𝕜 A X Y` is linearly
isometric to `X →L[𝕜] Y`. -/
def equivCLMOfAnnihilator (hX : IsAnnihilatorRightModule 𝕜 A X)
    (hY : IsAnnihilatorRightModule 𝕜 A Y) :
    BanachRightModuleHom 𝕜 A X Y ≃ₗᵢ[𝕜] (X →L[𝕜] Y) where
  toFun φ := φ.toCLM
  invFun T := ⟨T, fun x a ↦ by rw [hX x a, map_zero, hY (T x) a]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end AlgebraAndNorm

end BanachRightModuleHom

/-! ### 8. Adjoints and quantitative module retractions / coretractions / isomorphisms -/

section AdjointAndRetractions

namespace BanachLeftModuleHom

section LeftPrecompAndRetractions

variable {𝕜 A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [BanachLeftModule 𝕜 A Z]

/-- Banach-space adjoint of a left `A`-module morphism `φ : X → Y`, yielding a right `A`-module
morphism `StrongDual 𝕜 Y → StrongDual 𝕜 X`. -/
def precompDual (φ : BanachLeftModuleHom 𝕜 A X Y) :
    BanachRightModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toCLM := ContinuousLinearMap.precomp 𝕜 φ.toCLM
  map_actRight' g a := by ext x; simp

@[simp]
theorem precompDual_apply (φ : BanachLeftModuleHom 𝕜 A X Y) (g : StrongDual 𝕜 Y) (x : X) :
    φ.precompDual g x = g (φ x) := rfl

theorem norm_precompDual_le (φ : BanachLeftModuleHom 𝕜 A X Y) :
    ‖φ.precompDual‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.norm_precomp_le φ.toCLM

/-- A left `A`-module morphism `ξ : X → Y` is a **`c`-retraction** if there exists a left
`A`-module morphism `η : Y → X` with `ξ ∘ η = id_Y` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsRetractionWith (c : ℝ) (ξ : BanachLeftModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachLeftModuleHom 𝕜 A Y X, ξ.comp η = id 𝕜 A Y ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- A left `A`-module morphism `ξ : X → Y` is a **`c`-coretraction** if there exists a left
`A`-module morphism `η : Y → X` with `η ∘ ξ = id_X` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsCoretractionWith (c : ℝ) (ξ : BanachLeftModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachLeftModuleHom 𝕜 A Y X, η.comp ξ = id 𝕜 A X ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- A left `A`-module morphism `ξ : X → Y` is a **`c`-isomorphism** if there exists an inverse left
`A`-module morphism `η : Y → X` with `ξ ∘ η = id_Y`, `η ∘ ξ = id_X`, and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsIsomorphismWith (c : ℝ) (ξ : BanachLeftModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachLeftModuleHom 𝕜 A Y X,
    ξ.comp η = id 𝕜 A Y ∧ η.comp ξ = id 𝕜 A X ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- Composition of left-module `c₁`- and `c₂`-retractions is a `(c₁ * c₂)`-retraction. -/
theorem IsRetractionWith.comp {c₁ c₂ : ℝ} {ξ₁ : BanachLeftModuleHom 𝕜 A Y Z}
    {ξ₂ : BanachLeftModuleHom 𝕜 A X Y} (h₁ : ξ₁.IsRetractionWith c₁)
    (h₂ : ξ₂.IsRetractionWith c₂) : (ξ₁.comp ξ₂).IsRetractionWith (c₁ * c₂) := by
  obtain ⟨η₁, hη₁, hn₁⟩ := h₁
  obtain ⟨η₂, hη₂, hn₂⟩ := h₂
  have hc₁ : 0 ≤ c₁ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hn₁
  refine ⟨η₂.comp η₁, ?_, ?_⟩
  · ext z
    have h2 : ξ₂ (η₂ (η₁ z)) = η₁ z := congr($hη₂ (η₁ z))
    have h1 : ξ₁ (η₁ z) = z := congr($hη₁ z)
    change ξ₁ (ξ₂ (η₂ (η₁ z))) = z
    rw [h2, h1]
  · calc ‖ξ₁.comp ξ₂‖ * ‖η₂.comp η₁‖
        ≤ (‖ξ₁‖ * ‖ξ₂‖) * (‖η₂‖ * ‖η₁‖) :=
          mul_le_mul (norm_comp_le _ _) (norm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ = (‖ξ₁‖ * ‖η₁‖) * (‖ξ₂‖ * ‖η₂‖) := by ring
      _ ≤ c₁ * c₂ := mul_le_mul hn₁ hn₂ (by positivity) hc₁

/-- Composition of left-module `c₁`- and `c₂`-coretractions is a `(c₁ * c₂)`-coretraction. -/
theorem IsCoretractionWith.comp {c₁ c₂ : ℝ} {ξ₁ : BanachLeftModuleHom 𝕜 A Y Z}
    {ξ₂ : BanachLeftModuleHom 𝕜 A X Y} (h₁ : ξ₁.IsCoretractionWith c₁)
    (h₂ : ξ₂.IsCoretractionWith c₂) : (ξ₁.comp ξ₂).IsCoretractionWith (c₁ * c₂) := by
  obtain ⟨η₁, hη₁, hn₁⟩ := h₁
  obtain ⟨η₂, hη₂, hn₂⟩ := h₂
  have hc₁ : 0 ≤ c₁ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hn₁
  refine ⟨η₂.comp η₁, ?_, ?_⟩
  · ext x
    have h1 : η₁ (ξ₁ (ξ₂ x)) = ξ₂ x := congr($hη₁ (ξ₂ x))
    have h2 : η₂ (ξ₂ x) = x := congr($hη₂ x)
    change η₂ (η₁ (ξ₁ (ξ₂ x))) = x
    rw [h1, h2]
  · calc ‖ξ₁.comp ξ₂‖ * ‖η₂.comp η₁‖
        ≤ (‖ξ₁‖ * ‖ξ₂‖) * (‖η₂‖ * ‖η₁‖) :=
          mul_le_mul (norm_comp_le _ _) (norm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ = (‖ξ₁‖ * ‖η₁‖) * (‖ξ₂‖ * ‖η₂‖) := by ring
      _ ≤ c₁ * c₂ := mul_le_mul hn₁ hn₂ (by positivity) hc₁

end LeftPrecompAndRetractions

/-- Over `ℝ` or `ℂ`, taking Banach-space adjoints is a linear isometry from
`BanachLeftModuleHom 𝕜 A X Y` into `BanachRightModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X)`. -/
def precompDualLI {𝕜 A X Y : Type*} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] :
    BanachLeftModuleHom 𝕜 A X Y →ₗᵢ[𝕜]
      BanachRightModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toFun := precompDual
  map_add' φ ψ := by ext g x; exact g.map_add (φ x) (ψ x)
  map_smul' c φ := by ext g x; exact g.map_smul c (φ x)
  norm_map' φ := ContinuousLinearMap.norm_precomp φ.toCLM

end BanachLeftModuleHom

namespace BanachRightModuleHom

section RightPrecompAndRetractions

variable {𝕜 A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [BanachRightModule 𝕜 A Z]

/-- Banach-space adjoint of a right `A`-module morphism `φ : X → Y`, yielding a left `A`-module
morphism `StrongDual 𝕜 Y → StrongDual 𝕜 X`. -/
def precompDual (φ : BanachRightModuleHom 𝕜 A X Y) :
    BanachLeftModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toCLM := ContinuousLinearMap.precomp 𝕜 φ.toCLM
  map_actLeft' a g := by ext x; simp

@[simp]
theorem precompDual_apply (φ : BanachRightModuleHom 𝕜 A X Y) (g : StrongDual 𝕜 Y) (x : X) :
    φ.precompDual g x = g (φ x) := rfl

theorem norm_precompDual_le (φ : BanachRightModuleHom 𝕜 A X Y) :
    ‖φ.precompDual‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.norm_precomp_le φ.toCLM

/-- A right `A`-module morphism `ξ : X → Y` is a **`c`-retraction** if there exists a right
`A`-module morphism `η : Y → X` with `ξ ∘ η = id_Y` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsRetractionWith (c : ℝ) (ξ : BanachRightModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachRightModuleHom 𝕜 A Y X, ξ.comp η = id 𝕜 A Y ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- A right `A`-module morphism `ξ : X → Y` is a **`c`-coretraction** if there exists a right
`A`-module morphism `η : Y → X` with `η ∘ ξ = id_X` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsCoretractionWith (c : ℝ) (ξ : BanachRightModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachRightModuleHom 𝕜 A Y X, η.comp ξ = id 𝕜 A X ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- A right `A`-module morphism `ξ : X → Y` is a **`c`-isomorphism** if there exists an inverse
right `A`-module morphism `η : Y → X` with `ξ ∘ η = id_Y`, `η ∘ ξ = id_X`, and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsIsomorphismWith (c : ℝ) (ξ : BanachRightModuleHom 𝕜 A X Y) : Prop :=
  ∃ η : BanachRightModuleHom 𝕜 A Y X,
    ξ.comp η = id 𝕜 A Y ∧ η.comp ξ = id 𝕜 A X ∧ ‖ξ‖ * ‖η‖ ≤ c

end RightPrecompAndRetractions

/-- Over `ℝ` or `ℂ`, taking Banach-space adjoints is a linear isometry from
`BanachRightModuleHom 𝕜 A X Y` into `BanachLeftModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X)`. -/
def precompDualLI {𝕜 A X Y : Type*} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y] :
    BanachRightModuleHom 𝕜 A X Y →ₗᵢ[𝕜]
      BanachLeftModuleHom 𝕜 A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toFun := precompDual
  map_add' φ ψ := by ext g x; exact g.map_add (φ x) (ψ x)
  map_smul' c φ := by ext g x; exact g.map_smul c (φ x)
  norm_map' φ := ContinuousLinearMap.norm_precomp φ.toCLM

end BanachRightModuleHom

private theorem norm_precomp_mul_le {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {c : ℝ}
    (f : X →L[𝕜] Y) (g : Y →L[𝕜] X) (h : ‖f‖ * ‖g‖ ≤ c) :
    ‖(ContinuousLinearMap.precomp 𝕜 f : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)‖ *
      ‖(ContinuousLinearMap.precomp 𝕜 g : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y)‖ ≤ c :=
  (mul_le_mul f.norm_precomp_le g.norm_precomp_le (norm_nonneg _) (norm_nonneg _)).trans h

namespace BanachLeftModuleHom

variable {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]

/-- The adjoint of a left-module `c`-retraction is a right-module `c`-coretraction. -/
theorem IsRetractionWith.precompDual {c : ℝ} {ξ : BanachLeftModuleHom 𝕜 A X Y}
    (h : ξ.IsRetractionWith c) : ξ.precompDual.IsCoretractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext g y; exact congrArg g congr($hη y),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

/-- The adjoint of a left-module `c`-coretraction is a right-module `c`-retraction. -/
theorem IsCoretractionWith.precompDual {c : ℝ} {ξ : BanachLeftModuleHom 𝕜 A X Y}
    (h : ξ.IsCoretractionWith c) : ξ.precompDual.IsRetractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext f x; exact congrArg f congr($hη x),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

end BanachLeftModuleHom

namespace BanachRightModuleHom

variable {𝕜 A X Y : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]

/-- The adjoint of a right-module `c`-retraction is a left-module `c`-coretraction. -/
theorem IsRetractionWith.precompDual {c : ℝ} {ξ : BanachRightModuleHom 𝕜 A X Y}
    (h : ξ.IsRetractionWith c) : ξ.precompDual.IsCoretractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext g y; exact congrArg g congr($hη y),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

/-- The adjoint of a right-module `c`-coretraction is a left-module `c`-retraction. -/
theorem IsCoretractionWith.precompDual {c : ℝ} {ξ : BanachRightModuleHom 𝕜 A X Y}
    (h : ξ.IsCoretractionWith c) : ξ.precompDual.IsRetractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext f x; exact congrArg f congr($hη x),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

end BanachRightModuleHom

end AdjointAndRetractions


/-! ### 9. Bundled Banach `(A, B)`-bimodule morphisms and multiplication morphisms -/

/-- A **bounded `(A, B)`-bimodule morphism** (`φ ∈ {}_A ℬ_B(X, Y)`): a continuous `𝕜`-linear map
`X →L[𝕜] Y` intertwining both the left `A`-actions and the right `B`-actions. -/
@[ext]
structure BanachBimoduleHom (𝕜 A B X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X] [BanachRightModule 𝕜 B X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [BanachLeftModule 𝕜 A Y] [BanachRightModule 𝕜 B Y] where
  /-- Underlying continuous `𝕜`-linear operator. -/
  toCLM : X →L[𝕜] Y
  /-- Equivariance with respect to the left `A`-actions. -/
  map_actLeft' (a : A) (x : X) : toCLM (actLeft 𝕜 a x) = actLeft 𝕜 a (toCLM x)
  /-- Equivariance with respect to the right `B`-actions. -/
  map_actRight' (x : X) (b : B) : toCLM (actRight 𝕜 x b) = actRight 𝕜 (toCLM x) b

namespace BanachBimoduleHom

section AlgebraAndNorm

variable {𝕜 A B X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X] [BanachRightModule 𝕜 B X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] [BanachRightModule 𝕜 B Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [BanachLeftModule 𝕜 A Z] [BanachRightModule 𝕜 B Z]

instance : FunLike (BanachBimoduleHom 𝕜 A B X Y) X Y where
  coe φ := φ.toCLM
  coe_injective _ _ h := BanachBimoduleHom.ext (DFunLike.coe_injective h)

@[simp]
theorem coe_toCLM (φ : BanachBimoduleHom 𝕜 A B X Y) : (φ.toCLM : X → Y) = φ := rfl

@[simp]
theorem toCLM_apply (φ : BanachBimoduleHom 𝕜 A B X Y) (x : X) : φ.toCLM x = φ x := rfl

@[simp]
theorem map_actLeft (φ : BanachBimoduleHom 𝕜 A B X Y) (a : A) (x : X) :
    φ (actLeft 𝕜 a x) = actLeft 𝕜 a (φ x) :=
  φ.map_actLeft' a x

@[simp]
theorem map_actRight (φ : BanachBimoduleHom 𝕜 A B X Y) (x : X) (b : B) :
    φ (actRight 𝕜 x b) = actRight 𝕜 (φ x) b :=
  φ.map_actRight' x b

/-- Forgetful morphism to `BanachLeftModuleHom 𝕜 A X Y`. -/
def toLeftHom (φ : BanachBimoduleHom 𝕜 A B X Y) : BanachLeftModuleHom 𝕜 A X Y :=
  ⟨φ.toCLM, φ.map_actLeft'⟩

/-- Forgetful morphism to `BanachRightModuleHom 𝕜 B X Y`. -/
def toRightHom (φ : BanachBimoduleHom 𝕜 A B X Y) : BanachRightModuleHom 𝕜 B X Y :=
  ⟨φ.toCLM, φ.map_actRight'⟩

instance : Zero (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨⟨0, fun _ _ ↦ (map_zero _).symm, fun _ _ ↦ by simp⟩⟩

instance : Add (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM + ψ.toCLM, fun a x ↦ by simp [map_add], fun x b ↦ by simp [map_add]⟩⟩

instance : Neg (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun φ ↦ ⟨-φ.toCLM, fun a x ↦ by simp, fun x b ↦ by simp⟩⟩

instance : Sub (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun φ ψ ↦ ⟨φ.toCLM - ψ.toCLM, fun a x ↦ by simp [map_sub], fun x b ↦ by simp [map_sub]⟩⟩

instance : SMul ℕ (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun a x ↦ by simp, fun x b ↦ by simp⟩⟩

instance : SMul ℤ (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun n φ ↦ ⟨n • φ.toCLM, fun a x ↦ by simp, fun x b ↦ by simp⟩⟩

instance : SMul 𝕜 (BanachBimoduleHom 𝕜 A B X Y) :=
  ⟨fun c φ ↦ ⟨c • φ.toCLM, fun a x ↦ by simp [map_smul], fun x b ↦ by simp [map_smul]⟩⟩

instance : Norm (BanachBimoduleHom 𝕜 A B X Y) := ⟨fun φ ↦ ‖φ.toCLM‖⟩

instance : Dist (BanachBimoduleHom 𝕜 A B X Y) := ⟨fun φ ψ ↦ dist φ.toCLM ψ.toCLM⟩

@[simp] theorem norm_toCLM (φ : BanachBimoduleHom 𝕜 A B X Y) : ‖φ.toCLM‖ = ‖φ‖ := rfl

instance : SeminormedAddCommGroup (BanachBimoduleHom 𝕜 A B X Y) where
  add_assoc _ _ _ := BanachBimoduleHom.ext (add_assoc _ _ _)
  zero_add _ := BanachBimoduleHom.ext (zero_add _)
  add_zero _ := BanachBimoduleHom.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := BanachBimoduleHom.ext (zero_smul ℕ _)
  nsmul_succ n _ := BanachBimoduleHom.ext (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := BanachBimoduleHom.ext (zero_smul ℤ _)
  zsmul_succ' n _ := BanachBimoduleHom.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BanachBimoduleHom.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := BanachBimoduleHom.ext (neg_add_cancel _)
  add_comm _ _ := BanachBimoduleHom.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BanachBimoduleHom.ext (sub_eq_add_neg _ _)
  dist_self φ := dist_self φ.toCLM
  dist_comm φ ψ := dist_comm φ.toCLM ψ.toCLM
  dist_triangle φ ψ χ := dist_triangle φ.toCLM ψ.toCLM χ.toCLM
  dist_eq φ ψ := dist_eq_norm_neg_add φ.toCLM ψ.toCLM

instance {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    [BanachLeftModule 𝕜 A Y'] [BanachRightModule 𝕜 B Y'] :
    NormedAddCommGroup (BanachBimoduleHom 𝕜 A B X Y') :=
  { (inferInstance : SeminormedAddCommGroup (BanachBimoduleHom 𝕜 A B X Y')) with
    eq_of_dist_eq_zero {φ ψ} h := by
      apply BanachBimoduleHom.ext; ext x
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      have h0 : ‖φ.toCLM - ψ.toCLM‖ = 0 := (dist_eq_norm φ.toCLM ψ.toCLM).symm.trans h
      simpa [h0] using (φ.toCLM - ψ.toCLM).le_opNorm x }

instance : NormedSpace 𝕜 (BanachBimoduleHom 𝕜 A B X Y) where
  one_smul _ := BanachBimoduleHom.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := BanachBimoduleHom.ext (mul_smul _ _ _)
  smul_zero _ := BanachBimoduleHom.ext (smul_zero _)
  smul_add _ _ _ := BanachBimoduleHom.ext (smul_add _ _ _)
  add_smul _ _ _ := BanachBimoduleHom.ext (add_smul _ _ _)
  zero_smul _ := BanachBimoduleHom.ext (zero_smul 𝕜 _)
  norm_smul_le c φ := norm_smul_le c φ.toCLM

instance [T2Space Y] [CompleteSpace (X →L[𝕜] Y)] :
    CompleteSpace (BanachBimoduleHom 𝕜 A B X Y) := by
  let S : Submodule 𝕜 (X →L[𝕜] Y) :=
    BanachLeftModuleHom.rangeSubmodule 𝕜 A X Y ⊓ BanachRightModuleHom.rangeSubmodule 𝕜 B X Y
  have hclL : IsClosed (BanachLeftModuleHom.rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) := by
    have heq : (BanachLeftModuleHom.rangeSubmodule 𝕜 A X Y : Set (X →L[𝕜] Y)) =
        ⋂ (a : A) (x : X), {T : X →L[𝕜] Y | T (actLeft 𝕜 a x) = actLeft 𝕜 a (T x)} := by
      ext T; simp [BanachLeftModuleHom.rangeSubmodule]
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
    · exact (ContinuousLinearMap.apply 𝕜 Y (actLeft 𝕜 a x)).continuous
    · exact (actLeft 𝕜 a).continuous.comp (ContinuousLinearMap.apply 𝕜 Y x).continuous
  have hclR : IsClosed (BanachRightModuleHom.rangeSubmodule 𝕜 B X Y : Set (X →L[𝕜] Y)) := by
    have heq : (BanachRightModuleHom.rangeSubmodule 𝕜 B X Y : Set (X →L[𝕜] Y)) =
        ⋂ (x : X) (b : B), {T : X →L[𝕜] Y | T (actRight 𝕜 x b) = actRight 𝕜 (T x) b} := by
      ext T; simp [BanachRightModuleHom.rangeSubmodule]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun b ↦ isClosed_eq ?_ ?_
    · exact (ContinuousLinearMap.apply 𝕜 Y (actRight 𝕜 x b)).continuous
    · exact ((actRight 𝕜).flip b).continuous.comp (ContinuousLinearMap.apply 𝕜 Y x).continuous
  have hcl : IsClosed (S : Set (X →L[𝕜] Y)) := hclL.inter hclR
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toCLM) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu'
  have hTmem : T ∈ S := hcl.mem_of_tendsto hT (Eventually.of_forall fun n ↦
    ⟨fun a x ↦ (u n).map_actLeft a x, fun x b ↦ (u n).map_actRight x b⟩)
  refine ⟨⟨T, hTmem.1, hTmem.2⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hT ⊢; exact hT

variable (𝕜 A B X) in
/-- Identity morphism of a contractive Banach `(A, B)`-bimodule. -/
def id : BanachBimoduleHom 𝕜 A B X X where
  toCLM := ContinuousLinearMap.id 𝕜 X
  map_actLeft' _ _ := rfl
  map_actRight' _ _ := rfl

@[simp] theorem id_toCLM : (id 𝕜 A B X).toCLM = ContinuousLinearMap.id 𝕜 X := rfl

@[simp] theorem id_apply (x : X) : id 𝕜 A B X x = x := rfl

/-- Composition of bounded `(A, B)`-bimodule morphisms. -/
def comp (ψ : BanachBimoduleHom 𝕜 A B Y Z) (φ : BanachBimoduleHom 𝕜 A B X Y) :
    BanachBimoduleHom 𝕜 A B X Z where
  toCLM := ψ.toCLM.comp φ.toCLM
  map_actLeft' a x := by simp
  map_actRight' x b := by simp

@[simp]
theorem comp_toCLM (ψ : BanachBimoduleHom 𝕜 A B Y Z) (φ : BanachBimoduleHom 𝕜 A B X Y) :
    (ψ.comp φ).toCLM = ψ.toCLM.comp φ.toCLM := rfl

@[simp]
theorem comp_apply (ψ : BanachBimoduleHom 𝕜 A B Y Z) (φ : BanachBimoduleHom 𝕜 A B X Y) (x : X) :
    ψ.comp φ x = ψ (φ x) := rfl

theorem norm_comp_le (ψ : BanachBimoduleHom 𝕜 A B Y Z) (φ : BanachBimoduleHom 𝕜 A B X Y) :
    ‖ψ.comp φ‖ ≤ ‖ψ‖ * ‖φ‖ :=
  ψ.toCLM.opNorm_comp_le φ.toCLM

/-- Banach-space adjoint of an `(A, B)`-bimodule morphism `φ : X → Y`, yielding a `(B, A)`-bimodule
morphism `StrongDual 𝕜 Y → StrongDual 𝕜 X`. -/
def precompDual (φ : BanachBimoduleHom 𝕜 A B X Y) :
    BanachBimoduleHom 𝕜 B A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toCLM := ContinuousLinearMap.precomp 𝕜 φ.toCLM
  map_actLeft' b g := by ext x; simp
  map_actRight' g a := by ext x; simp

@[simp]
theorem precompDual_apply (φ : BanachBimoduleHom 𝕜 A B X Y) (g : StrongDual 𝕜 Y) (x : X) :
    φ.precompDual g x = g (φ x) := rfl

theorem norm_precompDual_le (φ : BanachBimoduleHom 𝕜 A B X Y) :
    ‖φ.precompDual‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.norm_precomp_le φ.toCLM

/-- An `(A, B)`-bimodule morphism `ξ : X → Y` is a **`c`-retraction** if there exists an
`(A, B)`-bimodule morphism `η : Y → X` with `ξ ∘ η = id_Y` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsRetractionWith (c : ℝ) (ξ : BanachBimoduleHom 𝕜 A B X Y) : Prop :=
  ∃ η : BanachBimoduleHom 𝕜 A B Y X, ξ.comp η = id 𝕜 A B Y ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- An `(A, B)`-bimodule morphism `ξ : X → Y` is a **`c`-coretraction** if there exists an
`(A, B)`-bimodule morphism `η : Y → X` with `η ∘ ξ = id_X` and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsCoretractionWith (c : ℝ) (ξ : BanachBimoduleHom 𝕜 A B X Y) : Prop :=
  ∃ η : BanachBimoduleHom 𝕜 A B Y X, η.comp ξ = id 𝕜 A B X ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- An `(A, B)`-bimodule morphism `ξ : X → Y` is a **`c`-isomorphism** if there exists an inverse
`(A, B)`-bimodule morphism `η : Y → X` with `ξ ∘ η = id_Y`, `η ∘ ξ = id_X`, and `‖ξ‖ * ‖η‖ ≤ c`. -/
def IsIsomorphismWith (c : ℝ) (ξ : BanachBimoduleHom 𝕜 A B X Y) : Prop :=
  ∃ η : BanachBimoduleHom 𝕜 A B Y X,
    ξ.comp η = id 𝕜 A B Y ∧ η.comp ξ = id 𝕜 A B X ∧ ‖ξ‖ * ‖η‖ ≤ c

/-- The adjoint of a bimodule `c`-retraction is a bimodule `c`-coretraction. -/
theorem IsRetractionWith.precompDual {c : ℝ} {ξ : BanachBimoduleHom 𝕜 A B X Y}
    (h : ξ.IsRetractionWith c) : ξ.precompDual.IsCoretractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext g y; exact congrArg g congr($hη y),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

/-- The adjoint of a bimodule `c`-coretraction is a bimodule `c`-retraction. -/
theorem IsCoretractionWith.precompDual {c : ℝ} {ξ : BanachBimoduleHom 𝕜 A B X Y}
    (h : ξ.IsCoretractionWith c) : ξ.precompDual.IsRetractionWith c :=
  let ⟨η, hη, hnorm⟩ := h
  ⟨η.precompDual, by ext f x; exact congrArg f congr($hη x),
    norm_precomp_mul_le ξ.toCLM η.toCLM hnorm⟩

end AlgebraAndNorm

/-- Over `ℝ` or `ℂ`, taking Banach-space adjoints is a linear isometry from
`BanachBimoduleHom 𝕜 A B X Y` into `BanachBimoduleHom 𝕜 B A (StrongDual 𝕜 Y) (StrongDual 𝕜 X)`. -/
def precompDualLI {𝕜 A B X Y : Type*} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X] [BanachRightModule 𝕜 B X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [BanachLeftModule 𝕜 A Y] [BanachRightModule 𝕜 B Y] :
    BanachBimoduleHom 𝕜 A B X Y →ₗᵢ[𝕜]
      BanachBimoduleHom 𝕜 B A (StrongDual 𝕜 Y) (StrongDual 𝕜 X) where
  toFun := precompDual
  map_add' φ ψ := by ext g x; exact g.map_add (φ x) (ψ x)
  map_smul' c φ := by ext g x; exact g.map_smul c (φ x)
  norm_map' φ := ContinuousLinearMap.norm_precomp φ.toCLM

end BanachBimoduleHom

/-- Canonical contractive `(A, A)`-bimodule multiplication morphism
`Π_A : A ⊗̂π A → A`, `a ⊗ b ↦ a * b`. -/
def algebraMulBimoduleHom (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A] :
    BanachBimoduleHom 𝕜 A A (TauCeti.CompletedProjectiveTensor 𝕜 A A) A where
  toCLM := TauCeti.CompletedProjectiveTensor.mul' 𝕜 A
  map_actLeft' a m := by
    change TauCeti.CompletedProjectiveTensor.mul' 𝕜 A
      (TauCeti.CompletedProjectiveTensor.mapL (ContinuousLinearMap.mul 𝕜 A a) (.id 𝕜 A) m) =
      a * TauCeti.CompletedProjectiveTensor.mul' 𝕜 A m
    rw [← TauCeti.CompletedProjectiveTensor.mulLeft_apply,
      TauCeti.CompletedProjectiveTensor.mul'_mulLeft_apply]
  map_actRight' m b := by
    change TauCeti.CompletedProjectiveTensor.mul' 𝕜 A
      (TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 A)
        ((ContinuousLinearMap.mul 𝕜 A).flip b) m) =
      TauCeti.CompletedProjectiveTensor.mul' 𝕜 A m * b
    rw [← TauCeti.CompletedProjectiveTensor.mulRight_apply,
      TauCeti.CompletedProjectiveTensor.mul'_mulRight_apply]

/-- Canonical contractive `(A, A)`-bimodule multiplication morphism
`Π_{A_+} : A_+ ⊗̂π A_+ → A_+`, `u ⊗ v ↦ u * v` on the `ℓ^1`-unitization. -/
def unitizationMulBimoduleHom (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A] :
    BanachBimoduleHom 𝕜 A A
      (TauCeti.CompletedProjectiveTensor 𝕜 (WithLp 1 (Unitization 𝕜 A))
        (WithLp 1 (Unitization 𝕜 A)))
      (WithLp 1 (Unitization 𝕜 A)) where
  toCLM := TauCeti.CompletedProjectiveTensor.mul' 𝕜 (WithLp 1 (Unitization 𝕜 A))
  map_actLeft' a m := by
    let A₁ := WithLp 1 (Unitization 𝕜 A)
    let ι := WithLp.unitizationInrL 𝕜 A
    have heq : actLeft 𝕜 (X := A₁) a = ContinuousLinearMap.mul 𝕜 A₁ (ι a) := rfl
    change TauCeti.CompletedProjectiveTensor.mul' 𝕜 A₁
      (TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 (X := A₁) a) (.id 𝕜 A₁) m) =
      ι a * TauCeti.CompletedProjectiveTensor.mul' 𝕜 A₁ m
    rw [heq, ← TauCeti.CompletedProjectiveTensor.mulLeft_apply,
      TauCeti.CompletedProjectiveTensor.mul'_mulLeft_apply]
  map_actRight' m b := by
    let A₁ := WithLp 1 (Unitization 𝕜 A)
    let ι := WithLp.unitizationInrL 𝕜 A
    have heq : (actRight 𝕜 (X := A₁)).flip b = (ContinuousLinearMap.mul 𝕜 A₁).flip (ι b) := rfl
    change TauCeti.CompletedProjectiveTensor.mul' 𝕜 A₁
      (TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 A₁) ((actRight 𝕜 (X := A₁)).flip b) m) =
      TauCeti.CompletedProjectiveTensor.mul' 𝕜 A₁ m * ι b
    rw [heq, ← TauCeti.CompletedProjectiveTensor.mulRight_apply,
      TauCeti.CompletedProjectiveTensor.mul'_mulRight_apply]

end BanachAlgebra
