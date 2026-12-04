module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.FiniteRank.Biproduct

import TauCeti.Topology.VectorBundle.FiniteRank.Complement
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Continuous Global Section Modules and the Serre–Swan Projectivity Theorem

This module develops the $C(B, \mathbb{K})$-module $\Gamma(B, E)$ of continuous global sections
(`Bundle.ContSection`) of a topological vector bundle $E \to B$, its functoriality under
total-space-continuous fiberwise linear maps and finite-rank coordinate bundle morphisms, canonical
identifications for trivial bundles and Whitney sums, and Swan's projectivity and finite generation
theorem over compact normal bases.

## Main declarations

- `Bundle.ContSection`, `Bundle.ContSection.evalLinearMap`
- `Bundle.ContSection.mapLinearMap`, `Bundle.ContSection.mapOfHomSection`,
  `Bundle.ContSection.congrLinearEquiv`, `Bundle.ContSection.congrOfFiniteDimensional`,
  `Bundle.ContSection.congrOfBijective`, `Bundle.ContSection.pointIndexedCoreLinearEquiv`
- `Bundle.ContSection.mapCoordinateHom`, `Bundle.ContSection.mapCoreHom`,
  `Bundle.ContSection.mapCoreIso`, `Bundle.ContSection.trivialLinearEquiv`,
  `Bundle.ContSection.trivialFinLinearEquiv`, `Bundle.ContSection.trivialCoreLinearEquiv`,
  `Bundle.ContSection.prodLinearEquiv`, `Bundle.ContSection.whitneySumCoreLinearEquiv`
- `Bundle.ContSection.coreOfModelEquiv`, `Bundle.ContSection.coreOfModelEquivLinearEquiv`,
  `Bundle.ContSection.exists_compl_core_equiv_free`, `Bundle.ContSection.exists_compl_equiv_free`,
  `Bundle.ContSection.exists_split_free`, `Bundle.ContSection.instModuleProjective`,
  `Bundle.ContSection.instModuleFinite`
- `Bundle.ContSection.unitInterval_trivial_witness`, `Bundle.ContSection.indicatorTrivialSection`,
  `Bundle.ContSection.not_continuous_totalSpaceMk_indicatorTrivialSection`
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Function Set
open scoped Topology

namespace Bundle

/-- A bundled continuous global section of a topological bundle `E → B` with scalar parameter `𝕜`
and model fiber `F`: a dependent function `s : ∀ x : B, E x` whose induced section map `x ↦
TotalSpace.mk' F x (s x)` into the total space is continuous. -/
@[nolint unusedArguments] structure ContSection (𝕜 : Type*) (F : Type*) {B : Type*} (E : B → Type*)
    [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] where
  /-- The underlying dependent section assigning a fiber element `toFun x : E x` to each `x : B`. -/
  protected toFun : ∀ x : B, E x
  /-- Continuity of the induced section map `x ↦ TotalSpace.mk' F x (toFun x)` into the total
  space. -/
  protected continuous_toTotalSpace : Continuous fun x : B ↦ TotalSpace.mk' F x (toFun x)

namespace ContSection

section Basic

variable {𝕜 F B : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]

/-- Bundled continuous global sections coerce to dependent functions `∀ x : B, E x`. -/
instance instDFunLike : DFunLike (ContSection 𝕜 F E) B E where
  coe := ContSection.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

/-- Coercion of `ContSection.mk s hs` recovers the underlying dependent function `s`. -/
@[simp, grind =]
theorem coe_mk (s : ∀ x : B, E x) (hs : Continuous fun x : B ↦ TotalSpace.mk' F x (s x)) :
    ⇑(mk (𝕜 := 𝕜) s hs) = s := by rfl

/-- Coercion of bundled continuous sections to dependent functions is injective. -/
theorem coe_inj {s t : ContSection 𝕜 F E} (h : (s : ∀ x : B, E x) = t) : s = t := DFunLike.ext' h

/-- Coercion from `ContSection 𝕜 F E` to `∀ x : B, E x` is injective. -/
theorem coe_injective : Injective ((↑) : ContSection 𝕜 F E → ∀ x : B, E x) := DFunLike.coe_injective

/-- Two bundled continuous sections are equal if and only if they agree at every base point. -/
@[ext] theorem ext {s t : ContSection 𝕜 F E} (h : ∀ x : B, s x = t x) : s = t := DFunLike.ext s t h

/-- The total-space section map `x ↦ TotalSpace.mk' F x (s x)` of a bundled continuous section `s`
is continuous. -/
theorem continuous_totalSpaceMk (s : ContSection 𝕜 F E) :
    Continuous fun x : B ↦ TotalSpace.mk' F x (s x) := s.continuous_toTotalSpace

end Basic

section ModuleStructure

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The zero continuous global section of a topological vector bundle. -/
instance instZero : Zero (ContSection 𝕜 F E) := ⟨⟨0, Trivialization.continuous_zeroSection 𝕜⟩⟩

/-- The space of continuous global sections is inhabited by the zero section. -/
instance instInhabited : Inhabited (ContSection 𝕜 F E) := ⟨0⟩

/-- Coercion of the zero continuous global section to a dependent function is `0`. -/
@[simp, norm_cast, grind =] theorem coe_zero : ⇑(0 : ContSection 𝕜 F E) = 0 := by rfl

/-- Pointwise evaluation of the zero section gives `0` in each fiber. -/
@[grind =] theorem zero_apply (x : B) : (0 : ContSection 𝕜 F E) x = 0 := by rfl

/-- Pointwise addition of continuous global sections of a topological vector bundle. -/
instance instAdd : Add (ContSection 𝕜 F E) :=
  ⟨fun s t ↦ ⟨⇑s + ⇑t, by
    exact s.continuous_totalSpaceMk.add_section 𝕜 t.continuous_totalSpaceMk⟩⟩

/-- Coercion of a sum of continuous global sections is the pointwise sum of the underlying
functions. -/
@[simp, norm_cast, grind =] theorem coe_add (s t : ContSection 𝕜 F E) : ⇑(s + t) = ⇑s + ⇑t := by rfl

/-- Pointwise evaluation of a sum of continuous global sections. -/
@[grind =] theorem add_apply (s t : ContSection 𝕜 F E) (x : B) : (s + t) x = s x + t x := by rfl

/-- Pointwise negation of a continuous global section of a topological vector bundle. -/
instance instNeg : Neg (ContSection 𝕜 F E) :=
  ⟨fun s ↦ ⟨-⇑s, by
    exact ((continuous_const (y := (-1 : 𝕜))).smul_totalSpace
      s.continuous_totalSpaceMk).congr fun x ↦
        congrArg (TotalSpace.mk' F x) (neg_one_smul 𝕜 (s x))⟩⟩

/-- Coercion of the negation of a continuous global section is the pointwise negation of the
underlying function. -/
@[simp, norm_cast, grind =] theorem coe_neg (s : ContSection 𝕜 F E) : ⇑(-s) = -⇑s := by rfl

/-- Pointwise evaluation of the negation of a continuous global section. -/
@[grind =] theorem neg_apply (s : ContSection 𝕜 F E) (x : B) : (-s) x = -s x := by rfl

/-- Pointwise subtraction of continuous global sections of a topological vector bundle. -/
instance instSub : Sub (ContSection 𝕜 F E) :=
  ⟨fun s t ↦ ⟨⇑s - ⇑t, by
    exact (s.continuous_totalSpaceMk.add_section 𝕜
      (-t).continuous_totalSpaceMk).congr fun x ↦
        congrArg (TotalSpace.mk' F x) (sub_eq_add_neg (s x) (t x)).symm⟩⟩

/-- Coercion of a difference of continuous global sections is the pointwise difference of the
underlying functions. -/
@[simp, norm_cast, grind =] theorem coe_sub (s t : ContSection 𝕜 F E) : ⇑(s - t) = ⇑s - ⇑t := by rfl

/-- Pointwise evaluation of a difference of continuous global sections. -/
@[grind =] theorem sub_apply (s t : ContSection 𝕜 F E) (x : B) : (s - t) x = s x - t x := by rfl

/-- Pointwise `ℕ`-scalar multiplication on continuous global sections. -/
instance instSMulNat : SMul ℕ (ContSection 𝕜 F E) :=
  ⟨fun n s ↦ ⟨n • ⇑s, by
    exact ((continuous_const (y := (n : 𝕜))).smul_totalSpace
      s.continuous_totalSpaceMk).congr fun x ↦
        congrArg (TotalSpace.mk' F x) (Nat.cast_smul_eq_nsmul 𝕜 n (s x))⟩⟩

/-- Coercion of a `ℕ`-scalar multiple of a continuous global section is pointwise `ℕ`-scalar
multiplication. -/
@[simp, norm_cast, grind =]
theorem coe_nsmul (n : ℕ) (s : ContSection 𝕜 F E) : ⇑(n • s) = n • ⇑s := by rfl

/-- Pointwise `ℤ`-scalar multiplication on continuous global sections. -/
instance instSMulInt : SMul ℤ (ContSection 𝕜 F E) :=
  ⟨fun z s ↦ ⟨z • ⇑s, by
    exact ((continuous_const (y := (z : 𝕜))).smul_totalSpace
      s.continuous_totalSpaceMk).congr fun x ↦
        congrArg (TotalSpace.mk' F x) (Int.cast_smul_eq_zsmul 𝕜 z (s x))⟩⟩

/-- Coercion of a `ℤ`-scalar multiple of a continuous global section is pointwise `ℤ`-scalar
multiplication. -/
@[simp, norm_cast, grind =]
theorem coe_zsmul (z : ℤ) (s : ContSection 𝕜 F E) : ⇑(z • s) = z • ⇑s := by rfl

/-- Continuous global sections of a topological vector bundle form an abelian group under pointwise
addition. -/
instance instAddCommGroup : AddCommGroup (ContSection 𝕜 F E) :=
  coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun s n ↦ coe_nsmul n s) (fun s z ↦ coe_zsmul z s)

/-- Constant fiberwise `𝕜`-scalar multiplication on continuous global sections. -/
instance instSMul : SMul 𝕜 (ContSection 𝕜 F E) :=
  ⟨fun c s ↦ ⟨c • ⇑s, by
    exact continuous_const.smul_totalSpace s.continuous_totalSpaceMk⟩⟩

/-- Coercion of a constant `𝕜`-scalar multiple of a continuous global section is pointwise scalar
multiplication. -/
@[simp, norm_cast, grind =]
theorem coe_smul (c : 𝕜) (s : ContSection 𝕜 F E) : ⇑(c • s) = c • ⇑s := by rfl

/-- Pointwise evaluation of a constant scalar multiple of a continuous global section. -/
@[grind =]
theorem smul_apply (c : 𝕜) (s : ContSection 𝕜 F E) (x : B) : (c • s) x = c • s x := by rfl

/-- Continuous global sections of a topological vector bundle form a `𝕜`-module under constant
scalar multiplication. -/
instance instModule : Module 𝕜 (ContSection 𝕜 F E) := coe_injective.module 𝕜
    (AddMonoidHom.mk' (fun s : ContSection 𝕜 F E ↦ (s : ∀ x : B, E x)) coe_add) coe_smul

/-- Fiberwise scalar multiplication of continuous global sections by continuous scalar functions `f
: C(B, 𝕜)`. -/
instance instSMulContinuousMap : SMul C(B, 𝕜) (ContSection 𝕜 F E) :=
  ⟨fun f s ↦ ⟨fun x ↦ f x • s x, by
    exact f.continuous.smul_totalSpace s.continuous_totalSpaceMk⟩⟩

/-- Coercion of a `C(B, 𝕜)`-scalar multiple of a continuous global section is pointwise fiberwise
scalar multiplication. -/
@[simp, grind =] theorem coe_continuousMap_smul (f : C(B, 𝕜)) (s : ContSection 𝕜 F E) :
    ⇑(f • s) = fun x ↦ f x • s x := by rfl

/-- Pointwise evaluation of a `C(B, 𝕜)`-scalar multiple of a continuous global section. -/
@[grind =] theorem continuousMap_smul_apply (f : C(B, 𝕜)) (s : ContSection 𝕜 F E) (x : B) :
    (f • s) x = f x • s x := by rfl

/-- Continuous global sections of a topological vector bundle form a module over the ring `C(B, 𝕜)`
of continuous scalar-valued functions on the base. -/
instance instModuleContinuousMap : Module C(B, 𝕜) (ContSection 𝕜 F E) where
  smul_add f s t := by ext x; exact smul_add (f x) (s x) (t x)
  add_smul f g s := by ext x; exact add_smul (f x) (g x) (s x)
  mul_smul f g s := by ext x; exact mul_smul (f x) (g x) (s x)
  one_smul s := by ext x; exact one_smul 𝕜 (s x)
  zero_smul s := by ext x; exact zero_smul 𝕜 (s x)
  smul_zero f := by ext x; exact smul_zero (f x)

/-- Constant `𝕜`-scalar multiplication and function-ring `C(B, 𝕜)`-scalar multiplication on
`ContSection 𝕜 F E` form a scalar tower. -/
instance instIsScalarTowerContinuousMap : IsScalarTower 𝕜 C(B, 𝕜) (ContSection 𝕜 F E) where
  smul_assoc c f s := by ext x; exact smul_assoc c (f x) (s x)

/-- Fiberwise evaluation `s ↦ s x` of continuous global sections at a base point `x : B` as a
`𝕜`-linear map. -/
def evalLinearMap (x : B) : ContSection 𝕜 F E →ₗ[𝕜] E x where
  toFun s := s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `evalLinearMap`. -/
theorem evalLinearMap_def (x : B) :
    (evalLinearMap x : ContSection 𝕜 F E →ₗ[𝕜] E x) =
      { toFun := fun s ↦ s x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Applying `evalLinearMap x` to a continuous global section `s` evaluates `s` at `x`. -/
@[simp, grind =]
theorem evalLinearMap_apply (x : B) (s : ContSection 𝕜 F E) : evalLinearMap x s = s x := by rfl

end ModuleStructure

section Functoriality

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- Functorial `C(B, 𝕜)`-linear pushforward of continuous global sections along a family of
continuous `𝕜`-linear fiber maps whose induced total-space map is continuous. -/
def mapLinearMap (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2)) :
    ContSection 𝕜 F₁ E₁ →ₗ[C(B, 𝕜)] ContSection 𝕜 F₂ E₂ where
  toFun s := ⟨fun x ↦ φ x (s x), hφ.comp s.continuous_totalSpaceMk⟩
  map_add' s t := by ext x; exact (φ x).map_add (s x) (t x)
  map_smul' f s := by ext x; exact (φ x).map_smul (f x) (s x)

/-- Definitional characterization of `mapLinearMap` on sections. -/
theorem mapLinearMap_def (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2))
    (s : ContSection 𝕜 F₁ E₁) :
    mapLinearMap φ hφ s = ⟨fun x ↦ φ x (s x), hφ.comp s.continuous_totalSpaceMk⟩ := by rfl

/-- Pointwise evaluation of `mapLinearMap φ hφ` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapLinearMap_apply (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2))
    (s : ContSection 𝕜 F₁ E₁) (x : B) :
    mapLinearMap φ hφ s x = φ x (s x) := by rfl

/-- Pushing forward continuous global sections along the fiberwise identity yields the identity
`C(B, 𝕜)`-linear map. -/
@[simp] theorem mapLinearMap_id :
    mapLinearMap (fun x ↦ ContinuousLinearMap.id 𝕜 (E₁ x)) continuous_id =
      (LinearMap.id : ContSection 𝕜 F₁ E₁ →ₗ[C(B, 𝕜)] ContSection 𝕜 F₁ E₁) := by
  ext s x; rfl

/-- Functoriality of `mapLinearMap` under fiberwise composition of continuous bundle maps. -/
theorem mapLinearMap_comp {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
    {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
    [∀ x, TopologicalSpace (E₃ x)] [TopologicalSpace (TotalSpace F₃ E₃)]
    [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃] (ψ : ∀ x, E₂ x →L[𝕜] E₃ x)
    (hψ : Continuous fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₃ p.proj (ψ p.proj p.2))
    (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2)) :
    mapLinearMap (fun x ↦ (ψ x).comp (φ x)) (hψ.comp hφ) =
      (mapLinearMap ψ hψ).comp (mapLinearMap φ hφ) := by
  ext s x; rfl

section HomSection

variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- The `C(B, 𝕜)`-linear pushforward on continuous global sections induced by a continuous global
section of the homomorphism bundle `Hom(E₁, E₂)`. -/
noncomputable def mapOfHomSection (φ : ContSection 𝕜 (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x)) :
    ContSection 𝕜 F₁ E₁ →ₗ[C(B, 𝕜)] ContSection 𝕜 F₂ E₂ :=
  mapLinearMap (fun x ↦ φ x)
    ((φ.continuous_totalSpaceMk.comp (FiberBundle.continuous_proj F₁ E₁)).clm_bundle_apply
      continuous_id)

/-- Definitional expansion of `mapOfHomSection` in terms of `mapLinearMap`. -/
theorem mapOfHomSection_def (φ : ContSection 𝕜 (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x)) :
    mapOfHomSection φ =
      mapLinearMap (fun x ↦ φ x)
        ((φ.continuous_totalSpaceMk.comp (FiberBundle.continuous_proj F₁ E₁)).clm_bundle_apply
          continuous_id) := by rfl

/-- Pointwise evaluation of `mapOfHomSection φ` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapOfHomSection_apply
    (φ : ContSection 𝕜 (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x))
    (s : ContSection 𝕜 F₁ E₁) (x : B) : mapOfHomSection φ s x = φ x (s x) := by rfl

end HomSection

/-- A family of continuous `𝕜`-linear fiber equivalences whose forward and inverse maps are both
continuous on total spaces induces a `C(B, 𝕜)`-linear equivalence on continuous global sections. -/
def congrLinearEquiv (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (he_symm : Continuous fun p : TotalSpace F₂ E₂ ↦
      TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.2)) :
    ContSection 𝕜 F₁ E₁ ≃ₗ[C(B, 𝕜)] ContSection 𝕜 F₂ E₂ :=
  LinearEquiv.ofLinearMap
    (mapLinearMap (fun x ↦ (e x).toContinuousLinearMap) he)
    (mapLinearMap (fun x ↦ (e x).symm.toContinuousLinearMap) he_symm)
    (by ext s x; exact (e x).apply_symm_apply (s x))
    (by ext s x; exact (e x).symm_apply_apply (s x))

/-- Definitional relation between `congrLinearEquiv` and `mapLinearMap`. -/
theorem congrLinearEquiv_toLinearMap (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (he_symm : Continuous fun p : TotalSpace F₂ E₂ ↦
      TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.2)) :
    (congrLinearEquiv e he he_symm).toLinearMap =
      mapLinearMap (fun x ↦ (e x).toContinuousLinearMap) he := by rfl

/-- Pointwise evaluation of `congrLinearEquiv e he he_symm` on a continuous global section `s` at
`x : B`. -/
@[simp, grind =] theorem congrLinearEquiv_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (he_symm : Continuous fun p : TotalSpace F₂ E₂ ↦
      TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.2))
    (s : ContSection 𝕜 F₁ E₁) (x : B) :
    congrLinearEquiv e he he_symm s x = e x (s x) := by rfl

/-- Pointwise evaluation of `(congrLinearEquiv e he he_symm).symm` on a continuous global section
`s` at `x : B`. -/
@[simp, grind =] theorem congrLinearEquiv_symm_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (he_symm : Continuous fun p : TotalSpace F₂ E₂ ↦
      TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.2))
    (s : ContSection 𝕜 F₂ E₂) (x : B) :
    (congrLinearEquiv e he he_symm).symm s x = (e x).symm (s x) := by rfl

section FiniteDimensionalEquiv

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

/-- Over a complete scalar field with finite-dimensional source model fiber, any total-space-
continuous family of fiberwise continuous linear equivalences automatically has a continuous
inverse on total spaces and therefore induces a `C(B, 𝕜)`-linear section-module isomorphism. -/
def congrOfFiniteDimensional (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2)) :
    ContSection 𝕜 F₁ E₁ ≃ₗ[C(B, 𝕜)] ContSection 𝕜 F₂ E₂ :=
  congrLinearEquiv e he (TauCeti.continuous_bundle_symm e he)

/-- Definitional expansion of `congrOfFiniteDimensional`. -/
theorem congrOfFiniteDimensional_def (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2)) :
    congrOfFiniteDimensional e he =
      congrLinearEquiv e he (TauCeti.continuous_bundle_symm e he) := by rfl

/-- Pointwise evaluation of `congrOfFiniteDimensional e he` on a continuous global section `s` at
`x : B`. -/
@[simp, grind =] theorem congrOfFiniteDimensional_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (s : ContSection 𝕜 F₁ E₁) (x : B) :
    congrOfFiniteDimensional e he s x = e x (s x) := by rfl

/-- Pointwise evaluation of `(congrOfFiniteDimensional e he).symm` on a continuous global section
`s` at `x : B`. -/
@[simp, grind =] theorem congrOfFiniteDimensional_symm_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.2))
    (s : ContSection 𝕜 F₂ E₂) (x : B) :
    (congrOfFiniteDimensional e he).symm s x = (e x).symm (s x) := by rfl

variable [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- Over a complete scalar field with finite-dimensional source model fiber, a total-space-
continuous family of fiberwise bijective continuous linear maps induces a `C(B, 𝕜)`-linear
isomorphism of continuous global section modules. -/
noncomputable def congrOfBijective (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2))
    (hbij : ∀ x, Bijective (φ x)) :
    ContSection 𝕜 F₁ E₁ ≃ₗ[C(B, 𝕜)] ContSection 𝕜 F₂ E₂ :=
  let e : ∀ x, E₁ x ≃L[𝕜] E₂ x := fun x ↦
    let := FiberBundle.t2Space F₁ E₁ x
    let := FiberBundle.t2Space F₂ E₂ x
    let := VectorBundle.finiteDimensional 𝕜 F₁ E₁ x
    (LinearEquiv.ofBijective (φ x).toLinearMap (hbij x)).toContinuousLinearEquiv
  congrOfFiniteDimensional e (hφ.congr fun _ ↦ rfl)

/-- Pointwise evaluation of `congrOfBijective φ hφ hbij` on a continuous global section `s` at
`x : B`. -/
@[simp, grind =] theorem congrOfBijective_apply (φ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hφ : Continuous fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (φ p.proj p.2))
    (hbij : ∀ x, Bijective (φ x)) (s : ContSection 𝕜 F₁ E₁) (x : B) :
    congrOfBijective φ hφ hbij s x = φ x (s x) := by rfl

end FiniteDimensionalEquiv

variable (𝕜 F₁ E₁) in
/-- Preferred-chart reconstruction identifies continuous global sections of the point-indexed
coordinate core `TauCeti.pointIndexedCore 𝕜 F₁ E₁` with continuous global sections of `E₁`,
without any completeness, finite-dimensionality, or fiber-topology assumptions. -/
noncomputable def pointIndexedCoreLinearEquiv :
    ContSection 𝕜 F₁ (TauCeti.pointIndexedCore 𝕜 F₁ E₁).Fiber ≃ₗ[C(B, 𝕜)]
      ContSection 𝕜 F₁ E₁ :=
  congrLinearEquiv (TauCeti.pointIndexedCoreFiberEquiv 𝕜 F₁ E₁)
    ((TauCeti.pointIndexedCoreHomeomorph 𝕜 F₁ E₁).continuous.congr
      (TauCeti.pointIndexedCoreHomeomorph_apply 𝕜 F₁ E₁))
    ((TauCeti.pointIndexedCoreHomeomorph 𝕜 F₁ E₁).symm.continuous.congr
      (TauCeti.pointIndexedCoreHomeomorph_symm_apply 𝕜 F₁ E₁))

/-- Pointwise evaluation of `pointIndexedCoreLinearEquiv 𝕜 F₁ E₁` on a continuous global section `s`
at `x : B`. -/
@[simp, grind =] theorem pointIndexedCoreLinearEquiv_apply
    (s : ContSection 𝕜 F₁ (TauCeti.pointIndexedCore 𝕜 F₁ E₁).Fiber) (x : B) :
    pointIndexedCoreLinearEquiv 𝕜 F₁ E₁ s x =
      TauCeti.pointIndexedCoreFiberEquiv 𝕜 F₁ E₁ x (s x) := by rfl

/-- Pointwise evaluation of `(pointIndexedCoreLinearEquiv 𝕜 F₁ E₁).symm` on a continuous global
section `s` at `x : B`. -/
@[simp, grind =] theorem pointIndexedCoreLinearEquiv_symm_apply (s : ContSection 𝕜 F₁ E₁) (x : B) :
    (pointIndexedCoreLinearEquiv 𝕜 F₁ E₁).symm s x =
      (TauCeti.pointIndexedCoreFiberEquiv 𝕜 F₁ E₁ x).symm (s x) := by rfl

end Functoriality

section CoreBridge

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

section CoordinateHom

variable {F G ι κ : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {Z : VectorBundleCore 𝕜 B F ι} {W : VectorBundleCore 𝕜 B G κ}

/-- Functorial `C(B, 𝕜)`-linear pushforward of continuous global sections along a coordinate
morphism `VectorBundleCore.CoordinateHom Z W` between vector bundle cores. -/
def mapCoordinateHom (a : VectorBundleCore.CoordinateHom Z W) :
    ContSection 𝕜 F Z.Fiber →ₗ[C(B, 𝕜)] ContSection 𝕜 G W.Fiber where
  toFun s :=
    ⟨fun x ↦ a.fiberMap x (s x),
      (a.continuous_totalSpaceMap.comp s.continuous_totalSpaceMk).congr fun x ↦
        congrFun a.totalSpaceMap_def (TotalSpace.mk' F x (s x))⟩
  map_add' s t := by ext x; exact (a.fiberMap x).map_add (s x) (t x)
  map_smul' f s := by ext x; exact (a.fiberMap x).map_smul (f x) (s x)

/-- Pointwise evaluation of `mapCoordinateHom a` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapCoordinateHom_apply (a : VectorBundleCore.CoordinateHom Z W)
    (s : ContSection 𝕜 F Z.Fiber) (x : B) :
    mapCoordinateHom a s x = a.fiberMap x (s x) := by rfl

end CoordinateHom

/-- Functorial `C(B, 𝕜)`-linear pushforward on continuous global sections induced by a morphism `f :
A ⟶ D` in `TauCeti.FiniteRankBundleCore 𝕜 B`. -/
def mapCoreHom {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber →ₗ[C(B, 𝕜)]
      ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber := mapCoordinateHom f

/-- Definitional expansion of `mapCoreHom` in terms of `mapCoordinateHom`. -/
theorem mapCoreHom_def {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    mapCoreHom f = mapCoordinateHom f := by rfl

/-- Pointwise evaluation of `mapCoreHom f` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapCoreHom_apply {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (s : ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber) (x : B) :
    mapCoreHom f s x = f.fiberMap x (s x) := by rfl

/-- `mapCoreHom` sends the identity morphism of a finite-rank bundle core to `LinearMap.id`. -/
@[simp] theorem mapCoreHom_id (A : TauCeti.FiniteRankBundleCore 𝕜 B) :
    mapCoreHom (𝟙 A) = LinearMap.id := by
  ext s x; rw [mapCoreHom_apply, TauCeti.FiniteRankBundleCore.fiberMap_id]; rfl

/-- `mapCoreHom` preserves composition of morphisms in `TauCeti.FiniteRankBundleCore 𝕜 B`. -/
theorem mapCoreHom_comp {A D C : TauCeti.FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) (g : D ⟶ C) :
    mapCoreHom (f ≫ g) = (mapCoreHom g).comp (mapCoreHom f) := by
  ext s x
  rw [mapCoreHom_apply, LinearMap.comp_apply, mapCoreHom_apply, mapCoreHom_apply,
    TauCeti.FiniteRankBundleCore.fiberMap_comp]
  rfl

/-- `mapCoreHom` sends the zero morphism to `0`. -/
@[simp] theorem mapCoreHom_zero (A D : TauCeti.FiniteRankBundleCore 𝕜 B) :
    mapCoreHom (0 : A ⟶ D) = 0 := by
  ext s x; rw [mapCoreHom_apply, VectorBundleCore.CoordinateHom.fiberMap_zero]; rfl

/-- `mapCoreHom` is additive on morphisms of finite-rank bundle cores. -/
theorem mapCoreHom_add {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (f g : A ⟶ D) :
    mapCoreHom (f + g) = mapCoreHom f + mapCoreHom g := by
  ext s x
  rw [mapCoreHom_apply, LinearMap.add_apply, add_apply, mapCoreHom_apply, mapCoreHom_apply,
    TauCeti.FiniteRankBundleCore.fiberMap_add]
  rfl

/-- An isomorphism `e : A ≅ D` in `TauCeti.FiniteRankBundleCore 𝕜 B` induces a `C(B, 𝕜)`-linear
equivalence between the corresponding continuous global section modules. -/
def mapCoreIso {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (e : A ≅ D) :
    ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber ≃ₗ[C(B, 𝕜)]
      ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber :=
  LinearEquiv.ofLinearMap (mapCoreHom e.hom) (mapCoreHom e.inv)
    (by rw [← mapCoreHom_comp, e.inv_hom_id, mapCoreHom_id])
    (by rw [← mapCoreHom_comp, e.hom_inv_id, mapCoreHom_id])

/-- Definitional relation between `mapCoreIso` and `mapCoreHom`. -/
theorem mapCoreIso_toLinearMap {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (e : A ≅ D) :
    (mapCoreIso e).toLinearMap = mapCoreHom e.hom := by rfl

/-- Pointwise evaluation of `mapCoreIso e` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapCoreIso_apply {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (s : ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber) (x : B) :
    mapCoreIso e s x = e.hom.fiberMap x (s x) := by rfl

/-- Pointwise evaluation of `(mapCoreIso e).symm` on a continuous global section `s` at `x : B`. -/
@[simp, grind =] theorem mapCoreIso_symm_apply {A D : TauCeti.FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (s : ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber) (x : B) :
    (mapCoreIso e).symm s x = e.inv.fiberMap x (s x) := by rfl

end CoreBridge

section TrivialAndWhitney

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Continuous global sections of the trivial vector bundle `Bundle.Trivial B F` are canonically
isomorphic as a `C(B, 𝕜)`-module to the space `C(B, F)` of continuous `F`-valued maps on `B`. -/
def trivialLinearEquiv : ContSection 𝕜 F (Bundle.Trivial B F) ≃ₗ[C(B, 𝕜)] C(B, F) where
  toFun s := ⟨fun x ↦ s x,
      ((Bundle.Trivial.isInducing_toProd B F).continuous_iff.mp s.continuous_totalSpaceMk).snd⟩
  invFun g := ⟨fun x ↦ g x,
      (Bundle.Trivial.isInducing_toProd B F).continuous_iff.mpr (continuous_id.prodMk g.continuous)⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Definitional evaluation formula for `trivialLinearEquiv`. -/
theorem trivialLinearEquiv_def (s : ContSection 𝕜 F (Bundle.Trivial B F)) :
    ⇑(trivialLinearEquiv s) = ⇑s := by rfl

/-- Pointwise evaluation of `trivialLinearEquiv` on a continuous global section `s` at `x : B`. -/
@[simp, grind =]
theorem trivialLinearEquiv_apply (s : ContSection 𝕜 F (Bundle.Trivial B F)) (x : B) :
    trivialLinearEquiv s x = s x := by rfl

/-- Pointwise evaluation of `trivialLinearEquiv.symm` on a continuous map `g : C(B, F)` at
`x : B`. -/
@[simp, grind =] theorem trivialLinearEquiv_symm_apply (g : C(B, F)) (x : B) :
    (trivialLinearEquiv (𝕜 := 𝕜)).symm g x = g x := by rfl

/-- Coordinate projection identifies continuous global sections of the trivial rank-`n` bundle
`Bundle.Trivial B (Fin n → 𝕜)` with the finite free `C(B, 𝕜)`-module `Fin n → C(B, 𝕜)`. -/
def trivialFinLinearEquiv (n : ℕ) :
    ContSection 𝕜 (Fin n → 𝕜) (Bundle.Trivial B (Fin n → 𝕜)) ≃ₗ[C(B, 𝕜)] (Fin n → C(B, 𝕜)) :=
  trivialLinearEquiv.trans
    { toFun g i := ⟨fun x ↦ g x i, (continuous_apply i).comp g.continuous⟩
      invFun h := ⟨fun x i ↦ h i x, continuous_pi fun i ↦ (h i).continuous⟩
      left_inv _ := by ext x i; rfl
      right_inv _ := by ext i x; rfl
      map_add' _ _ := by ext i x; rfl
      map_smul' _ _ := by ext i x; rfl }

/-- Pointwise evaluation of the `i`-th coordinate of `trivialFinLinearEquiv n s` at `x : B`. -/
@[simp, grind =] theorem trivialFinLinearEquiv_apply (n : ℕ)
    (s : ContSection 𝕜 (Fin n → 𝕜) (Bundle.Trivial B (Fin n → 𝕜))) (i : Fin n) (x : B) :
    trivialFinLinearEquiv n s i x = s x i := by rfl

/-- Pointwise evaluation of `(trivialFinLinearEquiv n).symm h` at `x : B` and coordinate `i`. -/
@[simp, grind =] theorem trivialFinLinearEquiv_symm_apply (n : ℕ)
    (h : Fin n → C(B, 𝕜)) (x : B) (i : Fin n) :
    (trivialFinLinearEquiv n).symm h x i = h i x := by rfl

/-- Coordinate projection identifies continuous global sections of the trivial finite-rank core
`TauCeti.FiniteRankBundleCore.trivial 𝕜 B n` with the free module `Fin n → C(B, 𝕜)`. -/
def trivialCoreLinearEquiv (n : ℕ) :
    ContSection 𝕜 (Fin (TauCeti.FiniteRankBundleCore.trivial 𝕜 B n).rank → 𝕜)
      (TauCeti.FiniteRankBundleCore.trivial 𝕜 B n).core.Fiber ≃ₗ[C(B, 𝕜)]
      (Fin n → C(B, 𝕜)) where
  toFun s i := ⟨fun x ↦ s x i,
      (continuous_apply i).comp
        (TauCeti.FiniteRankBundleCore.continuous_trivial_iff.mp s.continuous_totalSpaceMk).2⟩
  invFun h := ⟨fun x i ↦ h i x,
      TauCeti.FiniteRankBundleCore.continuous_trivial_iff.mpr
        ⟨continuous_id, continuous_pi fun i ↦ (h i).continuous⟩⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by ext i x; rfl
  map_add' _ _ := by ext i x; rfl
  map_smul' _ _ := by ext i x; rfl

/-- Pointwise evaluation of the `i`-th coordinate of `trivialCoreLinearEquiv n s` at `x : B`. -/
@[simp, grind =] theorem trivialCoreLinearEquiv_apply (n : ℕ)
    (s : ContSection 𝕜 (Fin (TauCeti.FiniteRankBundleCore.trivial 𝕜 B n).rank → 𝕜)
      (TauCeti.FiniteRankBundleCore.trivial 𝕜 B n).core.Fiber)
    (i : Fin n) (x : B) :
    trivialCoreLinearEquiv n s i x = s x i := by rfl

/-- Pointwise evaluation of `(trivialCoreLinearEquiv n).symm h` at `x : B` and coordinate `i`. -/
@[simp, grind =] theorem trivialCoreLinearEquiv_symm_apply (n : ℕ)
    (h : Fin n → C(B, 𝕜)) (x : B) (i : Fin n) :
    (trivialCoreLinearEquiv n).symm h x i = h i x := by rfl

/-- The continuous section module of the trivial rank-`n` bundle `Bundle.Trivial B (Fin n → 𝕜)` is a
free `C(B, 𝕜)`-module. -/
instance instModuleFreeTrivialFin (n : ℕ) :
    Module.Free C(B, 𝕜) (ContSection 𝕜 (Fin n → 𝕜) (Bundle.Trivial B (Fin n → 𝕜))) :=
  Module.Free.of_equiv (trivialFinLinearEquiv (𝕜 := 𝕜) (B := B) n).symm

/-- The continuous section module of the trivial rank-`n` bundle `Bundle.Trivial B (Fin n → 𝕜)` is a
finitely generated `C(B, 𝕜)`-module. -/
instance instModuleFiniteTrivialFin (n : ℕ) :
    Module.Finite C(B, 𝕜) (ContSection 𝕜 (Fin n → 𝕜) (Bundle.Trivial B (Fin n → 𝕜))) :=
  Module.Finite.equiv (trivialFinLinearEquiv (𝕜 := 𝕜) (B := B) n).symm

/-- The continuous section module of the trivial rank-`n` bundle `Bundle.Trivial B (Fin n → 𝕜)` is a
projective `C(B, 𝕜)`-module over any base space `B` and nontrivially normed field `𝕜`. -/
theorem moduleProjective_trivialFin (n : ℕ) :
    Module.Projective C(B, 𝕜) (ContSection 𝕜 (Fin n → 𝕜) (Bundle.Trivial B (Fin n → 𝕜))) :=
  inferInstance

section ProdBundle

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- Componentwise projection identifies continuous global sections of the Whitney sum `E₁ ×ᵇ E₂`
with pairs of continuous global sections in `ContSection 𝕜 F₁ E₁ × ContSection 𝕜 F₂ E₂`. -/
def prodLinearEquiv :
    ContSection 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂) ≃ₗ[C(B, 𝕜)]
      ContSection 𝕜 F₁ E₁ × ContSection 𝕜 F₂ E₂ where
  toFun s :=
    let h := (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous.comp
      s.continuous_totalSpaceMk
    (⟨fun x ↦ (s x).1, h.fst⟩, ⟨fun x ↦ (s x).2, h.snd⟩)
  invFun p := ⟨fun x ↦ (p.1 x, p.2 x),
      (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.mpr
        (p.1.continuous_totalSpaceMk.prodMk p.2.continuous_totalSpaceMk)⟩
  left_inv _ := by ext x <;> rfl
  right_inv _ := by ext x <;> rfl
  map_add' _ _ := by ext x <;> rfl
  map_smul' _ _ := by ext x <;> rfl

/-- Definitional componentwise formula for `prodLinearEquiv`. -/
theorem prodLinearEquiv_def (s : ContSection 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂)) (x : B) :
    ((prodLinearEquiv s).1 x, (prodLinearEquiv s).2 x) = s x := by rfl

/-- Pointwise evaluation of the first component of `prodLinearEquiv s` at `x : B`. -/
@[simp, grind =]
theorem prodLinearEquiv_fst_apply (s : ContSection 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂)) (x : B) :
    (prodLinearEquiv s).1 x = (s x).1 := by rfl

/-- Pointwise evaluation of the second component of `prodLinearEquiv s` at `x : B`. -/
@[simp, grind =]
theorem prodLinearEquiv_snd_apply (s : ContSection 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂)) (x : B) :
    (prodLinearEquiv s).2 x = (s x).2 := by rfl

/-- Pointwise evaluation of `prodLinearEquiv.symm p` on a pair of continuous global sections `p` at
`x : B`. -/
@[simp, grind =]
theorem prodLinearEquiv_symm_apply (p : ContSection 𝕜 F₁ E₁ × ContSection 𝕜 F₂ E₂) (x : B) :
    prodLinearEquiv.symm p x = (p.1 x, p.2 x) := by rfl

end ProdBundle

/-- For finite-rank bundle cores `A` and `D`, the biproduct projections and inclusions induce a
canonical `C(B, 𝕜)`-linear equivalence between continuous global sections of `A ⊞ D` and pairs
of continuous global sections of `A` and `D`. -/
noncomputable def whitneySumCoreLinearEquiv (A D : TauCeti.FiniteRankBundleCore 𝕜 B) :
    ContSection 𝕜 (Fin (A ⊞ D).rank → 𝕜) (A ⊞ D).core.Fiber ≃ₗ[C(B, 𝕜)]
      ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber ×
        ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber :=
  LinearEquiv.ofLinearMap
    ((mapCoreHom (biprod.fst : A ⊞ D ⟶ A)).prod (mapCoreHom (biprod.snd : A ⊞ D ⟶ D)))
    ((mapCoreHom (biprod.inl : A ⟶ A ⊞ D)).coprod (mapCoreHom (biprod.inr : D ⟶ A ⊞ D)))
    (by
      rw [LinearMap.prod_comp, LinearMap.comp_coprod, LinearMap.comp_coprod,
        ← mapCoreHom_comp, ← mapCoreHom_comp, ← mapCoreHom_comp, ← mapCoreHom_comp,
        biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd,
        mapCoreHom_id, mapCoreHom_id, mapCoreHom_zero, mapCoreHom_zero]
      exact LinearMap.ext fun ⟨s, t⟩ ↦ by simp)
    (by
      rw [LinearMap.coprod_comp_prod, ← mapCoreHom_comp, ← mapCoreHom_comp,
        ← mapCoreHom_add, biprod.total, mapCoreHom_id])

/-- Pointwise evaluation of the first component of `whitneySumCoreLinearEquiv A D s` at `x : B`. -/
@[simp, grind =]
theorem whitneySumCoreLinearEquiv_fst_apply (A D : TauCeti.FiniteRankBundleCore 𝕜 B)
    (s : ContSection 𝕜 (Fin (A ⊞ D).rank → 𝕜) (A ⊞ D).core.Fiber) (x : B) :
    (whitneySumCoreLinearEquiv A D s).1 x = (biprod.fst : A ⊞ D ⟶ A).fiberMap x (s x) := by rfl

/-- Pointwise evaluation of the second component of `whitneySumCoreLinearEquiv A D s` at `x : B`. -/
@[simp, grind =]
theorem whitneySumCoreLinearEquiv_snd_apply (A D : TauCeti.FiniteRankBundleCore 𝕜 B)
    (s : ContSection 𝕜 (Fin (A ⊞ D).rank → 𝕜) (A ⊞ D).core.Fiber) (x : B) :
    (whitneySumCoreLinearEquiv A D s).2 x = (biprod.snd : A ⊞ D ⟶ D).fiberMap x (s x) := by rfl

/-- Pointwise evaluation of `(whitneySumCoreLinearEquiv A D).symm p` at `x : B`. -/
@[simp, grind =]
theorem whitneySumCoreLinearEquiv_symm_apply (A D : TauCeti.FiniteRankBundleCore 𝕜 B)
    (p : ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber ×
      ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber) (x : B) :
    (whitneySumCoreLinearEquiv A D).symm p x =
      (biprod.inl : A ⟶ A ⊞ D).fiberMap x (p.1 x) +
        (biprod.inr : D ⟶ A ⊞ D).fiberMap x (p.2 x) := by rfl

end TrivialAndWhitney

section ModelCoreTransport

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Transport the point-indexed coordinate core of `E` along a continuous linear equivalence `φ : F
≃L[𝕜] (Fin r → 𝕜)` of the model fiber to obtain an object of `TauCeti.FiniteRankBundleCore 𝕜 B`
of rank `r`. -/
@[expose] noncomputable def coreOfModelEquiv {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) :
    TauCeti.FiniteRankBundleCore 𝕜 B where
  rank := r
  core :=
    { baseSet := (TauCeti.pointIndexedCore 𝕜 F E).baseSet
      isOpen_baseSet := (TauCeti.pointIndexedCore 𝕜 F E).isOpen_baseSet
      indexAt := id
      mem_baseSet_at b := by simpa using (TauCeti.pointIndexedCore 𝕜 F E).mem_baseSet_at b
      coordChange i j x :=
        φ.toContinuousLinearMap.comp
          (((TauCeti.pointIndexedCore 𝕜 F E).coordChange i j x).comp
            φ.symm.toContinuousLinearMap)
      coordChange_self i x hx v := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          (TauCeti.pointIndexedCore 𝕜 F E).coordChange_self i x hx,
          ContinuousLinearEquiv.apply_symm_apply]
      continuousOn_coordChange i j :=
        continuousOn_iff_continuous_domRestrict.mpr
          ((((TauCeti.pointIndexedCore 𝕜 F E).continuousOn_coordChange i j).domRestrict
            |>.clm_comp_const φ.symm.toContinuousLinearMap).const_clm_comp
              φ.toContinuousLinearMap)
      coordChange_comp i j k x hx v := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply,
          (TauCeti.pointIndexedCore 𝕜 F E).coordChange_comp i j k x hx] }
  indexAt_eq _ := rfl

/-- The rank of `coreOfModelEquiv E φ` equals the dimension `r` of the target `Fin r → 𝕜`. -/
@[simp] theorem rank_coreOfModelEquiv {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) :
    (coreOfModelEquiv E φ).rank = r := by rfl

/-- Forward coordinate morphism from `pointIndexedCore 𝕜 F E` to `(coreOfModelEquiv E φ).core`. -/
private noncomputable def toCoreOfModelEquivHom {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) :
    VectorBundleCore.CoordinateHom (TauCeti.pointIndexedCore 𝕜 F E)
      (coreOfModelEquiv E φ).core where
  operator i j :=
    ⟨fun x ↦ φ.toContinuousLinearMap.comp ((TauCeti.pointIndexedCore 𝕜 F E).coordChange i j x.1),
      ((TauCeti.pointIndexedCore 𝕜 F E).continuousOn_coordChange i j).domRestrict.const_clm_comp
        φ.toContinuousLinearMap⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    let Z := TauCeti.pointIndexedCore 𝕜 F E
    change φ (Z.coordChange j j' x (φ.symm (φ (Z.coordChange i j x v)))) =
      φ (Z.coordChange i' j' x (Z.coordChange i i' x v))
    rw [φ.symm_apply_apply, Z.coordChange_comp i j j' x ⟨⟨hi, hj⟩, hj'⟩,
      Z.coordChange_comp i i' j' x ⟨⟨hi, hi'⟩, hj'⟩]

/-- Inverse coordinate morphism from `(coreOfModelEquiv E φ).core` to `pointIndexedCore 𝕜 F E`. -/
private noncomputable def fromCoreOfModelEquivHom {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) :
    VectorBundleCore.CoordinateHom (coreOfModelEquiv E φ).core
      (TauCeti.pointIndexedCore 𝕜 F E) where
  operator i j := ⟨fun x ↦ ((TauCeti.pointIndexedCore 𝕜 F E).coordChange i j x.1).comp
        φ.symm.toContinuousLinearMap,
      ((TauCeti.pointIndexedCore 𝕜 F E).continuousOn_coordChange i j).domRestrict.clm_comp_const
        φ.symm.toContinuousLinearMap⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    let Z := TauCeti.pointIndexedCore 𝕜 F E
    change Z.coordChange j j' x (Z.coordChange i j x (φ.symm v)) =
      Z.coordChange i' j' x (φ.symm (φ (Z.coordChange i i' x (φ.symm v))))
    rw [φ.symm_apply_apply, Z.coordChange_comp i j j' x ⟨⟨hi, hj⟩, hj'⟩,
      Z.coordChange_comp i i' j' x ⟨⟨hi, hi'⟩, hj'⟩]

private theorem fiberMap_toCoreOfModelEquivHom {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) (x : B) :
    (toCoreOfModelEquivHom E φ).fiberMap x = φ.toContinuousLinearMap := by
  let Z := TauCeti.pointIndexedCore 𝕜 F E
  rw [VectorBundleCore.CoordinateHom.fiberMap_def]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : Z.indexAt x = x := TauCeti.pointIndexedCore_indexAt 𝕜 F E x
  have h2 : (coreOfModelEquiv E φ).core.indexAt x = x := rfl
  change φ (Z.coordChange (Z.indexAt x) ((coreOfModelEquiv E φ).core.indexAt x) x v) = φ v
  have hx : x ∈ Z.baseSet x := by simpa [h1] using Z.mem_baseSet_at x
  rw [h1, h2, Z.coordChange_self x x hx]

private theorem fiberMap_fromCoreOfModelEquivHom {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) (x : B) :
    (fromCoreOfModelEquivHom E φ).fiberMap x = φ.symm.toContinuousLinearMap := by
  let Z := TauCeti.pointIndexedCore 𝕜 F E
  rw [VectorBundleCore.CoordinateHom.fiberMap_def]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : (coreOfModelEquiv E φ).core.indexAt x = x := rfl
  have h2 : Z.indexAt x = x := TauCeti.pointIndexedCore_indexAt 𝕜 F E x
  change Z.coordChange ((coreOfModelEquiv E φ).core.indexAt x) (Z.indexAt x) x (φ.symm v) =
    φ.symm v
  have hx : x ∈ Z.baseSet x := by simpa [h2] using Z.mem_baseSet_at x
  rw [h1, h2, Z.coordChange_self x x hx]

/-- Canonical `C(B, 𝕜)`-linear equivalence between continuous global sections of `E` and continuous
global sections of the finite-rank coordinate core `coreOfModelEquiv E φ`. -/
noncomputable def coreOfModelEquivLinearEquiv {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜)) :
    ContSection 𝕜 F E ≃ₗ[C(B, 𝕜)]
      ContSection 𝕜 (Fin (coreOfModelEquiv E φ).rank → 𝕜) (coreOfModelEquiv E φ).core.Fiber :=
  let eCore :
      ContSection 𝕜 F (TauCeti.pointIndexedCore 𝕜 F E).Fiber ≃ₗ[C(B, 𝕜)]
        ContSection 𝕜 (Fin (coreOfModelEquiv E φ).rank → 𝕜) (coreOfModelEquiv E φ).core.Fiber :=
    LinearEquiv.ofLinearMap
      (mapCoordinateHom (toCoreOfModelEquivHom E φ))
      (mapCoordinateHom (fromCoreOfModelEquivHom E φ))
      (LinearMap.ext fun s ↦ ext fun x ↦ by
        change (toCoreOfModelEquivHom E φ).fiberMap x
          ((fromCoreOfModelEquivHom E φ).fiberMap x (s x)) = s x
        rw [fiberMap_fromCoreOfModelEquivHom, fiberMap_toCoreOfModelEquivHom]
        exact φ.apply_symm_apply (s x))
      (LinearMap.ext fun s ↦ ext fun x ↦ by
        change (fromCoreOfModelEquivHom E φ).fiberMap x
          ((toCoreOfModelEquivHom E φ).fiberMap x (s x)) = s x
        rw [fiberMap_toCoreOfModelEquivHom, fiberMap_fromCoreOfModelEquivHom]
        exact φ.symm_apply_apply (s x))
  (pointIndexedCoreLinearEquiv 𝕜 F E).symm.trans eCore

/-- Pointwise evaluation of `coreOfModelEquivLinearEquiv E φ` at `s` and `x : B`. -/
@[simp, grind =] theorem coreOfModelEquivLinearEquiv_apply {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜))
    (s : ContSection 𝕜 F E) (x : B) :
    coreOfModelEquivLinearEquiv E φ s x =
      φ ((TauCeti.pointIndexedCoreFiberEquiv 𝕜 F E x).symm (s x)) := by
  change (toCoreOfModelEquivHom E φ).fiberMap x
    ((pointIndexedCoreLinearEquiv 𝕜 F E).symm s x) = _
  rw [fiberMap_toCoreOfModelEquivHom, pointIndexedCoreLinearEquiv_symm_apply]
  rfl

/-- Pointwise evaluation of `(coreOfModelEquivLinearEquiv E φ).symm` at `s` and `x : B`. -/
@[simp, grind =] theorem coreOfModelEquivLinearEquiv_symm_apply {r : ℕ} (φ : F ≃L[𝕜] (Fin r → 𝕜))
    (s : ContSection 𝕜 (Fin (coreOfModelEquiv E φ).rank → 𝕜) (coreOfModelEquiv E φ).core.Fiber)
    (x : B) :
    (coreOfModelEquivLinearEquiv E φ).symm s x =
      TauCeti.pointIndexedCoreFiberEquiv 𝕜 F E x (φ.symm (s x)) := by
  change pointIndexedCoreLinearEquiv 𝕜 F E (mapCoordinateHom (fromCoreOfModelEquivHom E φ) s) x = _
  rw [pointIndexedCoreLinearEquiv_apply, mapCoordinateHom_apply, fiberMap_fromCoreOfModelEquivHom]
  rfl

end ModelCoreTransport

section SerreSwan

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [CompactSpace B] [NormalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **Serre–Swan orthogonal complement decomposition**: over a compact normal base `B` and `𝕜` equal
to `ℝ` or `ℂ`, for any finite-rank vector bundle `E → B`, there exist `N : ℕ` and a
complementary finite-rank coordinate bundle core `D` (realized as an orthogonal complement core
in the trivial rank-`N` bundle) together with a `C(B, 𝕜)`-linear isomorphism between
`ContSection 𝕜 F E × ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber` and the finite free module
`Fin N → C(B, 𝕜)`. -/
theorem exists_compl_core_equiv_free :
    ∃ (N : ℕ) (D : TauCeti.FiniteRankBundleCore 𝕜 B),
      Nonempty
        ((ContSection 𝕜 F E × ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber) ≃ₗ[C(B, 𝕜)]
          (Fin N → C(B, 𝕜))) := by
  let φ : F ≃L[𝕜] (Fin (Module.finrank 𝕜 F) → 𝕜) :=
    (Module.finBasis 𝕜 F).equivFun.toContinuousLinearEquiv
  let A : TauCeti.FiniteRankBundleCore 𝕜 B := coreOfModelEquiv E φ
  let eA : ContSection 𝕜 F E ≃ₗ[C(B, 𝕜)] ContSection 𝕜 (Fin A.rank → 𝕜) A.core.Fiber :=
    coreOfModelEquivLinearEquiv E φ
  obtain ⟨N, D, ⟨iso⟩⟩ := TauCeti.FiniteRankBundleCore.exists_biprod_iso_trivial A
  refine ⟨N, D, ⟨?_⟩⟩
  exact (eA.prodCongr (LinearEquiv.refl C(B, 𝕜) _)).trans
    ((whitneySumCoreLinearEquiv A D).symm.trans
      ((mapCoreIso iso).trans (trivialCoreLinearEquiv N)))

/-- **Serre–Swan complementary module theorem**: over a compact normal base `B` and `𝕜` equal to `ℝ`
or `ℂ`, `ContSection 𝕜 F E` admits a complementary `C(B, 𝕜)`-submodule `Q` of a finite free
module `Fin N → C(B, 𝕜)` such that `ContSection 𝕜 F E × Q` is `C(B, 𝕜)`-linearly isomorphic to
`Fin N → C(B, 𝕜)`. -/
theorem exists_compl_equiv_free :
    ∃ (N : ℕ) (Q : Submodule C(B, 𝕜) (Fin N → C(B, 𝕜))),
      Nonempty ((ContSection 𝕜 F E × Q) ≃ₗ[C(B, 𝕜)] (Fin N → C(B, 𝕜))) := by
  obtain ⟨N, D, ⟨e⟩⟩ := exists_compl_core_equiv_free (𝕜 := 𝕜) (F := F) (E := E)
  let f := e.toLinearMap.comp
    (LinearMap.inr C(B, 𝕜) (ContSection 𝕜 F E) (ContSection 𝕜 (Fin D.rank → 𝕜) D.core.Fiber))
  have hf : Injective f := e.injective.comp (Prod.mk_right_injective 0)
  exact ⟨N, LinearMap.range f,
    ⟨((LinearEquiv.refl C(B, 𝕜) _).prodCongr (LinearEquiv.ofInjective f hf).symm).trans e⟩⟩

/-- **Serre–Swan split-free embedding theorem**: over a compact normal base `B` and `𝕜` equal to `ℝ`
or `ℂ`, there exist `N : ℕ` and `C(B, 𝕜)`-linear maps `ι : ContSection 𝕜 F E →ₗ[C(B, 𝕜)] (Fin N
→ C(B, 𝕜))` and `ρ : (Fin N → C(B, 𝕜)) →ₗ[C(B, 𝕜)] ContSection 𝕜 F E` such that `ρ ∘ₗ ι =
LinearMap.id`. -/
theorem exists_split_free :
    ∃ (N : ℕ) (ι : ContSection 𝕜 F E →ₗ[C(B, 𝕜)] (Fin N → C(B, 𝕜)))
      (ρ : (Fin N → C(B, 𝕜)) →ₗ[C(B, 𝕜)] ContSection 𝕜 F E),
      ρ.comp ι = LinearMap.id := by
  obtain ⟨N, D, ⟨e⟩⟩ := exists_compl_core_equiv_free (𝕜 := 𝕜) (F := F) (E := E)
  refine ⟨N, e.toLinearMap.comp (LinearMap.inl C(B, 𝕜) _ _),
    (LinearMap.fst C(B, 𝕜) _ _).comp e.symm.toLinearMap, ?_⟩
  ext s x; simp

/-- **Serre–Swan projectivity theorem**: over a compact normal base `B` and `𝕜` equal to `ℝ` or `ℂ`,
the continuous global section module `ContSection 𝕜 F E` of any finite-rank topological vector
bundle `E → B` is a projective `C(B, 𝕜)`-module. -/
instance instModuleProjective : Module.Projective C(B, 𝕜) (ContSection 𝕜 F E) := by
  obtain ⟨N, ι, ρ, hρι⟩ := exists_split_free (𝕜 := 𝕜) (F := F) (E := E)
  exact Module.Projective.of_split ι ρ hρι

/-- **Serre–Swan finite generation theorem**: over a compact normal base `B` and `𝕜` equal to `ℝ` or
`ℂ`, the continuous global section module `ContSection 𝕜 F E` of any finite-rank topological
vector bundle `E → B` is a finitely generated `C(B, 𝕜)`-module. -/
instance instModuleFinite : Module.Finite C(B, 𝕜) (ContSection 𝕜 F E) := by
  obtain ⟨N, ι, ρ, hρι⟩ := exists_split_free (𝕜 := 𝕜) (F := F) (E := E)
  exact Module.Finite.of_surjective ρ fun s ↦ ⟨ι s, LinearMap.congr_fun hρι s⟩

end SerreSwan

section Witnesses

/-- Over a nonempty base `B` and a nontrivial normed `𝕜`-space `F`, the continuous global section
module of the trivial bundle `Bundle.Trivial B F` is nontrivial. -/
instance instNontrivialTrivial {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    [Nonempty B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Nontrivial F] :
    Nontrivial (ContSection 𝕜 F (Bundle.Trivial B F)) := by
  obtain ⟨x₀⟩ := ‹Nonempty B›
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨0, (trivialLinearEquiv (𝕜 := 𝕜)).symm (ContinuousMap.const B v), fun h ↦ hv ?_⟩
  exact (congrArg (fun s : ContSection 𝕜 F (Bundle.Trivial B F) ↦ s x₀) h).symm

/-- Over the compact Hausdorff unit interval `[0, 1] ⊂ ℝ`, the continuous section module of the
trivial real line bundle is simultaneously nontrivial, projective, and finitely generated over
`C([0, 1], ℝ)`. -/
theorem unitInterval_trivial_witness :
    Nontrivial (ContSection ℝ ℝ (Bundle.Trivial (Set.Icc (0 : ℝ) 1) ℝ)) ∧
      Module.Projective C(Set.Icc (0 : ℝ) 1, ℝ)
        (ContSection ℝ ℝ (Bundle.Trivial (Set.Icc (0 : ℝ) 1) ℝ)) ∧
      Module.Finite C(Set.Icc (0 : ℝ) 1, ℝ)
        (ContSection ℝ ℝ (Bundle.Trivial (Set.Icc (0 : ℝ) 1) ℝ)) :=
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  ⟨inferInstance, instModuleProjective, instModuleFinite⟩

/-- Explicit nonzero witness in the continuous global section module of the trivial real line bundle
over `[0, 1]`. -/
theorem exists_ne_zero_unitInterval_trivial :
    ∃ s : ContSection ℝ ℝ (Bundle.Trivial (Set.Icc (0 : ℝ) 1) ℝ), s ≠ 0 :=
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  exists_ne 0

/-- The indicator section of the trivial real line bundle over `ℝ`, equal to `1` at `0` and `0` away
from `0`. -/
noncomputable def indicatorTrivialSection (x : ℝ) : Bundle.Trivial ℝ ℝ x :=
  if x = 0 then (1 : ℝ) else 0

/-- Definitional formula for `indicatorTrivialSection`. -/
theorem indicatorTrivialSection_def (x : ℝ) :
    indicatorTrivialSection x = (if x = 0 then (1 : ℝ) else 0) := by rfl

/-- At `0`, `indicatorTrivialSection` takes the value `1`. -/
@[simp, grind =] theorem indicatorTrivialSection_zero : indicatorTrivialSection 0 = (1 : ℝ) := by
  simp [indicatorTrivialSection_def]

/-- Away from `0`, `indicatorTrivialSection` vanishes. -/
theorem indicatorTrivialSection_of_ne {x : ℝ} (hx : x ≠ 0) :
    indicatorTrivialSection x = (0 : ℝ) := by
  simp [indicatorTrivialSection_def, hx]

/-- The total-space section map of `indicatorTrivialSection` on `Bundle.Trivial ℝ ℝ` is not
continuous, witnessing that continuous global sections form a proper subset of dependent
sections. -/
theorem not_continuous_totalSpaceMk_indicatorTrivialSection :
    ¬ Continuous fun x : ℝ ↦ TotalSpace.mk' ℝ x (indicatorTrivialSection x) := by
  intro h
  have hs : Continuous fun x : ℝ ↦ (indicatorTrivialSection x : ℝ) :=
    ((Bundle.Trivial.isInducing_toProd ℝ ℝ).continuous_iff.mp h).snd
  have hopen : IsOpen ((fun x : ℝ ↦ (indicatorTrivialSection x : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ)) :=
    isOpen_Ioi.preimage hs
  have hzero : (0 : ℝ) ∈ (fun x : ℝ ↦ (indicatorTrivialSection x : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
    simp [Set.mem_preimage]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have hval : (1 / 2 : ℝ) < indicatorTrivialSection (ε / 2) := hball hmem
  rw [indicatorTrivialSection_of_ne (ne_of_gt (half_pos hε))] at hval
  linarith

/-- Non-tautology witness: there exists a fiberwise section of `Bundle.Trivial ℝ ℝ` whose induced
map into the total space is discontinuous. -/
theorem exists_not_continuous_totalSpaceMk_trivial :
    ∃ s : ∀ x : ℝ, Bundle.Trivial ℝ ℝ x,
      ¬ Continuous fun x : ℝ ↦ TotalSpace.mk' ℝ x (s x) :=
  ⟨indicatorTrivialSection, not_continuous_totalSpaceMk_indicatorTrivialSection⟩

end Witnesses

end ContSection

end Bundle
