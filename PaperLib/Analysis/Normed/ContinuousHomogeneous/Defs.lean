/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Continuous Homogeneous Maps and Their Banach Space Structure

A map `F : X → Y` between topological spaces carrying scalar actions of `𝕜` is a *continuous
degree-`1` homogeneous map* (`PaperLib.ContinuousHomogeneousMap 𝕜 X Y`) if `F` is continuous and
satisfies `F (c • x) = c • F x` for all `c : 𝕜` and `x : X`.

When `X` and `Y` are normed spaces over a nontrivially normed field `𝕜`, continuity at the origin
combined with `F 0 = 0` and scalar rescaling forces every `F : PaperLib.ContinuousHomogeneousMap
𝕜 X Y` to be linearly bounded (`∃ C ≥ 0, ∀ x, ‖F x‖ ≤ C * ‖x‖`). Endowing
`PaperLib.ContinuousHomogeneousMap 𝕜 X Y` with the homogeneous operator norm
`‖F‖ = sSup {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖}`
(equivalently `sInf {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖}`) makes
`PaperLib.ContinuousHomogeneousMap 𝕜 X Y` a normed `𝕜`-vector space, and a Banach space whenever
`Y` is complete, under standard Lean axioms. Continuous linear maps `X →L[𝕜] Y` embed
linear-isometrically onto the closed subspace of additive maps inside
`PaperLib.ContinuousHomogeneousMap 𝕜 X Y`, while in dimension `≥ 2` this inclusion is strict
(`PaperLib.ContinuousHomogeneousMap.nonlinearPairWitness`).

## Main definitions

- `PaperLib.ContinuousHomogeneousMap`: bundled continuous degree-`1` homogeneous maps extending
  `HomogeneousMap 𝕜 X Y`, with `FunLike`, `ContinuousMapClass`,
  `PaperLib.ContinuousHomogeneousMap.id`, `PaperLib.ContinuousHomogeneousMap.comp`, and pointwise
  `AddCommMonoid`, `AddCommGroup`, and `Module` instances.
- `PaperLib.ContinuousLinearMap.toContinuousHomogeneous`,
  `PaperLib.ContinuousLinearMap.compHomogeneous`, `PaperLib.ContinuousHomogeneousMap.compCLM`:
  bridges and mixed compositions with `ContinuousLinearMap`.
- `PaperLib.ContinuousHomogeneousMap.instNorm`,
  `PaperLib.ContinuousHomogeneousMap.instNormedAddCommGroup`,
  `PaperLib.ContinuousHomogeneousMap.instNormedSpace`,
  `PaperLib.ContinuousHomogeneousMap.instCompleteSpace`: homogeneous operator norm and Banach
  space structure on `PaperLib.ContinuousHomogeneousMap 𝕜 X Y`.
- `PaperLib.ContinuousLinearMap.toContinuousHomogeneousLI`: canonical linear isometric embedding of
  `X →L[𝕜] Y` into `PaperLib.ContinuousHomogeneousMap 𝕜 X Y`.
- `PaperLib.ContinuousHomogeneousMap.nonlinearPairWitness`: explicit nonlinear continuous
  `ℂ`-homogeneous map `(z, w) ↦ (‖w‖ / (‖z‖ + ‖w‖)) z` on `ℂ × ℂ`.

## Main results

- `PaperLib.ContinuousHomogeneousMap.exists_norm_le_mul`: automatic linear boundedness over a
  nontrivially normed field.
- `PaperLib.ContinuousHomogeneousMap.norm_def`, `PaperLib.ContinuousHomogeneousMap.norm_eq_sInf`,
  `PaperLib.ContinuousHomogeneousMap.le_opNorm`,
  `PaperLib.ContinuousHomogeneousMap.opNorm_le_bound`,
  `PaperLib.ContinuousHomogeneousMap.opNorm_le_iff`: homogeneous operator norm and
  supremum/infimum duality.
- `PaperLib.ContinuousHomogeneousMap.opNorm_comp_le`,
  `PaperLib.ContinuousLinearMap.norm_compHomogeneous_le`,
  `PaperLib.ContinuousHomogeneousMap.norm_compCLM_le`,
  `PaperLib.ContinuousHomogeneousMap.norm_id`,
  `PaperLib.ContinuousHomogeneousMap.norm_pos_of_rightInverse`: composition bounds, norm of the
  identity, and positivity for right inverses.
- `PaperLib.ContinuousLinearMap.norm_toContinuousHomogeneous`,
  `PaperLib.ContinuousLinearMap.mem_range_toContinuousHomogeneousLI_iff`,
  `PaperLib.ContinuousLinearMap.isClosed_range_toContinuousHomogeneousLI`: closed-range linear
  isometry of `X →L[𝕜] Y` into `PaperLib.ContinuousHomogeneousMap 𝕜 X Y`.
- `PaperLib.ContinuousHomogeneousMap.nonlinearPairWitness_notMem_range`,
  `PaperLib.ContinuousHomogeneousMap.norm_nonlinearPairWitness`: strict nonlinearity and norm `1/2`
  for `PaperLib.ContinuousHomogeneousMap.nonlinearPairWitness`.

## References

- R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Trans. Amer. Math. Soc.
  **72** (1952), no. 3, 400–413, `doi:10.1090/s0002-9947-1952-0047910-x`.
- R. E. Megginson, *An Introduction to Banach Space Theory*, Graduate Texts in Mathematics,
  Vol. 183, Springer, New York, 1998, `doi:10.1007/978-1-4612-0603-3`.
- V. Müller, *Spectral Theory of Linear Operators and Spectral Systems in Banach Algebras*,
  Operator Theory: Advances and Applications, Vol. 139, Birkhäuser, Basel, 2003,
  `doi:10.1007/978-3-0348-7788-6`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Bundled `ContinuousHomogeneousMap` and Algebraic/Composition API -/

/-- A bundled continuous degree-`1` homogeneous map `F : X → Y` between topological spaces carrying
scalar actions of `𝕜`, extending `HomogeneousMap 𝕜 X Y` with continuity of the underlying map. -/
structure ContinuousHomogeneousMap (𝕜 X Y : Type*) [SMul 𝕜 X] [SMul 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] extends HomogeneousMap 𝕜 X Y where
  /-- Continuity of the underlying map `toFun : X → Y`. -/
  continuous_toFun : Continuous toFun

namespace ContinuousHomogeneousMap

/-- The identity map on `X` as a continuous degree-`1` homogeneous map. -/
@[expose]
def id (𝕜 X : Type*) [SMul 𝕜 X] [TopologicalSpace X] : ContinuousHomogeneousMap 𝕜 X X where
  toHomogeneousMap := HomogeneousMap.id 𝕜 X
  continuous_toFun := continuous_id

section Basic

variable {𝕜 X Y Z : Type*} [SMul 𝕜 X] [SMul 𝕜 Y] [SMul 𝕜 Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The forgetful map `toHomogeneousMap` is injective. -/
theorem toHomogeneousMap_injective :
    Function.Injective (toHomogeneousMap : ContinuousHomogeneousMap 𝕜 X Y → HomogeneousMap 𝕜 X Y) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by congr

/-- `FunLike` instance coercing a `ContinuousHomogeneousMap` to its underlying function `X → Y`. -/
instance instFunLike : FunLike (ContinuousHomogeneousMap 𝕜 X Y) X Y where
  coe F := F.toHomogeneousMap
  coe_injective _ _ h := toHomogeneousMap_injective (DFunLike.coe_injective h)

/-- `ContinuousMapClass` instance for `ContinuousHomogeneousMap 𝕜 X Y`. -/
instance instContinuousMapClass : ContinuousMapClass (ContinuousHomogeneousMap 𝕜 X Y) X Y where
  map_continuous F := F.continuous_toFun

/-- Pointwise extensionality for continuous homogeneous maps. -/
@[ext]
theorem ext {F G : ContinuousHomogeneousMap 𝕜 X Y} (h : ∀ x : X, F x = G x) : F = G :=
  DFunLike.ext F G h

@[simp, grind =]
theorem coe_toHomogeneousMap (F : ContinuousHomogeneousMap 𝕜 X Y) :
    (F.toHomogeneousMap : X → Y) = F := rfl

@[simp]
theorem toHomogeneousMap_inj {F G : ContinuousHomogeneousMap 𝕜 X Y} :
    F.toHomogeneousMap = G.toHomogeneousMap ↔ F = G :=
  toHomogeneousMap_injective.eq_iff

@[simp, grind =]
theorem coe_mk (H : HomogeneousMap 𝕜 X Y) (hcont : Continuous H) :
    ((⟨H, hcont⟩ : ContinuousHomogeneousMap 𝕜 X Y) : X → Y) = H := rfl

/-- Every `ContinuousHomogeneousMap` is continuous. -/
@[continuity, fun_prop]
protected theorem continuous (F : ContinuousHomogeneousMap 𝕜 X Y) : Continuous F :=
  F.continuous_toFun

@[simp, grind =]
theorem map_smul (F : ContinuousHomogeneousMap 𝕜 X Y) (c : 𝕜) (x : X) :
    F (c • x) = c • F x :=
  F.toHomogeneousMap.map_smul c x

/-- The underlying function of a `ContinuousHomogeneousMap` satisfies `IsHomogeneousMap`. -/
theorem isHomogeneousMap (F : ContinuousHomogeneousMap 𝕜 X Y) : IsHomogeneousMap 𝕜 F :=
  F.toHomogeneousMap.isHomogeneousMap

@[simp, grind =]
theorem id_apply (x : X) : id 𝕜 X x = x := rfl

/-- Composition of continuous degree-`1` homogeneous maps. -/
@[expose]
def comp (G : ContinuousHomogeneousMap 𝕜 Y Z) (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ContinuousHomogeneousMap 𝕜 X Z where
  toHomogeneousMap := G.toHomogeneousMap.comp F.toHomogeneousMap
  continuous_toFun := G.continuous.comp F.continuous

@[simp, grind =]
theorem comp_apply (G : ContinuousHomogeneousMap 𝕜 Y Z) (F : ContinuousHomogeneousMap 𝕜 X Y)
    (x : X) : (G.comp F) x = G (F x) := rfl

@[simp, grind =]
theorem comp_id (F : ContinuousHomogeneousMap 𝕜 X Y) : F.comp (id 𝕜 X) = F := rfl

@[simp, grind =]
theorem id_comp (F : ContinuousHomogeneousMap 𝕜 X Y) : (id 𝕜 Y).comp F = F := rfl

/-- Associativity of composition of continuous homogeneous maps. -/
@[simp, grind =]
theorem comp_assoc {W : Type*} [SMul 𝕜 W] [TopologicalSpace W]
    (H : ContinuousHomogeneousMap 𝕜 Z W) (G : ContinuousHomogeneousMap 𝕜 Y Z)
    (F : ContinuousHomogeneousMap 𝕜 X Y) :
    (H.comp G).comp F = H.comp (G.comp F) := rfl

end Basic

section AlgebraicStructure

variable {𝕜 X Y : Type*} [SMul 𝕜 X] [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise zero continuous homogeneous map. -/
instance instZero [Zero Y] [SMulZeroClass 𝕜 Y] : Zero (ContinuousHomogeneousMap 𝕜 X Y) where
  zero := ⟨0, continuous_const⟩

@[simp, grind =]
theorem zero_apply [Zero Y] [SMulZeroClass 𝕜 Y] (x : X) :
    (0 : ContinuousHomogeneousMap 𝕜 X Y) x = 0 := rfl

/-- Pointwise addition of continuous homogeneous maps. -/
instance instAdd [AddZeroClass Y] [ContinuousAdd Y] [DistribSMul 𝕜 Y] :
    Add (ContinuousHomogeneousMap 𝕜 X Y) where
  add F G := ⟨F.toHomogeneousMap + G.toHomogeneousMap, F.continuous.add G.continuous⟩

@[simp, grind =]
theorem add_apply [AddZeroClass Y] [ContinuousAdd Y] [DistribSMul 𝕜 Y]
    (F G : ContinuousHomogeneousMap 𝕜 X Y) (x : X) : (F + G) x = F x + G x := rfl

/-- Pointwise negation of a continuous homogeneous map. -/
instance instNeg [AddGroup Y] [ContinuousNeg Y] [DistribSMul 𝕜 Y] :
    Neg (ContinuousHomogeneousMap 𝕜 X Y) where
  neg F := ⟨-F.toHomogeneousMap, F.continuous.neg⟩

@[simp, grind =]
theorem neg_apply [AddGroup Y] [ContinuousNeg Y] [DistribSMul 𝕜 Y]
    (F : ContinuousHomogeneousMap 𝕜 X Y) (x : X) : (-F) x = -F x := rfl

/-- Pointwise subtraction of continuous homogeneous maps. -/
instance instSub [AddGroup Y] [IsTopologicalAddGroup Y] [DistribSMul 𝕜 Y] :
    Sub (ContinuousHomogeneousMap 𝕜 X Y) where
  sub F G := ⟨F.toHomogeneousMap - G.toHomogeneousMap, F.continuous.sub G.continuous⟩

@[simp, grind =]
theorem sub_apply [AddGroup Y] [IsTopologicalAddGroup Y] [DistribSMul 𝕜 Y]
    (F G : ContinuousHomogeneousMap 𝕜 X Y) (x : X) : (F - G) x = F x - G x := rfl

/-- Pointwise scalar multiplication on `ContinuousHomogeneousMap 𝕜 X Y` by a commuting continuous
scalar action. -/
instance instSMul {S : Type*} [SMul 𝕜 Y] [SMul S Y] [ContinuousConstSMul S Y]
    [SMulCommClass 𝕜 S Y] : SMul S (ContinuousHomogeneousMap 𝕜 X Y) where
  smul s F := ⟨s • F.toHomogeneousMap, F.continuous.const_smul s⟩

@[simp, grind =]
theorem smul_apply {S : Type*} [SMul 𝕜 Y] [SMul S Y] [ContinuousConstSMul S Y]
    [SMulCommClass 𝕜 S Y] (s : S) (F : ContinuousHomogeneousMap 𝕜 X Y) (x : X) :
    (s • F) x = s • F x := rfl

/-- `AddCommMonoid` structure on `ContinuousHomogeneousMap 𝕜 X Y` inherited pointwise from `Y`. -/
instance instAddCommMonoid [AddCommMonoid Y] [ContinuousAdd Y] [DistribSMul 𝕜 Y] :
    AddCommMonoid (ContinuousHomogeneousMap 𝕜 X Y) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `AddCommGroup` structure on `ContinuousHomogeneousMap 𝕜 X Y` inherited pointwise from `Y`. -/
instance instAddCommGroup [AddCommGroup Y] [IsTopologicalAddGroup Y] [DistribSMul 𝕜 Y] :
    AddCommGroup (ContinuousHomogeneousMap 𝕜 X Y) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module` structure on `ContinuousHomogeneousMap 𝕜 X Y` for any commuting continuous scalar
semiring `S` (in particular `S = 𝕜` when `𝕜` is commutative). -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid Y] [ContinuousAdd Y]
    [DistribSMul 𝕜 Y] [Module S Y] [ContinuousConstSMul S Y] [SMulCommClass 𝕜 S Y] :
    Module S (ContinuousHomogeneousMap 𝕜 X Y) :=
  DFunLike.coe_injective.module S
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

end AlgebraicStructure

section ModuleZero

variable {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [AddCommMonoid Y]
  [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]

@[simp, grind =]
theorem map_zero (F : ContinuousHomogeneousMap 𝕜 X Y) : F 0 = 0 := F.toHomogeneousMap.map_zero

end ModuleZero

end ContinuousHomogeneousMap

/-! ### Bridges with `ContinuousLinearMap` -/

section ContinuousLinearMapBridges

variable {𝕜 X Y Z : Type*} [Semiring 𝕜]

/-- View a continuous linear map `L : X →L[𝕜] Y` as a continuous degree-`1` homogeneous map. -/
@[expose]
def ContinuousLinearMap.toContinuousHomogeneous
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    (L : X →L[𝕜] Y) : ContinuousHomogeneousMap 𝕜 X Y where
  toHomogeneousMap := HomogeneousMap.ofLinearMap L.toLinearMap
  continuous_toFun := L.continuous

@[simp, grind =]
theorem ContinuousLinearMap.toContinuousHomogeneous_apply
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    (L : X →L[𝕜] Y) (x : X) :
    ContinuousLinearMap.toContinuousHomogeneous L x = L x :=
  rfl

/-- `ContinuousLinearMap.toContinuousHomogeneous` is injective. -/
theorem ContinuousLinearMap.toContinuousHomogeneous_injective
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] :
    Function.Injective (ContinuousLinearMap.toContinuousHomogeneous (𝕜 := 𝕜) (X := X) (Y := Y)) :=
  fun _ _ h ↦ _root_.ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x

/-- Post-composition of a continuous homogeneous map `F : ContinuousHomogeneousMap 𝕜 X Y` with a
continuous linear map `L : Y →L[𝕜] Z`. -/
@[expose]
def ContinuousLinearMap.compHomogeneous
    [SMul 𝕜 X] [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module 𝕜 Z]
    (L : Y →L[𝕜] Z) (F : ContinuousHomogeneousMap 𝕜 X Y) : ContinuousHomogeneousMap 𝕜 X Z :=
  (ContinuousLinearMap.toContinuousHomogeneous L).comp F

theorem ContinuousLinearMap.compHomogeneous_def
    [SMul 𝕜 X] [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module 𝕜 Z]
    (L : Y →L[𝕜] Z) (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ContinuousLinearMap.compHomogeneous L F =
      (ContinuousLinearMap.toContinuousHomogeneous L).comp F :=
  rfl

@[simp, grind =]
theorem ContinuousLinearMap.compHomogeneous_apply
    [SMul 𝕜 X] [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module 𝕜 Z]
    (L : Y →L[𝕜] Z) (F : ContinuousHomogeneousMap 𝕜 X Y) (x : X) :
    ContinuousLinearMap.compHomogeneous L F x = L (F x) :=
  rfl

/-- Pre-composition of a continuous homogeneous map `F : ContinuousHomogeneousMap 𝕜 Y Z` with a
continuous linear map `L : X →L[𝕜] Y`. -/
@[expose]
def ContinuousHomogeneousMap.compCLM
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [SMul 𝕜 Z] [TopologicalSpace Z]
    (F : ContinuousHomogeneousMap 𝕜 Y Z) (L : X →L[𝕜] Y) : ContinuousHomogeneousMap 𝕜 X Z :=
  F.comp (ContinuousLinearMap.toContinuousHomogeneous L)

theorem ContinuousHomogeneousMap.compCLM_def
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [SMul 𝕜 Z] [TopologicalSpace Z]
    (F : ContinuousHomogeneousMap 𝕜 Y Z) (L : X →L[𝕜] Y) :
    F.compCLM L = F.comp (ContinuousLinearMap.toContinuousHomogeneous L) :=
  rfl

@[simp, grind =]
theorem ContinuousHomogeneousMap.compCLM_apply
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    [SMul 𝕜 Z] [TopologicalSpace Z]
    (F : ContinuousHomogeneousMap 𝕜 Y Z) (L : X →L[𝕜] Y) (x : X) :
    F.compCLM L x = F (L x) :=
  rfl

end ContinuousLinearMapBridges

/-! ### Normed and Banach Space Structure on `ContinuousHomogeneousMap 𝕜 X Y` -/

namespace ContinuousHomogeneousMap

section Normed

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Automatic linear boundedness**: every continuous degree-`1` homogeneous map between normed
spaces over a nontrivially normed field `𝕜` satisfies a global linear norm bound
`‖F x‖ ≤ C * ‖x‖` with `0 ≤ C`. -/
theorem exists_norm_le_mul (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ∃ C ≥ 0, ∀ x : X, ‖F x‖ ≤ C * ‖x‖ := by
  have hcont : ContinuousAt F 0 := F.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 one_pos
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
  refine ⟨δ⁻¹ * ‖c‖, by positivity, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨n, -, hlt, -, hle⟩ := rescale_to_shell_zpow hc hδ hx
    have hcz : c ^ n ≠ 0 := zpow_ne_zero n (norm_pos_iff.mp hc_pos)
    have hFa : ‖F (c ^ n • x)‖ ≤ 1 := by
      have hdist := hball (by simpa [dist_zero_right] using hlt)
      simpa [dist_zero_right] using hdist.le
    have hFx : F x = (c ^ n)⁻¹ • F (c ^ n • x) := by
      rw [F.map_smul, inv_smul_smul₀ hcz]
    calc
      ‖F x‖ = ‖c ^ n‖⁻¹ * ‖F (c ^ n • x)‖ := by rw [hFx, norm_smul, norm_inv]
      _ ≤ ‖c ^ n‖⁻¹ * 1 := by gcongr
      _ = ‖c ^ n‖⁻¹ := mul_one _
      _ ≤ δ⁻¹ * ‖c‖ * ‖x‖ := hle

/-- The homogeneous operator norm on `ContinuousHomogeneousMap 𝕜 X Y`, defined as the supremum of
`‖F x‖ / ‖x‖` over nonzero vectors `x : X`. -/
noncomputable instance instNorm : Norm (ContinuousHomogeneousMap 𝕜 X Y) where
  norm F := sSup {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖}

/-- Defining supremum formula for the operator norm on `ContinuousHomogeneousMap 𝕜 X Y`. -/
theorem norm_def (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ‖F‖ = sSup {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖} :=
  rfl

private lemma bounds_nonempty (F : ContinuousHomogeneousMap 𝕜 X Y) :
    {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖}.Nonempty := by
  obtain ⟨C, hC₀, hC⟩ := F.exists_norm_le_mul
  exact ⟨C, hC₀, hC⟩

private lemma bounds_bddBelow (F : ContinuousHomogeneousMap 𝕜 X Y) :
    BddBelow {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖} :=
  ⟨0, fun _ hc ↦ hc.1⟩

private lemma isClosed_bounds (F : ContinuousHomogeneousMap 𝕜 X Y) :
    IsClosed {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖} := by
  have hset : {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖} =
      Set.Ici 0 ∩ ⋂ x : X, {c : ℝ | ‖F x‖ ≤ c * ‖x‖} := by
    ext c
    simp
  rw [hset]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_id.mul continuous_const))

/-- **Supremum–infimum duality** for the homogeneous operator norm: the ray-ratio supremum
`‖F‖ = sSup {r | ∃ x ≠ 0, r = ‖F x‖ / ‖x‖}` coincides with the infimum of all nonnegative linear
norm bounds `sInf {c | 0 ≤ c ∧ ∀ x, ‖F x‖ ≤ c * ‖x‖}`. -/
theorem norm_eq_sInf (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ‖F‖ = sInf {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖} := by
  rw [norm_def]
  by_cases hX : Nontrivial X
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    let S := {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖}
    have hS_ne : S.Nonempty := ⟨‖F x₀‖ / ‖x₀‖, x₀, hx₀, rfl⟩
    obtain ⟨C, -, hC⟩ := F.exists_norm_le_mul
    have hS_bdd : BddAbove S := by
      refine ⟨C, ?_⟩
      rintro r ⟨x, hx, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (hC x)
    apply le_antisymm
    · refine le_csInf F.bounds_nonempty fun c hc ↦ csSup_le hS_ne ?_
      rintro r ⟨x, hx, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (hc.2 x)
    · refine csInf_le F.bounds_bddBelow ⟨?_, fun x ↦ ?_⟩
      · have h0 : 0 ≤ ‖F x₀‖ / ‖x₀‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        exact h0.trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)
      · by_cases hx : x = 0
        · simp [hx]
        · exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp (le_csSup hS_bdd ⟨x, hx, rfl⟩)
  · rw [not_nontrivial_iff_subsingleton] at hX
    have hempty : {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact hx (Subsingleton.elim x 0)
    have hIci : {c : ℝ | 0 ≤ c ∧ ∀ x : X, ‖F x‖ ≤ c * ‖x‖} = Set.Ici 0 := by
      ext c
      simp only [mem_ofPred_eq, mem_Ici, and_iff_left_iff_imp]
      intro _ x
      rw [Subsingleton.elim x 0]
      simp
    rw [hempty, Real.sSup_empty, hIci, csInf_Ici]

/-- The homogeneous operator norm is nonnegative. -/
theorem opNorm_nonneg (F : ContinuousHomogeneousMap 𝕜 X Y) : 0 ≤ ‖F‖ := by
  rw [norm_eq_sInf]
  exact (F.isClosed_bounds.csInf_mem F.bounds_nonempty F.bounds_bddBelow).1

/-- Fundamental homogeneous operator-norm estimate `‖F x‖ ≤ ‖F‖ * ‖x‖`. -/
theorem le_opNorm (F : ContinuousHomogeneousMap 𝕜 X Y) (x : X) :
    ‖F x‖ ≤ ‖F‖ * ‖x‖ := by
  rw [norm_eq_sInf]
  exact (F.isClosed_bounds.csInf_mem F.bounds_nonempty F.bounds_bddBelow).2 x

/-- If `0 ≤ M` and `‖F x‖ ≤ M * ‖x‖` for all `x : X`, then `‖F‖ ≤ M`. -/
theorem opNorm_le_bound {F : ContinuousHomogeneousMap 𝕜 X Y} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : X, ‖F x‖ ≤ M * ‖x‖) : ‖F‖ ≤ M := by
  rw [norm_eq_sInf]
  exact csInf_le F.bounds_bddBelow ⟨hM, h⟩

/-- Characterization of `‖F‖ ≤ M` for `0 ≤ M`. -/
theorem opNorm_le_iff {F : ContinuousHomogeneousMap 𝕜 X Y} {M : ℝ} (hM : 0 ≤ M) :
    ‖F‖ ≤ M ↔ ∀ x : X, ‖F x‖ ≤ M * ‖x‖ :=
  ⟨fun h x ↦ (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x)),
    opNorm_le_bound hM⟩

/-- The quotient `‖F x‖ / ‖x‖` is bounded above by `‖F‖` for every `x : X`. -/
theorem ratio_le_opNorm (F : ContinuousHomogeneousMap 𝕜 X Y) (x : X) :
    ‖F x‖ / ‖x‖ ≤ ‖F‖ :=
  div_le_of_le_mul₀ (norm_nonneg x) F.opNorm_nonneg (F.le_opNorm x)

/-- `NormedAddCommGroup` structure on `ContinuousHomogeneousMap 𝕜 X Y` with respect to the
homogeneous operator norm `‖F‖ = sSup {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = ‖F x‖ / ‖x‖}`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ContinuousHomogeneousMap 𝕜 X Y) where
  norm := Norm.norm
  dist F G := ‖-F + G‖
  dist_self F := by
    rw [neg_add_cancel]
    exact le_antisymm (opNorm_le_bound le_rfl fun _ ↦ by simp) (opNorm_nonneg 0)
  dist_comm F G := by
    have hsub : ∀ H : ContinuousHomogeneousMap 𝕜 X Y, ‖-H‖ ≤ ‖H‖ := fun H ↦
      opNorm_le_bound H.opNorm_nonneg fun x ↦ by simpa using H.le_opNorm x
    have hneg : -(-F + G) = -G + F := by abel
    have hneg' : -(-G + F) = -F + G := by abel
    refine le_antisymm ?_ ?_
    · rw [← hneg']
      exact hsub (-G + F)
    · rw [← hneg]
      exact hsub (-F + G)
  dist_triangle F G H := by
    have hsplit : -F + H = (-F + G) + (-G + H) := by abel
    rw [hsplit]
    exact opNorm_le_bound (add_nonneg (-F + G).opNorm_nonneg (-G + H).opNorm_nonneg) fun x ↦
      (norm_add_le ((-F + G) x) ((-G + H) x)).trans
        ((add_le_add ((-F + G).le_opNorm x) ((-G + H).le_opNorm x)).trans_eq (add_mul _ _ _).symm)
  eq_of_dist_eq_zero {F G} h := by
    have hzero : -F + G = 0 := by
      ext x
      refine norm_le_zero_iff.mp ?_
      simpa [h] using (-F + G).le_opNorm x
    exact neg_add_eq_zero.mp hzero
  dist_eq _ _ := rfl

/-- `NormedSpace 𝕜` structure on `ContinuousHomogeneousMap 𝕜 X Y`. -/
instance instNormedSpace : NormedSpace 𝕜 (ContinuousHomogeneousMap 𝕜 X Y) where
  norm_smul_le c F :=
    opNorm_le_bound (mul_nonneg (norm_nonneg c) (norm_nonneg F)) fun x ↦ by
      rw [smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (F.le_opNorm x) (norm_nonneg c)

/-- Pointwise evaluation at `x : X` on `ContinuousHomogeneousMap 𝕜 X Y` is `‖x‖₊`-Lipschitz. -/
theorem lipschitzWith_eval (x : X) :
    LipschitzWith ‖x‖₊ (fun F : ContinuousHomogeneousMap 𝕜 X Y ↦ F x) :=
  LipschitzWith.of_dist_le_mul fun F G ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sub_apply, coe_nnNorm, mul_comm]
    exact (F - G).le_opNorm x

/-- Pointwise evaluation at `x : X` is continuous on `ContinuousHomogeneousMap 𝕜 X Y`. -/
@[continuity, fun_prop]
theorem continuous_eval (x : X) :
    Continuous (fun F : ContinuousHomogeneousMap 𝕜 X Y ↦ F x) :=
  (lipschitzWith_eval x).continuous

/-- **Completeness of `ContinuousHomogeneousMap 𝕜 X Y`**: when `Y` is a Banach space,
`ContinuousHomogeneousMap 𝕜 X Y` is complete under the homogeneous operator norm. -/
instance instCompleteSpace [CompleteSpace Y] :
    CompleteSpace (ContinuousHomogeneousMap 𝕜 X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hpt : ∀ x : X, ∃ y : Y, Tendsto (fun n ↦ F n x) atTop (𝓝 y) := fun x ↦
    cauchySeq_tendsto_of_complete ((lipschitzWith_eval x).uniformContinuous.comp_cauchySeq hF)
  choose g hg using hpt
  have hg_hom : IsHomogeneousMap 𝕜 g := by
    rw [isHomogeneousMap_iff]
    intro c x
    have h₁ : Tendsto (fun n ↦ F n (c • x)) atTop (𝓝 (g (c • x))) := hg (c • x)
    have h₂ : Tendsto (fun n ↦ F n (c • x)) atTop (𝓝 (c • g x)) := by
      simp_rw [map_smul]
      exact ((continuous_const_smul c).tendsto (g x)).comp (hg x)
    exact tendsto_nhds_unique h₁ h₂
  obtain ⟨b, hb₀, hfb, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hF
  have htail : ∀ (n : ℕ) (x : X), ‖F n x - g x‖ ≤ b n * ‖x‖ := by
    intro n x
    have hlim : Tendsto (fun m ↦ ‖F n x - F m x‖) atTop (𝓝 ‖F n x - g x‖) :=
      (tendsto_const_nhds.sub (hg x)).norm
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    calc
      ‖F n x - F m x‖ = ‖(F n - F m) x‖ := rfl
      _ ≤ ‖F n - F m‖ * ‖x‖ := (F n - F m).le_opNorm x
      _ = dist (F n) (F m) * ‖x‖ := by rw [dist_eq_norm]
      _ ≤ b n * ‖x‖ := mul_le_mul_of_nonneg_right (hfb n m n le_rfl hm) (norm_nonneg x)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    let R : ℝ := ‖x₀‖ + 1
    have hR : 0 < R := by positivity
    have hεR : 0 < ε / (3 * R) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_lim (ε / (3 * R)) hεR
    have hbN : b N < ε / (3 * R) := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb₀ N)] at hdist
    have hFN : ContinuousAt (F N) x₀ := (F N).continuous.continuousAt
    rw [Metric.continuousAt_iff] at hFN
    obtain ⟨δ₀, hδ₀, hδN⟩ := hFN (ε / 3) (by positivity)
    refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx ↦ ?_⟩
    have hx_δ₀ : dist x x₀ < δ₀ := hx.trans_le (min_le_left _ _)
    have hx_one : dist x x₀ < 1 := hx.trans_le (min_le_right _ _)
    have hx_norm : ‖x‖ ≤ R := by
      have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
      rw [← dist_eq_norm] at htri
      linarith
    have hx₀_norm : ‖x₀‖ ≤ R := by linarith
    have h₁ : dist (g x) (F N x) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      calc
        ‖F N x - g x‖ ≤ b N * ‖x‖ := htail N x
        _ ≤ b N * R := mul_le_mul_of_nonneg_left hx_norm (hb₀ N)
        _ < ε / (3 * R) * R := mul_lt_mul_of_pos_right hbN hR
        _ = ε / 3 := by field_simp
    have h₂ : dist (F N x) (F N x₀) < ε / 3 := hδN hx_δ₀
    have h₃ : dist (F N x₀) (g x₀) < ε / 3 := by
      rw [dist_eq_norm]
      calc
        ‖F N x₀ - g x₀‖ ≤ b N * ‖x₀‖ := htail N x₀
        _ ≤ b N * R := mul_le_mul_of_nonneg_left hx₀_norm (hb₀ N)
        _ < ε / (3 * R) * R := mul_lt_mul_of_pos_right hbN hR
        _ = ε / 3 := by field_simp
    calc
      dist (g x) (g x₀) ≤ dist (g x) (F N x) + dist (F N x) (F N x₀) + dist (F N x₀) (g x₀) :=
        dist_triangle4 (g x) (F N x) (F N x₀) (g x₀)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let G : ContinuousHomogeneousMap 𝕜 X Y := ⟨⟨g, hg_hom⟩, hg_cont⟩
  refine ⟨G, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun n ↦ norm_nonneg (F n - G)) (fun n ↦ ?_) hb_lim
  exact opNorm_le_bound (hb₀ n) fun x ↦ htail n x

end Normed

section NormedComp

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Submultiplicativity of the homogeneous operator norm under composition. -/
theorem opNorm_comp_le (G : ContinuousHomogeneousMap 𝕜 Y Z)
    (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ‖G.comp F‖ ≤ ‖G‖ * ‖F‖ :=
  opNorm_le_bound (mul_nonneg (norm_nonneg G) (norm_nonneg F)) fun x ↦
    calc
      ‖(G.comp F) x‖ = ‖G (F x)‖ := rfl
      _ ≤ ‖G‖ * ‖F x‖ := G.le_opNorm (F x)
      _ ≤ ‖G‖ * (‖F‖ * ‖x‖) := mul_le_mul_of_nonneg_left (F.le_opNorm x) (norm_nonneg G)
      _ = ‖G‖ * ‖F‖ * ‖x‖ := (mul_assoc _ _ _).symm

end NormedComp

end ContinuousHomogeneousMap

section NormedContinuousLinearMap

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Viewing a continuous linear map as a continuous homogeneous map preserves the operator norm. -/
@[simp]
theorem ContinuousLinearMap.norm_toContinuousHomogeneous (L : X →L[𝕜] Y) :
    ‖ContinuousLinearMap.toContinuousHomogeneous L‖ = ‖L‖ := by
  rw [ContinuousHomogeneousMap.norm_eq_sInf, _root_.ContinuousLinearMap.norm_def]
  rfl

/-- Operator-norm bound for post-composing a continuous homogeneous map with a continuous linear
map. -/
theorem ContinuousLinearMap.norm_compHomogeneous_le (L : Y →L[𝕜] Z)
    (F : ContinuousHomogeneousMap 𝕜 X Y) :
    ‖ContinuousLinearMap.compHomogeneous L F‖ ≤ ‖L‖ * ‖F‖ := by
  rw [ContinuousLinearMap.compHomogeneous_def,
    ← ContinuousLinearMap.norm_toContinuousHomogeneous L]
  exact ContinuousHomogeneousMap.opNorm_comp_le
    (ContinuousLinearMap.toContinuousHomogeneous L) F

/-- Operator-norm bound for pre-composing a continuous homogeneous map with a continuous linear
map. -/
theorem ContinuousHomogeneousMap.norm_compCLM_le (F : ContinuousHomogeneousMap 𝕜 Y Z)
    (L : X →L[𝕜] Y) :
    ‖F.compCLM L‖ ≤ ‖F‖ * ‖L‖ := by
  rw [ContinuousHomogeneousMap.compCLM_def, ← ContinuousLinearMap.norm_toContinuousHomogeneous L]
  exact ContinuousHomogeneousMap.opNorm_comp_le F (ContinuousLinearMap.toContinuousHomogeneous L)

end NormedContinuousLinearMap

namespace ContinuousHomogeneousMap

section NormedIdAndRightInverse

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The operator norm of `ContinuousHomogeneousMap.id 𝕜 X` is at most `1`. -/
theorem norm_id_le : ‖id 𝕜 X‖ ≤ 1 :=
  opNorm_le_bound zero_le_one fun x ↦ by simp

/-- On a nontrivial normed space `X`, the operator norm of `ContinuousHomogeneousMap.id 𝕜 X`
equals `1`. -/
@[simp]
theorem norm_id [Nontrivial X] : ‖id 𝕜 X‖ = 1 := by
  apply le_antisymm norm_id_le
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : 1 * ‖x‖ ≤ ‖id 𝕜 X‖ * ‖x‖ := by simpa using (id 𝕜 X).le_opNorm x
  exact le_of_mul_le_mul_right hle hx_pos

/-- If `R : ContinuousHomogeneousMap 𝕜 Y X` is a right inverse to a continuous linear operator
`T : X →L[𝕜] Y` on a nontrivial normed space `Y`, then `0 < ‖R‖`. -/
theorem norm_pos_of_rightInverse [Nontrivial Y] {R : ContinuousHomogeneousMap 𝕜 Y X}
    {T : X →L[𝕜] Y} (hTR : ∀ y : Y, T (R y) = y) : 0 < ‖R‖ := by
  have hcomp : ContinuousLinearMap.compHomogeneous T R = id 𝕜 Y := by
    ext y
    exact hTR y
  have h1 : (1 : ℝ) ≤ ‖T‖ * ‖R‖ := by
    calc
      (1 : ℝ) = ‖id 𝕜 Y‖ := norm_id.symm
      _ = ‖ContinuousLinearMap.compHomogeneous T R‖ := by rw [hcomp]
      _ ≤ ‖T‖ * ‖R‖ := ContinuousLinearMap.norm_compHomogeneous_le T R
  by_contra! hR
  have hR0 : ‖R‖ = 0 := le_antisymm hR (norm_nonneg R)
  rw [hR0, mul_zero] at h1
  norm_num at h1

end NormedIdAndRightInverse

end ContinuousHomogeneousMap

/-! ### Closed Linear Isometric Embedding `L(X, Y) ↪ H(X, Y)` and Nonlinear Witness -/

section ClosedEmbedding

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Canonical linear isometric embedding of `X →L[𝕜] Y` into `ContinuousHomogeneousMap 𝕜 X Y`. -/
@[expose]
noncomputable def ContinuousLinearMap.toContinuousHomogeneousLI :
    (X →L[𝕜] Y) →ₗᵢ[𝕜] ContinuousHomogeneousMap 𝕜 X Y where
  toFun := ContinuousLinearMap.toContinuousHomogeneous
  map_add' _ _ := rfl
  map_smul' c L := by
    ext x
    simp
  norm_map' L := ContinuousLinearMap.norm_toContinuousHomogeneous L

theorem ContinuousLinearMap.toContinuousHomogeneousLI_def (L : X →L[𝕜] Y) :
    ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := 𝕜) (X := X) (Y := Y) L =
      ContinuousLinearMap.toContinuousHomogeneous L :=
  rfl

@[simp, grind =]
theorem ContinuousLinearMap.toContinuousHomogeneousLI_apply (L : X →L[𝕜] Y) :
    ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := 𝕜) (X := X) (Y := Y) L =
      ContinuousLinearMap.toContinuousHomogeneous L :=
  rfl

/-- A continuous homogeneous map lies in the range of
`ContinuousLinearMap.toContinuousHomogeneousLI` if and only if it is additive. -/
theorem ContinuousLinearMap.mem_range_toContinuousHomogeneousLI_iff
    {F : ContinuousHomogeneousMap 𝕜 X Y} :
    F ∈ Set.range (ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := 𝕜) (X := X) (Y := Y)) ↔
      ∀ x₁ x₂ : X, F (x₁ + x₂) = F x₁ + F x₂ := by
  constructor
  · rintro ⟨L, rfl⟩ x₁ x₂
    exact L.map_add x₁ x₂
  · intro hadd
    refine ⟨{ toFun := F, map_add' := hadd, map_smul' := F.map_smul, cont := F.continuous }, ?_⟩
    ext x
    rfl

/-- The image of `X →L[𝕜] Y` under `ContinuousLinearMap.toContinuousHomogeneousLI` is a closed
subset of `ContinuousHomogeneousMap 𝕜 X Y`. -/
theorem ContinuousLinearMap.isClosed_range_toContinuousHomogeneousLI :
    IsClosed
      (Set.range (ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := 𝕜) (X := X) (Y := Y))) := by
  have hrange :
      Set.range (ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := 𝕜) (X := X) (Y := Y)) =
        ⋂ (x₁ : X) (x₂ : X), {F : ContinuousHomogeneousMap 𝕜 X Y | F (x₁ + x₂) = F x₁ + F x₂} := by
    ext F
    simp only [ContinuousLinearMap.mem_range_toContinuousHomogeneousLI_iff, mem_iInter,
      mem_ofPred_eq]
  rw [hrange]
  refine isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ ?_
  exact isClosed_eq (ContinuousHomogeneousMap.continuous_eval (x₁ + x₂))
    ((ContinuousHomogeneousMap.continuous_eval x₁).add
      (ContinuousHomogeneousMap.continuous_eval x₂))

end ClosedEmbedding

namespace ContinuousHomogeneousMap

section NonlinearWitness

private lemma norm_nonlinearPairAux_le (p : ℂ × ℂ) :
    ‖((‖p.2‖ / (‖p.1‖ + ‖p.2‖) : ℝ) : ℂ) * p.1‖ ≤ ‖p.1‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ‖p.2‖ / (‖p.1‖ + ‖p.2‖) :=
    div_nonneg (norm_nonneg p.2) (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
  rw [abs_of_nonneg hnonneg]
  have hdiv_le : ‖p.2‖ / (‖p.1‖ + ‖p.2‖) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_left (norm_nonneg p.1))
      (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
  exact mul_le_of_le_one_left (norm_nonneg p.1) hdiv_le

/-- Explicit nonlinear continuous `ℂ`-homogeneous map `(z, w) ↦ ((‖w‖ / (‖z‖ + ‖w‖) : ℝ) : ℂ) * z`
from `ℂ × ℂ` to `ℂ`. -/
@[expose]
noncomputable def nonlinearPairWitness : ContinuousHomogeneousMap ℂ (ℂ × ℂ) ℂ where
  toFun p := ((‖p.2‖ / (‖p.1‖ + ‖p.2‖) : ℝ) : ℂ) * p.1
  map_smul' c p := by
    by_cases hc : c = 0
    · simp [hc]
    · have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      have hdiv : ‖c * p.2‖ / (‖c * p.1‖ + ‖c * p.2‖) = ‖p.2‖ / (‖p.1‖ + ‖p.2‖) := by
        rw [norm_mul, norm_mul, ← mul_add]
        exact mul_div_mul_left ‖p.2‖ (‖p.1‖ + ‖p.2‖) hc_norm
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hdiv]
      exact mul_left_comm _ c p.1
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hp₀ : p₀ = 0
    · subst hp₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun p hp ↦ ?_⟩
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, dist_zero_right] at hp ⊢
      exact (norm_nonlinearPairAux_le p).trans_lt ((norm_fst_le p).trans_lt hp)
    · have hsum_ne : ‖p₀.1‖ + ‖p₀.2‖ ≠ 0 := by
        intro hsum
        have hp₁ : ‖p₀.1‖ = 0 :=
          le_antisymm ((le_add_of_nonneg_right (norm_nonneg p₀.2)).trans_eq hsum) (norm_nonneg _)
        have hp₂ : ‖p₀.2‖ = 0 :=
          le_antisymm ((le_add_of_nonneg_left (norm_nonneg p₀.1)).trans_eq hsum) (norm_nonneg _)
        exact hp₀ (Prod.ext (norm_eq_zero.mp hp₁) (norm_eq_zero.mp hp₂))
      have hratio : ContinuousAt (fun p : ℂ × ℂ ↦ ‖p.2‖ / (‖p.1‖ + ‖p.2‖)) p₀ :=
        continuous_snd.norm.continuousAt.div
          (continuous_fst.norm.add continuous_snd.norm).continuousAt hsum_ne
      exact (Complex.continuous_ofReal.continuousAt.comp hratio).mul continuous_fst.continuousAt

theorem nonlinearPairWitness_def (p : ℂ × ℂ) :
    nonlinearPairWitness p = ((‖p.2‖ / (‖p.1‖ + ‖p.2‖) : ℝ) : ℂ) * p.1 :=
  rfl

@[simp, grind =]
theorem nonlinearPairWitness_apply (p : ℂ × ℂ) :
    nonlinearPairWitness p = ((‖p.2‖ / (‖p.1‖ + ‖p.2‖) : ℝ) : ℂ) * p.1 :=
  rfl

/-- `nonlinearPairWitness` is not in the range of `ContinuousLinearMap.toContinuousHomogeneousLI`:
it vanishes at `(1, 0)` and `(0, 1)` yet evaluates to `1 / 2` at `(1, 1)`. -/
theorem nonlinearPairWitness_notMem_range :
    nonlinearPairWitness ∉
      Set.range
        (ContinuousLinearMap.toContinuousHomogeneousLI (𝕜 := ℂ) (X := ℂ × ℂ) (Y := ℂ)) := by
  rw [ContinuousLinearMap.mem_range_toContinuousHomogeneousLI_iff]
  intro hadd
  have h10 : nonlinearPairWitness (1, 0) = 0 := by simp
  have h01 : nonlinearPairWitness (0, 1) = 0 := by simp
  have h11 : nonlinearPairWitness (1, 1) = (1 / 2 : ℂ) := by
    simp only [nonlinearPairWitness_apply, norm_one, mul_one]
    norm_num
  have hsum := hadd (1, 0) (0, 1)
  have hpair : ((1 : ℂ), (0 : ℂ)) + (0, 1) = (1, 1) := by ext <;> simp
  rw [hpair, h11, h10, h01, add_zero] at hsum
  norm_num at hsum

/-- The homogeneous operator norm of `nonlinearPairWitness` on `ℂ × ℂ` (equipped with the sup
product norm) is `1 / 2`. -/
theorem norm_nonlinearPairWitness : ‖nonlinearPairWitness‖ = 1 / 2 := by
  apply le_antisymm
  · refine opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) fun p ↦ ?_
    rw [nonlinearPairWitness_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : 0 ≤ ‖p.1‖ := norm_nonneg p.1
    have hb : 0 ≤ ‖p.2‖ := norm_nonneg p.2
    have hnonneg : 0 ≤ ‖p.2‖ / (‖p.1‖ + ‖p.2‖) := div_nonneg hb (add_nonneg ha hb)
    rw [abs_of_nonneg hnonneg]
    by_cases hsum : ‖p.1‖ + ‖p.2‖ = 0
    · rw [hsum, div_zero, zero_mul]
      positivity
    · have hpos : 0 < ‖p.1‖ + ‖p.2‖ := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have ha_le : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have hb_le : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  · have hle := nonlinearPairWitness.le_opNorm (1, 1)
    have hnorm11 : ‖((1 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    have hval11 : ‖nonlinearPairWitness (1, 1)‖ = 1 / 2 := by
      simp only [nonlinearPairWitness_apply, norm_one, mul_one]
      norm_num
    rw [hval11, hnorm11, mul_one] at hle
    exact hle

end NonlinearWitness

end ContinuousHomogeneousMap

end PaperLib

end
