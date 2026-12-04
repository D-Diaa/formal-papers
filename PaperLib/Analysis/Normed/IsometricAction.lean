/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Analysis.RCLike.Basic

/-!
# Linear Isometric Group Actions, Contragredient Duals, and Invariant Convex Hulls

This module develops the foundational carrier API and geometric theory of groups acting by
surjective linear isometries on seminormed and normed vector spaces:

1. **Bundled linear isometry and scalar unit-sphere groups**
   (`NormedSpace.LinearIsometryGroup`, `NormedSpace.UnitSphereGroup`):
   - `NormedSpace.LinearIsometryGroup 𝕜 X` packages the group $\mathrm{Iso}_{\mathbb{K}}(X)$ of
     surjective `𝕜`-linear isometries `X ≃ₗᵢ[𝕜] X` with canonical `DistribMulAction`,
     `SMulCommClass`, and `IsIsometricSMul` instances so every subgroup
     `H : Subgroup (LinearIsometryGroup 𝕜 X)` acts linearly and isometrically on `X`.
   - `NormedSpace.UnitSphereGroup 𝕜` packages the multiplicative unit sphere
     $S_{\mathbb{K}} = \{\lambda \in \mathbb{K} : \|\lambda\| = 1\}$ as a topological commutative
     group (compact when `[ProperSpace 𝕜]`, hence for `ℝ` and `ℂ`) acting continuously, linearly,
     and isometrically on every `𝕜`-normed space, together with its canonical homomorphism into
     `LinearIsometryGroup 𝕜 X`.
2. **Operator representation and contragredient dual action**
   (`NormedSpace.actLIE`, `NormedSpace.actCLM`, `NormedSpace.actHom`,
   `NormedSpace.Contragredient`):
   - Every linear isometric group action induces bundled `LinearIsometryEquiv` and
     `ContinuousLinearMap` operators of norm `1` (on nontrivial spaces) and a group homomorphism
     into `LinearIsometryGroup 𝕜 X`.
   - `NormedSpace.Contragredient G 𝕜 X` equips the continuous dual `StrongDual 𝕜 X` with the
     canonical contragredient left action $(g \cdot x^*)(x) = x^*(g^{-1} \cdot x)$ without
     colliding with codomain scalar actions when `G` also acts on `𝕜`.
3. **Equivariant operators, invariant sets, and closed convex $G$-invariant hulls**
   (`NormedSpace.IsEquivariantMap`, `NormedSpace.equivariantSubmodule`,
   `NormedSpace.IsInvariantSet`, `NormedSpace.orbitSet`,
   `NormedSpace.closedConvexInvariantHull`):
   - Closure of $\mathcal{L}^G(X, Y)$ as a submodule and topological closed set, equivalence of
     $g \cdot C \subseteq C$ and $g \cdot C = C$, and characterization of
     $\overline{\mathrm{co}}_G(C) = \overline{\mathrm{co}}(G \cdot C)$ as the smallest closed
     convex $G$-invariant subset containing $C$.
4. **Almost-transitive and convex-transitive isometric actions**
   (`NormedSpace.IsAlmostTransitiveAction`, `NormedSpace.IsConvexTransitiveAction`):
   - Every almost-transitive action on the unit sphere of a real normed space is convex-transitive
     (`NormedSpace.IsAlmostTransitiveAction.isConvexTransitiveAction`), proved via the exact convex
     hull identity $\mathrm{co}(S_X) = B_X$ (`NormedSpace.convexHull_sphere_eq_closedBall`).

## Main declarations

* `NormedSpace.LinearIsometryGroup`, `NormedSpace.UnitSphereGroup`,
  `NormedSpace.UnitSphereGroup.toLinearIsometryGroup`, `NormedSpace.scalarCircleSubgroup`.
* `NormedSpace.norm_smul_of_isIsometricSMul`, `NormedSpace.actLIE`, `NormedSpace.actCLM`,
  `NormedSpace.actHom`, `NormedSpace.norm_actCLM`.
* `NormedSpace.Contragredient`, `NormedSpace.Contragredient.equivStrongDual`,
  `NormedSpace.Contragredient.instDistribMulAction`,
  `NormedSpace.Contragredient.instIsIsometricSMul`.
* `NormedSpace.IsEquivariantMap`, `NormedSpace.equivariantSubmodule`,
  `NormedSpace.isClosed_equivariantSubmodule`.
* `NormedSpace.IsInvariantSet`, `NormedSpace.orbitSet`,
  `NormedSpace.closedConvexInvariantHull`,
  `NormedSpace.closedConvexInvariantHull_minimal`.
* `NormedSpace.convexHull_sphere_eq_closedBall`,
  `NormedSpace.IsConvexTransitiveAction`, `NormedSpace.IsAlmostTransitiveAction`,
  `NormedSpace.IsAlmostTransitiveAction.isConvexTransitiveAction`,
  `NormedSpace.isAlmostTransitiveAction_unitSphereGroup_self`.
-/

@[expose] public section

noncomputable section

open Metric
open scoped Pointwise Topology

namespace NormedSpace

/-! ### Section 1: Bundled Linear Isometry Group and Scalar Unit-Sphere Group -/

/-- The group $\mathrm{Iso}_{\mathbb{K}}(X)$ of surjective `𝕜`-linear isometries of a seminormed
`𝕜`-module `X`, packaged as a dedicated carrier so that `LinearIsometryGroup 𝕜 X` and all its
subgroups inherit canonical linear isometric action instances on `X`. -/
@[ext]
structure LinearIsometryGroup (𝕜 X : Type*) [Semiring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] where
  /-- Underlying surjective `𝕜`-linear isometric equivalence. -/
  toEquiv : X ≃ₗᵢ[𝕜] X

namespace LinearIsometryGroup

section Semiring

variable {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- Function coercion evaluating a surjective linear isometry on `X`. -/
instance instCoeFun : CoeFun (LinearIsometryGroup 𝕜 X) (fun _ ↦ X → X) :=
  ⟨fun g x ↦ g.toEquiv x⟩

@[simp]
theorem mk_apply (e : X ≃ₗᵢ[𝕜] X) (x : X) : (⟨e⟩ : LinearIsometryGroup 𝕜 X) x = e x := rfl

theorem toEquiv_apply (g : LinearIsometryGroup 𝕜 X) (x : X) : g.toEquiv x = g x := rfl

/-- Group structure on `LinearIsometryGroup 𝕜 X` under composition, with identity `refl` and
inverse `symm`. -/
instance instGroup : Group (LinearIsometryGroup 𝕜 X) where
  mul g h := ⟨g.toEquiv * h.toEquiv⟩
  one := ⟨1⟩
  inv g := ⟨g.toEquiv⁻¹⟩
  one_mul g := LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun _ ↦ rfl)
  mul_one g := LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun _ ↦ rfl)
  mul_assoc _ _ _ := LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun _ ↦ rfl)
  inv_mul_cancel g :=
    LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun x ↦ g.toEquiv.symm_apply_apply x)

@[simp]
theorem one_toEquiv : (1 : LinearIsometryGroup 𝕜 X).toEquiv = 1 := rfl

@[simp]
theorem mul_toEquiv (g h : LinearIsometryGroup 𝕜 X) :
    (g * h).toEquiv = g.toEquiv * h.toEquiv := rfl

@[simp]
theorem inv_toEquiv (g : LinearIsometryGroup 𝕜 X) : g⁻¹.toEquiv = g.toEquiv⁻¹ := rfl

@[simp]
theorem one_apply (x : X) : (1 : LinearIsometryGroup 𝕜 X) x = x := rfl

@[simp]
theorem mul_apply (g h : LinearIsometryGroup 𝕜 X) (x : X) : (g * h) x = g (h x) := rfl

theorem inv_apply_self (g : LinearIsometryGroup 𝕜 X) (x : X) : g⁻¹ (g x) = x :=
  g.toEquiv.symm_apply_apply x

theorem apply_inv_self (g : LinearIsometryGroup 𝕜 X) (x : X) : g (g⁻¹ x) = x :=
  g.toEquiv.apply_symm_apply x

variable (𝕜 X) in
/-- Multiplicative equivalence identifying `LinearIsometryGroup 𝕜 X` with `X ≃ₗᵢ[𝕜] X`. -/
def mulEquiv : LinearIsometryGroup 𝕜 X ≃* (X ≃ₗᵢ[𝕜] X) where
  toFun := toEquiv
  invFun e := ⟨e⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Canonical distributive multiplicative action of `LinearIsometryGroup 𝕜 X` on `X`. -/
instance instDistribMulAction : DistribMulAction (LinearIsometryGroup 𝕜 X) X where
  smul g x := g.toEquiv x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := g.toEquiv.map_zero
  smul_add g := g.toEquiv.map_add

@[simp]
theorem smul_def (g : LinearIsometryGroup 𝕜 X) (x : X) : g • x = g.toEquiv x := rfl

/-- Action of `LinearIsometryGroup 𝕜 X` commutes with `𝕜`-scalar multiplication. -/
instance instSMulCommClass : SMulCommClass (LinearIsometryGroup 𝕜 X) 𝕜 X where
  smul_comm g c x := g.toEquiv.map_smul c x

/-- Action of `LinearIsometryGroup 𝕜 X` on `X` is isometric. -/
instance instIsIsometricSMul : IsIsometricSMul (LinearIsometryGroup 𝕜 X) X where
  isometry_smul g := g.toEquiv.isometry

end Semiring

end LinearIsometryGroup

/-- The multiplicative unit sphere $S_{\mathbb{K}} = \{\lambda \in \mathbb{K} : \|\lambda\| = 1\}$
of a normed field `𝕜`, equipped with its commutative topological group structure and isometric
scalar action on `𝕜`-normed spaces. -/
@[ext]
structure UnitSphereGroup (𝕜 : Type*) [NormedField 𝕜] where
  /-- Underlying scalar on the unit sphere of `𝕜`. -/
  val : 𝕜
  /-- Unit-norm certificate `‖val‖ = 1`. -/
  norm_val : ‖val‖ = 1

attribute [coe] UnitSphereGroup.val

namespace UnitSphereGroup

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Coercion from `UnitSphereGroup 𝕜` to `𝕜`. -/
instance instCoeOut : CoeOut (UnitSphereGroup 𝕜) 𝕜 := ⟨val⟩

@[simp]
theorem coe_mk (z : 𝕜) (hz : ‖z‖ = 1) : ((⟨z, hz⟩ : UnitSphereGroup 𝕜) : 𝕜) = z := rfl

@[simp]
theorem norm_coe (u : UnitSphereGroup 𝕜) : ‖(u : 𝕜)‖ = 1 := u.norm_val

/-- Every element of `UnitSphereGroup 𝕜` is nonzero as an element of `𝕜`. -/
theorem coe_ne_zero (u : UnitSphereGroup 𝕜) : (u : 𝕜) ≠ 0 := by
  intro h
  have h1 := u.norm_val
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Every element of `UnitSphereGroup 𝕜` belongs to `Metric.sphere (0 : 𝕜) 1`. -/
theorem coe_mem_sphere (u : UnitSphereGroup 𝕜) : (u : 𝕜) ∈ Metric.sphere (0 : 𝕜) 1 :=
  mem_sphere_zero_iff_norm.mpr u.norm_val

variable (𝕜) in
/-- Equivalence between `UnitSphereGroup 𝕜` and `Metric.sphere (0 : 𝕜) 1`. -/
def equivSphere : UnitSphereGroup 𝕜 ≃ Metric.sphere (0 : 𝕜) 1 where
  toFun u := ⟨u.val, mem_sphere_zero_iff_norm.mpr u.norm_val⟩
  invFun z := ⟨z.1, mem_sphere_zero_iff_norm.mp z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Topological space structure on `UnitSphereGroup 𝕜` induced from `Metric.sphere (0 : 𝕜) 1`. -/
instance instTopologicalSpace : TopologicalSpace (UnitSphereGroup 𝕜) :=
  TopologicalSpace.induced (equivSphere 𝕜) inferInstance

variable (𝕜) in
/-- Homeomorphism between `UnitSphereGroup 𝕜` and `Metric.sphere (0 : 𝕜) 1`. -/
def homeomorphSphere : UnitSphereGroup 𝕜 ≃ₜ Metric.sphere (0 : 𝕜) 1 :=
  (equivSphere 𝕜).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Continuity of the coercion `UnitSphereGroup 𝕜 → 𝕜`. -/
theorem continuous_val : Continuous (val : UnitSphereGroup 𝕜 → 𝕜) :=
  continuous_subtype_val.comp (homeomorphSphere 𝕜).continuous

/-- Hausdorff separation on `UnitSphereGroup 𝕜`. -/
instance instT2Space : T2Space (UnitSphereGroup 𝕜) :=
  (homeomorphSphere 𝕜).symm.t2Space

/-- Compactness of `UnitSphereGroup 𝕜` whenever `𝕜` is proper (in particular for `ℝ` and `ℂ`). -/
instance instCompactSpace [ProperSpace 𝕜] : CompactSpace (UnitSphereGroup 𝕜) :=
  (homeomorphSphere 𝕜).symm.compactSpace

/-- Commutative group structure on `UnitSphereGroup 𝕜` under scalar multiplication. -/
instance instCommGroup : CommGroup (UnitSphereGroup 𝕜) where
  mul u v := ⟨u.val * v.val, by rw [norm_mul, u.norm_val, v.norm_val, mul_one]⟩
  one := ⟨1, norm_one⟩
  inv u := ⟨u.val⁻¹, by rw [norm_inv, u.norm_val, inv_one]⟩
  mul_assoc _ _ _ := UnitSphereGroup.ext (mul_assoc _ _ _)
  one_mul _ := UnitSphereGroup.ext (one_mul _)
  mul_one _ := UnitSphereGroup.ext (mul_one _)
  inv_mul_cancel u := UnitSphereGroup.ext (inv_mul_cancel₀ u.coe_ne_zero)
  mul_comm _ _ := UnitSphereGroup.ext (mul_comm _ _)

@[simp]
theorem coe_one : ((1 : UnitSphereGroup 𝕜) : 𝕜) = 1 := rfl

@[simp]
theorem coe_mul (u v : UnitSphereGroup 𝕜) :
    ((u * v : UnitSphereGroup 𝕜) : 𝕜) = (u : 𝕜) * (v : 𝕜) := rfl

@[simp]
theorem coe_inv (u : UnitSphereGroup 𝕜) :
    ((u⁻¹ : UnitSphereGroup 𝕜) : 𝕜) = (u : 𝕜)⁻¹ := rfl

variable (𝕜) in
/-- Antipodal scalar `-1` as an element of `UnitSphereGroup 𝕜`. -/
def negOne : UnitSphereGroup 𝕜 :=
  ⟨-1, by rw [norm_neg, norm_one]⟩

@[simp]
theorem coe_negOne : ((negOne 𝕜 : UnitSphereGroup 𝕜) : 𝕜) = -1 := rfl

/-- Topological group structure on `UnitSphereGroup 𝕜`. -/
instance instIsTopologicalGroup : IsTopologicalGroup (UnitSphereGroup 𝕜) where
  continuous_mul := by
    rw [continuous_induced_rng]
    change Continuous fun p : UnitSphereGroup 𝕜 × UnitSphereGroup 𝕜 ↦ equivSphere 𝕜 (p.1 * p.2)
    exact Continuous.subtype_mk
      ((continuous_val.comp continuous_fst).mul (continuous_val.comp continuous_snd)) _
  continuous_inv := by
    rw [continuous_induced_rng]
    change Continuous fun u : UnitSphereGroup 𝕜 ↦ equivSphere 𝕜 u⁻¹
    exact Continuous.subtype_mk (continuous_val.inv₀ fun u ↦ u.coe_ne_zero) _

section Action

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Scalar multiplication action of `UnitSphereGroup 𝕜` on any `𝕜`-normed space `X`. -/
instance instDistribMulAction : DistribMulAction (UnitSphereGroup 𝕜) X where
  smul u x := (u : 𝕜) • x
  one_smul x := one_smul 𝕜 x
  mul_smul u v x := mul_smul (u : 𝕜) (v : 𝕜) x
  smul_zero u := smul_zero (u : 𝕜)
  smul_add u x y := smul_add (u : 𝕜) x y

@[simp]
theorem smul_def (u : UnitSphereGroup 𝕜) (x : X) : u • x = (u : 𝕜) • x := rfl

/-- Scalar action of `UnitSphereGroup 𝕜` commutes with `𝕜`-scalar multiplication. -/
instance instSMulCommClass : SMulCommClass (UnitSphereGroup 𝕜) 𝕜 X where
  smul_comm u c x := smul_comm (u : 𝕜) c x

/-- Scalar action of `UnitSphereGroup 𝕜` on `X` is isometric. -/
instance instIsIsometricSMul : IsIsometricSMul (UnitSphereGroup 𝕜) X where
  isometry_smul u := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, smul_def, smul_def, ← smul_sub, norm_smul, u.norm_coe, one_mul]

/-- Scalar action of `UnitSphereGroup 𝕜` on `X` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul (UnitSphereGroup 𝕜) X where
  continuous_smul := (continuous_val.comp continuous_fst).smul continuous_snd

variable (𝕜 X) in
/-- Canonical group homomorphism embedding `UnitSphereGroup 𝕜` into `LinearIsometryGroup 𝕜 X`. -/
def toLinearIsometryGroup : UnitSphereGroup 𝕜 →* LinearIsometryGroup 𝕜 X where
  toFun u :=
    ⟨{ toLinearEquiv :=
        { toFun := fun x ↦ (u : 𝕜) • x
          map_add' := smul_add (u : 𝕜)
          map_smul' := fun c x ↦ smul_comm (u : 𝕜) c x
          invFun := fun x ↦ (u⁻¹ : UnitSphereGroup 𝕜) • x
          left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ u.coe_ne_zero]
          right_inv := fun x ↦ by simp [smul_smul, mul_inv_cancel₀ u.coe_ne_zero] }
       norm_map' := fun x ↦ by
         change ‖(u : 𝕜) • x‖ = ‖x‖
         rw [norm_smul, u.norm_coe, one_mul] }⟩
  map_one' := LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun x ↦ one_smul 𝕜 x)
  map_mul' u v := LinearIsometryGroup.ext (LinearIsometryEquiv.ext fun x ↦
    mul_smul (u : 𝕜) (v : 𝕜) x)

@[simp]
theorem toLinearIsometryGroup_apply (u : UnitSphereGroup 𝕜) (x : X) :
    toLinearIsometryGroup 𝕜 X u x = (u : 𝕜) • x := rfl

end Action

end UnitSphereGroup

/-- The subgroup $\{\lambda \mathrm{Id}_X : \lambda \in S_{\mathbb{K}}\}$ of scalar unimodular
multiples of the identity inside `LinearIsometryGroup 𝕜 X`. -/
def scalarCircleSubgroup (𝕜 X : Type*) [NormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Subgroup (LinearIsometryGroup 𝕜 X) :=
  (UnitSphereGroup.toLinearIsometryGroup 𝕜 X).range

@[simp]
theorem mem_scalarCircleSubgroup_iff {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {g : LinearIsometryGroup 𝕜 X} :
    g ∈ scalarCircleSubgroup 𝕜 X ↔ ∃ u : UnitSphereGroup 𝕜,
      UnitSphereGroup.toLinearIsometryGroup 𝕜 X u = g :=
  Iff.rfl

/-! ### Section 2: General Operator Representation of Linear Isometric Group Actions -/

section GeneralAction

/-- Norm preservation `‖g • x‖ = ‖x‖` for a distributive multiplicative action by isometries. -/
@[simp]
theorem norm_smul_of_isIsometricSMul {M X : Type*} [Monoid M] [SeminormedAddCommGroup X]
    [DistribMulAction M X] [IsIsometricSMul M X] (g : M) (x : X) :
    ‖g • x‖ = ‖x‖ := by
  simpa [dist_zero_right, smul_zero] using (isometry_smul X g).dist_eq x 0

variable (𝕜 : Type*) {G X : Type*} [Semiring 𝕜] [Group G]
  [SeminormedAddCommGroup X] [Module 𝕜 X]
  [DistribMulAction G X] [SMulCommClass G 𝕜 X] [IsIsometricSMul G X]

/-- Bundled `LinearIsometryEquiv` induced by `g : G` in a linear isometric group action. -/
def actLIE (g : G) : X ≃ₗᵢ[𝕜] X where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  map_add' x y := smul_add g x y
  map_smul' c x := smul_comm g c x
  norm_map' x := norm_smul_of_isIsometricSMul g x

@[simp]
theorem actLIE_apply (g : G) (x : X) : actLIE 𝕜 g x = g • x := rfl

@[simp]
theorem actLIE_symm (g : G) : (actLIE 𝕜 (X := X) g).symm = actLIE 𝕜 g⁻¹ := by
  ext x; rfl

@[simp]
theorem actLIE_one : actLIE 𝕜 (X := X) (1 : G) = 1 := by
  ext x; exact one_smul G x

@[simp]
theorem actLIE_mul (g h : G) :
    actLIE 𝕜 (X := X) (g * h) = actLIE 𝕜 g * actLIE 𝕜 h := by
  ext x; exact mul_smul g h x

/-- Bundled continuous linear operator `X →L[𝕜] X` induced by `g : G`. -/
def actCLM (g : G) : X →L[𝕜] X :=
  (actLIE 𝕜 g).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem actCLM_apply (g : G) (x : X) : actCLM 𝕜 g x = g • x := rfl

@[simp]
theorem actCLM_one : actCLM 𝕜 (X := X) (1 : G) = ContinuousLinearMap.id 𝕜 X := by
  ext x; exact one_smul G x

@[simp]
theorem actCLM_mul (g h : G) :
    actCLM 𝕜 (X := X) (g * h) = (actCLM 𝕜 g).comp (actCLM 𝕜 h) := by
  ext x; exact mul_smul g h x

@[simp]
theorem actCLM_comp_inv (g : G) :
    (actCLM 𝕜 (X := X) g).comp (actCLM 𝕜 g⁻¹) = ContinuousLinearMap.id 𝕜 X := by
  rw [← actCLM_mul, mul_inv_cancel, actCLM_one]

@[simp]
theorem actCLM_inv_comp (g : G) :
    (actCLM 𝕜 (X := X) g⁻¹).comp (actCLM 𝕜 g) = ContinuousLinearMap.id 𝕜 X := by
  rw [← actCLM_mul, inv_mul_cancel, actCLM_one]

end GeneralAction

/-- Canonical group homomorphism `G →* LinearIsometryGroup 𝕜 X` induced by a linear isometric
action of `G` on `X`. -/
def actHom (G 𝕜 X : Type*) [Semiring 𝕜] [Group G] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [DistribMulAction G X] [SMulCommClass G 𝕜 X] [IsIsometricSMul G X] :
    G →* LinearIsometryGroup 𝕜 X where
  toFun g := ⟨actLIE 𝕜 g⟩
  map_one' := LinearIsometryGroup.ext (actLIE_one 𝕜)
  map_mul' g h := LinearIsometryGroup.ext (actLIE_mul 𝕜 g h)

@[simp]
theorem actHom_apply {G 𝕜 X : Type*} [Semiring 𝕜] [Group G] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [DistribMulAction G X] [SMulCommClass G 𝕜 X] [IsIsometricSMul G X]
    (g : G) (x : X) : actHom G 𝕜 X g x = g • x := rfl

/-- On a nontrivial normed space over a nontrivially normed field, every group element acts as an
operator of norm `1`. -/
theorem norm_actCLM {𝕜 G X : Type*} [NontriviallyNormedField 𝕜] [Group G]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    [DistribMulAction G X] [SMulCommClass G 𝕜 X] [IsIsometricSMul G X] (g : G) :
    ‖actCLM 𝕜 (X := X) g‖ = 1 :=
  (actLIE 𝕜 (X := X) g).toLinearIsometry.norm_toContinuousLinearMap

/-! ### Section 3: Canonical Contragredient Action on the Continuous Dual -/

/-- The continuous dual `StrongDual 𝕜 X` endowed with a group tag `G` carrying the canonical
contragredient left action $(g \cdot \varphi)(x) = \varphi(g^{-1} \cdot x)$ without colliding with
codomain scalar actions when `G` also acts on `𝕜`. -/
@[ext]
structure Contragredient (G 𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  /-- Underlying continuous linear functional in `StrongDual 𝕜 X`. -/
  toStrongDual : StrongDual 𝕜 X

namespace Contragredient

section NormedStructure

variable {G 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Function coercion evaluating a contragredient functional on `X`. -/
instance instCoeFun : CoeFun (Contragredient G 𝕜 X) (fun _ ↦ X → 𝕜) :=
  ⟨fun φ x ↦ φ.toStrongDual x⟩

@[simp]
theorem mk_apply (f : StrongDual 𝕜 X) (x : X) :
    (⟨f⟩ : Contragredient G 𝕜 X) x = f x := rfl

theorem toStrongDual_apply (φ : Contragredient G 𝕜 X) (x : X) :
    φ.toStrongDual x = φ x := rfl

/-- Zero contragredient functional. -/
instance instZero : Zero (Contragredient G 𝕜 X) := ⟨⟨0⟩⟩

/-- Addition of contragredient functionals. -/
instance instAdd : Add (Contragredient G 𝕜 X) := ⟨fun φ ψ ↦ ⟨φ.toStrongDual + ψ.toStrongDual⟩⟩

/-- Negation of contragredient functionals. -/
instance instNeg : Neg (Contragredient G 𝕜 X) := ⟨fun φ ↦ ⟨-φ.toStrongDual⟩⟩

/-- Subtraction of contragredient functionals. -/
instance instSub : Sub (Contragredient G 𝕜 X) := ⟨fun φ ψ ↦ ⟨φ.toStrongDual - ψ.toStrongDual⟩⟩

/-- Natural-number scalar multiplication on `Contragredient G 𝕜 X`. -/
instance instSMulNat : SMul ℕ (Contragredient G 𝕜 X) := ⟨fun n φ ↦ ⟨n • φ.toStrongDual⟩⟩

/-- Integer scalar multiplication on `Contragredient G 𝕜 X`. -/
instance instSMulInt : SMul ℤ (Contragredient G 𝕜 X) := ⟨fun n φ ↦ ⟨n • φ.toStrongDual⟩⟩

/-- Scalar multiplication by `𝕜` on `Contragredient G 𝕜 X`. -/
instance instSMulField : SMul 𝕜 (Contragredient G 𝕜 X) :=
  ⟨fun c φ ↦ ⟨c • φ.toStrongDual⟩⟩

/-- Operator norm on `Contragredient G 𝕜 X` inherited from `StrongDual 𝕜 X`. -/
instance instNorm : Norm (Contragredient G 𝕜 X) := ⟨fun φ ↦ ‖φ.toStrongDual‖⟩

/-- Distance on `Contragredient G 𝕜 X` inherited from `StrongDual 𝕜 X`. -/
instance instDist : Dist (Contragredient G 𝕜 X) :=
  ⟨fun φ ψ ↦ dist φ.toStrongDual ψ.toStrongDual⟩

/-- Extended distance on `Contragredient G 𝕜 X` inherited from `StrongDual 𝕜 X`. -/
instance instEDist : EDist (Contragredient G 𝕜 X) :=
  ⟨fun φ ψ ↦ edist φ.toStrongDual ψ.toStrongDual⟩

@[simp]
theorem norm_mk (f : StrongDual 𝕜 X) : ‖(⟨f⟩ : Contragredient G 𝕜 X)‖ = ‖f‖ := rfl

@[simp]
theorem norm_toStrongDual (φ : Contragredient G 𝕜 X) : ‖φ.toStrongDual‖ = ‖φ‖ := rfl

/-- Normed additive commutative group structure on `Contragredient G 𝕜 X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (Contragredient G 𝕜 X) where
  add_assoc _ _ _ := Contragredient.ext (add_assoc _ _ _)
  zero_add _ := Contragredient.ext (zero_add _)
  add_zero _ := Contragredient.ext (add_zero _)
  nsmul n φ := n • φ
  nsmul_zero _ := Contragredient.ext (zero_smul _ _)
  nsmul_succ n φ := Contragredient.ext (succ_nsmul φ.toStrongDual n)
  zsmul n φ := n • φ
  zsmul_zero' _ := Contragredient.ext (zero_zsmul _)
  zsmul_succ' n φ := Contragredient.ext (SubNegMonoid.zsmul_succ' n φ.toStrongDual)
  zsmul_neg' n φ := Contragredient.ext (SubNegMonoid.zsmul_neg' n φ.toStrongDual)
  neg_add_cancel _ := Contragredient.ext (neg_add_cancel _)
  add_comm _ _ := Contragredient.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Contragredient.ext (sub_eq_add_neg _ _)
  dist_self φ := dist_self φ.toStrongDual
  dist_comm φ ψ := dist_comm φ.toStrongDual ψ.toStrongDual
  dist_triangle φ ψ χ := dist_triangle φ.toStrongDual ψ.toStrongDual χ.toStrongDual
  edist_dist φ ψ := edist_dist φ.toStrongDual ψ.toStrongDual
  dist_eq φ ψ := dist_eq_norm_neg_add φ.toStrongDual ψ.toStrongDual
  eq_of_dist_eq_zero {φ ψ} h := by
    have hd : dist φ.toStrongDual ψ.toStrongDual = 0 := h
    rw [dist_eq_norm] at hd
    apply Contragredient.ext
    ext x
    have hx : ‖(φ.toStrongDual - ψ.toStrongDual) x‖ ≤ 0 := by
      simpa [hd] using (φ.toStrongDual - ψ.toStrongDual).le_opNorm x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

/-- Normed space structure over `𝕜` on `Contragredient G 𝕜 X`. -/
instance instNormedSpace : NormedSpace 𝕜 (Contragredient G 𝕜 X) where
  one_smul φ := Contragredient.ext (one_smul 𝕜 φ.toStrongDual)
  mul_smul a b φ := Contragredient.ext (mul_smul a b φ.toStrongDual)
  smul_zero a := Contragredient.ext (smul_zero a)
  smul_add a φ ψ := Contragredient.ext (smul_add a φ.toStrongDual ψ.toStrongDual)
  add_smul a b φ := Contragredient.ext (add_smul a b φ.toStrongDual)
  zero_smul φ := Contragredient.ext (zero_smul 𝕜 φ.toStrongDual)
  norm_smul_le a φ := norm_smul_le a φ.toStrongDual

variable (G 𝕜 X) in
/-- Canonical `𝕜`-linear isometric equivalence between `Contragredient G 𝕜 X` and
`StrongDual 𝕜 X`. -/
def equivStrongDual : Contragredient G 𝕜 X ≃ₗᵢ[𝕜] StrongDual 𝕜 X where
  toFun := toStrongDual
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem equivStrongDual_apply (φ : Contragredient G 𝕜 X) :
    equivStrongDual G 𝕜 X φ = φ.toStrongDual := rfl

@[simp]
theorem equivStrongDual_symm_apply (f : StrongDual 𝕜 X) :
    (equivStrongDual G 𝕜 X).symm f = ⟨f⟩ := rfl

/-- Completeness of `Contragredient G 𝕜 X` when `𝕜` is complete. -/
instance instCompleteSpace [CompleteSpace 𝕜] : CompleteSpace (Contragredient G 𝕜 X) :=
  ((equivStrongDual G 𝕜 X).isometry.isUniformInducing.completeSpace_congr
    (equivStrongDual G 𝕜 X).surjective).mpr inferInstance

end NormedStructure

section ContragredientAction

variable {G 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [Group G] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [DistribMulAction G X] [SMulCommClass G 𝕜 X] [IsIsometricSMul G X]

/-- Canonical contragredient scalar multiplication $(g \cdot \varphi)(x) = \varphi(g^{-1} \cdot x)$
of `G` on `Contragredient G 𝕜 X`. -/
instance instSMulGroup : SMul G (Contragredient G 𝕜 X) :=
  ⟨fun g φ ↦ ⟨φ.toStrongDual.comp (actCLM 𝕜 g⁻¹)⟩⟩

/-- Canonical contragredient left action $(g \cdot \varphi)(x) = \varphi(g^{-1} \cdot x)$ of `G`
on `Contragredient G 𝕜 X`. -/
instance instDistribMulAction : DistribMulAction G (Contragredient G 𝕜 X) where
  one_smul φ := Contragredient.ext (ContinuousLinearMap.ext fun x ↦ by
    change φ.toStrongDual ((1 : G)⁻¹ • x) = φ.toStrongDual x
    rw [inv_one, one_smul])
  mul_smul g h φ := Contragredient.ext (ContinuousLinearMap.ext fun x ↦ by
    change φ.toStrongDual ((g * h)⁻¹ • x) = φ.toStrongDual (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul])
  smul_zero g := Contragredient.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
  smul_add g φ ψ := Contragredient.ext (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Pointwise formula $(g \cdot \varphi)(x) = \varphi(g^{-1} \cdot x)$ for the contragredient
action. -/
@[simp]
theorem smul_apply (g : G) (φ : Contragredient G 𝕜 X) (x : X) :
    (g • φ) x = φ (g⁻¹ • x) := rfl

theorem toStrongDual_smul (g : G) (φ : Contragredient G 𝕜 X) :
    (g • φ).toStrongDual = φ.toStrongDual.comp (actCLM 𝕜 g⁻¹) := rfl

/-- The contragredient action commutes with `𝕜`-scalar multiplication. -/
instance instSMulCommClass : SMulCommClass G 𝕜 (Contragredient G 𝕜 X) where
  smul_comm _ _ _ := Contragredient.ext (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- The contragredient action of `G` on `Contragredient G 𝕜 X` is isometric. -/
instance instIsIsometricSMul : IsIsometricSMul G (Contragredient G 𝕜 X) where
  isometry_smul g := Isometry.of_dist_eq fun φ ψ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    let f : StrongDual 𝕜 X := φ.toStrongDual - ψ.toStrongDual
    change ‖f.comp (actCLM 𝕜 g⁻¹)‖ = ‖f‖
    apply le_antisymm
    · refine (f.comp (actCLM 𝕜 g⁻¹)).opNorm_le_bound (norm_nonneg f) fun x ↦ ?_
      simpa using f.le_opNorm (g⁻¹ • x)
    · refine f.opNorm_le_bound (norm_nonneg (f.comp (actCLM 𝕜 g⁻¹))) fun x ↦ ?_
      have hx : f x = (f.comp (actCLM 𝕜 g⁻¹)) (g • x) := by simp
      rw [hx]
      simpa using (f.comp (actCLM 𝕜 g⁻¹)).le_opNorm (g • x)

end ContragredientAction

end Contragredient

/-! ### Section 4: Equivariant Operators, Invariant Sets, and Closed Convex Invariant Hulls -/

section EquivariantAndInvariant

/-- A continuous linear map `T : X →L[𝕜] Y` between spaces with `G`-actions is `$G$-equivariant`
(intertwining) if `T (g • x) = g • T x` for all `g : G` and `x : X`. -/
def IsEquivariantMap (G : Type*) {𝕜 X Y : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] [SMul G Y]
    (T : X →L[𝕜] Y) : Prop :=
  ∀ (g : G) (x : X), T (g • x) = g • T x

theorem isEquivariantMap_def (G : Type*) {𝕜 X Y : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] [SMul G Y]
    (T : X →L[𝕜] Y) :
    IsEquivariantMap G T = (∀ (g : G) (x : X), T (g • x) = g • T x) := rfl

@[simp, grind =]
theorem isEquivariantMap_iff {G 𝕜 X Y : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] [SMul G Y]
    {T : X →L[𝕜] Y} :
    IsEquivariantMap G T ↔ ∀ (g : G) (x : X), T (g • x) = g • T x := Iff.rfl

theorem isEquivariantMap_id (G 𝕜 X : Type*) [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X] :
    IsEquivariantMap G (ContinuousLinearMap.id 𝕜 X) :=
  fun _ _ ↦ rfl

/-- The `𝕜`-submodule $\mathcal{L}^G(X, Y)$ of `G`-equivariant continuous linear maps inside
`X →L[𝕜] Y` when `𝕜` is commutative and commutes with the `G`-action on `Y`. -/
def equivariantSubmodule (G 𝕜 X Y : Type*) [CommSemiring 𝕜] [Monoid G]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] [Module 𝕜 Y]
    [ContinuousConstSMul 𝕜 Y] [DistribMulAction G Y] [SMulCommClass G 𝕜 Y] :
    Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | IsEquivariantMap G T}
  zero_mem' g _ := (smul_zero g).symm
  add_mem' {S T} hS hT g x := by simp [hS g x, hT g x, smul_add]
  smul_mem' c {T} hT g x := by simp [hT g x, smul_comm]

@[simp]
theorem mem_equivariantSubmodule_iff {G 𝕜 X Y : Type*} [CommSemiring 𝕜] [Monoid G]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [SMul G X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] [Module 𝕜 Y]
    [ContinuousConstSMul 𝕜 Y] [DistribMulAction G Y] [SMulCommClass G 𝕜 Y] {T : X →L[𝕜] Y} :
    T ∈ equivariantSubmodule G 𝕜 X Y ↔ IsEquivariantMap G T := Iff.rfl

/-- The submodule $\mathcal{L}^G(X, Y)$ of `G`-equivariant bounded linear operators between normed
spaces is closed in the operator-norm topology whenever each `g • ·` on `Y` is continuous. -/
theorem isClosed_equivariantSubmodule {G 𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SMul G X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [DistribMulAction G Y]
    [SMulCommClass G 𝕜 Y] [ContinuousConstSMul G Y] :
    IsClosed (equivariantSubmodule G 𝕜 X Y : Set (X →L[𝕜] Y)) := by
  have heq : (equivariantSubmodule G 𝕜 X Y : Set (X →L[𝕜] Y)) =
      ⋂ (g : G) (x : X), {T : X →L[𝕜] Y | T (g • x) = g • T x} := by
    ext T
    simp [IsEquivariantMap]
  rw [heq]
  refine isClosed_iInter fun g ↦ isClosed_iInter fun x ↦ ?_
  exact isClosed_eq (ContinuousLinearMap.apply 𝕜 Y (g • x)).continuous
    ((continuous_const_smul g).comp (ContinuousLinearMap.apply 𝕜 Y x).continuous)

/-- A subset `C` of `X` is `$G$-invariant` if `g • x ∈ C` for every `g : G` and `x ∈ C`. -/
def IsInvariantSet (G : Type*) {X : Type*} [SMul G X] (C : Set X) : Prop :=
  ∀ (g : G), ∀ x ∈ C, g • x ∈ C

theorem isInvariantSet_def (G : Type*) {X : Type*} [SMul G X] (C : Set X) :
    IsInvariantSet G C = (∀ (g : G), ∀ x ∈ C, g • x ∈ C) := rfl

@[simp, grind =]
theorem isInvariantSet_iff {G X : Type*} [SMul G X] {C : Set X} :
    IsInvariantSet G C ↔ ∀ (g : G), ∀ x ∈ C, g • x ∈ C := Iff.rfl

/-- For a group action, `IsInvariantSet G C` holds if and only if `g • C = C` for all `g : G`. -/
theorem isInvariantSet_iff_smul_eq {G X : Type*} [Group G] [MulAction G X] {C : Set X} :
    IsInvariantSet G C ↔ ∀ g : G, g • C = C := by
  constructor
  · intro hC g
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hC g x hx
    · intro x hx
      exact ⟨g⁻¹ • x, hC g⁻¹ x hx, smul_inv_smul g x⟩
  · intro hC g x hx
    rw [← hC g]
    exact ⟨x, hx, rfl⟩

/-- The `$G$-orbit` $G \cdot C = \{g \cdot x : g \in G,\, x \in C\}$ of a subset `C ⊆ X`. -/
def orbitSet (G : Type*) {X : Type*} [SMul G X] (C : Set X) : Set X :=
  {z : X | ∃ (g : G), ∃ x ∈ C, g • x = z}

theorem orbitSet_def (G : Type*) {X : Type*} [SMul G X] (C : Set X) :
    orbitSet G C = {z : X | ∃ (g : G), ∃ x ∈ C, g • x = z} := rfl

@[simp, grind =]
theorem mem_orbitSet_iff {G X : Type*} [SMul G X] {C : Set X} {z : X} :
    z ∈ orbitSet G C ↔ ∃ (g : G), ∃ x ∈ C, g • x = z := Iff.rfl

theorem orbitSet_eq_iUnion {G X : Type*} [SMul G X] (C : Set X) :
    orbitSet G C = ⋃ g : G, g • C := by
  ext z; simp [orbitSet, Set.mem_smul_set]

theorem subset_orbitSet {G X : Type*} [Monoid G] [MulAction G X] (C : Set X) :
    C ⊆ orbitSet G C :=
  fun x hx ↦ ⟨1, x, hx, one_smul G x⟩

theorem isInvariantSet_orbitSet {G X : Type*} [Monoid G] [MulAction G X] (C : Set X) :
    IsInvariantSet G (orbitSet G C) := by
  rintro g _ ⟨h, x, hx, rfl⟩
  exact ⟨g * h, x, hx, mul_smul g h x⟩

/-- The **closed convex $G$-invariant hull** $\overline{\mathrm{co}}_G(C) =
\overline{\mathrm{co}}(G \cdot C)$ of a subset `C` of a topological real vector space `X`. -/
def closedConvexInvariantHull (G : Type*) {X : Type*} [TopologicalSpace X] [AddCommMonoid X]
    [Module ℝ X] [SMul G X] (C : Set X) : Set X :=
  closure (convexHull ℝ (orbitSet G C))

theorem closedConvexInvariantHull_def (G : Type*) {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] [SMul G X] (C : Set X) :
    closedConvexInvariantHull G C = closure (convexHull ℝ (orbitSet G C)) := rfl

/-- `closedConvexInvariantHull G C` is closed. -/
theorem isClosed_closedConvexInvariantHull (G : Type*) {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] [SMul G X] (C : Set X) :
    IsClosed (closedConvexInvariantHull G C) :=
  isClosed_closure

/-- `closedConvexInvariantHull G C` is convex in any real seminormed space. -/
theorem convex_closedConvexInvariantHull (G : Type*) {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SMul G X] (C : Set X) :
    Convex ℝ (closedConvexInvariantHull G C) :=
  Convex.closure (convex_convexHull ℝ (orbitSet G C))

/-- `closedConvexInvariantHull G C` contains `C`. -/
theorem subset_closedConvexInvariantHull (G : Type*) {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] [Monoid G] [MulAction G X] (C : Set X) :
    C ⊆ closedConvexInvariantHull G C :=
  (subset_orbitSet C).trans ((subset_convexHull ℝ _).trans subset_closure)

/-- `closedConvexInvariantHull G C` is `$G$-invariant` under any real-linear continuous group
action. -/
theorem isInvariantSet_closedConvexInvariantHull (G : Type*) {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] [Group G] [DistribMulAction G X] [SMulCommClass G ℝ X]
    [ContinuousConstSMul G X] (C : Set X) :
    IsInvariantSet G (closedConvexInvariantHull G C) := by
  intro g z hz
  let L : X →ₗ[ℝ] X :=
    { toFun := fun x ↦ g • x
      map_add' := smul_add g
      map_smul' := fun r x ↦ smul_comm g r x }
  have hcont : Continuous L := continuous_const_smul g
  have himg_cl : L '' closure (convexHull ℝ (orbitSet G C)) ⊆
      closure (L '' convexHull ℝ (orbitSet G C)) :=
    image_closure_subset_closure_image hcont
  have himg_conv : L '' convexHull ℝ (orbitSet G C) = convexHull ℝ (L '' orbitSet G C) :=
    L.image_convexHull (orbitSet G C)
  have himg_orb : L '' orbitSet G C ⊆ orbitSet G C := by
    rintro _ ⟨w, hw, rfl⟩
    exact isInvariantSet_orbitSet C g w hw
  have hmem : L z ∈ L '' closure (convexHull ℝ (orbitSet G C)) := ⟨z, hz, rfl⟩
  exact closure_mono (convexHull_mono himg_orb) (himg_conv ▸ himg_cl hmem)

/-- `closedConvexInvariantHull G C` is the smallest closed convex `$G$-invariant` subset of `X`
containing `C`. -/
theorem closedConvexInvariantHull_minimal {G X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] [SMul G X] {C K : Set X}
    (hCK : C ⊆ K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_inv : IsInvariantSet G K) :
    closedConvexInvariantHull G C ⊆ K := by
  refine closure_minimal (convexHull_min ?_ hK_conv) hK_closed
  rintro _ ⟨g, x, hx, rfl⟩
  exact hK_inv g x (hCK hx)

end EquivariantAndInvariant

/-! ### Section 5: Convex-Transitive and Almost-Transitive Actions on the Unit Sphere -/

section Transitivity

/-- In any nontrivial real normed space `X`, the convex hull of the unit sphere
`Metric.sphere (0 : X) 1` equals the closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem convexHull_sphere_eq_closedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    convexHull ℝ (Metric.sphere (0 : X) 1) = Metric.closedBall (0 : X) 1 := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_closedBall 0 1)
    intro x hx
    exact sphere_subset_closedBall hx
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    by_cases hy0 : y = 0
    · subst hy0
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : X := ‖v‖⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hnegu : -u ∈ Metric.sphere (0 : X) 1 := by
        simpa [mem_sphere_zero_iff_norm] using hu
      have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by module
      have hmem : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) ∈
          convexHull ℝ (Metric.sphere (0 : X) 1) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hnegu)
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      rwa [hmid] at hmem
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : X := ‖y‖⁻¹ • y
      have hu : u ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hnegu : -u ∈ Metric.sphere (0 : X) 1 := by
        simpa [mem_sphere_zero_iff_norm] using hu
      let a : ℝ := (1 + ‖y‖) / 2
      let b : ℝ := (1 - ‖y‖) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hcomb : a • u + b • (-u) = y := by
        have hdiff : a • u + b • (-u) = (a - b) • u := by module
        have hab_sub : a - b = ‖y‖ := by dsimp [a, b]; ring
        rw [hdiff, hab_sub]
        simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
      rw [← hcomb]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hnegu)
        ha hb hab

/-- A multiplicative action of `G` on a real seminormed space `X` is **convex-transitive** if
every unit vector `x ∈ S_X` is a big point: $\overline{\mathrm{co}}(G \cdot x) = B_X$. -/
def IsConvexTransitiveAction (G : Type*) [Monoid G] {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MulAction G X] : Prop :=
  ∀ x ∈ Metric.sphere (0 : X) 1,
    closure (convexHull ℝ (MulAction.orbit G x)) = Metric.closedBall (0 : X) 1

theorem isConvexTransitiveAction_def (G : Type*) [Monoid G] {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MulAction G X] :
    IsConvexTransitiveAction G (X := X) =
      (∀ x ∈ Metric.sphere (0 : X) 1,
        closure (convexHull ℝ (MulAction.orbit G x)) = Metric.closedBall (0 : X) 1) := rfl

@[simp, grind =]
theorem isConvexTransitiveAction_iff {G X : Type*} [Monoid G] [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [MulAction G X] :
    IsConvexTransitiveAction G (X := X) ↔
      ∀ x ∈ Metric.sphere (0 : X) 1,
        closure (convexHull ℝ (MulAction.orbit G x)) = Metric.closedBall (0 : X) 1 := Iff.rfl

/-- A multiplicative action of `G` on a seminormed space `X` is **almost transitive** if the orbit
`MulAction.orbit G x` of every unit vector `x ∈ S_X` is norm-dense in `S_X`. -/
def IsAlmostTransitiveAction (G : Type*) [Monoid G] {X : Type*} [SeminormedAddCommGroup X]
    [MulAction G X] : Prop :=
  ∀ x ∈ Metric.sphere (0 : X) 1,
    closure (MulAction.orbit G x) = Metric.sphere (0 : X) 1

theorem isAlmostTransitiveAction_def (G : Type*) [Monoid G] {X : Type*} [SeminormedAddCommGroup X]
    [MulAction G X] :
    IsAlmostTransitiveAction G (X := X) =
      (∀ x ∈ Metric.sphere (0 : X) 1,
        closure (MulAction.orbit G x) = Metric.sphere (0 : X) 1) := rfl

@[simp, grind =]
theorem isAlmostTransitiveAction_iff {G X : Type*} [Monoid G] [SeminormedAddCommGroup X]
    [MulAction G X] :
    IsAlmostTransitiveAction G (X := X) ↔
      ∀ x ∈ Metric.sphere (0 : X) 1,
        closure (MulAction.orbit G x) = Metric.sphere (0 : X) 1 := Iff.rfl

/-- Every almost-transitive isometric action on a real normed space is convex-transitive. -/
theorem IsAlmostTransitiveAction.isConvexTransitiveAction {G X : Type*} [Group G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [DistribMulAction G X] [IsIsometricSMul G X]
    (h : IsAlmostTransitiveAction G (X := X)) :
    IsConvexTransitiveAction G (X := X) := by
  intro x hx
  have hnt : Nontrivial X := by
    refine ⟨⟨x, 0, fun hx0 ↦ ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, hx0, norm_zero] at hx
    exact zero_ne_one hx
  apply Set.Subset.antisymm
  · refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 1)) isClosed_closedBall
    rintro _ ⟨g, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul_of_isIsometricSMul]
    exact (mem_sphere_zero_iff_norm.mp hx).le
  · have hsub : Metric.sphere (0 : X) 1 ⊆ closure (convexHull ℝ (MulAction.orbit G x)) := by
      rw [← h x hx]
      exact closure_mono (subset_convexHull ℝ _)
    have hconv : Convex ℝ (closure (convexHull ℝ (MulAction.orbit G x))) :=
      Convex.closure (convex_convexHull ℝ _)
    rw [← @convexHull_sphere_eq_closedBall X _ _ hnt]
    exact convexHull_min hsub hconv

/-- The scalar action of `UnitSphereGroup 𝕜` on the one-dimensional normed space `𝕜` itself is
transitive on `Metric.sphere (0 : 𝕜) 1` and hence almost transitive. -/
theorem isAlmostTransitiveAction_unitSphereGroup_self (𝕜 : Type*) [NormedField 𝕜] :
    IsAlmostTransitiveAction (UnitSphereGroup 𝕜) (X := 𝕜) := by
  intro x hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx1; exact zero_ne_one hx1
  have horb : MulAction.orbit (UnitSphereGroup 𝕜) x = Metric.sphere (0 : 𝕜) 1 := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖u • x‖ = 1
      rw [UnitSphereGroup.smul_def, smul_eq_mul, norm_mul, u.norm_coe, hx1, one_mul]
    · intro hy
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      let u : UnitSphereGroup 𝕜 := ⟨y / x, by rw [norm_div, hy1, hx1, div_one]⟩
      refine ⟨u, ?_⟩
      change (y / x) * x = y
      exact div_mul_cancel₀ y hx0
  rw [horb, isClosed_sphere.closure_eq]

end Transitivity

end NormedSpace
