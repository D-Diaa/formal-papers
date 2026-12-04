/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone
public import PaperLib.Geometry.Metric.HilbertMetric.Domain

import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Convex Projective Cone Pairs, Fock–Goncharov Coordinates, and Hilbert Cross-Ratio Bridges

This module develops contragredient duality for sharp convex cones and properly convex
$\mathbb{RP}^2$ surface cone quotients, algebraic incident projective flags, Fock–Goncharov
projective flag triple and directed edge coordinates, Veronese Fuchsian and non-Fuchsian Hitchin
evaluations, and completeness/geodesicity plus exact logarithmic cross-ratio bridges to
`PaperLib.Metric.hilbertDomainDist` under standard Lean axioms:

1. **Contragredient Cone-Preserving Subgroups and Convex $\mathbb{RP}^2$ Surface Cone Pairs**
   (`PaperLib.Projectivization`):
   - `PaperLib.Projectivization.IsConePreservingSubgroup`,
     `PaperLib.Projectivization.contragredient_image_openDualCone`, and
     `PaperLib.Projectivization.isConePreservingSubgroup_dual` on `TauCeti.IsSharpConvexCone` via
     `TauCeti.openDualCone`.
   - `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient` and
     `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient.openDualCone_sharp_and_inv` for
     `3`-dimensional properly convex projective surface quotients.
2. **Incident Projective Flags and Fock–Goncharov Coordinates** (`PaperLib.Projectivization`):
   - `PaperLib.Projectivization.IsIncidentFlag`,
     `PaperLib.Projectivization.fockGoncharovTripleRatio`, and
     `PaperLib.Projectivization.fockGoncharovEdgeRatio` over arbitrary fields with multi-parameter
     nonzero rescaling invariance, $\mathrm{GL}(K, V)$ projective invariance, cyclic symmetry,
     transposition inversion, opposite-edge product identity, vanishing criteria, and positivity
     predicates `PaperLib.Projectivization.IsFockGoncharovPositiveTriple` and
     `PaperLib.Projectivization.IsFockGoncharovPositiveQuad`.
3. **Veronese Fuchsian Locus, Hitchin Evaluation, and Hilbert Metric Bridge**
   (`PaperLib.Projectivization` and `PaperLib.Metric`):
   - Fuchsian Veronese conic specialization via `AlgebraicGeometry.veroneseVec 2`
     ($T = 1$, $Z^+ = Z^- > 0$), non-Fuchsian Hitchin positive-orthant evaluation ($T = 8 \ne 1$),
     exact logarithmic cross-ratio bridge
     `PaperLib.Projectivization.hilbertDomainDist_eq_log_flagCrossRatio` and edge-sum formula
     `PaperLib.Projectivization.hilbertDomainDist_eq_add_log_fockGoncharovEdgeRatio`, and
     completeness/geodesicity `PaperLib.Metric.hilbertDomain_complete_and_geodesic`.

## Main definitions

- `PaperLib.Projectivization.IsConePreservingSubgroup`,
  `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient`: cone-preserving continuous subgroups and
  properly convex $\mathbb{RP}^2$ surface cone quotients.
- `PaperLib.Projectivization.IsIncidentFlag`,
  `PaperLib.Projectivization.fockGoncharovTripleRatio`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio`,
  `PaperLib.Projectivization.IsFockGoncharovPositiveTriple`,
  `PaperLib.Projectivization.IsFockGoncharovPositiveQuad`: incident projective flags, triple
  and directed edge coordinates, and positivity predicates.
- `PaperLib.Projectivization.stdDet3`, `PaperLib.Projectivization.veroneseCovec`: standard
  determinant $3$-form on $\mathbb{R}^3$ and supporting Veronese conic covectors.

## Main results

- `PaperLib.Projectivization.contragredient_image_openDualCone`,
  `PaperLib.Projectivization.isConePreservingSubgroup_dual`,
  `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient.openDualCone_sharp_and_inv`:
  contragredient invariance of open dual cones.
- `PaperLib.Projectivization.fockGoncharovTripleRatio_smul`,
  `PaperLib.Projectivization.fockGoncharovTripleRatio_gl_invariant`,
  `PaperLib.Projectivization.fockGoncharovTripleRatio_cycle`,
  `PaperLib.Projectivization.fockGoncharovTripleRatio_swap12`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio_smul`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio_gl_invariant`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio_mul_opposite`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio_swap24`: symmetries, projective invariance,
  and opposite-edge cancellation of Fock–Goncharov ratios.
- `PaperLib.Projectivization.fockGoncharovTripleRatio_veronese`,
  `PaperLib.Projectivization.fockGoncharovEdgeRatio_veronese`,
  `PaperLib.Projectivization.exists_positive_nonFuchsian_tripleRatio`: Veronese Fuchsian locus
  identities and strictly non-Fuchsian positive orthant triple ratio $T = 8$.
- `PaperLib.Projectivization.hilbertDomainDist_eq_log_flagCrossRatio`,
  `PaperLib.Projectivization.hilbertDomainDist_eq_add_log_fockGoncharovEdgeRatio`,
  `PaperLib.Metric.hilbertDomain_complete_and_geodesic`: logarithmic flag cross-ratio and
  Fock–Goncharov edge-sum formulas for the Hilbert metric on bounded open convex domains, and
  completeness/geodesicity.

## References

- V. V. Fock and A. B. Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*,
  Publ. Math. Inst. Hautes Études Sci. **103** (2006), 1–211.
- [M. Berger, *Geometry I*][berger1987] (1987), Universitext, Springer Berlin.
- [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge University Press,
  doi:10.1017/CBO9780511910135.
- [J. Heinonen, *Lectures on analysis on metric spaces*][heinonen2001] (2001), Universitext,
  Springer-Verlag, New York, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.

## Tags

Fock–Goncharov coordinates, Hilbert metric, convex projective geometry, dual cone, Veronese conic
-/

public section

noncomputable section

open _root_.Metric (isBounded_Ioo)
open PaperLib.Metric (HilbertDomain hilbertDomainDist hilbertDomainDist_eq_log_crossRatio)
open TauCeti (IsSharpConvexCone openDualCone openDualCone_image_cle
  IsProperlyConvexProjectiveQuotient contragredientGLHom contragredientGLHom_image_openDualCone
  IsGeodesicSpace)

namespace PaperLib

namespace Projectivization

/-! ### 1. Contragredient Cone-Preserving Subgroups and Convex $\mathbb{RP}^2$ Cones -/

section ConePreserving

/-- A subgroup $\Gamma \le (V \simeq_L[\mathbb{R}] V)$ is a **cone-preserving projective surface
group** on a sharp open convex cone $C \subseteq V$ if $C$ is a sharp convex cone and every
$g \in \Gamma$ maps $C$ onto $C$. -/
def IsConePreservingSubgroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) (Γ : Subgroup (V ≃L[ℝ] V)) : Prop :=
  IsSharpConvexCone C ∧ ∀ g ∈ Γ, (g : V → V) '' C = C

/-- Definitional unfolding of `PaperLib.Projectivization.IsConePreservingSubgroup`. -/
theorem isConePreservingSubgroup_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) (Γ : Subgroup (V ≃L[ℝ] V)) :
    IsConePreservingSubgroup C Γ = (IsSharpConvexCone C ∧ ∀ g ∈ Γ, (g : V → V) '' C = C) := by
  rfl

/-- Logical characterization of `PaperLib.Projectivization.IsConePreservingSubgroup`. -/
@[grind =]
theorem isConePreservingSubgroup_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {Γ : Subgroup (V ≃L[ℝ] V)} :
    IsConePreservingSubgroup C Γ ↔ IsSharpConvexCone C ∧ ∀ g ∈ Γ, (g : V → V) '' C = C :=
  Iff.rfl

/-- A cone-preserving subgroup acts on a sharp open convex cone `C`. -/
theorem IsConePreservingSubgroup.isSharpConvexCone {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} {Γ : Subgroup (V ≃L[ℝ] V)}
    (h : IsConePreservingSubgroup C Γ) : IsSharpConvexCone C :=
  h.1

/-- Every element `g ∈ Γ` of a cone-preserving subgroup maps `C` onto `C`. -/
theorem IsConePreservingSubgroup.image_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {Γ : Subgroup (V ≃L[ℝ] V)} (h : IsConePreservingSubgroup C Γ)
    {g : V ≃L[ℝ] V} (hg : g ∈ Γ) : (g : V → V) '' C = C :=
  h.2 g hg

/-- Every inverse `g⁻¹` for `g ∈ Γ` of a cone-preserving subgroup maps `C` onto `C`. -/
theorem IsConePreservingSubgroup.inv_image_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} {Γ : Subgroup (V ≃L[ℝ] V)}
    (h : IsConePreservingSubgroup C Γ) {g : V ≃L[ℝ] V} (hg : g ∈ Γ) :
    ((g⁻¹ : V ≃L[ℝ] V) : V → V) '' C = C :=
  h.2 g⁻¹ (Γ.inv_mem hg)

/-- Contragredient invariance of the open dual cone: if $g \in (V \simeq_L[\mathbb{R}] V)$ maps
$C$ onto $C$, then its contragredient equivalence `g.arrowCongrSL (ContinuousLinearEquiv.refl ℝ ℝ)`
maps `TauCeti.openDualCone C` onto `TauCeti.openDualCone C`. -/
theorem contragredient_image_openDualCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {g : V ≃L[ℝ] V} (hg : (g : V → V) '' C = C) :
    (g.arrowCongrSL (ContinuousLinearEquiv.refl ℝ ℝ) : StrongDual ℝ V → StrongDual ℝ V) ''
        openDualCone C =
      openDualCone C := by
  rw [← openDualCone_image_cle g C, hg]

/-- On any finite-dimensional real normed space $V$ (in particular $\dim_{\mathbb{R}} V = 3$ for
convex $\mathbb{RP}^2$ structures), if $(C, \Gamma)$ is a cone-preserving pair, then
`TauCeti.openDualCone C` is also a sharp convex cone preserved by every contragredient automorphism
of $\Gamma$. -/
theorem isConePreservingSubgroup_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} {Γ : Subgroup (V ≃L[ℝ] V)}
    (h : IsConePreservingSubgroup C Γ) :
    IsSharpConvexCone (openDualCone C) ∧
      ∀ g ∈ Γ, (g.arrowCongrSL (ContinuousLinearEquiv.refl ℝ ℝ) :
        StrongDual ℝ V → StrongDual ℝ V) '' openDualCone C = openDualCone C :=
  ⟨h.1.isSharpConvexCone_openDualCone, fun g hg ↦ contragredient_image_openDualCone (h.2 g hg)⟩

/-- Predicate that `(C, Γ)` is a **properly convex $\mathbb{RP}^2$ surface cone pair**: `V` is a
`3`-dimensional real normed vector space and `(C, Γ)` is a properly convex projective quotient
(`TauCeti.IsProperlyConvexProjectiveQuotient C Γ`). -/
def IsConvexRP2SurfaceQuotient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : Set V)
    (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) : Prop :=
  Module.finrank ℝ V = 3 ∧ IsProperlyConvexProjectiveQuotient C Γ

/-- Definitional unfolding of `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient`. -/
theorem isConvexRP2SurfaceQuotient_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) :
    IsConvexRP2SurfaceQuotient C Γ =
      (Module.finrank ℝ V = 3 ∧ IsProperlyConvexProjectiveQuotient C Γ) := by
  rfl

/-- Logical characterization of `PaperLib.Projectivization.IsConvexRP2SurfaceQuotient`. -/
@[grind =]
theorem isConvexRP2SurfaceQuotient_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)} :
    IsConvexRP2SurfaceQuotient C Γ ↔
      Module.finrank ℝ V = 3 ∧ IsProperlyConvexProjectiveQuotient C Γ :=
  Iff.rfl

/-- The ambient space of a convex $\mathbb{RP}^2$ surface cone pair has dimension `3`. -/
theorem IsConvexRP2SurfaceQuotient.finrank_eq_three {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (h : IsConvexRP2SurfaceQuotient C Γ) : Module.finrank ℝ V = 3 :=
  h.1

/-- A convex $\mathbb{RP}^2$ surface cone pair is a properly convex projective quotient. -/
theorem IsConvexRP2SurfaceQuotient.isProperlyConvexProjectiveQuotient {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)} (h : IsConvexRP2SurfaceQuotient C Γ) :
    IsProperlyConvexProjectiveQuotient C Γ :=
  h.2

/-- The cone underlying a convex $\mathbb{RP}^2$ surface cone pair is sharp and convex. -/
theorem IsConvexRP2SurfaceQuotient.isSharpConvexCone {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (h : IsConvexRP2SurfaceQuotient C Γ) : IsSharpConvexCone C :=
  h.2.1

/-- Every convex $\mathbb{RP}^2$ surface cone pair `(C, Γ)` induces a sharp dual convex cone
`TauCeti.openDualCone C` in the `3`-dimensional dual space `StrongDual ℝ V` preserved bijectively
by every element of the contragredient image `Γ.map (TauCeti.contragredientGLHom V)`. -/
theorem IsConvexRP2SurfaceQuotient.openDualCone_sharp_and_inv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (h : IsConvexRP2SurfaceQuotient C Γ) :
    Module.finrank ℝ (StrongDual ℝ V) = 3 ∧
      IsSharpConvexCone (openDualCone C) ∧
      ∀ g ∈ Γ,
        (fun φ : StrongDual ℝ V ↦ contragredientGLHom V g • φ) '' openDualCone C =
          openDualCone C := by
  have hfin : Module.finrank ℝ (StrongDual ℝ V) = 3 :=
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).symm.finrank_eq.trans
      (Subspace.dual_finrank_eq.trans h.1)
  refine ⟨hfin, h.2.1.isSharpConvexCone_openDualCone, fun g hg ↦ ?_⟩
  exact contragredientGLHom_image_openDualCone (h.2.2.1 g hg) (h.2.2.1 g⁻¹ (Γ.inv_mem hg))

end ConePreserving

/-! ### 2. Fock–Goncharov Projective Flag Triple and Edge Cross-Ratios -/

section AlgebraicProjectiveFlags

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A pair $(v, \alpha) \in V \times V^*$ represents an **incident projective flag** (a point
$[v] \in \mathbb{P}(V)$ lying on a hyperplane $\mathbb{P}(\ker \alpha)$) if $v \ne 0$,
$\alpha \ne 0$, and $\alpha(v) = 0$. -/
def IsIncidentFlag (v : V) (α : Module.Dual K V) : Prop :=
  v ≠ 0 ∧ α ≠ 0 ∧ α v = 0

/-- Definitional unfolding of `PaperLib.Projectivization.IsIncidentFlag`. -/
theorem isIncidentFlag_def (v : V) (α : Module.Dual K V) :
    IsIncidentFlag v α = (v ≠ 0 ∧ α ≠ 0 ∧ α v = 0) := by
  rfl

/-- Logical characterization of `PaperLib.Projectivization.IsIncidentFlag`. -/
@[grind =]
theorem isIncidentFlag_iff {v : V} {α : Module.Dual K V} :
    IsIncidentFlag v α ↔ v ≠ 0 ∧ α ≠ 0 ∧ α v = 0 :=
  Iff.rfl

/-- The vector component of an incident projective flag is nonzero. -/
theorem IsIncidentFlag.ne_zero {v : V} {α : Module.Dual K V} (h : IsIncidentFlag v α) :
    v ≠ 0 :=
  h.1

/-- The covector component of an incident projective flag is nonzero. -/
theorem IsIncidentFlag.dual_ne_zero {v : V} {α : Module.Dual K V} (h : IsIncidentFlag v α) :
    α ≠ 0 :=
  h.2.1

/-- The covector component of an incident projective flag vanishes on the vector component. -/
theorem IsIncidentFlag.apply_eq_zero {v : V} {α : Module.Dual K V} (h : IsIncidentFlag v α) :
    α v = 0 :=
  h.2.2

/-- Independent nonzero rescaling of $v$ and $\alpha$ preserves `IsIncidentFlag`. -/
theorem isIncidentFlag_smul_iff {v : V} {α : Module.Dual K V} {c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsIncidentFlag (c₁ • v) (c₂ • α) ↔ IsIncidentFlag v α := by
  simp [isIncidentFlag_iff, hc₁, hc₂]

/-- Nonzero rescaling preserves `IsIncidentFlag`. -/
theorem IsIncidentFlag.smul {v : V} {α : Module.Dual K V} (h : IsIncidentFlag v α)
    {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsIncidentFlag (c₁ • v) (c₂ • α) :=
  (isIncidentFlag_smul_iff hc₁ hc₂).mpr h

/-- Contragredient $\mathrm{GL}(K, V)$ action preserves `IsIncidentFlag`. -/
theorem isIncidentFlag_gl_iff (g : LinearMap.GeneralLinearGroup K V) (v : V)
    (α : Module.Dual K V) :
    IsIncidentFlag (g.1 v) (α.comp g⁻¹.1) ↔ IsIncidentFlag v α := by
  have hinv : ∀ w : V, g⁻¹.1 (g.1 w) = w :=
    fun w ↦ LinearMap.congr_fun (congrArg Units.val (inv_mul_cancel g)) w
  refine ⟨fun ⟨hv, hα, h0⟩ ↦ ⟨fun h ↦ hv (by simp [h]), fun h ↦ hα (by simp [h]),
    by simpa [hinv v] using h0⟩,
    fun ⟨hv, hα, h0⟩ ↦ ⟨fun h ↦ hv (by simpa [hinv v] using congrArg g⁻¹.1 h),
      fun h ↦ hα (LinearMap.ext fun x ↦ by simpa [hinv x] using LinearMap.congr_fun h (g.1 x)),
      by simp [hinv v, h0]⟩⟩

/-- Contragredient $\mathrm{GL}(K, V)$ image of an incident projective flag is an incident flag. -/
theorem IsIncidentFlag.gl (g : LinearMap.GeneralLinearGroup K V) {v : V} {α : Module.Dual K V}
    (h : IsIncidentFlag v α) :
    IsIncidentFlag (g.1 v) (α.comp g⁻¹.1) :=
  (isIncidentFlag_gl_iff g v α).mpr h

/-- **Fock–Goncharov Triple Ratio**
$T(F_1, F_2, F_3) = \frac{\alpha_1(v_2)\alpha_2(v_3)\alpha_3(v_1)}
{\alpha_1(v_3)\alpha_2(v_1)\alpha_3(v_2)}$ of three flags $(v_i, \alpha_i) \in V \times V^*$. -/
def fockGoncharovTripleRatio (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V) (α₂ : Module.Dual K V)
    (v₃ : V) (α₃ : Module.Dual K V) : K :=
  (α₁ v₂ * α₂ v₃ * α₃ v₁) / (α₁ v₃ * α₂ v₁ * α₃ v₂)

/-- Definitional unfolding of `PaperLib.Projectivization.fockGoncharovTripleRatio`. -/
theorem fockGoncharovTripleRatio_def (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V)
    (α₂ : Module.Dual K V) (v₃ : V) (α₃ : Module.Dual K V) :
    fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ =
      (α₁ v₂ * α₂ v₃ * α₃ v₁) / (α₁ v₃ * α₂ v₁ * α₃ v₂) := by
  rfl

/-- Independent nonzero rescaling invariance of `fockGoncharovTripleRatio` across all three
vectors and three covectors. -/
theorem fockGoncharovTripleRatio_smul {v₁ v₂ v₃ : V} {α₁ α₂ α₃ : Module.Dual K V}
    {c₁ c₂ c₃ d₁ d₂ d₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) :
    fockGoncharovTripleRatio (c₁ • v₁) (d₁ • α₁) (c₂ • v₂) (d₂ • α₂) (c₃ • v₃) (d₃ • α₃) =
      fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ := by
  rw [fockGoncharovTripleRatio_def, fockGoncharovTripleRatio_def]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  have hnz : d₁ * d₂ * d₃ * c₁ * c₂ * c₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃) hc₁) hc₂) hc₃
  have hnum : c₂ * (d₁ * α₁ v₂) * (c₃ * (d₂ * α₂ v₃)) * (c₁ * (d₃ * α₃ v₁)) =
      (d₁ * d₂ * d₃ * c₁ * c₂ * c₃) * (α₁ v₂ * α₂ v₃ * α₃ v₁) := by ring
  have hden : c₃ * (d₁ * α₁ v₃) * (c₁ * (d₂ * α₂ v₁)) * (c₂ * (d₃ * α₃ v₂)) =
      (d₁ * d₂ * d₃ * c₁ * c₂ * c₃) * (α₁ v₃ * α₂ v₁ * α₃ v₂) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hnz

/-- **$\mathrm{GL}(K, V)$ Invariance of `fockGoncharovTripleRatio`**. -/
@[simp, grind =]
theorem fockGoncharovTripleRatio_gl_invariant (g : LinearMap.GeneralLinearGroup K V)
    (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V) (α₂ : Module.Dual K V)
    (v₃ : V) (α₃ : Module.Dual K V) :
    fockGoncharovTripleRatio (g.1 v₁) (α₁.comp g⁻¹.1) (g.1 v₂) (α₂.comp g⁻¹.1)
        (g.1 v₃) (α₃.comp g⁻¹.1) =
      fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ := by
  have hinv : ∀ v : V, g⁻¹.1 (g.1 v) = v :=
    fun v ↦ LinearMap.congr_fun (congrArg Units.val (inv_mul_cancel g)) v
  simp [fockGoncharovTripleRatio_def, hinv]

/-- Cyclic permutation invariance $T(F_2, F_3, F_1) = T(F_1, F_2, F_3)$. -/
theorem fockGoncharovTripleRatio_cycle (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V)
    (α₂ : Module.Dual K V) (v₃ : V) (α₃ : Module.Dual K V) :
    fockGoncharovTripleRatio v₂ α₂ v₃ α₃ v₁ α₁ =
      fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ := by
  rw [fockGoncharovTripleRatio_def, fockGoncharovTripleRatio_def]; ring

/-- Odd transposition inversion $T(F_2, F_1, F_3) = T(F_1, F_2, F_3)^{-1}$. -/
theorem fockGoncharovTripleRatio_swap12 (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V)
    (α₂ : Module.Dual K V) (v₃ : V) (α₃ : Module.Dual K V) :
    fockGoncharovTripleRatio v₂ α₂ v₁ α₁ v₃ α₃ =
      (fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃)⁻¹ := by
  rw [fockGoncharovTripleRatio_def, fockGoncharovTripleRatio_def, inv_div]; ring

/-- **Fock–Goncharov Directed Edge Ratio**
$Z(F_1; v_2, v_3, v_4) = -\frac{\alpha_1(v_2)\,\omega(v_1, v_3, v_4)}
{\alpha_1(v_4)\,\omega(v_1, v_3, v_2)}$ relative to a volume $3$-form
$\omega \in \bigwedge^3 V^*$. -/
def fockGoncharovEdgeRatio (ω : V [⋀^Fin 3]→ₗ[K] K) (v₁ : V) (α₁ : Module.Dual K V)
    (v₂ v₃ v₄ : V) : K :=
  -((α₁ v₂ * ω ![v₁, v₃, v₄]) / (α₁ v₄ * ω ![v₁, v₃, v₂]))

/-- Definitional unfolding of `PaperLib.Projectivization.fockGoncharovEdgeRatio`. -/
theorem fockGoncharovEdgeRatio_def (ω : V [⋀^Fin 3]→ₗ[K] K) (v₁ : V) (α₁ : Module.Dual K V)
    (v₂ v₃ v₄ : V) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ =
      -((α₁ v₂ * ω ![v₁, v₃, v₄]) / (α₁ v₄ * ω ![v₁, v₃, v₂])) := by
  rfl

/-- Alternating-sign rewrite eliminating the leading minus sign by swapping $(v_3, v_2) \mapsto
(v_2, v_3)$ in the denominator:
$Z(F_1; v_2, v_3, v_4) = \frac{\alpha_1(v_2)\,\omega(v_1, v_3, v_4)}
{\alpha_1(v_4)\,\omega(v_1, v_2, v_3)}$. -/
theorem fockGoncharovEdgeRatio_eq_pos_div (ω : V [⋀^Fin 3]→ₗ[K] K) (v₁ : V)
    (α₁ : Module.Dual K V) (v₂ v₃ v₄ : V) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ =
      (α₁ v₂ * ω ![v₁, v₃, v₄]) / (α₁ v₄ * ω ![v₁, v₂, v₃]) := by
  have hswap : ω ![v₁, v₃, v₂] = -ω ![v₁, v₂, v₃] := by
    have hcomp : ![v₁, v₃, v₂] = ![v₁, v₂, v₃] ∘ Equiv.swap (1 : Fin 3) 2 := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact ω.map_swap ![v₁, v₂, v₃] (by decide : (1 : Fin 3) ≠ 2)
  rw [fockGoncharovEdgeRatio_def, hswap, mul_neg, div_neg, neg_neg]

private lemma alternatingMap_fin3_smul (ω : V [⋀^Fin 3]→ₗ[K] K) (a b c : V)
    (s₁ s₂ s₃ : K) :
    ω ![s₁ • a, s₂ • b, s₃ • c] = (s₁ * s₂ * s₃) * ω ![a, b, c] := by
  have hv : ![s₁ • a, s₂ • b, s₃ • c] = fun i ↦ ![s₁, s₂, s₃] i • ![a, b, c] i := by
    ext i; fin_cases i <;> rfl
  have hprod : (∏ i : Fin 3, ![s₁, s₂, s₃] i) = s₁ * s₂ * s₃ := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hv, ω.map_smul_univ, hprod, smul_eq_mul]

/-- Independent nonzero rescaling invariance of `fockGoncharovEdgeRatio` in
$(\omega, v_1, \alpha_1, v_2, v_3, v_4)$. -/
theorem fockGoncharovEdgeRatio_smul {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ v₂ v₃ v₄ : V}
    {α₁ : Module.Dual K V} {c₀ c₁ d₁ c₂ c₃ c₄ : K}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hd₁ : d₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) :
    fockGoncharovEdgeRatio (c₀ • ω) (c₁ • v₁) (d₁ • α₁) (c₂ • v₂) (c₃ • v₃) (c₄ • v₄) =
      fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ := by
  rw [fockGoncharovEdgeRatio_def, fockGoncharovEdgeRatio_def]
  simp only [smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, alternatingMap_fin3_smul]
  congr 1
  have hnz : c₀ * d₁ * c₁ * c₂ * c₃ * c₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hd₁) hc₁) hc₂) hc₃) hc₄
  have hnum : c₂ * (d₁ * α₁ v₂) * (c₀ * (c₁ * c₃ * c₄ * ω ![v₁, v₃, v₄])) =
      (c₀ * d₁ * c₁ * c₂ * c₃ * c₄) * (α₁ v₂ * ω ![v₁, v₃, v₄]) := by ring
  have hden : c₄ * (d₁ * α₁ v₄) * (c₀ * (c₁ * c₃ * c₂ * ω ![v₁, v₃, v₂])) =
      (c₀ * d₁ * c₁ * c₂ * c₃ * c₄) * (α₁ v₄ * ω ![v₁, v₃, v₂]) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hnz

/-- **$\mathrm{GL}(K, V)$ Invariance of `fockGoncharovEdgeRatio`** on any $3$-dimensional vector
space $V$ over $K$ (`Module.finrank K V = 3`). -/
theorem fockGoncharovEdgeRatio_gl_invariant [FiniteDimensional K V]
    (hdim : Module.finrank K V = 3) (ω : V [⋀^Fin 3]→ₗ[K] K)
    (g : LinearMap.GeneralLinearGroup K V) (v₁ : V) (α₁ : Module.Dual K V) (v₂ v₃ v₄ : V) :
    fockGoncharovEdgeRatio ω (g.1 v₁) (α₁.comp g⁻¹.1) (g.1 v₂) (g.1 v₃) (g.1 v₄) =
      fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ := by
  let b : Module.Basis (Fin 3) K V := Module.finBasisOfFinrankEq K V hdim
  have hcomp := AlternatingMap.compLinearMap_eq_det_smul b ω g.1
  have hωg : ∀ x y z : V, ω ![g.1 x, g.1 y, g.1 z] = LinearMap.det g.1 * ω ![x, y, z] := by
    intro x y z
    have hv : ![g.1 x, g.1 y, g.1 z] = fun i ↦ g.1 (![x, y, z] i) := by
      ext i; fin_cases i <;> rfl
    rw [hv, ← AlternatingMap.compLinearMap_apply, hcomp, smul_apply, smul_eq_mul]
  have hdet_ne : LinearMap.det g.1 ≠ 0 := by
    have hmul : LinearMap.det g.1 * LinearMap.det g⁻¹.1 = 1 := by
      rw [← LinearMap.det.map_mul, show g.1 * g⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel g),
        map_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hinv : ∀ v : V, g⁻¹.1 (g.1 v) = v :=
    fun v ↦ LinearMap.congr_fun (congrArg Units.val (inv_mul_cancel g)) v
  rw [fockGoncharovEdgeRatio_def, fockGoncharovEdgeRatio_def]
  simp only [LinearMap.comp_apply, hinv, hωg]
  congr 1
  rw [show α₁ v₂ * (LinearMap.det g.1 * ω ![v₁, v₃, v₄]) =
      LinearMap.det g.1 * (α₁ v₂ * ω ![v₁, v₃, v₄]) by ring,
    show α₁ v₄ * (LinearMap.det g.1 * ω ![v₁, v₃, v₂]) =
      LinearMap.det g.1 * (α₁ v₄ * ω ![v₁, v₃, v₂]) by ring]
  exact mul_div_mul_left _ _ hdet_ne

/-- Swapping the outer vertices $v_2$ and $v_4$ inverts `fockGoncharovEdgeRatio`. -/
theorem fockGoncharovEdgeRatio_swap24 (ω : V [⋀^Fin 3]→ₗ[K] K) (v₁ : V)
    (α₁ : Module.Dual K V) (v₂ v₃ v₄ : V) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₄ v₃ v₂ =
      (fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄)⁻¹ := by
  rw [fockGoncharovEdgeRatio_def, fockGoncharovEdgeRatio_def, inv_neg, inv_div]

/-- If $\alpha_1(v_2) = 0$, the directed Fock–Goncharov edge ratio vanishes. -/
theorem fockGoncharovEdgeRatio_eq_zero_of_apply_eq_zero (ω : V [⋀^Fin 3]→ₗ[K] K)
    {v₁ : V} {α₁ : Module.Dual K V} {v₂ v₃ v₄ : V} (h : α₁ v₂ = 0) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ = 0 := by
  rw [fockGoncharovEdgeRatio_def, h, zero_mul, zero_div, neg_zero]

/-- If $(v_1, v_3, v_4)$ is degenerate with respect to $\omega$ ($\omega(v_1, v_3, v_4) = 0$),
the directed Fock–Goncharov edge ratio vanishes. -/
theorem fockGoncharovEdgeRatio_eq_zero_of_map_eq_zero (ω : V [⋀^Fin 3]→ₗ[K] K)
    {v₁ : V} {α₁ : Module.Dual K V} {v₂ v₃ v₄ : V} (h : ω ![v₁, v₃, v₄] = 0) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ = 0 := by
  rw [fockGoncharovEdgeRatio_def, h, mul_zero, zero_div, neg_zero]

/-- **Opposite-Edge Product Identity**: multiplying the two directed Fock–Goncharov edge ratios
$Z(F_1; v_2, v_3, v_4)$ and $Z(F_3; v_4, v_1, v_2)$ across an oriented diagonal cancels the volume
$3$-form factors completely and yields the pure flag cross-ratio
$\frac{\alpha_1(v_2)\alpha_3(v_4)}{\alpha_1(v_4)\alpha_3(v_2)}$. -/
theorem fockGoncharovEdgeRatio_mul_opposite (ω : V [⋀^Fin 3]→ₗ[K] K)
    {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (hω₁ : ω ![v₁, v₂, v₃] ≠ 0) (hω₂ : ω ![v₁, v₃, v₄] ≠ 0) :
    fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ * fockGoncharovEdgeRatio ω v₃ α₃ v₄ v₁ v₂ =
      (α₁ v₂ * α₃ v₄) / (α₁ v₄ * α₃ v₂) := by
  have hcyc : ∀ a b c : V, ω ![c, a, b] = ω ![a, b, c] := by
    intro a b c
    have hc1 : ![c, a, b] = ![a, c, b] ∘ Equiv.swap (0 : Fin 3) 1 := by ext i; fin_cases i <;> rfl
    have hc2 : ![a, c, b] = ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 := by ext i; fin_cases i <;> rfl
    rw [hc1, ω.map_swap ![a, c, b] (by decide : (0 : Fin 3) ≠ 1), hc2,
      ω.map_swap ![a, b, c] (by decide : (1 : Fin 3) ≠ 2), neg_neg]
  rw [fockGoncharovEdgeRatio_eq_pos_div, fockGoncharovEdgeRatio_eq_pos_div,
    hcyc v₁ v₂ v₃, (hcyc v₄ v₁ v₃).trans (hcyc v₁ v₃ v₄), div_mul_div_comm]
  have hnum : α₁ v₂ * ω ![v₁, v₃, v₄] * (α₃ v₄ * ω ![v₁, v₂, v₃]) =
      (ω ![v₁, v₂, v₃] * ω ![v₁, v₃, v₄]) * (α₁ v₂ * α₃ v₄) := by ring
  have hden : α₁ v₄ * ω ![v₁, v₂, v₃] * (α₃ v₂ * ω ![v₁, v₃, v₄]) =
      (ω ![v₁, v₂, v₃] * ω ![v₁, v₃, v₄]) * (α₁ v₄ * α₃ v₂) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero hω₁ hω₂)

end AlgebraicProjectiveFlags

section FockGoncharovPositivity

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- A flag triple $((v_1, \alpha_1), (v_2, \alpha_2), (v_3, \alpha_3))$ is **Fock–Goncharov
positive** if all three pairs are incident projective flags and their triple ratio is strictly
positive ($0 < T(F_1, F_2, F_3)$). -/
def IsFockGoncharovPositiveTriple (v₁ : V) (α₁ : Module.Dual K V) (v₂ : V) (α₂ : Module.Dual K V)
    (v₃ : V) (α₃ : Module.Dual K V) : Prop :=
  IsIncidentFlag v₁ α₁ ∧ IsIncidentFlag v₂ α₂ ∧ IsIncidentFlag v₃ α₃ ∧
    0 < fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃

/-- Logical characterization of `PaperLib.Projectivization.IsFockGoncharovPositiveTriple`. -/
@[grind =]
theorem isFockGoncharovPositiveTriple_iff {v₁ : V} {α₁ : Module.Dual K V} {v₂ : V}
    {α₂ : Module.Dual K V} {v₃ : V} {α₃ : Module.Dual K V} :
    IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃ ↔
      IsIncidentFlag v₁ α₁ ∧ IsIncidentFlag v₂ α₂ ∧ IsIncidentFlag v₃ α₃ ∧
        0 < fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ :=
  Iff.rfl

/-- The first flag of a Fock–Goncharov positive triple is incident. -/
theorem IsFockGoncharovPositiveTriple.isIncidentFlag_fst {v₁ v₂ v₃ : V}
    {α₁ α₂ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    IsIncidentFlag v₁ α₁ :=
  h.1

/-- The second flag of a Fock–Goncharov positive triple is incident. -/
theorem IsFockGoncharovPositiveTriple.isIncidentFlag_snd {v₁ v₂ v₃ : V}
    {α₁ α₂ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    IsIncidentFlag v₂ α₂ :=
  h.2.1

/-- The third flag of a Fock–Goncharov positive triple is incident. -/
theorem IsFockGoncharovPositiveTriple.isIncidentFlag_thd {v₁ v₂ v₃ : V}
    {α₁ α₂ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    IsIncidentFlag v₃ α₃ :=
  h.2.2.1

/-- A Fock–Goncharov positive triple has strictly positive triple ratio. -/
theorem IsFockGoncharovPositiveTriple.tripleRatio_pos {v₁ v₂ v₃ : V}
    {α₁ α₂ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    0 < fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ :=
  h.2.2.2

/-- Independent nonzero rescaling preserves `IsFockGoncharovPositiveTriple`. -/
theorem IsFockGoncharovPositiveTriple.smul {v₁ v₂ v₃ : V} {α₁ α₂ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃)
    {c₁ c₂ c₃ d₁ d₂ d₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) :
    IsFockGoncharovPositiveTriple (c₁ • v₁) (d₁ • α₁) (c₂ • v₂) (d₂ • α₂)
      (c₃ • v₃) (d₃ • α₃) :=
  ⟨h.1.smul hc₁ hd₁, h.2.1.smul hc₂ hd₂, h.2.2.1.smul hc₃ hd₃,
    by rw [fockGoncharovTripleRatio_smul hc₁ hc₂ hc₃ hd₁ hd₂ hd₃]; exact h.2.2.2⟩

/-- Contragredient $\mathrm{GL}(K, V)$ action preserves `IsFockGoncharovPositiveTriple`. -/
theorem IsFockGoncharovPositiveTriple.gl (g : LinearMap.GeneralLinearGroup K V)
    {v₁ v₂ v₃ : V} {α₁ α₂ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    IsFockGoncharovPositiveTriple (g.1 v₁) (α₁.comp g⁻¹.1) (g.1 v₂) (α₂.comp g⁻¹.1)
      (g.1 v₃) (α₃.comp g⁻¹.1) :=
  ⟨h.1.gl g, h.2.1.gl g, h.2.2.1.gl g,
    by rw [fockGoncharovTripleRatio_gl_invariant]; exact h.2.2.2⟩

/-- Cyclic permutation preserves `IsFockGoncharovPositiveTriple`. -/
theorem IsFockGoncharovPositiveTriple.cycle {v₁ v₂ v₃ : V} {α₁ α₂ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃) :
    IsFockGoncharovPositiveTriple v₂ α₂ v₃ α₃ v₁ α₁ :=
  ⟨h.2.1, h.2.2.1, h.1, by rw [fockGoncharovTripleRatio_cycle]; exact h.2.2.2⟩

/-- A framed ideal quadrilateral $((v_1, \alpha_1), v_2, (v_3, \alpha_3), v_4)$ is **Fock–Goncharov
positive** relative to $\omega$ if $(v_1, \alpha_1)$ and $(v_3, \alpha_3)$ are incident projective
flags with $\alpha_1(v_3) \ne 0$, $\alpha_3(v_1) \ne 0$, and both directed edge ratios across
$(v_1, v_3)$ are strictly positive. -/
def IsFockGoncharovPositiveQuad (ω : V [⋀^Fin 3]→ₗ[K] K) (v₁ : V) (α₁ : Module.Dual K V)
    (v₂ : V) (v₃ : V) (α₃ : Module.Dual K V) (v₄ : V) : Prop :=
  IsIncidentFlag v₁ α₁ ∧ IsIncidentFlag v₃ α₃ ∧ α₁ v₃ ≠ 0 ∧ α₃ v₁ ≠ 0 ∧
    0 < fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ ∧
    0 < fockGoncharovEdgeRatio ω v₃ α₃ v₄ v₁ v₂

/-- Logical characterization of `PaperLib.Projectivization.IsFockGoncharovPositiveQuad`. -/
@[grind =]
theorem isFockGoncharovPositiveQuad_iff {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ : V}
    {α₁ : Module.Dual K V} {v₂ v₃ : V} {α₃ : Module.Dual K V} {v₄ : V} :
    IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄ ↔
      IsIncidentFlag v₁ α₁ ∧ IsIncidentFlag v₃ α₃ ∧ α₁ v₃ ≠ 0 ∧ α₃ v₁ ≠ 0 ∧
        0 < fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ ∧
        0 < fockGoncharovEdgeRatio ω v₃ α₃ v₄ v₁ v₂ :=
  Iff.rfl

/-- The first flanking flag of a Fock–Goncharov positive quadrilateral is incident. -/
theorem IsFockGoncharovPositiveQuad.isIncidentFlag_fst {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ v₂ v₃ v₄ : V}
    {α₁ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) :
    IsIncidentFlag v₁ α₁ :=
  h.1

/-- The opposite flanking flag of a Fock–Goncharov positive quadrilateral is incident. -/
theorem IsFockGoncharovPositiveQuad.isIncidentFlag_thd {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ v₂ v₃ v₄ : V}
    {α₁ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) :
    IsIncidentFlag v₃ α₃ :=
  h.2.1

/-- In a Fock–Goncharov positive quadrilateral, $\alpha_1(v_3) \ne 0$. -/
theorem IsFockGoncharovPositiveQuad.apply_ne_zero_left {ω : V [⋀^Fin 3]→ₗ[K] K}
    {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) : α₁ v₃ ≠ 0 :=
  h.2.2.1

/-- In a Fock–Goncharov positive quadrilateral, $\alpha_3(v_1) \ne 0$. -/
theorem IsFockGoncharovPositiveQuad.apply_ne_zero_right {ω : V [⋀^Fin 3]→ₗ[K] K}
    {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) : α₃ v₁ ≠ 0 :=
  h.2.2.2.1

/-- The forward directed edge ratio of a Fock–Goncharov positive quadrilateral is positive. -/
theorem IsFockGoncharovPositiveQuad.edgeRatio_pos_left {ω : V [⋀^Fin 3]→ₗ[K] K}
    {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) :
    0 < fockGoncharovEdgeRatio ω v₁ α₁ v₂ v₃ v₄ :=
  h.2.2.2.2.1

/-- The opposite directed edge ratio of a Fock–Goncharov positive quadrilateral is positive. -/
theorem IsFockGoncharovPositiveQuad.edgeRatio_pos_right {ω : V [⋀^Fin 3]→ₗ[K] K}
    {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) :
    0 < fockGoncharovEdgeRatio ω v₃ α₃ v₄ v₁ v₂ :=
  h.2.2.2.2.2

/-- Independent nonzero rescaling preserves `IsFockGoncharovPositiveQuad`. -/
theorem IsFockGoncharovPositiveQuad.smul {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ v₂ v₃ v₄ : V}
    {α₁ α₃ : Module.Dual K V} (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄)
    {c₀ c₁ d₁ c₂ c₃ d₃ c₄ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hd₃ : d₃ ≠ 0) (hc₄ : c₄ ≠ 0) :
    IsFockGoncharovPositiveQuad (c₀ • ω) (c₁ • v₁) (d₁ • α₁) (c₂ • v₂)
      (c₃ • v₃) (d₃ • α₃) (c₄ • v₄) := by
  refine ⟨h.1.smul hc₁ hd₁, h.2.1.smul hc₃ hd₃, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact mul_ne_zero hc₃ (mul_ne_zero hd₁ h.2.2.1)
  · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact mul_ne_zero hc₁ (mul_ne_zero hd₃ h.2.2.2.1)
  · rw [fockGoncharovEdgeRatio_smul hc₀ hc₁ hd₁ hc₂ hc₃ hc₄]; exact h.2.2.2.2.1
  · rw [fockGoncharovEdgeRatio_smul hc₀ hc₃ hd₃ hc₄ hc₁ hc₂]; exact h.2.2.2.2.2

/-- Contragredient $\mathrm{GL}(K, V)$ action preserves `IsFockGoncharovPositiveQuad` on any
$3$-dimensional vector space $V$ over $K$ (`Module.finrank K V = 3`). -/
theorem IsFockGoncharovPositiveQuad.gl [FiniteDimensional K V]
    (hdim : Module.finrank K V = 3) (g : LinearMap.GeneralLinearGroup K V)
    {ω : V [⋀^Fin 3]→ₗ[K] K} {v₁ v₂ v₃ v₄ : V} {α₁ α₃ : Module.Dual K V}
    (h : IsFockGoncharovPositiveQuad ω v₁ α₁ v₂ v₃ α₃ v₄) :
    IsFockGoncharovPositiveQuad ω (g.1 v₁) (α₁.comp g⁻¹.1) (g.1 v₂)
      (g.1 v₃) (α₃.comp g⁻¹.1) (g.1 v₄) := by
  have hinv : ∀ v : V, g⁻¹.1 (g.1 v) = v :=
    fun v ↦ LinearMap.congr_fun (congrArg Units.val (inv_mul_cancel g)) v
  refine ⟨h.1.gl g, h.2.1.gl g, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, hinv]; exact h.2.2.1
  · simp only [LinearMap.comp_apply, hinv]; exact h.2.2.2.1
  · rw [fockGoncharovEdgeRatio_gl_invariant hdim]; exact h.2.2.2.2.1
  · rw [fockGoncharovEdgeRatio_gl_invariant hdim]; exact h.2.2.2.2.2

end FockGoncharovPositivity

/-! ### 3. Fuchsian Veronese Conic Locus, Hitchin Evaluation, and Hilbert Metric Bridge -/

section VeroneseAndHilbertBridge

/-- Standard determinant volume $3$-form on `Fin 3 → ℝ`. -/
@[expose]
def stdDet3 : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ := Matrix.detRowAlternating

/-- `PaperLib.Projectivization.stdDet3` equals `Matrix.detRowAlternating`. -/
theorem stdDet3_eq_detRowAlternating :
    stdDet3 = (Matrix.detRowAlternating : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ) :=
  rfl

/-- Evaluating `PaperLib.Projectivization.stdDet3` on a triple of vectors computes the matrix
determinant of its rows. -/
theorem stdDet3_apply (v : Fin 3 → Fin 3 → ℝ) :
    stdDet3 v = (Matrix.of v).det :=
  rfl

/-- Supporting tangent covector $\alpha(t)(x_0, x_1, x_2) = t^2 x_0 - 2 t x_1 + x_2$ to the
Veronese conic at `AlgebraicGeometry.veroneseVec 2 t = (1, t, t^2)`. -/
@[expose]
def veroneseCovec (t : ℝ) : Module.Dual ℝ (Fin 3 → ℝ) where
  toFun x := t ^ 2 * x 0 - 2 * t * x 1 + x 2
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Pointwise evaluation formula for `PaperLib.Projectivization.veroneseCovec`. -/
theorem veroneseCovec_apply (t : ℝ) (x : Fin 3 → ℝ) :
    veroneseCovec t x = t ^ 2 * x 0 - 2 * t * x 1 + x 2 :=
  rfl

/-- Evaluating `veroneseCovec s` on `AlgebraicGeometry.veroneseVec 2 t` gives `(s - t) ^ 2`. -/
@[simp, grind =]
theorem veroneseCovec_apply_veroneseVec (s t : ℝ) :
    veroneseCovec s (AlgebraicGeometry.veroneseVec 2 t) = (s - t) ^ 2 := by
  simp only [veroneseCovec_apply, AlgebraicGeometry.veroneseVec_apply]
  norm_num; ring

/-- Every Veronese pair `(AlgebraicGeometry.veroneseVec 2 t, veroneseCovec t)` is an incident
projective flag. -/
theorem isIncidentFlag_veronese (t : ℝ) :
    IsIncidentFlag (AlgebraicGeometry.veroneseVec 2 t) (veroneseCovec t) :=
  ⟨fun h ↦ by have := congrFun h 0; simp at this,
   fun h ↦ by have := LinearMap.congr_fun h ![0, 0, 1]; simp [veroneseCovec_apply] at this,
   by simp⟩

private lemma stdDet3_veronese (t₁ t₂ t₃ : ℝ) :
    stdDet3 ![AlgebraicGeometry.veroneseVec 2 t₁, AlgebraicGeometry.veroneseVec 2 t₂,
        AlgebraicGeometry.veroneseVec 2 t₃] =
      (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) := by
  rw [stdDet3_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    AlgebraicGeometry.veroneseVec_apply]
  norm_num; ring

/-- **Fuchsian Veronese Triple-Ratio Identity**: on the Veronese conic locus, every triple of
distinct boundary flags has Fock–Goncharov triple ratio identically equal to $1$. -/
theorem fockGoncharovTripleRatio_veronese {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃)
    (h13 : t₁ ≠ t₃) :
    fockGoncharovTripleRatio (AlgebraicGeometry.veroneseVec 2 t₁) (veroneseCovec t₁)
      (AlgebraicGeometry.veroneseVec 2 t₂) (veroneseCovec t₂)
      (AlgebraicGeometry.veroneseVec 2 t₃) (veroneseCovec t₃) = 1 := by
  rw [fockGoncharovTripleRatio_def]
  repeat rw [veroneseCovec_apply_veroneseVec]
  have hd13 : (t₁ - t₃) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h13)
  have hd21 : (t₂ - t₁) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h12.symm)
  have hd32 : (t₃ - t₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h23.symm)
  rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd13 hd21) hd32)]; ring

/-- **Fuchsian Veronese Edge Cross-Ratio Identity**: for parameters $t_1, t_2, t_3, t_4 \in
\mathbb{R}$ with $t_1 \ne t_2$, $t_1 \ne t_3$, $t_1 \ne t_4$, $t_2 \ne t_3$, and $t_3 \ne t_4$,
both directed `fockGoncharovEdgeRatio` invariants across $(t_1, t_3)$ equal
$\frac{(t_2 - t_1)(t_4 - t_3)}{(t_4 - t_1)(t_3 - t_2)}$ ($Z^+ = Z^-$). -/
theorem fockGoncharovEdgeRatio_veronese_of_ne {t₁ t₂ t₃ t₄ : ℝ} (h12 : t₁ ≠ t₂)
    (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄) (h23 : t₂ ≠ t₃) (h34 : t₃ ≠ t₄) :
    let cr := ((t₂ - t₁) * (t₄ - t₃)) / ((t₄ - t₁) * (t₃ - t₂))
    fockGoncharovEdgeRatio stdDet3 (AlgebraicGeometry.veroneseVec 2 t₁) (veroneseCovec t₁)
        (AlgebraicGeometry.veroneseVec 2 t₂) (AlgebraicGeometry.veroneseVec 2 t₃)
        (AlgebraicGeometry.veroneseVec 2 t₄) = cr ∧
      fockGoncharovEdgeRatio stdDet3 (AlgebraicGeometry.veroneseVec 2 t₃) (veroneseCovec t₃)
        (AlgebraicGeometry.veroneseVec 2 t₄) (AlgebraicGeometry.veroneseVec 2 t₁)
        (AlgebraicGeometry.veroneseVec 2 t₂) = cr := by
  intro cr
  refine ⟨?_, ?_⟩
  · rw [fockGoncharovEdgeRatio_def, veroneseCovec_apply_veroneseVec,
      veroneseCovec_apply_veroneseVec, stdDet3_veronese, stdDet3_veronese]
    dsimp only [cr]
    field_simp [sub_ne_zero.mpr h14, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h12.symm,
      sub_ne_zero.mpr h23, sub_ne_zero.mpr h14.symm, sub_ne_zero.mpr h23.symm]
    ring
  · rw [fockGoncharovEdgeRatio_def, veroneseCovec_apply_veroneseVec,
      veroneseCovec_apply_veroneseVec, stdDet3_veronese, stdDet3_veronese]
    dsimp only [cr]
    field_simp [sub_ne_zero.mpr h23.symm, sub_ne_zero.mpr h13, sub_ne_zero.mpr h23,
      sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h14.symm, sub_ne_zero.mpr h34,
      sub_ne_zero.mpr h34.symm]
    ring

/-- **Fuchsian Veronese Edge Cross-Ratio Formula and Positivity**: for cyclic parameters
$t_1 < t_2 < t_3 < t_4$, `fockGoncharovEdgeRatio` evaluates to the positive $\mathbb{RP}^1$
cross-ratio $\frac{(t_2 - t_1)(t_4 - t_3)}{(t_4 - t_1)(t_3 - t_2)} > 0$, satisfies $Z^+ = Z^-$, and
defines a Fock–Goncharov positive quadrilateral. -/
theorem fockGoncharovEdgeRatio_veronese {t₁ t₂ t₃ t₄ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) :
    let cr := ((t₂ - t₁) * (t₄ - t₃)) / ((t₄ - t₁) * (t₃ - t₂))
    fockGoncharovEdgeRatio stdDet3 (AlgebraicGeometry.veroneseVec 2 t₁) (veroneseCovec t₁)
        (AlgebraicGeometry.veroneseVec 2 t₂) (AlgebraicGeometry.veroneseVec 2 t₃)
        (AlgebraicGeometry.veroneseVec 2 t₄) = cr ∧
      fockGoncharovEdgeRatio stdDet3 (AlgebraicGeometry.veroneseVec 2 t₃) (veroneseCovec t₃)
        (AlgebraicGeometry.veroneseVec 2 t₄) (AlgebraicGeometry.veroneseVec 2 t₁)
        (AlgebraicGeometry.veroneseVec 2 t₂) = cr ∧
      0 < cr ∧
      IsFockGoncharovPositiveQuad stdDet3 (AlgebraicGeometry.veroneseVec 2 t₁) (veroneseCovec t₁)
        (AlgebraicGeometry.veroneseVec 2 t₂) (AlgebraicGeometry.veroneseVec 2 t₃)
        (veroneseCovec t₃) (AlgebraicGeometry.veroneseVec 2 t₄) := by
  intro cr
  have hpos : 0 < cr :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have ⟨hz1, hz2⟩ := fockGoncharovEdgeRatio_veronese_of_ne h12.ne (h12.trans h23).ne
    ((h12.trans h23).trans h34).ne h23.ne h34.ne
  refine ⟨hz1, hz2, hpos, isIncidentFlag_veronese t₁, isIncidentFlag_veronese t₃, ?_, ?_,
    hz1 ▸ hpos, hz2 ▸ hpos⟩
  · rw [veroneseCovec_apply_veroneseVec]; exact pow_ne_zero 2 (by linarith)
  · rw [veroneseCovec_apply_veroneseVec]; exact pow_ne_zero 2 (by linarith)

/-- **Non-Fuchsian Hitchin Convex Evaluation**: three incident boundary flags along the walls of
the positive orthant cone $\mathbb{R}_{>0}^3$ form a Fock–Goncharov positive triple with triple
ratio $8 \ne 1$, showing non-Fuchsian bulging parameters exist in convex $\mathbb{RP}^2$ moduli. -/
theorem exists_positive_nonFuchsian_tripleRatio :
    ∃ (v₁ v₂ v₃ : Fin 3 → ℝ) (α₁ α₂ α₃ : Module.Dual ℝ (Fin 3 → ℝ)),
      IsFockGoncharovPositiveTriple v₁ α₁ v₂ α₂ v₃ α₃ ∧
      fockGoncharovTripleRatio v₁ α₁ v₂ α₂ v₃ α₃ = 8 := by
  let e₀ : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let e₁ : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let e₂ : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have htr : fockGoncharovTripleRatio ![0, 1, 2] e₀ ![2, 0, 1] e₁ ![1, 2, 0] e₂ = 8 := by
    rw [fockGoncharovTripleRatio_def]
    simp only [e₀, e₁, e₂, LinearMap.coe_proj, Function.eval]; norm_num
  refine ⟨![0, 1, 2], ![2, 0, 1], ![1, 2, 0], e₀, e₁, e₂, ⟨?_, ?_, ?_, htr ▸ by norm_num⟩, htr⟩
  · exact ⟨fun h ↦ one_ne_zero (congrFun h 1),
      fun h ↦ one_ne_zero (DFunLike.congr_fun h ![1, 0, 0]), rfl⟩
  · exact ⟨fun h ↦ one_ne_zero (congrFun h 2),
      fun h ↦ one_ne_zero (DFunLike.congr_fun h ![0, 1, 0]), rfl⟩
  · exact ⟨fun h ↦ one_ne_zero (congrFun h 0),
      fun h ↦ one_ne_zero (DFunLike.congr_fun h ![0, 0, 1]), rfl⟩

/-- **Exact Flag Cross-Ratio Formula for `PaperLib.Metric.hilbertDomainDist`**: let
$D \subseteq W$ be a
bounded open convex domain in a real normed space, let $x \ne y$ in $D$ have collinear boundary
endpoints $a, b \in \mathrm{frontier}\,D$ with $x \in \mathrm{openSegment}\,\mathbb{R}\,a\,y$ and
$y \in \mathrm{openSegment}\,\mathbb{R}\,x\,b$, and let $\alpha_a, \alpha_b \in
\mathrm{Module.Dual}\,\mathbb{R}\,(W \times \mathbb{R})$ vanish at $(a, 1)$ and $(b, 1)$
respectively while not vanishing at $(x, 1)$ and $(y, 1)$. Then
`PaperLib.Metric.hilbertDomainDist D x y =`
`Real.log ((αa (y, 1) * αb (x, 1)) / (αa (x, 1) * αb (y, 1)))`.
-/
theorem hilbertDomainDist_eq_log_flagCrossRatio {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : Set W} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y a b : W} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (ha : a ∈ frontier D) (hb : b ∈ frontier D)
    (hax : x ∈ openSegment ℝ a y) (hyb : y ∈ openSegment ℝ x b)
    {αa αb : Module.Dual ℝ (W × ℝ)} (hαa0 : αa (a, 1) = 0) (hαb0 : αb (b, 1) = 0)
    (hαax : αa (x, 1) ≠ 0) (hαby : αb (y, 1) ≠ 0) :
    (αa (y, 1) * αb (x, 1)) / (αa (x, 1) * αb (y, 1)) =
        (‖y - a‖ * ‖x - b‖) / (‖x - a‖ * ‖y - b‖) ∧
      hilbertDomainDist D x y =
        Real.log ((αa (y, 1) * αb (x, 1)) / (αa (x, 1) * αb (y, 1))) := by
  have ⟨u, s, _, hs0, hus, hxs⟩ := hax
  have ⟨p, t, hp0, _, hpt, hyt⟩ := hyb
  have hxa_eq : x - a = s • (y - a) := by
    calc x - a = (u • a + s • y) - (u + s) • a := by rw [hxs, hus, one_smul]
      _ = s • (y - a) := by rw [add_smul, smul_sub]; abel
  have hyb_eq : y - b = p • (x - b) := by
    calc y - b = (p • x + t • b) - (p + t) • b := by rw [hyt, hpt, one_smul]
      _ = p • (x - b) := by rw [add_smul, smul_sub]; abel
  have hya_ne : y - a ≠ 0 := fun h0 ↦ ha.2 (sub_eq_zero.mp h0 ▸ hD_open.interior_eq.symm ▸ hy)
  have hxb_ne : x - b ≠ 0 := fun h0 ↦ hb.2 (sub_eq_zero.mp h0 ▸ hD_open.interior_eq.symm ▸ hx)
  have hnorm_xa : ‖x - a‖ = s * ‖y - a‖ := by rw [hxa_eq, norm_smul, Real.norm_of_nonneg hs0.le]
  have hnorm_yb : ‖y - b‖ = p * ‖x - b‖ := by rw [hyb_eq, norm_smul, Real.norm_of_nonneg hp0.le]
  have hx_prod : (x, (1 : ℝ)) = u • (a, (1 : ℝ)) + s • (y, (1 : ℝ)) := by ext <;> simp [← hxs, hus]
  have hy_prod : (y, (1 : ℝ)) = p • (x, (1 : ℝ)) + t • (b, (1 : ℝ)) := by ext <;> simp [← hyt, hpt]
  have hαa_rel : αa (x, 1) = s * αa (y, 1) := by
    rw [hx_prod, map_add, map_smul, map_smul, hαa0, smul_zero, zero_add, smul_eq_mul]
  have hαb_rel : αb (y, 1) = p * αb (x, 1) := by
    rw [hy_prod, map_add, map_smul, map_smul, hαb0, smul_zero, add_zero, smul_eq_mul]
  have hαay : αa (y, 1) ≠ 0 := fun h0 ↦ hαax (by rw [hαa_rel, h0, mul_zero])
  have hαbx : αb (x, 1) ≠ 0 := fun h0 ↦ hαby (by rw [hαb_rel, h0, mul_zero])
  have hcr : (αa (y, 1) * αb (x, 1)) / (αa (x, 1) * αb (y, 1)) =
      (‖y - a‖ * ‖x - b‖) / (‖x - a‖ * ‖y - b‖) := by
    rw [hαa_rel, hαb_rel, hnorm_xa, hnorm_yb]
    field_simp [hs0.ne', hp0.ne', hαay, hαbx, norm_ne_zero_iff.mpr hya_ne,
      norm_ne_zero_iff.mpr hxb_ne]
  exact ⟨hcr, (hilbertDomainDist_eq_log_crossRatio hD_open hD_conv hD_bdd hx hy hxy
    ha hb hax hyb).trans (congrArg Real.log hcr.symm)⟩

/-- **Hilbert Distance as Sum of Logarithmic Fock–Goncharov Edge Coordinates**: when the flanking
flags $((a, 1), \alpha_a)$ and $((b, 1), \alpha_b)$ of an ideal quadrilateral
$((a, 1), v_2, (b, 1), v_4)$ in $W \times \mathbb{R}$ project $v_2, v_4$ onto $(y, 1), (x, 1)$
along $\ker \alpha_a \cap \ker \alpha_b$ with positive edge ratios $Z^+, Z^- > 0$,
`PaperLib.Metric.hilbertDomainDist D x y = Real.log Z^+ + Real.log Z^-`. -/
theorem hilbertDomainDist_eq_add_log_fockGoncharovEdgeRatio {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : Set W} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y a b : W} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (ha : a ∈ frontier D) (hb : b ∈ frontier D)
    (hax : x ∈ openSegment ℝ a y) (hyb : y ∈ openSegment ℝ x b)
    (ω : (W × ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ) {v₂ v₄ : W × ℝ}
    {αa αb : Module.Dual ℝ (W × ℝ)} (hαa0 : αa (a, 1) = 0) (hαb0 : αb (b, 1) = 0)
    (hαax : αa (x, 1) ≠ 0) (hαby : αb (y, 1) ≠ 0)
    (hproj_a2 : αa v₂ = αa (y, 1)) (hproj_b2 : αb v₂ = αb (y, 1))
    (hproj_a4 : αa v₄ = αa (x, 1)) (hproj_b4 : αb v₄ = αb (x, 1))
    (hω₁ : ω ![(a, (1 : ℝ)), v₂, (b, (1 : ℝ))] ≠ 0)
    (hω₂ : ω ![(a, (1 : ℝ)), (b, (1 : ℝ)), v₄] ≠ 0)
    (hz1_pos : 0 < fockGoncharovEdgeRatio ω (a, 1) αa v₂ (b, 1) v₄)
    (hz2_pos : 0 < fockGoncharovEdgeRatio ω (b, 1) αb v₄ (a, 1) v₂) :
    hilbertDomainDist D x y =
      Real.log (fockGoncharovEdgeRatio ω (a, 1) αa v₂ (b, 1) v₄) +
        Real.log (fockGoncharovEdgeRatio ω (b, 1) αb v₄ (a, 1) v₂) := by
  have hlog := (hilbertDomainDist_eq_log_flagCrossRatio hD_open hD_conv hD_bdd hx hy hxy ha hb
    hax hyb hαa0 hαb0 hαax hαby).2
  have hmul := fockGoncharovEdgeRatio_mul_opposite ω (α₁ := αa) (α₃ := αb) hω₁ hω₂
  rw [hproj_a2, hproj_a4, hproj_b2, hproj_b4] at hmul
  rw [hlog, ← hmul, Real.log_mul hz1_pos.ne' hz2_pos.ne']

-- Sanity example on the Beltrami–Klein disc: Pythagorean boundary vertices give `Z⁺ = Z⁻ = 2`
-- and Hilbert distance `Real.log 4`, while a collinear vertex degenerates to `0`.
example :
    let v₁ : Fin 3 → ℝ := ![-1, 0, 1]
    let v₂ : Fin 3 → ℝ := ![3 / 5, -4 / 5, 1]
    let v₃ : Fin 3 → ℝ := ![1, 0, 1]
    let v₄ : Fin 3 → ℝ := ![0, 1, 1]
    let α₁ : Module.Dual ℝ (Fin 3 → ℝ) :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    let α₃ : Module.Dual ℝ (Fin 3 → ℝ) :=
      -LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    fockGoncharovEdgeRatio stdDet3 v₁ α₁ v₂ v₃ v₄ = 2 ∧
      fockGoncharovEdgeRatio stdDet3 v₃ α₃ v₄ v₁ v₂ = 2 ∧
      hilbertDomainDist (Set.Ioo (-1 : ℝ) 1) 0 (3 / 5) = Real.log 4 ∧
      fockGoncharovEdgeRatio stdDet3 v₁ α₁ v₂ v₃ ![0, 0, 1] = 0 := by
  intro v₁ v₂ v₃ v₄ α₁ α₃
  have hdet1 : stdDet3 ![v₁, v₃, v₄] = 2 := by
    rw [stdDet3_apply, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      v₁, v₃, v₄]
    norm_num
  have hdet2 : stdDet3 ![v₁, v₃, v₂] = -8 / 5 := by
    rw [stdDet3_apply, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      v₁, v₃, v₂]
    norm_num
  have hdet3 : stdDet3 ![v₃, v₁, v₂] = 8 / 5 := by
    rw [stdDet3_apply, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      v₃, v₁, v₂]
    norm_num
  have hdet4 : stdDet3 ![v₃, v₁, v₄] = -2 := by
    rw [stdDet3_apply, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      v₃, v₁, v₄]
    norm_num
  have hdet_col : stdDet3 ![v₁, v₃, ![0, 0, 1]] = 0 := by
    rw [stdDet3_apply, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      v₁, v₃]
    norm_num
  have hz1 : fockGoncharovEdgeRatio stdDet3 v₁ α₁ v₂ v₃ v₄ = 2 := by
    rw [fockGoncharovEdgeRatio_def, hdet1, hdet2]
    simp only [α₁, v₂, v₄, LinearMap.add_apply, LinearMap.coe_proj, Function.eval]; norm_num
  have hz2 : fockGoncharovEdgeRatio stdDet3 v₃ α₃ v₄ v₁ v₂ = 2 := by
    rw [fockGoncharovEdgeRatio_def, hdet3, hdet4]
    simp only [α₃, v₂, v₄, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_proj,
      Function.eval]; norm_num
  have hz_deg : fockGoncharovEdgeRatio stdDet3 v₁ α₁ v₂ v₃ ![0, 0, 1] = 0 :=
    fockGoncharovEdgeRatio_eq_zero_of_map_eq_zero stdDet3 hdet_col
  have hhilb : hilbertDomainDist (Set.Ioo (-1 : ℝ) 1) 0 (3 / 5) = Real.log 4 := by
    have hfr_l : (-1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
      rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; simp
    have hfr_r : (1 : ℝ) ∈ frontier (Set.Ioo (-1 : ℝ) 1) := by
      rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; simp
    have hseg1 : (0 : ℝ) ∈ openSegment ℝ (-1 : ℝ) (3 / 5) :=
      ⟨3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hseg2 : (3 / 5 : ℝ) ∈ openSegment ℝ (0 : ℝ) 1 :=
      ⟨2 / 5, 3 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [hilbertDomainDist_eq_log_crossRatio isOpen_Ioo (convex_Ioo (-1) 1)
      (isBounded_Ioo (-1) 1) (by norm_num) (by norm_num) (by norm_num)
      hfr_l hfr_r hseg1 hseg2]
    congr 1; simp only [Real.norm_eq_abs]; norm_num
  exact ⟨hz1, hz2, hhilb, hz_deg⟩

end VeroneseAndHilbertBridge

end Projectivization

namespace Metric

/-- Every nonempty bounded open convex cross-section `D` in a finite-dimensional real normed space
`V` carries a complete geodesic Hilbert metric space structure
(`PaperLib.Metric.HilbertDomain D`). -/
theorem hilbertDomain_complete_and_geodesic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : Set V) (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) :
    let _ : Fact D.Nonempty := ⟨hD_ne⟩
    let _ : Fact (IsOpen D) := ⟨hD_open⟩
    let _ : Fact (Bornology.IsBounded D) := ⟨hD_bdd⟩
    let _ : Fact (Convex ℝ D) := ⟨hD_conv⟩
    CompleteSpace (HilbertDomain D) ∧ IsGeodesicSpace (HilbertDomain D) := by
  let _ : Fact D.Nonempty := ⟨hD_ne⟩
  let _ : Fact (IsOpen D) := ⟨hD_open⟩
  let _ : Fact (Bornology.IsBounded D) := ⟨hD_bdd⟩
  let _ : Fact (Convex ℝ D) := ⟨hD_conv⟩
  exact ⟨inferInstance, inferInstance⟩

end Metric

end PaperLib

end
