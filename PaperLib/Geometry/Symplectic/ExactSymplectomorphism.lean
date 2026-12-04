/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Symplectic.Flux
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd

import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Symplectic.Lagrangian.Graph

/-!
# Exact Symplectomorphisms, Liouville Defect Classes, Exact Lagrangian Graphs, and Flux Duality

For smooth manifolds $M_1, M_2$ carrying smooth one-forms $\theta_i \in \Omega^1(M_i)$ and exact
two-forms $\sigma_i = -d\theta_i$, this module develops:

1. **Liouville defect calculus**: defect one-form $\psi^* \theta_2 - \theta_1$, defect class
   $\Delta_{\theta_1, \theta_2}(\psi) \in H^1_{\mathrm{dR}}(M_1)$ when $\psi^* \sigma_2 = \sigma_1$,
   exact symplectic maps, and exact symplectomorphisms.
2. **Cocycle, gauge, and subgroup laws**: crossed-homomorphism cocycle and inversion, gauge
   invariance under $\theta_i + df_i$, cohomological exactness criterion, and subgroup structure.
3. **Graphs, flux duality, and cylinder shifts**: exact Lagrangian graph theorem for
   $\Theta = \mathrm{pr}_1^* \theta_1 - \mathrm{pr}_2^* \theta_2$, flux–defect duality
   $\mathrm{Flux}_{-d\theta}(\Phi) = -\Delta_{\theta, \theta}(\Phi_1)$, and non-exact momentum
   shifts $\psi_c(q, p) = (q, p + c)$ on $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$ ($c \neq 0$).

## Main declarations

- `PaperLib.Symplectic.liouvilleDefectForm`, `PaperLib.Symplectic.liouvilleDefectClass`,
  `PaperLib.Symplectic.IsExactSymplecticMapWith`, `PaperLib.Symplectic.IsExactSymplecticMap`,
  `PaperLib.Symplectic.IsExactSymplectomorphismWith`,
  `PaperLib.Symplectic.IsExactSymplectomorphism`,
  `PaperLib.Symplectic.exactSymplectomorphismSubgroup`.
- `PaperLib.Symplectic.twistedPrimitive`, `PaperLib.Symplectic.Diffeotopy.flux_neg_mextDerivₗ`,
  `PaperLib.Symplectic.isExactSymplectomorphismWith_iff_isExactLagrangianMap_graph`,
  `PaperLib.Symplectic.cylinderLiouvilleForm`, `PaperLib.Symplectic.cylinderMomentumShift`,
  `PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff`.
-/

public section

noncomputable section

open Manifold Module Set TauCeti
open scoped ContDiff Manifold

namespace PaperLib.Symplectic

section DefectAndExactMaps

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- The **Liouville defect one-form** $\delta_{\theta_1, \theta_2}(\psi) = \psi^* \theta_2 -
\theta_1 \in \Omega^1(M_1)$ of a smooth map $\psi \colon M_1 \to M_2$ relative to smooth one-forms
$\theta_1 \in \Omega^1(M_1)$ and $\theta_2 \in \Omega^1(M_2)$. -/
@[expose] def liouvilleDefectForm (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) : SmoothForm I₁ M₁ ℝ 1 :=
  SmoothForm.mpullback ψ hψ θ₂ - θ₁

/-- Definitional formula for `PaperLib.Symplectic.liouvilleDefectForm`. -/
theorem liouvilleDefectForm_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    liouvilleDefectForm θ₁ θ₂ ψ hψ = SmoothForm.mpullback ψ hψ θ₂ - θ₁ := rfl

/-- Underlying rough one-form of `PaperLib.Symplectic.liouvilleDefectForm`. -/
@[simp] theorem coe_liouvilleDefectForm (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    (liouvilleDefectForm θ₁ θ₂ ψ hψ).1 = mpullback I₁ I₂ ψ θ₂.1 - θ₁.1 := by
  rw [liouvilleDefectForm_def, Submodule.coe_sub, SmoothForm.coe_mpullback]

/-- Pointwise evaluation of the Liouville defect one-form $\psi^* \theta_2 - \theta_1$. -/
theorem liouvilleDefectForm_apply (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) (x : M₁) (v : Fin 1 → TangentSpace I₁ x) :
    (liouvilleDefectForm θ₁ θ₂ ψ hψ).1 x v =
      θ₂.1 (ψ x) (fun i ↦ mfderiv I₁ I₂ ψ x (v i)) - θ₁.1 x v := by
  rw [coe_liouvilleDefectForm, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, mpullback_apply]

/-- Pulling back $-d\theta_2$ to $-d\theta_1$ is equivalent to $\psi^*(d\theta_2) = d\theta_1$. -/
theorem mpullback_neg_mextDerivₗ_eq_iff (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    {ψ : M₁ → M₂} (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁ ↔
      SmoothForm.mpullback ψ hψ (mextDerivₗ I₂ 1 θ₂) = mextDerivₗ I₁ 1 θ₁ := by
  rw [map_neg, neg_inj]

/-- Exterior derivative of the defect form: $d(\delta_{\theta_1, \theta_2}(\psi)) =
\psi^*(d\theta_2) - d\theta_1$. -/
theorem mextDerivₗ_liouvilleDefectForm (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    mextDerivₗ I₁ 1 (liouvilleDefectForm θ₁ θ₂ ψ hψ) =
      SmoothForm.mpullback ψ hψ (mextDerivₗ I₂ 1 θ₂) - mextDerivₗ I₁ 1 θ₁ := by
  rw [liouvilleDefectForm_def, map_sub, SmoothForm.mextDerivₗ_mpullback]

/-- When $\psi^*(-d\theta_2) = -d\theta_1$, $\delta_{\theta_1, \theta_2}(\psi)$ is closed. -/
theorem liouvilleDefectForm_mem_closedForms (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    liouvilleDefectForm θ₁ θ₂ ψ hψ ∈ closedForms I₁ M₁ 1 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, mextDerivₗ_liouvilleDefectForm,
    (mpullback_neg_mextDerivₗ_eq_iff θ₁ θ₂ hψ).mp hsymp, sub_self]

/-- The **Liouville defect cohomology class** $\Delta_{\theta_1, \theta_2}(\psi) =
[\psi^* \theta_2 - \theta_1] \in H^1_{\mathrm{dR}}(M_1)$ when $\psi^*(-d\theta_2) = -d\theta_1$. -/
@[expose] def liouvilleDefectClass (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    deRhamCohomology I₁ M₁ 1 :=
  deRhamCohomology.mk I₁ 1 ⟨_, liouvilleDefectForm_mem_closedForms θ₁ θ₂ ψ hψ hsymp⟩

/-- Definitional formula for `PaperLib.Symplectic.liouvilleDefectClass`. -/
theorem liouvilleDefectClass_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    liouvilleDefectClass θ₁ θ₂ ψ hψ hsymp =
      deRhamCohomology.mk I₁ 1 ⟨_, liouvilleDefectForm_mem_closedForms θ₁ θ₂ ψ hψ hsymp⟩ := rfl

variable (I₁ I₂) in
/-- A map $\psi \colon M_1 \to M_2$ is **exact symplectic with primitive** $g \colon M_1 \to
\mathbb{R}$ relative to $(\theta_1, \theta_2)$ when $\psi$ and $g$ are smooth and
$\psi^* \theta_2 - \theta_1 = dg$. -/
structure IsExactSymplecticMapWith (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (ψ : M₁ → M₂) (g : M₁ → ℝ) : Prop where
  /-- The map $\psi$ is smooth. -/
  contMDiff_map : ContMDiff I₁ I₂ ∞ ψ
  /-- The primitive $g$ is smooth. -/
  contMDiff_primitive : ContMDiff I₁ 𝓘(ℝ) ∞ g
  /-- The Liouville defect one-form equals $dg$. -/
  mpullback_sub_eq : mpullback I₁ I₂ ψ θ₂.1 - θ₁.1 = mextDeriv (RoughForm.ofFunction I₁ g)

/-- Characterization of `IsExactSymplecticMapWith` by smoothness and the defect equation. -/
@[grind =] theorem isExactSymplecticMapWith_iff {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    {ψ : M₁ → M₂} {g : M₁ → ℝ} :
    IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g ↔
      ContMDiff I₁ I₂ ∞ ψ ∧ ContMDiff I₁ 𝓘(ℝ) ∞ g ∧
        mpullback I₁ I₂ ψ θ₂.1 - θ₁.1 = mextDeriv (RoughForm.ofFunction I₁ g) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Bundled `SmoothForm` characterization of `IsExactSymplecticMapWith` via `liouvilleDefectForm`
and `SmoothForm.ofFunction`. -/
theorem isExactSymplecticMapWith_iff_liouvilleDefectForm {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ψ : M₁ → M₂} {g : M₁ → ℝ} :
    IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g ↔
      ∃ (hψ : ContMDiff I₁ I₂ ∞ ψ) (hg : ContMDiff I₁ 𝓘(ℝ) ∞ g),
        liouvilleDefectForm θ₁ θ₂ ψ hψ =
          mextDerivₗ I₁ 0 (SmoothForm.ofFunction (F := ℝ) (⟨g, hg⟩ : C^∞⟮I₁, M₁; ℝ⟯)) := by
  rw [isExactSymplecticMapWith_iff]
  refine ⟨fun ⟨hψ, hg, heq⟩ ↦ ⟨hψ, hg, Subtype.ext ?_⟩, fun ⟨hψ, hg, heq⟩ ↦ ⟨hψ, hg, ?_⟩⟩
  · let gm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g, hg⟩
    change (liouvilleDefectForm θ₁ θ₂ ψ hψ).1 = (mextDerivₗ I₁ 0 (SmoothForm.ofFunction gm)).1
    rw [coe_liouvilleDefectForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction]; exact heq
  · let gm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g, hg⟩
    have hv : (liouvilleDefectForm θ₁ θ₂ ψ hψ).1 =
        (mextDerivₗ I₁ 0 (SmoothForm.ofFunction gm)).1 := congrArg Subtype.val heq
    rwa [coe_liouvilleDefectForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction] at hv

variable (I₁ I₂) in
/-- A map $\psi \colon M_1 \to M_2$ is **exact symplectic** relative to $(\theta_1, \theta_2)$ if
$\psi^* \theta_2 - \theta_1 = dg$ for some smooth $g \colon M_1 \to \mathbb{R}$. -/
@[expose] def IsExactSymplecticMap (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) : Prop :=
  ∃ g : M₁ → ℝ, IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g

/-- Definitional formula for `PaperLib.Symplectic.IsExactSymplecticMap`. -/
theorem isExactSymplecticMap_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) :
    IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ ↔ ∃ g, IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g := Iff.rfl

/-- A smooth diffeomorphism $\psi$ is an **exact symplectomorphism with primitive** $g$ relative
to $(\theta_1, \theta_2)$ when $\psi$ is exact symplectic with primitive $g$. -/
@[expose] def IsExactSymplectomorphismWith (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (g : M₁ → ℝ) : Prop :=
  IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g

/-- Definitional formula for `PaperLib.Symplectic.IsExactSymplectomorphismWith`. -/
theorem isExactSymplectomorphismWith_def (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (g : M₁ → ℝ) :
    IsExactSymplectomorphismWith ψ θ₁ θ₂ g ↔ IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g := Iff.rfl

/-- Characterization of `IsExactSymplectomorphismWith` by primitive smoothness and
the Liouville defect equation. -/
theorem isExactSymplectomorphismWith_iff (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1} {g : M₁ → ℝ} :
    IsExactSymplectomorphismWith ψ θ₁ θ₂ g ↔ ContMDiff I₁ 𝓘(ℝ) ∞ g ∧
      mpullback I₁ I₂ ψ θ₂.1 - θ₁.1 = mextDeriv (RoughForm.ofFunction I₁ g) := by
  rw [isExactSymplectomorphismWith_def, isExactSymplecticMapWith_iff,
    and_iff_right ψ.contMDiff]

/-- A smooth diffeomorphism $\psi$ is an **exact symplectomorphism** relative to
$(\theta_1, \theta_2)$ if $\psi^* \theta_2 - \theta_1 = dg$ for some smooth $g$. -/
@[expose] def IsExactSymplectomorphism (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) : Prop :=
  ∃ g : M₁ → ℝ, IsExactSymplectomorphismWith ψ θ₁ θ₂ g

/-- Definitional formula for `PaperLib.Symplectic.IsExactSymplectomorphism`. -/
theorem isExactSymplectomorphism_def (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    IsExactSymplectomorphism ψ θ₁ θ₂ ↔ ∃ g, IsExactSymplectomorphismWith ψ θ₁ θ₂ g := Iff.rfl

/-- A diffeomorphism is an exact symplectomorphism iff its underlying map is exact symplectic. -/
@[simp, grind =] theorem isExactSymplectomorphism_iff_isExactSymplecticMap
    (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    IsExactSymplectomorphism ψ θ₁ θ₂ ↔ IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ := Iff.rfl

/-- The Liouville defect one-form of the identity map vanishes. -/
@[simp] theorem liouvilleDefectForm_id (θ₁ : SmoothForm I₁ M₁ ℝ 1) :
    liouvilleDefectForm θ₁ θ₁ (id : M₁ → M₁) contMDiff_id = 0 := by
  rw [liouvilleDefectForm_def, SmoothForm.mpullback_id, LinearMap.id_apply, sub_self]

/-- The Liouville defect cohomology class of the identity map vanishes. -/
@[simp] theorem liouvilleDefectClass_id (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (hsymp : SmoothForm.mpullback (id : M₁ → M₁) contMDiff_id (-mextDerivₗ I₁ 1 θ₁) =
      -mextDerivₗ I₁ 1 θ₁ := by simp) :
    liouvilleDefectClass θ₁ θ₁ (id : M₁ → M₁) contMDiff_id hsymp = 0 := by
  rw [liouvilleDefectClass_def, deRhamCohomology.mk_eq_zero_iff]
  simp only [liouvilleDefectForm_id, zero_mem]

/-- The bundled exterior derivative of an exact form vanishes ($d^2 = 0$). -/
@[simp] theorem mextDerivₗ_mextDerivₗ (k : ℕ) (f : SmoothForm I₁ M₁ ℝ k) :
    mextDerivₗ I₁ (k + 1) (mextDerivₗ I₁ k f) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I₁ k) f

/-- Shifting a one-form $\theta$ by an exact one-form $df$ leaves $-d\theta$ unchanged. -/
theorem neg_mextDerivₗ_add_mextDerivₗ (θ : SmoothForm I₁ M₁ ℝ 1) (f : SmoothForm I₁ M₁ ℝ 0) :
    -mextDerivₗ I₁ 1 (θ + mextDerivₗ I₁ 0 f) = -mextDerivₗ I₁ 1 θ := by
  simp only [map_add, mextDerivₗ_mextDerivₗ, add_zero]

/-- **Gauge transformation of the Liouville defect one-form**: replacing $\theta_i$ by
$\theta_i + df_i$ adds $d(\psi^* f_2 - f_1)$ to $\delta_{\theta_1, \theta_2}(\psi)$. -/
theorem liouvilleDefectForm_add_mextDerivₗ (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (f₁ : SmoothForm I₁ M₁ ℝ 0) (f₂ : SmoothForm I₂ M₂ ℝ 0)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    liouvilleDefectForm (θ₁ + mextDerivₗ I₁ 0 f₁) (θ₂ + mextDerivₗ I₂ 0 f₂) ψ hψ =
      liouvilleDefectForm θ₁ θ₂ ψ hψ +
        mextDerivₗ I₁ 0 (SmoothForm.mpullback ψ hψ f₂ - f₁) := by
  rw [liouvilleDefectForm_def, liouvilleDefectForm_def, map_add, map_sub,
    SmoothForm.mextDerivₗ_mpullback]
  abel

/-- For smooth functions $f_1 \colon M_1 \to \mathbb{R}$ and $f_2 \colon M_2 \to \mathbb{R}$,
replacing $\theta_i$ by $\theta_i + df_i$ adds $d(f_2 \circ \psi - f_1)$ to the Liouville defect
one-form. -/
theorem liouvilleDefectForm_add_mextDerivₗ_ofFunction (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (f₁ : C^∞⟮I₁, M₁; ℝ⟯) (f₂ : C^∞⟮I₂, M₂; ℝ⟯) (ψ : M₁ → M₂)
    (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    liouvilleDefectForm (θ₁ + mextDerivₗ I₁ 0 (SmoothForm.ofFunction f₁))
        (θ₂ + mextDerivₗ I₂ 0 (SmoothForm.ofFunction f₂)) ψ hψ =
      liouvilleDefectForm θ₁ θ₂ ψ hψ +
        mextDerivₗ I₁ 0 (SmoothForm.ofFunction (f₂.comp ⟨ψ, hψ⟩ - f₁)) := by
  rw [liouvilleDefectForm_add_mextDerivₗ]
  refine congrArg (liouvilleDefectForm θ₁ θ₂ ψ hψ + mextDerivₗ I₁ 0 ·) (SmoothBundleForm.ext
    fun x v ↦ ?_)
  rw [Submodule.coe_sub, SmoothForm.coe_mpullback, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction, mpullback_ofFunction]
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, RoughForm.ofFunction_apply,
    Function.comp_apply, ContMDiffMap.coe_sub]
  rfl

/-- **Gauge invariance of the Liouville defect class**:
$\Delta_{\theta_1 + df_1, \theta_2 + df_2}(\psi) = \Delta_{\theta_1, \theta_2}(\psi)$. -/
theorem liouvilleDefectClass_add_mextDerivₗ (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (f₁ : SmoothForm I₁ M₁ ℝ 0) (f₂ : SmoothForm I₂ M₂ ℝ 0)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    liouvilleDefectClass (θ₁ + mextDerivₗ I₁ 0 f₁) (θ₂ + mextDerivₗ I₂ 0 f₂) ψ hψ
        (by rwa [neg_mextDerivₗ_add_mextDerivₗ, neg_mextDerivₗ_add_mextDerivₗ]) =
      liouvilleDefectClass θ₁ θ₂ ψ hψ hsymp := by
  rw [liouvilleDefectClass_def, liouvilleDefectClass_def, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  change liouvilleDefectForm (θ₁ + mextDerivₗ I₁ 0 f₁) (θ₂ + mextDerivₗ I₂ 0 f₂) ψ hψ -
      liouvilleDefectForm θ₁ θ₂ ψ hψ ∈ exactForms I₁ M₁ 1
  rw [liouvilleDefectForm_add_mextDerivₗ, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ _

private theorem ofFunction_add_eq (a b : C^∞⟮I₁, M₁; ℝ⟯) :
    SmoothForm.ofFunction (a + b) = SmoothForm.ofFunction a + SmoothForm.ofFunction b := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  rw [Submodule.coe_add, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, RoughForm.ofFunction_apply,
    ContMDiffMap.coe_add]

/-- **Gauge covariance of exact symplectic primitives**: under $\theta_i' = \theta_i + df_i$,
$\psi$ is exact symplectic with primitive $g + f_2 \circ \psi - f_1$ for $(\theta_1', \theta_2')$
if and only if $\psi$ is exact symplectic with primitive $g$ for $(\theta_1, \theta_2)$. -/
theorem isExactSymplecticMapWith_add_mextDerivₗ_iff (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (f₁ : C^∞⟮I₁, M₁; ℝ⟯) (f₂ : C^∞⟮I₂, M₂; ℝ⟯)
    {ψ : M₁ → M₂} {g : M₁ → ℝ} :
    IsExactSymplecticMapWith I₁ I₂
        (θ₁ + mextDerivₗ I₁ 0 (SmoothForm.ofFunction f₁))
        (θ₂ + mextDerivₗ I₂ 0 (SmoothForm.ofFunction f₂))
        ψ (g + f₂ ∘ ψ - f₁) ↔
      IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g := by
  rw [isExactSymplecticMapWith_iff_liouvilleDefectForm,
    isExactSymplecticMapWith_iff_liouvilleDefectForm]
  refine ⟨fun ⟨hψ, hgs, heq⟩ ↦ ?_, fun ⟨hψ, hg, heq⟩ ↦ ?_⟩
  · let s : C^∞⟮I₁, M₁; ℝ⟯ := f₂.comp ⟨ψ, hψ⟩ - f₁
    have hsub : g + f₂ ∘ ψ - (f₁ : M₁ → ℝ) - (s : M₁ → ℝ) = g := funext fun x ↦ by
      change g x + f₂ (ψ x) - f₁ x - (f₂ (ψ x) - f₁ x) = g x
      ring
    have hg : ContMDiff I₁ 𝓘(ℝ) ∞ g := hsub ▸ hgs.sub s.contMDiff
    let gm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g, hg⟩
    let gsm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g + f₂ ∘ ψ - f₁, hgs⟩
    have hgsm : gsm = gm + s := ContMDiffMap.ext fun x ↦ by
      change g x + f₂ (ψ x) - f₁ x = g x + (f₂ (ψ x) - f₁ x)
      ring
    refine ⟨hψ, hg, add_right_cancel ((liouvilleDefectForm_add_mextDerivₗ_ofFunction ..).symm.trans
      (heq.trans ?_))⟩
    change mextDerivₗ I₁ 0 (SmoothForm.ofFunction gsm) =
      mextDerivₗ I₁ 0 (SmoothForm.ofFunction gm) + mextDerivₗ I₁ 0 (SmoothForm.ofFunction s)
    rw [hgsm, ofFunction_add_eq, map_add]
  · let s : C^∞⟮I₁, M₁; ℝ⟯ := f₂.comp ⟨ψ, hψ⟩ - f₁
    have hadd : g + (s : M₁ → ℝ) = g + f₂ ∘ ψ - (f₁ : M₁ → ℝ) := funext fun x ↦ by
      change g x + (f₂ (ψ x) - f₁ x) = g x + f₂ (ψ x) - f₁ x
      ring
    have hgs : ContMDiff I₁ 𝓘(ℝ) ∞ (g + f₂ ∘ ψ - (f₁ : M₁ → ℝ)) := hadd ▸ hg.add s.contMDiff
    let gm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g, hg⟩
    let gsm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g + f₂ ∘ ψ - f₁, hgs⟩
    have hgsm : gsm = gm + s := ContMDiffMap.ext fun x ↦ by
      change g x + f₂ (ψ x) - f₁ x = g x + (f₂ (ψ x) - f₁ x)
      ring
    have heq' : liouvilleDefectForm θ₁ θ₂ ψ hψ = mextDerivₗ I₁ 0 (SmoothForm.ofFunction gm) := heq
    refine ⟨hψ, hgs, ?_⟩
    change _ = mextDerivₗ I₁ 0 (SmoothForm.ofFunction gsm)
    rw [liouvilleDefectForm_add_mextDerivₗ_ofFunction, heq', hgsm, ofFunction_add_eq, map_add]

/-- Exactness relative to $(\theta_1 + df_1, \theta_2 + df_2)$ is equivalent to exactness relative
to $(\theta_1, \theta_2)$. -/
theorem isExactSymplecticMap_add_mextDerivₗ_iff (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (f₁ : C^∞⟮I₁, M₁; ℝ⟯) (f₂ : C^∞⟮I₂, M₂; ℝ⟯) {ψ : M₁ → M₂} :
    IsExactSymplecticMap I₁ I₂ (θ₁ + mextDerivₗ I₁ 0 (SmoothForm.ofFunction f₁))
        (θ₂ + mextDerivₗ I₂ 0 (SmoothForm.ofFunction f₂)) ψ ↔
      IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ := by
  refine ⟨fun ⟨g', hg'⟩ ↦ ⟨g' - (f₂ ∘ ψ - f₁),
    (isExactSymplecticMapWith_add_mextDerivₗ_iff θ₁ θ₂ f₁ f₂).mp ?_⟩, fun ⟨g, hg⟩ ↦
    ⟨g + f₂ ∘ ψ - f₁, (isExactSymplecticMapWith_add_mextDerivₗ_iff θ₁ θ₂ f₁ f₂).mpr hg⟩⟩
  rwa [show g' - (f₂ ∘ ψ - (f₁ : M₁ → ℝ)) + f₂ ∘ ψ - (f₁ : M₁ → ℝ) = g' by abel]

/-- An exact symplectic map automatically preserves the associated exact two-forms
$\psi^*(-d\theta_2) = -d\theta_1$. -/
theorem IsExactSymplecticMapWith.mpullback_neg_mextDerivₗ_eq {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ψ : M₁ → M₂} {g : M₁ → ℝ}
    (h : IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g) :
    SmoothForm.mpullback ψ h.contMDiff_map (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁ := by
  rw [mpullback_neg_mextDerivₗ_eq_iff, ← sub_eq_zero, ← mextDerivₗ_liouvilleDefectForm]
  obtain ⟨hψ, hg, heq⟩ := isExactSymplecticMapWith_iff_liouvilleDefectForm.mp h
  have hcongr : liouvilleDefectForm θ₁ θ₂ ψ h.contMDiff_map = liouvilleDefectForm θ₁ θ₂ ψ hψ := rfl
  rw [hcongr, heq]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I₁ 0) _

/-- **Cohomological exactness criterion**: $\psi$ is exact symplectic relative to
$(\theta_1, \theta_2)$ iff $\psi^*(-d\theta_2) = -d\theta_1$ and
$\Delta_{\theta_1, \theta_2}(\psi) = 0 \in H^1_{\mathrm{dR}}(M_1)$. -/
theorem isExactSymplecticMap_iff_liouvilleDefectClass_eq_zero {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ψ : M₁ → M₂} (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ ↔
      ∃ hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁,
        liouvilleDefectClass θ₁ θ₂ ψ hψ hsymp = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨hsymp, h0⟩ ↦ ?_⟩
  · refine ⟨hg.mpullback_neg_mextDerivₗ_eq, ?_⟩
    rw [liouvilleDefectClass_def, deRhamCohomology.mk_eq_zero_iff]
    change liouvilleDefectForm θ₁ θ₂ ψ hψ ∈ exactForms I₁ M₁ 1
    rw [exactForms_succ, LinearMap.mem_range]
    let gm : C^∞⟮I₁, M₁; ℝ⟯ := ⟨g, hg.contMDiff_primitive⟩
    have hgm : (gm : M₁ → ℝ) = g := rfl
    refine ⟨SmoothForm.ofFunction gm, Subtype.ext ?_⟩
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction gm, hgm, coe_liouvilleDefectForm,
      hg.mpullback_sub_eq]
  · rw [liouvilleDefectClass_def, deRhamCohomology.mk_eq_zero_iff] at h0
    obtain ⟨g, hg, hdg⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I₁ h0
    change mextDeriv (RoughForm.ofFunction I₁ g) = (liouvilleDefectForm θ₁ θ₂ ψ hψ).1 at hdg
    exact ⟨g, hψ, hg, (coe_liouvilleDefectForm θ₁ θ₂ ψ hψ).symm.trans hdg.symm⟩

/-- For a diffeomorphism $\psi \colon M_1 \simeq_m M_2$, $\psi$ is an exact symplectomorphism
if and only if $\psi^*(-d\theta_2) = -d\theta_1$ and $\Delta_{\theta_1, \theta_2}(\psi) = 0$. -/
theorem isExactSymplectomorphism_iff_liouvilleDefectClass_eq_zero
    (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    IsExactSymplectomorphism ψ θ₁ θ₂ ↔
      ∃ hsymp, liouvilleDefectClass θ₁ θ₂ ψ ψ.contMDiff hsymp = 0 :=
  isExactSymplecticMap_iff_liouvilleDefectClass_eq_zero ψ.contMDiff

/-- When $H^1_{\mathrm{dR}}(M_1) = 0$, every smooth map with $\psi^*(-d\theta_2) = -d\theta_1$ is
exact symplectic. -/
theorem isExactSymplecticMap_of_subsingleton_deRhamCohomology
    [Subsingleton (deRhamCohomology I₁ M₁ 1)] {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ψ : M₁ → M₂} (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ :=
  (isExactSymplecticMap_iff_liouvilleDefectClass_eq_zero hψ).mpr ⟨hsymp, Subsingleton.elim _ 0⟩

/-- On a real normed space, every smooth map with $\psi^*(-d\theta_2) = -d\theta_1$ is exact
symplectic. -/
theorem isExactSymplecticMap_normedSpace {θ₁ : SmoothForm 𝓘(ℝ, E₁) E₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ψ : E₁ → M₂} (hψ : ContMDiff 𝓘(ℝ, E₁) I₂ ∞ ψ)
    (hsymp : SmoothForm.mpullback ψ hψ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ 𝓘(ℝ, E₁) 1 θ₁) :
    IsExactSymplecticMap 𝓘(ℝ, E₁) I₂ θ₁ θ₂ ψ :=
  have := subsingleton_deRhamCohomology_normedSpace E₁ 0
  isExactSymplecticMap_of_subsingleton_deRhamCohomology hψ hsymp

/-- The identity map is exact symplectic with primitive $0$. -/
theorem isExactSymplecticMapWith_id (θ₁ : SmoothForm I₁ M₁ ℝ 1) :
    IsExactSymplecticMapWith I₁ I₁ θ₁ θ₁ (id : M₁ → M₁) 0 :=
  ⟨contMDiff_id, contMDiff_const, by rw [mpullback_id, sub_self, mextDeriv_ofFunction_zero]⟩

/-- The inverse of an exact symplectomorphism $\psi$ with primitive $g$ is an exact
symplectomorphism with primitive $-g \circ \psi^{-1}$. -/
theorem IsExactSymplectomorphismWith.symm {ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂}
    {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1} {g : M₁ → ℝ}
    (h : IsExactSymplectomorphismWith ψ θ₁ θ₂ g) :
    IsExactSymplectomorphismWith ψ.symm θ₂ θ₁ (-g ∘ ψ.symm) := by
  refine ⟨ψ.symm.contMDiff, h.contMDiff_primitive.neg.comp ψ.symm.contMDiff, ?_⟩
  have hpull : mpullback I₂ I₁ ψ.symm (mpullback I₁ I₂ ψ θ₂.1 - θ₁.1) =
      θ₂.1 - mpullback I₂ I₁ ψ.symm θ₁.1 := by
    rw [mpullback_sub, mpullback_symm_mpullback (by simp) ψ]
  have hneg : (-g ∘ ψ.symm : M₂ → ℝ) = (-1 : ℝ) • (g ∘ ψ.symm) := by ext y; simp
  rw [hneg, RoughForm.ofFunction_smul, mextDeriv_smul, neg_one_smul,
    ← mpullback_mextDeriv_ofFunction (ψ.symm.mdifferentiable (by simp))
      (h.contMDiff_primitive.mdifferentiable (by simp)),
    ← h.mpullback_sub_eq, hpull, neg_sub]

end DefectAndExactMaps

section Composition

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]

/-- **Cocycle law for the Liouville defect one-form**:
$\delta_{\theta_1, \theta_3}(\psi_2 \circ \psi_1) =
\psi_1^*(\delta_{\theta_2, \theta_3}(\psi_2)) + \delta_{\theta_1, \theta_2}(\psi_1)$. -/
theorem liouvilleDefectForm_comp (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (ψ₁ : M₁ → M₂) (ψ₂ : M₂ → M₃)
    (hψ₁ : ContMDiff I₁ I₂ ∞ ψ₁) (hψ₂ : ContMDiff I₂ I₃ ∞ ψ₂) :
    liouvilleDefectForm θ₁ θ₃ (ψ₂ ∘ ψ₁) (hψ₂.comp hψ₁) =
      SmoothForm.mpullback ψ₁ hψ₁ (liouvilleDefectForm θ₂ θ₃ ψ₂ hψ₂) +
        liouvilleDefectForm θ₁ θ₂ ψ₁ hψ₁ := by
  rw [liouvilleDefectForm_def, liouvilleDefectForm_def, liouvilleDefectForm_def,
    ← SmoothForm.mpullback_mpullback ψ₁ ψ₂ hψ₁ hψ₂, map_sub]
  abel

/-- Smooth maps preserving exact two-forms compose to preserve exact two-forms. -/
theorem mpullback_comp_neg_mextDerivₗ {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    {θ₃ : SmoothForm I₃ M₃ ℝ 1} {ψ₁ : M₁ → M₂} {ψ₂ : M₂ → M₃} (hψ₁ : ContMDiff I₁ I₂ ∞ ψ₁)
    (hψ₂ : ContMDiff I₂ I₃ ∞ ψ₂)
    (h₁ : SmoothForm.mpullback ψ₁ hψ₁ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁)
    (h₂ : SmoothForm.mpullback ψ₂ hψ₂ (-mextDerivₗ I₃ 1 θ₃) = -mextDerivₗ I₂ 1 θ₂) :
    SmoothForm.mpullback (ψ₂ ∘ ψ₁) (hψ₂.comp hψ₁) (-mextDerivₗ I₃ 1 θ₃) = -mextDerivₗ I₁ 1 θ₁ := by
  rw [← SmoothForm.mpullback_mpullback ψ₁ ψ₂ hψ₁ hψ₂, h₂, h₁]

/-- **Crossed-homomorphism cocycle law for the Liouville defect class**:
$\Delta_{\theta_1, \theta_3}(\psi_2 \circ \psi_1) =
\psi_1^*(\Delta_{\theta_2, \theta_3}(\psi_2)) + \Delta_{\theta_1, \theta_2}(\psi_1)$. -/
theorem liouvilleDefectClass_comp (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (ψ₁ : M₁ → M₂) (ψ₂ : M₂ → M₃)
    (hψ₁ : ContMDiff I₁ I₂ ∞ ψ₁) (hψ₂ : ContMDiff I₂ I₃ ∞ ψ₂)
    (h₁ : SmoothForm.mpullback ψ₁ hψ₁ (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁)
    (h₂ : SmoothForm.mpullback ψ₂ hψ₂ (-mextDerivₗ I₃ 1 θ₃) = -mextDerivₗ I₂ 1 θ₂) :
    liouvilleDefectClass θ₁ θ₃ (ψ₂ ∘ ψ₁) (hψ₂.comp hψ₁)
        (mpullback_comp_neg_mextDerivₗ hψ₁ hψ₂ h₁ h₂) =
      deRhamCohomology.map ψ₁ hψ₁ 1 (liouvilleDefectClass θ₂ θ₃ ψ₂ hψ₂ h₂) +
        liouvilleDefectClass θ₁ θ₂ ψ₁ hψ₁ h₁ := by
  rw [liouvilleDefectClass_def, liouvilleDefectClass_def, liouvilleDefectClass_def,
    deRhamCohomology.map_mk, ← map_add]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_add, closedForms.coe_mpullback]
  exact liouvilleDefectForm_comp θ₁ θ₂ θ₃ ψ₁ ψ₂ hψ₁ hψ₂

/-- **Inversion law for the Liouville defect class of a diffeomorphism**:
$\Delta_{\theta_2, \theta_1}(\psi^{-1}) = -(\psi^{-1})^*(\Delta_{\theta_1, \theta_2}(\psi))$. -/
theorem liouvilleDefectClass_symm (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (hsymp : SmoothForm.mpullback ψ ψ.contMDiff (-mextDerivₗ I₂ 1 θ₂) = -mextDerivₗ I₁ 1 θ₁) :
    liouvilleDefectClass θ₂ θ₁ ψ.symm ψ.symm.contMDiff
        (SmoothForm.mpullback_symm_eq_of_mpullback_eq hsymp) =
      -deRhamCohomology.map ψ.symm ψ.symm.contMDiff 1
        (liouvilleDefectClass θ₁ θ₂ ψ ψ.contMDiff hsymp) := by
  have hcomp := liouvilleDefectClass_comp θ₂ θ₁ θ₂ ψ.symm ψ ψ.symm.contMDiff ψ.contMDiff
    (SmoothForm.mpullback_symm_eq_of_mpullback_eq hsymp) hsymp
  have hid : (ψ : M₁ → M₂) ∘ ψ.symm = id := funext ψ.apply_symm_apply
  have hform : liouvilleDefectForm θ₂ θ₂ (ψ ∘ ψ.symm) (ψ.contMDiff.comp ψ.symm.contMDiff) = 0 :=
    Subtype.ext (by rw [coe_liouvilleDefectForm, hid, mpullback_id, sub_self, Submodule.coe_zero])
  have hlhs : liouvilleDefectClass θ₂ θ₂ (ψ ∘ ψ.symm) (ψ.contMDiff.comp ψ.symm.contMDiff)
      (mpullback_comp_neg_mextDerivₗ ψ.symm.contMDiff ψ.contMDiff
        (SmoothForm.mpullback_symm_eq_of_mpullback_eq hsymp) hsymp) = 0 := by
    rw [liouvilleDefectClass_def, deRhamCohomology.mk_eq_zero_iff]
    simpa only [hform] using zero_mem (exactForms I₂ M₂ 1)
  exact eq_neg_of_add_eq_zero_right (hlhs ▸ hcomp).symm

/-- Composition of exact symplectic maps with primitives $g_1$ and $g_2$ is exact symplectic with
primitive $g_2 \circ \psi_1 + g_1$. -/
theorem IsExactSymplecticMapWith.comp {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    {θ₃ : SmoothForm I₃ M₃ ℝ 1} {ψ₁ : M₁ → M₂} {ψ₂ : M₂ → M₃} {g₁ : M₁ → ℝ} {g₂ : M₂ → ℝ}
    (h₁ : IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ₁ g₁)
    (h₂ : IsExactSymplecticMapWith I₂ I₃ θ₂ θ₃ ψ₂ g₂) :
    IsExactSymplecticMapWith I₁ I₃ θ₁ θ₃ (ψ₂ ∘ ψ₁) (g₂ ∘ ψ₁ + g₁) := by
  have hg₂ψ₁ : ContMDiff I₁ 𝓘(ℝ) ∞ (g₂ ∘ ψ₁) := h₂.contMDiff_primitive.comp h₁.contMDiff_map
  refine ⟨h₂.contMDiff_map.comp h₁.contMDiff_map, hg₂ψ₁.add h₁.contMDiff_primitive, ?_⟩
  rw [← coe_liouvilleDefectForm θ₁ θ₃ (ψ₂ ∘ ψ₁) (h₂.contMDiff_map.comp h₁.contMDiff_map),
    liouvilleDefectForm_comp θ₁ θ₂ θ₃ ψ₁ ψ₂ h₁.contMDiff_map h₂.contMDiff_map,
    Submodule.coe_add, SmoothForm.coe_mpullback, coe_liouvilleDefectForm, coe_liouvilleDefectForm,
    h₁.mpullback_sub_eq, h₂.mpullback_sub_eq,
    mpullback_mextDeriv_ofFunction (h₁.contMDiff_map.mdifferentiable (by simp))
      (h₂.contMDiff_primitive.mdifferentiable (by simp)),
    mextDeriv_ofFunction_add (hg₂ψ₁.mdifferentiable (by simp))
      (h₁.contMDiff_primitive.mdifferentiable (by simp))]

/-- Composition of exact symplectic maps is exact symplectic. -/
theorem IsExactSymplecticMap.comp {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    {θ₃ : SmoothForm I₃ M₃ ℝ 1} {ψ₁ : M₁ → M₂} {ψ₂ : M₂ → M₃}
    (h₁ : IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ₁) (h₂ : IsExactSymplecticMap I₂ I₃ θ₂ θ₃ ψ₂) :
    IsExactSymplecticMap I₁ I₃ θ₁ θ₃ (ψ₂ ∘ ψ₁) :=
  let ⟨g₁, hg₁⟩ := h₁; let ⟨g₂, hg₂⟩ := h₂; ⟨g₂ ∘ ψ₁ + g₁, hg₁.comp hg₂⟩

end Composition

section SubgroupAndFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **exact symplectomorphism subgroup** $\mathrm{Symp}_{\mathrm{ex}}(M, \theta) \le
\mathrm{Diff}^\infty(M)$. -/
@[expose] def exactSymplectomorphismSubgroup (θ : SmoothForm I M ℝ 1) :
    Subgroup (M ≃ₘ⟮I, I⟯ M) where
  carrier := {ψ | IsExactSymplectomorphism ψ θ θ}
  one_mem' := ⟨0, isExactSymplecticMapWith_id θ⟩
  mul_mem' := fun ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩ ↦ ⟨g₂ ∘ _ + g₁, hg₁.comp hg₂⟩
  inv_mem' := fun ⟨g, hg⟩ ↦ ⟨-g ∘ _, hg.symm⟩

/-- Membership characterization for `PaperLib.Symplectic.exactSymplectomorphismSubgroup`. -/
@[simp, grind =] theorem mem_exactSymplectomorphismSubgroup {θ : SmoothForm I M ℝ 1}
    {ψ : M ≃ₘ⟮I, I⟯ M} :
    ψ ∈ exactSymplectomorphismSubgroup θ ↔ IsExactSymplectomorphism ψ θ θ := Iff.rfl

/-- Every exact symplectomorphism lies in the symplectomorphism stabilizer subgroup of
$\sigma = -d\theta$. -/
theorem exactSymplectomorphismSubgroup_le_diffeomorphStabilizer (θ : SmoothForm I M ℝ 1) :
    exactSymplectomorphismSubgroup θ ≤ SmoothForm.diffeomorphStabilizer (-mextDerivₗ I 1 θ) :=
  fun _ ⟨_, hg⟩ ↦ SmoothForm.mem_diffeomorphStabilizer.mpr hg.mpullback_neg_mextDerivₗ_eq

/-- The exact two-form $-d\theta$ is closed. -/
theorem neg_mextDerivₗ_mem_closedForms (θ : SmoothForm I M ℝ 1) :
    -mextDerivₗ I 1 θ ∈ closedForms I M 2 :=
  (closedForms I M 2).neg_mem (mextDerivₗ_mem_closedForms I 1 θ)

/-- **Flux–defect duality**: for a smooth diffeotopy $\Phi$ of $M$ whose endpoint $\Phi_1$
preserves $\sigma = -d\theta$, the flux class satisfies
$\mathrm{Flux}_{-d\theta}(\Phi) = -\Delta_{\theta, \theta}(\Phi_1) \in H^1_{\mathrm{dR}}(M)$. -/
theorem Diffeotopy.flux_neg_mextDerivₗ (Φ : Diffeotopy I ∞ M) (θ : SmoothForm I M ℝ 1)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer (-mextDerivₗ I 1 θ)) :
    Φ.flux ⟨-mextDerivₗ I 1 θ, neg_mextDerivₗ_mem_closedForms θ⟩ hΦ =
      -liouvilleDefectClass θ θ Φ.final Φ.final.contMDiff
        (SmoothForm.mem_diffeomorphStabilizer.mp hΦ) := by
  have hΦ' : Φ.final ∈ SmoothForm.diffeomorphStabilizer (mextDerivₗ I 1 θ) :=
    SmoothForm.mem_diffeomorphStabilizer.mpr
      ((mpullback_neg_mextDerivₗ_eq_iff θ θ Φ.final.contMDiff).mp
        (SmoothForm.mem_diffeomorphStabilizer.mp hΦ))
  have hflux_neg : Φ.flux ⟨-mextDerivₗ I 1 θ, neg_mextDerivₗ_mem_closedForms θ⟩ hΦ =
      -Φ.flux ⟨mextDerivₗ I 1 θ, mextDerivₗ_mem_closedForms I 1 θ⟩ hΦ' := by
    rw [TauCeti.Diffeotopy.flux_def, TauCeti.Diffeotopy.flux_def]
    conv_rhs => rw [← neg_one_smul ℝ, ← map_smul]
    congr 1; apply Subtype.ext
    rw [Submodule.coe_smul]
    change Φ.fluxForm (-mextDerivₗ I 1 θ) = (-1 : ℝ) • Φ.fluxForm (mextDerivₗ I 1 θ)
    rw [← neg_one_smul ℝ (mextDerivₗ I 1 θ), Φ.fluxForm_smul]
  rw [hflux_neg, Φ.flux_mextDerivₗ θ hΦ', liouvilleDefectClass_def, neg_inj]
  congr 1

/-- **Flux exactness criterion**: the endpoint $\Phi_1$ of a smooth diffeotopy $\Phi$ preserving
$\sigma = -d\theta$ is an exact symplectomorphism of $(M, \theta)$ if and only if
$\mathrm{Flux}_{-d\theta}(\Phi) = 0$. -/
theorem Diffeotopy.final_mem_exactSymplectomorphismSubgroup_iff_flux_eq_zero
    (Φ : Diffeotopy I ∞ M) (θ : SmoothForm I M ℝ 1)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer (-mextDerivₗ I 1 θ)) :
    Φ.final ∈ exactSymplectomorphismSubgroup θ ↔
      Φ.flux ⟨-mextDerivₗ I 1 θ, neg_mextDerivₗ_mem_closedForms θ⟩ hΦ = 0 := by
  rw [mem_exactSymplectomorphismSubgroup,
    isExactSymplectomorphism_iff_liouvilleDefectClass_eq_zero Φ.final θ θ,
    Diffeotopy.flux_neg_mextDerivₗ Φ θ hΦ, neg_eq_zero]
  exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨SmoothForm.mem_diffeomorphStabilizer.mp hΦ, h0⟩⟩

end SubgroupAndFlux

section ExactLagrangianGraph

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- The **twisted primitive one-form** $\Theta = \mathrm{pr}_1^* \theta_1 -
\mathrm{pr}_2^* \theta_2 \in \Omega^1(M_1 \times M_2)$. -/
@[expose] def twistedPrimitive (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst θ₁ - SmoothForm.mpullback Prod.snd contMDiff_snd θ₂

/-- Definitional formula for `PaperLib.Symplectic.twistedPrimitive`. -/
theorem twistedPrimitive_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    twistedPrimitive θ₁ θ₂ = SmoothForm.mpullback Prod.fst contMDiff_fst θ₁ -
      SmoothForm.mpullback Prod.snd contMDiff_snd θ₂ := rfl

/-- Pointwise evaluation of the twisted primitive $\mathrm{pr}_1^* \theta_1 -
\mathrm{pr}_2^* \theta_2$. -/
@[simp] theorem twistedPrimitive_apply (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (p : M₁ × M₂) (v : Fin 1 → TangentSpace (I₁.prod I₂) p) :
    (twistedPrimitive θ₁ θ₂).1 p v =
      θ₁.1 p.1 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).1) -
        θ₂.1 p.2 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).2) := by
  rw [twistedPrimitive_def, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_snd_apply]

/-- Minus the exterior derivative of $\Theta = \mathrm{pr}_1^* \theta_1 - \mathrm{pr}_2^* \theta_2$
is the twisted product $(-d\theta_1) \ominus (-d\theta_2)$. -/
@[simp] theorem neg_mextDerivₗ_twistedPrimitive (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    -mextDerivₗ (I₁.prod I₂) 1 (twistedPrimitive θ₁ θ₂) =
      SmoothTwoForm.twistedProd (-mextDerivₗ I₁ 1 θ₁) (-mextDerivₗ I₂ 1 θ₂) := by
  rw [twistedPrimitive_def, SmoothTwoForm.twistedProd_def, map_sub,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mpullback, map_neg, map_neg]
  abel

/-- Pulling back $\Theta$ along the graph $\Gamma_\psi(x) = (x, \psi(x))$ gives
$-\delta_{\theta_1, \theta_2}(\psi)$. -/
@[simp] theorem mpullback_graph_twistedPrimitive (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (ψ : M₁ → M₂) (hψ : ContMDiff I₁ I₂ ∞ ψ) :
    SmoothForm.mpullback (fun x ↦ (x, ψ x)) (contMDiff_id.prodMk hψ) (twistedPrimitive θ₁ θ₂) =
      -liouvilleDefectForm θ₁ θ₂ ψ hψ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.coe_mpullback, twistedPrimitive_def,
    SmoothForm.mpullback_graph_mpullback_fst_sub_mpullback_snd θ₁ θ₂
      (hψ.mdifferentiable (by simp) x),
    Submodule.coe_neg, coe_liouvilleDefectForm, Pi.neg_apply, Pi.sub_apply, neg_sub]

/-- **Exact Lagrangian graph theorem**: for nondegenerate exact two-forms $\sigma_1 = -d\theta_1$
and $\sigma_2 = -d\theta_2$, a smooth diffeomorphism $\psi \colon M_1 \simeq_m M_2$ is an exact
symplectomorphism with primitive $g$ if and only if its graph $\Gamma_\psi(x) = (x, \psi(x))$ is
an exact Lagrangian map for $(\sigma_1 \ominus \sigma_2, \Theta)$ with primitive $-g$. -/
theorem isExactSymplectomorphismWith_iff_isExactLagrangianMap_graph
    {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    (hσ₁ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I₁ 1 θ₁))
    (hσ₂ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I₂ 1 θ₂))
    (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (g : M₁ → ℝ) :
    IsExactSymplectomorphismWith ψ θ₁ θ₂ g ↔
      (hσ₁.twistedProd hσ₂).IsExactLagrangianMap I₁ (twistedPrimitive θ₁ θ₂)
        (fun x ↦ (x, ψ x)) (-g) := by
  have hpull : mpullback I₁ (I₁.prod I₂) (fun x ↦ (x, ψ x)) (twistedPrimitive θ₁ θ₂).1 =
      -(mpullback I₁ I₂ ψ θ₂.1 - θ₁.1) := by
    rw [← SmoothForm.coe_mpullback (fun x ↦ (x, ψ x)) (contMDiff_id.prodMk ψ.contMDiff),
      mpullback_graph_twistedPrimitive θ₁ θ₂ ψ ψ.contMDiff, Submodule.coe_neg,
      coe_liouvilleDefectForm]
  have hneg_dg : mextDeriv (RoughForm.ofFunction I₁ (-g)) =
      -mextDeriv (RoughForm.ofFunction I₁ g) := by
    have hsmul : (-g : M₁ → ℝ) = (-1 : ℝ) • g := by ext x; simp
    rw [hsmul, RoughForm.ofFunction_smul, mextDeriv_smul, neg_one_smul]
  have hsmooth : ContMDiff I₁ 𝓘(ℝ) ∞ (-g) ↔ ContMDiff I₁ 𝓘(ℝ) ∞ g :=
    ⟨fun h ↦ neg_neg g ▸ h.neg, fun h ↦ h.neg⟩
  rw [SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff,
    SmoothTwoForm.IsNondegenerate.isLagrangianMap_graph_iff hσ₁ hσ₂ ψ,
    hpull, hneg_dg, neg_inj, hsmooth, isExactSymplectomorphismWith_iff ψ]
  exact ⟨fun h ↦ ⟨((isExactSymplectomorphismWith_iff ψ).mpr h).mpullback_neg_mextDerivₗ_eq,
    h.1, h.2⟩, fun h ↦ h.2⟩

/-- Existential exact Lagrangian graph criterion: $\psi$ is an exact symplectomorphism iff its
graph $\Gamma_\psi$ is an exact Lagrangian map for some primitive. -/
theorem isExactSymplectomorphism_iff_exists_isExactLagrangianMap_graph
    {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    (hσ₁ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I₁ 1 θ₁))
    (hσ₂ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I₂ 1 θ₂)) (ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) :
    IsExactSymplectomorphism ψ θ₁ θ₂ ↔
      ∃ h : M₁ → ℝ, (hσ₁.twistedProd hσ₂).IsExactLagrangianMap I₁ (twistedPrimitive θ₁ θ₂)
        (fun x ↦ (x, ψ x)) h :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨-g, (isExactSymplectomorphismWith_iff_isExactLagrangianMap_graph
      hσ₁ hσ₂ ψ g).mp hg⟩,
    fun ⟨h, hh⟩ ↦ ⟨-h, (isExactSymplectomorphismWith_iff_isExactLagrangianMap_graph
      hσ₁ hσ₂ ψ (-h)).mpr ((neg_neg h).symm ▸ hh)⟩⟩

end ExactLagrangianGraph

section CylinderWitness

variable (T : ℝ) [Fact (0 < T)]

/-- The **cylinder Liouville one-form** $\theta_T = p\,\mathrm{pr}_1^*(dt_T)$ on
`AddCircle T × ℝ`. -/
@[expose] def cylinderLiouvilleForm : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle T × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ ContMDiffMap.snd
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T))

/-- Definitional formula for `PaperLib.Symplectic.cylinderLiouvilleForm`. -/
theorem cylinderLiouvilleForm_def : cylinderLiouvilleForm T = SmoothForm.funSMulₗ ContMDiffMap.snd
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T)) := rfl

/-- Pointwise evaluation of the cylinder Liouville one-form $\theta_T = p\,\mathrm{pr}_1^*(dt_T)$.
-/
@[simp] theorem cylinderLiouvilleForm_apply (z : AddCircle T × ℝ)
    (v : Fin 1 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :
    (cylinderLiouvilleForm T).1 z v = z.2 * ((v 0).1 : ℝ) := by
  rw [cylinderLiouvilleForm_def, SmoothForm.coe_funSMulₗ]
  change (ContMDiffMap.snd z •
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T)).1 z) v = _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothForm.mpullback_fst_apply,
    AddCircle.timeForm_apply, Manifold.tangentSpaceProdEquiv_apply]; rfl

/-- On $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$, $(-d\theta_T)(v, w) = v_1 w_2 - w_1 v_2$. -/
theorem eval₂_neg_mextDerivₗ_cylinderLiouvilleForm (z : AddCircle T × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :
    SmoothBundleForm.eval₂ (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (cylinderLiouvilleForm T)) z v w =
      v.1 * w.2 - w.1 * v.2 := by
  set α := SmoothForm.mpullback (I := 𝓘(ℝ).prod 𝓘(ℝ)) (M := AddCircle T × ℝ)
    Prod.fst contMDiff_fst (AddCircle.timeForm T)
  have hα0 : mextDeriv α.1 = 0 := by
    rw [← mextDerivₗ_apply (𝓘(ℝ).prod 𝓘(ℝ)) 1 α, SmoothForm.mextDerivₗ_mpullback,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (AddCircle.isClosed_timeForm T),
      map_zero, Submodule.coe_zero]
  have hα (u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) : α.1 z ![u] = u.1 := by
    simp only [α, SmoothForm.mpullback_fst_apply, AddCircle.timeForm_apply, Matrix.cons_val_zero,
      Manifold.tangentSpaceProdEquiv_apply]
  have hp (u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) :
      mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (Prod.snd : AddCircle T × ℝ → ℝ) z u = u.2 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd]; rfl
  have hcoe : (cylinderLiouvilleForm T).1 = fun y : AddCircle T × ℝ ↦ y.2 • α.1 y := by
    rw [cylinderLiouvilleForm_def, SmoothForm.coe_funSMulₗ]; rfl
  rw [SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, hcoe,
    mextDeriv_fun_smul_apply (f := Prod.snd) mdifferentiableAt_snd (α.mdifferentiableAt z) v w,
    hp v, hp w, hα v, hα w, hα0, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  ring

/-- Minus the exterior derivative of $\theta_T$ equals $\mathrm{pr}_1^*(dt_T) \wedge
\mathrm{pr}_2^*(dp)$. -/
theorem neg_mextDerivₗ_cylinderLiouvilleForm_eq_wedge :
    -mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (cylinderLiouvilleForm T) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T))
        (SmoothForm.mpullback Prod.snd contMDiff_snd SmoothForm.realLineCoordForm) :=
  SmoothBundleForm.ext_eval₂ fun z v w ↦
    (eval₂_neg_mextDerivₗ_cylinderLiouvilleForm T z v w).trans
      (AddCircle.eval₂_wedge_timeForm_realLineCoordForm T z v w).symm

/-- The exact two-form $\sigma_T = -d\theta_T$ on $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$ is
symplectic (closed and fiberwise nondegenerate). -/
theorem isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm :
    SmoothTwoForm.IsSymplectic (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (cylinderLiouvilleForm T)) where
  isClosed := (SmoothForm.isClosed_mextDerivₗ _).neg
  isNondegenerate := SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr fun z v hv ↦ by
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) z
    let u₁ : TangentSpace 𝓘(ℝ) z.1 × TangentSpace 𝓘(ℝ) z.2 := ((0 : ℝ), (1 : ℝ))
    let u₂ : TangentSpace 𝓘(ℝ) z.1 × TangentSpace 𝓘(ℝ) z.2 := ((1 : ℝ), (0 : ℝ))
    have h1 := (eval₂_neg_mextDerivₗ_cylinderLiouvilleForm T z v (e.symm u₁)).symm.trans (hv _)
    have h2 := (eval₂_neg_mextDerivₗ_cylinderLiouvilleForm T z v (e.symm u₂)).symm.trans (hv _)
    rw [Manifold.tangentSpaceProdEquiv_symm_apply z u₁] at h1
    rw [Manifold.tangentSpaceProdEquiv_symm_apply z u₂] at h2
    change (v.1 : ℝ) * 1 - 0 * (v.2 : ℝ) = 0 at h1
    change (v.1 : ℝ) * 0 - 1 * (v.2 : ℝ) = 0 at h2
    exact Prod.ext (show (v.1 : ℝ) = 0 by linarith) (show (v.2 : ℝ) = 0 by linarith)

/-- The vertical **momentum-shift diffeomorphism** $\psi_c(q, p) = (q, p + c)$ of the cylinder
$(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$. -/
@[expose] def cylinderMomentumShift (c : ℝ) :
    (AddCircle T × ℝ) ≃ₘ⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ (AddCircle T × ℝ) where
  toFun z := (z.1, z.2 + c)
  invFun z := (z.1, z.2 - c)
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)

/-- Evaluation of the vertical momentum shift $\psi_c(q, p) = (q, p + c)$. -/
@[simp] theorem cylinderMomentumShift_apply (c : ℝ) (z : AddCircle T × ℝ) :
    cylinderMomentumShift T c z = (z.1, z.2 + c) := rfl

/-- Evaluation of the inverse vertical momentum shift $\psi_c^{-1}(q, p) = (q, p - c)$. -/
theorem cylinderMomentumShift_symm_apply (c : ℝ) (z : AddCircle T × ℝ) :
    (cylinderMomentumShift T c).symm z = (z.1, z.2 - c) := rfl

/-- Zero momentum shift is the identity diffeomorphism of the cylinder. -/
@[simp] theorem cylinderMomentumShift_zero :
    cylinderMomentumShift T 0 = Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle T × ℝ) ∞ := by
  ext z <;> simp

/-- Vertical momentum shifts compose additively: $\psi_{c_1 + c_2} = \psi_{c_1} \circ \psi_{c_2}$.
-/
@[simp] theorem cylinderMomentumShift_add (c₁ c₂ : ℝ) :
    cylinderMomentumShift T (c₁ + c₂) =
      cylinderMomentumShift T c₁ * cylinderMomentumShift T c₂ := by
  ext z <;> simp [add_assoc, add_comm c₁ c₂]

/-- The inverse of the vertical momentum shift $\psi_c$ is $\psi_{-c}$. -/
@[simp] theorem cylinderMomentumShift_symm (c : ℝ) :
    (cylinderMomentumShift T c).symm = cylinderMomentumShift T (-c) := by
  ext z <;> simp [cylinderMomentumShift_symm_apply, sub_eq_add_neg]

/-- The Liouville defect one-form of the cylinder momentum shift $\psi_c$ is
$c\,\mathrm{pr}_1^*(dt_T)$. -/
@[simp] theorem liouvilleDefectForm_cylinderMomentumShift (c : ℝ) :
    liouvilleDefectForm (cylinderLiouvilleForm T) (cylinderLiouvilleForm T)
        (cylinderMomentumShift T c) (cylinderMomentumShift T c).contMDiff =
      c • SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T) := by
  ext z v
  have hfst : ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (cylinderMomentumShift T c) z (v 0)).1 :
      ℝ) = ((v 0).1 : ℝ) := by
    have hcomp : Prod.fst ∘ (cylinderMomentumShift T c : AddCircle T × ℝ → AddCircle T × ℝ) =
        Prod.fst := rfl
    have h := congrArg (fun f : AddCircle T × ℝ → AddCircle T ↦
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) f z (v 0) : ℝ)) hcomp
    rwa [mfderiv_comp_apply z mdifferentiableAt_fst
      ((cylinderMomentumShift T c).mdifferentiable (by simp) z), mfderiv_fst, mfderiv_fst] at h
  rw [liouvilleDefectForm_apply, cylinderLiouvilleForm_apply, cylinderLiouvilleForm_apply,
    hfst, cylinderMomentumShift_apply, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothForm.mpullback_fst_apply,
    AddCircle.timeForm_apply, Manifold.tangentSpaceProdEquiv_apply]
  change (z.2 + c) * ((v 0).1 : ℝ) - z.2 * ((v 0).1 : ℝ) = c * ((v 0).1 : ℝ)
  ring

/-- Every vertical momentum shift $\psi_c$ preserves $\sigma_T = -d\theta_T$. -/
theorem cylinderMomentumShift_mem_diffeomorphStabilizer (c : ℝ) :
    cylinderMomentumShift T c ∈ SmoothForm.diffeomorphStabilizer
      (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (cylinderLiouvilleForm T)) := by
  rw [SmoothForm.mem_diffeomorphStabilizer, mpullback_neg_mextDerivₗ_eq_iff, ← sub_eq_zero,
    ← mextDerivₗ_liouvilleDefectForm, liouvilleDefectForm_cylinderMomentumShift, map_smul,
    SmoothForm.mextDerivₗ_mpullback,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (AddCircle.isClosed_timeForm T), map_zero,
    smul_zero]

/-- The vertical momentum shift $\psi_c$ is exact symplectic on
$((\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}, \theta_T)$ iff $c = 0$. -/
theorem cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff (c : ℝ) :
    cylinderMomentumShift T c ∈ exactSymplectomorphismSubgroup (cylinderLiouvilleForm T) ↔
      c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨_, hclass⟩ :=
      (isExactSymplectomorphism_iff_liouvilleDefectClass_eq_zero (cylinderMomentumShift T c)
        (cylinderLiouvilleForm T) (cylinderLiouvilleForm T)).mp h
    rw [liouvilleDefectClass_def, deRhamCohomology.mk_eq_zero_iff] at hclass
    let ι : AddCircle T → AddCircle T × ℝ := fun q ↦ (q, 0)
    have hι : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ ι := contMDiff_id.prodMk contMDiff_const
    let ωc : closedForms (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle T × ℝ) 1 :=
      ⟨c • SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm T), by
        rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_smul, SmoothForm.mextDerivₗ_mpullback,
          (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (AddCircle.isClosed_timeForm T),
          map_zero, smul_zero]⟩
    have hmem : ωc.1 ∈ exactForms (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle T × ℝ) 1 := by
      simpa only [ωc, liouvilleDefectForm_cylinderMomentumShift] using hclass
    have hpull := closedForms.mpullback_mem_exactForms ι hι 1 ωc hmem
    have hpull_eq : (closedForms.mpullback ι hι 1 ωc).1 = c • AddCircle.timeForm T := by
      rw [closedForms.coe_mpullback, map_smul, SmoothForm.mpullback_mpullback]
      have hcomp : Prod.fst ∘ ι = (id : AddCircle T → AddCircle T) := rfl
      simp only [hcomp, SmoothForm.mpullback_id, LinearMap.id_apply]
    rw [hpull_eq, exactForms_succ, LinearMap.mem_range] at hpull
    obtain ⟨ψ, hψ⟩ := hpull
    have hint : integralTopForm (AddCircle.orientation T) (c • AddCircle.timeForm T).1 = 0 := by
      rw [← hψ, mextDerivₗ_apply]
      exact integralTopForm_mextDeriv_eq_zero (AddCircle.orientation T)
        (ψ.isSmoothForm.of_le (by simp))
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    rw [Submodule.coe_smul, integralTopForm_smul, AddCircle.integralTopForm_timeForm T,
      mul_eq_zero] at hint
    exact hint.resolve_right (Fact.out : 0 < T).ne'
  · subst hc
    rw [cylinderMomentumShift_zero]
    exact (exactSymplectomorphismSubgroup (cylinderLiouvilleForm T)).one_mem

/-- The underlying map of the vertical momentum shift $\psi_c$ is exact symplectic iff $c = 0$. -/
@[simp] theorem isExactSymplecticMap_cylinderMomentumShift_iff (c : ℝ) :
    IsExactSymplecticMap (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (cylinderLiouvilleForm T)
      (cylinderLiouvilleForm T) (cylinderMomentumShift T c) ↔ c = 0 :=
  cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff T c

/-- For $T > 0$, $\mathrm{Symp}_{\mathrm{ex}}(\theta_T) < \mathrm{Symp}(-d\theta_T)$ on
$(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$, witnessed by $\psi_1$. -/
theorem exactSymplectomorphismSubgroup_lt_diffeomorphStabilizer_cylinder :
    exactSymplectomorphismSubgroup (cylinderLiouvilleForm T) < SmoothForm.diffeomorphStabilizer
      (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (cylinderLiouvilleForm T)) := by
  refine lt_of_le_not_ge (exactSymplectomorphismSubgroup_le_diffeomorphStabilizer _) fun hle ↦ ?_
  have hmem := hle (cylinderMomentumShift_mem_diffeomorphStabilizer T 1)
  exact one_ne_zero ((cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff T 1).mp hmem)

end CylinderWitness

end PaperLib.Symplectic

end
