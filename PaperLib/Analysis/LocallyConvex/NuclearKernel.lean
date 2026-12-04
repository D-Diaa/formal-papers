/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import TauCeti.Analysis.Normed.Module.HahnBanach

/-!
# Exactness and Joint-Kernel Theory for Nuclear Completed Projective Tensor Products

This module develops Grothendieck's exactness and joint-kernel theory for completed projective
tensor products `LocallyConvex.CompletedProjectiveTensor 𝕜 E F` over `[RCLike 𝕜]`:

1. **Symmetric swap and duality contractions**: `ProjectiveTensor.commCLM`, `commCLE`,
   `contractLeft`, and `contractRight`, with cross-seminorm bounds and `map` naturality.
2. **Nuclear embedding permanence**: via Grothendieck's $\pi = \varepsilon$ theorem and
   Hahn–Banach extension on local quotients, `map u id` and `map id v` preserve
   `LinearMap.IsInjectiveTopologicalHomomorphism` and have closed range when the complementary
   factor is nuclear, including all subspace inclusions `S.subtypeL`.
3. **Nuclear slice characterization, injectivity preservation, and partial kernels**:
   for closed `K ≤ E₁` of Fréchet `E₁` and nuclear `E₂`, `u ∈ range (map K.subtypeL id)` iff
   `∀ ψ : StrongDual 𝕜 E₂, contractRight ψ u ∈ K`, giving injectivity preservation and
   `ker (map A₁ id) = range (map (ker A₁).subtypeL id)` (and symmetrically on the right factor).
4. **Fréchet tensor surjectivity**: via De Wilde's open mapping theorem and dyadic series lifting,
   Fréchet surjections induce surjective completed projective tensor maps.
5. **Grothendieck's joint kernel theorem**: for Fréchet `E₁, E₂, F₁, F₂` with `E₁, E₂, F₂` nuclear,
   `ker (map A₁ A₂) = range (map (ker A₁).subtypeL id) ⊔ range (map id (ker A₂).subtypeL)`
   and `ker (map A₁ A₂) = ker (map A₁ id) ⊔ ker (map id A₂)`, witnessed on
   `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `LocallyConvex.ProjectiveTensor.commCLM`, `LocallyConvex.CompletedProjectiveTensor.commCLE`,
  `commCLE_tmul`, `commCLE_symm_eq`, `commCLE_comp_map`, `commCLE_map`, `map_eq_commCLE_comp_map`,
  `seminorm_commCLE`, `seminorm_map_le`, `seminorm_mono`
- `LocallyConvex.CompletedProjectiveTensor.contractLeft`, `contractLeft_tmul`, `contractRight`,
  `contractRight_def`, `contractRight_tmul`, `map_contractLeft_comp`, `map_contractLeft`,
  `map_contractRight_comp`, `map_contractRight`, `seminorm_contractLeft_le`,
  `seminorm_contractRight_le`
- `LocallyConvex.CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_right`,
  `isInjectiveTopologicalHomomorphism_map_id_left`, `isClosed_range_map_id_right`,
  `isClosed_range_map_id_left`, `isInjectiveTopologicalHomomorphism_map_subtypeL_id_right`,
  `isInjectiveTopologicalHomomorphism_map_id_left_subtypeL`,
  `isClosed_range_map_subtypeL_id_right`, `isClosed_range_map_id_left_subtypeL`
- `LocallyConvex.CompletedProjectiveTensor.mem_range_map_subtypeL_id_right_iff`,
  `mem_range_map_subtypeL_id_right_of_forall_contractRight_mem`,
  `mem_range_map_id_left_subtypeL_iff`, `ker_map_id_right`, `ker_map_id_left`,
  `injective_map_id_right`, `injective_map_id_left`
- `LocallyConvex.CompletedProjectiveTensor.surjective_map_id_right`, `surjective_map_id_left`,
  `surjective_map_mkQL_id_right`, `surjective_map_id_left_mkQL`, `surjective_map`
- `LocallyConvex.CompletedProjectiveTensor.ker_map_eq_sup_range_ker`, `ker_map_eq_sup_ker`,
  `nuclearKernel_euclideanSpace_complex_fin_two_witness`
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

namespace LocallyConvex

/-! ### Section 1: Symmetric swap and continuous duality contractions -/

private lemma congr_toPre_comm {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    TensorProduct.congr q.toPre p.toPre (TensorProduct.comm 𝕜 E F z) =
      TensorProduct.comm 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z) := by
  induction z with | tmul x y => simp | add u v hu hv => simp [hu, hv]

private theorem projectiveTensor_comm {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (q.projectiveTensor p) (TensorProduct.comm 𝕜 E F z) = (p.projectiveTensor q) z := by
  rw [Seminorm.projectiveTensor_def, Seminorm.projectiveTensor_def, congr_toPre_comm,
    TensorProduct.projectiveSeminorm_comm]

private theorem injectiveTensor_comm {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (q.injectiveTensor p) (TensorProduct.comm 𝕜 E F z) = (p.injectiveTensor q) z := by
  rw [Seminorm.injectiveTensor_def, Seminorm.injectiveTensor_def, congr_toPre_comm,
    TensorProduct.injectiveSeminorm_comm]

/-- Canonical continuous swap map `ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 F E`. -/
noncomputable def ProjectiveTensor.commCLM (𝕜 E F : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 F E where
  toLinearMap := (ProjectiveTensor.equiv 𝕜 F E).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      ProjectiveTensor.withSeminorms _ fun ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ ↦ ?_
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]; exact (projectiveTensor_comm p q u.toTensorProduct).le

@[grind =]
theorem ProjectiveTensor.commCLM_tmul {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (x : E) (y : F) :
    ProjectiveTensor.commCLM 𝕜 E F (ProjectiveTensor.tmul 𝕜 E F x y) =
      ProjectiveTensor.tmul 𝕜 F E y x := by
  apply ProjectiveTensor.ext; simp [ProjectiveTensor.commCLM]

namespace CompletedProjectiveTensor

section CommAndSeminorm

variable {𝕜 E F E₁ E₂ F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

variable (𝕜 E F) in
/-- Canonical symmetric swap isomorphism
`CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 F E` sending
`tmul x y` to `tmul y x`. -/
noncomputable def commCLE :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 F E where
  toLinearMap := (ProjectiveTensor.commCLM 𝕜 E F).completion.toLinearMap
  invFun := (ProjectiveTensor.commCLM 𝕜 F E).completion
  left_inv u := DFunLike.congr_fun (continuousLinearMap_ext
    (f := (ProjectiveTensor.commCLM 𝕜 F E).completion.comp
      (ProjectiveTensor.commCLM 𝕜 E F).completion)
    (g := ContinuousLinearMap.id 𝕜 _) fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, tmul_apply,
        ContinuousLinearMap.completion_apply_coe, ProjectiveTensor.commCLM_tmul]) u
  right_inv u := DFunLike.congr_fun (continuousLinearMap_ext
    (f := (ProjectiveTensor.commCLM 𝕜 E F).completion.comp
      (ProjectiveTensor.commCLM 𝕜 F E).completion)
    (g := ContinuousLinearMap.id 𝕜 _) fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, tmul_apply,
        ContinuousLinearMap.completion_apply_coe, ProjectiveTensor.commCLM_tmul]) u
  continuous_toFun := (ProjectiveTensor.commCLM 𝕜 E F).completion.continuous
  continuous_invFun := (ProjectiveTensor.commCLM 𝕜 F E).completion.continuous

@[grind =]
theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by
  change (ProjectiveTensor.commCLM 𝕜 E F).completion (tmul 𝕜 E F x y) = tmul 𝕜 F E y x
  rw [tmul_apply, ContinuousLinearMap.completion_apply_coe, ProjectiveTensor.commCLM_tmul,
    ← tmul_apply]

@[simp, grind =]
theorem commCLE_symm_eq : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := rfl

/-- Naturality of `commCLE` with respect to `CompletedProjectiveTensor.map`. -/
theorem commCLE_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    (commCLE 𝕜 E₂ F₂).toContinuousLinearMap.comp (map f g) =
      (map g f).comp (commCLE 𝕜 E₁ F₁).toContinuousLinearMap :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_tmul,
      commCLE_tmul]

/-- Pointwise naturality of `commCLE` with respect to `CompletedProjectiveTensor.map`. -/
theorem commCLE_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : CompletedProjectiveTensor 𝕜 E₁ F₁) :
    commCLE 𝕜 E₂ F₂ (map f g u) = map g f (commCLE 𝕜 E₁ F₁ u) :=
  DFunLike.congr_fun (commCLE_comp_map f g) u

/-- Factor-swap factorization of `CompletedProjectiveTensor.map f g` in terms of `map g f`. -/
theorem map_eq_commCLE_comp_map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map f g = (commCLE 𝕜 F₂ E₂).toContinuousLinearMap.comp
      ((map g f).comp (commCLE 𝕜 E₁ F₁).toContinuousLinearMap) :=
  continuousLinearMap_ext fun _ _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_tmul,
      commCLE_tmul]

/-- `commCLE` preserves extended projective cross-seminorms. -/
theorem seminorm_commCLE {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (u : CompletedProjectiveTensor 𝕜 E F) :
    seminorm hq hp (commCLE 𝕜 E F u) = seminorm hp hq u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((continuous_seminorm hq hp).comp (commCLE 𝕜 E F).continuous)
            (continuous_seminorm hp hq)
  | ih a =>
    change seminorm hq hp ((ProjectiveTensor.commCLM 𝕜 E F).completion
      (a : CompletedProjectiveTensor 𝕜 E F)) = _
    rw [ContinuousLinearMap.completion_apply_coe, seminorm_coe, seminorm_coe]
    exact projectiveTensor_comm p q a.toTensorProduct

/-- Functorial seminorm bound for `CompletedProjectiveTensor.map`. -/
theorem seminorm_map_le {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂}
    {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    {f : E₁ →L[𝕜] E₂} {g : F₁ →L[𝕜] F₂} {C₁ C₂ : ℝ}
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y)
    (u : CompletedProjectiveTensor 𝕜 E₁ F₁) :
    seminorm hp₂ hq₂ (map f g u) ≤ (C₁ * C₂) * seminorm hp₁ hq₁ u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((continuous_seminorm hp₂ hq₂).comp (map f g).continuous)
            (continuous_const.mul (continuous_seminorm hp₁ hq₁))
  | ih a =>
    rw [map_coe, seminorm_coe, seminorm_coe, ProjectiveTensor.map_apply]
    exact Seminorm.projectiveTensor_map_le hf hg a.toTensorProduct

/-- Pointwise monotonicity of extended projective cross-seminorms in both arguments. -/
theorem seminorm_mono {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) : seminorm hp₁ hq₁ ≤ seminorm hp₂ hq₂ := fun u ↦ by
  simpa only [one_mul, map_id, ContinuousLinearMap.id_apply] using
    seminorm_map_le hp₂ hp₁ hq₂ hq₁ (f := ContinuousLinearMap.id 𝕜 E)
      (g := ContinuousLinearMap.id 𝕜 F) (C₁ := 1) (C₂ := 1)
      (fun x ↦ by simpa using hp x) (fun y ↦ by simpa using hq y) u

end CommAndSeminorm

section ContractLeft

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]

/-- Continuous left contraction `CompletedProjectiveTensor 𝕜 E F →L[𝕜] F` induced by
`φ : StrongDual 𝕜 E`, sending `tmul 𝕜 E F x y` to `φ x • y`. -/
noncomputable def contractLeft (φ : StrongDual 𝕜 E) : CompletedProjectiveTensor 𝕜 E F →L[𝕜] F := by
  have := hF.isUniformAddGroup; have := hF.t2Space; have := hF.completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  let bil : E →ₗ[𝕜] F →ₗ[𝕜] F := LinearMap.mk₂ 𝕜 (fun x y ↦ φ x • y)
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
  let f₀ : ProjectiveTensor 𝕜 E F →ₗ[𝕜] F :=
    (TensorProduct.lift bil).comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  refine (ContinuousLinearMap.mk f₀ <| WithSeminorms.continuous_of_isBounded
    ProjectiveTensor.withSeminorms (PolynormableSpace.withSeminorms 𝕜 F) f₀
    fun r ↦ ?_).fromCompletion
  let pφ : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  refine ⟨{(⟨pφ, continuous_norm.comp φ.continuous⟩, r)}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]; refine Seminorm.le_def.mpr fun u ↦ ?_
  rw [Seminorm.comp_apply, ProjectiveTensor.seminormFamily_apply]
  change r.1 (TensorProduct.lift bil u.toTensorProduct) ≤ _
  simpa only [one_mul] using Seminorm.apply_lift_le_mul_projectiveTensor pφ r.1 r.1 bil (C := 1)
    (fun x y ↦ by simp [bil, pφ, map_smul_eq_mul]) u.toTensorProduct

@[grind =]
theorem contractLeft_tmul (φ : StrongDual 𝕜 E) (x : E) (y : F) :
    contractLeft φ (tmul 𝕜 E F x y) = φ x • y := by
  have := hF.isUniformAddGroup; have := hF.t2Space; have := hF.completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  simp [contractLeft, tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe]

/-- Seminorm bound for `contractLeft`: `‖φ x‖ ≤ C * p x` implies
`q (contractLeft φ u) ≤ C * seminorm hp hq u`. -/
theorem seminorm_contractLeft_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) {φ : StrongDual 𝕜 E} {C : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ C * p x) (u : CompletedProjectiveTensor 𝕜 E F) :
    q (contractLeft φ u) ≤ C * seminorm hp hq u := by
  have := hF.isUniformAddGroup; have := hF.t2Space; have := hF.completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (hq.comp (contractLeft φ).continuous)
            (continuous_const.mul (continuous_seminorm hp hq))
  | ih a =>
    rw [seminorm_coe]; obtain ⟨t⟩ := a
    let bil : E →ₗ[𝕜] F →ₗ[𝕜] F := LinearMap.mk₂ 𝕜 (fun x y ↦ φ x • y)
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
    rw [show contractLeft (F := F) φ
        ((⟨t⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) =
        TensorProduct.lift bil t by
      simp [contractLeft, bil, ContinuousLinearMap.fromCompletion_apply_coe]]
    refine Seminorm.apply_lift_le_mul_projectiveTensor p q q bil (fun x y ↦ ?_) t
    change q (φ x • y) ≤ C * p x * q y
    rw [map_smul_eq_mul]; exact mul_le_mul_of_nonneg_right (hφ x) (apply_nonneg q y)

end ContractLeft

section ContractRight

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Continuous right contraction `CompletedProjectiveTensor 𝕜 E F →L[𝕜] E` induced by
`ψ : StrongDual 𝕜 F`, sending `tmul 𝕜 E F x y` to `ψ y • x`. -/
noncomputable def contractRight (ψ : StrongDual 𝕜 F) : CompletedProjectiveTensor 𝕜 E F →L[𝕜] E :=
  (contractLeft ψ).comp (commCLE 𝕜 E F).toContinuousLinearMap

/-- Definitional factorization of `contractRight` via `contractLeft` and `commCLE`. -/
theorem contractRight_def (ψ : StrongDual 𝕜 F) :
    contractRight (E := E) ψ = (contractLeft ψ).comp (commCLE 𝕜 E F).toContinuousLinearMap := rfl

@[grind =]
theorem contractRight_tmul (ψ : StrongDual 𝕜 F) (x : E) (y : F) :
    contractRight ψ (tmul 𝕜 E F x y) = ψ y • x := by
  rw [contractRight_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    commCLE_tmul, contractLeft_tmul]

/-- Seminorm bound for `contractRight`: `‖ψ y‖ ≤ C * q y` implies
`p (contractRight ψ u) ≤ C * seminorm hp hq u`. -/
theorem seminorm_contractRight_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) {ψ : StrongDual 𝕜 F} {C : ℝ}
    (hψ : ∀ y, ‖ψ y‖ ≤ C * q y) (u : CompletedProjectiveTensor 𝕜 E F) :
    p (contractRight ψ u) ≤ C * seminorm hp hq u := by
  rw [contractRight_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← seminorm_commCLE hp hq u]
  exact seminorm_contractLeft_le hq hp hψ (commCLE 𝕜 E F u)

end ContractRight

section ContractNaturality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Naturality of `contractLeft` under `CompletedProjectiveTensor.map`. -/
theorem map_contractLeft_comp {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [IsFrechetSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [hF₂ : IsFrechetSpace 𝕜 F₂]
    (A₁ : E₁ →L[𝕜] E₂) (A₂ : F₁ →L[𝕜] F₂) (φ : StrongDual 𝕜 E₂)
    (u : CompletedProjectiveTensor 𝕜 E₁ F₁) :
    A₂ (contractLeft (φ.comp A₁) u) = contractLeft φ (map A₁ A₂ u) := by
  have := hF₂.t2Space
  exact DFunLike.congr_fun (continuousLinearMap_ext (f := A₂.comp (contractLeft (φ.comp A₁)))
    (g := (contractLeft φ).comp (map A₁ A₂)) fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, contractLeft_tmul, map_tmul, map_smul]) u

/-- Naturality of `contractLeft` under `map (id 𝕜 E) A₂`. -/
theorem map_contractLeft {E F₁ F₂ : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [IsFrechetSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [IsFrechetSpace 𝕜 F₂]
    (A₂ : F₁ →L[𝕜] F₂) (φ : StrongDual 𝕜 E) (u : CompletedProjectiveTensor 𝕜 E F₁) :
    A₂ (contractLeft φ u) = contractLeft φ (map (ContinuousLinearMap.id 𝕜 E) A₂ u) := by
  simpa using map_contractLeft_comp (ContinuousLinearMap.id 𝕜 E) A₂ φ u

/-- Naturality of `contractRight` under `CompletedProjectiveTensor.map`. -/
theorem map_contractRight_comp {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [IsFrechetSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
    (A₁ : E₁ →L[𝕜] E₂) (A₂ : F₁ →L[𝕜] F₂) (ψ : StrongDual 𝕜 F₂)
    (u : CompletedProjectiveTensor 𝕜 E₁ F₁) :
    A₁ (contractRight (ψ.comp A₂) u) = contractRight ψ (map A₁ A₂ u) := by
  have := hE₂.t2Space
  exact DFunLike.congr_fun (continuousLinearMap_ext (f := A₁.comp (contractRight (ψ.comp A₂)))
    (g := (contractRight ψ).comp (map A₁ A₂)) fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, contractRight_tmul, map_tmul, map_smul]) u

/-- Naturality of `contractRight` under `map A₁ (id 𝕜 F)`. -/
theorem map_contractRight {E₁ E₂ F : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [IsFrechetSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [IsFrechetSpace 𝕜 E₂]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (A₁ : E₁ →L[𝕜] E₂) (ψ : StrongDual 𝕜 F) (u : CompletedProjectiveTensor 𝕜 E₁ F) :
    A₁ (contractRight ψ u) = contractRight ψ (map A₁ (ContinuousLinearMap.id 𝕜 F) u) := by
  simpa using map_contractRight_comp A₁ (ContinuousLinearMap.id 𝕜 F) ψ u

end ContractNaturality

end CompletedProjectiveTensor

/-! ### Section 2: Preservation of injective topological homomorphisms under nuclear tensoring -/

private lemma projectiveTensor_le_mul_injectiveTensor_right
    {𝕜 E₁ E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsNuclearSpace 𝕜 E₂]
    (p : Seminorm 𝕜 E₁) {r : Seminorm 𝕜 E₂} (hr : Continuous r) :
    ∃ (r' : Seminorm 𝕜 E₂), Continuous r' ∧ r ≤ r' ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : E₁ ⊗[𝕜] E₂, (p.projectiveTensor r) z ≤ C * (p.injectiveTensor r') z := by
  obtain ⟨r', hr', hrr', C, hC, hdom⟩ :=
    IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (𝕜 := 𝕜) (E := E₂) (F := E₁) hr p
  refine ⟨r', hr', hrr', C, hC, fun z ↦ ?_⟩
  rw [← projectiveTensor_comm p r z, ← injectiveTensor_comm p r' z]
  exact hdom (TensorProduct.comm 𝕜 E₁ E₂ z)

private lemma injectiveTensor_comp_le_map_id
    {𝕜 E₁ F₁ E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    (u : E₁ →ₗ[𝕜] F₁) (q : Seminorm 𝕜 F₁) (r : Seminorm 𝕜 E₂) (z : E₁ ⊗[𝕜] E₂) :
    ((q.comp u).injectiveTensor r) z ≤
      (q.injectiveTensor r) (TensorProduct.map u LinearMap.id z) := by
  let p : Seminorm 𝕜 E₁ := q.comp u
  rw [Seminorm.injectiveTensor_def,
    TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)]
  intro φ ψ hφ hψ
  let f₀ : p.Pre →L[𝕜] q.LocalQuotient :=
    (q.toLocalQuotient.comp (u.comp p.ofPre.toLinearMap)).mkContinuous 1 fun x ↦ by
      change ‖q.toLocalQuotient (u x.toCarrier)‖ ≤ 1 * ‖x‖
      rw [one_mul, Seminorm.norm_toLocalQuotient]; exact le_rfl
  let vCLM : p.LocalQuotient →L[𝕜] q.LocalQuotient :=
    SeparationQuotient.liftCLM f₀ fun x y hxy ↦ by
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
      change ‖q.toLocalQuotient (u (x - y).toCarrier)‖ = 0
      rw [Seminorm.norm_toLocalQuotient]; exact hxy
  let v : p.LocalQuotient →ₗᵢ[𝕜] q.LocalQuotient := ⟨vCLM.toLinearMap, fun w ↦ by
    obtain ⟨x, rfl⟩ := p.surjective_toLocalQuotient w
    change ‖q.toLocalQuotient (u x)‖ = ‖p.toLocalQuotient x‖
    rw [Seminorm.norm_toLocalQuotient, Seminorm.norm_toLocalQuotient]; rfl⟩
  let φQ : StrongDual 𝕜 p.LocalQuotient := SeparationQuotient.liftCLM φ fun x y hxy ↦ by
    rw [Metric.inseparable_iff, dist_eq_norm] at hxy
    apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
    exact le_antisymm ((φ.le_opNorm _).trans_eq (by rw [hxy, mul_zero])) (norm_nonneg _)
  have hφQ_norm : ‖φQ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    obtain ⟨x, rfl⟩ := p.surjective_toLocalQuotient w
    change ‖φ (p.toPre x)‖ ≤ 1 * ‖p.toLocalQuotient x‖
    rw [one_mul, Seminorm.norm_toLocalQuotient]; refine (φ.le_opNorm _).trans ?_
    rw [Seminorm.norm_toPre]; exact mul_le_of_le_one_left (apply_nonneg p x) hφ
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := v.exists_extension_norm_eq φQ
  let Φ : StrongDual 𝕜 q.Pre := Ψ.comp (SeparationQuotient.mkCLM 𝕜 q.Pre)
  have hΦ_norm : ‖Φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]
    calc ‖Ψ (SeparationQuotient.mk y)‖ ≤ ‖Ψ‖ * ‖SeparationQuotient.mk y‖ := Ψ.le_opNorm _
      _ = ‖φQ‖ * ‖y‖ := by rw [hΨ_norm, SeparationQuotient.norm_mk]
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  have hΦ_apply : ∀ x : E₁, Φ (q.toPre (u x)) = φ (p.toPre x) := fun x ↦
    DFunLike.congr_fun hΨ_ext (p.toLocalQuotient x)
  have hcontract : TensorProduct.contractStrongDual 𝕜 p.Pre r.Pre
      (TensorProduct.congr p.toPre r.toPre z) φ =
      TensorProduct.contractStrongDual 𝕜 q.Pre r.Pre
        (TensorProduct.congr q.toPre r.toPre (TensorProduct.map u LinearMap.id z)) Φ := by
    induction z with | tmul x y => simp [hΦ_apply] | add a b ha hb => simp [ha, hb]
  rw [hcontract]
  exact ((TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)).mp
    le_rfl) Φ ψ hΦ_norm hψ

namespace CompletedProjectiveTensor

section RightNuclearEmbedding

variable {𝕜 E₁ F₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [PolynormableSpace 𝕜 F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [IsNuclearSpace 𝕜 E₂]

/-- **Grothendieck embedding permanence (right nuclear factor)**: if `u : E₁ →L[𝕜] F₁` is an
injective topological homomorphism into a polynormable space `F₁` and `E₂` is nuclear over
`[RCLike 𝕜]`, then `map u (id 𝕜 E₂)` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_id_right
    {u : E₁ →L[𝕜] F₁} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map u (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap := by
  let T := map u (ContinuousLinearMap.id 𝕜 E₂)
  let famSrc : SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 E₁ E₂) _ :=
    fun pq : {p : Seminorm 𝕜 E₁ // Continuous p} × {r : Seminorm 𝕜 E₂ // Continuous r} ↦
      seminorm pq.1.2 pq.2.2
  let famDst : SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 F₁ E₂) _ :=
    fun qr : {q : Seminorm 𝕜 F₁ // Continuous q} × {r : Seminorm 𝕜 E₂ // Continuous r} ↦
      seminorm qr.1.2 qr.2.2
  have hws_comp : WithSeminorms (SeminormFamily.comp famDst T.toLinearMap) := by
    refine ((ProjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famSrc).congr ?_ ?_
    · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      have hqu : Continuous (q.comp u.toLinearMap) := hq.comp u.continuous
      refine ⟨{(⟨q.comp u.toLinearMap, hqu⟩, ⟨r, hr⟩)}, 1, fun z ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]; change seminorm hq hr (T z) ≤ seminorm hqu hr z
      simpa only [one_mul] using seminorm_map_le (p₁ := q.comp u.toLinearMap) (p₂ := q) hqu hq
        hr hr (f := u) (g := ContinuousLinearMap.id 𝕜 E₂) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) z
    · rintro ⟨⟨p, hp⟩, ⟨r, hr⟩⟩
      obtain ⟨q, hq, hp_le⟩ := Seminorm.exists_le_comp_of_isInducing hp hu.isEmbedding.isInducing
      obtain ⟨r', hr', _, C, hC, hpi⟩ :=
        projectiveTensor_le_mul_injectiveTensor_right (q.comp u.toLinearMap) hr
      refine ⟨{(⟨q, hq⟩, ⟨r', hr'⟩)}, C.toNNReal, fun z ↦ ?_⟩
      rw [Finset.sup_singleton]; change seminorm hp hr z ≤ (C.toNNReal : ℝ) * seminorm hq hr' (T z)
      rw [Real.coe_toNNReal C hC]
      induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_le (continuous_seminorm hp hr)
                (continuous_const.mul ((continuous_seminorm hq hr').comp T.continuous))
      | ih a =>
        rw [map_coe, seminorm_coe, seminorm_coe, ProjectiveTensor.map_apply]
        calc (p.projectiveTensor r) a.toTensorProduct
            ≤ ((q.comp u.toLinearMap).projectiveTensor r) a.toTensorProduct :=
              Seminorm.projectiveTensor_mono hp_le le_rfl a.toTensorProduct
          _ ≤ C * ((q.comp u.toLinearMap).injectiveTensor r') a.toTensorProduct := hpi _
          _ ≤ C * (q.injectiveTensor r')
                (TensorProduct.map u.toLinearMap LinearMap.id a.toTensorProduct) :=
              mul_le_mul_of_nonneg_left (injectiveTensor_comp_le_map_id u.toLinearMap q r' _) hC
          _ ≤ C * (q.projectiveTensor r')
                (TensorProduct.map u.toLinearMap LinearMap.id a.toTensorProduct) :=
              mul_le_mul_of_nonneg_left (Seminorm.injectiveTensor_le_projectiveTensor q r' _) hC
  have hind : Topology.IsInducing T := (LinearMap.isInducing_iff_withSeminorms_comp
    ((ProjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famDst)
    T.toLinearMap).mpr hws_comp
  exact ⟨T.continuous, ⟨hind, hind.injective⟩⟩

/-- Closed-range corollary of `isInjectiveTopologicalHomomorphism_map_id_right`. -/
theorem isClosed_range_map_id_right
    {u : E₁ →L[𝕜] F₁} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    IsClosed (Set.range (map u (ContinuousLinearMap.id 𝕜 E₂))) :=
  (isInjectiveTopologicalHomomorphism_map_id_right hu).isClosed_range_of_completeSpace

/-- Submodule inclusion `map S.subtypeL (id 𝕜 E₂)` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_subtypeL_id_right (S : Submodule 𝕜 F₁) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map S.subtypeL (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap :=
  isInjectiveTopologicalHomomorphism_map_id_right ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

/-- `Set.range (map S.subtypeL (id 𝕜 E₂))` is closed in `CompletedProjectiveTensor 𝕜 F₁ E₂`. -/
theorem isClosed_range_map_subtypeL_id_right (S : Submodule 𝕜 F₁) :
    IsClosed (Set.range (map S.subtypeL (ContinuousLinearMap.id 𝕜 E₂))) :=
  isClosed_range_map_id_right ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

end RightNuclearEmbedding

section LeftNuclearEmbedding

variable {𝕜 E₁ E₂ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsNuclearSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]

/-- **Grothendieck embedding permanence (left nuclear factor)**: symmetric form via `commCLE`. -/
theorem isInjectiveTopologicalHomomorphism_map_id_left
    {v : E₂ →L[𝕜] F₂} (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map (ContinuousLinearMap.id 𝕜 E₁) v).toLinearMap := by
  rw [map_eq_commCLE_comp_map]
  exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
    ⟨(commCLE 𝕜 F₂ E₁).continuous, (commCLE 𝕜 F₂ E₁).toHomeomorph.isEmbedding⟩
    ((isInjectiveTopologicalHomomorphism_map_id_right hv).comp
      ⟨(commCLE 𝕜 E₁ E₂).continuous, (commCLE 𝕜 E₁ E₂).toHomeomorph.isEmbedding⟩)

/-- Symmetric closed-range corollary for `map (id 𝕜 E₁) v`. -/
theorem isClosed_range_map_id_left
    {v : E₂ →L[𝕜] F₂} (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    IsClosed (Set.range (map (ContinuousLinearMap.id 𝕜 E₁) v)) :=
  (isInjectiveTopologicalHomomorphism_map_id_left hv).isClosed_range_of_completeSpace

/-- Symmetric subspace embedding for `map (id 𝕜 E₁) S.subtypeL`. -/
theorem isInjectiveTopologicalHomomorphism_map_id_left_subtypeL (S : Submodule 𝕜 F₂) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map (ContinuousLinearMap.id 𝕜 E₁) S.subtypeL).toLinearMap :=
  isInjectiveTopologicalHomomorphism_map_id_left ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

/-- `Set.range (map (id 𝕜 E₁) S.subtypeL)` is closed in `CompletedProjectiveTensor 𝕜 E₁ F₂`. -/
theorem isClosed_range_map_id_left_subtypeL (S : Submodule 𝕜 F₂) :
    IsClosed (Set.range (map (ContinuousLinearMap.id 𝕜 E₁) S.subtypeL)) :=
  isClosed_range_map_id_left ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

end LeftNuclearEmbedding

/-! ### Section 3: Nuclear slice characterization, injectivity preservation, and partial kernels -/

private lemma exists_finiteRank_nuclear_approx
    {𝕜 E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [IsNuclearSpace 𝕜 E₂]
    {q : Seminorm 𝕜 E₂} (hq : Continuous q) :
    ∃ (r : Seminorm 𝕜 E₂) (_ : Continuous r),
      ∀ δ > 0, ∃ (N : ℕ) (ψ : Fin N → StrongDual 𝕜 E₂) (e : Fin N → E₂),
        ∀ w : E₂, q (w - ∑ i : Fin N, ψ i w • e i) ≤ δ * r w := by
  obtain ⟨r, hr, hqr, hnuc⟩ := (‹IsNuclearSpace 𝕜 E₂›).exists_le_mem_nuclearOperators q hq
  obtain ⟨f, y, hfy, hT⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnuc
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  let η : ℝ := δ / 2; have hη : 0 < η := half_pos hδ
  choose e he using (show ∀ n : ℕ, ∃ e : E₂,
      ‖q.toLocalCompletion e - y n‖ < η * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1) from fun n ↦ by
    obtain ⟨e, he⟩ := Metric.denseRange_iff.mp q.denseRange_toLocalCompletion (y n)
      (η * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1)) (by positivity)
    exact ⟨e, by simpa only [dist_eq_norm, norm_sub_rev] using he⟩)
  have hgeom : ∀ N : ℕ, ∑ n ∈ Finset.range N, η * (1 / 2 : ℝ) ^ (n + 1) ≤ η := fun N ↦ by
    have hsum : Summable (fun n : ℕ ↦ η * (1 / 2 : ℝ) ^ (n + 1)) := by
      simpa only [pow_succ', ← mul_assoc] using
        (summable_nat_add_iff 1).mpr (summable_geometric_two.mul_left η)
    refine (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq ?_
    simp_rw [pow_succ]; rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_sum_nat_add (fun n ↦ ‖f n‖ * ‖y n‖)).eventually (Iio_mem_nhds hη))
  let ψ : Fin N → StrongDual 𝕜 E₂ := fun i ↦
    ⟨(f i).toLinearMap.comp r.toLocalCompletion,
      (f i).continuous.comp (r.continuous_toLocalCompletion hr)⟩
  refine ⟨N, ψ, fun i ↦ e i, fun w ↦ ?_⟩
  let rw0 := r.toLocalCompletion w
  have htail_has : HasSum (fun k ↦ f (k + N) rw0 • y (k + N))
      (q.toLocalCompletion w - ∑ n ∈ Finset.range N, f n rw0 • y n) := by
    have hhas := hT rw0; rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion] at hhas
    exact (hasSum_nat_add_iff' N).mpr hhas
  have hterm_le : ∀ k, ‖f (k + N) rw0 • y (k + N)‖ ≤ (‖f (k + N)‖ * ‖y (k + N)‖) * r w := fun k ↦ by
    rw [norm_smul, mul_right_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [rw0, Seminorm.norm_toLocalCompletion] using (f (k + N)).le_opNorm rw0
  have htail_sum : Summable (fun k ↦ ‖f (k + N) rw0 • y (k + N)‖) :=
    (((summable_nat_add_iff N).mpr hfy).mul_right (r w)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_le
  have h1 : ‖q.toLocalCompletion w - ∑ n ∈ Finset.range N, f n rw0 • y n‖ ≤ η * r w :=
    calc _ = ‖∑' k, f (k + N) rw0 • y (k + N)‖ := by rw [htail_has.tsum_eq]
      _ ≤ ∑' k, ‖f (k + N) rw0 • y (k + N)‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' k, (‖f (k + N)‖ * ‖y (k + N)‖) * r w :=
          htail_sum.tsum_le_tsum hterm_le (((summable_nat_add_iff N).mpr hfy).mul_right (r w))
      _ = (∑' k, ‖f (k + N)‖ * ‖y (k + N)‖) * r w := tsum_mul_right
      _ ≤ η * r w := mul_le_mul_of_nonneg_right (hN N le_rfl).le (apply_nonneg r w)
  have h2 : ‖∑ n ∈ Finset.range N, f n rw0 • y n -
      ∑ n ∈ Finset.range N, f n rw0 • q.toLocalCompletion (e n)‖ ≤ η * r w := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hgeom N) (apply_nonneg r w)))
    rw [← smul_sub, norm_smul, norm_sub_rev]
    have hf_le : ‖f n rw0‖ ≤ ‖f n‖ * r w := by
      simpa only [rw0, Seminorm.norm_toLocalCompletion] using (f n).le_opNorm rw0
    refine (mul_le_mul hf_le (he n).le (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (f n), apply_nonneg r w,
      show (0 : ℝ) ≤ η * (1 / 2 : ℝ) ^ (n + 1) by positivity]
  have hsum_eq : q.toLocalCompletion (∑ i : Fin N, ψ i w • e i) =
      ∑ n ∈ Finset.range N, f n rw0 • q.toLocalCompletion (e n) := by
    rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun n ↦ f n rw0 • q.toLocalCompletion (e n))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ψ, rw0]
  rw [← Seminorm.norm_toLocalCompletion q, map_sub, hsum_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Finset.range N, f n rw0 • y n) _).trans
    ((add_le_add h1 h2).trans_eq (by dsimp [η]; ring))

private lemma map_id_sum_smulRight {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul 𝕜 E₂]
    {N : ℕ} (ψ : Fin N → StrongDual 𝕜 E₂) (e : Fin N → E₂)
    (u : CompletedProjectiveTensor 𝕜 E₁ E₂) :
    map (ContinuousLinearMap.id 𝕜 E₁) (∑ i : Fin N, (ψ i).smulRight (e i)) u =
      ∑ i : Fin N, tmul 𝕜 E₁ E₂ (contractRight (ψ i) u) (e i) := by
  have := hE₁.isUniformAddGroup
  let tmulL : Fin N → E₁ →L[𝕜] CompletedProjectiveTensor 𝕜 E₁ E₂ := fun i ↦
    ⟨⟨⟨fun x ↦ tmul 𝕜 E₁ E₂ x (e i), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
      continuous_tmul.comp (continuous_id.prodMk continuous_const)⟩
  have hclm : map (ContinuousLinearMap.id 𝕜 E₁) (∑ i : Fin N, (ψ i).smulRight (e i)) =
      ∑ i : Fin N, (tmulL i).comp (contractRight (ψ i)) := continuousLinearMap_ext fun x y ↦ by
    rw [map_tmul, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply, map_sum,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, map_smul, ContinuousLinearMap.comp_apply,
      contractRight_tmul]; simp [tmulL]
  simpa [tmulL] using DFunLike.congr_fun hclm u

private lemma mem_range_map_id_left_iff_commCLE {𝕜 E F G : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (g : G →L[𝕜] F) (u : CompletedProjectiveTensor 𝕜 E F) :
    u ∈ LinearMap.range (map (ContinuousLinearMap.id 𝕜 E) g).toLinearMap ↔
      commCLE 𝕜 E F u ∈ LinearMap.range (map g (ContinuousLinearMap.id 𝕜 E)).toLinearMap := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨commCLE 𝕜 E G w, (commCLE_map (ContinuousLinearMap.id 𝕜 E) g w).symm⟩
  · rintro ⟨w, hw⟩; refine ⟨commCLE 𝕜 G E w, (commCLE 𝕜 E F).injective ?_⟩
    change commCLE 𝕜 E F (map (ContinuousLinearMap.id 𝕜 E) g (commCLE 𝕜 G E w)) = commCLE 𝕜 E F u
    rw [commCLE_map, show commCLE 𝕜 E G (commCLE 𝕜 G E w) = w from
      (commCLE 𝕜 G E).symm_apply_apply w]; exact hw

section RightNuclearSlice

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
  [IsNuclearSpace 𝕜 E₂]

/-- **Nuclear slice lemma**: if `E₁` is Fréchet, `E₂` is polynormable and nuclear over
`[RCLike 𝕜]`, `K ≤ E₁` is a submodule, and `∀ ψ : StrongDual 𝕜 E₂, contractRight ψ u ∈ K`, then
`u ∈ LinearMap.range (map K.subtypeL (id 𝕜 E₂)).toLinearMap`. -/
theorem mem_range_map_subtypeL_id_right_of_forall_contractRight_mem
    (K : Submodule 𝕜 E₁) {u : CompletedProjectiveTensor 𝕜 E₁ E₂}
    (hu : ∀ ψ : StrongDual 𝕜 E₂, contractRight ψ u ∈ K) :
    u ∈ LinearMap.range (map K.subtypeL (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap := by
  have := hE₁.isUniformAddGroup; have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₂
  have := (PolynormableSpace.withSeminorms 𝕜 E₂).continuousSMul
  change u ∈ Set.range (map K.subtypeL (ContinuousLinearMap.id 𝕜 E₂))
  rw [← (isClosed_range_map_subtypeL_id_right (E₂ := E₂) K).closure_eq, mem_closure_iff_nhds]
  intro U hU
  let fam : SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 E₁ E₂) _ :=
    fun pq : {p : Seminorm 𝕜 E₁ // Continuous p} × {q : Seminorm 𝕜 E₂ // Continuous q} ↦
      seminorm pq.1.2 pq.2.2
  obtain ⟨⟨s, ε⟩, hε, hsU⟩ := ((ProjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion :
      WithSeminorms fam).hasBasis_zero_ball.mem_iff.mp
    ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU))
  let p : Seminorm 𝕜 E₁ := s.sup fun pq ↦ pq.1.1; let q : Seminorm 𝕜 E₂ := s.sup fun pq ↦ pq.2.1
  have hp : Continuous p := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2
  have hq : Continuous q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
  obtain ⟨r, hr, happrox⟩ := exists_finiteRank_nuclear_approx hq
  let M : ℝ := seminorm hp hr u; have hM : 0 ≤ M := apply_nonneg _ u
  let δ : ℝ := ε / (2 * (M + 1))
  obtain ⟨N, ψ, e, hN_le⟩ := happrox δ (by positivity)
  let S : E₂ →L[𝕜] E₂ := ∑ i : Fin N, (ψ i).smulRight (e i)
  let wK := ∑ i : Fin N, tmul 𝕜 K E₂ ⟨contractRight (ψ i) u, hu (ψ i)⟩ (e i)
  let v := map K.subtypeL (ContinuousLinearMap.id 𝕜 E₂) wK
  have hv_eq : v = map (ContinuousLinearMap.id 𝕜 E₁) S u := by
    rw [map_id_sum_smulRight]; simp [v, wK, map_sum]
  have hdiff : u - v = map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 E₂ - S) u := by
    rw [show map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 E₂ - S) =
        ContinuousLinearMap.id 𝕜 _ - map (ContinuousLinearMap.id 𝕜 E₁) S from
          continuousLinearMap_ext fun _ _ ↦ by
            simp only [sub_apply, ContinuousLinearMap.id_apply, map_tmul, map_sub],
      sub_apply, ContinuousLinearMap.id_apply, hv_eq]
  have hbound : seminorm hp hq (v - u) < ε := by
    rw [← map_neg_eq_map, neg_sub, hdiff]
    have hle := seminorm_map_le hp hp hr hq (f := ContinuousLinearMap.id 𝕜 E₁)
      (g := ContinuousLinearMap.id 𝕜 E₂ - S) (C₁ := 1) (C₂ := δ) (fun _ ↦ by simp)
      (fun w ↦ by simpa [S, sub_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply] using hN_le w) u
    rw [one_mul] at hle
    have h1 : δ * M < δ * (2 * (M + 1)) := by nlinarith [show 0 < δ by positivity]
    rw [div_mul_cancel₀ ε (by positivity : 2 * (M + 1) ≠ 0)] at h1; exact hle.trans_lt h1
  refine ⟨v, ?_, ⟨wK, rfl⟩⟩
  refine by simpa [sub_add_cancel] using hsU (show v - u ∈ (s.sup fam).ball 0 ε by
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hε fun pq hpq ↦ (seminorm_mono pq.1.2 hp pq.2.2 hq
      (Finset.le_sup (f := fun pq : {p : Seminorm 𝕜 E₁ // Continuous p} ×
        {q : Seminorm 𝕜 E₂ // Continuous q} ↦ pq.1.1) hpq)
      (Finset.le_sup (f := fun pq : {p : Seminorm 𝕜 E₁ // Continuous p} ×
        {q : Seminorm 𝕜 E₂ // Continuous q} ↦ pq.2.1) hpq) (v - u)).trans_lt hbound)

/-- **Full nuclear slice characterization (right nuclear factor)**: for a closed submodule
`K ≤ E₁` of a Fréchet space `E₁` and a polynormable nuclear space `E₂`,
`u ∈ range (map K.subtypeL id)` iff `contractRight ψ u ∈ K` for all `ψ : StrongDual 𝕜 E₂`. -/
theorem mem_range_map_subtypeL_id_right_iff
    {K : Submodule 𝕜 E₁} (hK : IsClosed (K : Set E₁)) (u : CompletedProjectiveTensor 𝕜 E₁ E₂) :
    u ∈ LinearMap.range (map K.subtypeL (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap ↔
      ∀ ψ : StrongDual 𝕜 E₂, contractRight ψ u ∈ K := by
  refine ⟨?_, mem_range_map_subtypeL_id_right_of_forall_contractRight_mem K⟩
  rintro ⟨w, rfl⟩ ψ; have _ : IsFrechetSpace 𝕜 K := hE₁.submodule_of_isClosed hK
  change contractRight ψ (map K.subtypeL (ContinuousLinearMap.id 𝕜 E₂) w) ∈ K
  rw [← map_contractRight]; exact (contractRight ψ w).2

/-- **Partial kernel theorem (right nuclear factor)**: for any continuous linear map
`A₁ : E₁ →L[𝕜] F₁` between Fréchet spaces and any polynormable nuclear space `E₂`,
`ker (map A₁ id) = range (map (ker A₁).subtypeL id)`. -/
theorem ker_map_id_right {F₁ : Type*}
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [IsFrechetSpace 𝕜 F₁] (A₁ : E₁ →L[𝕜] F₁) :
    LinearMap.ker (map A₁ (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap =
      LinearMap.range (map (LinearMap.ker A₁.toLinearMap).subtypeL
        (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap := by
  ext u; constructor
  · intro hu
    refine mem_range_map_subtypeL_id_right_of_forall_contractRight_mem _ fun ψ ↦ ?_
    change A₁ (contractRight ψ u) = 0
    rw [map_contractRight, show map A₁ (ContinuousLinearMap.id 𝕜 E₂) u = 0 from hu, map_zero]
  · rintro ⟨w, rfl⟩
    exact DFunLike.congr_fun
      (show (map A₁ (ContinuousLinearMap.id 𝕜 E₂)).comp
        (map (LinearMap.ker A₁.toLinearMap).subtypeL (ContinuousLinearMap.id 𝕜 E₂)) = 0 by
        rw [← map_comp, show A₁.comp (LinearMap.ker A₁.toLinearMap).subtypeL = 0 by
          ext ⟨_, hx⟩; exact hx, map_zero_left]) w

/-- **Injectivity preservation (right nuclear factor)**: if `A₁ : E₁ →L[𝕜] F₁` is injective
between Fréchet spaces (without assuming closed range) and `E₂` is polynormable and nuclear,
then `map A₁ (id 𝕜 E₂)` is injective. -/
theorem injective_map_id_right {F₁ : Type*}
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [IsFrechetSpace 𝕜 F₁]
    {A₁ : E₁ →L[𝕜] F₁} (hA₁ : Function.Injective A₁) :
    Function.Injective (map A₁ (ContinuousLinearMap.id 𝕜 E₂)) := by
  change Function.Injective (map A₁ (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap
  rw [← LinearMap.ker_eq_bot, ker_map_id_right, eq_bot_iff]; rintro _ ⟨w, rfl⟩
  change map (LinearMap.ker A₁.toLinearMap).subtypeL (ContinuousLinearMap.id 𝕜 E₂) w = 0
  rw [show (LinearMap.ker A₁.toLinearMap).subtypeL = 0 by
      ext ⟨_, hx⟩; exact hA₁ (by simpa using hx), map_zero_left, zero_apply]

end RightNuclearSlice

section LeftNuclearSlice

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [PolynormableSpace 𝕜 E₁]
  [IsNuclearSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [IsFrechetSpace 𝕜 E₂]

/-- **Full nuclear slice characterization (left nuclear factor)**: symmetric form via `commCLE`. -/
theorem mem_range_map_id_left_subtypeL_iff
    {L : Submodule 𝕜 E₂} (hL : IsClosed (L : Set E₂)) (u : CompletedProjectiveTensor 𝕜 E₁ E₂) :
    u ∈ LinearMap.range (map (ContinuousLinearMap.id 𝕜 E₁) L.subtypeL).toLinearMap ↔
      ∀ φ : StrongDual 𝕜 E₁, contractLeft φ u ∈ L := by
  rw [mem_range_map_id_left_iff_commCLE, mem_range_map_subtypeL_id_right_iff hL]
  exact forall_congr' fun φ ↦ by
    rw [contractRight_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      show commCLE 𝕜 E₂ E₁ (commCLE 𝕜 E₁ E₂ u) = u from (commCLE 𝕜 E₁ E₂).symm_apply_apply u]

/-- **Partial kernel theorem (left nuclear factor)**: symmetric counterpart via `commCLE`. -/
theorem ker_map_id_left {F₂ : Type*}
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [IsFrechetSpace 𝕜 F₂] (A₂ : E₂ →L[𝕜] F₂) :
    LinearMap.ker (map (ContinuousLinearMap.id 𝕜 E₁) A₂).toLinearMap =
      LinearMap.range (map (ContinuousLinearMap.id 𝕜 E₁)
        (LinearMap.ker A₂.toLinearMap).subtypeL).toLinearMap := by
  ext u; rw [mem_range_map_id_left_iff_commCLE]
  change map (ContinuousLinearMap.id 𝕜 E₁) A₂ u = 0 ↔ _
  rw [← (commCLE 𝕜 E₁ F₂).map_eq_zero_iff, commCLE_map]
  exact SetLike.ext_iff.mp (ker_map_id_right (E₂ := E₁) A₂) (commCLE 𝕜 E₁ E₂ u)

/-- **Injectivity preservation (left nuclear factor)**: symmetric counterpart via `commCLE`. -/
theorem injective_map_id_left {F₂ : Type*}
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [IsFrechetSpace 𝕜 F₂]
    {A₂ : E₂ →L[𝕜] F₂} (hA₂ : Function.Injective A₂) :
    Function.Injective (map (ContinuousLinearMap.id 𝕜 E₁) A₂) := by
  rw [map_eq_commCLE_comp_map]
  exact (commCLE 𝕜 F₂ E₁).injective.comp
    ((injective_map_id_right hA₂).comp (commCLE 𝕜 E₁ E₂).injective)

end LeftNuclearSlice

/-! ### Section 4: Surjectivity of `q ⊗̂_π id` for Fréchet surjections -/

private lemma cauchySeq_sum_range_of_seminorm_lt_half_pow
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    {P : ℕ → Seminorm 𝕜 E} (hP_ws : WithSeminorms P) (hP_mono : Monotone P)
    {xseq : ℕ → E} (hx : ∀ k, k ≠ 0 → P k (xseq k) < (1 / 2 : ℝ) ^ k) :
    CauchySeq (fun N ↦ ∑ k ∈ Finset.range N, xseq k) := by
  have hbasis : (𝓤 E).HasBasis (fun sr : Finset ℕ × ℝ ↦ 0 < sr.2)
      (fun sr ↦ {ab | ab.2 - ab.1 ∈ (sr.1.sup P).ball 0 sr.2}) := by
    rw [uniformity_eq_comap_nhds_zero]; exact hP_ws.hasBasis_zero_ball.comap _
  rw [hbasis.cauchySeq_iff]; rintro ⟨fs, ε⟩ hε
  let m₀ : ℕ := max (fs.sup id) 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_sum_nat_add (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)).eventually (Iio_mem_nhds hε))
  refine ⟨max N₀ m₀, fun a ha b hb ↦ ?_⟩
  change (∑ k ∈ Finset.range b, xseq k) - (∑ k ∈ Finset.range a, xseq k) ∈ (fs.sup P).ball 0 ε
  rw [Seminorm.mem_ball_zero]; refine Seminorm.finset_sup_apply_lt hε fun i hi ↦ ?_
  have hi_le : i ≤ m₀ := (Finset.le_sup (f := id) hi).trans (le_max_left _ _)
  have hdiff : ∀ u v : ℕ, max N₀ m₀ ≤ u → u ≤ v →
      P i ((∑ k ∈ Finset.range v, xseq k) - ∑ k ∈ Finset.range u, xseq k) < ε := fun u v hu huv ↦ by
    rw [(eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico xseq huv)).symm]
    calc P i (∑ k ∈ Finset.Ico u v, xseq k)
        ≤ ∑ k ∈ Finset.Ico u v, P i (xseq k) := by
          induction Finset.Ico u v using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (map_add_le_add (P i) _ _).trans (add_le_add_right ih _)
      _ ≤ ∑ k ∈ Finset.Ico u v, (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k hk ↦ by
          have hk_ge : m₀ ≤ k := (le_max_right N₀ m₀).trans (hu.trans (Finset.mem_Ico.mp hk).1)
          exact (hP_mono (hi_le.trans hk_ge) (xseq k)).trans (hx k (by omega)).le
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N₀) := by
          have hN₀_le_u : N₀ ≤ u := (le_max_left N₀ m₀).trans hu
          have hre : ∑ k ∈ Finset.Ico u v, (1 / 2 : ℝ) ^ k =
              ∑ j ∈ Finset.Ico (u - N₀) (v - N₀), (1 / 2 : ℝ) ^ (j + N₀) :=
            (Finset.sum_bij (fun j _ ↦ j + N₀)
              (fun _ hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
              (fun k hk ↦ by
                rw [Finset.mem_Ico] at hk; exact ⟨k - N₀, by rw [Finset.mem_Ico]; omega, by omega⟩)
              fun _ _ ↦ rfl).symm
          rw [hre]
          exact ((summable_nat_add_iff N₀).mpr summable_geometric_two).sum_le_tsum _
            fun _ _ ↦ by positivity
      _ < ε := hN₀ N₀ le_rfl
  rcases le_total a b with hab | hba
  · exact hdiff a b ha hab
  · rw [← map_neg_eq_map, neg_sub]; exact hdiff b a hb hba

private lemma isOpenMap_of_surjective_frechet {𝕜 E₁ F₁ : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
    (q : E₁ →L[𝕜] F₁) (hq : Function.Surjective q) : IsOpenMap q := by
  have := hE₁.isUniformAddGroup; have := hE₁.firstCountableTopology
  have := hE₁.t2Space; have := hE₁.completeSpace
  have := hF₁.isUniformAddGroup; have := hF₁.firstCountableTopology
  have := hF₁.t2Space; have := hF₁.baireSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E₁).continuousSMul
  have := (PolynormableSpace.withSeminorms 𝕜 F₁).continuousSMul
  let _ : Module ℝ E₁ := Module.restrictScalars ℝ 𝕜 E₁
  let _ : Module ℝ F₁ := Module.restrictScalars ℝ 𝕜 F₁
  have _ : IsScalarTower ℝ 𝕜 E₁ := IsScalarTower.restrictScalars ℝ 𝕜 E₁
  have _ : IsScalarTower ℝ 𝕜 F₁ := IsScalarTower.restrictScalars ℝ 𝕜 F₁
  have _ : LocallyConvexSpace ℝ E₁ := hE₁.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E₁ := WebbedSpace.of_complete_firstCountable_polynormable
  exact q.isOpenMap_of_webbedSpace hq

private lemma exists_approx_lift_of_ball_subset
    {𝕜 E₁ F₁ E₂ : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] {q : E₁ →L[𝕜] F₁}
    {p : Seminorm 𝕜 E₁} (hp : Continuous p) {s : Seminorm 𝕜 F₁} (hs : Continuous s)
    {r : Seminorm 𝕜 E₂} (hr : Continuous r)
    {s' : Seminorm 𝕜 F₁} (hs' : Continuous s') {r' : Seminorm 𝕜 E₂} (hr' : Continuous r')
    {δ : ℝ} (hδ : 0 < δ) (hball : s.ball 0 δ ⊆ q '' (p.ball 0 1))
    {y : CompletedProjectiveTensor 𝕜 F₁ E₂} (hy : seminorm hs hr y < δ) {η : ℝ} (hη : 0 < η) :
    ∃ x : CompletedProjectiveTensor 𝕜 E₁ E₂,
      seminorm hp hr x < 1 ∧
        seminorm hs' hr' (y - map q (ContinuousLinearMap.id 𝕜 E₂) x) < η := by
  have hU₁ : IsOpen {z | seminorm hs hr z < δ} :=
    isOpen_lt (continuous_seminorm hs hr) continuous_const
  have hU₂ : IsOpen {z | seminorm hs' hr' (y - z) < η} :=
    isOpen_lt ((continuous_seminorm hs' hr').comp (continuous_const.sub continuous_id))
      continuous_const
  obtain ⟨y₀, hy₀₁, hy₀₂⟩ :=
    (UniformSpace.Completion.denseRange_coe (α := ProjectiveTensor 𝕜 F₁ E₂)).mem_nhds
      ((hU₁.inter hU₂).mem_nhds ⟨hy, by simp [hη]⟩)
  change seminorm hs hr (y₀ : CompletedProjectiveTensor 𝕜 F₁ E₂) < δ at hy₀₁
  rw [seminorm_coe] at hy₀₁
  obtain ⟨n, b, c, hbc, hsum⟩ := Seminorm.exists_sum_tmul_eq_of_projectiveTensor_lt hy₀₁
  have hlift_pt : ∀ (v : F₁) (ρ : ℝ), 0 < ρ →
      ∃ a : E₁, q a = v ∧ p a < (s v + ρ) / δ := fun v ρ hρ ↦ by
    let t : ℝ := (s v + ρ) / δ
    have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos (apply_nonneg s v) hρ) hδ
    obtain ⟨a', ha'_ball, ha'_eq⟩ := hball (show (t : 𝕜)⁻¹ • v ∈ s.ball 0 δ by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht,
        inv_mul_lt_iff₀ ht, div_mul_cancel₀ _ hδ.ne']; linarith)
    rw [Seminorm.mem_ball_zero] at ha'_ball
    refine ⟨(t : 𝕜) • a', by rw [map_smul, ha'_eq, smul_inv_smul₀ (by exact_mod_cast ht.ne')], ?_⟩
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left ha'_ball ht).trans_eq (mul_one t)
  let gap : ℝ := δ - ∑ i : Fin n, s (b i) * r (c i); have hgap : 0 < gap := sub_pos.mpr hsum
  choose a ha_q ha_p using fun i : Fin n ↦
    hlift_pt (b i) (gap / (2 * ((n : ℝ) + 1) * (r (c i) + 1))) (by positivity)
  let x₀ : ProjectiveTensor 𝕜 E₁ E₂ := ⟨∑ i : Fin n, a i ⊗ₜ[𝕜] c i⟩
  refine ⟨(x₀ : CompletedProjectiveTensor 𝕜 E₁ E₂), ?_, ?_⟩
  · rw [seminorm_coe]
    have hterm : ∀ i : Fin n, p (a i) * r (c i) ≤
        (s (b i) * r (c i) + gap / (2 * ((n : ℝ) + 1))) / δ := fun i ↦ by
      have h2 : gap / (2 * ((n : ℝ) + 1) * (r (c i) + 1)) * r (c i) ≤
          gap / (2 * ((n : ℝ) + 1)) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [apply_nonneg r (c i)]
      refine (mul_le_mul_of_nonneg_right (ha_p i).le (apply_nonneg r (c i))).trans ?_
      rw [div_mul_eq_mul_div, add_mul]
      exact div_le_div_of_nonneg_right (add_le_add_right h2 _) hδ.le
    have hsum_le : ∑ i : Fin n, p (a i) * r (c i) ≤
        (∑ i : Fin n, s (b i) * r (c i) + gap / 2) / δ := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      refine div_le_div_of_nonneg_right (add_le_add_right ?_ _) hδ.le
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact ((Seminorm.projectiveTensor_le_sum p r Finset.univ a c rfl).trans hsum_le).trans_lt
      ((div_lt_one hδ).mpr (by dsimp [gap]; linarith))
  · rw [show map q (ContinuousLinearMap.id 𝕜 E₂) (x₀ : CompletedProjectiveTensor 𝕜 E₁ E₂) =
        (y₀ : CompletedProjectiveTensor 𝕜 F₁ E₂) by
      rw [map_coe]; congr 1; apply ProjectiveTensor.ext
      simpa [ProjectiveTensor.map_apply, x₀, map_sum, ha_q] using hbc]
    exact hy₀₂

section FrechetSurjectivity

variable {𝕜 E₁ F₁ E₂ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [IsFrechetSpace 𝕜 F₂]

/-- **Fréchet projective tensor surjectivity (right factor)**: if `E₁, F₁, E₂` are Fréchet spaces
over `[RCLike 𝕜]` and `q : E₁ →L[𝕜] F₁` is surjective, then `map q (id 𝕜 E₂)` is surjective. -/
theorem surjective_map_id_right {q : E₁ →L[𝕜] F₁} (hq : Function.Surjective q) :
    Function.Surjective (map q (ContinuousLinearMap.id 𝕜 E₂)) := by
  obtain ⟨p, hp_mono, hp⟩ := hE₁.exists_monotone_nat
  obtain ⟨s, hs_mono, hs⟩ := hF₁.exists_monotone_nat
  obtain ⟨r, hr_mono, hr⟩ := hE₂.exists_monotone_nat
  let P := fun k ↦ seminorm (hp.continuous_seminorm k) (hr.continuous_seminorm k)
  let Q := fun k ↦ seminorm (hs.continuous_seminorm k) (hr.continuous_seminorm k)
  have hP_ws : WithSeminorms P := hp.completedProjectiveTensor_monotone hr hp_mono hr_mono
  have hQ_ws : WithSeminorms Q := hs.completedProjectiveTensor_monotone hr hs_mono hr_mono
  have hP_mono : Monotone P := fun _ _ hk ↦ seminorm_mono _ _ _ _ (hp_mono hk) (hr_mono hk)
  have hQ_mono : Monotone Q := fun _ _ hk ↦ seminorm_mono _ _ _ _ (hs_mono hk) (hr_mono hk)
  have hball_ex : ∀ k : ℕ, ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ (s m).ball 0 δ ⊆ q '' ((p k).ball 0 1) :=
    fun k ↦ by
      have hopen : IsOpen (q '' ((p k).ball 0 1)) := isOpenMap_of_surjective_frechet q hq _ (by
        rw [Seminorm.ball_zero_eq_preimage_ball]
        exact Metric.isOpen_ball.preimage (hp.continuous_seminorm k))
      obtain ⟨⟨t, δ⟩, hδ, ht⟩ :=
        hs.hasBasis_zero_ball.mem_iff.mp (hopen.mem_nhds ⟨0, by simp, map_zero q⟩)
      refine ⟨t.sup id, δ, hδ, fun y hy ↦ ht ?_⟩
      rw [Seminorm.mem_ball_zero] at hy ⊢
      exact Seminorm.finset_sup_apply_lt hδ fun i hi ↦
        (hs_mono (Finset.le_sup (f := id) hi) y).trans_lt hy
  choose m δ hδ hball using hball_ex
  let J : ℕ → ℕ := Nat.rec (max (m 0) 0) fun k prev ↦ max (prev + 1) (max (m (k + 1)) (k + 1))
  have hJ_ge_k : ∀ k, k ≤ J k := fun k ↦ by
    cases k <;> [exact le_max_right _ _; exact (le_max_right _ _).trans (le_max_right _ _)]
  have hJ_ge_m : ∀ k, m k ≤ J k := fun k ↦ by
    cases k <;> [exact le_max_left _ _; exact (le_max_left _ _).trans (le_max_right _ _)]
  let T := map q (ContinuousLinearMap.id 𝕜 E₂)
  have hstep : ∀ (k : ℕ) (rad : ℝ) (_ : 0 < rad) (y : CompletedProjectiveTensor 𝕜 F₁ E₂)
      (_ : Q (J k) y < rad * δ k) (j' : ℕ) (η : ℝ) (_ : 0 < η),
      ∃ x : CompletedProjectiveTensor 𝕜 E₁ E₂, P k x < rad ∧ Q j' (y - T x) < η :=
    fun k rad hrad y hy j' η hη ↦ by
      have hy' : seminorm (hs.continuous_seminorm (m k)) (hr.continuous_seminorm k)
          ((rad : 𝕜)⁻¹ • y) < δ k :=
        (seminorm_mono _ _ _ _ (hs_mono (hJ_ge_m k)) (hr_mono (hJ_ge_k k)) _).trans_lt <| by
          change Q (J k) ((rad : 𝕜)⁻¹ • y) < δ k
          rwa [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hrad, inv_mul_lt_iff₀ hrad]
      obtain ⟨x', hx', hrem'⟩ := exists_approx_lift_of_ball_subset (hp.continuous_seminorm k)
        (hs.continuous_seminorm (m k)) (hr.continuous_seminorm k) (hs.continuous_seminorm j')
        (hr.continuous_seminorm j') (hδ k) (hball k) hy' (div_pos hη hrad)
      refine ⟨(rad : 𝕜) • x', ?_, ?_⟩
      · rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hrad]
        exact (mul_lt_mul_of_pos_left hx' hrad).trans_eq (mul_one rad)
      · rw [show y - T ((rad : 𝕜) • x') = (rad : 𝕜) • ((rad : 𝕜)⁻¹ • y - T x') by
          rw [map_smul, smul_sub, smul_inv_smul₀ (by exact_mod_cast hrad.ne')],
          map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hrad]
        exact (mul_lt_mul_of_pos_left hrem' hrad).trans_eq (mul_div_cancel₀ η hrad.ne')
  intro y
  let R : ℝ := Q (J 0) y + 1; have hR : 0 < R := by linarith [apply_nonneg (Q (J 0)) y]
  let rad : ℕ → ℝ := fun k ↦ if k = 0 then R / δ 0 else (1 / 2 : ℝ) ^ k
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ by
    dsimp only [rad]; split_ifs <;> [exact div_pos hR (hδ 0); positivity]
  let State := fun k : ℕ ↦ {z : CompletedProjectiveTensor 𝕜 F₁ E₂ // Q (J k) z < rad k * δ k}
  have hrec : ∀ (k : ℕ) (st : State k),
      ∃ x : CompletedProjectiveTensor 𝕜 E₁ E₂, P k x < rad k ∧
        Q (J (k + 1)) (st.1 - T x) < min (rad (k + 1) * δ (k + 1)) ((1 / 2 : ℝ) ^ (k + 1)) :=
    fun k st ↦ hstep k (rad k) (hrad_pos k) st.1 st.2 (J (k + 1)) _
      (lt_min (mul_pos (hrad_pos (k + 1)) (hδ (k + 1))) (by positivity))
  let seq : ∀ k : ℕ, State k :=
    Nat.rec ⟨y, by simp only [rad, ↓reduceIte, div_mul_cancel₀ _ (hδ 0).ne', R]; linarith⟩
      fun k prev ↦ ⟨prev.1 - T (hrec k prev).choose,
        lt_of_lt_of_le (hrec k prev).choose_spec.2 (min_le_left _ _)⟩
  let xseq : ℕ → CompletedProjectiveTensor 𝕜 E₁ E₂ := fun k ↦ (hrec k (seq k)).choose
  have hx_bound : ∀ k, k ≠ 0 → P k (xseq k) < (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    simpa only [xseq, rad, hk, ↓reduceIte] using (hrec k (seq k)).choose_spec.1
  have htele : ∀ N : ℕ, y - T (∑ k ∈ Finset.range N, xseq k) = (seq N).1 := fun N ↦ by
    induction N with
    | zero => simp [seq]
    | succ N ih => rw [Finset.sum_range_succ, map_add, ← sub_sub, ih]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_sum_range_of_seminorm_lt_half_pow hP_ws hP_mono hx_bound)
  refine ⟨x, (sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_const_nhds.sub ((T.continuous.tendsto x).comp hx)).congr htele) ?_)).symm⟩
  rw [hQ_ws.tendsto_nhds]; intro k ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds hε))
  refine eventually_atTop.mpr ⟨max M (k + 1), fun N hN ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sub_zero]
  exact (hQ_mono ((by omega : k ≤ n + 1).trans (hJ_ge_k (n + 1))) (seq (n + 1)).1).trans_lt
    ((lt_of_lt_of_le (hrec n (seq n)).choose_spec.2 (min_le_right _ _)).trans
      (hM (n + 1) ((le_max_left M (k + 1)).trans hN)))

/-- **Fréchet projective tensor surjectivity (left factor)**: symmetric form via `commCLE`. -/
theorem surjective_map_id_left {q : E₂ →L[𝕜] F₂} (hq : Function.Surjective q) :
    Function.Surjective (map (ContinuousLinearMap.id 𝕜 E₁) q) := by
  rw [map_eq_commCLE_comp_map]
  exact (commCLE 𝕜 F₂ E₁).surjective.comp
    ((surjective_map_id_right hq).comp (commCLE 𝕜 E₁ E₂).surjective)

/-- Surjectivity of `map q₁ q₂` for two continuous linear surjections between Fréchet spaces. -/
theorem surjective_map {q₁ : E₁ →L[𝕜] F₁} {q₂ : E₂ →L[𝕜] F₂}
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂) :
    Function.Surjective (map q₁ q₂) := by
  rw [show map q₁ q₂ = (map q₁ (ContinuousLinearMap.id 𝕜 F₂)).comp
    (map (ContinuousLinearMap.id 𝕜 E₁) q₂) by rw [← map_comp]; simp]
  exact (surjective_map_id_right hq₁).comp (surjective_map_id_left hq₂)

/-- Surjectivity of `map mkQL (id 𝕜 E₂)` for a closed submodule quotient of a Fréchet space. -/
theorem surjective_map_mkQL_id_right (N : Submodule 𝕜 E₁) (hN : IsClosed (N : Set E₁)) :
    let q : E₁ →L[𝕜] (E₁ ⧸ N) := ⟨N.mkQ, N.continuous_mkQ⟩
    Function.Surjective (map q (ContinuousLinearMap.id 𝕜 E₂)) := by
  have := hE₁.isUniformAddGroup; let _ := IsTopologicalAddGroup.rightUniformSpace (E₁ ⧸ N)
  have _ : IsFrechetSpace 𝕜 (E₁ ⧸ N) := IsFrechetSpace.quotient N hN
  exact surjective_map_id_right (q := ⟨N.mkQ, N.continuous_mkQ⟩) N.mkQ_surjective

/-- Symmetric quotient surjectivity `map (id 𝕜 E₁) mkQL`. -/
theorem surjective_map_id_left_mkQL (N : Submodule 𝕜 E₂) (hN : IsClosed (N : Set E₂)) :
    let q : E₂ →L[𝕜] (E₂ ⧸ N) := ⟨N.mkQ, N.continuous_mkQ⟩
    Function.Surjective (map (ContinuousLinearMap.id 𝕜 E₁) q) := by
  have := hE₂.isUniformAddGroup; let _ := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ N)
  have _ : IsFrechetSpace 𝕜 (E₂ ⧸ N) := IsFrechetSpace.quotient N hN
  exact surjective_map_id_left (q := ⟨N.mkQ, N.continuous_mkQ⟩) N.mkQ_surjective

end FrechetSurjectivity

/-! ### Section 5: Grothendieck's joint kernel theorem and nontrivial witness -/

section JointKernelTheorems

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
  [IsNuclearSpace 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂]
  [hE₂ : IsFrechetSpace 𝕜 E₂] [IsNuclearSpace 𝕜 E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [hF₂ : IsFrechetSpace 𝕜 F₂]
  [IsNuclearSpace 𝕜 F₂]

/-- **Grothendieck's joint kernel theorem**: for Fréchet spaces `E₁, E₂, F₁, F₂` over
`[RCLike 𝕜]` with `E₁, E₂, F₂` nuclear and any continuous linear maps `A₁ : E₁ →L[𝕜] F₁` and
`A₂ : E₂ →L[𝕜] F₂`, the kernel of `map A₁ A₂` equals
`range (map (ker A₁).subtypeL id) ⊔ range (map id (ker A₂).subtypeL)`. -/
theorem ker_map_eq_sup_range_ker (A₁ : E₁ →L[𝕜] F₁) (A₂ : E₂ →L[𝕜] F₂) :
    LinearMap.ker (map A₁ A₂).toLinearMap =
      LinearMap.range (map (LinearMap.ker A₁.toLinearMap).subtypeL
        (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap ⊔
      LinearMap.range (map (ContinuousLinearMap.id 𝕜 E₁)
        (LinearMap.ker A₂.toLinearMap).subtypeL).toLinearMap := by
  have := hE₁.isUniformAddGroup; have := hF₁.t2Space; have := hF₂.t2Space
  let K₁ := LinearMap.ker A₁.toLinearMap; let K₂ := LinearMap.ker A₂.toLinearMap
  have hK₁ : IsClosed (K₁ : Set E₁) := isClosed_singleton.preimage A₁.continuous
  have hK₂ : IsClosed (K₂ : Set E₂) := isClosed_singleton.preimage A₂.continuous
  have _ : IsFrechetSpace 𝕜 K₂ := hE₂.submodule_of_isClosed hK₂
  let _ := IsTopologicalAddGroup.rightUniformSpace (E₁ ⧸ K₁)
  have _ : IsFrechetSpace 𝕜 (E₁ ⧸ K₁) := IsFrechetSpace.quotient K₁ hK₁
  have _ : IsNuclearSpace 𝕜 (E₁ ⧸ K₁) := IsNuclearSpace.quotient K₁
  let q₁ : E₁ →L[𝕜] (E₁ ⧸ K₁) := ⟨K₁.mkQ, K₁.continuous_mkQ⟩
  let A₁_inj : (E₁ ⧸ K₁) →L[𝕜] F₁ :=
    ⟨K₁.liftQ A₁.toLinearMap le_rfl, K₁.isQuotientMap_mkQ.continuous_iff.mpr A₁.continuous⟩
  have hA₁_inj : Function.Injective A₁_inj := by
    change Function.Injective A₁_inj.toLinearMap
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot K₁ A₁.toLinearMap le_rfl le_rfl
  refine le_antisymm (fun u hu ↦ ?_) (sup_le ?_ ?_)
  · have hfac : map A₁ A₂ = (map A₁_inj (ContinuousLinearMap.id 𝕜 F₂)).comp
        ((map (ContinuousLinearMap.id 𝕜 (E₁ ⧸ K₁)) A₂).comp
          (map q₁ (ContinuousLinearMap.id 𝕜 E₂))) := by
      rw [← map_comp, ← map_comp]; simp [show A₁_inj.comp q₁ = A₁ by ext; rfl]
    have h2 : map (ContinuousLinearMap.id 𝕜 (E₁ ⧸ K₁)) A₂
        (map q₁ (ContinuousLinearMap.id 𝕜 E₂) u) = 0 :=
      injective_map_id_right hA₁_inj <| by
        have hu' : map A₁ A₂ u = 0 := hu; rw [hfac] at hu'; simpa using hu'
    obtain ⟨v, hv⟩ : map q₁ (ContinuousLinearMap.id 𝕜 E₂) u ∈
        LinearMap.range (map (ContinuousLinearMap.id 𝕜 (E₁ ⧸ K₁)) K₂.subtypeL).toLinearMap := by
      rw [← ker_map_id_left]; exact h2
    obtain ⟨w, hw⟩ := surjective_map_id_right (E₂ := K₂) (q := q₁) K₁.mkQ_surjective v
    let u₂ := map (ContinuousLinearMap.id 𝕜 E₁) K₂.subtypeL w
    have hdiff_ker : map q₁ (ContinuousLinearMap.id 𝕜 E₂) (u - u₂) = 0 := by
      rw [map_sub, ← hv, ← hw]
      exact sub_eq_zero.mpr <| DFunLike.congr_fun
        (show (map (ContinuousLinearMap.id 𝕜 (E₁ ⧸ K₁)) K₂.subtypeL).comp
            (map q₁ (ContinuousLinearMap.id 𝕜 K₂)) =
          (map q₁ (ContinuousLinearMap.id 𝕜 E₂)).comp
            (map (ContinuousLinearMap.id 𝕜 E₁) K₂.subtypeL) by rw [← map_comp, ← map_comp]; simp) w
    rw [← sub_add_cancel u u₂]
    exact Submodule.add_mem_sup
      (mem_range_map_subtypeL_id_right_of_forall_contractRight_mem K₁ fun ψ ↦
        (Submodule.Quotient.mk_eq_zero K₁).mp
          (show q₁ (contractRight ψ (u - u₂)) = 0 by rw [map_contractRight, hdiff_ker, map_zero]))
      ⟨w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    exact DFunLike.congr_fun
      (show (map A₁ A₂).comp (map K₁.subtypeL (ContinuousLinearMap.id 𝕜 E₂)) = 0 by
        rw [← map_comp, show A₁.comp K₁.subtypeL = 0 by ext ⟨_, hx⟩; exact hx, map_zero_left]) w
  · rintro _ ⟨w, rfl⟩
    exact DFunLike.congr_fun
      (show (map A₁ A₂).comp (map (ContinuousLinearMap.id 𝕜 E₁) K₂.subtypeL) = 0 by
        rw [← map_comp, show A₂.comp K₂.subtypeL = 0 by ext ⟨_, hy⟩; exact hy, map_zero_right]) w

/-- **Kernel-sum corollary of Grothendieck's joint kernel theorem**:
`ker (map A₁ A₂) = ker (map A₁ id) ⊔ ker (map id A₂)`. -/
theorem ker_map_eq_sup_ker (A₁ : E₁ →L[𝕜] F₁) (A₂ : E₂ →L[𝕜] F₂) :
    LinearMap.ker (map A₁ A₂).toLinearMap =
      LinearMap.ker (map A₁ (ContinuousLinearMap.id 𝕜 E₂)).toLinearMap ⊔
      LinearMap.ker (map (ContinuousLinearMap.id 𝕜 E₁) A₂).toLinearMap := by
  rw [ker_map_eq_sup_range_ker, ker_map_id_right, ker_map_id_left]

end JointKernelTheorems

/-- Positive nontrivial witness on `EuclideanSpace ℂ (Fin 2)`: the coordinate projections
`A₁ = proj 0` and `A₂ = proj 1` into `ℂ` yield a surjective tensor map `map A₁ A₂` on the
nontrivial nuclear Fréchet space `CompletedProjectiveTensor ℂ (EuclideanSpace ℂ (Fin 2))
(EuclideanSpace ℂ (Fin 2))` satisfying Grothendieck's joint kernel theorem, with a concrete
tensor splitting across both kernel summands and a non-kernel tensor. -/
theorem nuclearKernel_euclideanSpace_complex_fin_two_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    let A₁ : E →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
    let A₂ : E →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1; let e₁ : E := EuclideanSpace.single 1 1
    Nontrivial (CompletedProjectiveTensor ℂ E E) ∧ Function.Surjective (map A₁ A₂) ∧
      LinearMap.ker (map A₁ A₂).toLinearMap =
        LinearMap.ker (map A₁ (ContinuousLinearMap.id ℂ E)).toLinearMap ⊔
        LinearMap.ker (map (ContinuousLinearMap.id ℂ E) A₂).toLinearMap ∧
      tmul ℂ E E e₁ e₁ + tmul ℂ E E e₀ e₀ ∈ LinearMap.ker (map A₁ A₂).toLinearMap ∧
      tmul ℂ E E e₀ e₁ ∉ LinearMap.ker (map A₁ A₂).toLinearMap := by
  let E := EuclideanSpace ℂ (Fin 2); let A₁ : E →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let A₂ : E →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1; let e₁ : E := EuclideanSpace.single 1 1
  have _ : IsFrechetSpace ℂ E := .of_normed; have _ : IsFrechetSpace ℂ ℂ := .of_normed
  have _ : IsNuclearSpace ℂ E := .of_finiteDimensional
  have _ : IsNuclearSpace ℂ ℂ := .of_finiteDimensional
  have h10 : A₁ e₀ = 1 := by change e₀ 0 = 1; simp [e₀]
  have h11 : A₁ e₁ = 0 := by change e₁ 0 = 0; simp [e₁]
  have h20 : A₂ e₀ = 0 := by change e₀ 1 = 0; simp [e₀]
  have h21 : A₂ e₁ = 1 := by change e₁ 1 = 1; simp [e₁]
  refine ⟨(nontrivial_completedProjectiveTensor_euclideanSpace_fin_two ℂ).1,
    surjective_map (fun c ↦ ⟨c • e₀, by rw [map_smul, h10, smul_eq_mul, mul_one]⟩)
      (fun c ↦ ⟨c • e₁, by rw [map_smul, h21, smul_eq_mul, mul_one]⟩),
    ker_map_eq_sup_ker A₁ A₂, by
      change map A₁ A₂ (tmul ℂ E E e₁ e₁ + tmul ℂ E E e₀ e₀) = 0
      rw [map_add, map_tmul, map_tmul, h11, h20]; simp, fun hmem ↦ by
      have h0 : map A₁ A₂ (tmul ℂ E E e₀ e₁) = 0 := hmem; rw [map_tmul, h10, h21] at h0
      let p : Seminorm ℂ ℂ := normSeminorm ℂ ℂ
      have hval := congr_arg (seminorm (p := p) (q := p) continuous_norm continuous_norm) h0
      rw [seminorm_tmul continuous_norm continuous_norm, map_zero] at hval; simp [p] at hval⟩

end CompletedProjectiveTensor

end LocallyConvex
