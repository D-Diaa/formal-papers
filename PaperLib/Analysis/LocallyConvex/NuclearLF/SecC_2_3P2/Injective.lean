/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach

/-!
# Locally Convex Injective Tensor Products, Nuclear Coincidence, and Dual Equicontinuity

Locally convex injective tensor products `LocallyConvex.InjectiveTensor`, separated uniform
completions `LocallyConvex.CompletedInjectiveTensor`, the projective-to-injective comparison map
and Grothendieck's $\pi = \varepsilon$ isomorphism for nuclear factors, embedding permanence, and
the weak-$*$ bipolar characterization of equicontinuous subsets of `(InjectiveTensor 𝕜 E F)'`.

## Main declarations

- `Seminorm.injectiveTensor_tmul_le`, `Seminorm.injectiveTensor_map_le`,
  `Seminorm.injectiveTensor_le_of_le_smul`, `Seminorm.injectiveTensor_comm`,
  `Seminorm.injectiveTensor_le_iff_forall_strongDual`, `Seminorm.injectiveTensor_map_eq`.
- `LocallyConvex.InjectiveTensor` (`equiv`, `tmul`, `seminorm`, `withSeminorms`, `map`, `commCLE`,
  `t2Space`), `WithSeminorms.injectiveTensor`, `WithSeminorms.injectiveTensor_finsetSup`.
- `LocallyConvex.CompletedInjectiveTensor` (`tmul`, `seminorm`, `map`, `commCLE`,
  `instPolynormableSpace`, `instLocallyConvexSpace`, `continuousLinearMap_ext`).
- `LocallyConvex.ProjectiveTensor.toInjectiveTensor`, `bijective_toInjectiveTensor`,
  `equivInjectiveTensorOfNuclearLeft`, `equivInjectiveTensorOfNuclearRight`;
  `LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensor`,
  `equivCompletedInjectiveTensorOfNuclearLeft`, `equivCompletedInjectiveTensorOfNuclearRight`.
- `LocallyConvex.InjectiveTensor.isInjectiveTopologicalHomomorphism_map`,
  `isInjectiveTopologicalHomomorphism_map_subtypeL`;
  `LocallyConvex.CompletedInjectiveTensor.isInjectiveTopologicalHomomorphism_map`,
  `isInjectiveTopologicalHomomorphism_map_subtypeL`, `isClosed_range_map`,
  `isClosed_range_map_subtypeL`.
- `LocallyConvex.InjectiveTensor.dualTmul`, `dualTmul_tmul`,
  `toWeakDual_polar_closedBall_seminorm_eq`,
  `equicontinuous_strongDual_iff_exists_nhds_polar`, `equicontinuous_strongDual_iff`.

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels* (1967), Prop. 43.5 & Def. 49.1:
  comparison map $\rho : E \otimes_\pi F \to E \otimes_\varepsilon F$, nuclear coincidence
  $E \otimes_\pi F \cong E \otimes_\varepsilon F$, subspace embedding permanence, and weak-$*$
  bipolar characterization of equicontinuous subsets of $(E \otimes_\varepsilon F)'$.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Cross-seminorm lemmas on `Seminorm.injectiveTensor` -/

namespace Seminorm

section NontriviallyNormedCross

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The injective cross-seminorm of a pure tensor is at most the product of the factor
seminorms. -/
theorem injectiveTensor_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.injectiveTensor q) (x ⊗ₜ[𝕜] y) ≤ p x * q y :=
  (p.injectiveTensor_le_projectiveTensor q _).trans (p.projectiveTensor_tmul_le q x y)

/-- Functorial seminorm estimate for `TensorProduct.map` under injective cross-seminorms. -/
theorem injectiveTensor_map_le {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂} {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    {f : E₁ →ₗ[𝕜] E₂} {g : F₁ →ₗ[𝕜] F₂} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y) (z : E₁ ⊗[𝕜] F₁) :
    (p₂.injectiveTensor q₂) (TensorProduct.map f g z) ≤
      (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by
  let f' : p₁.Pre →L[𝕜] p₂.Pre :=
    (p₂.toPre.toLinearMap.comp (f.comp p₁.ofPre.toLinearMap)).mkContinuous C₁ fun x ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, norm_toPre, ofPre_apply,
        Pre.norm_def, toCarrier_toPre] using hf x.toCarrier
  let g' : q₁.Pre →L[𝕜] q₂.Pre :=
    (q₂.toPre.toLinearMap.comp (g.comp q₁.ofPre.toLinearMap)).mkContinuous C₂ fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, norm_toPre, ofPre_apply,
        Pre.norm_def, toCarrier_toPre] using hg y.toCarrier
  have hfg : TensorProduct.map f'.toLinearMap g'.toLinearMap
      (TensorProduct.congr p₁.toPre q₁.toPre z) =
        TensorProduct.congr p₂.toPre q₂.toPre (TensorProduct.map f g z) := by
    induction z with | tmul x y => simp [f', g'] | add u v hu hv => simp [hu, hv]
  have hf_norm : ‖f'‖ ≤ C₁ := LinearMap.mkContinuous_norm_le _ hC₁ _
  have hg_norm : ‖g'‖ ≤ C₂ := LinearMap.mkContinuous_norm_le _ hC₂ _
  calc (p₂.injectiveTensor q₂) (TensorProduct.map f g z)
      = TensorProduct.injectiveSeminorm 𝕜 p₂.Pre q₂.Pre
          (TensorProduct.map f'.toLinearMap g'.toLinearMap
            (TensorProduct.congr p₁.toPre q₁.toPre z)) := by rw [injectiveTensor_def, hfg]
    _ ≤ ‖f'‖ * ‖g'‖ * (p₁.injectiveTensor q₁) z :=
        TensorProduct.injectiveSeminorm_map_le f' g' (TensorProduct.congr p₁.toPre q₁.toPre z)
    _ ≤ (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by gcongr

/-- Scalar-domination monotonicity of `Seminorm.injectiveTensor`. -/
theorem injectiveTensor_le_of_le_smul {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    {C₁ C₂ : ℝ≥0} (hp : p₁ ≤ C₁ • p₂) (hq : q₁ ≤ C₂ • q₂) :
    p₁.injectiveTensor q₁ ≤ (C₁ * C₂) • (p₂.injectiveTensor q₂) := fun z ↦ by
  simpa only [TensorProduct.map_id, LinearMap.id_apply, smul_apply, NNReal.smul_def,
    NNReal.coe_mul, smul_eq_mul] using
    injectiveTensor_map_le (p₁ := p₂) (p₂ := p₁) (q₁ := q₂) (q₂ := q₁) (f := LinearMap.id)
      (g := LinearMap.id) (C₁ := (C₁ : ℝ)) (C₂ := (C₂ : ℝ)) C₁.coe_nonneg C₂.coe_nonneg
      (fun x ↦ hp x) (fun y ↦ hq y) z

private lemma lift_smulRight_eq_contractStrongDual {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {f : E →ₗ[𝕜] 𝕜} {g : F →ₗ[𝕜] 𝕜} {φ : StrongDual 𝕜 p.Pre} {ψ : StrongDual 𝕜 q.Pre}
    (hf : ∀ x : E, φ (p.toPre x) = f x) (hg : ∀ y : F, ψ (q.toPre y) = g y) (z : E ⊗[𝕜] F) :
    TensorProduct.lift (f.smulRight g) z =
      ψ (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre z) φ) := by
  induction z with
  | tmul x y =>
    simp only [TensorProduct.lift.tmul, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, TensorProduct.congr_tmul, TensorProduct.contractStrongDual_tmul, map_smul,
      hf, hg]
  | add u v hu hv => simp only [map_add, add_apply, hu, hv]

end NontriviallyNormedCross

section RCLikeCross

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

private lemma congr_toPre_comm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    TensorProduct.congr q.toPre p.toPre (TensorProduct.comm 𝕜 E F z) =
      TensorProduct.comm 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z) := by
  induction z with | tmul x y => simp | add u v hu hv => simp [hu, hv]

/-- Over `[RCLike 𝕜]`, `Seminorm.injectiveTensor` is symmetric under swapping the tensor
factors. -/
@[simp]
theorem injectiveTensor_comm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (q.injectiveTensor p) (TensorProduct.comm 𝕜 E F z) = (p.injectiveTensor q) z := by
  rw [injectiveTensor_def, injectiveTensor_def, congr_toPre_comm,
    TensorProduct.injectiveSeminorm_comm]

/-- Over `[RCLike 𝕜]`, for continuous seminorms `p` and `q` on topological additive groups `E` and
`F`, `(p.injectiveTensor q) z ≤ C` holds iff every pair of continuous linear functionals bounded by
`p` and `q` pairs with `z` to norm at most `C`. -/
theorem injectiveTensor_le_iff_forall_strongDual
    [TopologicalSpace E] [IsTopologicalAddGroup E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q)
    {z : E ⊗[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    (p.injectiveTensor q) z ≤ C ↔
      ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F),
        (∀ x, ‖f x‖ ≤ p x) → (∀ y, ‖g y‖ ≤ q y) →
          ‖TensorProduct.lift (f.toLinearMap.smulRight g.toLinearMap) z‖ ≤ C := by
  rw [injectiveTensor_def, TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one hC]
  constructor
  · intro h f g hf hg
    let φ : StrongDual 𝕜 p.Pre :=
      (f.toLinearMap.comp p.ofPre.toLinearMap).mkContinuous 1 fun x ↦ by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
          ofPre_apply, one_mul, Pre.norm_def] using hf x.toCarrier
    let ψ : StrongDual 𝕜 q.Pre :=
      (g.toLinearMap.comp q.ofPre.toLinearMap).mkContinuous 1 fun y ↦ by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
          ofPre_apply, one_mul, Pre.norm_def] using hg y.toCarrier
    rw [lift_smulRight_eq_contractStrongDual (φ := φ) (ψ := ψ) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact h φ ψ (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  · intro h φ ψ hφ hψ
    let f : StrongDual 𝕜 E :=
      ⟨φ.toLinearMap.comp p.toPre.toLinearMap, φ.continuous.comp (continuous_toPre hp)⟩
    let g : StrongDual 𝕜 F :=
      ⟨ψ.toLinearMap.comp q.toPre.toLinearMap, ψ.continuous.comp (continuous_toPre hq)⟩
    have hf : ∀ x, ‖f x‖ ≤ p x := fun x ↦ (φ.le_opNorm (p.toPre x)).trans
      (by simpa [norm_toPre] using mul_le_mul_of_nonneg_right hφ (apply_nonneg p x))
    have hg : ∀ y, ‖g y‖ ≤ q y := fun y ↦ (ψ.le_opNorm (q.toPre y)).trans
      (by simpa [norm_toPre] using mul_le_mul_of_nonneg_right hψ (apply_nonneg q y))
    rw [← lift_smulRight_eq_contractStrongDual (f := f.toLinearMap) (g := g.toLinearMap)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact h f g hf hg

private lemma exists_extension_pre_norm_le_one {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    (u : E₁ →ₗ[𝕜] E₂) (p : Seminorm 𝕜 E₂) (φ : StrongDual 𝕜 (p.comp u).Pre) (hφ : ‖φ‖ ≤ 1) :
    ∃ Φ : StrongDual 𝕜 p.Pre, ‖Φ‖ ≤ 1 ∧ ∀ x : E₁, Φ (p.toPre (u x)) = φ ((p.comp u).toPre x) := by
  let p₁ : Seminorm 𝕜 E₁ := p.comp u
  let f₀ : p₁.Pre →L[𝕜] p.LocalQuotient :=
    (p.toLocalQuotient.comp (u.comp p₁.ofPre.toLinearMap)).mkContinuous 1 fun x ↦ by
      change ‖p.toLocalQuotient (u x.toCarrier)‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_toLocalQuotient]; exact le_rfl
  let vCLM : p₁.LocalQuotient →L[𝕜] p.LocalQuotient :=
    SeparationQuotient.liftCLM f₀ fun x y hxy ↦ by
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
      change ‖p.toLocalQuotient (u (x - y).toCarrier)‖ = 0; rw [norm_toLocalQuotient]; exact hxy
  let v : p₁.LocalQuotient →ₗᵢ[𝕜] p.LocalQuotient := ⟨vCLM.toLinearMap, fun w ↦ by
    obtain ⟨x, rfl⟩ := p₁.surjective_toLocalQuotient w
    change ‖p.toLocalQuotient (u x)‖ = ‖p₁.toLocalQuotient x‖
    rw [norm_toLocalQuotient, norm_toLocalQuotient]; rfl⟩
  let φQ : StrongDual 𝕜 p₁.LocalQuotient := SeparationQuotient.liftCLM φ fun x y hxy ↦ by
    rw [Metric.inseparable_iff, dist_eq_norm] at hxy
    apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
    exact le_antisymm ((φ.le_opNorm _).trans_eq (by rw [hxy, mul_zero])) (norm_nonneg _)
  have hφQ : ‖φQ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    obtain ⟨x, rfl⟩ := p₁.surjective_toLocalQuotient w
    change ‖φ (p₁.toPre x)‖ ≤ 1 * ‖p₁.toLocalQuotient x‖; rw [one_mul, norm_toLocalQuotient]
    exact (φ.le_opNorm _).trans
      (by simpa [norm_toPre] using mul_le_of_le_one_left (apply_nonneg p₁ x) hφ)
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := v.exists_extension_norm_eq φQ
  refine ⟨Ψ.comp (SeparationQuotient.mkCLM 𝕜 p.Pre),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_,
    fun x ↦ DFunLike.congr_fun hΨ_ext (p₁.toLocalQuotient x)⟩
  rw [one_mul]
  calc ‖Ψ (SeparationQuotient.mk y)‖ ≤ ‖Ψ‖ * ‖SeparationQuotient.mk y‖ := Ψ.le_opNorm _
    _ = ‖φQ‖ * ‖y‖ := by rw [hΨ_norm, SeparationQuotient.norm_mk]
    _ ≤ 1 * ‖y‖ := by gcongr
    _ = ‖y‖ := one_mul _

/-- Isometric pullback identity for `Seminorm.injectiveTensor` over `[RCLike 𝕜]`. -/
theorem injectiveTensor_map_eq {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    (u : E₁ →ₗ[𝕜] E₂) (v : F₁ →ₗ[𝕜] F₂) (p : Seminorm 𝕜 E₂) (q : Seminorm 𝕜 F₂)
    (z : E₁ ⊗[𝕜] F₁) :
    (p.injectiveTensor q) (TensorProduct.map u v z) =
      ((p.comp u).injectiveTensor (q.comp v)) z := by
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using
      injectiveTensor_map_le (p₁ := p.comp u) (p₂ := p) (q₁ := q.comp v) (q₂ := q)
        (f := u) (g := v) (C₁ := 1) (C₂ := 1) zero_le_one zero_le_one
        (fun _ ↦ by simp) (fun _ ↦ by simp) z
  · rw [injectiveTensor_def,
      TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)]
    intro φ ψ hφ hψ
    obtain ⟨Φ, hΦ_norm, hΦ_eq⟩ := exists_extension_pre_norm_le_one u p φ hφ
    obtain ⟨Ψ, hΨ_norm, hΨ_eq⟩ := exists_extension_pre_norm_le_one v q ψ hψ
    have hpair :
        ψ (TensorProduct.contractStrongDual 𝕜 (p.comp u).Pre (q.comp v).Pre
            (TensorProduct.congr (p.comp u).toPre (q.comp v).toPre z) φ) =
          Ψ (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
            (TensorProduct.congr p.toPre q.toPre (TensorProduct.map u v z)) Φ) := by
      induction z with | tmul x y => simp [hΦ_eq, hΨ_eq] | add a b ha hb => simp [ha, hb]
    rw [hpair]
    exact ((TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)).mp
      le_rfl) Φ Ψ hΦ_norm hΨ_norm

end RCLikeCross

end Seminorm

/-! ### Locally convex injective tensor product -/

namespace LocallyConvex

section InjectiveTensorAlgebra

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex injective tensor
topology generated by all continuous injective cross-seminorms `p ⊗_ε q`. -/
structure InjectiveTensor where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InjectiveTensor

/-- Forget the injective tensor topology wrapper. -/
def toEquiv : InjectiveTensor 𝕜 E F ≃ E ⊗[𝕜] F := ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `InjectiveTensor 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InjectiveTensor 𝕜 E F) := (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the injective tensor topology wrapper. -/
def toAddEquiv : InjectiveTensor 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `InjectiveTensor 𝕜 E F`. -/
instance instModule : Module 𝕜 (InjectiveTensor 𝕜 E F) := (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `InjectiveTensor 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InjectiveTensor 𝕜 E F) :=
  Module.compHom (InjectiveTensor 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → InjectiveTensor 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (InjectiveTensor 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `InjectiveTensor 𝕜 E F` are equal when their underlying tensors coincide. -/
@[ext]
theorem ext {u v : InjectiveTensor 𝕜 E F} (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : InjectiveTensor 𝕜 E F) :
    equiv 𝕜 E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : InjectiveTensor 𝕜 E F).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : InjectiveTensor 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (u : InjectiveTensor 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (u v : InjectiveTensor 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InjectiveTensor 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : InjectiveTensor 𝕜 E F) = 0 := rfl

@[simp] theorem mk_add (u v : E ⊗[𝕜] F) : (mk (u + v) : InjectiveTensor 𝕜 E F) = mk u + mk v := rfl

@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InjectiveTensor 𝕜 E F) = -mk u := rfl

@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) : (mk (u - v) : InjectiveTensor 𝕜 E F) = mk u - mk v := rfl

@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InjectiveTensor 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

/-- Evaluation of `InjectiveTensor.tmul` on a pair of vectors. -/
theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Two linear maps out of `InjectiveTensor 𝕜 E F` agree when they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InjectiveTensor 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with | tmul x y => exact h x y | add u v hu hv => simp only [mk_add, map_add, hu, hv]

end InjectiveTensor

end InjectiveTensorAlgebra

section InjectiveTensorTopology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

namespace InjectiveTensor

/-- Injective cross-seminorm on `InjectiveTensor 𝕜 E F` associated to seminorms `p` and `q`. -/
noncomputable def seminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (InjectiveTensor 𝕜 E F) :=
  (p.injectiveTensor q).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem seminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : InjectiveTensor 𝕜 E F) : seminorm p q u = (p.injectiveTensor q) u.toTensorProduct := rfl

section Topology

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- The family of all continuous injective cross-seminorms on `InjectiveTensor 𝕜 E F`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (InjectiveTensor 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ seminorm pq.1.1 pq.2.1

@[simp] theorem seminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (u : InjectiveTensor 𝕜 E F) :
    seminormFamily 𝕜 E F pq u = (pq.1.1.injectiveTensor pq.2.1) u.toTensorProduct := rfl

/-- The locally convex injective topology on `InjectiveTensor 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InjectiveTensor 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `InjectiveTensor 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `InjectiveTensor 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Translation-invariant uniformity on `InjectiveTensor 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (InjectiveTensor 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InjectiveTensor 𝕜 E F)

/-- `InjectiveTensor 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InjectiveTensor 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `InjectiveTensor 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- Constant scalar multiplication on `InjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F)

/-- Constant real scalar multiplication on `InjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InjectiveTensor 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InjectiveTensor 𝕜 E F)⟩

/-- `InjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `InjectiveTensor 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- For continuous `p` and `q`, `InjectiveTensor.seminorm p q` is continuous. -/
@[fun_prop]
theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm p q) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

/-- Two continuous linear maps out of `InjectiveTensor 𝕜 E F` agree when they agree on pure
tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f g : InjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Joint continuity of the canonical bilinear map `(x, y) ↦ tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).tendsto_nhds]
  intro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ε hε
  have hp1 : Continuous fun z : E × F ↦ p (z.1 - x₀) :=
    hp.comp (continuous_fst.sub continuous_const)
  have hq1 : Continuous fun z : E × F ↦ q (z.2 - y₀) :=
    hq.comp (continuous_snd.sub continuous_const)
  have hcont : Continuous fun z : E × F ↦
      p (z.1 - x₀) * q (z.2 - y₀) + p (z.1 - x₀) * q y₀ + p x₀ * q (z.2 - y₀) :=
    ((hp1.mul hq1).add (hp1.mul continuous_const)).add (continuous_const.mul hq1)
  have hval : p (x₀ - x₀) * q (y₀ - y₀) + p (x₀ - x₀) * q y₀ + p x₀ * q (y₀ - y₀) = 0 := by simp
  filter_upwards [(hcont.tendsto (x₀, y₀)).eventually_lt_const (hval ▸ hε)] with z hz
  have hdiff : tmul 𝕜 E F z.1 z.2 - tmul 𝕜 E F x₀ y₀ =
      tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀ +
        tmul 𝕜 E F x₀ (z.2 - y₀) := by apply ext; simp [tmul_apply, TensorProduct.tmul_sub]; abel
  rw [hdiff]
  have h1 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀) (tmul 𝕜 E F x₀ (z.2 - y₀))
  have h2 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) (tmul 𝕜 E F (z.1 - x₀) y₀)
  have h3 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) ≤ p (z.1 - x₀) * q (z.2 - y₀) :=
    p.injectiveTensor_tmul_le q _ _
  have h4 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) y₀) ≤ p (z.1 - x₀) * q y₀ :=
    p.injectiveTensor_tmul_le q _ _
  have h5 : seminorm p q (tmul 𝕜 E F x₀ (z.2 - y₀)) ≤ p x₀ * q (z.2 - y₀) :=
    p.injectiveTensor_tmul_le q _ _
  change seminorm p q _ < ε
  linarith

end Topology

end InjectiveTensor

end InjectiveTensorTopology

section InjectiveTensorMap

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

namespace InjectiveTensor

/-- Functorial continuous linear map `f ⊗ g` between locally convex injective tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    InjectiveTensor 𝕜 E₁ F₁ →L[𝕜] InjectiveTensor 𝕜 E₂ F₂ where
  toLinearMap := (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
    ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ ↦ ⟨{(⟨p₂.comp f.toLinearMap, hp₂.comp f.continuous⟩,
        ⟨q₂.comp g.toLinearMap, hq₂.comp g.continuous⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (p₂.injectiveTensor q₂)
        (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct) ≤
      ((p₂.comp f.toLinearMap).injectiveTensor (q₂.comp g.toLinearMap)) u.toTensorProduct
    simpa only [one_mul] using Seminorm.injectiveTensor_map_le
      (p₁ := p₂.comp f.toLinearMap) (p₂ := p₂) (q₁ := q₂.comp g.toLinearMap) (q₂ := q₂)
      (f := f.toLinearMap) (g := g.toLinearMap) (C₁ := 1) (C₂ := 1) zero_le_one zero_le_one
      (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct

/-- Pointwise evaluation of `InjectiveTensor.map`. -/
theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensor 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := rfl

@[simp, grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by
  apply ext; simp [map_apply, tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (InjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composition functoriality of `InjectiveTensor.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end InjectiveTensor

end InjectiveTensorMap

section InjectiveTensorRCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

namespace InjectiveTensor

variable (𝕜 E F) in
/-- Canonical symmetric swap isomorphism
`InjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 F E` over `[RCLike 𝕜]`. -/
noncomputable def commCLE : InjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 F E where
  toLinearMap := (equiv 𝕜 F E).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (equiv 𝕜 E F).toLinearMap)
  invFun := (equiv 𝕜 E F).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 F E).toLinearMap.comp (equiv 𝕜 F E).toLinearMap)
  left_inv u := ext ((TensorProduct.comm 𝕜 E F).symm_apply_apply u.toTensorProduct)
  right_inv v := ext ((TensorProduct.comm 𝕜 E F).apply_symm_apply v.toTensorProduct)
  continuous_toFun := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ ↦ ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (Seminorm.injectiveTensor_comm p q u.toTensorProduct).le
  continuous_invFun := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨{(⟨q, hq⟩, ⟨p, hp⟩)}, 1, fun v ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (Seminorm.injectiveTensor_comm q p v.toTensorProduct).le

@[simp, grind =] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by apply ext; simp [commCLE, tmul_apply]

@[simp, grind =] theorem commCLE_symm_eq : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := rfl

/-- `InjectiveTensor.commCLE` preserves injective cross-seminorms. -/
theorem seminorm_commCLE (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : InjectiveTensor 𝕜 E F) :
    seminorm q p (commCLE 𝕜 E F u) = seminorm p q u :=
  Seminorm.injectiveTensor_comm p q u.toTensorProduct

/-- Over `[RCLike 𝕜]`, the injective tensor product of Hausdorff polynormable spaces is
Hausdorff. -/
theorem t2Space [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (InjectiveTensor 𝕜 E F) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : T1Space (InjectiveTensor 𝕜 E F) :=
    (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).T1_of_separating fun u hu ↦ by
      have hz : u.toTensorProduct ≠ 0 := fun h0 ↦ hu (ext h0)
      obtain ⟨E₀, _, hE₀⟩ :=
        TensorProduct.exists_finite_submodule_left_of_setFinite {u.toTensorProduct}
          (Set.finite_singleton u.toTensorProduct)
      obtain ⟨z₀, hz₀_eq⟩ := hE₀ rfl
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz (by rw [← hz₀_eq, h0, map_zero])
      let b := Module.finBasis 𝕜 E₀
      have hfin_ne : TensorProduct.equivFinsuppOfBasisLeft b z₀ ≠ 0 := fun h0 ↦
        hz₀_ne ((TensorProduct.equivFinsuppOfBasisLeft b).injective (by rwa [map_zero]))
      have hex_i : ∃ i, (TensorProduct.equivFinsuppOfBasisLeft b z₀) i ≠ 0 := by
        by_contra h; push Not at h; exact hfin_ne (Finsupp.ext h)
      obtain ⟨i, hi⟩ := hex_i
      let y : F := TensorProduct.lid 𝕜 F ((b.coord i).rTensor F z₀)
      have hy_ne : y ≠ 0 := by simpa only [y, TensorProduct.equivFinsuppOfBasisLeft_apply] using hi
      obtain ⟨⟨q, hq⟩, hqy⟩ := (PolynormableSpace.withSeminorms 𝕜 F).separating_of_T1 y hy_ne
      let p₀ : Seminorm 𝕜 E₀ := (normSeminorm 𝕜 _).comp b.equivFun.toLinearMap
      have hp₀_cont : Continuous p₀ :=
        continuous_norm.comp b.equivFun.toLinearMap.continuous_of_finiteDimensional
      obtain ⟨p, hp_cont, hp₀_le⟩ :=
        Seminorm.exists_le_comp_of_isInducing hp₀_cont (f := E₀.subtype)
          Topology.IsInducing.subtypeVal
      have hι_inj : LinearMap.ker (p.toLocalQuotient.comp E₀.subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]; intro x₁ x₂ hx; apply eq_of_sub_eq_zero
        have hp_zero : p (E₀.subtype (x₁ - x₂)) = 0 :=
          Seminorm.toLocalQuotient_eq_zero_iff.mp (by rw [map_sub, map_sub, sub_eq_zero]; exact hx)
        have hp₀_zero : p₀ (x₁ - x₂) = 0 :=
          le_antisymm ((hp₀_le (x₁ - x₂)).trans_eq hp_zero) (apply_nonneg p₀ _)
        exact b.equivFun.injective (by rwa [map_zero, ← norm_eq_zero])
      obtain ⟨r, hr⟩ := (p.toLocalQuotient.comp E₀.subtype).exists_leftInverse_of_injective hι_inj
      let uQ : p.LocalQuotient ⊗[𝕜] q.LocalQuotient :=
        TensorProduct.map p.toLocalQuotient q.toLocalQuotient u.toTensorProduct
      have huQ_ne : uQ ≠ 0 := fun h0 ↦ by
        have hrec : ∀ w : E₀ ⊗[𝕜] F,
            TensorProduct.lid 𝕜 q.LocalQuotient
              (((b.coord i).comp r).rTensor q.LocalQuotient
                (TensorProduct.map p.toLocalQuotient q.toLocalQuotient (E₀.subtype.rTensor F w))) =
              q.toLocalQuotient (TensorProduct.lid 𝕜 F ((b.coord i).rTensor F w)) := fun w ↦ by
          induction w with
          | tmul x w' =>
            have hrx : r (p.toLocalQuotient (E₀.subtype x)) = x := LinearMap.congr_fun hr x
            simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
              LinearMap.comp_apply, map_smul]; rw [hrx]
          | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        have hval := hrec z₀; rw [hz₀_eq] at hval
        change TensorProduct.lid 𝕜 q.LocalQuotient
          (((b.coord i).comp r).rTensor q.LocalQuotient uQ) = q.toLocalQuotient y at hval
        rw [h0, map_zero, map_zero] at hval
        exact hqy (Seminorm.toLocalQuotient_eq_zero_iff.mp hval.symm)
      have hnormQ_ne : TensorProduct.injectiveSeminorm 𝕜 p.LocalQuotient q.LocalQuotient uQ ≠ 0 :=
        mt TensorProduct.injectiveSeminorm_eq_zero_iff.mp huQ_ne
      have hle : TensorProduct.injectiveSeminorm 𝕜 p.LocalQuotient q.LocalQuotient uQ ≤
          (p.injectiveTensor q) u.toTensorProduct := by
        have hmk : TensorProduct.map (SeparationQuotient.mkCLM 𝕜 p.Pre).toLinearMap
            (SeparationQuotient.mkCLM 𝕜 q.Pre).toLinearMap
            (TensorProduct.congr p.toPre q.toPre u.toTensorProduct) = uQ := by
          dsimp only [uQ]
          induction u.toTensorProduct with
          | tmul x y => rfl
          | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; rfl
        have hmp : ‖SeparationQuotient.mkCLM 𝕜 p.Pre‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
            simp [SeparationQuotient.norm_mk]
        have hmq : ‖SeparationQuotient.mkCLM 𝕜 q.Pre‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
            simp [SeparationQuotient.norm_mk]
        rw [← hmk]
        calc TensorProduct.injectiveSeminorm 𝕜 p.LocalQuotient q.LocalQuotient _
            ≤ ‖SeparationQuotient.mkCLM 𝕜 p.Pre‖ * ‖SeparationQuotient.mkCLM 𝕜 q.Pre‖ *
                (p.injectiveTensor q) u.toTensorProduct :=
              TensorProduct.injectiveSeminorm_map_le _ _ _
          _ ≤ 1 * 1 * (p.injectiveTensor q) u.toTensorProduct := by gcongr
          _ = (p.injectiveTensor q) u.toTensorProduct := by ring
      refine ⟨(⟨p, hp_cont⟩, ⟨q, hq⟩), fun h0 ↦ hnormQ_ne ?_⟩
      change (p.injectiveTensor q) u.toTensorProduct = 0 at h0
      exact le_antisymm (hle.trans_eq h0) (apply_nonneg _ _)
  infer_instance

end InjectiveTensor

end InjectiveTensorRCLike

end LocallyConvex

section WithSeminormsInjectiveTensor

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `E` and `F` carry directed generating seminorm families `p` and `q`, then the injective
tensor topology is generated by `(i, j) ↦ InjectiveTensor.seminorm (p i) (q j)`. -/
theorem WithSeminorms.injectiveTensor {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.InjectiveTensor.seminorm (p ij.1) (q ij.2)) := by
  refine LocallyConvex.InjectiveTensor.withSeminorms.congr ?_ ?_
  · intro ij
    exact ⟨{(⟨p ij.1, hp.continuous_seminorm ij.1⟩, ⟨q ij.2, hq.continuous_seminorm ij.2⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.InjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    obtain ⟨i, D₁, hi⟩ := hp_dir s; obtain ⟨j, D₂, hj⟩ := hq_dir t
    have hp_le : p' ≤ (C₁ * D₁) • p i :=
      hs.trans (by rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hi C₁)
    have hq_le : q' ≤ (C₂ * D₂) • q j :=
      ht.trans (by rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hj C₂)
    refine ⟨{(i, j)}, (C₁ * D₁) * (C₂ * D₂), fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.injectiveTensor_le_of_le_smul hp_le hq_le u.toTensorProduct

/-- For any generating seminorm families `p` and `q` (without directedness), the injective tensor
topology is generated by `(s, t) ↦ InjectiveTensor.seminorm (s.sup p) (t.sup q)`. -/
theorem WithSeminorms.injectiveTensor_finsetSup
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) :
    WithSeminorms (fun st : Finset ι × Finset κ ↦
      LocallyConvex.InjectiveTensor.seminorm (st.1.sup p) (st.2.sup q)) := by
  refine LocallyConvex.InjectiveTensor.withSeminorms.congr ?_ ?_
  · intro ⟨s, t⟩
    exact ⟨{(⟨s.sup p, hp.continuous_finsetSup_seminorm s⟩,
      ⟨t.sup q, hq.continuous_finsetSup_seminorm t⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.InjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    refine ⟨{(s, t)}, C₁ * C₂, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.injectiveTensor_le_of_le_smul hs ht u.toTensorProduct

end WithSeminormsInjectiveTensor

/-! ### Completed locally convex injective tensor product -/

namespace LocallyConvex

/-- Extension of a continuous linear equivalence to separated uniform completions. -/
noncomputable def cleCompletion {𝕜 X Y : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X]
    [UniformContinuousConstSMul 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [UniformContinuousConstSMul 𝕜 Y]
    (e : X ≃L[𝕜] Y) : UniformSpace.Completion X ≃L[𝕜] UniformSpace.Completion Y where
  toLinearMap := e.toContinuousLinearMap.completion.toLinearMap
  invFun := e.symm.toContinuousLinearMap.completion
  left_inv u := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (e.symm.toContinuousLinearMap.completion.continuous.comp
        e.toContinuousLinearMap.completion.continuous) continuous_id
    | ih a =>
      change e.symm.toContinuousLinearMap.completion
        (e.toContinuousLinearMap.completion (a : UniformSpace.Completion X)) = _
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
  right_inv v := by
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (e.toContinuousLinearMap.completion.continuous.comp
        e.symm.toContinuousLinearMap.completion.continuous) continuous_id
    | ih b =>
      change e.toContinuousLinearMap.completion
        (e.symm.toContinuousLinearMap.completion (b : UniformSpace.Completion Y)) = _
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := e.toContinuousLinearMap.completion.continuous
  continuous_invFun := e.symm.toContinuousLinearMap.completion.continuous

/-- The separated uniform completion `E ⊗̂_ε F` of `LocallyConvex.InjectiveTensor 𝕜 E F`. -/
abbrev CompletedInjectiveTensor (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (InjectiveTensor 𝕜 E F)

namespace CompletedInjectiveTensor

section Basic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (InjectiveTensor.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensor 𝕜 E F)).toLinearMap

/-- Evaluation of `CompletedInjectiveTensor.tmul` on a pair of vectors. -/
theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((InjectiveTensor.tmul 𝕜 E F x y : InjectiveTensor 𝕜 E F) :
      CompletedInjectiveTensor 𝕜 E F) := rfl

/-- Joint continuity of `(x, y) ↦ CompletedInjectiveTensor.tmul 𝕜 E F x y`. -/
@[fun_prop] theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) :=
  (UniformSpace.Completion.continuous_coe _).comp InjectiveTensor.continuous_tmul

/-- Continuous extension of `InjectiveTensor.seminorm p q` to `CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Seminorm 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  (InjectiveTensor.seminorm p q).completion (InjectiveTensor.continuous_seminorm hp hq)

@[simp] theorem seminorm_coe {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (u : InjectiveTensor 𝕜 E F) :
    seminorm hp hq (u : CompletedInjectiveTensor 𝕜 E F) =
      (p.injectiveTensor q) u.toTensorProduct := Seminorm.completion_coe _ _ u

@[fun_prop] theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm hp hq) :=
  Seminorm.continuous_completion _ _

/-- Upper bound `seminorm hp hq (tmul 𝕜 E F x y) ≤ p x * q y` on pure tensors. -/
theorem seminorm_tmul_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) ≤ p x * q y := by
  rw [tmul_apply, seminorm_coe, InjectiveTensor.tmul_apply]; exact p.injectiveTensor_tmul_le q x y

/-- Two continuous linear maps from `CompletedInjectiveTensor 𝕜 E F` into a Hausdorff space agree
when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {f g : CompletedInjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    InjectiveTensor.continuousLinearMap_ext fun x y ↦ by simpa [tmul_apply] using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedInjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  InjectiveTensor.withSeminorms.polynormableSpace_completion

/-- `CompletedInjectiveTensor 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra `𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedInjectiveTensor 𝕜 E F) :=
  (InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

end Basic

section Map

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

/-- Functorial continuous linear extension
`f ⊗̂_ε g : CompletedInjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInjectiveTensor 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedInjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedInjectiveTensor 𝕜 E₂ F₂ :=
  (InjectiveTensor.map f g).completion

@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensor 𝕜 E₁ F₁) :
    map f g (u : CompletedInjectiveTensor 𝕜 E₁ F₁) =
      ((InjectiveTensor.map f g u : InjectiveTensor 𝕜 E₂ F₂) :
        CompletedInjectiveTensor 𝕜 E₂ F₂) := ContinuousLinearMap.completion_apply_coe _ u

@[simp, grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by
  rw [tmul_apply, map_coe, InjectiveTensor.map_tmul, ← tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composition functoriality of `CompletedInjectiveTensor.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Functorial seminorm bound for `CompletedInjectiveTensor.map`. -/
theorem seminorm_map_le {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂}
    {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    {f : E₁ →L[𝕜] E₂} {g : F₁ →L[𝕜] F₂} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y)
    (u : CompletedInjectiveTensor 𝕜 E₁ F₁) :
    seminorm hp₂ hq₂ (map f g u) ≤ (C₁ * C₂) * seminorm hp₁ hq₁ u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le ((continuous_seminorm hp₂ hq₂).comp (map f g).continuous)
            (continuous_const.mul (continuous_seminorm hp₁ hq₁))
  | ih a =>
    rw [map_coe, seminorm_coe, seminorm_coe, InjectiveTensor.map_apply]
    exact Seminorm.injectiveTensor_map_le hC₁ hC₂ hf hg a.toTensorProduct

end Map

section Comm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Over `[RCLike 𝕜]`, `CompletedInjectiveTensor.seminorm` satisfies the cross-norm equality. -/
@[grind =]
theorem seminorm_tmul {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) = p x * q y := by
  rw [tmul_apply, seminorm_coe, InjectiveTensor.tmul_apply]; exact p.injectiveTensor_tmul q x y

variable (𝕜 E F) in
/-- Canonical symmetric swap isomorphism
`CompletedInjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 F E` over `[RCLike 𝕜]`. -/
noncomputable def commCLE :
    CompletedInjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 F E :=
  cleCompletion (InjectiveTensor.commCLE 𝕜 E F)

@[simp, grind =] theorem commCLE_tmul (x : E) (y : F) :
    commCLE 𝕜 E F (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by
  change (InjectiveTensor.commCLE 𝕜 E F).toContinuousLinearMap.completion (tmul 𝕜 E F x y) = _
  rw [tmul_apply, ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
    InjectiveTensor.commCLE_tmul, ← tmul_apply]

@[simp, grind =] theorem commCLE_symm_eq : (commCLE 𝕜 E F).symm = commCLE 𝕜 F E := rfl

end Comm

end CompletedInjectiveTensor

/-! ### Comparison `E ⊗_π F → E ⊗_ε F` and nuclear coincidence -/

namespace ProjectiveTensor

section Comparison

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Canonical continuous linear identity map `ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F`
induced by `p ⊗_ε q ≤ p ⊗_π q`. -/
noncomputable def toInjectiveTensor :
    ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (InjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
    (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      InjectiveTensor.withSeminorms _ fun pq ↦ ⟨{pq}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact Seminorm.injectiveTensor_le_projectiveTensor pq.1.1 pq.2.1 u.toTensorProduct

/-- Pointwise evaluation of `ProjectiveTensor.toInjectiveTensor`. -/
theorem toInjectiveTensor_apply (u : ProjectiveTensor 𝕜 E F) :
    toInjectiveTensor u = ⟨u.toTensorProduct⟩ := rfl

@[simp↓, grind =] theorem toInjectiveTensor_tmul (x : E) (y : F) :
    toInjectiveTensor (ProjectiveTensor.tmul 𝕜 E F x y) = InjectiveTensor.tmul 𝕜 E F x y := rfl

/-- The canonical comparison map `ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F` is
bijective. -/
theorem bijective_toInjectiveTensor :
    Bijective (toInjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)) :=
  (InjectiveTensor.equiv 𝕜 E F).symm.bijective.comp (ProjectiveTensor.equiv 𝕜 E F).bijective

end Comparison

section NuclearCoincidence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Grothendieck's $\pi = \varepsilon$ topological isomorphism (nuclear left factor)**: if `E` is
nuclear over `[RCLike 𝕜]`, then `ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F`. -/
noncomputable def equivInjectiveTensorOfNuclearLeft [IsNuclearSpace 𝕜 E] :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (toInjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).toLinearMap
  invFun := (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
    (InjectiveTensor.equiv 𝕜 E F).toLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := toInjectiveTensor.continuous
  continuous_invFun := by
    refine WithSeminorms.continuous_of_isBounded InjectiveTensor.withSeminorms
      ProjectiveTensor.withSeminorms _ fun ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ↦ ?_
    obtain ⟨q, hq, -, C, hC, hdom⟩ :=
      IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (𝕜 := 𝕜) (E := E) (F := F) hp r
    refine ⟨{(⟨q, hq⟩, ⟨r, hr⟩)}, C.toNNReal, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change (p.projectiveTensor r) u.toTensorProduct ≤
      (C.toNNReal : ℝ) * (q.injectiveTensor r) u.toTensorProduct
    rw [Real.coe_toNNReal C hC]; exact hdom u.toTensorProduct

/-- **Grothendieck's $\pi = \varepsilon$ topological isomorphism (nuclear right factor)**: if `F` is
nuclear over `[RCLike 𝕜]`, then `ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F`. -/
noncomputable def equivInjectiveTensorOfNuclearRight [IsNuclearSpace 𝕜 F] :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (toInjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).toLinearMap
  invFun := (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
    (InjectiveTensor.equiv 𝕜 E F).toLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := toInjectiveTensor.continuous
  continuous_invFun := by
    refine WithSeminorms.continuous_of_isBounded InjectiveTensor.withSeminorms
      ProjectiveTensor.withSeminorms _ fun ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ↦ ?_
    obtain ⟨r', hr', -, C, hC, hdom⟩ :=
      IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (𝕜 := 𝕜) (E := F) (F := E) hr p
    refine ⟨{(⟨p, hp⟩, ⟨r', hr'⟩)}, C.toNNReal, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change (p.projectiveTensor r) u.toTensorProduct ≤
      (C.toNNReal : ℝ) * (p.injectiveTensor r') u.toTensorProduct
    rw [Real.coe_toNNReal C hC]
    have hcomm_p : (r.projectiveTensor p) (TensorProduct.comm 𝕜 E F u.toTensorProduct) =
        (p.projectiveTensor r) u.toTensorProduct := by
      have hc : TensorProduct.congr r.toPre p.toPre (TensorProduct.comm 𝕜 E F u.toTensorProduct) =
          TensorProduct.comm 𝕜 p.Pre r.Pre
            (TensorProduct.congr p.toPre r.toPre u.toTensorProduct) := by
        induction u.toTensorProduct with | tmul x y => simp | add a b ha hb => simp [ha, hb]
      rw [Seminorm.projectiveTensor_def, Seminorm.projectiveTensor_def, hc,
        TensorProduct.projectiveSeminorm_comm]
    rw [← hcomm_p, ← Seminorm.injectiveTensor_comm p r' u.toTensorProduct]
    exact hdom (TensorProduct.comm 𝕜 E F u.toTensorProduct)

end NuclearCoincidence

end ProjectiveTensor

namespace CompletedProjectiveTensor

section Comparison

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Canonical continuous extension of `ProjectiveTensor.toInjectiveTensor` to completions. -/
noncomputable def toCompletedInjectiveTensor :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (ProjectiveTensor.toInjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)).completion

@[simp] theorem toCompletedInjectiveTensor_coe (u : ProjectiveTensor 𝕜 E F) :
    toCompletedInjectiveTensor (u : CompletedProjectiveTensor 𝕜 E F) =
      ((ProjectiveTensor.toInjectiveTensor u : InjectiveTensor 𝕜 E F) :
        CompletedInjectiveTensor 𝕜 E F) := ContinuousLinearMap.completion_apply_coe _ u

@[simp↓, grind =] theorem toCompletedInjectiveTensor_tmul (x : E) (y : F) :
    toCompletedInjectiveTensor (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      CompletedInjectiveTensor.tmul 𝕜 E F x y := by
  rw [CompletedProjectiveTensor.tmul_apply, toCompletedInjectiveTensor_coe,
    ProjectiveTensor.toInjectiveTensor_tmul, CompletedInjectiveTensor.tmul_apply]

end Comparison

section NuclearCoincidence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Completed $\pi = \varepsilon$ topological isomorphism (nuclear left factor)**. -/
noncomputable def equivCompletedInjectiveTensorOfNuclearLeft [IsNuclearSpace 𝕜 E] :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  cleCompletion (ProjectiveTensor.equivInjectiveTensorOfNuclearLeft (𝕜 := 𝕜) (E := E) (F := F))

/-- **Completed $\pi = \varepsilon$ topological isomorphism (nuclear right factor)**. -/
noncomputable def equivCompletedInjectiveTensorOfNuclearRight [IsNuclearSpace 𝕜 F] :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  cleCompletion (ProjectiveTensor.equivInjectiveTensorOfNuclearRight (𝕜 := 𝕜) (E := E) (F := F))

end NuclearCoincidence

end CompletedProjectiveTensor

/-! ### Subspace embedding permanence for `InjectiveTensor` and `CompletedInjectiveTensor` -/

section SubspaceEmbeddingPermanence

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]

namespace InjectiveTensor

/-- **Injectivity permanence for `InjectiveTensor`**: if `u : E₁ →L[𝕜] E₂` and `v : F₁ →L[𝕜] F₂`
are injective topological homomorphisms into polynormable spaces over `[RCLike 𝕜]`, then
`InjectiveTensor.map u v` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map {u : E₁ →L[𝕜] E₂} {v : F₁ →L[𝕜] F₂}
    (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap)
    (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism (map u v).toLinearMap := by
  have hws_comp : WithSeminorms ((seminormFamily 𝕜 E₂ F₂).comp (map u v).toLinearMap) := by
    refine (withSeminorms (𝕜 := 𝕜) (E := E₁) (F := F₁)).congr ?_ ?_
    · rintro ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
      refine ⟨{(⟨p₂.comp u.toLinearMap, hp₂.comp u.continuous⟩,
        ⟨q₂.comp v.toLinearMap, hq₂.comp v.continuous⟩)}, 1, fun w ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change (p₂.injectiveTensor q₂)
          (TensorProduct.map u.toLinearMap v.toLinearMap w.toTensorProduct) ≤
        ((p₂.comp u.toLinearMap).injectiveTensor (q₂.comp v.toLinearMap)) w.toTensorProduct
      exact (Seminorm.injectiveTensor_map_eq u.toLinearMap v.toLinearMap p₂ q₂ w.toTensorProduct).le
    · rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩
      obtain ⟨p₂, hp₂, hp_le⟩ := Seminorm.exists_le_comp_of_isInducing hp₁ hu.isEmbedding.isInducing
      obtain ⟨q₂, hq₂, hq_le⟩ := Seminorm.exists_le_comp_of_isInducing hq₁ hv.isEmbedding.isInducing
      refine ⟨{(⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩)}, 1, fun w ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change (p₁.injectiveTensor q₁) w.toTensorProduct ≤
        (p₂.injectiveTensor q₂) (TensorProduct.map u.toLinearMap v.toLinearMap w.toTensorProduct)
      rw [Seminorm.injectiveTensor_map_eq]
      exact Seminorm.injectiveTensor_mono hp_le hq_le w.toTensorProduct
  have hind : Topology.IsInducing (map u v) := (LinearMap.isInducing_iff_withSeminorms_comp
    (withSeminorms (𝕜 := 𝕜) (E := E₂) (F := F₂)) (map u v).toLinearMap).mpr hws_comp
  have hinj : Injective (map u v) := by
    obtain ⟨u', hu'⟩ := u.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hu.injective)
    obtain ⟨v', hv'⟩ := v.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hv.injective)
    intro w₁ w₂ hw; apply ext
    have hcomp : (TensorProduct.map u' v').comp (TensorProduct.map u.toLinearMap v.toLinearMap) =
        LinearMap.id := by rw [← TensorProduct.map_comp, hu', hv', TensorProduct.map_id]
    have hw' : TensorProduct.map u.toLinearMap v.toLinearMap w₁.toTensorProduct =
        TensorProduct.map u.toLinearMap v.toLinearMap w₂.toTensorProduct :=
      congrArg toTensorProduct hw
    simpa only [← LinearMap.comp_apply, hcomp, LinearMap.id_apply] using
      congrArg (TensorProduct.map u' v') hw'
  exact ⟨(map u v).continuous, ⟨hind, hinj⟩⟩

/-- Submodule inclusion permanence for `InjectiveTensor`. -/
theorem isInjectiveTopologicalHomomorphism_map_subtypeL
    (S : Submodule 𝕜 E₂) (T : Submodule 𝕜 F₂) :
    LinearMap.IsInjectiveTopologicalHomomorphism (map S.subtypeL T.subtypeL).toLinearMap :=
  isInjectiveTopologicalHomomorphism_map
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

end InjectiveTensor

namespace CompletedInjectiveTensor

/-- **Injectivity permanence for `CompletedInjectiveTensor`**: if `u : E₁ →L[𝕜] E₂` and
`v : F₁ →L[𝕜] F₂` are injective topological homomorphisms into polynormable spaces over
`[RCLike 𝕜]`, then `CompletedInjectiveTensor.map u v` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map {u : E₁ →L[𝕜] E₂} {v : F₁ →L[𝕜] F₂}
    (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap)
    (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism (map u v).toLinearMap := by
  let T := map u v
  let famSrc : SeminormFamily 𝕜 (CompletedInjectiveTensor 𝕜 E₁ F₁) _ :=
    fun pq : {p : Seminorm 𝕜 E₁ // Continuous p} × {q : Seminorm 𝕜 F₁ // Continuous q} ↦
      seminorm pq.1.2 pq.2.2
  let famDst : SeminormFamily 𝕜 (CompletedInjectiveTensor 𝕜 E₂ F₂) _ :=
    fun pq : {p : Seminorm 𝕜 E₂ // Continuous p} × {q : Seminorm 𝕜 F₂ // Continuous q} ↦
      seminorm pq.1.2 pq.2.2
  have hws_comp : WithSeminorms (famDst.comp T.toLinearMap) := by
    refine ((InjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famSrc).congr ?_ ?_
    · rintro ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
      have hpu : Continuous (p₂.comp u.toLinearMap) := hp₂.comp u.continuous
      have hqv : Continuous (q₂.comp v.toLinearMap) := hq₂.comp v.continuous
      refine ⟨{(⟨p₂.comp u.toLinearMap, hpu⟩, ⟨q₂.comp v.toLinearMap, hqv⟩)}, 1, fun z ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]; change seminorm hp₂ hq₂ (T z) ≤ seminorm hpu hqv z
      simpa only [one_mul] using seminorm_map_le hpu hp₂ hqv hq₂ (f := u) (g := v) (C₁ := 1)
        (C₂ := 1) zero_le_one zero_le_one (fun _ ↦ by simp) (fun _ ↦ by simp) z
    · rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩
      obtain ⟨p₂, hp₂, hp_le⟩ := Seminorm.exists_le_comp_of_isInducing hp₁ hu.isEmbedding.isInducing
      obtain ⟨q₂, hq₂, hq_le⟩ := Seminorm.exists_le_comp_of_isInducing hq₁ hv.isEmbedding.isInducing
      refine ⟨{(⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩)}, 1, fun z ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]; change seminorm hp₁ hq₁ z ≤ seminorm hp₂ hq₂ (T z)
      induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_le (continuous_seminorm hp₁ hq₁)
                ((continuous_seminorm hp₂ hq₂).comp T.continuous)
      | ih a =>
        rw [map_coe, seminorm_coe, seminorm_coe, InjectiveTensor.map_apply,
          Seminorm.injectiveTensor_map_eq]
        exact Seminorm.injectiveTensor_mono hp_le hq_le a.toTensorProduct
  have hind : Topology.IsInducing T := (LinearMap.isInducing_iff_withSeminorms_comp
    ((InjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famDst)
    T.toLinearMap).mpr hws_comp
  exact ⟨T.continuous, ⟨hind, hind.injective⟩⟩

/-- Closed-range corollary of `CompletedInjectiveTensor.isInjectiveTopologicalHomomorphism_map`. -/
theorem isClosed_range_map {u : E₁ →L[𝕜] E₂} {v : F₁ →L[𝕜] F₂}
    (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap)
    (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    IsClosed (Set.range (map u v)) :=
  (isInjectiveTopologicalHomomorphism_map hu hv).isClosed_range_of_completeSpace

/-- Submodule inclusion permanence for `CompletedInjectiveTensor`. -/
theorem isInjectiveTopologicalHomomorphism_map_subtypeL
    (S : Submodule 𝕜 E₂) (T : Submodule 𝕜 F₂) :
    LinearMap.IsInjectiveTopologicalHomomorphism (map S.subtypeL T.subtypeL).toLinearMap :=
  isInjectiveTopologicalHomomorphism_map
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

/-- Closed-range corollary for submodule inclusions into `CompletedInjectiveTensor`. -/
theorem isClosed_range_map_subtypeL (S : Submodule 𝕜 E₂) (T : Submodule 𝕜 F₂) :
    IsClosed (Set.range (map S.subtypeL T.subtypeL)) :=
  isClosed_range_map
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩
    ⟨continuous_subtype_val, IsEmbedding.subtypeVal⟩

end CompletedInjectiveTensor

end SubspaceEmbeddingPermanence

/-! ### Equicontinuous subsets of the dual of `InjectiveTensor 𝕜 E F` -/

namespace InjectiveTensor

section DualTmul

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Bilinear tensor pairing `StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 F →ₗ[𝕜]
StrongDual 𝕜 (InjectiveTensor 𝕜 E F)` sending `(f, g)` to `x ⊗ₜ y ↦ f x * g y`. -/
noncomputable def dualTmul :
    StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 (InjectiveTensor 𝕜 E F) :=
  let mkDual (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) : StrongDual 𝕜 (InjectiveTensor 𝕜 E F) :=
    { toLinearMap :=
        (TensorProduct.lift (f.toLinearMap.smulRight g.toLinearMap)).comp (equiv 𝕜 E F).toLinearMap
      cont := by
        let pf : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp f.toLinearMap
        let qg : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp g.toLinearMap
        let φ : StrongDual 𝕜 pf.Pre :=
          (f.toLinearMap.comp pf.ofPre.toLinearMap).mkContinuous 1 fun x ↦ by
            simp [pf, Seminorm.Pre.norm_def]
        let ψ : StrongDual 𝕜 qg.Pre :=
          (g.toLinearMap.comp qg.ofPre.toLinearMap).mkContinuous 1 fun y ↦ by
            simp [qg, Seminorm.Pre.norm_def]
        have hφ : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        have hψ : ‖ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        refine WithSeminorms.continuous_of_isBounded withSeminorms (norm_withSeminorms 𝕜 𝕜) _
          fun _ ↦ ⟨{(⟨pf, continuous_norm.comp f.continuous⟩,
            ⟨qg, continuous_norm.comp g.continuous⟩)}, 1, fun u ↦ ?_⟩
        rw [Finset.sup_singleton, one_smul]
        change ‖TensorProduct.lift (f.toLinearMap.smulRight g.toLinearMap) u.toTensorProduct‖ ≤
          (pf.injectiveTensor qg) u.toTensorProduct
        rw [Seminorm.lift_smulRight_eq_contractStrongDual (φ := φ) (ψ := ψ)
          (fun _ ↦ rfl) (fun _ ↦ rfl)]
        calc ‖ψ (TensorProduct.contractStrongDual 𝕜 pf.Pre qg.Pre
                (TensorProduct.congr pf.toPre qg.toPre u.toTensorProduct) φ)‖
            ≤ ‖ψ‖ * ((pf.injectiveTensor qg) u.toTensorProduct * ‖φ‖) :=
              ψ.le_of_opNorm_le_of_le le_rfl (TensorProduct.norm_contractStrongDual_apply_le _ φ)
          _ ≤ 1 * ((pf.injectiveTensor qg) u.toTensorProduct * 1) := by gcongr
          _ = (pf.injectiveTensor qg) u.toTensorProduct := by ring }
  { toFun := fun f ↦
      { toFun := fun g ↦ mkDual f g
        map_add' := fun g₁ g₂ ↦ continuousLinearMap_ext fun x y ↦ by simp [mkDual, tmul_apply]
        map_smul' := fun c g ↦ continuousLinearMap_ext fun x y ↦ by
          simp [mkDual, tmul_apply, mul_left_comm] }
    map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ continuousLinearMap_ext fun x y ↦ by
      simp [mkDual, tmul_apply, add_mul]
    map_smul' := fun c f ↦ LinearMap.ext fun g ↦ continuousLinearMap_ext fun x y ↦ by
      simp [mkDual, tmul_apply, mul_assoc] }

variable {𝕜 E F}

/-- Pointwise formula for `InjectiveTensor.dualTmul` via `TensorProduct.lift`. -/
theorem dualTmul_apply (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : InjectiveTensor 𝕜 E F) :
    dualTmul 𝕜 E F f g u =
      TensorProduct.lift (f.toLinearMap.smulRight g.toLinearMap) u.toTensorProduct := rfl

@[simp, grind =] theorem dualTmul_tmul (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (x : E) (y : F) :
    dualTmul 𝕜 E F f g (tmul 𝕜 E F x y) = f x * g y := by simp [dualTmul_apply, tmul_apply]

end DualTmul

section BipolarAndEquicontinuity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private lemma mem_polar_closedBall_one_iff {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (p : Seminorm 𝕜 X) (f : StrongDual 𝕜 X) :
    f ∈ StrongDual.polar 𝕜 (p.closedBall 0 1) ↔ ∀ x : X, ‖f x‖ ≤ p x := by
  rw [StrongDual.mem_polar_iff]
  constructor
  · intro hf x
    have hle := Seminorm.le_inv_smul_of_le_one_of_le (p₀ := p)
      (q := (normSeminorm 𝕜 𝕜).comp f.toLinearMap) one_pos fun y hy ↦
        hf y ((Seminorm.mem_closedBall_zero p).mpr hy)
    simpa only [Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
      inv_one, Real.toNNReal_one, one_smul] using hle x
  · intro hf x hx; exact (hf x).trans ((Seminorm.mem_closedBall_zero p).mp hx)

private lemma exists_continuous_seminorm_closedBall_subset {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ p : Seminorm 𝕜 X, Continuous p ∧ p.closedBall 0 1 ⊆ U := by
  have : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  obtain ⟨⟨s, r⟩, hr, hsr⟩ :=
    (PolynormableSpace.withSeminorms 𝕜 X).hasBasis_zero_ball.mem_iff.mp hU
  let p₀ : Seminorm 𝕜 X := s.sup Subtype.val
  have hp₀ : Continuous p₀ := Seminorm.continuous_finsetSup fun q _ ↦ q.2
  let c : ℝ≥0 := (2 / r).toNNReal
  have hc : (c : ℝ) = 2 / r := Real.coe_toNNReal _ (by positivity)
  refine ⟨c • p₀, hp₀.const_smul (c : ℝ), fun x hx ↦ hsr ?_⟩
  rw [Seminorm.mem_closedBall_zero] at hx; rw [Seminorm.mem_ball_zero]
  have h1 : (2 / r) * p₀ x ≤ 1 := by
    simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hc] using hx
  have h2 : p₀ x ≤ r / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r / 2)
    have hcancel : (r / 2) * (2 / r) = 1 := by field_simp [hr.ne']
    linarith [show (r / 2) * ((2 / r) * p₀ x) = p₀ x by rw [← mul_assoc, hcancel, one_mul]]
  linarith

/-- Weak-$*$ bipolar identity for injective cross-seminorms: for continuous seminorms `p` and `q`,
the weak-$*$ image of the polar of the closed unit ball of `InjectiveTensor.seminorm p q` equals
the weak-$*$ closed absolutely convex hull of the tensor products of polars of the closed unit
balls of `p` and `q`. -/
theorem toWeakDual_polar_closedBall_seminorm_eq
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q) :
    StrongDual.toWeakDual ''
        StrongDual.polar 𝕜 ((InjectiveTensor.seminorm p q).closedBall 0 1) =
      closedAbsConvexHull 𝕜
        (StrongDual.toWeakDual ''
          Set.image2 (fun f g ↦ dualTmul 𝕜 E F f g)
            (StrongDual.polar 𝕜 (p.closedBall 0 1))
            (StrongDual.polar 𝕜 (q.closedBall 0 1))) := by
  let S : Set (WeakDual 𝕜 (InjectiveTensor 𝕜 E F)) :=
    StrongDual.toWeakDual '' Set.image2 (fun f g ↦ dualTmul 𝕜 E F f g)
      (StrongDual.polar 𝕜 (p.closedBall 0 1)) (StrongDual.polar 𝕜 (q.closedBall 0 1))
  have hS_ne : S.Nonempty := ⟨StrongDual.toWeakDual (dualTmul 𝕜 E F 0 0),
    ⟨dualTmul 𝕜 E F 0 0, ⟨0, StrongDual.zero_mem_polar _ _, 0, StrongDual.zero_mem_polar _ _, rfl⟩,
      rfl⟩⟩
  ext φ
  obtain ⟨ψ, rfl⟩ := (StrongDual.toWeakDual (𝕜 := 𝕜) (E := InjectiveTensor 𝕜 E F)).surjective φ
  rw [StrongDual.toWeakDual.injective.mem_set_image, StrongDual.mem_polar_iff,
    StrongDual.mem_closedAbsConvexHull_iff hS_ne]
  have heval_mem : ∀ u : InjectiveTensor 𝕜 E F,
      (∀ χ ∈ S, ‖χ u‖ ≤ 1) ↔ (p.injectiveTensor q) u.toTensorProduct ≤ 1 := fun u ↦ by
    rw [Seminorm.injectiveTensor_le_iff_forall_strongDual hp hq zero_le_one]
    constructor
    · intro h f g hf hg
      simpa only [StrongDual.toWeakDual_apply, dualTmul_apply] using
        h (StrongDual.toWeakDual (dualTmul 𝕜 E F f g))
          ⟨dualTmul 𝕜 E F f g, ⟨f, (mem_polar_closedBall_one_iff p f).mpr hf,
            g, (mem_polar_closedBall_one_iff q g).mpr hg, rfl⟩, rfl⟩
    · rintro h _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
      simpa only [StrongDual.toWeakDual_apply, dualTmul_apply] using
        h f g ((mem_polar_closedBall_one_iff p f).mp hf) ((mem_polar_closedBall_one_iff q g).mp hg)
  constructor
  · intro hψ l hl
    obtain ⟨u, hu⟩ := WeakDual.exists_forall_apply_eq_apply l
    rw [hu]
    have hu_le : (p.injectiveTensor q) u.toTensorProduct ≤ 1 :=
      (heval_mem u).mp fun χ hχ ↦ by
        simpa only [hu] using (StrongDual.mem_polar_iff 𝕜 S).mp hl χ hχ
    exact hψ u ((Seminorm.mem_closedBall_zero _).mpr hu_le)
  · intro h u hu
    let l : StrongDual 𝕜 (WeakDual 𝕜 (InjectiveTensor 𝕜 E F)) :=
      ⟨⟨⟨fun χ ↦ χ u, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WeakDual.eval_continuous u⟩
    have hl : l ∈ StrongDual.polar 𝕜 S :=
      (StrongDual.mem_polar_iff 𝕜 S).mpr
        ((heval_mem u).mpr ((Seminorm.mem_closedBall_zero _).mp hu))
    exact h l hl

/-- Characterization of equicontinuous subsets of `(InjectiveTensor 𝕜 E F)'` via polars of
`0`-neighborhoods in `E` and `F`. -/
theorem equicontinuous_strongDual_iff_exists_nhds_polar
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    {H : Set (StrongDual 𝕜 (InjectiveTensor 𝕜 E F))} :
    Equicontinuous (fun (φ : H) (u : InjectiveTensor 𝕜 E F) ↦ (φ : StrongDual 𝕜 _) u) ↔
      ∃ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : F),
        StrongDual.toWeakDual '' H ⊆
          closedAbsConvexHull 𝕜
            (StrongDual.toWeakDual ''
              Set.image2 (fun f g ↦ dualTmul 𝕜 E F f g)
                (StrongDual.polar 𝕜 U) (StrongDual.polar 𝕜 V)) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  rw [StrongDual.equicontinuous_iff_exists_mem_nhds_polar]
  constructor
  · rintro ⟨W, hW, hHW⟩
    obtain ⟨⟨s, r⟩, hr, hsr⟩ :=
      (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).hasBasis_zero_ball.mem_iff.mp hW
    let p₀ : Seminorm 𝕜 E := s.sup fun pq ↦ pq.1.1
    let q : Seminorm 𝕜 F := s.sup fun pq ↦ pq.2.1
    have hp₀ : Continuous p₀ := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2
    have hq : Continuous q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
    let c : ℝ≥0 := (2 / r).toNNReal
    let p : Seminorm 𝕜 E := c • p₀
    have hp : Continuous p := hp₀.const_smul (c : ℝ)
    have hsubW : (seminorm p q).closedBall 0 1 ⊆ W := fun u hu ↦ hsr <| by
      rw [Seminorm.mem_closedBall_zero] at hu; rw [Seminorm.mem_ball_zero]
      have hp₀_le : p₀ ≤ (r / 2).toNNReal • p := fun x ↦ by
        change p₀ x ≤ ((r / 2).toNNReal : ℝ) * ((c : ℝ) * p₀ x)
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), ← mul_assoc]
        have hcancel : (r / 2) * (2 / r) = 1 := by field_simp [hr.ne']
        rw [hcancel, one_mul]
      have hsup_le : (s.sup (seminormFamily 𝕜 E F)) u ≤ (p₀.injectiveTensor q) u.toTensorProduct :=
        Finset.sup_le (fun pq hpq ↦ show seminormFamily 𝕜 E F pq ≤ seminorm p₀ q from fun v ↦
          Seminorm.injectiveTensor_mono
            (Finset.le_sup (f := fun pq : {p : Seminorm 𝕜 E // Continuous p} ×
              {q : Seminorm 𝕜 F // Continuous q} ↦ pq.1.1) hpq)
            (Finset.le_sup (f := fun pq : {p : Seminorm 𝕜 E // Continuous p} ×
              {q : Seminorm 𝕜 F // Continuous q} ↦ pq.2.1) hpq) v.toTensorProduct) u
      have hscale := Seminorm.injectiveTensor_le_of_le_smul hp₀_le
        (by rw [one_smul] : q ≤ (1 : ℝ≥0) • q) u.toTensorProduct
      rw [mul_one, smul_apply, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (by positivity)] at hscale
      have hhalf : (r / 2) * (p.injectiveTensor q) u.toTensorProduct ≤ r / 2 :=
        mul_le_of_le_one_right (by positivity) hu
      linarith [hsup_le.trans hscale]
    refine ⟨p.closedBall 0 1,
      Filter.mem_of_superset (p.ball_mem_nhds hp one_pos) (p.ball_subset_closedBall 0 1),
      q.closedBall 0 1,
      Filter.mem_of_superset (q.ball_mem_nhds hq one_pos) (q.ball_subset_closedBall 0 1), ?_⟩
    rw [← toWeakDual_polar_closedBall_seminorm_eq hp hq]
    exact Set.image_mono (hHW.trans (LinearMap.polar_antitone _ hsubW))
  · rintro ⟨U, hU, V, hV, hsub⟩
    obtain ⟨p, hp, hpU⟩ := exists_continuous_seminorm_closedBall_subset (𝕜 := 𝕜) hU
    obtain ⟨q, hq, hqV⟩ := exists_continuous_seminorm_closedBall_subset (𝕜 := 𝕜) hV
    have hpol_sub : StrongDual.toWeakDual '' H ⊆
        StrongDual.toWeakDual '' StrongDual.polar 𝕜 ((seminorm p q).closedBall 0 1) := by
      rw [toWeakDual_polar_closedBall_seminorm_eq hp hq]
      exact hsub.trans ((closedAbsConvexHull 𝕜).monotone (Set.image_mono
        (Set.image2_subset (LinearMap.polar_antitone _ hpU) (LinearMap.polar_antitone _ hqV))))
    refine ⟨(seminorm p q).closedBall 0 1,
      Filter.mem_of_superset ((seminorm p q).ball_mem_nhds (continuous_seminorm hp hq) one_pos)
        ((seminorm p q).ball_subset_closedBall 0 1), fun φ hφ ↦ ?_⟩
    obtain ⟨ψ, hψ, heq⟩ := hpol_sub (Set.mem_image_of_mem _ hφ)
    exact StrongDual.toWeakDual.injective heq ▸ hψ

/-- Characterization of equicontinuous subsets of `(InjectiveTensor 𝕜 E F)'`: a subset `H` is
equicontinuous iff its weak-$*$ image lies in the weak-$*$ closed absolutely convex hull of
`dualTmul '' (A × B)` for equicontinuous subsets `A ⊆ E'` and `B ⊆ F'`. -/
theorem equicontinuous_strongDual_iff
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    {H : Set (StrongDual 𝕜 (InjectiveTensor 𝕜 E F))} :
    Equicontinuous (fun (φ : H) (u : InjectiveTensor 𝕜 E F) ↦ (φ : StrongDual 𝕜 _) u) ↔
      ∃ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
        Equicontinuous (fun (f : A) (x : E) ↦ (f : StrongDual 𝕜 E) x) ∧
        Equicontinuous (fun (g : B) (y : F) ↦ (g : StrongDual 𝕜 F) y) ∧
        StrongDual.toWeakDual '' H ⊆
          closedAbsConvexHull 𝕜
            (StrongDual.toWeakDual ''
              Set.image2 (fun f g ↦ dualTmul 𝕜 E F f g) A B) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  rw [equicontinuous_strongDual_iff_exists_nhds_polar]
  constructor
  · rintro ⟨U, hU, V, hV, hsub⟩
    exact ⟨StrongDual.polar 𝕜 U, StrongDual.polar 𝕜 V,
      StrongDual.equicontinuous_iff_exists_mem_nhds_polar.mpr ⟨U, hU, Subset.rfl⟩,
      StrongDual.equicontinuous_iff_exists_mem_nhds_polar.mpr ⟨V, hV, Subset.rfl⟩, hsub⟩
  · rintro ⟨A, B, hA, hB, hsub⟩
    obtain ⟨U, hU, hAU⟩ := StrongDual.equicontinuous_iff_exists_mem_nhds_polar.mp hA
    obtain ⟨V, hV, hBV⟩ := StrongDual.equicontinuous_iff_exists_mem_nhds_polar.mp hB
    exact ⟨U, hU, V, hV, hsub.trans ((closedAbsConvexHull 𝕜).monotone
      (Set.image_mono (Set.image2_subset hAU hBV)))⟩

end BipolarAndEquicontinuity

end InjectiveTensor

end LocallyConvex
