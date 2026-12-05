/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complexified
public import TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Symplectic.Complex.Projection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Eigenbundle.Involutive

import PaperLib.Geometry.Complex.AlmostComplexParallelism
import PaperLib.Geometry.Complex.IsothermalSurface
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Complexified Splittings, Bigraded Differential Identities, and Analytic Integrability

On a smooth manifold `(M, J)` carrying a smooth almost-complex structure, this module develops:

1. **`(1, 0) ⊕ (0, 1)` complexified tangent and cotangent splittings**:
   - `TauCeti.AlmostComplexStructure.complexifiedSplittingEquiv` decomposes `ℂ ⊗[ℝ] V` into the
     `±i`-eigenspaces of `J.baseChange`, with conjugation symmetry `eigenspaceConjEquiv` and
     `ℝ`-linear real-part isomorphisms `holomorphicPartEquiv` and `antiholomorphicPartEquiv`.
   - `TauCeti.SmoothAlmostComplexStructure.cotangentSplittingEquiv` decomposes the Banach space
     `TangentSpace I x →L[ℝ] F` of continuous `ℝ`-linear `F`-valued covectors into the closed
     `ℂ`-submodules `oneZeroSubmodule` and `zeroOneSubmodule`, characterized by vanishing of the
     `ℂ`-linear extension on `T_x^{0,1} M` and `T_x^{1,0} M`.
2. **Four-component exterior derivative, `BV_∞` identities, and algebraic integrability**:
   - `TauCeti.SmoothAlmostComplexStructure.nijenhuisDel` (`μ`, bidegree `(2, -1)`) and
     `nijenhuisDelBar` (`μ̄`, bidegree `(-1, 2)`), satisfying `d = μ + ∂ + ∂̄ + μ̄`, conjugation
     exchange, and all seven quadratic bigraded differential identities from `d² = 0`.
   - Six-way algebraic integrability equivalence (`algebraic_integrability_tfae`) on Hausdorff
     finite-dimensional smooth almost-complex manifolds relating `N_J = 0`, `μ = μ̄ = 0`,
     `d = ∂ + ∂̄`, `∂̄² = 0` on `0`- and `1`-forms, and `T^{0,1}` Lie-bracket involutivity.
3. **Analytic integrability, low-dimensional base cases, and glued complex manifolds**:
   - `TauCeti.SmoothAlmostComplexStructure.IsAnalyticallyIntegrable`, complex-manifold charts,
     pullback vanishing of `N_J`, glued complex `n`-manifold structure
     `HermitianManifold.AnalyticallyIntegrableManifold`, unconditional `n = 0` and `n = 1`
     integrability under standard Lean axioms, and an `ℝ⁴` witness with `N_J ≠ 0` and
     `¬ IsAnalyticallyIntegrable` under standard Lean axioms.

## Main declarations

- `TauCeti.AlmostComplexStructure.complexifiedSplittingEquiv`,
  `TauCeti.AlmostComplexStructure.eigenspaceConjEquiv`,
  `TauCeti.AlmostComplexStructure.holomorphicPartEquiv`,
  `TauCeti.AlmostComplexStructure.antiholomorphicPartEquiv`
- `TauCeti.SmoothAlmostComplexStructure.oneZeroSubmodule`,
  `TauCeti.SmoothAlmostComplexStructure.zeroOneSubmodule`,
  `TauCeti.SmoothAlmostComplexStructure.cotangentSplittingEquiv`
- `TauCeti.SmoothAlmostComplexStructure` (`nijenhuisDel`, `nijenhuisDelBar`,
  `mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar`,
  `algebraic_integrability_tfae`)
- `TauCeti.SmoothAlmostComplexStructure.IsAnalyticallyIntegrable`,
  `HermitianManifold.isAnalyticallyIntegrable_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.isAnalyticallyIntegrable_zero`,
  `TauCeti.SmoothAlmostComplexStructure.isAnalyticallyIntegrable_one`,
  `HermitianManifold.exists_not_isAnalyticallyIntegrable_real_four`,
  `HermitianManifold.AnalyticallyIntegrableManifold`
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Function Module Set TauCeti Topology VectorField
open scoped ComplexConjugate ContDiff Manifold TensorProduct TauCeti.ComplexManifold

/-! ### 1. `(1, 0) ⊕ (0, 1)` Complexified Tangent and Cotangent Splittings -/

namespace TauCeti.AlmostComplexStructure

section TangentSplitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)

/-- Complex-linear extension `id_ℂ ⊗ J` of an almost-complex structure `J` to `ℂ ⊗[ℝ] V`. -/
abbrev baseChange : Module.End ℂ (ℂ ⊗[ℝ] V) :=
  J.toLinearMap.baseChange ℂ

/-- Canonical `ℂ`-linear decomposition `(ℂ ⊗[ℝ] V) ≃ₗ[ℂ] V^{1,0} × V^{0,1}` into the
`±i`-eigenspaces of `J.baseChange`, sending `z` to `(π^{1,0}(z), π^{0,1}(z))` with inverse
`(u, w) ↦ u + w`. -/
@[expose] def complexifiedSplittingEquiv :
    (ℂ ⊗[ℝ] V) ≃ₗ[ℂ]
      ↥(Module.End.eigenspace J.baseChange Complex.I) ×
      ↥(Module.End.eigenspace J.baseChange (-Complex.I)) where
  toFun z :=
    (⟨J.holomorphicProjection z, J.holomorphicProjection_apply_mem z⟩,
      ⟨J.antiholomorphicProjection z, J.antiholomorphicProjection_apply_mem z⟩)
  invFun uw := uw.1.1 + uw.2.1
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv z := J.holomorphicProjection_add_antiholomorphicProjection z
  right_inv uw := by
    ext
    · change J.holomorphicProjection (uw.1.1 + uw.2.1) = uw.1.1
      rw [map_add, (J.holomorphicProjection_eq_self_iff _).mpr
          (Module.End.mem_eigenspace_iff.mp uw.1.2),
        (J.holomorphicProjection_eq_zero_iff _).mpr
          (Module.End.mem_eigenspace_iff.mp uw.2.2), add_zero]
    · change J.antiholomorphicProjection (uw.1.1 + uw.2.1) = uw.2.1
      rw [map_add, (J.antiholomorphicProjection_eq_zero_iff _).mpr
          (Module.End.mem_eigenspace_iff.mp uw.1.2),
        (J.antiholomorphicProjection_eq_self_iff _).mpr
          (Module.End.mem_eigenspace_iff.mp uw.2.2), zero_add]

/-- Pointwise evaluation of `complexifiedSplittingEquiv`. -/
@[simp, grind =]
theorem complexifiedSplittingEquiv_apply (z : ℂ ⊗[ℝ] V) :
    J.complexifiedSplittingEquiv z =
      (⟨J.holomorphicProjection z, J.holomorphicProjection_apply_mem z⟩,
        ⟨J.antiholomorphicProjection z, J.antiholomorphicProjection_apply_mem z⟩) := rfl

/-- Evaluation of `complexifiedSplittingEquiv.symm`. -/
@[simp, grind =]
theorem complexifiedSplittingEquiv_symm_apply
    (uw : ↥(Module.End.eigenspace J.baseChange Complex.I) ×
      ↥(Module.End.eigenspace J.baseChange (-Complex.I))) :
    J.complexifiedSplittingEquiv.symm uw = uw.1.1 + uw.2.1 := rfl

/-- Tensor conjugation `tmulConj` sends `V^{1,0}` into `V^{0,1}`. -/
theorem tmulConj_mem_eigenspace_neg_I {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ Module.End.eigenspace J.baseChange Complex.I) :
    tmulConj V z ∈ Module.End.eigenspace J.baseChange (-Complex.I) := by
  rw [Module.End.mem_eigenspace_iff] at hz ⊢
  change J.toLinearMap.baseChange ℂ (tmulConj V z) = -Complex.I • tmulConj V z
  rw [← tmulConj_baseChange, hz, map_smulₛₗ, Complex.conj_I]

/-- Tensor conjugation `tmulConj` sends `V^{0,1}` into `V^{1,0}`. -/
theorem tmulConj_mem_eigenspace_I {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ Module.End.eigenspace J.baseChange (-Complex.I)) :
    tmulConj V z ∈ Module.End.eigenspace J.baseChange Complex.I := by
  rw [Module.End.mem_eigenspace_iff] at hz ⊢
  change J.toLinearMap.baseChange ℂ (tmulConj V z) = Complex.I • tmulConj V z
  rw [← tmulConj_baseChange, hz, neg_smul, map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]

/-- Tensor conjugation maps a complexified vector into `V^{0,1}` if and only if it lies in
`V^{1,0}`. -/
@[grind =]
theorem tmulConj_mem_eigenspace_neg_I_iff {z : ℂ ⊗[ℝ] V} :
    tmulConj V z ∈ Module.End.eigenspace J.baseChange (-Complex.I) ↔
      z ∈ Module.End.eigenspace J.baseChange Complex.I :=
  ⟨fun h ↦ by simpa using J.tmulConj_mem_eigenspace_I h, J.tmulConj_mem_eigenspace_neg_I⟩

/-- Tensor conjugation maps a complexified vector into `V^{1,0}` if and only if it lies in
`V^{0,1}`. -/
@[grind =]
theorem tmulConj_mem_eigenspace_I_iff {z : ℂ ⊗[ℝ] V} :
    tmulConj V z ∈ Module.End.eigenspace J.baseChange Complex.I ↔
      z ∈ Module.End.eigenspace J.baseChange (-Complex.I) :=
  ⟨fun h ↦ by simpa using J.tmulConj_mem_eigenspace_neg_I h, J.tmulConj_mem_eigenspace_I⟩

/-- Conjugate-linear isomorphism `V^{1,0} ≃ₛₗ[starRingEnd ℂ] V^{0,1}` induced by `tmulConj V`. -/
@[expose] def eigenspaceConjEquiv :
    ↥(Module.End.eigenspace J.baseChange Complex.I) ≃ₛₗ[starRingEnd ℂ]
      ↥(Module.End.eigenspace J.baseChange (-Complex.I)) where
  toFun u := ⟨tmulConj V u.1, J.tmulConj_mem_eigenspace_neg_I u.2⟩
  invFun w := ⟨tmulConj V w.1, J.tmulConj_mem_eigenspace_I w.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Underlying tensor coercion of `eigenspaceConjEquiv`. -/
@[simp, grind =]
theorem coe_eigenspaceConjEquiv (u : ↥(Module.End.eigenspace J.baseChange Complex.I)) :
    (J.eigenspaceConjEquiv u : ℂ ⊗[ℝ] V) = tmulConj V u.1 := rfl

/-- Underlying tensor coercion of `eigenspaceConjEquiv.symm`. -/
@[simp, grind =]
theorem coe_eigenspaceConjEquiv_symm (w : ↥(Module.End.eigenspace J.baseChange (-Complex.I))) :
    (J.eigenspaceConjEquiv.symm w : ℂ ⊗[ℝ] V) = tmulConj V w.1 := rfl

/-- `complexifiedSplittingEquiv` intertwines `tmulConj V` with swapping and conjugating the
`(1, 0)` and `(0, 1)` components. -/
theorem complexifiedSplittingEquiv_tmulConj (z : ℂ ⊗[ℝ] V) :
    J.complexifiedSplittingEquiv (tmulConj V z) =
      (J.eigenspaceConjEquiv.symm (J.complexifiedSplittingEquiv z).2,
        J.eigenspaceConjEquiv (J.complexifiedSplittingEquiv z).1) := by
  ext <;> simp

/-- Real-linear isomorphism `V ≃ₗ[ℝ] V^{1,0}` sending `v` to `v^{(1,0)} = ½ (1 ⊗ v - i ⊗ Jv)`. -/
@[expose] def holomorphicPartEquiv :
    V ≃ₗ[ℝ] ↥(Module.End.eigenspace J.baseChange Complex.I) where
  toFun v := ⟨J.holomorphicPart v, J.holomorphicPart_mem_eigenspace_baseChange_I v⟩
  invFun u := (2 : ℝ) • realPart V u.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by dsimp only; rw [realPart_holomorphicPart, smul_smul]; norm_num
  right_inv u := by
    ext; dsimp only; have hu := u.2
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart V u.1,
      one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff] at hu
    apply complexification_ext
    · rw [realPart_holomorphicPart, smul_smul]; norm_num
    · rw [imaginaryPart_holomorphicPart, hu, J.apply_smul, smul_smul]; norm_num

/-- Underlying tensor coercion of `holomorphicPartEquiv`. -/
@[simp, grind =]
theorem coe_holomorphicPartEquiv (v : V) :
    (J.holomorphicPartEquiv v : ℂ ⊗[ℝ] V) = J.holomorphicPart v := rfl

/-- Formula for the inverse `holomorphicPartEquiv.symm`. -/
@[simp, grind =]
theorem holomorphicPartEquiv_symm_apply (u : ↥(Module.End.eigenspace J.baseChange Complex.I)) :
    J.holomorphicPartEquiv.symm u = (2 : ℝ) • realPart V u.1 := rfl

/-- `holomorphicPartEquiv` intertwines `J` on `V` with multiplication by `i` on `V^{1,0}`. -/
@[simp]
theorem holomorphicPartEquiv_apply_J (v : V) :
    J.holomorphicPartEquiv (J v) = Complex.I • J.holomorphicPartEquiv v := by
  ext; exact J.holomorphicPart_apply_apply v

/-- Real-linear isomorphism `V ≃ₗ[ℝ] V^{0,1}` sending `v` to `v^{(0,1)} = ½ (1 ⊗ v + i ⊗ Jv)`. -/
@[expose] def antiholomorphicPartEquiv :
    V ≃ₗ[ℝ] ↥(Module.End.eigenspace J.baseChange (-Complex.I)) where
  toFun v := ⟨J.antiholomorphicPart v, J.antiholomorphicPart_mem_eigenspace_baseChange_neg_I v⟩
  invFun w := (2 : ℝ) • realPart V w.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by dsimp only; rw [realPart_antiholomorphicPart, smul_smul]; norm_num
  right_inv w := by
    ext; dsimp only; have hw := w.2
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart V w.1,
      one_tmul_add_I_tmul_mem_eigenspace_baseChange_neg_I_iff] at hw
    apply complexification_ext
    · rw [realPart_antiholomorphicPart, smul_smul]; norm_num
    · rw [imaginaryPart_antiholomorphicPart, hw, J.apply_smul, smul_smul]; norm_num

/-- Underlying tensor coercion of `antiholomorphicPartEquiv`. -/
@[simp, grind =]
theorem coe_antiholomorphicPartEquiv (v : V) :
    (J.antiholomorphicPartEquiv v : ℂ ⊗[ℝ] V) = J.antiholomorphicPart v := rfl

/-- Formula for the inverse `antiholomorphicPartEquiv.symm`. -/
@[simp, grind =]
theorem antiholomorphicPartEquiv_symm_apply
    (w : ↥(Module.End.eigenspace J.baseChange (-Complex.I))) :
    J.antiholomorphicPartEquiv.symm w = (2 : ℝ) • realPart V w.1 := rfl

/-- `antiholomorphicPartEquiv` intertwines `J` on `V` with multiplication by `-i` on `V^{0,1}`. -/
@[simp]
theorem antiholomorphicPartEquiv_apply_J (v : V) :
    J.antiholomorphicPartEquiv (J v) = -(Complex.I • J.antiholomorphicPartEquiv v) := by
  ext; simp [neg_smul]

end TangentSplitting

end TauCeti.AlmostComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

section CotangentSplitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (x : M)

/-- Continuous `ℂ`-linear precomposition `η ↦ η ∘ J_x` on `TangentSpace I x →L[ℝ] F`. -/
@[expose] def precompJCLM : (TangentSpace I x →L[ℝ] F) →L[ℂ] (TangentSpace I x →L[ℝ] F) where
  toFun η := η.comp (J.toEndomorphism x)
  map_add' η₁ η₂ := ContinuousLinearMap.add_comp η₁ η₂ (J.toEndomorphism x)
  map_smul' (c : ℂ) η := ContinuousLinearMap.smul_comp c η (J.toEndomorphism x)
  cont := ((J.toEndomorphism x).precomp (𝕜₃ := ℝ) F).continuous

/-- Application formula for `precompJCLM`. -/
@[simp]
theorem precompJCLM_apply (η : TangentSpace I x →L[ℝ] F) :
    J.precompJCLM F x η = η.comp (J.toEndomorphism x) := rfl

/-- Continuous `ℂ`-linear `(1, 0)`-projection `η ↦ η^{1,0}` on `TangentSpace I x →L[ℝ] F`. -/
def oneZeroPartCLM : (TangentSpace I x →L[ℝ] F) →L[ℂ] (TangentSpace I x →L[ℝ] F) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℂ (TangentSpace I x →L[ℝ] F) -
    Complex.I • J.precompJCLM F x)

/-- Continuous `ℂ`-linear `(0, 1)`-projection `η ↦ η^{0,1}` on `TangentSpace I x →L[ℝ] F`. -/
def zeroOnePartCLM : (TangentSpace I x →L[ℝ] F) →L[ℂ] (TangentSpace I x →L[ℝ] F) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℂ (TangentSpace I x →L[ℝ] F) +
    Complex.I • J.precompJCLM F x)

/-- Pointwise action of `oneZeroPartCLM` equals `SmoothAlmostComplexStructure.oneZeroPart`. -/
@[simp, grind =]
theorem oneZeroPartCLM_apply (η : TangentSpace I x →L[ℝ] F) :
    J.oneZeroPartCLM F x η = J.oneZeroPart (V := fun _ ↦ F) η := by
  ext v; simp [oneZeroPartCLM, oneZeroPart_apply]

/-- Pointwise action of `zeroOnePartCLM` equals `SmoothAlmostComplexStructure.zeroOnePart`. -/
@[simp, grind =]
theorem zeroOnePartCLM_apply (η : TangentSpace I x →L[ℝ] F) :
    J.zeroOnePartCLM F x η = J.zeroOnePart (V := fun _ ↦ F) η := by
  ext v; simp [zeroOnePartCLM, zeroOnePart_apply]

/-- The `ℂ`-submodule `Λ^{1,0}_x(M; F)` of continuous `ℝ`-linear `(1, 0)`-covectors
`η : T_x M →L[ℝ] F` satisfying `∀ v, η (J x v) = i • η v`. -/
@[expose] def oneZeroSubmodule : Submodule ℂ (TangentSpace I x →L[ℝ] F) where
  carrier := {η | J.IsOneZeroForm (V := fun _ ↦ F) η}
  zero_mem' := J.isOneZeroForm_iff.mpr fun _ ↦ by simp
  add_mem' h₁ h₂ := J.isOneZeroForm_iff.mpr fun v ↦ by
    simp [J.isOneZeroForm_iff.mp h₁ v, J.isOneZeroForm_iff.mp h₂ v, smul_add]
  smul_mem' c η h := J.isOneZeroForm_iff.mpr fun v ↦ by
    simp only [smul_apply, J.isOneZeroForm_iff.mp h v, smul_comm c Complex.I]

/-- The `ℂ`-submodule `Λ^{0,1}_x(M; F)` of continuous `ℝ`-linear `(0, 1)`-covectors
`η : T_x M →L[ℝ] F` satisfying `∀ v, η (J x v) = -(i • η v)`. -/
@[expose] def zeroOneSubmodule : Submodule ℂ (TangentSpace I x →L[ℝ] F) where
  carrier := {η | J.IsZeroOneForm (V := fun _ ↦ F) η}
  zero_mem' := J.isZeroOneForm_iff.mpr fun _ ↦ by simp
  add_mem' h₁ h₂ := J.isZeroOneForm_iff.mpr fun v ↦ by
    rw [add_apply, add_apply, J.isZeroOneForm_iff.mp h₁ v, J.isZeroOneForm_iff.mp h₂ v,
      smul_add, neg_add_rev, add_comm]
  smul_mem' c η h := J.isZeroOneForm_iff.mpr fun v ↦ by
    simp only [smul_apply, J.isZeroOneForm_iff.mp h v, smul_neg, smul_comm c Complex.I]

variable {J F x}

/-- Membership characterization for `oneZeroSubmodule`. -/
@[simp, grind =]
theorem mem_oneZeroSubmodule {η : TangentSpace I x →L[ℝ] F} :
    η ∈ J.oneZeroSubmodule F x ↔ J.IsOneZeroForm (V := fun _ ↦ F) η := Iff.rfl

/-- Membership characterization for `zeroOneSubmodule`. -/
@[simp, grind =]
theorem mem_zeroOneSubmodule {η : TangentSpace I x →L[ℝ] F} :
    η ∈ J.zeroOneSubmodule F x ↔ J.IsZeroOneForm (V := fun _ ↦ F) η := Iff.rfl

/-- Kernel characterization `Λ^{1,0}_x = ker (η ↦ η^{0,1})`. -/
theorem oneZeroSubmodule_def :
    J.oneZeroSubmodule F x = LinearMap.ker (J.zeroOnePartCLM F x).toLinearMap := by
  ext η
  rw [mem_oneZeroSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zeroOnePartCLM_apply]
  exact J.isOneZeroForm_iff_zeroOnePart_eq_zero (V := fun _ ↦ F)

/-- Kernel characterization `Λ^{0,1}_x = ker (η ↦ η^{1,0})`. -/
theorem zeroOneSubmodule_def :
    J.zeroOneSubmodule F x = LinearMap.ker (J.oneZeroPartCLM F x).toLinearMap := by
  ext η
  rw [mem_zeroOneSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, oneZeroPartCLM_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ J.isZeroOneForm_iff.mpr fun v ↦ ?_⟩
  · have hsum := J.oneZeroPart_add_zeroOnePart (V := fun _ ↦ F) η
    rw [h.zeroOnePart_eq, add_eq_right] at hsum; exact hsum
  · have hsum := J.oneZeroPart_add_zeroOnePart (V := fun _ ↦ F) η
    rw [h, zero_add] at hsum; rw [← hsum]
    exact J.isZeroOneForm_iff.mp (J.isZeroOneForm_zeroOnePart (V := fun _ ↦ F) η) v

/-- `oneZeroSubmodule` is a closed subspace of `TangentSpace I x →L[ℝ] F`. -/
theorem isClosed_oneZeroSubmodule :
    IsClosed (J.oneZeroSubmodule F x : Set (TangentSpace I x →L[ℝ] F)) := by
  rw [oneZeroSubmodule_def]; exact isClosed_singleton.preimage (J.zeroOnePartCLM F x).continuous

/-- `zeroOneSubmodule` is a closed subspace of `TangentSpace I x →L[ℝ] F`. -/
theorem isClosed_zeroOneSubmodule :
    IsClosed (J.zeroOneSubmodule F x : Set (TangentSpace I x →L[ℝ] F)) := by
  rw [zeroOneSubmodule_def]; exact isClosed_singleton.preimage (J.oneZeroPartCLM F x).continuous

variable (J F x) in
/-- Continuous `ℂ`-linear cotangent bidegree splitting
`(TangentSpace I x →L[ℝ] F) ≃L[ℂ] Λ^{1,0}_x(M; F) × Λ^{0,1}_x(M; F)` sending `η` to
`(η^{1,0}, η^{0,1})` with inverse `(α, β) ↦ α + β`. -/
@[expose] def cotangentSplittingEquiv :
    (TangentSpace I x →L[ℝ] F) ≃L[ℂ]
      ↥(J.oneZeroSubmodule F x) × ↥(J.zeroOneSubmodule F x) :=
  ContinuousLinearEquiv.equivOfInverse
    (((J.oneZeroPartCLM F x).codRestrict (J.oneZeroSubmodule F x) fun η ↦ by
        rw [oneZeroPartCLM_apply, mem_oneZeroSubmodule]
        exact J.isOneZeroForm_oneZeroPart (V := fun _ ↦ F) η).prod
      ((J.zeroOnePartCLM F x).codRestrict (J.zeroOneSubmodule F x) fun η ↦ by
        rw [zeroOnePartCLM_apply, mem_zeroOneSubmodule]
        exact J.isZeroOneForm_zeroOnePart (V := fun _ ↦ F) η))
    ((J.oneZeroSubmodule F x).subtypeL.comp
        (ContinuousLinearMap.fst ℂ ↥(J.oneZeroSubmodule F x) ↥(J.zeroOneSubmodule F x)) +
      (J.zeroOneSubmodule F x).subtypeL.comp
        (ContinuousLinearMap.snd ℂ ↥(J.oneZeroSubmodule F x) ↥(J.zeroOneSubmodule F x)))
    (fun η ↦ by simpa using J.oneZeroPart_add_zeroOnePart (V := fun _ ↦ F) η)
    (fun αβ ↦ by
      ext v
      · have h2 : J.oneZeroPart (V := fun _ ↦ F) αβ.2.1 = 0 := by
          simpa using J.zeroOneSubmodule_def.le αβ.2.2
        simp [(mem_oneZeroSubmodule.mp αβ.1.2).oneZeroPart_eq, h2]
      · have h1 : J.zeroOnePart (V := fun _ ↦ F) αβ.1.1 = 0 := by
          simpa using J.oneZeroSubmodule_def.le αβ.1.2
        simp [h1, (mem_zeroOneSubmodule.mp αβ.2.2).zeroOnePart_eq])

/-- Evaluation of `cotangentSplittingEquiv`. -/
@[simp, grind =]
theorem cotangentSplittingEquiv_apply (η : TangentSpace I x →L[ℝ] F) :
    J.cotangentSplittingEquiv F x η =
      (⟨J.oneZeroPart (V := fun _ ↦ F) η,
          mem_oneZeroSubmodule.mpr (J.isOneZeroForm_oneZeroPart (V := fun _ ↦ F) η)⟩,
        ⟨J.zeroOnePart (V := fun _ ↦ F) η,
          mem_zeroOneSubmodule.mpr (J.isZeroOneForm_zeroOnePart (V := fun _ ↦ F) η)⟩) := by
  ext v <;> simp [cotangentSplittingEquiv]

/-- Evaluation of `cotangentSplittingEquiv.symm`. -/
@[simp, grind =]
theorem cotangentSplittingEquiv_symm_apply
    (αβ : ↥(J.oneZeroSubmodule F x) × ↥(J.zeroOneSubmodule F x)) :
    (J.cotangentSplittingEquiv F x).symm αβ = αβ.1.1 + αβ.2.1 := rfl

/-- An `F`-valued covector `η : T_x M →L[ℝ] F` belongs to `oneZeroSubmodule` if and only if its
`ℂ`-linear extension `η.toLinearMap.liftBaseChange ℂ` vanishes on `T_x^{0,1} M`. -/
theorem mem_oneZeroSubmodule_iff_eigenspace_neg_I_le_ker {η : TangentSpace I x →L[ℝ] F} :
    η ∈ J.oneZeroSubmodule F x ↔
      Module.End.eigenspace (J.almostComplexStructureAt x).baseChange (-Complex.I) ≤
        LinearMap.ker (η.toLinearMap.liftBaseChange ℂ) := by
  rw [mem_oneZeroSubmodule, isOneZeroForm_iff,
    (J.almostComplexStructureAt x).eigenspace_neg_I_le_ker_liftBaseChange_iff η.toLinearMap]
  exact forall_congr' fun _ ↦ by simp

/-- An `F`-valued covector `η : T_x M →L[ℝ] F` belongs to `zeroOneSubmodule` if and only if its
`ℂ`-linear extension `η.toLinearMap.liftBaseChange ℂ` vanishes on `T_x^{1,0} M`. -/
theorem mem_zeroOneSubmodule_iff_eigenspace_I_le_ker {η : TangentSpace I x →L[ℝ] F} :
    η ∈ J.zeroOneSubmodule F x ↔
      Module.End.eigenspace (J.almostComplexStructureAt x).baseChange Complex.I ≤
        LinearMap.ker (η.toLinearMap.liftBaseChange ℂ) := by
  rw [mem_zeroOneSubmodule, isZeroOneForm_iff,
    (J.almostComplexStructureAt x).eigenspace_I_le_ker_liftBaseChange_iff η.toLinearMap]
  exact forall_congr' fun _ ↦ by simp [neg_smul]

end CotangentSplitting

/-! ### 2. Four-Component Exterior Derivative, `BV_∞` Identities, and Algebraic Integrability -/

section FourComponentExteriorDeriv

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (J : SmoothAlmostComplexStructure I M) {k : ℕ}

/-- The `(2, -1)` Nijenhuis differential component `μ : Ω^k(M; F) →ₗ[ℂ] Ω^{k+1}(M; F)`, sending
`φ` to `∑_{p + q = k, q ≥ 1} Π^{p+2, q-1}(d(Π^{p, q} φ))`. -/
def nijenhuisDel : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq ↦ 1 ≤ pq.2),
    J.typeProjection (pq.1 + 2) (pq.2 - 1) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, SmoothForm.mextDerivₗ_smul]

/-- The `(-1, 2)` Nijenhuis differential component `μ̄ : Ω^k(M; F) →ₗ[ℂ] Ω^{k+1}(M; F)`, sending
`φ` to `∑_{p + q = k, p ≥ 1} Π^{p-1, q+2}(d(Π^{p, q} φ))`. -/
def nijenhuisDelBar : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq ↦ 1 ≤ pq.1),
    J.typeProjection (pq.1 - 1) (pq.2 + 2) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, SmoothForm.mextDerivₗ_smul]

/-- Definitional formula for `TauCeti.SmoothAlmostComplexStructure.nijenhuisDel`. -/
theorem nijenhuisDel_def (φ : SmoothForm I M F k) :
    J.nijenhuisDel φ = ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq ↦ 1 ≤ pq.2),
      J.typeProjection (pq.1 + 2) (pq.2 - 1)
        (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) := by rfl

/-- Definitional formula for `TauCeti.SmoothAlmostComplexStructure.nijenhuisDelBar`. -/
theorem nijenhuisDelBar_def (φ : SmoothForm I M F k) :
    J.nijenhuisDelBar φ = ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq ↦ 1 ≤ pq.1),
      J.typeProjection (pq.1 - 1) (pq.2 + 2)
        (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) := by rfl

/-- Unfiltered antidiagonal expression for `nijenhuisDel`. -/
theorem nijenhuisDel_eq_sum_antidiagonal (φ : SmoothForm I M F k) :
    J.nijenhuisDel φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection (pq.1 + 2) (pq.2 - 1)
        (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) := by
  rw [nijenhuisDel_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun pq hpq hnot ↦ ?_
  have hpq_eq := Finset.mem_antidiagonal.mp hpq
  simp only [Finset.mem_filter, hpq, true_and, not_le] at hnot
  rw [J.typeProjection_eq_zero (by omega)]; rfl

/-- Unfiltered antidiagonal expression for `nijenhuisDelBar`. -/
theorem nijenhuisDelBar_eq_sum_antidiagonal (φ : SmoothForm I M F k) :
    J.nijenhuisDelBar φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection (pq.1 - 1) (pq.2 + 2)
        (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) := by
  rw [nijenhuisDelBar_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun pq hpq hnot ↦ ?_
  have hpq_eq := Finset.mem_antidiagonal.mp hpq
  simp only [Finset.mem_filter, hpq, true_and, not_le] at hnot
  rw [J.typeProjection_eq_zero (by omega)]; rfl

/-- `nijenhuisDel` vanishes identically on `0`-forms. -/
@[simp]
theorem nijenhuisDel_zero_deg (f : SmoothForm I M F 0) : J.nijenhuisDel f = 0 := by
  rw [nijenhuisDel_def]
  exact Finset.sum_eq_zero fun _ hpq ↦ by
    have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
    have := (Finset.mem_filter.mp hpq).2; omega

/-- `nijenhuisDelBar` vanishes identically on `0`-forms. -/
@[simp]
theorem nijenhuisDelBar_zero_deg (f : SmoothForm I M F 0) : J.nijenhuisDelBar f = 0 := by
  rw [nijenhuisDelBar_def]
  exact Finset.sum_eq_zero fun _ hpq ↦ by
    have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
    have := (Finset.mem_filter.mp hpq).2; omega

end FourComponentExteriorDeriv

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothForm

section NijenhuisDelOfType

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {J : SmoothAlmostComplexStructure I M}
  {k p q : ℕ} {φ : SmoothForm I M F k}

/-- On a pure `(p, q)`-form `φ`, `J.nijenhuisDel φ = Π^{p+2, q-1}(d φ)`. -/
theorem IsOfType.nijenhuisDel_eq (hφ : φ.IsOfType J p q) :
    J.nijenhuisDel φ = J.typeProjection (p + 2) (q - 1) (mextDerivₗ I k φ) := by
  rw [J.nijenhuisDel_eq_sum_antidiagonal,
    Finset.sum_eq_single (p, q) _ fun h ↦ absurd hφ.add_eq (Finset.mem_antidiagonal.not.mp h),
    hφ.typeProjection_self]
  intro pq _ hne
  rw [hφ.typeProjection_of_ne (by simpa using hne), map_zero, map_zero]

/-- On a pure `(p, q)`-form `φ`, `J.nijenhuisDelBar φ = Π^{p-1, q+2}(d φ)`. -/
theorem IsOfType.nijenhuisDelBar_eq (hφ : φ.IsOfType J p q) :
    J.nijenhuisDelBar φ = J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k φ) := by
  rw [J.nijenhuisDelBar_eq_sum_antidiagonal,
    Finset.sum_eq_single (p, q) _ fun h ↦ absurd hφ.add_eq (Finset.mem_antidiagonal.not.mp h),
    hφ.typeProjection_self]
  intro pq _ hne
  rw [hφ.typeProjection_of_ne (by simpa using hne), map_zero, map_zero]

/-- On a `(p, 0)`-form, `nijenhuisDel` vanishes. -/
theorem IsOfType.nijenhuisDel_eq_zero_of_zero_right (hφ : φ.IsOfType J p 0) :
    J.nijenhuisDel φ = 0 := by
  have hk := hφ.add_eq; rw [hφ.nijenhuisDel_eq, J.typeProjection_eq_zero (by omega)]; rfl

/-- On a `(0, q)`-form, `nijenhuisDelBar` vanishes. -/
theorem IsOfType.nijenhuisDelBar_eq_zero_of_zero_left (hφ : φ.IsOfType J 0 q) :
    J.nijenhuisDelBar φ = 0 := by
  have hk := hφ.add_eq; rw [hφ.nijenhuisDelBar_eq, J.typeProjection_eq_zero (by omega)]; rfl

/-- If `φ` has type `(p, q + 1)`, then `J.nijenhuisDel φ` has type `(p + 2, q)`. -/
theorem IsOfType.nijenhuisDel (hφ : φ.IsOfType J p (q + 1)) :
    (J.nijenhuisDel φ).IsOfType J (p + 2) q := by
  have hk := hφ.add_eq; rw [hφ.nijenhuisDel_eq, Nat.add_sub_cancel]
  exact J.isOfType_typeProjection (by omega) _

/-- If `φ` has type `(p + 1, q)`, then `J.nijenhuisDelBar φ` has type `(p, q + 2)`. -/
theorem IsOfType.nijenhuisDelBar (hφ : φ.IsOfType J (p + 1) q) :
    (J.nijenhuisDelBar φ).IsOfType J p (q + 2) := by
  have hk := hφ.add_eq; rw [hφ.nijenhuisDelBar_eq, Nat.add_sub_cancel]
  exact J.isOfType_typeProjection (by omega) _

end NijenhuisDelOfType

end TauCeti.SmoothForm

namespace TauCeti.SmoothAlmostComplexStructure

section BVIdentities

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] (J : SmoothAlmostComplexStructure I M) {k : ℕ}

/-- **Four-component decomposition of the exterior derivative**: on any smooth almost-complex
manifold `(M, J)`, `d φ = μ φ + ∂ φ + ∂̄ φ + μ̄ φ`. -/
theorem mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar
    (φ : SmoothForm I M F k) :
    mextDerivₗ I k φ = J.nijenhuisDel φ + J.del φ + J.delBar φ + J.nijenhuisDelBar φ :=
  J.map_eq_of_forall_isOfType
    (g := (J.nijenhuisDel + J.del + J.delBar + J.nijenhuisDelBar).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ by
      simp only [LinearMap.restrictScalars_apply, LinearMap.add_apply,
        hψ.nijenhuisDel_eq, hψ.del_eq, hψ.delBar_eq, hψ.nijenhuisDelBar_eq]
      exact hψ.mextDerivₗ_eq_typeProjection_add)
    φ

/-- Conjugate-linear coefficient maps intertwine `nijenhuisDel` and `nijenhuisDelBar`. -/
theorem mapCoeff_nijenhuisDel_of_map_smul_conj {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L : F →L[ℝ] G} (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v) (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.nijenhuisDel φ) = J.nijenhuisDelBar (SmoothForm.mapCoeff L φ) :=
  J.map_eq_of_forall_isOfType
    (f := SmoothForm.mapCoeff L ∘ₗ (J.nijenhuisDel (F := F) (k := k)).restrictScalars ℝ)
    (g := (J.nijenhuisDelBar (F := G) (k := k)).restrictScalars ℝ ∘ₗ SmoothForm.mapCoeff L)
    (fun _ _ _ _ hψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        hψ.nijenhuisDel_eq, (hψ.mapCoeff_of_map_smul_conj hL).nijenhuisDelBar_eq,
        J.mapCoeff_typeProjection_of_map_smul_conj hL, SmoothForm.mextDerivₗ_mapCoeff])
    φ

/-- Conjugate-linear coefficient maps intertwine `nijenhuisDelBar` and `nijenhuisDel`. -/
theorem mapCoeff_nijenhuisDelBar_of_map_smul_conj {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {L : F →L[ℝ] G} (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.nijenhuisDelBar φ) = J.nijenhuisDel (SmoothForm.mapCoeff L φ) :=
  J.map_eq_of_forall_isOfType
    (f := SmoothForm.mapCoeff L ∘ₗ (J.nijenhuisDelBar (F := F) (k := k)).restrictScalars ℝ)
    (g := (J.nijenhuisDel (F := G) (k := k)).restrictScalars ℝ ∘ₗ SmoothForm.mapCoeff L)
    (fun _ _ _ _ hψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        hψ.nijenhuisDelBar_eq, (hψ.mapCoeff_of_map_smul_conj hL).nijenhuisDel_eq,
        J.mapCoeff_typeProjection_of_map_smul_conj hL, SmoothForm.mextDerivₗ_mapCoeff])
    φ

/-- Complex conjugation exchanges `μ` and `μ̄`: `conj (μ φ) = μ̄ (conj φ)`. -/
@[simp]
theorem mapCoeff_conj_nijenhuisDel (φ : SmoothForm I M ℂ k) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.nijenhuisDel φ) =
      J.nijenhuisDelBar (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) :=
  J.mapCoeff_nijenhuisDel_of_map_smul_conj (fun _ _ ↦ by simp) φ

/-- Complex conjugation exchanges `μ̄` and `μ`: `conj (μ̄ φ) = μ (conj φ)`. -/
@[simp]
theorem mapCoeff_conj_nijenhuisDelBar (φ : SmoothForm I M ℂ k) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.nijenhuisDelBar φ) =
      J.nijenhuisDel (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) :=
  J.mapCoeff_nijenhuisDelBar_of_map_smul_conj (fun _ _ ↦ by simp) φ

private def IsSignedTypeOrZero {l : ℕ} (ψ : SmoothForm I M F l) (a b : ℤ) : Prop :=
  ψ = 0 ∨ ∃ p q : ℕ, (p : ℤ) = a ∧ (q : ℤ) = b ∧ ψ.IsOfType J p q

private lemma IsSignedTypeOrZero.congr {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ : SmoothForm I M F l} {a a' b b' : ℤ} (h : J.IsSignedTypeOrZero ψ a b) (ha : a = a')
    (hb : b = b') : J.IsSignedTypeOrZero ψ a' b' := by subst ha hb; exact h

private lemma IsSignedTypeOrZero.add {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ₁ ψ₂ : SmoothForm I M F l} {a b : ℤ} (h₁ : J.IsSignedTypeOrZero ψ₁ a b)
    (h₂ : J.IsSignedTypeOrZero ψ₂ a b) : J.IsSignedTypeOrZero (ψ₁ + ψ₂) a b := by
  rcases h₁ with rfl | ⟨p₁, q₁, rfl, rfl, h₁⟩
  · rwa [zero_add]
  · rcases h₂ with rfl | ⟨_, _, hp, hq, h₂⟩
    · rw [add_zero]; exact Or.inr ⟨p₁, q₁, rfl, rfl, h₁⟩
    · obtain rfl := Int.ofNat.inj hp.symm; obtain rfl := Int.ofNat.inj hq.symm
      exact Or.inr ⟨p₁, q₁, rfl, rfl, h₁.add h₂⟩

private lemma IsSignedTypeOrZero.nijenhuisDel {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ : SmoothForm I M F l} {a b : ℤ} (h : J.IsSignedTypeOrZero ψ a b) :
    J.IsSignedTypeOrZero (J.nijenhuisDel ψ) (a + 2) (b - 1) := by
  rcases h with rfl | ⟨p, _ | q', rfl, rfl, h⟩
  exacts [Or.inl (map_zero _), Or.inl h.nijenhuisDel_eq_zero_of_zero_right,
    Or.inr ⟨p + 2, q', by omega, by omega, h.nijenhuisDel⟩]

private lemma IsSignedTypeOrZero.del {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ : SmoothForm I M F l} {a b : ℤ} (h : J.IsSignedTypeOrZero ψ a b) :
    J.IsSignedTypeOrZero (J.del ψ) (a + 1) b := by
  rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
  exacts [Or.inl (map_zero _), Or.inr ⟨p + 1, q, by omega, rfl, h.del⟩]

private lemma IsSignedTypeOrZero.delBar {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ : SmoothForm I M F l} {a b : ℤ} (h : J.IsSignedTypeOrZero ψ a b) :
    J.IsSignedTypeOrZero (J.delBar ψ) a (b + 1) := by
  rcases h with rfl | ⟨p, q, rfl, rfl, h⟩
  exacts [Or.inl (map_zero _), Or.inr ⟨p, q + 1, rfl, by omega, h.delBar⟩]

private lemma IsSignedTypeOrZero.nijenhuisDelBar {J : SmoothAlmostComplexStructure I M} {l : ℕ}
    {ψ : SmoothForm I M F l} {a b : ℤ} (h : J.IsSignedTypeOrZero ψ a b) :
    J.IsSignedTypeOrZero (J.nijenhuisDelBar ψ) (a - 1) (b + 2) := by
  rcases h with rfl | ⟨_ | p', q, rfl, rfl, h⟩
  exacts [Or.inl (map_zero _), Or.inl h.nijenhuisDelBar_eq_zero_of_zero_left,
    Or.inr ⟨p', q + 2, by omega, by omega, h.nijenhuisDelBar⟩]

private lemma eq_zero_of_fintype_sum_isSignedTypeOrZero {ι : Type*} [Fintype ι] {l : ℕ}
    {ψ : ι → SmoothForm I M F l} {a b : ι → ℤ} (hinj : Function.Injective fun i ↦ (a i, b i))
    (htype : ∀ i, J.IsSignedTypeOrZero (ψ i) (a i) (b i)) (hsum : ∑ i, ψ i = 0) (i₀ : ι) :
    ψ i₀ = 0 := by
  rcases htype i₀ with h0 | ⟨p₀, q₀, hp₀, hq₀, hi₀⟩
  · exact h0
  · have hproj := congrArg (J.typeProjection p₀ q₀) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single i₀] at hproj
    · rwa [hi₀.typeProjection_self] at hproj
    · intro i _ hne
      rcases htype i with h0 | ⟨p, q, hp, hq, hi⟩
      · rw [h0, map_zero]
      · refine hi.typeProjection_of_ne fun heq ↦ hne <| hinj ?_
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Prod.ext (hp.symm.trans hp₀) (hq.symm.trans hq₀)
    · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma bv_seven_components_of_isOfType {p q : ℕ} {φ : SmoothForm I M F k}
    (hφ : φ.IsOfType J p q) (m : Fin 7) :
    (![J.nijenhuisDel (J.nijenhuisDel φ),
       J.nijenhuisDel (J.del φ) + J.del (J.nijenhuisDel φ),
       J.del (J.del φ) + J.nijenhuisDel (J.delBar φ) + J.delBar (J.nijenhuisDel φ),
       J.del (J.delBar φ) + J.delBar (J.del φ) +
         J.nijenhuisDel (J.nijenhuisDelBar φ) + J.nijenhuisDelBar (J.nijenhuisDel φ),
       J.delBar (J.delBar φ) + J.nijenhuisDelBar (J.del φ) + J.del (J.nijenhuisDelBar φ),
       J.nijenhuisDelBar (J.delBar φ) + J.delBar (J.nijenhuisDelBar φ),
       J.nijenhuisDelBar (J.nijenhuisDelBar φ)] :
      Fin 7 → SmoothForm I M F (k + 1 + 1)) m = 0 := by
  have hbase : J.IsSignedTypeOrZero φ p q := Or.inr ⟨p, q, rfl, rfl, hφ⟩
  refine J.eq_zero_of_fintype_sum_isSignedTypeOrZero
    (a := fun i : Fin 7 ↦ (p : ℤ) + 4 - i.1) (b := fun i : Fin 7 ↦ (q : ℤ) - 2 + i.1)
    (fun i j hij ↦ Fin.ext (by have := (Prod.mk.inj hij).1; omega)) (fun i ↦ ?_) ?_ m
  · fin_cases i <;> dsimp only [Fin.val_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · exact hbase.nijenhuisDel.nijenhuisDel.congr (by omega) (by omega)
    · exact (hbase.del.nijenhuisDel.congr (by omega) (by omega)).add
        (hbase.nijenhuisDel.del.congr (by omega) (by omega))
    · exact ((hbase.del.del.congr (by omega) (by omega)).add
        (hbase.delBar.nijenhuisDel.congr (by omega) (by omega))).add
        (hbase.nijenhuisDel.delBar.congr (by omega) (by omega))
    · exact (((hbase.delBar.del.congr (by omega) (by omega)).add
        (hbase.del.delBar.congr (by omega) (by omega))).add
        (hbase.nijenhuisDelBar.nijenhuisDel.congr (by omega) (by omega))).add
        (hbase.nijenhuisDel.nijenhuisDelBar.congr (by omega) (by omega))
    · exact ((hbase.delBar.delBar.congr (by omega) (by omega)).add
        (hbase.del.nijenhuisDelBar.congr (by omega) (by omega))).add
        (hbase.nijenhuisDelBar.del.congr (by omega) (by omega))
    · exact (hbase.delBar.nijenhuisDelBar.congr (by omega) (by omega)).add
        (hbase.nijenhuisDelBar.delBar.congr (by omega) (by omega))
    · exact hbase.nijenhuisDelBar.nijenhuisDelBar.congr (by omega) (by omega)
  · have hd2 : mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := F) k) φ
    rw [J.mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar φ,
      J.mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar] at hd2
    simp only [map_add] at hd2; rw [Fin.sum_univ_seven]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [← hd2]; abel

/-- **First `BV_∞` identity**: `μ (μ φ) = 0` in all degrees. -/
@[simp]
theorem nijenhuisDel_nijenhuisDel (φ : SmoothForm I M F k) :
    J.nijenhuisDel (J.nijenhuisDel φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDel ∘ₗ J.nijenhuisDel).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 0) φ

/-- **Second `BV_∞` identity**: `μ (∂ φ) + ∂ (μ φ) = 0` in all degrees. -/
theorem nijenhuisDel_del_add_del_nijenhuisDel (φ : SmoothForm I M F k) :
    J.nijenhuisDel (J.del φ) + J.del (J.nijenhuisDel φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDel ∘ₗ J.del + J.del ∘ₗ J.nijenhuisDel).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 1) φ

/-- **Third `BV_∞` identity**: `∂ (∂ φ) + μ (∂̄ φ) + ∂̄ (μ φ) = 0` in all degrees. -/
theorem del_del_add_nijenhuisDel_delBar_add_delBar_nijenhuisDel (φ : SmoothForm I M F k) :
    J.del (J.del φ) + J.nijenhuisDel (J.delBar φ) + J.delBar (J.nijenhuisDel φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.del ∘ₗ J.del + J.nijenhuisDel ∘ₗ J.delBar +
      J.delBar ∘ₗ J.nijenhuisDel).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 2) φ

/-- **Fourth `BV_∞` identity**: `∂ (∂̄ φ) + ∂̄ (∂ φ) + μ (μ̄ φ) + μ̄ (μ φ) = 0` in all degrees. -/
theorem del_delBar_add_delBar_del_add_nijenhuisDel_nijenhuisDelBar_add_nijenhuisDelBar_nijenhuisDel
    (φ : SmoothForm I M F k) :
    J.del (J.delBar φ) + J.delBar (J.del φ) +
      J.nijenhuisDel (J.nijenhuisDelBar φ) + J.nijenhuisDelBar (J.nijenhuisDel φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.del ∘ₗ J.delBar + J.delBar ∘ₗ J.del + J.nijenhuisDel ∘ₗ J.nijenhuisDelBar +
      J.nijenhuisDelBar ∘ₗ J.nijenhuisDel).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 3) φ

/-- **Fifth `BV_∞` identity**: `∂̄ (∂̄ φ) + μ̄ (∂ φ) + ∂ (μ̄ φ) = 0` in all degrees. -/
theorem delBar_delBar_add_nijenhuisDelBar_del_add_del_nijenhuisDelBar (φ : SmoothForm I M F k) :
    J.delBar (J.delBar φ) + J.nijenhuisDelBar (J.del φ) + J.del (J.nijenhuisDelBar φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.delBar ∘ₗ J.delBar + J.nijenhuisDelBar ∘ₗ J.del +
      J.del ∘ₗ J.nijenhuisDelBar).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 4) φ

/-- **Sixth `BV_∞` identity**: `μ̄ (∂̄ φ) + ∂̄ (μ̄ φ) = 0` in all degrees. -/
theorem nijenhuisDelBar_delBar_add_delBar_nijenhuisDelBar (φ : SmoothForm I M F k) :
    J.nijenhuisDelBar (J.delBar φ) + J.delBar (J.nijenhuisDelBar φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDelBar ∘ₗ J.delBar + J.delBar ∘ₗ J.nijenhuisDelBar).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 5) φ

/-- **Seventh `BV_∞` identity**: `μ̄ (μ̄ φ) = 0` in all degrees. -/
@[simp]
theorem nijenhuisDelBar_nijenhuisDelBar (φ : SmoothForm I M F k) :
    J.nijenhuisDelBar (J.nijenhuisDelBar φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDelBar ∘ₗ J.nijenhuisDelBar).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ J.bv_seven_components_of_isOfType hψ 6) φ

/-- In any fixed degree `k`, `d = ∂ + ∂̄` holds on `Ω^k(M; F)` if and only if both `μ = 0` and
`μ̄ = 0` on `Ω^k(M; F)`. -/
theorem forall_mextDerivₗ_eq_del_add_delBar_iff_nijenhuisDel_eq_zero (k : ℕ) :
    (∀ φ : SmoothForm I M F k, mextDerivₗ I k φ = J.del φ + J.delBar φ) ↔
      J.nijenhuisDel (F := F) (k := k) = 0 ∧ J.nijenhuisDelBar (F := F) (k := k) = 0 := by
  refine ⟨fun hd ↦ ?_, fun ⟨hμ, hμb⟩ φ ↦ by
    rw [J.mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar, hμ, hμb]; simp⟩
  have hsum (φ : SmoothForm I M F k) : J.nijenhuisDel φ + J.nijenhuisDelBar φ = 0 := by
    have h1 := J.mextDerivₗ_eq_nijenhuisDel_add_del_add_delBar_add_nijenhuisDelBar φ
    rw [hd φ] at h1
    have h2 := congrArg (· - (J.del φ + J.delBar φ)) h1
    rw [sub_self] at h2
    exact (by abel : J.nijenhuisDel φ + J.nijenhuisDelBar φ = _).trans h2.symm
  have hzero (p q : ℕ) (ψ : SmoothForm I M F k) (hψ : ψ.IsOfType J p q) (i₀ : Fin 2) :
      ![J.nijenhuisDel ψ, J.nijenhuisDelBar ψ] i₀ = 0 :=
    have hbase : J.IsSignedTypeOrZero ψ p q := Or.inr ⟨p, q, rfl, rfl, hψ⟩
    J.eq_zero_of_fintype_sum_isSignedTypeOrZero (ι := Fin 2)
      (ψ := ![J.nijenhuisDel ψ, J.nijenhuisDelBar ψ])
      (a := ![(p : ℤ) + 2, (p : ℤ) - 1]) (b := ![(q : ℤ) - 1, (q : ℤ) + 2])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; all_goals omega)
      (fun i ↦ by fin_cases i <;> [exact hbase.nijenhuisDel; exact hbase.nijenhuisDelBar])
      (by simpa [Fin.sum_univ_two] using hsum ψ) i₀
  exact ⟨LinearMap.ext fun φ ↦ J.map_eq_zero_of_forall_isOfType
      (f := (J.nijenhuisDel (F := F) (k := k)).restrictScalars ℝ)
      (fun p q _ ψ hψ ↦ hzero p q ψ hψ 0) φ,
    LinearMap.ext fun φ ↦ J.map_eq_zero_of_forall_isOfType
      (f := (J.nijenhuisDelBar (F := F) (k := k)).restrictScalars ℝ)
      (fun p q _ ψ hψ ↦ hzero p q ψ hψ 1) φ⟩

end BVIdentities

section AlgebraicIntegrability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)

/-- Vanishing of `J.nijenhuis` kills `J.nijenhuisDel` in every degree and for every coefficient
space `F`. -/
theorem nijenhuisDel_eq_zero_of_nijenhuis_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (hJ : J.nijenhuis = 0) (k : ℕ) :
    J.nijenhuisDel (F := F) (k := k) = 0 :=
  LinearMap.ext fun φ ↦ J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDel (F := F) (k := k)).restrictScalars ℝ)
    (fun _ _ _ _ hψ ↦ by
      rw [LinearMap.restrictScalars_apply, hψ.nijenhuisDel_eq]
      exact hψ.typeProjection_mextDerivₗ_eq_zero_of_nijenhuis_eq_zero hJ (Or.inl rfl)) φ

/-- Vanishing of `J.nijenhuis` kills `J.nijenhuisDelBar` in every degree and for every coefficient
space `F`. -/
theorem nijenhuisDelBar_eq_zero_of_nijenhuis_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (hJ : J.nijenhuis = 0) (k : ℕ) :
    J.nijenhuisDelBar (F := F) (k := k) = 0 :=
  LinearMap.ext fun φ ↦ J.map_eq_zero_of_forall_isOfType
    (f := (J.nijenhuisDelBar (F := F) (k := k)).restrictScalars ℝ)
    (fun p _ _ _ hψ ↦ by
      rw [LinearMap.restrictScalars_apply]
      cases p with
      | zero => exact hψ.nijenhuisDelBar_eq_zero_of_zero_left
      | succ p' =>
        rw [hψ.nijenhuisDelBar_eq]
        exact hψ.typeProjection_mextDerivₗ_eq_zero_of_nijenhuis_eq_zero hJ (Or.inr (by omega))) φ

private lemma exists_smoothForm_zero_del_ne_zero [T2Space M] {x : M}
    {u : TangentSpace 𝓘(ℝ, E) x} (hu : u ≠ 0) :
    ∃ f : SmoothForm 𝓘(ℝ, E) M ℂ 0, (J.del f).1 x ![u] ≠ 0 := by
  let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x u
  have hw_ne : w ≠ 0 := fun h0 ↦ hu <| by
    have hleft := DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) x)) u
    have h0' : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x x) w = 0 := by rw [h0]; exact map_zero _
    exact (hleft.symm.trans h0' : u = 0)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw_ne)
  have hℓ_ne : ℓ w ≠ 0 := by rw [hℓ]; exact norm_ne_zero_iff.mpr hw_ne
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x)
  let g : M → ℝ := fun y ↦ ρ y * ℓ (extChartAt 𝓘(ℝ, E) x y)
  have hℓ_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ℓ := ℓ.contDiff.contMDiff
  have hg_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := fun y ↦ by
    by_cases hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source
    · exact (ρ.contMDiff y).mul ((hℓ_smooth _).comp y
        (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E) x])))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun hm ↦ hy (hρ hm)] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  let hofReal : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM :=
    Complex.ofRealCLM.contDiff.contMDiff
  let f : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) (fun y ↦ (g y : ℂ)),
      (isSmoothForm_ofFunction_iff.mpr (hofReal.comp hg_smooth)).mem_smoothBundleForms⟩
  refine ⟨f, fun hzero ↦ ?_⟩
  have hgeq : g =ᶠ[𝓝 x] fun y ↦ ℓ (extChartAt 𝓘(ℝ, E) x y) := by
    filter_upwards [ρ.eventuallyEq_one] with y hy; simp [g, hy]
  have hd_g : mvfderiv 𝓘(ℝ, E) g x u = ℓ w := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hgeq.mfderiv_eq]
    have h2 := DFunLike.congr_fun (mfderiv_comp x ((hℓ_smooth _).mdifferentiableAt (by simp))
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x))) u
    rwa [ContinuousLinearMap.comp_apply, ℓ.hasFDerivAt.hasMFDerivAt.mfderiv] at h2
  have hd_gc (v : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ f.1 y 0) x v = (mvfderiv 𝓘(ℝ, E) g x v : ℂ) := by
    have hf0 : (fun y ↦ f.1 y 0) = Complex.ofRealCLM ∘ g :=
      funext fun y ↦ RoughForm.ofFunction_apply (I := 𝓘(ℝ, E)) (f := fun y ↦ (g y : ℂ)) y 0
    rw [hf0, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    have h2 := DFunLike.congr_fun (mfderiv_comp x ((hofReal (g x)).mdifferentiableAt (by simp))
      ((hg_smooth x).mdifferentiableAt (by simp))) v
    rwa [ContinuousLinearMap.comp_apply, Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt.mfderiv] at h2
  have hdel := J.del_apply_apply f x u
  rw [hd_gc u, hd_gc (J x u), hzero] at hdel
  have hre := congrArg (fun z : ℂ ↦ (2 * z).re) hdel
  have hre_rhs (a b : ℝ) : (2 * ((2 : ℂ)⁻¹ • ((a : ℂ) - Complex.I • (b : ℂ)))).re = a := by
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]; simp
  simp only [mul_zero, Complex.zero_re] at hre
  rw [hre_rhs, hd_g] at hre; exact hℓ_ne hre.symm

/-- On a Hausdorff finite-dimensional smooth almost-complex manifold, `N_J = 0` if and only if
`∂̄² = 0` on all smooth `ℂ`-valued `0`-forms. -/
theorem nijenhuis_eq_zero_iff_delBar_delBar_zero_eq_zero [T2Space M] :
    J.nijenhuis = 0 ↔ ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 0, J.delBar (J.delBar f) = 0 := by
  refine ⟨fun hJ f ↦ ?_, fun h ↦ ?_⟩
  · have hd0 := (J.forall_mextDerivₗ_eq_del_add_delBar_iff_nijenhuisDel_eq_zero (F := ℂ) 0).mpr
      ⟨J.nijenhuisDel_eq_zero_of_nijenhuis_eq_zero hJ 0,
        J.nijenhuisDelBar_eq_zero_of_nijenhuis_eq_zero hJ 0⟩
    have hd1 := (J.forall_mextDerivₗ_eq_del_add_delBar_iff_nijenhuisDel_eq_zero (F := ℂ) 1).mpr
      ⟨J.nijenhuisDel_eq_zero_of_nijenhuis_eq_zero hJ 1,
        J.nijenhuisDelBar_eq_zero_of_nijenhuis_eq_zero hJ 1⟩
    exact delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar hd0 hd1 f
  · ext x v w; by_contra hne
    obtain ⟨f, hf⟩ := J.exists_smoothForm_zero_del_ne_zero hne
    have hval := J.delBar_delBar_apply f x v w
    rw [h f] at hval
    have hzero : -(4 : ℂ)⁻¹ • (J.del f).1 x ![J.nijenhuis x v w] = 0 := by simpa using hval.symm
    exact hf ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- **Six-way algebraic integrability equivalence**: on a Hausdorff finite-dimensional smooth
almost-complex manifold `(M, J)`, the six conditions
(i) `J.nijenhuis = 0`,
(ii) `μ = 0` and `μ̄ = 0` in all degrees on `ℂ`-valued forms,
(iii) `d = ∂ + ∂̄` on `Ω^k(M; ℂ)` for all `k : ℕ`,
(iv) `d = ∂ + ∂̄` on `Ω^1(M; ℂ)`,
(v) `∂̄² = 0` on `Ω^0(M; ℂ)` and `Ω^1(M; ℂ)`, and
(vi) Lie-bracket involutivity of the `(0, 1)`-eigenbundle `T^{0,1} M`
are mutually equivalent. -/
theorem algebraic_integrability_tfae [T2Space M] :
    List.TFAE
      [J.nijenhuis = 0,
       ∀ k : ℕ, J.nijenhuisDel (F := ℂ) (k := k) = 0 ∧ J.nijenhuisDelBar (F := ℂ) (k := k) = 0,
       ∀ (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k),
         mextDerivₗ 𝓘(ℝ, E) k φ = J.del φ + J.delBar φ,
       ∀ α : SmoothForm 𝓘(ℝ, E) M ℂ 1, mextDerivₗ 𝓘(ℝ, E) 1 α = J.del α + J.delBar α,
       (∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 0, J.delBar (J.delBar f) = 0) ∧
         (∀ α : SmoothForm 𝓘(ℝ, E) M ℂ 1, J.delBar (J.delBar α) = 0),
       IsInvolutiveComplexDistribution 𝓘(ℝ, E)
         (fun x ↦
           Module.End.eigenspace (J.almostComplexStructureAt x).baseChange (-Complex.I))] := by
  tfae_have 1 → 2 := fun hJ k ↦
    ⟨J.nijenhuisDel_eq_zero_of_nijenhuis_eq_zero hJ k,
      J.nijenhuisDelBar_eq_zero_of_nijenhuis_eq_zero hJ k⟩
  tfae_have 2 → 3 := fun h k ↦
    (J.forall_mextDerivₗ_eq_del_add_delBar_iff_nijenhuisDel_eq_zero k).mpr (h k)
  tfae_have 3 → 4 := fun h ↦ h 1
  tfae_have 3 → 5 := fun h ↦
    ⟨delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar (h 0) (h 1),
      delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar (h 1) (h 2)⟩
  tfae_have 5 → 1 := fun h ↦ J.nijenhuis_eq_zero_iff_delBar_delBar_zero_eq_zero.mpr h.1
  tfae_have 4 → 1 := fun hd1 ↦ by
    have hd0 := (J.forall_mextDerivₗ_eq_del_add_delBar_iff_nijenhuisDel_eq_zero (F := ℂ) 0).mpr
      ⟨LinearMap.ext J.nijenhuisDel_zero_deg, LinearMap.ext J.nijenhuisDelBar_zero_deg⟩
    exact J.nijenhuis_eq_zero_iff_delBar_delBar_zero_eq_zero.mpr
      (delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar hd0 hd1)
  tfae_have 6 ↔ 1 := J.isInvolutiveComplexDistribution_eigenspace_neg_I_iff
  tfae_finish

end AlgebraicIntegrability

/-! ### 3. Analytic Integrability, Low-Dimensional Base Cases, and Glued Complex Manifolds -/

section AnalyticIntegrability

/-- A smooth almost-complex structure `J` on `(M, I)` is *analytically integrable of complex
dimension `n`* if every `x : M` lies in the source of a `C^∞` partial diffeomorphism
`φ : PartialDiffeomorph I 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞` that is
`(J, ofComplexManifold (Fin n → ℂ) (Fin n → ℂ))`-pseudoholomorphic on `φ.source`. -/
@[expose] def IsAnalyticallyIntegrable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M) (n : ℕ) : Prop :=
  ∀ x : M, ∃ φ : PartialDiffeomorph I 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞,
    x ∈ φ.source ∧
    IsPseudoholomorphicOn J (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) φ φ.source

/-- Definitional formula for `TauCeti.SmoothAlmostComplexStructure.IsAnalyticallyIntegrable`. -/
theorem isAnalyticallyIntegrable_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M) (n : ℕ) :
    J.IsAnalyticallyIntegrable n =
      ∀ x : M, ∃ φ : PartialDiffeomorph I 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞,
        x ∈ φ.source ∧
        IsPseudoholomorphicOn J (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) φ φ.source := rfl

/-- Equivalence characterization for `IsAnalyticallyIntegrable`. -/
@[simp, grind =]
theorem isAnalyticallyIntegrable_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M} {n : ℕ} :
    J.IsAnalyticallyIntegrable n ↔
      ∀ x : M, ∃ φ : PartialDiffeomorph I 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞,
        x ∈ φ.source ∧
        IsPseudoholomorphicOn J (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) φ φ.source := Iff.rfl

/-- Transporting analytic integrability along a global `C^∞` diffeomorphism `f : M ≃ₘ^∞⟮I, I'⟯ N`
that intertwines `J` and `J'`. -/
theorem IsAnalyticallyIntegrable.of_diffeomorph {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N} {n : ℕ}
    (f : M ≃ₘ^∞⟮I, I'⟯ N) (hf : IsPseudoholomorphic J J' f)
    (hJ' : J'.IsAnalyticallyIntegrable n) : J.IsAnalyticallyIntegrable n := fun x ↦ by
  obtain ⟨ψ, hxψ, hψ_hol⟩ := hJ' (f x)
  let fPD : PartialDiffeomorph I I' M N ∞ :=
    { toPartialEquiv := f.toEquiv.toPartialEquiv
      open_source := isOpen_univ, open_target := isOpen_univ
      contMDiffOn_toFun := f.contMDiff.contMDiffOn
      contMDiffOn_invFun := f.symm.contMDiff.contMDiffOn }
  refine ⟨fPD.trans ψ, ⟨trivial, hxψ⟩, isPseudoholomorphicOn_iff.mpr fun y hy ↦ ?_⟩
  have hψ_at := (isPseudoholomorphicOn_iff.mp hψ_hol (f y) hy.2).isPseudoholomorphicAt_of_mem_nhds
    (ψ.open_source.mem_nhds hy.2)
  exact (hψ_at.comp (isPseudoholomorphic_iff.mp hf y)).isPseudoholomorphicWithinAt

/-- **Necessary condition for analytic integrability**: if `J` is analytically integrable on a
finite-dimensional smooth manifold `(M, J)`, then `J.nijenhuis = 0`. -/
theorem IsAnalyticallyIntegrable.nijenhuis_eq_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {J : SmoothAlmostComplexStructure I M} {n : ℕ} (hJ : J.IsAnalyticallyIntegrable n) :
    J.nijenhuis = 0 := by
  ext x v w
  obtain ⟨φ, hx, hhol⟩ := hJ x
  let ψ : OpenPartialHomeomorph M (Fin n → ℂ) :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source, open_target := φ.open_target
      continuousOn_toFun := φ.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := φ.contMDiffOn_invFun.continuousOn }
  have hN := mfderiv_nijenhuis_of_openPartialHomeomorph ψ φ.contMDiffOn_toFun φ.contMDiffOn_invFun
    hhol hx v w
  rw [nijenhuis_ofComplexManifold] at hN
  have hzero : mfderiv I 𝓘(ℝ, Fin n → ℂ) ψ x (J.nijenhuis x v w) = 0 := by simpa using hN
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin n → ℂ) ∞ ψ x :=
    isLocalDiffeomorphAt_of_eqOn (Φ := φ) hx (fun _ _ ↦ rfl)
  exact (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    (hzero.trans (map_zero _).symm)

/-- **Unconditional zero-dimensional base case (`n = 0`, under standard Lean axioms)**: on any
smooth manifold modelled without boundary on a `0`-dimensional real vector space `E`, every smooth
almost-complex structure `J` is analytically integrable of complex dimension `0`. -/
theorem isAnalyticallyIntegrable_zero {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (hE : Module.finrank ℝ E = 0) :
    J.IsAnalyticallyIntegrable 0 := fun x ↦ by
  have : Subsingleton E := Module.finrank_zero_iff.mp hE
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  let φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin 0 → ℂ) M (Fin 0 → ℂ) ∞ :=
    { toPartialEquiv :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ x, source := {x}, target := univ
          map_source' := fun _ _ ↦ trivial, map_target' := fun _ _ ↦ rfl
          left_inv' := fun _ hy ↦ hy.symm, right_inv' := fun z _ ↦ Subsingleton.elim _ z }
      open_source := isOpen_discrete {x}, open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_const.contMDiffOn
      contMDiffOn_invFun := contMDiff_const.contMDiffOn }
  refine ⟨φ, rfl, isPseudoholomorphicOn_iff.mpr fun y _ ↦ ?_⟩
  let _ : Subsingleton (TangentSpace 𝓘(ℝ, Fin 0 → ℂ) (φ y)) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  exact isPseudoholomorphicWithinAt_of_hasMFDerivWithinAt
    (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Fin 0 → ℂ)) (0 : Fin 0 → ℂ) y).hasMFDerivWithinAt
    (fun _ ↦ Subsingleton.elim _ _)

end AnalyticIntegrability
end TauCeti.SmoothAlmostComplexStructure

namespace HermitianManifold
/-- Every complex manifold modelled on `E` with `finrank ℂ E = n` has analytically integrable
canonical almost-complex structure `ofComplexManifold E M`. -/
theorem isAnalyticallyIntegrable_ofComplexManifold {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsAnalyticallyIntegrable n := fun x ↦ by
  let L : E ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofFinrankEq E (Fin n → ℂ)
      (hn.trans (Module.finrank_fin_fun ℂ).symm)).toContinuousLinearEquiv
  let LD := L.toDiffeomorph
  let cPDc : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M E ∞ :=
    (chartAt E x).toPartialDiffeomorphOfMemMaximalAtlas (IsManifold.chart_mem_maximalAtlas x)
  let LPDc : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) E (Fin n → ℂ) ∞ :=
    { toPartialEquiv := LD.toEquiv.toPartialEquiv
      open_source := isOpen_univ, open_target := isOpen_univ
      contMDiffOn_toFun := LD.contMDiff.contMDiffOn
      contMDiffOn_invFun := LD.symm.contMDiff.contMDiffOn }
  let φc : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) M (Fin n → ℂ) ∞ := cPDc.trans LPDc
  let φr : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞ :=
    { toPartialEquiv := φc.toPartialEquiv
      open_source := φc.open_source, open_target := φc.open_target
      contMDiffOn_toFun := by simpa using φc.contMDiffOn_toFun.restrictScalars ℝ
      contMDiffOn_invFun := by simpa using φc.contMDiffOn_invFun.restrictScalars ℝ }
  refine ⟨φr, by simp [φr, φc, cPDc, LPDc, mem_chart_source], ?_⟩
  exact isPseudoholomorphicOn_ofComplexManifold_iff.mpr
    (φc.contMDiffOn_toFun.mdifferentiableOn (by simp))
end HermitianManifold

namespace TauCeti.SmoothAlmostComplexStructure
/-- **Unconditional complex-curve base case (`n = 1`, under standard Lean axioms)**: by the
Korn–Lichtenstein / Ahlfors–Bers isothermal theorem (`IsothermalRiemannSurface`), every smooth
almost-complex structure on a boundaryless real `2`-manifold is analytically integrable of complex
dimension `1`. -/
theorem isAnalyticallyIntegrable_one {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (J : SmoothAlmostComplexStructure I M)
    (hE : Module.finrank ℝ E = 2) :
    J.IsAnalyticallyIntegrable 1 := by
  let S := IsothermalRiemannSurface J hE
  have hS : (ofComplexManifold ℂ S).IsAnalyticallyIntegrable 1 :=
    HermitianManifold.isAnalyticallyIntegrable_ofComplexManifold (Module.finrank_self ℂ)
  have hJeq : riemannSurfaceJ S = ofComplexManifold ℂ S := by
    ext p v; exact (riemannSurfaceJ_apply p v).trans (ofComplexManifold_apply (E := ℂ) p v).symm
  let g := IsothermalRiemannSurface.toPointDiffeomorph J hE
  have hd : IsPseudoholomorphic J (ofComplexManifold ℂ S) g.symm :=
    isPseudoholomorphic_iff.mpr fun x ↦ by
      have hg_ph : IsPseudoholomorphic (ofComplexManifold ℂ S) J g :=
        hJeq ▸ IsothermalRiemannSurface.isPseudoholomorphic_toPointDiffeomorph J hE
      have hcomp_ph : IsPseudoholomorphicAt J J (g ∘ g.symm) x := by
        rw [show g ∘ g.symm = id from funext g.apply_symm_apply]; exact isPseudoholomorphicAt_id J x
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I g (g.symm x)) :=
        (g.isLocalDiffeomorph (g.symm x) |>.mfderivToContinuousLinearEquiv (by simp)).injective
      exact hcomp_ph.of_comp (isPseudoholomorphic_iff.mp hg_ph (g.symm x)) hinj
        (g.symm.contMDiff.mdifferentiable (by simp) x)
  exact hS.of_diffeomorph g.symm hd
end TauCeti.SmoothAlmostComplexStructure

namespace HermitianManifold

open SmoothAlmostComplexStructure

/-- **Sharpness of `J.nijenhuis = 0` for analytic integrability (under standard Lean axioms)**:
`EuclideanSpace ℝ (Fin 4)` carries a smooth almost-complex structure `J` with `J.nijenhuis ≠ 0`
which is therefore not analytically integrable of any complex dimension `n`. -/
theorem exists_not_isAnalyticallyIntegrable_real_four :
    ∃ J : SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      J.nijenhuis ≠ 0 ∧ ∀ n : ℕ, ¬ J.IsAnalyticallyIntegrable n := by
  obtain ⟨J, hJ, _⟩ := exists_smoothAlmostComplexStructure_hasLocalDistinguishedFields
  have hN : J.nijenhuis ≠ 0 := fun h0 ↦
    (nonempty_adaptedFrameCover_of_hasLocalDistinguishedFields hJ).2 0
      ((J.torsionSubspace_eq_bot_iff (x := 0)).mpr (by simp [h0]))
  exact ⟨J, hN, fun n hInt ↦ hN hInt.nijenhuis_eq_zero⟩

section AnalyticallyIntegrableGluing
/-- Type wrapper equipping a smooth manifold `(M, J)` satisfying `J.IsAnalyticallyIntegrable n`
with its canonical glued complex `n`-manifold atlas modelled on `𝓘(ℂ, Fin n → ℂ)`. -/
@[ext]
structure AnalyticallyIntegrableManifold {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M) (n : ℕ)
    (_hJ : J.IsAnalyticallyIntegrable n) where
  /-- Wrap a point of `M` in `AnalyticallyIntegrableManifold J n hJ`. -/
  ofPoint ::
  /-- Underlying point of `M`. -/
  toPoint : M

namespace AnalyticallyIntegrableManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) (n : ℕ) (hJ : J.IsAnalyticallyIntegrable n)

/-- Underlying point projection after `ofPoint`. -/
@[simp] theorem toPoint_ofPoint (x : M) :
    (ofPoint (J := J) (n := n) (_hJ := hJ) x).toPoint = x := rfl

/-- Reconstruction from `toPoint`. -/
@[simp] theorem ofPoint_toPoint (p : AnalyticallyIntegrableManifold J n hJ) :
    ofPoint p.toPoint = p := rfl

/-- Underlying equivalence `AnalyticallyIntegrableManifold J n hJ ≃ M`. -/
def toPointEquiv : AnalyticallyIntegrableManifold J n hJ ≃ M :=
  ⟨toPoint, ofPoint, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Induced topology on `AnalyticallyIntegrableManifold J n hJ`. -/
instance instTopologicalSpace : TopologicalSpace (AnalyticallyIntegrableManifold J n hJ) :=
  TopologicalSpace.induced toPoint ‹TopologicalSpace M›

/-- Homeomorphism `AnalyticallyIntegrableManifold J n hJ ≃ₜ M`. -/
def toPointHomeomorph : AnalyticallyIntegrableManifold J n hJ ≃ₜ M :=
  ⟨toPointEquiv J n hJ, continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

/-- Hausdorff separation on `AnalyticallyIntegrableManifold J n hJ`. -/
instance instT2Space [T2Space M] : T2Space (AnalyticallyIntegrableManifold J n hJ) :=
  (toPointHomeomorph J n hJ).symm.t2Space

/-- Compactness on `AnalyticallyIntegrableManifold J n hJ`. -/
instance instCompactSpace [CompactSpace M] :
    CompactSpace (AnalyticallyIntegrableManifold J n hJ) :=
  (toPointHomeomorph J n hJ).symm.compactSpace

private def chosenPD (x : M) : PartialDiffeomorph I 𝓘(ℝ, Fin n → ℂ) M (Fin n → ℂ) ∞ :=
  (hJ x).choose

private lemma chosenPD_mem (x : M) : x ∈ (chosenPD J n hJ x).source := (hJ x).choose_spec.1

private lemma chosenPD_holo (x : M) :
    IsPseudoholomorphicOn J (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ))
      (chosenPD J n hJ x) (chosenPD J n hJ x).source := (hJ x).choose_spec.2

private def targetOpens (x : M) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨(chosenPD J n hJ x).target, (chosenPD J n hJ x).open_target⟩

private def pieceMap (x : M) (z : targetOpens J n hJ x) :
    AnalyticallyIntegrableManifold J n hJ := ofPoint ((chosenPD J n hJ x).symm z.1)

private lemma isOpenEmbedding_pieceMap (x : M) : IsOpenEmbedding (pieceMap J n hJ x) := by
  let ψ : OpenPartialHomeomorph (Fin n → ℂ) M :=
    { toPartialEquiv := (chosenPD J n hJ x).symm.toPartialEquiv
      open_source := (chosenPD J n hJ x).open_target
      open_target := (chosenPD J n hJ x).open_source
      continuousOn_toFun := (chosenPD J n hJ x).contMDiffOn_invFun.continuousOn
      continuousOn_invFun := (chosenPD J n hJ x).contMDiffOn_toFun.continuousOn }
  exact (toPointHomeomorph J n hJ).symm.isOpenEmbedding.comp
    (ψ.open_target.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorphSourceTarget.isOpenEmbedding)

private lemma cover_pieceMap (p : AnalyticallyIntegrableManifold J n hJ) :
    ∃ (x : M) (z : targetOpens J n hJ x), pieceMap J n hJ x z = p :=
  ⟨p.toPoint, ⟨chosenPD J n hJ p.toPoint p.toPoint,
      (chosenPD J n hJ p.toPoint).map_source (chosenPD_mem J n hJ p.toPoint)⟩,
    AnalyticallyIntegrableManifold.ext
      ((chosenPD J n hJ p.toPoint).left_inv (chosenPD_mem J n hJ p.toPoint))⟩

private lemma contMDiff_toPoint_comp_pieceMap (x : M) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) I ∞ (toPoint ∘ pieceMap J n hJ x) := fun z ↦
  ((chosenPD J n hJ x).contMDiffOn_invFun.contMDiffAt
    ((chosenPD J n hJ x).open_target.mem_nhds z.2)).comp z (contMDiff_subtype_val z)

private lemma isLocalDiffeomorph_toPoint_comp_pieceMap (x : M) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) I ∞ (toPoint ∘ pieceMap J n hJ x) := fun z ↦
  (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞) z).comp I M
    (isLocalDiffeomorphAt_of_eqOn (Φ := (chosenPD J n hJ x).symm) z.2 (fun _ _ ↦ rfl))

private lemma isPseudoholomorphicAt_toPoint_comp_pieceMap (x : M) (z : targetOpens J n hJ x) :
    IsPseudoholomorphicAt (ofComplexManifold (Fin n → ℂ) (targetOpens J n hJ x)) J
      (toPoint ∘ pieceMap J n hJ x) z := by
  let φ := chosenPD J n hJ x
  have hy : φ.symm z.1 ∈ φ.source := φ.map_target z.2
  have hφ_ph := (isPseudoholomorphicOn_iff.mp (chosenPD_holo J n hJ x) _
    hy).isPseudoholomorphicAt_of_mem_nhds (φ.open_source.mem_nhds hy)
  have hcomp_eq : φ ∘ (toPoint ∘ pieceMap J n hJ x) =ᶠ[𝓝 z] Subtype.val :=
    Filter.eventuallyEq_of_mem Filter.univ_mem fun w _ ↦ φ.right_inv w.2
  have hsub_ph : IsPseudoholomorphicAt (ofComplexManifold (Fin n → ℂ) (targetOpens J n hJ x))
      (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) Subtype.val z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (n := ∞)
        (U := targetOpens J n hJ x)).mdifferentiable (by simp) z)
  have hcomp_ph : IsPseudoholomorphicAt (ofComplexManifold (Fin n → ℂ) (targetOpens J n hJ x))
      (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) (φ ∘ (toPoint ∘ pieceMap J n hJ x)) z := by
    obtain ⟨f', hf', hlin⟩ := isPseudoholomorphicAt_iff_isComplexLinearMap.mp hsub_ph
    have hz_eq : (φ ∘ (toPoint ∘ pieceMap J n hJ x)) z = z.1 := φ.right_inv z.2
    exact isPseudoholomorphicAt_iff_isComplexLinearMap.mpr
      ⟨f', hf'.congr_of_eventuallyEq hcomp_eq, by rwa [hz_eq]⟩
  have hφ_loc : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin n → ℂ) ∞ φ (φ.symm z.1) :=
    isLocalDiffeomorphAt_of_eqOn (Φ := φ) hy (fun _ _ ↦ rfl)
  exact hcomp_ph.of_comp hφ_ph ((hφ_loc.mfderivToContinuousLinearEquiv (by simp)).injective)
    ((contMDiff_toPoint_comp_pieceMap J n hJ x z).mdifferentiableAt (by simp))

private lemma holomorphic_overlap_deck (x y : M) (u : targetOpens J n hJ x)
    (v : targetOpens J n hJ y) (huv : pieceMap J n hJ x u = pieceMap J n hJ y v) :
    ∃ T : targetOpens J n hJ x → targetOpens J n hJ y,
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω T u ∧
      pieceMap J n hJ y ∘ T =ᶠ[𝓝 u] pieceMap J n hJ x := by
  let fx : targetOpens J n hJ x → M := toPoint ∘ pieceMap J n hJ x
  let fy : targetOpens J n hJ y → M := toPoint ∘ pieceMap J n hJ y
  have hfuv : fx u = fy v := congrArg toPoint huv
  have hloc_v := isLocalDiffeomorph_toPoint_comp_pieceMap J n hJ y v
  let T : targetOpens J n hJ x → targetOpens J n hJ y := hloc_v.localInverse ∘ fx
  have hfx_smooth := contMDiff_toPoint_comp_pieceMap J n hJ x
  have hfeq : fy ∘ T =ᶠ[𝓝 u] fx :=
    (by simpa [fy, hfuv] using hloc_v.localInverse_eventuallyEq_right :
      fy ∘ hloc_v.localInverse =ᶠ[𝓝 (fx u)] id).comp_tendsto hfx_smooth.continuous.continuousAt
  let W₁ : Set (targetOpens J n hJ x) := fx ⁻¹' hloc_v.localInverse.source
  have hW₁_open : IsOpen W₁ := hloc_v.localInverse.open_source.preimage hfx_smooth.continuous
  have huW₁ : u ∈ W₁ := by
    change fx u ∈ hloc_v.localInverse.source; rw [hfuv]; exact hloc_v.localInverse_mem_source
  have hT_smooth_on : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ T W₁ := fun z hz ↦
    ((hloc_v.contMDiffOn_localInverse.contMDiffAt
      (hloc_v.localInverse.open_source.mem_nhds hz)).comp z (hfx_smooth z)).contMDiffWithinAt
  have hfeq_on : ∀ z ∈ W₁, fy (T z) = fx z := fun _ hz ↦ hloc_v.localInverse_right_inv hz
  have hT_holo : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) T W₁ := fun z hz ↦ by
    refine MDifferentiableAt.mdifferentiableWithinAt
      (isPseudoholomorphicAt_ofComplexManifold_iff.mp ?_)
    have hcomp_ph : IsPseudoholomorphicAt (ofComplexManifold (Fin n → ℂ) (targetOpens J n hJ x)) J
        (fy ∘ T) z := by
      obtain ⟨f', hf', hlin⟩ := isPseudoholomorphicAt_iff_isComplexLinearMap.mp
        (isPseudoholomorphicAt_toPoint_comp_pieceMap J n hJ x z)
      exact isPseudoholomorphicAt_iff_isComplexLinearMap.mpr
        ⟨f', hf'.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hz) hfeq_on),
          by rwa [Function.comp_apply, hfeq_on z hz]⟩
    have hinj :=
      ((isLocalDiffeomorph_toPoint_comp_pieceMap J n hJ y (T z)).mfderivToContinuousLinearEquiv
        (by simp)).injective
    exact hcomp_ph.of_comp (isPseudoholomorphicAt_toPoint_comp_pieceMap J n hJ y (T z)) hinj
      ((hT_smooth_on.contMDiffAt (hW₁_open.mem_nhds hz)).mdifferentiableAt (by simp))
  exact ⟨T, (hT_holo.contMDiffOn (n := ω) hW₁_open).contMDiffAt (hW₁_open.mem_nhds huW₁),
    hfeq.mono fun _ hz ↦ AnalyticallyIntegrableManifold.ext hz⟩

/-- Complex `n`-dimensional chart atlas on `AnalyticallyIntegrableManifold J n hJ`. -/
@[instance_reducible]
def instChartedSpaceComplex : ChartedSpace (Fin n → ℂ) (AnalyticallyIntegrableManifold J n hJ) :=
  chartedSpaceOfIsOpenEmbedding (H := Fin n → ℂ)
    (isOpenEmbedding_pieceMap J n hJ) (cover_pieceMap J n hJ)

attribute [instance] instChartedSpaceComplex

/-- `AnalyticallyIntegrableManifold J n hJ` is a complex-analytic (`C^ω` over `ℂ`) complex
`n`-manifold. -/
instance instIsManifoldComplexOmega :
    IsManifold 𝓘(ℂ, Fin n → ℂ) ω (AnalyticallyIntegrableManifold J n hJ) :=
  isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω)
    (isOpenEmbedding_pieceMap J n hJ) (cover_pieceMap J n hJ) (holomorphic_overlap_deck J n hJ)

/-- Smooth (`C^∞` over `ℂ`) complex `n`-manifold instance on `AnalyticallyIntegrableManifold`. -/
instance instIsManifoldComplexTop :
    IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (AnalyticallyIntegrableManifold J n hJ) :=
  IsManifold.of_ne_zero ∞ (m := ω) (by simp) inferInstance

/-- Smooth (`C^∞` over `ℝ`) manifold instance on `AnalyticallyIntegrableManifold`. -/
instance instIsManifoldRealTop :
    IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (AnalyticallyIntegrableManifold J n hJ) :=
  IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by simp) inferInstance

private lemma isLocalDiffeomorph_pieceMap_complex (x : M) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (pieceMap J n hJ x) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω)
    (isOpenEmbedding_pieceMap J n hJ) (cover_pieceMap J n hJ) (holomorphic_overlap_deck J n hJ) x

private lemma isLocalDiffeomorph_pieceMap_real (x : M) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (pieceMap J n hJ x) := fun z ↦ by
  have : Nonempty (targetOpens J n hJ x) := ⟨z⟩
  let Φc := partialDiffeomorphOfIsOpenEmbedding (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω)
    (isOpenEmbedding_pieceMap J n hJ) (cover_pieceMap J n hJ) (holomorphic_overlap_deck J n hJ) x
  let Φr : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (targetOpens J n hJ x) (AnalyticallyIntegrableManifold J n hJ) ∞ :=
    { toPartialEquiv := Φc.toPartialEquiv
      open_source := Φc.open_source, open_target := Φc.open_target
      contMDiffOn_toFun := by simpa using (Φc.contMDiffOn_toFun.restrictScalars ℝ).of_le le_top
      contMDiffOn_invFun := by simpa using (Φc.contMDiffOn_invFun.restrictScalars ℝ).of_le le_top }
  exact isLocalDiffeomorphAt_of_eqOn (Φ := Φr) (by change z ∈ Φc.source; simp [Φc])
    fun w _ ↦ by change pieceMap J n hJ x w = Φc w; simp [Φc]

private lemma isLocalDiffeomorph_toPoint :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) I ∞
      (toPoint : AnalyticallyIntegrableManifold J n hJ → M) :=
  (isLocalDiffeomorph_iff_forall_comp (cover_pieceMap J n hJ)
    (isLocalDiffeomorph_pieceMap_real J n hJ)).mpr
    (isLocalDiffeomorph_toPoint_comp_pieceMap J n hJ)

/-- The identity map `AnalyticallyIntegrableManifold J n hJ → M` is a global real `C^∞`
diffeomorphism. -/
def toPointDiffeomorph : AnalyticallyIntegrableManifold J n hJ ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), I⟯ M :=
  (isLocalDiffeomorph_toPoint J n hJ).diffeomorphOfBijective (toPointEquiv J n hJ).bijective

/-- Coercion of `toPointDiffeomorph` equals `toPoint`. -/
@[simp, grind =]
theorem coe_toPointDiffeomorph : ⇑(toPointDiffeomorph J n hJ) = toPoint :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- `toPointDiffeomorph` intertwines `ofComplexManifold` on `AnalyticallyIntegrableManifold` with
`J` on `M`. -/
theorem isPseudoholomorphic_toPointDiffeomorph :
    IsPseudoholomorphic
      (ofComplexManifold (Fin n → ℂ) (AnalyticallyIntegrableManifold J n hJ)) J
      (toPointDiffeomorph J n hJ) := by
  rw [coe_toPointDiffeomorph, isPseudoholomorphic_iff]
  intro p; obtain ⟨x, z, rfl⟩ := cover_pieceMap J n hJ p
  have hcomp_ph := isPseudoholomorphicAt_toPoint_comp_pieceMap J n hJ x z
  have hpiece_ph : IsPseudoholomorphicAt (ofComplexManifold (Fin n → ℂ) (targetOpens J n hJ x))
      (ofComplexManifold (Fin n → ℂ) (AnalyticallyIntegrableManifold J n hJ))
      (pieceMap J n hJ x) z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      ((isLocalDiffeomorph_pieceMap_complex J n hJ x z).mdifferentiableAt (by simp))
  have hpiece_surj :
      Function.Surjective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (pieceMap J n hJ x) z) :=
    ((isLocalDiffeomorph_pieceMap_real J n hJ x z).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  have hto_mdiff :=
    (isLocalDiffeomorph_toPoint J n hJ (pieceMap J n hJ x z)).mdifferentiableAt (by simp)
  refine isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hto_mdiff, fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hpiece_surj v
  have hchain (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) I (toPoint ∘ pieceMap J n hJ x) z w =
        mfderiv 𝓘(ℝ, Fin n → ℂ) I toPoint (pieceMap J n hJ x z)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (pieceMap J n hJ x) z w) := by
    rw [mfderiv_comp z hto_mdiff hpiece_ph.mdifferentiableAt, ContinuousLinearMap.comp_apply]
  have hcomm := hcomp_ph.mfderiv_apply_commute u
  rw [Function.comp_apply] at hcomm
  rw [← hpiece_ph.mfderiv_apply_commute u, ← hchain, hcomm, hchain]
end AnalyticallyIntegrableManifold
end AnalyticallyIntegrableGluing

end HermitianManifold
end
