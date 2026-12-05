/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.Complex.SymmetricPowerBundle
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Dual

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Singular Hermitian Metrics and Pseudo-Effective Holomorphic Vector Bundles

Extended Hermitian seminorms, singular dual Hermitian metrics on finite-rank complex vector bundles
(Păun–Takayama, Demailly), curvature positivity, and pseudo-effective holomorphic vector bundles.

## Main declarations

* `TauCeti.ExtendedHermitianSeminorm`, `TauCeti.ExtendedHermitianSeminorm.IsFiniteSeminorm`,
  `TauCeti.ExtendedHermitianSeminorm.IsDefiniteSeminorm`, `TauCeti.ExtendedHermitianSeminorm.comap`,
  `TauCeti.ExtendedHermitianSeminorm.scale`, `TauCeti.ExtendedHermitianSeminorm.logNorm`,
  `TauCeti.ExtendedHermitianSeminorm.ofInnerProductSpace`,
  `TauCeti.ExtendedHermitianSeminorm.euclideanPi`
* `TauCeti.FiniteRankBundleCore.SingularDualMetric`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.logDualNorm`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.pullback`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.quotientOfGenericallySurjective`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.euclideanTrivial`,
  `TauCeti.FiniteRankBundleCore.surjective_symmetricPowerCoords_of_surjective`,
  `TauCeti.FiniteRankBundleCore.surjective_fiberMap_symmetricPower_map`
* `TauCeti.FiniteRankBundleCore.IsHolomorphicSectionOn`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.IsPositivelyCurved`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.IsFormPsh`,
  `TauCeti.FiniteRankBundleCore.SingularDualMetric.isPositivelyCurved_iff_isFormPsh_zero`,
  `TauCeti.FiniteRankBundleCore.IsPositivelyCurved`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffectiveWith`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffective`
* `TauCeti.FiniteRankBundleCore.IsPositivelyCurved.quotientOfGenericallySurjective`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffectiveWith.quotientOfGenericallySurjective`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffective.quotientOfGenericallySurjective`,
  `TauCeti.FiniteRankBundleCore.IsPositivelyCurved.pullback`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffectiveWith.pullback`,
  `TauCeti.FiniteRankBundleCore.IsPseudoEffective.pullback`,
  `TauCeti.FiniteRankBundleCore.exists_nontrivial_singularDualMetric_witnesses`
-/

@[expose] public section

open Bundle CategoryTheory Filter Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### 1. Extended Hermitian seminorms -/
/-- A `[0, ∞]`-valued Hermitian seminorm on a complex vector space `V`: absolutely homogeneous,
subadditive, vanishing at `0`, and satisfying the parallelogram identity. -/
structure ExtendedHermitianSeminorm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The underlying `[0, ∞]`-valued function. -/
  toFun : V → ℝ≥0∞
  /-- Value at zero is zero. -/
  map_zero' : toFun 0 = 0
  /-- Complex absolute homogeneity. -/
  map_smul' : ∀ (c : ℂ) (v : V), toFun (c • v) = (‖c‖₊ : ℝ≥0∞) * toFun v
  /-- Subadditivity (triangle inequality). -/
  add_le' : ∀ u v : V, toFun (u + v) ≤ toFun u + toFun v
  /-- The parallelogram identity. -/
  parallelogram' :
    ∀ u v : V, toFun (u + v) ^ 2 + toFun (u - v) ^ 2 = 2 * (toFun u ^ 2 + toFun v ^ 2)

namespace ExtendedHermitianSeminorm
section Basic
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

instance : FunLike (ExtendedHermitianSeminorm V) V ℝ≥0∞ where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext] theorem ext {p q : ExtendedHermitianSeminorm V} (h : ∀ v, p v = q v) : p = q :=
  DFunLike.ext p q h

@[simp] theorem map_zero (p : ExtendedHermitianSeminorm V) : p 0 = 0 := p.map_zero'

@[simp] theorem map_smul (p : ExtendedHermitianSeminorm V) (c : ℂ) (v : V) :
    p (c • v) = (‖c‖₊ : ℝ≥0∞) * p v := p.map_smul' c v

@[simp] theorem map_neg (p : ExtendedHermitianSeminorm V) (v : V) : p (-v) = p v := by
  simpa only [neg_smul, one_smul, nnNorm_neg, nnNorm_one, ENNReal.coe_one, one_mul] using
    p.map_smul (-1 : ℂ) v

/-- Triangle inequality for an extended Hermitian seminorm. -/
theorem add_le (p : ExtendedHermitianSeminorm V) (u v : V) :
    p (u + v) ≤ p u + p v := p.add_le' u v

/-- Parallelogram identity characterizing an extended Hermitian seminorm. -/
theorem parallelogram (p : ExtendedHermitianSeminorm V) (u v : V) :
    p (u + v) ^ 2 + p (u - v) ^ 2 = 2 * (p u ^ 2 + p v ^ 2) := p.parallelogram' u v

/-- An extended Hermitian seminorm is **finite** if it never takes the value `⊤`. -/
def IsFiniteSeminorm (p : ExtendedHermitianSeminorm V) : Prop := ∀ v : V, p v ≠ ⊤

theorem isFiniteSeminorm_def (p : ExtendedHermitianSeminorm V) :
    p.IsFiniteSeminorm ↔ ∀ v : V, p v ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem isFiniteSeminorm_iff {p : ExtendedHermitianSeminorm V} :
    p.IsFiniteSeminorm ↔ ∀ v : V, p v ≠ ⊤ := Iff.rfl

/-- An extended Hermitian seminorm is **definite** if only the zero vector has norm `0`. -/
def IsDefiniteSeminorm (p : ExtendedHermitianSeminorm V) : Prop := ∀ v : V, p v = 0 → v = 0

theorem isDefiniteSeminorm_def (p : ExtendedHermitianSeminorm V) :
    p.IsDefiniteSeminorm ↔ ∀ v : V, p v = 0 → v = 0 := Iff.rfl

@[simp, grind =] theorem isDefiniteSeminorm_iff {p : ExtendedHermitianSeminorm V} :
    p.IsDefiniteSeminorm ↔ ∀ v : V, p v = 0 → v = 0 := Iff.rfl

/-- Pullback of an extended Hermitian seminorm along a `ℂ`-linear map. -/
def comap (f : W →ₗ[ℂ] V) (p : ExtendedHermitianSeminorm V) :
    ExtendedHermitianSeminorm W where
  toFun w := p (f w)
  map_zero' := by rw [_root_.map_zero, p.map_zero]
  map_smul' c w := by rw [_root_.map_smul, p.map_smul]
  add_le' u v := by rw [map_add]; exact p.add_le (f u) (f v)
  parallelogram' u v := by rw [map_add, map_sub]; exact p.parallelogram (f u) (f v)

theorem comap_def (f : W →ₗ[ℂ] V) (p : ExtendedHermitianSeminorm V) (w : W) :
    p.comap f w = p (f w) := rfl

@[simp, grind =] theorem comap_apply (f : W →ₗ[ℂ] V) (p : ExtendedHermitianSeminorm V)
    (w : W) : p.comap f w = p (f w) := rfl

/-- `comap` preserves finiteness of an extended Hermitian seminorm. -/
theorem IsFiniteSeminorm.comap {p : ExtendedHermitianSeminorm V} (hp : p.IsFiniteSeminorm)
    (f : W →ₗ[ℂ] V) : (p.comap f).IsFiniteSeminorm := fun w ↦ hp (f w)

/-- `comap` along an injective linear map preserves definiteness. -/
theorem IsDefiniteSeminorm.comap {p : ExtendedHermitianSeminorm V} (hp : p.IsDefiniteSeminorm)
    {f : W →ₗ[ℂ] V} (hf : Function.Injective f) : (p.comap f).IsDefiniteSeminorm :=
  fun w hw ↦ hf ((hp (f w) hw).trans (_root_.map_zero f).symm)

/-- Nonnegative scalar multiple `v ↦ (r : ℝ≥0∞) * p v` of an extended Hermitian seminorm. -/
noncomputable def scale (r : ℝ≥0) (p : ExtendedHermitianSeminorm V) :
    ExtendedHermitianSeminorm V where
  toFun v := (r : ℝ≥0∞) * p v
  map_zero' := by rw [p.map_zero, mul_zero]
  map_smul' c v := by rw [p.map_smul, mul_left_comm]
  add_le' u v := (mul_le_mul_of_nonneg_left (p.add_le u v) (by simp)).trans_eq (mul_add _ _ _)
  parallelogram' u v := by
    rw [mul_pow, mul_pow, ← mul_add, p.parallelogram, mul_left_comm, mul_add, mul_pow, mul_pow]

theorem scale_def (r : ℝ≥0) (p : ExtendedHermitianSeminorm V) (v : V) :
    p.scale r v = (r : ℝ≥0∞) * p v := rfl

@[simp, grind =] theorem scale_apply (r : ℝ≥0) (p : ExtendedHermitianSeminorm V) (v : V) :
    p.scale r v = (r : ℝ≥0∞) * p v := rfl

/-- `scale` preserves finiteness of an extended Hermitian seminorm. -/
theorem IsFiniteSeminorm.scale {p : ExtendedHermitianSeminorm V} (hp : p.IsFiniteSeminorm)
    (r : ℝ≥0) : (p.scale r).IsFiniteSeminorm :=
  fun v ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hp v)

/-- `scale` by a strictly positive scalar preserves definiteness. -/
theorem IsDefiniteSeminorm.scale {p : ExtendedHermitianSeminorm V} (hp : p.IsDefiniteSeminorm)
    {r : ℝ≥0} (hr : 0 < r) : (p.scale r).IsDefiniteSeminorm := fun v hv ↦
  hp v ((mul_eq_zero.1 hv).resolve_left (ENNReal.coe_ne_zero.2 hr.ne'))

/-- The `EReal`-valued logarithm `v ↦ ENNReal.log (p v)` of an extended Hermitian seminorm. -/
noncomputable def logNorm (p : ExtendedHermitianSeminorm V) (v : V) : EReal := ENNReal.log (p v)

theorem logNorm_def (p : ExtendedHermitianSeminorm V) (v : V) :
    p.logNorm v = ENNReal.log (p v) := rfl

@[simp, grind =] theorem logNorm_zero (p : ExtendedHermitianSeminorm V) : p.logNorm 0 = ⊥ := by
  rw [logNorm_def, p.map_zero, ENNReal.log_zero]

@[simp, grind =] theorem logNorm_comap (f : W →ₗ[ℂ] V) (p : ExtendedHermitianSeminorm V)
    (w : W) : (p.comap f).logNorm w = p.logNorm (f w) := rfl

/-- Scaling by `0 < r` shifts `logNorm` additively by `Real.log r`. -/
theorem logNorm_scale (p : ExtendedHermitianSeminorm V) {r : ℝ≥0} (hr : 0 < r) (v : V) :
    (p.scale r).logNorm v = (Real.log (r : ℝ) : EReal) + p.logNorm v := by
  rw [logNorm_def, scale_apply, ENNReal.log_mul_add, ENNReal.log_of_nnreal hr.ne', logNorm_def]

/-- On a finite seminorm, `logNorm` never takes the value `⊤`. -/
theorem logNorm_lt_top {p : ExtendedHermitianSeminorm V} (hp : p.IsFiniteSeminorm) (v : V) :
    p.logNorm v < ⊤ := ENNReal.log_lt_top_iff.2 (lt_top_iff_ne_top.2 (hp v))
end Basic

section InnerProduct
/-- Canonical seminorm `v ↦ (‖v‖₊ : ℝ≥0∞)` on a complex inner product space. -/
noncomputable def ofInnerProductSpace (V : Type*) [SeminormedAddCommGroup V]
    [InnerProductSpace ℂ V] : ExtendedHermitianSeminorm V where
  toFun v := (‖v‖₊ : ℝ≥0∞)
  map_zero' := by simp
  map_smul' c v := by rw [nnNorm_smul, ENNReal.coe_mul]
  add_le' u v := by rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.2 (nnNorm_add_le u v)
  parallelogram' u v := by
    exact_mod_cast (by
      apply NNReal.coe_injective; push_cast
      simpa only [sq] using parallelogram_law_with_norm ℂ u v :
      ‖u + v‖₊ ^ 2 + ‖u - v‖₊ ^ 2 = 2 * (‖u‖₊ ^ 2 + ‖v‖₊ ^ 2))

@[simp, grind =] theorem ofInnerProductSpace_apply {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : V) : ofInnerProductSpace V v = (‖v‖₊ : ℝ≥0∞) := rfl

/-- The seminorm induced by an inner product space is finite everywhere. -/
theorem isFiniteSeminorm_ofInnerProductSpace (V : Type*) [SeminormedAddCommGroup V]
    [InnerProductSpace ℂ V] :
    (ofInnerProductSpace V).IsFiniteSeminorm := fun _ ↦ ENNReal.coe_ne_top

/-- The seminorm induced by a normed inner product space is definite. -/
theorem isDefiniteSeminorm_ofInnerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : (ofInnerProductSpace V).IsDefiniteSeminorm := fun v hv ↦ by
  simpa only [ofInnerProductSpace_apply, ENNReal.coe_eq_zero, nnNorm_eq_zero] using hv

/-- The standard Euclidean extended Hermitian seminorm on `Fin n → ℂ`. -/
noncomputable def euclideanPi (n : ℕ) : ExtendedHermitianSeminorm (Fin n → ℂ) :=
  (ofInnerProductSpace (EuclideanSpace ℂ (Fin n))).comap
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearMap

@[simp, grind =] theorem euclideanPi_apply (n : ℕ) (v : Fin n → ℂ) :
    euclideanPi n v = (‖WithLp.toLp 2 v‖₊ : ℝ≥0∞) := rfl

/-- `euclideanPi n` is finite everywhere. -/
theorem isFiniteSeminorm_euclideanPi (n : ℕ) : (euclideanPi n).IsFiniteSeminorm :=
  (isFiniteSeminorm_ofInnerProductSpace _).comap _

/-- `euclideanPi n` is definite. -/
theorem isDefiniteSeminorm_euclideanPi (n : ℕ) : (euclideanPi n).IsDefiniteSeminorm :=
  (isDefiniteSeminorm_ofInnerProductSpace _).comap (EuclideanSpace.equiv (Fin n) ℂ).symm.injective
end InnerProduct
end ExtendedHermitianSeminorm

/-! ### 2. Singular dual Hermitian metrics on finite-rank bundles -/
namespace FiniteRankBundleCore
section Topological
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A **singular dual Hermitian metric** on a finite-rank complex bundle core `A` assigns to each
`x : M` an extended Hermitian seminorm on `A.dual.core.Fiber x` that is finite and definite on
an open dense subset of `M`. -/
structure SingularDualMetric (A : FiniteRankBundleCore ℂ M) where
  /-- The fiberwise extended Hermitian seminorm on the dual bundle `A.dual`. -/
  norm : ∀ x : M, ExtendedHermitianSeminorm (A.dual.core.Fiber x)
  /-- Existence of an open dense locus where the dual seminorm is finite and definite. -/
  exists_open_dense_smooth_locus :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, (norm x).IsFiniteSeminorm ∧ (norm x).IsDefiniteSeminorm

namespace SingularDualMetric
variable {A B : FiniteRankBundleCore ℂ M}

@[ext] theorem ext {h₁ h₂ : SingularDualMetric A} (h : ∀ x v, h₁.norm x v = h₂.norm x v) :
    h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext x; exact ExtendedHermitianSeminorm.ext (h x)

/-- The `EReal`-valued logarithmic dual norm `x, w ↦ ENNReal.log (h.norm x w)`. -/
noncomputable def logDualNorm (h : SingularDualMetric A) (x : M) (w : A.dual.core.Fiber x) :
    EReal := (h.norm x).logNorm w

theorem logDualNorm_def (h : SingularDualMetric A) (x : M) (w : A.dual.core.Fiber x) :
    h.logDualNorm x w = ENNReal.log (h.norm x w) := rfl

@[simp, grind =] theorem logDualNorm_zero (h : SingularDualMetric A) (x : M) :
    h.logDualNorm x 0 = ⊥ := (h.norm x).logNorm_zero

/-- Pointwise strictly positive rescaling of a singular dual metric. -/
noncomputable def scaleFun (h : SingularDualMetric A) (ρ : M → ℝ≥0) (hρ : ∀ x, 0 < ρ x) :
    SingularDualMetric A where
  norm x := (h.norm x).scale (ρ x)
  exists_open_dense_smooth_locus :=
    let ⟨U, hU_open, hU_dense, hU⟩ := h.exists_open_dense_smooth_locus
    ⟨U, hU_open, hU_dense, fun x hx ↦ ⟨(hU x hx).1.scale _, (hU x hx).2.scale (hρ x)⟩⟩

@[simp, grind =] theorem scaleFun_norm (h : SingularDualMetric A) (ρ : M → ℝ≥0)
    (hρ : ∀ x, 0 < ρ x) (x : M) : (h.scaleFun ρ hρ).norm x = (h.norm x).scale (ρ x) := rfl

/-- Rescaling shifts `logDualNorm` additively by `Real.log (ρ x)`. -/
theorem logDualNorm_scaleFun (h : SingularDualMetric A) (ρ : M → ℝ≥0) (hρ : ∀ x, 0 < ρ x)
    (x : M) (w : A.dual.core.Fiber x) :
    (h.scaleFun ρ hρ).logDualNorm x w = (Real.log (ρ x : ℝ) : EReal) + h.logDualNorm x w :=
  (h.norm x).logNorm_scale (hρ x) w

/-- Pullback of a singular dual metric along a continuous open map `ν : C(M', M)`. -/
def pullback (h : SingularDualMetric A) (ν : C(M', M)) (hν : IsOpenMap ν) :
    SingularDualMetric (A.pullback ν) where
  norm x' := h.norm (ν x')
  exists_open_dense_smooth_locus := by
    obtain ⟨U, hU_open, hU_dense, hU⟩ := h.exists_open_dense_smooth_locus
    refine ⟨ν ⁻¹' U, hU_open.preimage ν.continuous,
      dense_iff_inter_open.2 fun V hV hVne ↦ ?_, fun x' hx' ↦ hU (ν x') hx'⟩
    obtain ⟨_, ⟨x', hx'V, rfl⟩, hx'U⟩ :=
      dense_iff_inter_open.1 hU_dense (ν '' V) (hν V hV) (hVne.image ν)
    exact ⟨x', hx'V, hx'U⟩

@[simp, grind =] theorem pullback_norm (h : SingularDualMetric A) (ν : C(M', M))
    (hν : IsOpenMap ν) (x' : M') : (h.pullback ν hν).norm x' = h.norm (ν x') := rfl

@[simp, grind =] theorem logDualNorm_pullback (h : SingularDualMetric A) (ν : C(M', M))
    (hν : IsOpenMap ν) (x' : M') (w : (A.pullback ν).dual.core.Fiber x') :
    (h.pullback ν hν).logDualNorm x' w = h.logDualNorm (ν x') w := rfl

private lemma piTranspose_injective_of_surjective {m n : ℕ}
    (T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (hT : Function.Surjective T) :
    Function.Injective T.piTranspose := (injective_iff_map_eq_zero _).2 fun w hw ↦ by
  have hcomp :
      ((ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := ℂ) (Fin n)).symm w).comp T = 0 := by
    rw [← ContinuousLinearMap.piRing_symm_piTranspose, hw, map_zero]
  apply (ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := ℂ) (Fin n)).symm.injective
  rw [map_zero]; ext v; obtain ⟨u, rfl⟩ := hT v
  exact congrArg (fun φ : (Fin m → ℂ) →L[ℂ] ℂ ↦ φ u) hcomp

/-- Quotient singular dual metric on `B` induced by a singular dual metric on `A` and a
generically surjective bundle morphism `f : A ⟶ B`. -/
noncomputable def quotientOfGenericallySurjective (h : SingularDualMetric A) (f : A ⟶ B)
    (hf : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) : SingularDualMetric B where
  norm x := (h.norm x).comap ((dualMap f).fiberMap x).toLinearMap
  exists_open_dense_smooth_locus := by
    obtain ⟨U₀, hU₀_open, hU₀_dense, hU₀⟩ := h.exists_open_dense_smooth_locus
    obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁⟩ := hf
    exact ⟨U₀ ∩ U₁, hU₀_open.inter hU₁_open,
      hU₀_dense.inter_of_isOpen_right hU₁_dense hU₁_open, fun x ⟨hx₀, hx₁⟩ ↦
      ⟨(hU₀ x hx₀).1.comap _, (hU₀ x hx₀).2.comap <| by
        change Function.Injective ((dualMap f).fiberMap x); rw [fiberMap_dualMap]
        exact piTranspose_injective_of_surjective (f.fiberMap x) (hU₁ x hx₁)⟩⟩

@[simp, grind =] theorem quotientOfGenericallySurjective_norm (h : SingularDualMetric A)
    (f : A ⟶ B) (hf : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) (x : M) :
    (h.quotientOfGenericallySurjective f hf).norm x =
      (h.norm x).comap ((dualMap f).fiberMap x).toLinearMap := rfl

@[simp, grind =] theorem logDualNorm_quotientOfGenericallySurjective
    (h : SingularDualMetric A) (f : A ⟶ B) (hf : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) (x : M) (w : B.dual.core.Fiber x) :
    (h.quotientOfGenericallySurjective f hf).logDualNorm x w =
      h.logDualNorm x ((dualMap f).fiberMap x w) := rfl
end SingularDualMetric

/-- If a continuous `ℂ`-linear map `T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)` is surjective,
then its `j`th symmetric-power coordinate operator `T.symmetricPowerCoords j` is surjective. -/
theorem surjective_symmetricPowerCoords_of_surjective {m n : ℕ} (j : ℕ)
    (T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (hT : Function.Surjective T) :
    Function.Surjective (T.symmetricPowerCoords j) := fun y ↦ by
  obtain ⟨s, hs⟩ :=
    T.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hT)
  refine ⟨s.symmetricPowerCoords j y, ?_⟩
  rw [ContinuousLinearMap.symmetricPowerCoords_apply]
  change (T.toLinearMap.symmetricPowerCoords j ∘ₗ s.symmetricPowerCoords j) y = y
  rw [← LinearMap.symmetricPowerCoords_comp, hs, LinearMap.symmetricPowerCoords_id,
    LinearMap.id_apply]

/-- If `f : A ⟶ B` is fiberwise surjective at `x`, then the induced symmetric-power fiber map
`((symmetricPower ℂ M j).map f).fiberMap x` is surjective at `x` for every `j : ℕ`. -/
theorem surjective_fiberMap_symmetricPower_map {A B : FiniteRankBundleCore ℂ M} (j : ℕ)
    (f : A ⟶ B) {x : M} (hx : Function.Surjective (f.fiberMap x)) :
    Function.Surjective (((symmetricPower ℂ M j).map f).fiberMap x) :=
  (fiberMap_symmetricPower_map j f x).symm ▸ surjective_symmetricPowerCoords_of_surjective j _ hx
end Topological

section EuclideanTrivial
/-- The constant Euclidean singular dual metric on `trivial ℂ M r`. -/
noncomputable def SingularDualMetric.euclideanTrivial (M : Type*) [TopologicalSpace M] (r : ℕ) :
    SingularDualMetric (trivial ℂ M r) where
  norm _ := ExtendedHermitianSeminorm.euclideanPi r
  exists_open_dense_smooth_locus := ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ ↦
    ⟨ExtendedHermitianSeminorm.isFiniteSeminorm_euclideanPi r,
      ExtendedHermitianSeminorm.isDefiniteSeminorm_euclideanPi r⟩⟩

@[simp, grind =] theorem SingularDualMetric.euclideanTrivial_norm {M : Type*} [TopologicalSpace M]
    (r : ℕ) (x : M) :
    (SingularDualMetric.euclideanTrivial M r).norm x = ExtendedHermitianSeminorm.euclideanPi r :=
  rfl
end EuclideanTrivial

/-! ### 3. Curvature positivity and pseudo-effectivity on complex manifolds -/
section HolomorphicCore
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Pullback of a holomorphic finite-rank core along a holomorphic map is holomorphic. -/
theorem isContMDiff_pullback {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M'] [ChartedSpace E' M'] (A : FiniteRankBundleCore ℂ M)
    [A.core.IsContMDiff 𝓘(ℂ, E) ∞] (ν : C(M', M))
    (hν : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (A.pullback ν).core.IsContMDiff 𝓘(ℂ, E') ∞ where
  contMDiffOn_coordChange i j :=
    (A.core.contMDiffOn_coordChange 𝓘(ℂ, E) (ν i) (ν j)).comp hν.contMDiffOn fun _ hx ↦ hx

/-- Dual of a holomorphic bundle morphism between holomorphic cores has holomorphic total-space
map. -/
theorem contMDiff_totalSpaceMap_dualMap {A B : FiniteRankBundleCore ℂ M}
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞] (f : A ⟶ B)
    (hf : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap) :
    ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.dual.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.dual.rank → ℂ)) ∞ (dualMap f).totalSpaceMap := by
  have hchart := (VectorBundleCore.CoordinateHom.contMDiff_totalSpaceMap_iff f).1 hf
  refine VectorBundleCore.CoordinateHom.contMDiff_totalSpaceMap (dualMap f) fun i j ↦ ?_
  have hji :
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, (Fin A.rank → ℂ) →L[ℂ] (Fin B.rank → ℂ)) ∞
        (fun x ↦ A.core.inChartCoordinates B.core j i x (f.fiberMap x))
        (B.dual.core.baseSet i ∩ A.dual.core.baseSet j) :=
    (hchart j i).mono fun _ hx ↦ ⟨hx.2, hx.1⟩
  refine ((ContinuousLinearMap.piTransposeL ℂ (Fin A.rank)
    (Fin B.rank)).contMDiff.comp_contMDiffOn hji).congr fun x hx ↦ ?_
  have h1 := VectorBundleCore.CoordinateHom.operator_eq (dualMap f) i j ⟨x, hx⟩
  have h2 := VectorBundleCore.CoordinateHom.operator_eq f j i ⟨x, hx.2, hx.1⟩
  dsimp only [Function.comp_apply] at h1 h2 ⊢; rw [← h1, operator_dualMap, h2]
  exact (ContinuousLinearMap.piTransposeL_apply _).symm

variable (E) in
/-- A section `s` of a finite-rank bundle `A` is **holomorphic on `U`** if its
total-space lift `x ↦ ⟨x, s x⟩` is `C^∞` over `ℂ` on `U`. -/
def IsHolomorphicSectionOn (A : FiniteRankBundleCore ℂ M)
    (U : Set M) (s : ∀ x : M, A.core.Fiber x) : Prop :=
  ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ)) ∞
    (fun x : M ↦ Bundle.TotalSpace.mk' (Fin A.rank → ℂ) (E := A.core.Fiber) x (s x)) U

theorem isHolomorphicSectionOn_def (A : FiniteRankBundleCore ℂ M)
    (U : Set M) (s : ∀ x : M, A.core.Fiber x) :
    IsHolomorphicSectionOn E A U s ↔
      ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ)) ∞
        (fun x : M ↦ Bundle.TotalSpace.mk' (Fin A.rank → ℂ) (E := A.core.Fiber) x (s x)) U :=
  Iff.rfl

@[simp, grind =] theorem isHolomorphicSectionOn_iff {A : FiniteRankBundleCore ℂ M}
    {U : Set M} {s : ∀ x : M, A.core.Fiber x} :
    IsHolomorphicSectionOn E A U s ↔
      ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ)) ∞
        (fun x : M ↦ Bundle.TotalSpace.mk' (Fin A.rank → ℂ) (E := A.core.Fiber) x (s x)) U :=
  Iff.rfl

private theorem isHolomorphicSectionOn_comp_dualMap {A B : FiniteRankBundleCore ℂ M}
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞] {f : A ⟶ B}
    (hf : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    {U : Set M} {s : ∀ x : M, B.dual.core.Fiber x} (hs : IsHolomorphicSectionOn E B.dual U s) :
    IsHolomorphicSectionOn E A.dual U (fun x ↦ (dualMap f).fiberMap x (s x)) :=
  ((contMDiff_totalSpaceMap_dualMap f hf).comp_contMDiffOn hs).congr fun x _ ↦
    ((dualMap f).totalSpaceMap_mk x (s x)).symm

variable (E) in
/-- A singular dual Hermitian metric `h` on `A` is **positively curved** (Griffiths semipositive)
if locally every holomorphic dual section `s` has plurisubharmonic log dual norm. -/
def SingularDualMetric.IsPositivelyCurved {A : FiniteRankBundleCore ℂ M}
    (h : SingularDualMetric A) : Prop :=
  ∀ U, IsOpen U → ∀ (s : ∀ x : M, A.dual.core.Fiber x),
    IsHolomorphicSectionOn E A.dual U s → ∀ x ∈ U,
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
        ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
          Complex.IsPlurisubharmonicOn
            (fun z : E ↦ h.logDualNorm (e.symm z) (s (e.symm z))) (e '' W)

theorem SingularDualMetric.isPositivelyCurved_def {A : FiniteRankBundleCore ℂ M}
    (h : SingularDualMetric A) :
    h.IsPositivelyCurved E ↔
      ∀ U, IsOpen U → ∀ (s : ∀ x : M, A.dual.core.Fiber x),
        IsHolomorphicSectionOn E A.dual U s → ∀ x ∈ U,
          ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
            ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
              Complex.IsPlurisubharmonicOn
                (fun z : E ↦ h.logDualNorm (e.symm z) (s (e.symm z))) (e '' W) := Iff.rfl

variable (E) in
/-- A finite-rank vector bundle `A` is **positively curved** if it admits a
positively curved singular dual Hermitian metric. -/
def IsPositivelyCurved (A : FiniteRankBundleCore ℂ M) : Prop :=
  ∃ h : SingularDualMetric A, h.IsPositivelyCurved E

theorem isPositivelyCurved_def (A : FiniteRankBundleCore ℂ M) :
    A.IsPositivelyCurved E ↔ ∃ h : SingularDualMetric A, h.IsPositivelyCurved E := Iff.rfl

@[simp, grind =] theorem isPositivelyCurved_iff {A : FiniteRankBundleCore ℂ M} :
    A.IsPositivelyCurved E ↔ ∃ h : SingularDualMetric A, h.IsPositivelyCurved E := Iff.rfl
end HolomorphicCore

section ComplexManifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SingularDualMetric
variable {A B : FiniteRankBundleCore ℂ M}

variable (E) in
/-- A singular dual Hermitian metric `h` on `A` is **`σ`-plurisubharmonic** (has curvature bounded
below by `-σ`) for a smooth real `2`-form `σ : SmoothTwoForm 𝓘(ℝ, E) M`. -/
def IsFormPsh (h : SingularDualMetric A)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ U, IsOpen U → ∀ (s : ∀ x : M, A.dual.core.Fiber x),
    IsHolomorphicSectionOn E A.dual U s → ∀ x ∈ U,
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
        ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
          ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ (e '' W) →
            (∀ z ∈ e '' W, ∀ v : E,
              (2 : ℝ)⁻¹ * σ.eval₂ (e.symm z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)
                (SmoothAlmostComplexStructure.ofComplexManifold E M (e.symm z)
                  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)) ≤
                (TauCeti.leviForm φ z v v).re) →
            Complex.IsPlurisubharmonicOn
              (fun z : E ↦ h.logDualNorm (e.symm z) (s (e.symm z)) + (φ z : EReal)) (e '' W)

theorem isFormPsh_def (h : SingularDualMetric A)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    h.IsFormPsh E σ ↔
      ∀ U, IsOpen U → ∀ (s : ∀ x : M, A.dual.core.Fiber x),
        IsHolomorphicSectionOn E A.dual U s → ∀ x ∈ U,
          ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
            ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
              ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ (e '' W) →
                (∀ z ∈ e '' W, ∀ v : E,
                  (2 : ℝ)⁻¹ * σ.eval₂ (e.symm z)
                      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)
                      (SmoothAlmostComplexStructure.ofComplexManifold E M (e.symm z)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)) ≤
                    (TauCeti.leviForm φ z v v).re) →
                Complex.IsPlurisubharmonicOn
                  (fun z : E ↦ h.logDualNorm (e.symm z) (s (e.symm z)) + (φ z : EReal))
                  (e '' W) := Iff.rfl

/-- Every positively curved singular dual metric is `σ`-plurisubharmonic for every semipositive
`(1, 1)`-form `σ`. -/
theorem IsPositivelyCurved.isFormPsh
    {h : SingularDualMetric A} (hh : h.IsPositivelyCurved E) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSemipositive E) : h.IsFormPsh E σ := fun U hU s hs x hx ↦ by
  obtain ⟨e, he, W, hW_open, hxW, hW_sub, hpsh⟩ := hh U hU s hs x hx
  have heW := e.isOpen_image_of_subset_source hW_open (hW_sub.trans inter_subset_right)
  exact ⟨e, he, W, hW_open, hxW, hW_sub, fun φ hφ hlevi ↦
    hpsh.add ((Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg heW hφ).2
      fun z hz v ↦ (mul_nonneg (by positivity) (hσ.eval₂_nonneg _ _)).trans (hlevi z hz v))⟩

/-- A singular dual metric is positively curved if and only if it is `0`-plurisubharmonic. -/
theorem isPositivelyCurved_iff_isFormPsh_zero
    (h : SingularDualMetric A) :
    h.IsPositivelyCurved E ↔ h.IsFormPsh E (0 : SmoothTwoForm 𝓘(ℝ, E) M) := by
  refine ⟨fun hh ↦ hh.isFormPsh SmoothTwoForm.isSemipositive_zero,
    fun h0 U hU s hs x hx ↦ ?_⟩
  obtain ⟨e, he, W, hW_open, hxW, hW_sub, hpsh⟩ := h0 U hU s hs x hx
  refine ⟨e, he, W, hW_open, hxW, hW_sub, ?_⟩
  simpa only [EReal.coe_zero, add_zero] using hpsh (fun _ : E ↦ (0 : ℝ)) contDiffOn_const
    fun z _ v ↦ by simp [SmoothBundleForm.eval₂_apply, TauCeti.leviForm_def,
      LinearMap.BilinForm.leviForm_apply]

/-- `IsFormPsh` is monotone in the `(1, 1)`-form partial order `SmoothTwoForm.FormLE`. -/
theorem IsFormPsh.mono_formLE {h : SingularDualMetric A}
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hh : h.IsFormPsh E σ₁)
    (hle : SmoothTwoForm.FormLE E σ₁ σ₂) : h.IsFormPsh E σ₂ := fun U hU s hs x hx ↦ by
  obtain ⟨e, he, W, hW_open, hxW, hW_sub, hpsh⟩ := hh U hU s hs x hx
  exact ⟨e, he, W, hW_open, hxW, hW_sub, fun φ hφ hlevi ↦ hpsh φ hφ fun z hz v ↦
    (mul_le_mul_of_nonneg_left (hle.eval₂_le _ _) (by positivity)).trans (hlevi z hz v)⟩

/-- Quotient metric along a generically surjective holomorphic bundle morphism preserves
`IsFormPsh`. -/
theorem IsFormPsh.quotientOfGenericallySurjective
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞] {h : SingularDualMetric A}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hh : h.IsFormPsh E σ) (f : A ⟶ B)
    (hf_hol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    (hf_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) :
    (h.quotientOfGenericallySurjective f hf_surj).IsFormPsh E σ :=
  fun U hU s hs x hx ↦ hh U hU (fun y ↦ (dualMap f).fiberMap y (s y))
    (isHolomorphicSectionOn_comp_dualMap hf_hol hs) x hx

/-- Quotient metric along a generically surjective holomorphic morphism preserves positive
curvature. -/
theorem IsPositivelyCurved.quotientOfGenericallySurjective
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞] {h : SingularDualMetric A}
    (hh : h.IsPositivelyCurved E) (f : A ⟶ B)
    (hf_hol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    (hf_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) :
    (h.quotientOfGenericallySurjective f hf_surj).IsPositivelyCurved E :=
  (isPositivelyCurved_iff_isFormPsh_zero _).2
    (((isPositivelyCurved_iff_isFormPsh_zero h).1 hh).quotientOfGenericallySurjective f hf_hol
      hf_surj)
section Pullback
variable {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E') ∞ M'] in
private theorem isHolomorphicSectionOn_pushforward_localInverse
    {ν : C(M', M)}
    {Φ : PartialDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) M' M ∞} (hΦν : EqOn ν Φ Φ.source)
    {U' : Set M'} (hU' : IsOpen U') {s' : ∀ x' : M', (A.pullback ν).dual.core.Fiber x'}
    (hs' : IsHolomorphicSectionOn E' (A.pullback ν).dual U' s') :
    IsHolomorphicSectionOn E A.dual (Φ '' (U' ∩ Φ.source)) (fun w : M ↦ s' (Φ.symm w)) := by
  rintro _ ⟨x₀, ⟨hx₀U', hx₀Φ⟩, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩)
  have htriv_s' : ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, Fin (A.pullback ν).dual.rank → ℂ) ∞
      (fun x' : M' ↦ (trivializationAt (Fin (A.pullback ν).dual.rank → ℂ)
        (A.pullback ν).dual.core.Fiber x₀ ⟨x', s' x'⟩).2) x₀ :=
    (contMDiffAt_totalSpace_iff.1 (hs'.contMDiffAt (hU'.mem_nhds hx₀U'))).2
  have hsymm_w₀ : Φ.symm (Φ x₀) = x₀ := Φ.left_inv hx₀Φ
  have htriv_s'' : ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, Fin (A.pullback ν).dual.rank → ℂ) ∞
      (fun x' : M' ↦ (trivializationAt (Fin (A.pullback ν).dual.rank → ℂ)
        (A.pullback ν).dual.core.Fiber x₀ ⟨x', s' x'⟩).2) (Φ.symm (Φ x₀)) := by
    rw [hsymm_w₀]; exact htriv_s'
  refine (htriv_s''.comp (Φ x₀) (Φ.contMDiffOn_invFun.contMDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source hx₀Φ)))).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx₀Φ)] with w hw
  have hν_eq : ν (Φ.symm w) = w := (hΦν (Φ.map_target hw)).trans (Φ.right_inv hw)
  simp only [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt,
    VectorBundleCore.localTriv_apply, indexAt_eq, coordChange_dual, coordChange_pullback,
    hΦν hx₀Φ]
  exact congrArg (fun u : M ↦ (A.core.coordChange (Φ x₀) u u).piTranspose (s' (Φ.symm w)))
    hν_eq.symm

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma pullbackChart_mem_maximalAtlas
    (Φ : PartialDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) M' M ∞)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (L : E' ≃L[ℂ] E) :
    (Φ.toOpenPartialHomeomorph.trans e).trans L.symm.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ, E') ∞ M' := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨(L.symm.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
      (Φ.contMDiffOn_toFun.mono inter_subset_left) fun _ hx ↦ hx.2)).mono fun _ hx ↦ hx.1,
    (Φ.contMDiffOn_invFun.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      inter_subset_left) fun _ hx ↦ hx.2).comp L.contDiff.contMDiff.contMDiffOn
        fun _ hx ↦ hx.2⟩

private lemma mdiffAt_chart_symm {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {e : OpenPartialHomeomorph N F}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ N) {z : F} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) e.symm z :=
  (((by simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffOn_symm_of_mem_maximalAtlas he).restrictScalars ℝ :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm e.target).mdifferentiableOn
    (by simp) z hz)).mdifferentiableAt (e.open_target.mem_nhds hz)

private lemma eval₂_mpullback_chart_eq {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {e' : OpenPartialHomeomorph M' E'} (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E') ∞ M')
    (L : E' ≃L[ℂ] E) {z : E} (hz_tgt : z ∈ e.target) {z' : E'} (hz'_tgt : z' ∈ e'.target)
    (hz'L : L z' = z) (hev : ν ∘ e'.symm =ᶠ[𝓝 z'] e.symm ∘ L) (v : E) :
    (SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff σ).eval₂ (e'.symm z')
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e'.symm z' (L.symm v))
        (SmoothAlmostComplexStructure.ofComplexManifold E' M' (e'.symm z')
          (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e'.symm z' (L.symm v))) =
      σ.eval₂ (e.symm z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)
        (SmoothAlmostComplexStructure.ofComplexManifold E M (e.symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)) := by
  have hνR : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ ν := (hν.restrictScalars ℝ).contMDiff
  have hmf_eq : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) ν (e'.symm z')
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e'.symm z' (L.symm v)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v := by
    have h1 := mfderiv_comp z' (hνR.mdifferentiable (by simp) (e'.symm z'))
      (mdiffAt_chart_symm he' hz'_tgt)
    have h2 := mfderiv_comp z' (hz'L ▸ mdiffAt_chart_symm he hz_tgt)
      (((L.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff (n := ∞)).mdifferentiable
        (by simp) z')
    have h4' := congrArg
      (fun T : TangentSpace 𝓘(ℝ, E') z' →L[ℝ] TangentSpace 𝓘(ℝ, E) _ ↦
        T ((NormedSpace.fromTangentSpace z').symm (L.symm v)))
      (h1.symm.trans ((hev.mfderiv_eq (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, E))).trans h2))
    have hL_mf :
        mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (L.toContinuousLinearMap.restrictScalars ℝ) z'
          ((NormedSpace.fromTangentSpace z').symm (L.symm v)) =
        (NormedSpace.fromTangentSpace (L z')).symm v := by
      rw [mfderiv_eq_fderiv]
      change (NormedSpace.fromTangentSpace (L z')).symm
        (fderiv ℝ (L.toContinuousLinearMap.restrictScalars ℝ) z' (L.symm v)) = _
      rw [(L.toContinuousLinearMap.restrictScalars ℝ).fderiv]; simp
    dsimp only [ContinuousLinearMap.comp_apply] at h4'
    change _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (L z'))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (L.toContinuousLinearMap.restrictScalars ℝ) z'
        ((NormedSpace.fromTangentSpace z').symm (L.symm v))) at h4'
    rw [hL_mf, NormedSpace.fromTangentSpace_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply] at h4'
    subst hz'L; exact h4'
  have hJν :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hν.contMDiff.mdifferentiable (by simp))
  rw [SmoothForm.eval₂_mpullback ν hνR,
    (isPseudoholomorphic_iff.mp hJν (e'.symm z')).mfderiv_apply_commute]
  change σ.eval₂ (ν (e'.symm z')) _
    (SmoothAlmostComplexStructure.ofComplexManifold E M (ν (e'.symm z')) _) = _
  rw [hmf_eq]
  exact congrArg (fun a : M ↦ σ.eval₂ a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v)
    (SmoothAlmostComplexStructure.ofComplexManifold E M a
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v))) (by simpa [hz'L] using hev.self_of_nhds)

/-- Pullback of a singular dual metric along a holomorphic local diffeomorphism preserves
`IsFormPsh` with respect to the pulled-back smooth two-form. -/
theorem IsFormPsh.pullback {h : SingularDualMetric A}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hh : h.IsFormPsh E σ) {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (h.pullback ⟨ν, hν.contMDiff.continuous⟩ hν.isOpenMap).IsFormPsh E'
      (SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff σ) := by
  intro U' hU' s' hs' x' hx'U'
  let Ψ := (hν x').localInverse
  let Φ : PartialDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) M' M ∞ := Ψ.symm
  have hx'Φ : x' ∈ Φ.source := (hν x').localInverse_mem_target
  have hΦν : EqOn ν Φ Φ.source := fun p hp ↦
    (congrArg ν (Ψ.right_inv hp)).symm.trans ((hν x').localInverse_right_inv (Φ.map_source hp))
  obtain ⟨e, he, W, hW_open, hyW, hW_sub, hpsh⟩ := hh (Φ '' (U' ∩ Φ.source))
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU'.inter Φ.open_source)
      inter_subset_right) _
    (isHolomorphicSectionOn_pushforward_localInverse hΦν hU' hs')
    (ν x') (hΦν hx'Φ ▸ mem_image_of_mem Φ ⟨hx'U', hx'Φ⟩)
  let L : E' ≃L[ℂ] E := (hν x').mfderivToContinuousLinearEquiv (by simp)
  let e' : OpenPartialHomeomorph M' E' :=
    (Φ.toOpenPartialHomeomorph.trans e).trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have he' := pullbackChart_mem_maximalAtlas Φ he L
  let W' : Set M' := Φ.source ∩ Φ ⁻¹' W
  have hW'_sub_U' : W' ⊆ U' := fun p ⟨hpΦ, hpW⟩ ↦ by
    obtain ⟨q, ⟨hqU', hqΦ⟩, hqp⟩ := (hW_sub hpW).1
    have h := congrArg Φ.symm hqp
    change Φ.toPartialEquiv.symm (Φ.toPartialEquiv q) =
      Φ.toPartialEquiv.symm (Φ.toPartialEquiv p) at h
    rw [Φ.left_inv hqΦ, Φ.left_inv hpΦ] at h; exact h ▸ hqU'
  have hW'_sub_src : W' ⊆ e'.source :=
    fun _ ⟨hpΦ, hpW⟩ ↦ ⟨⟨hpΦ, (hW_sub hpW).2⟩, mem_univ _⟩
  have he'W'_eq : e' '' W' = L ⁻¹' (e '' W) := by
    ext z'; constructor
    · rintro ⟨p, ⟨_, hpW⟩, rfl⟩; exact ⟨Φ p, hpW, by simp [e']⟩
    · rintro ⟨_, hwW, hzw⟩; obtain ⟨p, ⟨_, hpΦ⟩, rfl⟩ := (hW_sub hwW).1
      exact ⟨p, ⟨hpΦ, hwW⟩, by change L.symm (e (Φ p)) = z'; rw [hzw, L.symm_apply_apply]⟩
  have hν_e'symm : ∀ u ∈ e' '' W', ν (e'.symm u) = e.symm (L u) := fun u hu ↦ by
    obtain ⟨y, hyW, hyu⟩ := show L u ∈ e '' W by rwa [he'W'_eq] at hu
    have hyt : y ∈ Φ.target := by
      obtain ⟨p, ⟨_, hpΦ⟩, rfl⟩ := (hW_sub hyW).1; exact Φ.map_source hpΦ
    have hey : e.symm (L u) = y := by rw [← hyu, e.left_inv (hW_sub hyW).2]
    change ν (Φ.toPartialEquiv.symm (e.symm (L u))) = e.symm (L u)
    rw [hey, hΦν (Φ.map_target hyt), Φ.right_inv hyt]
  have hW'_open := Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hW_open
  refine ⟨e', he', W', hW'_open,
    ⟨hx'Φ, by simpa only [mem_preimage, ← hΦν hx'Φ] using hyW⟩,
    subset_inter hW'_sub_U' hW'_sub_src, fun φ' hφ' hlevi' ↦ ?_⟩
  have he'W'_open : IsOpen (e' '' W') := e'.isOpen_image_of_subset_source hW'_open hW'_sub_src
  have hpsh_L := (hpsh (φ' ∘ L.symm)
    (hφ'.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      fun z hz ↦ by rw [he'W'_eq]; simpa [mem_preimage] using hz)
    fun z hz v ↦ by
      set z' : E' := L.symm z
      have hz' : z' ∈ e' '' W' := by rw [he'W'_eq]; simpa [z'] using hz
      have hz_tgt : z ∈ e.target := by
        obtain ⟨_, h, rfl⟩ := hz; exact e.map_source (hW_sub h).2
      have hz'_tgt : z' ∈ e'.target := by
        obtain ⟨_, h, h'⟩ := hz'; exact h' ▸ e'.map_source (hW'_sub_src h)
      have hform := eval₂_mpullback_chart_eq hν (σ := σ) he he' L hz_tgt hz'_tgt
        (L.apply_symm_apply z) (Eventually.mono (he'W'_open.mem_nhds hz') hν_e'symm) v
      have hc := TauCeti.leviForm_comp_apply (f := φ') (g := (L.symm : E → E'))
        (hφ'.contDiffAt (he'W'_open.mem_nhds hz')) L.symm.contDiff.contDiffAt v v
      rw [L.symm.fderiv] at hc; rw [hc, ← hform]; exact hlevi' z' hz' (L.symm v)
    ).comp_continuousLinearMap (L : E' →L[ℂ] E)
  change Complex.IsPlurisubharmonicOn _ ((L : E' →L[ℂ] E) ⁻¹' (e '' W)) at hpsh_L
  rw [show (L : E' →L[ℂ] E) ⁻¹' (e '' W) = e' '' W' from he'W'_eq.symm] at hpsh_L
  refine hpsh_L.congr fun z' hz' ↦ ?_; rw [logDualNorm_pullback]
  change h.logDualNorm (e.symm (L z')) (s' (Φ.symm (e.symm (L z')))) +
      (φ' (L.symm (L z')) : EReal) =
    h.logDualNorm (ν (e'.symm z')) (s' (e'.symm z')) + (φ' z' : EReal)
  rw [L.symm_apply_apply, hν_e'symm z' hz']; rfl

/-- Pullback of a singular dual metric along a holomorphic local diffeomorphism preserves positive
curvature. -/
theorem IsPositivelyCurved.pullback {h : SingularDualMetric A}
    (hh : h.IsPositivelyCurved E) {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (h.pullback ⟨ν, hν.contMDiff.continuous⟩ hν.isOpenMap).IsPositivelyCurved E' := by
  rw [isPositivelyCurved_iff_isFormPsh_zero]
  have h0 := ((isPositivelyCurved_iff_isFormPsh_zero h).1 hh).pullback hν
  rwa [show SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff
    (0 : SmoothTwoForm 𝓘(ℝ, E) M) = 0 by ext x v; simp] at h0
end Pullback
end SingularDualMetric

variable {A B : FiniteRankBundleCore ℂ M}

variable (E) in
/-- A finite-rank vector bundle `A` is **pseudo-effective with respect to `σ`** if
for every positive integer `m` and every `ε > 0`, `Sym^m A` carries an `(ε • σ)`-psh metric. -/
def IsPseudoEffectiveWith (A : FiniteRankBundleCore ℂ M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
    ∃ h : SingularDualMetric ((symmetricPower ℂ M m).obj A), h.IsFormPsh E (ε • σ)

variable (E) in
/-- A finite-rank vector bundle `A` is **pseudo-effective** if there exists a smooth
Hermitian form `σ` on `M` with respect to which `A` is pseudo-effective. -/
def IsPseudoEffective (A : FiniteRankBundleCore ℂ M) : Prop :=
  ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsHermitian E ∧ A.IsPseudoEffectiveWith E σ

theorem isPseudoEffectiveWith_def (A : FiniteRankBundleCore ℂ M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    A.IsPseudoEffectiveWith E σ ↔ ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ h : SingularDualMetric ((symmetricPower ℂ M m).obj A),
        h.IsFormPsh E (ε • σ) := Iff.rfl

@[simp, grind =] theorem isPseudoEffectiveWith_iff
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} :
    A.IsPseudoEffectiveWith E σ ↔ ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ h : SingularDualMetric ((symmetricPower ℂ M m).obj A),
        h.IsFormPsh E (ε • σ) := Iff.rfl

theorem isPseudoEffective_def (A : FiniteRankBundleCore ℂ M) :
    A.IsPseudoEffective E ↔
      ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M,
        σ.IsHermitian E ∧ A.IsPseudoEffectiveWith E σ := Iff.rfl

@[simp, grind =] theorem isPseudoEffective_iff :
    A.IsPseudoEffective E ↔
      ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M,
        σ.IsHermitian E ∧ A.IsPseudoEffectiveWith E σ := Iff.rfl

/-- `IsPseudoEffectiveWith` is monotone in the `(1, 1)`-form partial order `FormLE`. -/
theorem IsPseudoEffectiveWith.mono_formLE
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hA : A.IsPseudoEffectiveWith E σ₁)
    (hle : SmoothTwoForm.FormLE E σ₁ σ₂) :
    A.IsPseudoEffectiveWith E σ₂ := fun m hm ε hε ↦
  let ⟨h, hh⟩ := hA m hm ε hε; ⟨h, hh.mono_formLE (hle.smul_of_nonneg hε.le)⟩

/-- Positive curvature is preserved under generically surjective holomorphic bundle morphisms. -/
theorem IsPositivelyCurved.quotientOfGenericallySurjective
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞]
    (hA : A.IsPositivelyCurved E) (f : A ⟶ B)
    (hf_hol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    (hf_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) : B.IsPositivelyCurved E :=
  let ⟨h, hh⟩ := hA
  ⟨h.quotientOfGenericallySurjective f hf_surj,
    hh.quotientOfGenericallySurjective f hf_hol hf_surj⟩

/-- Pseudo-effectivity with respect to `σ` is preserved under generically surjective holomorphic
bundle morphisms. -/
theorem IsPseudoEffectiveWith.quotientOfGenericallySurjective
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞] {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hA : A.IsPseudoEffectiveWith E σ) (f : A ⟶ B)
    (hf_hol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    (hf_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) : B.IsPseudoEffectiveWith E σ :=
  fun m hm ε hε ↦ by
    obtain ⟨h, hh⟩ := hA m hm ε hε
    obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁⟩ := hf_surj
    have hsym_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
        ∀ x ∈ U₁, Function.Surjective (((symmetricPower ℂ M m).map f).fiberMap x) :=
      ⟨U₁, hU₁_open, hU₁_dense,
        fun x hx ↦ surjective_fiberMap_symmetricPower_map m f (hU₁ x hx)⟩
    exact ⟨h.quotientOfGenericallySurjective ((symmetricPower ℂ M m).map f) hsym_surj,
      hh.quotientOfGenericallySurjective ((symmetricPower ℂ M m).map f)
        (contMDiff_totalSpaceMap_symmetricPower_map (I := 𝓘(ℂ, E)) (n := ∞) m f hf_hol)
        hsym_surj⟩

/-- Pseudo-effectivity is preserved under generically surjective holomorphic bundle morphisms. -/
theorem IsPseudoEffective.quotientOfGenericallySurjective
    [VectorBundleCore.IsContMDiff A.core 𝓘(ℂ, E) ∞]
    [VectorBundleCore.IsContMDiff B.core 𝓘(ℂ, E) ∞]
    (hA : A.IsPseudoEffective E) (f : A ⟶ B)
    (hf_hol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, Fin B.rank → ℂ)) ∞ f.totalSpaceMap)
    (hf_surj : ∃ U₁ : Set M, IsOpen U₁ ∧ Dense U₁ ∧
      ∀ x ∈ U₁, Function.Surjective (f.fiberMap x)) : B.IsPseudoEffective E :=
  let ⟨σ, hσ, hAσ⟩ := hA
  ⟨σ, hσ, hAσ.quotientOfGenericallySurjective f hf_hol hf_surj⟩

section BundlePullback
variable {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- Positive curvature is preserved under pullback along a holomorphic local diffeomorphism. -/
theorem IsPositivelyCurved.pullback
    (hA : A.IsPositivelyCurved E) {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (A.pullback ⟨ν, hν.contMDiff.continuous⟩).IsPositivelyCurved E' :=
  let ⟨h, hh⟩ := hA
  ⟨h.pullback ⟨ν, hν.contMDiff.continuous⟩ hν.isOpenMap, hh.pullback hν⟩

/-- Pseudo-effectivity with respect to `σ` is preserved under pullback along a holomorphic local
diffeomorphism, with respect to the pulled-back form `ν^* σ`. -/
theorem IsPseudoEffectiveWith.pullback
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hA : A.IsPseudoEffectiveWith E σ) {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (A.pullback ⟨ν, hν.contMDiff.continuous⟩).IsPseudoEffectiveWith E'
      (SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff σ) := by
  intro m hm ε hε; obtain ⟨h, hh⟩ := hA m hm ε hε
  have hsmul : SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff (ε • σ) =
      ε • SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff σ := by ext x v; simp
  have hhpb := hh.pullback hν; rw [hsmul] at hhpb
  exact ⟨h.pullback ⟨ν, hν.contMDiff.continuous⟩ hν.isOpenMap, hhpb⟩

/-- Pseudo-effectivity is preserved under pullback along a holomorphic local diffeomorphism. -/
theorem IsPseudoEffective.pullback
    (hA : A.IsPseudoEffective E) {ν : M' → M}
    (hν : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ ν) :
    (A.pullback ⟨ν, hν.contMDiff.continuous⟩).IsPseudoEffective E' :=
  let ⟨σ, hσ, hAσ⟩ := hA
  ⟨SmoothForm.mpullback ν (hν.restrictScalars ℝ).contMDiff σ,
    hσ.mpullback_of_isLocalDiffeomorph hν, hAσ.pullback hν⟩
end BundlePullback
end ComplexManifold

/-! ### 4. Positive and negative witnesses on complex manifolds and `ℂ` -/
section Witnesses
private lemma isPlurisubharmonicOn_log_euclideanPi {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {r : ℕ} {U : Set V} (hU : IsOpen U) {g : V → Fin r → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    Complex.IsPlurisubharmonicOn
      (fun z ↦ (ExtendedHermitianSeminorm.euclideanPi r).logNorm (g z)) U := by
  refine ⟨fun z _ ↦ ExtendedHermitianSeminorm.logNorm_lt_top
      (ExtendedHermitianSeminorm.isFiniteSeminorm_euclideanPi r) (g z),
    (ENNReal.continuous_log.comp_continuousOn (ENNReal.continuous_coe.comp_continuousOn
      ((EuclideanSpace.equiv (Fin r) ℂ).symm.continuous.comp_continuousOn
        hg.continuousOn).nnNorm)).upperSemicontinuousOn,
    fun z hz v hD M hM ↦ ?_⟩
  let w₀ : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (g z)
  by_cases hw₀ : w₀ = 0
  · simp [(EuclideanSpace.equiv (Fin r) ℂ).symm.injective (by simpa [w₀] using hw₀)]
  · have hnw₀ : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
    let u : EuclideanSpace ℂ (Fin r) := (‖w₀‖⁻¹ : ℂ) • w₀
    have hnu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnw₀.ne']
    let L : (Fin r → ℂ) →L[ℂ] ℂ :=
      (innerSL ℂ u).comp (EuclideanSpace.equiv (Fin r) ℂ).symm.toContinuousLinearMap
    let f : V → ℂ := fun y ↦ L (g y)
    have hf_diff : DifferentiableOn ℂ f U := L.differentiable.comp_differentiableOn hg
    have hf_le : ∀ y : V, ENNReal.log (ENNReal.ofReal ‖f y‖) ≤
        (ExtendedHermitianSeminorm.euclideanPi r).logNorm (g y) := fun y ↦
      ENNReal.log_le_log <| by
        rw [ExtendedHermitianSeminorm.euclideanPi_apply, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [f, L, hnu] using norm_inner_le_norm u (WithLp.toLp 2 (g y)))
    have hlog_z : ENNReal.log (ENNReal.ofReal ‖f z‖) =
        (ExtendedHermitianSeminorm.euclideanPi r).logNorm (g z) := by
      have hinner : f z = (‖w₀‖ : ℂ) := by
        change inner ℂ ((‖w₀‖⁻¹ : ℂ) • w₀) w₀ = (‖w₀‖ : ℂ)
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
        simp only [map_inv₀, Complex.conj_ofReal, Complex.coe_algebraMap, sq]
        field_simp [hnw₀.ne']
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg hnw₀.le,
        ExtendedHermitianSeminorm.logNorm_def, ExtendedHermitianSeminorm.euclideanPi_apply,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact (mul_le_mul_of_nonneg_left (MeasureTheory.setLIntegral_mono' measurableSet_Ioc
      fun θ _ ↦ EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hf_le _)))
      (by simp)).trans (by
      simpa only [hlog_z] using
        (Complex.isPlurisubharmonicOn_log_ofReal_norm hU hf_diff).deficit_lintegral_le hz hD
          fun θ hθ ↦ (hf_le _).trans (hM θ hθ))

private lemma isPositivelyCurved_euclidean_of_coordChange_id
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (A : FiniteRankBundleCore ℂ M)
    (hcc : ∀ i j x, A.core.coordChange i j x = ContinuousLinearMap.id ℂ (Fin A.rank → ℂ)) :
    let h : SingularDualMetric A :=
      { norm := fun _ ↦ ExtendedHermitianSeminorm.euclideanPi A.rank
        exists_open_dense_smooth_locus := ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ ↦
          ⟨ExtendedHermitianSeminorm.isFiniteSeminorm_euclideanPi A.rank,
            ExtendedHermitianSeminorm.isDefiniteSeminorm_euclideanPi A.rank⟩⟩ }
    h.IsPositivelyCurved E := fun U hU s hs x hx ↦ by
  let e : OpenPartialHomeomorph M E := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  let W : Set M := U ∩ e.source
  have hs_mdiff : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin A.dual.rank → ℂ) ∞
      (fun y : M ↦ (s y : Fin A.dual.rank → ℂ)) W := fun y hy ↦ by
    have htriv := (contMDiffAt_totalSpace_iff.1 (hs.contMDiffAt (hU.mem_nhds hy.1))).2
    have htriv_eq : ∀ z : M,
        s z = (trivializationAt (Fin A.dual.rank → ℂ) A.dual.core.Fiber y ⟨z, s z⟩).2 :=
      fun z ↦ by
        simp only [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt,
          VectorBundleCore.localTriv_apply, indexAt_eq, coordChange_dual, hcc,
          ContinuousLinearMap.piTranspose_id]; rfl
    exact (htriv.congr_of_eventuallyEq (Eventually.of_forall htriv_eq)).contMDiffWithinAt
  have hg_diff :
      DifferentiableOn ℂ (fun z : E ↦ (s (e.symm z) : Fin A.rank → ℂ)) (e '' W) :=
    ((hs_mdiff.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz ↦ by
      obtain ⟨y, hyW, rfl⟩ := hz; exact e.map_source hyW.2) fun z hz ↦ by
        obtain ⟨y, hyW, rfl⟩ := hz
        change e.symm (e y) ∈ W; rwa [e.left_inv hyW.2]).mdifferentiableOn
      (by simp)).differentiableOn
  exact ⟨e, he, W, hU.inter e.open_source, ⟨hx, mem_chart_source E x⟩, subset_rfl,
    isPlurisubharmonicOn_log_euclideanPi
      (e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right) hg_diff⟩

/-- Constant Euclidean singular dual metric on `trivial ℂ M r` is positively curved. -/
theorem isPositivelyCurved_euclideanTrivial {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (r : ℕ) :
    (SingularDualMetric.euclideanTrivial M r).IsPositivelyCurved E :=
  isPositivelyCurved_euclidean_of_coordChange_id (trivial ℂ M r) fun _ _ _ ↦ rfl

/-- The trivial holomorphic bundle `trivial ℂ M r` is positively curved on every complex
manifold. -/
theorem isPositivelyCurved_trivial {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (r : ℕ) :
    (trivial ℂ M r).IsPositivelyCurved E :=
  ⟨SingularDualMetric.euclideanTrivial M r, isPositivelyCurved_euclideanTrivial r⟩

/-- The trivial holomorphic bundle `trivial ℂ M r` is pseudo-effective with respect to every
semipositive `(1, 1)`-form `σ` on `M`. -/
theorem isPseudoEffectiveWith_trivial_of_isSemipositive {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (r : ℕ) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) :
    (trivial ℂ M r).IsPseudoEffectiveWith E σ := fun m _ ε hε ↦
  let hpos := isPositivelyCurved_euclidean_of_coordChange_id (E := E)
    ((symmetricPower ℂ M m).obj (trivial ℂ M r)) (fun _ _ _ ↦ by
      simp only [coordChange_symmetricPower_obj, coordChange_trivial]
      exact ContinuousLinearMap.symmetricPowerCoords_id m r)
  ⟨_, hpos.isFormPsh (hσ.smul_of_nonneg hε.le)⟩

/-- On the nontrivial complex plane `ℂ`, `trivial ℂ ℂ r` is pseudo-effective. -/
theorem isPseudoEffective_trivial_complex (r : ℕ) : (trivial ℂ ℂ r).IsPseudoEffective ℂ :=
  ⟨complexPlaneKahlerForm, isHermitian_complexPlaneKahlerForm,
    isPseudoEffectiveWith_trivial_of_isSemipositive r isSemipositive_complexPlaneKahlerForm⟩

/-- Smooth strictly positive Gaussian-decaying singular dual metric on `trivial ℂ ℂ 1` obtained
by scaling the Euclidean dual norm by `z ↦ exp (-‖z‖²)`. -/
noncomputable def negCurvedTrivialMetric : SingularDualMetric (trivial ℂ ℂ 1) :=
  (SingularDualMetric.euclideanTrivial ℂ 1).scaleFun
    (fun z ↦ Real.toNNReal (Real.exp (-(‖z‖ ^ 2))))
    (fun _ ↦ Real.toNNReal_pos.2 (Real.exp_pos _))

/-- `negCurvedTrivialMetric` is finite and definite everywhere on `ℂ`. -/
theorem negCurvedTrivialMetric_finite_and_definite (z : ℂ) :
    (negCurvedTrivialMetric.norm z).IsFiniteSeminorm ∧
      (negCurvedTrivialMetric.norm z).IsDefiniteSeminorm :=
  ⟨(ExtendedHermitianSeminorm.isFiniteSeminorm_euclideanPi 1).scale _,
    (ExtendedHermitianSeminorm.isDefiniteSeminorm_euclideanPi 1).scale
      (Real.toNNReal_pos.2 (Real.exp_pos _))⟩

/-- On the constant dual section `1`, the log dual norm of `negCurvedTrivialMetric` equals
`-‖z‖²`. -/
@[simp, grind =] theorem logDualNorm_negCurvedTrivialMetric_one (z : ℂ) :
    negCurvedTrivialMetric.logDualNorm z (fun _ : Fin 1 ↦ (1 : ℂ)) =
      ((-‖z‖ ^ 2 : ℝ) : EReal) := by
  have heuc1 :
      (ExtendedHermitianSeminorm.euclideanPi 1).logNorm (fun _ : Fin 1 ↦ (1 : ℂ)) = 0 := by
    have hnn : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))‖₊ = 1 :=
      NNReal.coe_injective (by simp [EuclideanSpace.norm_eq])
    rw [ExtendedHermitianSeminorm.logNorm_def, ExtendedHermitianSeminorm.euclideanPi_apply, hnn,
      ENNReal.coe_one, ENNReal.log_one]
  change ((ExtendedHermitianSeminorm.euclideanPi 1).scale
      (Real.toNNReal (Real.exp (-(‖z‖ ^ 2))))).logNorm (fun _ : Fin 1 ↦ (1 : ℂ)) = _
  rw [ExtendedHermitianSeminorm.logNorm_scale _ (Real.toNNReal_pos.2 (Real.exp_pos _)),
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, heuc1, add_zero]

/-- **Negative curvature witness on `ℂ`**: `negCurvedTrivialMetric` on `trivial ℂ ℂ 1` is
finite and definite everywhere on `ℂ`, yet is not positively curved, proved via
`Complex.not_isPlurisubharmonicOn_neg_norm_sq`. -/
theorem not_isPositivelyCurved_negCurvedTrivialMetric :
    ¬ negCurvedTrivialMetric.IsPositivelyCurved ℂ := by
  intro hpos
  have hsec : IsHolomorphicSectionOn ℂ (trivial ℂ ℂ 1).dual Set.univ
      (fun _ : ℂ ↦ (fun _ : Fin 1 ↦ (1 : ℂ))) := fun z _ ↦ by
    refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩)
    have htriv : ∀ w : ℂ, (trivializationAt (Fin (trivial ℂ ℂ 1).dual.rank → ℂ)
        (trivial ℂ ℂ 1).dual.core.Fiber z ⟨w, fun _ : Fin 1 ↦ (1 : ℂ)⟩).2 =
        (fun _ : Fin 1 ↦ (1 : ℂ)) := fun _ ↦ by
      simp only [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt,
        VectorBundleCore.localTriv_apply, indexAt_eq, coordChange_dual, coordChange_trivial]
      change (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).piTranspose
        (fun _ : Fin 1 ↦ (1 : ℂ)) = _
      rw [ContinuousLinearMap.piTranspose_id, ContinuousLinearMap.id_apply]
    exact contMDiffAt_const.congr_of_eventuallyEq (Eventually.of_forall htriv)
  refine Complex.not_isPlurisubharmonicOn_neg_norm_sq (E := ℂ) isOpen_univ univ_nonempty ?_
  refine (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    (contDiff_norm_sq ℂ).neg.contDiffOn).2 fun x _ v ↦ ?_
  obtain ⟨e, he, W, hW_open, hxW, hW_sub, hpsh⟩ :=
    hpos Set.univ isOpen_univ _ hsec x (mem_univ x)
  have heW_open : IsOpen (e '' W) :=
    e.isOpen_image_of_subset_source hW_open (hW_sub.trans inter_subset_right)
  have he_symm_c2 : ContDiffOn ℂ 2 e.symm (e '' W) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz ↦ by
      obtain ⟨y, hyW, rfl⟩ := hz; exact e.map_source (hW_sub hyW).2).contDiffOn.of_le (by simp)
  have hcomp_c2 : ContDiffOn ℝ 2 (fun z : ℂ ↦ -‖e.symm z‖ ^ 2) (e '' W) :=
    (contDiff_norm_sq ℂ).neg.contDiffOn.comp (he_symm_c2.restrict_scalars ℝ) (mapsTo_univ _ _)
  have hex_mem : e x ∈ e '' W := mem_image_of_mem e hxW
  let u : ℂ := fderiv ℂ e x v
  have hge := (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg heW_open hcomp_c2).1
    (hpsh.congr fun z _ ↦ logDualNorm_negCurvedTrivialMetric_one (e.symm z)) (e x) hex_mem u
  have hlevi_comp := TauCeti.leviForm_comp_apply (f := fun w : ℂ ↦ -‖w‖ ^ 2) (g := e.symm)
    (contDiff_norm_sq ℂ).neg.contDiffAt (he_symm_c2.contDiffAt (heW_open.mem_nhds hex_mem)) u u
  have he_inv : e.symm ∘ e =ᶠ[𝓝 x] id :=
    Eventually.mono (e.open_source.mem_nhds (hW_sub hxW).2) fun y hy ↦ e.left_inv hy
  have hchain : fderiv ℂ e.symm (e x) u = v := by
    have h1 := fderiv_comp x ((he_symm_c2.contDiffAt (heW_open.mem_nhds hex_mem)).differentiableAt
      (by simp)) (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds (hW_sub hxW).2)).contDiffAt.differentiableAt (by simp))
    have h2 := he_inv.fderiv_eq (𝕜 := ℂ); rw [fderiv_id] at h2
    simpa [u] using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T v) (h1.symm.trans h2)
  rw [hchain, e.left_inv (hW_sub hxW).2] at hlevi_comp
  dsimp only [Function.comp_def] at hlevi_comp; rwa [hlevi_comp] at hge

/-- Summary of `[Nontrivial]` positive and negative singular-metric witnesses on `ℂ`. -/
theorem exists_nontrivial_singularDualMetric_witnesses :
    Nontrivial ℂ ∧ (trivial ℂ ℂ 1).IsPositivelyCurved ℂ ∧
      (trivial ℂ ℂ 1).IsPseudoEffective ℂ ∧
      ∃ h : SingularDualMetric (trivial ℂ ℂ 1), ¬ h.IsPositivelyCurved ℂ :=
  ⟨inferInstance, isPositivelyCurved_trivial 1, isPseudoEffective_trivial_complex 1,
    negCurvedTrivialMetric, not_isPositivelyCurved_negCurvedTrivialMetric⟩
end Witnesses
end FiniteRankBundleCore
end TauCeti
