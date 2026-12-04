/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeStar
public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.HermitianManifold.CohomologyPairing
public import PaperLib.Geometry.Hodge.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# Complex and Conjugate Hodge Stars and Hermitian `L²` Inner Products on Forms

For a smooth complex manifold `M` without boundary modelled on a finite-dimensional complex normed
space `E` (`Module.finrank ℂ E = n`) equipped with a smooth Hermitian `2`-form `σ`
(`hσ : σ.IsHermitian E`), this module develops under standard Lean axioms:
1. **Bidegree transport and conjugation compatibility** (`typeFormsCast`), building on
   `AlgebraicGeometry.Kollar.conjForm`.
2. **Complex and conjugate Hodge stars** (`hermitianVolumeForm`, `complexHodgeStar`,
   `conjHodgeStar`, `hodgeStarType`, `conjHodgeStarType`), graded involutivity, conjugation
   equivariance, and bidegree laws `(p, q) ↦ (n - q, n - p)` and `(p, q) ↦ (n - p, n - q)`.
3. **Pointwise and global `L²` Hermitian inner products** (`pointwiseFormInner`,
   `hermitianL2Inner`), sesquilinearity, conjugate symmetry, the pointwise wedge identities
   `conj(α) ∧ ⋆_σ β = ⟨α, β⟩_σ vol_σ` and `α ∧ ⋆̄_σ β = ⟨β, α⟩_σ vol_σ`, nonnegativity, and
   global positive definiteness on compact Hermitian manifolds.

## Main declarations

- `HermitianManifold.typeFormsCast`, `HermitianManifold.hermitianVolumeForm`
- `HermitianManifold.complexHodgeStar`, `HermitianManifold.conjHodgeStar`,
  `HermitianManifold.hodgeStarType`, `HermitianManifold.conjHodgeStarType`,
  `HermitianManifold.complexHodgeStar_complexHodgeStar`,
  `HermitianManifold.complexHodgeStar_isOfType`
- `HermitianManifold.pointwiseFormInner`, `HermitianManifold.hermitianL2Inner`,
  `HermitianManifold.wedgeWith_conjForm_complexHodgeStar_apply`,
  `HermitianManifold.wedgeWith_conjHodgeStar_apply`,
  `HermitianManifold.re_hermitianL2Inner_self_nonneg`,
  `HermitianManifold.hermitianL2Inner_self_eq_zero_iff`
-/

public section

noncomputable section

open AlgebraicGeometry.Kollar (conjForm conjForm_isOfType)
open Bundle Module Set TauCeti SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace HermitianManifold

local instance instComplexHodgeStarFiniteDimReal (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] : FiniteDimensional ℝ E :=
  FiniteDimensional.trans ℝ ℂ E

private abbrev mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

/-! ### 1. Complex Hodge Star, Conjugate Hodge Star, and Bigraded Equivalences -/

section ComplexHodgeStar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem smoothForm_ext_re_im {k : ℕ} {φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hre : SmoothForm.mapCoeff Complex.reCLM φ = SmoothForm.mapCoeff Complex.reCLM ψ)
    (him : SmoothForm.mapCoeff Complex.imCLM φ = SmoothForm.mapCoeff Complex.imCLM ψ) : φ = ψ := by
  ext x v; exact Complex.ext
    (by simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using
      congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ k ↦ η.1 x v) hre)
    (by simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using
      congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ k ↦ η.1 x v) him)

/-- Transport of `(p, q)`-forms across propositional equalities `p₁ = p₂` and `q₁ = q₂`. -/
def typeFormsCast {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (ofComplexManifold E M).typeForms (F := ℂ) p₁ q₁ ≃ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl ℂ _

/-- Underlying smooth form of `HermitianManifold.typeFormsCast`. -/
@[simp, grind =]
theorem coe_typeFormsCast {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p₁ q₁) :
    (typeFormsCast (E := E) (M := M) hp hq φ).1 =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega) φ.1 := by
  subst hp; subst hq; rfl

private theorem mapCoeff_neg_one_pow_smul (L : ℂ →L[ℝ] ℝ) (m k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff L ((-1 : ℂ) ^ m • φ) = (-1 : ℝ) ^ m • SmoothForm.mapCoeff L φ := by
  have h1 : ((-1 : ℂ) ^ m • φ) = ((-1 : ℝ) ^ m) • φ := by
    ext x v
    have hpow : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      hpow, Complex.real_smul, smul_eq_mul]
  rw [h1, LinearMap.map_smul]

private theorem mapCoeff_re_smul {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.reCLM (c • φ) =
      c.re • SmoothForm.mapCoeff Complex.reCLM φ - c.im • SmoothForm.mapCoeff Complex.imCLM φ := by
  ext x v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, SmoothForm.smul_toRoughForm, Submodule.coe_sub, Pi.sub_apply,
    Pi.smul_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Complex.mul_re]

private theorem mapCoeff_im_smul {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.imCLM (c • φ) =
      c.re • SmoothForm.mapCoeff Complex.imCLM φ + c.im • SmoothForm.mapCoeff Complex.reCLM φ := by
  ext x v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, SmoothForm.smul_toRoughForm, Submodule.coe_add, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Complex.mul_im]

variable [FiniteDimensional ℂ E]

private def withMetricTopOrientation {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) :
    Manifold.Orientation 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) (Fin (2 * n)) :=
  (complexTopOrientation E M hn).pullback
    (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    (fun x ↦ by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (by rw [Fintype.card_fin, finrank_real_of_complex, hn])

private theorem orientationAt_withMetricTopOrientation {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (x : WithMetric hσ.toContMDiffRiemannianMetric) :
    (withMetricTopOrientation hσ hn).orientationAt x =
      (complexTopOrientation E M hn).orientationAt x.ofWithMetric := by
  have h := Manifold.Orientation.map_orientationAt_pullback (complexTopOrientation E M hn)
    (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    (fun y ↦ by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (by rw [Fintype.card_fin, finrank_real_of_complex, hn])
    x (ContinuousLinearEquiv.refl ℝ _) (WithMetric.mfderiv_ofWithMetric x).symm
  change _root_.Orientation.map (Fin (2 * n)) (LinearEquiv.refl ℝ _) _ = _ at h
  rwa [_root_.Orientation.map_refl] at h

/-- Riemannian volume form of a smooth Hermitian `2`-form `σ`, transported from `WithMetric`. -/
def hermitianVolumeForm {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
  SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
    WithMetric.contMDiff_toWithMetric
    (SmoothForm.riemannianVolumeForm (withMetricTopOrientation hσ hn))

private theorem hermitianVolumeForm_apply {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (x : M)
    (v : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) :
    (hermitianVolumeForm hσ hn).1 x v = riemannianVolumeForm (withMetricTopOrientation hσ hn)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  simp only [hermitianVolumeForm, SmoothForm.coe_mpullback, mpullback_apply,
    SmoothForm.coe_riemannianVolumeForm, WithMetric.mfderiv_toWithMetric_apply]

private abbrev toWithMetricForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ} :
    SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k :=
  SmoothForm.mpullback (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    WithMetric.contMDiff_ofWithMetric

private theorem toWithMetricForm_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (xg : WithMetric hσ.toContMDiffRiemannianMetric)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) xg) :
    ((toWithMetricForm hσ α).1 xg v : ℝ) = α.1 xg.ofWithMetric v := by
  simp only [toWithMetricForm, SmoothForm.coe_mpullback, mpullback_apply,
    WithMetric.mfderiv_ofWithMetric_apply]

private theorem toWithMetricForm_mapCoeff_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) {k : ℕ} (L : ℂ →L[ℝ] ℝ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    ((toWithMetricForm hσ (SmoothForm.mapCoeff L φ)).1
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v : ℝ) = L (φ.1 x v) := by
  rw [toWithMetricForm_apply, SmoothForm.coe_mapCoeff]; exact RoughForm.mapCoeff_apply L φ.1 x v

private def realHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) :
    SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l :=
  (SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
    WithMetric.contMDiff_toWithMetric).comp <|
    (SmoothForm.hodgeStar (withMetricTopOrientation hσ hn) hkl).comp <|
      toWithMetricForm hσ

private theorem realHodgeStar_apply {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) (v : Fin l → TangentSpace 𝓘(ℝ, E) x) :
    (realHodgeStar hσ hn hkl α).1 x v =
      RoughForm.hodgeStar (withMetricTopOrientation hσ hn) hkl (toWithMetricForm hσ α).1
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  simp only [realHodgeStar, toWithMetricForm, LinearMap.comp_apply, SmoothForm.coe_mpullback,
    mpullback_apply, WithMetric.mfderiv_toWithMetric_apply, SmoothForm.coe_hodgeStar]

private theorem toWithMetricForm_realHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (xg : WithMetric hσ.toContMDiffRiemannianMetric) :
    (toWithMetricForm hσ (realHodgeStar hσ hn hkl α)).1 xg =
      RoughForm.hodgeStar (withMetricTopOrientation hσ hn) hkl (toWithMetricForm hσ α).1 xg := by
  ext w; rw [toWithMetricForm_apply]; exact realHodgeStar_apply hσ hn hkl α xg.ofWithMetric w

private theorem realHodgeStar_realHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hlk : l + k = 2 * n)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realHodgeStar hσ hn hlk (realHodgeStar hσ hn hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  ext x v; let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  have hcomp : toWithMetricForm hσ (realHodgeStar hσ hn hkl α) =
      SmoothForm.hodgeStar (withMetricTopOrientation hσ hn) hkl (toWithMetricForm hσ α) := by
    ext yg w; rw [toWithMetricForm_realHodgeStar, SmoothForm.coe_hodgeStar]
  have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, E)
      (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k) ↦ η.1 xg v)
    (SmoothForm.hodgeStar_hodgeStar (withMetricTopOrientation hσ hn) hkl hlk
      (toWithMetricForm hσ α))
  rw [realHodgeStar_apply, hcomp, ← SmoothForm.coe_hodgeStar]
  exact h1.trans (congrArg ((-1 : ℝ) ^ (k * l) * ·) (toWithMetricForm_apply hσ α xg v))

/-- `ℂ`-linear extension `⋆_σ : Ω^k(M; ℂ) →ₗ[ℂ] Ω^l(M; ℂ)` (`k + l = 2 * n`) of the Riemannian
Hodge star of a smooth Hermitian `2`-form `σ`. -/
def complexHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ l where
  toFun φ := SmoothForm.mapCoeff Complex.ofRealCLM
      (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.reCLM φ)) +
    Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
      (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.imCLM φ))
  map_add' _ _ := by simp only [map_add, smul_add]; abel
  map_smul' c φ := by
    rw [mapCoeff_re_smul, mapCoeff_im_smul]; simp only [map_sub, map_add, LinearMap.map_smul]
    ext x v; apply Complex.ext <;> simp <;> ring

private theorem complexHodgeStar_apply_eq {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) : complexHodgeStar hσ hn hkl φ =
      SmoothForm.mapCoeff Complex.ofRealCLM
        (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.reCLM φ)) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
        (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.imCLM φ)) := by rfl

private theorem mapCoeff_re_complexHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.reCLM (complexHodgeStar hσ hn hkl φ) =
      realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.reCLM φ) := by
  ext x v; simp [complexHodgeStar_apply_eq]

private theorem mapCoeff_im_complexHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.imCLM (complexHodgeStar hσ hn hkl φ) =
      realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.imCLM φ) := by
  ext x v; simp [complexHodgeStar_apply_eq]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] in
private theorem neg_one_pow_mul_eq_pow {n k l : ℕ} (hkl : k + l = 2 * n) :
    (-1 : ℂ) ^ (k * l) = (-1 : ℂ) ^ k := by
  refine neg_one_pow_congr ?_
  have hev : Even (k + l) := ⟨n, by omega⟩
  rw [Nat.even_add] at hev; simp only [Nat.even_mul]; tauto

/-- Square of `HermitianManifold.complexHodgeStar`: `⋆_σ (⋆_σ φ) = (-1)^(k * l) • φ`. -/
theorem complexHodgeStar_complexHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hlk : l + k = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn hlk (complexHodgeStar hσ hn hkl φ) = (-1 : ℂ) ^ (k * l) • φ :=
  smoothForm_ext_re_im
    (by rw [mapCoeff_re_complexHodgeStar, mapCoeff_re_complexHodgeStar,
      realHodgeStar_realHodgeStar, mapCoeff_neg_one_pow_smul])
    (by rw [mapCoeff_im_complexHodgeStar, mapCoeff_im_complexHodgeStar,
      realHodgeStar_realHodgeStar, mapCoeff_neg_one_pow_smul])

/-- Simplified even-dimension parity form `⋆_σ (⋆_σ φ) = (-1)^k • φ`. -/
theorem complexHodgeStar_complexHodgeStar_eq_neg_one_pow {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hlk : l + k = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn hlk (complexHodgeStar hσ hn hkl φ) = (-1 : ℂ) ^ k • φ := by
  rw [complexHodgeStar_complexHodgeStar hσ hn hkl hlk φ, neg_one_pow_mul_eq_pow hkl]

/-- Conjugation equivariance of `HermitianManifold.complexHodgeStar`:
`⋆_σ (conj φ) = conj (⋆_σ φ)`. -/
theorem complexHodgeStar_conjForm {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn hkl (conjForm φ) = conjForm (complexHodgeStar hσ hn hkl φ) := by
  have hre (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ m) :
      SmoothForm.mapCoeff Complex.reCLM (conjForm ψ) = SmoothForm.mapCoeff Complex.reCLM ψ := by
    ext x v; simp [AlgebraicGeometry.Kollar.conjForm_apply]
  have him (m : ℕ) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ m) :
      SmoothForm.mapCoeff Complex.imCLM (conjForm ψ) = -SmoothForm.mapCoeff Complex.imCLM ψ := by
    ext x v; simp [AlgebraicGeometry.Kollar.conjForm_apply]
  exact smoothForm_ext_re_im
    (by rw [mapCoeff_re_complexHodgeStar, hre, hre, mapCoeff_re_complexHodgeStar])
    (by rw [mapCoeff_im_complexHodgeStar, him, map_neg, him, mapCoeff_im_complexHodgeStar])

private def realDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  (A.toLinearMap.alternatingDerivation α.toAlternatingMap).toContinuousAlternatingMap

private theorem realDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    realDeriv A α v = ∑ i : Fin k, α (Function.update v i (A (v i))) := by
  simp [realDeriv, LinearMap.alternatingDerivation_apply]

private theorem realDeriv_alternatingFormEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (a : ⋀[ℝ]^k V) :
    realDeriv A (alternatingFormEquiv V k a) =
      -alternatingFormEquiv V k (exteriorPower.lieMap k A.toLinearMap a) := by
  ext v; rw [realDeriv_apply, ContinuousAlternatingMap.neg_apply, alternatingFormEquiv_apply]
  simp only [alternatingFormEquiv_apply, ← inner_sum]
  have hlie : ∑ i : Fin k, exteriorPower.ιMulti ℝ k (Function.update v i (A (v i))) =
      exteriorPower.lieMap k A.toLinearMap (exteriorPower.ιMulti ℝ k v) := by
    rw [exteriorPower.lieMap_apply_ιMulti]; rfl
  rw [hlie, real_inner_comm, exteriorPower.inner_lieMap_left hA, real_inner_comm]

private theorem realDeriv_formHodgeStar {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m k l : ℕ} [Fact (finrank ℝ V = m)]
    (o : _root_.Orientation ℝ V (Fin m)) (hkl : k + l = finrank ℝ V)
    {A : V →L[ℝ] V} (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    realDeriv A (o.formHodgeStar hkl α) = o.formHodgeStar hkl (realDeriv A α) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [Orientation.formHodgeStar_alternatingFormEquiv, realDeriv_alternatingFormEquiv hA,
    realDeriv_alternatingFormEquiv hA, map_neg, Orientation.formHodgeStar_alternatingFormEquiv,
    o.hodgeStar_lieMap hkl hA]

private theorem withMetricEndoJ_skew {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (x : M) :
    let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
    let Jg : TangentSpace 𝓘(ℝ, E) xg →L[ℝ] TangentSpace 𝓘(ℝ, E) xg :=
      (ofComplexManifold E M).toEndomorphism x
    ∀ u w : TangentSpace 𝓘(ℝ, E) xg, ⟪Jg u, w⟫ = -⟪u, Jg w⟫ := by
  intro xg Jg u w; let J := ofComplexManifold E M
  let u' : TangentSpace 𝓘(ℝ, E) x := u; let w' : TangentSpace 𝓘(ℝ, E) x := w
  rw [WithMetric.inner_def, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  change hσ.toContMDiffRiemannianMetric.inner x (J x u') w' =
    -hσ.toContMDiffRiemannianMetric.inner x u' (J x w')
  rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner]
  have hinv := SmoothTwoForm.invariant_iff.mp
    (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u' w'
  have hJ2 : σ.eval₂ x u' (J x (J x w')) = -σ.eval₂ x u' w' := by
    rw [J.apply_apply, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    have hupd : Function.update ![u', w'] (1 : Fin 2) (-w') = ![u', -w'] := by
      ext i; fin_cases i <;> rfl
    have hupd0 : Function.update ![u', w'] (1 : Fin 2) w' = ![u', w'] := by
      ext i; fin_cases i <;> rfl
    have hneg := (σ.1 x).map_update_neg ![u', w'] 1 w'
    rwa [hupd, hupd0] at hneg
  linarith

private theorem realDeriv_parts_of_isOfType {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) (x : M) :
    let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
    let Jg : TangentSpace 𝓘(ℝ, E) xg →L[ℝ] TangentSpace 𝓘(ℝ, E) xg :=
      (ofComplexManifold E M).toEndomorphism x
    realDeriv Jg ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg) =
      -((p : ℝ) - q) • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg ∧
    realDeriv Jg ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg) =
      ((p : ℝ) - q) • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg := by
  intro xg Jg; have hx := (ContinuousAlternatingMap.isOfType_iff.mp (hφ.apply x)).2
  have hsum (vx : Fin k → TangentSpace 𝓘(ℝ, E) x) :
      ∑ i : Fin k, (φ.1 x (Function.update vx i ((ofComplexManifold E M).toEndomorphism x
        (vx i))) : ℂ) = (((p : ℝ) - q) * Complex.I) * (φ.1 x vx : ℂ) := by
    simpa [ContinuousLinearMap.alternatingDerivation_apply] using congrArg (· vx) hx
  refine ⟨?_, ?_⟩ <;> ext v
  · have hre := congrArg Complex.re (hsum v)
    rw [realDeriv_apply]; simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, xg,
      toWithMetricForm_mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im] at hre; exact hre.trans (by ring)
  · have him := congrArg Complex.im (hsum v)
    rw [realDeriv_apply]; simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, xg,
      toWithMetricForm_mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    simp only [Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im] at him; exact him.trans (by ring)

/-- **Bidegree law for the complex Hodge star**: `⋆_σ` maps `(p, q)`-forms to `(n - q, n - p)`-forms
whenever `p ≤ n` and `q ≤ n`. -/
theorem complexHodgeStar_isOfType {n k l p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hp : p ≤ n) (hq : q ≤ n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    (complexHodgeStar hσ hn hkl φ).IsOfType (ofComplexManifold E M) (n - q) (n - p) := by
  have hpq : p + q = k := hφ.add_eq
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨by omega, fun x ↦ ContinuousAlternatingMap.isOfType_iff.mpr ⟨by omega, ?_⟩⟩
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let Jg : TangentSpace 𝓘(ℝ, E) xg →L[ℝ] TangentSpace 𝓘(ℝ, E) xg :=
    (ofComplexManifold E M).toEndomorphism x
  let o := withMetricTopOrientation hσ hn; let _ := o.fact_finrank_tangentSpace xg
  obtain ⟨hφr, hφi⟩ := realDeriv_parts_of_isOfType hσ hφ x
  have hstar_re := congrArg (o.orientationAt xg |>.formHodgeStar
    (by rw [o.fact_finrank_tangentSpace xg |>.out]; exact hkl)) hφr
  have hstar_im := congrArg (o.orientationAt xg |>.formHodgeStar
    (by rw [o.fact_finrank_tangentSpace xg |>.out]; exact hkl)) hφi
  rw [← realDeriv_formHodgeStar _ _ (withMetricEndoJ_skew hσ x), map_smul] at hstar_re hstar_im
  have hdiff : ((n - q : ℕ) : ℂ) - ((n - p : ℕ) : ℂ) = (p : ℂ) - q := by
    rw [Nat.cast_sub hq, Nat.cast_sub hp]; ring
  rw [hdiff]; ext v; let vg : Fin l → TangentSpace 𝓘(ℝ, E) xg := v
  have hr1 := (realDeriv_apply Jg _ vg).symm.trans
    (congrArg (fun A : TangentSpace 𝓘(ℝ, E) xg [⋀^Fin l]→L[ℝ] ℝ ↦ A vg) hstar_re)
  have hi1 := (realDeriv_apply Jg _ vg).symm.trans
    (congrArg (fun A : TangentSpace 𝓘(ℝ, E) xg [⋀^Fin l]→L[ℝ] ℝ ↦ A vg) hstar_im)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← RoughForm.hodgeStar_apply o hkl, ← RoughForm.hodgeStar_apply o hkl,
    ← toWithMetricForm_realHodgeStar hσ hn hkl,
    ← toWithMetricForm_realHodgeStar hσ hn hkl] at hr1 hi1
  simp only [toWithMetricForm_apply] at hr1 hi1
  have hre_eq (w : Fin l → TangentSpace 𝓘(ℝ, E) x) :
      ((complexHodgeStar hσ hn hkl φ).1 x w : ℂ).re =
        (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.reCLM φ)).1 x w := by
    have h := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ l ↦ η.1 x w)
      (mapCoeff_re_complexHodgeStar hσ hn hkl φ)
    rwa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply] at h
  have him_eq (w : Fin l → TangentSpace 𝓘(ℝ, E) x) :
      ((complexHodgeStar hσ hn hkl φ).1 x w : ℂ).im =
        (realHodgeStar hσ hn hkl (SmoothForm.mapCoeff Complex.imCLM φ)).1 x w := by
    have h := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ l ↦ η.1 x w)
      (mapCoeff_im_complexHodgeStar hσ hn hkl φ)
    rwa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.imCLM_apply] at h
  apply Complex.ext
  · simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.re_sum, hre_eq]
    refine hr1.trans ?_; rw [← him_eq v]; simp [Complex.mul_re, Complex.mul_im]; ring
  · simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.im_sum, him_eq]
    refine hi1.trans ?_; rw [← hre_eq v]; simp [Complex.mul_re, Complex.mul_im]

/-- Conjugate Hodge star `⋆̄_σ : Ω^k(M; ℂ) →ₗ[ℝ] Ω^l(M; ℂ)` (`k + l = 2 * n`), defined as
`conjForm ∘ complexHodgeStar`. -/
def conjHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℂ l :=
  conjForm ∘ₗ (complexHodgeStar hσ hn hkl).restrictScalars ℝ

/-- Definitional formula for `HermitianManifold.conjHodgeStar`. -/
@[simp, grind =]
theorem conjHodgeStar_apply {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjHodgeStar hσ hn hkl φ = conjForm (complexHodgeStar hσ hn hkl φ) := by rfl

/-- Equivalent formula `⋆̄_σ φ = ⋆_σ (conj φ)`. -/
theorem conjHodgeStar_eq_complexHodgeStar_conjForm {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjHodgeStar hσ hn hkl φ = complexHodgeStar hσ hn hkl (conjForm φ) :=
  (complexHodgeStar_conjForm hσ hn hkl φ).symm

/-- `ℂ`-antilinearity of `HermitianManifold.conjHodgeStar`: `⋆̄_σ (c • φ) = conj c • ⋆̄_σ φ`. -/
theorem conjHodgeStar_smul {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjHodgeStar hσ hn hkl (c • φ) = conj c • conjHodgeStar hσ hn hkl φ := by
  rw [conjHodgeStar_apply, LinearMap.map_smul, AlgebraicGeometry.Kollar.conjForm_smul,
    conjHodgeStar_apply]

/-- Square of `HermitianManifold.conjHodgeStar`: `⋆̄_σ (⋆̄_σ φ) = (-1)^k • φ`. -/
theorem conjHodgeStar_conjHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hlk : l + k = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjHodgeStar hσ hn hlk (conjHodgeStar hσ hn hkl φ) = (-1 : ℂ) ^ k • φ := by
  rw [conjHodgeStar_apply, conjHodgeStar_apply, complexHodgeStar_conjForm,
    AlgebraicGeometry.Kollar.conjForm_conjForm, complexHodgeStar_complexHodgeStar_eq_neg_one_pow]

/-- **Bidegree law for the conjugate Hodge star**: `⋆̄_σ` maps `(p, q)`-forms to
`(n - p, n - q)`-forms whenever `p ≤ n` and `q ≤ n`. -/
theorem conjHodgeStar_isOfType {n k l p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n) (hp : p ≤ n) (hq : q ≤ n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    (conjHodgeStar hσ hn hkl φ).IsOfType (ofComplexManifold E M) (n - p) (n - q) :=
  conjForm_isOfType (complexHodgeStar_isOfType hσ hn hkl hp hq hφ)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] in
private theorem neg_one_pow_mul_self (m : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← mul_pow]; simp

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] in
private theorem neg_one_pow_mul_compl {n k l : ℕ} (hkl : k + l = 2 * n) :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ l = 1 := by rw [← pow_add, hkl, pow_mul]; simp

/-- Bigraded `ℂ`-linear Hodge star equivalence `⋆_σ : Ω^{p, q}(M) ≃ₗ[ℂ] Ω^{n - q, n - p}(M)`
for `p ≤ n` and `q ≤ n`. -/
def hodgeStarType {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q ≃ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) (n - q) (n - p) where
  toFun φ := ⟨complexHodgeStar hσ hn (by omega) φ.1,
    ((ofComplexManifold E M).mem_typeForms (n - q) (n - p) _).mpr <|
      complexHodgeStar_isOfType hσ hn (by omega) hp hq
        (((ofComplexManifold E M).mem_typeForms p q _).mp φ.2)⟩
  invFun ψ := ⟨(-1 : ℂ) ^ (p + q) • complexHodgeStar hσ hn (by omega) ψ.1,
    Submodule.smul_mem _ _ <| ((ofComplexManifold E M).mem_typeForms p q _).mpr <| by
      have h := complexHodgeStar_isOfType hσ hn (by omega : ((n - q) + (n - p)) + (p + q) = 2 * n)
        (Nat.sub_le n q) (Nat.sub_le n p)
        (((ofComplexManifold E M).mem_typeForms (n - q) (n - p) _).mp ψ.2)
      rwa [Nat.sub_sub_self hp, Nat.sub_sub_self hq] at h⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv φ := Subtype.ext <| by
    dsimp only; rw [complexHodgeStar_complexHodgeStar_eq_neg_one_pow, smul_smul,
      neg_one_pow_mul_self, one_smul]
  right_inv ψ := Subtype.ext <| by
    dsimp only; rw [map_smul, complexHodgeStar_complexHodgeStar_eq_neg_one_pow, smul_smul,
      neg_one_pow_mul_compl (by omega : (p + q) + ((n - q) + (n - p)) = 2 * n), one_smul]

/-- Underlying smooth form of `HermitianManifold.hodgeStarType`. -/
@[simp, grind =]
theorem coe_hodgeStarType {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (hodgeStarType hσ hn hp hq φ).1 = complexHodgeStar hσ hn (by omega) φ.1 := by rfl

/-- Inverse of `HermitianManifold.hodgeStarType`. -/
theorem coe_hodgeStarType_symm {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) (n - q) (n - p)) :
    ((hodgeStarType hσ hn hp hq).symm ψ).1 =
      (-1 : ℂ) ^ (p + q) • complexHodgeStar hσ hn (by omega) ψ.1 := by rfl

/-- Bigraded `ℝ`-linear (`ℂ`-antilinear) conjugate Hodge star equivalence
`⋆̄_σ : Ω^{p, q}(M) ≃ₗ[ℝ] Ω^{n - p, n - q}(M)` for `p ≤ n` and `q ≤ n`. -/
def conjHodgeStarType {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q ≃ₗ[ℝ]
      (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q) where
  toFun φ := ⟨conjHodgeStar hσ hn (by omega) φ.1,
    ((ofComplexManifold E M).mem_typeForms (n - p) (n - q) _).mpr <|
      conjHodgeStar_isOfType hσ hn (by omega) hp hq
        (((ofComplexManifold E M).mem_typeForms p q _).mp φ.2)⟩
  invFun ψ := ⟨((-1 : ℂ) ^ (p + q)) • conjHodgeStar hσ hn (by omega) ψ.1,
    Submodule.smul_mem _ _ <| ((ofComplexManifold E M).mem_typeForms p q _).mpr <| by
      have h := conjHodgeStar_isOfType hσ hn (by omega : ((n - p) + (n - q)) + (p + q) = 2 * n)
        (Nat.sub_le n p) (Nat.sub_le n q)
        (((ofComplexManifold E M).mem_typeForms (n - p) (n - q) _).mp ψ.2)
      rwa [Nat.sub_sub_self hp, Nat.sub_sub_self hq] at h⟩
  map_add' _ _ := Subtype.ext (by simp [map_add])
  map_smul' r _ := Subtype.ext (by
    change conjHodgeStar hσ hn _ (r • _) = r • conjHodgeStar hσ hn _ _; rw [LinearMap.map_smul])
  left_inv φ := Subtype.ext <| by
    dsimp only; rw [conjHodgeStar_conjHodgeStar, smul_smul, neg_one_pow_mul_self, one_smul]
  right_inv ψ := Subtype.ext <| by
    dsimp only; rw [conjHodgeStar_smul, conjHodgeStar_conjHodgeStar, smul_smul]
    have hconj : conj ((-1 : ℂ) ^ (p + q)) = (-1 : ℂ) ^ (p + q) := by simp
    rw [hconj, neg_one_pow_mul_compl (by omega : (p + q) + ((n - p) + (n - q)) = 2 * n), one_smul]

/-- Underlying smooth form of `HermitianManifold.conjHodgeStarType`. -/
@[simp, grind =]
theorem coe_conjHodgeStarType {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (conjHodgeStarType hσ hn hp hq φ).1 = conjHodgeStar hσ hn (by omega) φ.1 := by rfl

/-- Inverse of `HermitianManifold.conjHodgeStarType`. -/
theorem coe_conjHodgeStarType_symm {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)) :
    ((conjHodgeStarType hσ hn hp hq).symm ψ).1 =
      (-1 : ℂ) ^ (p + q) • conjHodgeStar hσ hn (by omega) ψ.1 := by rfl

/-- `ℂ`-antilinearity of `HermitianManifold.conjHodgeStarType`: `⋆̄_σ (c • φ) = conj c • ⋆̄_σ φ`. -/
theorem conjHodgeStarType_smul {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) (c : ℂ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjHodgeStarType hσ hn hp hq (c • φ) = conj c • conjHodgeStarType hσ hn hp hq φ :=
  Subtype.ext (conjHodgeStar_smul hσ hn _ c φ.1)

/-- Involutivity of `HermitianManifold.conjHodgeStarType`: `⋆̄_σ (⋆̄_σ φ) = (-1)^(p + q) • φ`. -/
theorem conjHodgeStarType_conjHodgeStarType {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    typeFormsCast (Nat.sub_sub_self hp) (Nat.sub_sub_self hq)
      (conjHodgeStarType hσ hn (Nat.sub_le n p) (Nat.sub_le n q)
        (conjHodgeStarType hσ hn hp hq φ)) = (-1 : ℂ) ^ (p + q) • φ := by
  apply Subtype.ext; rw [coe_typeFormsCast, coe_conjHodgeStarType, coe_conjHodgeStarType]
  have hcast : ∀ {l₁ l₂ : ℕ} (hl : l₁ = l₂) (hkl₁ : ((n - p) + (n - q)) + l₁ = 2 * n)
      (hkl₂ : ((n - p) + (n - q)) + l₂ = 2 * n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ ((n - p) + (n - q))),
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hl (conjHodgeStar hσ hn hkl₁ ψ) =
        conjHodgeStar hσ hn hkl₂ ψ := by rintro l₁ _ rfl _ _ ψ; rfl
  rw [hcast (by omega) _ (by omega : ((n - p) + (n - q)) + (p + q) = 2 * n),
    conjHodgeStar_conjHodgeStar]; rfl

/-! ### 2. Pointwise Hermitian Pairing and Global `L²` Inner Product -/

private def hermFormInnerAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (u₁ v₁ u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ) : ℂ :=
  ⟨alternatingFormInner V k u₁ u₂ + alternatingFormInner V k v₁ v₂,
    alternatingFormInner V k u₁ v₂ - alternatingFormInner V k v₁ u₂⟩

/-- Pointwise Hermitian inner product `⟨α, β⟩_x` of smooth `ℂ`-valued `k`-forms induced by a
smooth Hermitian `2`-form `σ` (conjugate-linear in `α`, `ℂ`-linear in `β`). -/
def pointwiseFormInner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) : ℂ :=
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  hermFormInnerAt
    ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM α)).1 xg)
    ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM α)).1 xg)
    ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM β)).1 xg)
    ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM β)).1 xg)

/-- Definitional formula for `HermitianManifold.pointwiseFormInner`. -/
theorem pointwiseFormInner_def {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ α β x =
      let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
      let pull := SmoothForm.mpullback
        (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
        WithMetric.contMDiff_ofWithMetric
      let u₁ := (pull (SmoothForm.mapCoeff Complex.reCLM α)).1 xg
      let v₁ := (pull (SmoothForm.mapCoeff Complex.imCLM α)).1 xg
      let u₂ := (pull (SmoothForm.mapCoeff Complex.reCLM β)).1 xg
      let v₂ := (pull (SmoothForm.mapCoeff Complex.imCLM β)).1 xg
      ⟨alternatingFormInner (TangentSpace 𝓘(ℝ, E) xg) k u₁ u₂ +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) xg) k v₁ v₂,
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) xg) k u₁ v₂ -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) xg) k v₁ u₂⟩ := by rfl

/-- Conjugate symmetry of `HermitianManifold.pointwiseFormInner`. -/
theorem pointwiseFormInner_conj_symm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    conj (pointwiseFormInner hσ β α x) = pointwiseFormInner hσ α β x := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let u₁ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM α)).1 xg
  let v₁ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM α)).1 xg
  let u₂ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM β)).1 xg
  let v₂ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM β)).1 xg
  change conj (hermFormInnerAt u₂ v₂ u₁ v₁) = hermFormInnerAt u₁ v₁ u₂ v₂
  apply Complex.ext
  · simp only [hermFormInnerAt, Complex.conj_re]
    rw [alternatingFormInner_comm u₂ u₁, alternatingFormInner_comm v₂ v₁]
  · simp only [hermFormInnerAt, Complex.conj_im]
    rw [alternatingFormInner_comm u₂ v₁, alternatingFormInner_comm v₂ u₁]; ring

/-- Additivity of `HermitianManifold.pointwiseFormInner` in the first slot. -/
theorem pointwiseFormInner_add_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α₁ α₂ β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ (α₁ + α₂) β x =
      pointwiseFormInner hσ α₁ β x + pointwiseFormInner hσ α₂ β x := by
  apply Complex.ext <;>
    simp only [pointwiseFormInner, hermFormInnerAt, map_add, Submodule.coe_add, Pi.add_apply,
      LinearMap.add_apply, Complex.add_re, Complex.add_im] <;> ring

/-- Conjugate-linearity of `HermitianManifold.pointwiseFormInner` in the first slot. -/
theorem pointwiseFormInner_smul_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ (c • α) β x = conj c * pointwiseFormInner hσ α β x := by
  apply Complex.ext <;>
    simp only [pointwiseFormInner, hermFormInnerAt, mapCoeff_re_smul, mapCoeff_im_smul,
      map_sub, map_add, LinearMap.map_smul, Submodule.coe_sub, Submodule.coe_add,
      SmoothForm.smul_toRoughForm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- Additivity of `HermitianManifold.pointwiseFormInner` in the second slot. -/
theorem pointwiseFormInner_add_right {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (α β₁ β₂ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ α (β₁ + β₂) x =
      pointwiseFormInner hσ α β₁ x + pointwiseFormInner hσ α β₂ x := by
  rw [← pointwiseFormInner_conj_symm hσ α (β₁ + β₂), pointwiseFormInner_add_left, map_add,
    pointwiseFormInner_conj_symm, pointwiseFormInner_conj_symm]

/-- `ℂ`-linearity of `HermitianManifold.pointwiseFormInner` in the second slot. -/
theorem pointwiseFormInner_smul_right {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ α (c • β) x = c * pointwiseFormInner hσ α β x := by
  rw [← pointwiseFormInner_conj_symm hσ α (c • β), pointwiseFormInner_smul_left, map_mul,
    Complex.conj_conj, pointwiseFormInner_conj_symm]

/-- Nonnegativity of `(pointwiseFormInner hσ φ φ x).re`. -/
theorem re_pointwiseFormInner_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) : 0 ≤ (pointwiseFormInner hσ φ φ x).re :=
  add_nonneg (alternatingFormInner_self_nonneg _) (alternatingFormInner_self_nonneg _)

/-- Vanishing of `(pointwiseFormInner hσ φ φ x).im`. -/
@[simp, grind =]
theorem im_pointwiseFormInner_self {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) : (pointwiseFormInner hσ φ φ x).im = 0 :=
  Complex.conj_eq_iff_im.mp (pointwiseFormInner_conj_symm hσ φ φ x)

/-- Pointwise positive definiteness of `HermitianManifold.pointwiseFormInner`. -/
@[simp, grind =]
theorem pointwiseFormInner_self_eq_zero_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    pointwiseFormInner hσ φ φ x = 0 ↔ φ.1 x = 0 := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre0 : (pointwiseFormInner hσ φ φ x).re = 0 := by rw [h, Complex.zero_re]
    have h0 := (add_eq_zero_iff_of_nonneg (alternatingFormInner_self_nonneg _)
      (alternatingFormInner_self_nonneg _)).mp hre0
    ext v; let vg : Fin k → TangentSpace 𝓘(ℝ, E) xg := v
    have hre_v : ((φ.1 x v : ℂ)).re = 0 := by
      have h' := congrArg (fun A : TangentSpace 𝓘(ℝ, E) xg [⋀^Fin k]→L[ℝ] ℝ ↦ A vg)
        (alternatingFormInner_self_eq_zero.mp h0.1)
      exact (toWithMetricForm_mapCoeff_apply hσ Complex.reCLM φ x vg).symm.trans h'
    have him_v : ((φ.1 x v : ℂ)).im = 0 := by
      have h' := congrArg (fun A : TangentSpace 𝓘(ℝ, E) xg [⋀^Fin k]→L[ℝ] ℝ ↦ A vg)
        (alternatingFormInner_self_eq_zero.mp h0.2)
      exact (toWithMetricForm_mapCoeff_apply hσ Complex.imCLM φ x vg).symm.trans h'
    exact Complex.ext hre_v him_v
  · have h1 (L : ℂ →L[ℝ] ℝ) : (toWithMetricForm hσ (SmoothForm.mapCoeff L φ)).1 xg = 0 := by
      ext vg
      change ((toWithMetricForm hσ (SmoothForm.mapCoeff L φ)).1 xg vg : ℝ) = 0
      rw [toWithMetricForm_mapCoeff_apply, h]; exact map_zero L
    change hermFormInnerAt
      ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg)
      ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg)
      ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg)
      ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg) = 0
    rw [h1, h1]; apply Complex.ext <;> simp [hermFormInnerAt]

private theorem wedge_real_realHodgeStar {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) (v : Fin (k + l) → TangentSpace 𝓘(ℝ, E) x) :
    ((SmoothForm.wedge α (realHodgeStar hσ hn hkl β)).1 x v : ℝ) =
      alternatingFormInner (TangentSpace 𝓘(ℝ, E)
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) k
          ((toWithMetricForm hσ α).1
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x))
          ((toWithMetricForm hσ β).1
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) *
        (hermitianVolumeForm hσ hn).1 x (v ∘ finCongr hkl.symm) := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let vg : Fin (k + l) → TangentSpace 𝓘(ℝ, E) xg := v
  have h1 : ((SmoothForm.wedge α (realHodgeStar hσ hn hkl β)).1 x v : ℝ) =
      RoughForm.wedge (toWithMetricForm hσ α).1
        (toWithMetricForm hσ (realHodgeStar hσ hn hkl β)).1 xg vg := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_apply, RoughForm.wedge_apply]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    congr 1; simp only [toWithMetricForm_apply]; rfl
  rw [h1, RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    toWithMetricForm_realHodgeStar hσ hn hkl β xg, hermitianVolumeForm_apply]
  exact RoughForm.wedge_hodgeStar_apply (withMetricTopOrientation hσ hn) hkl
    (toWithMetricForm hσ α).1 (toWithMetricForm hσ β).1 xg vg

/-- **Pointwise wedge identity (`⋆_σ`)**: `conj(α) ∧ ⋆_σ β = ⟨α, β⟩_σ · vol_σ`. -/
theorem wedgeWith_conjForm_complexHodgeStar_apply {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) (v : Fin (k + l) → TangentSpace 𝓘(ℝ, E) x) :
    ((SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (conjForm α) (complexHodgeStar hσ hn hkl β)).1 x v : ℂ) =
      pointwiseFormInner hσ α β x * (hermitianVolumeForm hσ hn).1 x (v ∘ finCongr hkl.symm) := by
  let u₁ := SmoothForm.mapCoeff Complex.reCLM α; let v₁ := SmoothForm.mapCoeff Complex.imCLM α
  have hdecomp : conjForm α = SmoothForm.mapCoeff Complex.ofRealCLM u₁ +
      -(Complex.I • (SmoothForm.mapCoeff Complex.ofRealCLM v₁ : SmoothForm 𝓘(ℝ, E) M ℂ k)) := by
    ext y w; apply Complex.ext <;> simp [u₁, v₁, AlgebraicGeometry.Kollar.conjForm_apply]
  have hofReal_wedge (η₁ : SmoothForm 𝓘(ℝ, E) M ℝ k) (η₂ : SmoothForm 𝓘(ℝ, E) M ℝ l) :
      ((SmoothForm.wedgeWith mulℂ (SmoothForm.mapCoeff Complex.ofRealCLM η₁)
          (SmoothForm.mapCoeff Complex.ofRealCLM η₂)).1 x v : ℂ) =
        (((SmoothForm.wedge η₁ η₂).1 x v : ℝ) : ℂ) := by
    have h1 : SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge η₁ η₂) =
        SmoothForm.wedgeWith mulℂ (SmoothForm.mapCoeff Complex.ofRealCLM η₁)
          (SmoothForm.mapCoeff Complex.ofRealCLM η₂) := by
      rw [SmoothForm.wedge_def]
      exact SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) mulℂ
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM (fun a b ↦ by simp) η₁ η₂
    rw [← h1, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  rw [hdecomp, complexHodgeStar_apply_eq]; change ((SmoothForm.wedgeWith mulℂ _ _).1 x v : ℂ) = _
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left (μ := ContinuousLinearMap.mul ℂ ℂ),
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right (μ := ContinuousLinearMap.mul ℂ ℂ),
    Submodule.coe_add, Submodule.coe_neg, SmoothForm.smul_toRoughForm, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hofReal_wedge, wedge_real_realHodgeStar]
  apply Complex.ext <;> simp [pointwiseFormInner, hermFormInnerAt, u₁, v₁] <;> ring

/-- **Pointwise wedge identity (`⋆̄_σ`)**: `α ∧ ⋆̄_σ β = ⟨β, α⟩_σ · vol_σ`. -/
theorem wedgeWith_conjHodgeStar_apply {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) (v : Fin (k + l) → TangentSpace 𝓘(ℝ, E) x) :
    ((SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        α (conjHodgeStar hσ hn hkl β)).1 x v : ℂ) =
      pointwiseFormInner hσ β α x * (hermitianVolumeForm hσ hn).1 x (v ∘ finCongr hkl.symm) := by
  have heq : SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α
      (conjHodgeStar hσ hn hkl β) =
      conjForm (SmoothForm.wedgeWith mulℂ (conjForm α) (complexHodgeStar hσ hn hkl β)) := by
    change SmoothForm.wedgeWith AlgebraicGeometry.Kollar.mulℂ α (conjHodgeStar hσ hn hkl β) =
      conjForm (SmoothForm.wedgeWith AlgebraicGeometry.Kollar.mulℂ (conjForm α)
        (complexHodgeStar hσ hn hkl β))
    rw [AlgebraicGeometry.Kollar.conjForm_wedgeC, AlgebraicGeometry.Kollar.conjForm_conjForm,
      conjHodgeStar_apply]
  rw [heq, AlgebraicGeometry.Kollar.conjForm_apply, wedgeWith_conjForm_complexHodgeStar_apply,
    map_mul, Complex.conj_ofReal, pointwiseFormInner_conj_symm]

/-- Global `L²` Hermitian inner product `⟨α, β⟩_{L²} = ∫_M β ∧ ⋆̄_σ α` on `Ω^{p, q}(M)`
(conjugate-linear in `α`, `ℂ`-linear in `β`, extended by `0` when `n < p` or `n < q`). -/
def hermitianL2Inner [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) : ℂ :=
  if h : p ≤ n ∧ q ≤ n then typeWedgeIntegral hn h.1 h.2 β (conjHodgeStarType hσ hn h.1 h.2 α)
  else 0

/-- Definitional formula for `HermitianManifold.hermitianL2Inner`. -/
theorem hermitianL2Inner_def [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn α β =
      if h : p ≤ n ∧ q ≤ n then typeWedgeIntegral hn h.1 h.2 β (conjHodgeStarType hσ hn h.1 h.2 α)
      else 0 := by rfl

/-- When `p ≤ n` and `q ≤ n`, `hermitianL2Inner hσ hn α β` equals
`typeWedgeIntegral hn hp hq β (conjHodgeStarType hσ hn hp hq α)`. -/
theorem hermitianL2Inner_of_le [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn α β =
      typeWedgeIntegral hn hp hq β (conjHodgeStarType hσ hn hp hq α) := by
  rw [hermitianL2Inner_def]; split_ifs with h; · rfl
  · exact absurd ⟨hp, hq⟩ h

/-- Explicit integral formula `⟨α, β⟩_{L²} = ∫_M β ∧ ⋆̄_σ α` via `integralComplexTopForm`. -/
theorem hermitianL2Inner_eq_integralComplexTopForm [CompactSpace M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn α β = integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
        (by omega : (p + q) + ((n - p) + (n - q)) = 2 * n)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          β.1 (conjHodgeStarType hσ hn hp hq α).1)) := by
  rw [hermitianL2Inner_of_le hσ hn hp hq, typeWedgeIntegral_apply]

/-- Vanishing of `HermitianManifold.hermitianL2Inner` when `0` is in the first slot. -/
@[simp, grind =]
theorem hermitianL2Inner_zero_left [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) p q) : hermitianL2Inner hσ hn 0 β = 0 := by
  rw [hermitianL2Inner_def]; split_ifs with h; · rw [LinearEquiv.map_zero, map_zero]
  · rfl

/-- Vanishing of `HermitianManifold.hermitianL2Inner` when `0` is in the second slot. -/
@[simp, grind =]
theorem hermitianL2Inner_zero_right [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q) : hermitianL2Inner hσ hn α 0 = 0 := by
  rw [hermitianL2Inner_def]; split_ifs with h; · rw [map_zero, LinearMap.zero_apply]
  · rfl

/-- Additivity of `HermitianManifold.hermitianL2Inner` in the first slot. -/
theorem hermitianL2Inner_add_left [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α₁ α₂ β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn (α₁ + α₂) β =
      hermitianL2Inner hσ hn α₁ β + hermitianL2Inner hσ hn α₂ β := by
  rw [hermitianL2Inner_def, hermitianL2Inner_def, hermitianL2Inner_def]
  split_ifs with h; · rw [LinearEquiv.map_add, map_add]
  · rw [add_zero]

/-- Conjugate-linearity of `HermitianManifold.hermitianL2Inner` in the first slot. -/
theorem hermitianL2Inner_smul_left [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (c : ℂ)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn (c • α) β = conj c * hermitianL2Inner hσ hn α β := by
  rw [hermitianL2Inner_def, hermitianL2Inner_def]; split_ifs with h
  · rw [conjHodgeStarType_smul, LinearMap.map_smul, smul_eq_mul]
  · rw [mul_zero]

/-- Additivity of `HermitianManifold.hermitianL2Inner` in the second slot. -/
theorem hermitianL2Inner_add_right [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α β₁ β₂ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn α (β₁ + β₂) =
      hermitianL2Inner hσ hn α β₁ + hermitianL2Inner hσ hn α β₂ := by
  rw [hermitianL2Inner_def, hermitianL2Inner_def, hermitianL2Inner_def]
  split_ifs with h; · rw [map_add, LinearMap.add_apply]
  · rw [add_zero]

/-- `ℂ`-linearity of `HermitianManifold.hermitianL2Inner` in the second slot. -/
theorem hermitianL2Inner_smul_right [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (c : ℂ)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn α (c • β) = c * hermitianL2Inner hσ hn α β := by
  rw [hermitianL2Inner_def, hermitianL2Inner_def]; split_ifs with h
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · rw [mul_zero]

private theorem cast_wedge_conjHodgeStar_apply {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) (x : M)
    (v : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) :
    ((LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
        (by omega : (p + q) + ((n - p) + (n - q)) = 2 * n)
        (SmoothForm.wedgeWith mulℂ β.1 (conjHodgeStarType hσ hn hp hq α).1)).1 x v : ℂ) =
      pointwiseFormInner hσ α.1 β.1 x * (hermitianVolumeForm hσ hn).1 x v := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a)
      (w : Fin b → TangentSpace 𝓘(ℝ, E) x),
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab η).1 x w =
        η.1 x (w ∘ finCongr hab) := by intro a b hab η w; subst hab; rfl
  rw [hcast, coe_conjHodgeStarType, wedgeWith_conjHodgeStar_apply]
  exact congrArg (pointwiseFormInner hσ α.1 β.1 x * ·)
    (congrArg Complex.ofReal (congrArg ((hermitianVolumeForm hσ hn).1 x) (funext fun _ ↦ rfl)))

/-- Conjugate symmetry of `HermitianManifold.hermitianL2Inner`. -/
theorem conj_hermitianL2Inner [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conj (hermitianL2Inner hσ hn β α) = hermitianL2Inner hσ hn α β := by
  by_cases h : p ≤ n ∧ q ≤ n
  · rw [hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2,
      hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2, ← integralComplexTopForm_conj]
    congr 1; ext x v; change ((AlgebraicGeometry.Kollar.conjForm _).1 x v : ℂ) = _
    rw [AlgebraicGeometry.Kollar.conjForm_apply, cast_wedge_conjHodgeStar_apply,
      cast_wedge_conjHodgeStar_apply, map_mul, Complex.conj_ofReal, pointwiseFormInner_conj_symm]
  · rw [hermitianL2Inner_def, hermitianL2Inner_def]; split_ifs; simp

/-- Imaginary part of `hermitianL2Inner hσ hn φ φ` vanishes. -/
@[simp, grind =]
theorem im_hermitianL2Inner_self [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) : (hermitianL2Inner hσ hn φ φ).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_hermitianL2Inner hσ hn φ φ)

private def selfNormTopForm {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
  SmoothForm.mapCoeff Complex.reCLM (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
    (by omega : (p + q) + ((n - p) + (n - q)) = 2 * n)
    (SmoothForm.wedgeWith mulℂ φ.1 (conjHodgeStarType hσ hn hp hq φ).1))

private theorem selfNormTopForm_apply {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) (x : M)
    (v : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) :
    (selfNormTopForm hσ hn hp hq φ).1 x v =
      (pointwiseFormInner hσ φ.1 φ.1 x).re * (hermitianVolumeForm hσ hn).1 x v := by
  simp only [selfNormTopForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.reCLM_apply, cast_wedge_conjHodgeStar_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private theorem integralTopForm_zero_dim_eq_sum [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = 0)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    ∃ (_ : Fintype M), integralTopForm (complexTopOrientation E M hn)
      (selfNormTopForm hσ hn (Nat.zero_le 0) (Nat.zero_le 0) φ).1 =
        ∑ y : M, (pointwiseFormInner hσ φ.1 φ.1 y).re := by
  classical
  have hmE : finrank ℝ E = 0 := by rw [finrank_real_of_complex, hn]
  have hsubE : Subsingleton E := Module.finrank_zero_iff.1 hmE
  have hsrc_eq (x : M) : (extChartAt 𝓘(ℝ, E) x).source = {x} := Set.ext fun y ↦
    ⟨fun hy ↦ (extChartAt 𝓘(ℝ, E) x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _),
      fun h ↦ h.symm ▸ mem_extChartAt_source x⟩
  have hdiscM : DiscreteTopology M :=
    discreteTopology_iff_isOpen_singleton.2 fun x ↦ hsrc_eq x ▸ isOpen_extChartAt_source x
  have hfinM : Finite M := Set.finite_univ_iff.1 isCompact_univ.finite_of_discrete
  let _ : Fintype M := Fintype.ofFinite M; refine ⟨inferInstance, ?_⟩
  let o := complexTopOrientation E M hn
  let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  let η := selfNormTopForm hσ hn (Nat.zero_le 0) (Nat.zero_le 0) φ
  let g : M → ℝ := fun x ↦ η.1 x 0
  let f : M → RoughForm 𝓘(ℝ, E) M ℝ 0 := fun y ↦
    RoughForm.ofFunction 𝓘(ℝ, E) (fun z ↦ if z = y then g y else 0)
  have hdecomp : (η.1 : RoughForm 𝓘(ℝ, E) M ℝ 0) = ∑ y : M, f y := by
    funext x; ext v; rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
      Finset.sum_eq_single x (fun y _ hyx ↦ by simp [f, RoughForm.ofFunction_apply, Ne.symm hyx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
    have hv0 : v = 0 := funext fun i ↦ Fin.elim0 i
    rw [hv0, RoughForm.ofFunction_apply]; simp [g]
  let b0 : Module.Basis (Fin 0) ℝ E := Module.finBasisOfFinrankEq ℝ E hmE
  have htsupp (y : M) : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ {y} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_discrete _)
    by_contra hzy; have hne : z ≠ y := by simpa only [Set.mem_singleton_iff] using hzy
    refine hz ?_; ext v; simp [f, RoughForm.ofFunction_apply, hne]; rfl
  have hf_int (y : M) (_ : y ∈ (Finset.univ : Finset M)) : IntegrableTopForm (f y) :=
    (isSmoothForm_zeroDim (n := ∞) (f y)).integrableTopForm
      (isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) (htsupp y)) b0
  change integralTopForm o (η.1 : RoughForm 𝓘(ℝ, E) M ℝ 0) = _
  rw [hdecomp, integralTopForm_sum o f Finset.univ hf_int]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  obtain ⟨l_lift, hl_lift⟩ := o.exists_lift
  have hsrc : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ (extChartAt 𝓘(ℝ, E) y).source :=
    (htsupp y).trans (Set.singleton_subset_iff.mpr (mem_extChartAt_source y))
  rw [← hl_lift, integralTopForm_eq_chartIntegral l_lift (f y) (hf_int y (Finset.mem_univ y)) y
    hsrc, l_lift.chartIntegral_eq_integral (f y) b0 y]
  have ht (z : E) : z ∈ (extChartAt 𝓘(ℝ, E) y).target := by
    have h := mem_extChartAt_target (I := 𝓘(ℝ, E)) y
    rwa [Subsingleton.elim (extChartAt 𝓘(ℝ, E) y y) z] at h
  have hx_eq (z : E) : (extChartAt 𝓘(ℝ, E) y).symm z = y := by
    have hmap := (extChartAt 𝓘(ℝ, E) y).map_target (ht z)
    rwa [hsrc_eq y, Set.mem_singleton_iff] at hmap
  have hcoef (z : E) : (f y).signedInChartAt b0 y (fun w ↦ l_lift.signAt y w) z =
      (l_lift.signAt y y : ℝ) * g y := by
    rw [RoughForm.signedInChartAt_apply]; split_ifs with hz
    · rw [RoughForm.inChartAt_ofFunction]
      simp only [hx_eq z, ↓reduceIte, ContinuousAlternatingMap.constOfIsEmpty_apply]
    · exact (hz (ht z)).elim
  simp_rw [hcoef]
  have hp0 : _root_.parallelepiped b0 = Set.univ := Set.Nonempty.eq_univ
    ⟨0, (_root_.mem_parallelepiped_iff _ _).2 ⟨0, by simp, Subsingleton.elim _ _⟩⟩
  have hvol_univ : MeasureTheory.Measure.real (Module.Basis.addHaar b0) Set.univ = 1 := by
    rw [MeasureTheory.Measure.real, ← hp0, Module.Basis.addHaar_self, ENNReal.toReal_one]
  rw [MeasureTheory.integral_const, hvol_univ, one_smul]
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  let ow := withMetricTopOrientation hσ hn; let _ := ow.fact_finrank_tangentSpace yg
  let cg0 : Module.Basis (Fin 0) ℝ (TangentSpace 𝓘(ℝ, E) yg) := b0
  have hor_eq : ow.orientationAt yg = l_lift.orientationAt y := by
    rw [orientationAt_withMetricTopOrientation, WithMetric.ofWithMetric_toWithMetric]
    change o.orientationAt y = _; rw [← hl_lift, Manifold.Orientation.orientationAt_mk]
  have hgy : g y = (pointwiseFormInner hσ φ.1 φ.1 y).re * (ow.orientationAt yg).volumeForm cg0 := by
    dsimp only [g, η]; rw [selfNormTopForm_apply, hermitianVolumeForm_apply]
    have hvol := riemannianVolumeForm_apply ow yg cg0
    have hcg0 : ((0 : Fin 0 → TangentSpace 𝓘(ℝ, E) y) : Fin 0 → TangentSpace 𝓘(ℝ, E) yg) = cg0 :=
      funext fun i ↦ Fin.elim0 i
    change (pointwiseFormInner hσ φ.1 φ.1 y).re *
      riemannianVolumeForm ow yg ((0 : Fin 0 → TangentSpace 𝓘(ℝ, E) y) :
        Fin 0 → TangentSpace 𝓘(ℝ, E) yg) = _; rw [hcg0, hvol]
  have hsb' : (Orientation.signBasis (ow.orientationAt yg) cg0 : ℝ) =
      (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) * (l_lift.signAt y y : ℝ) := by
    rw [hor_eq]; change (Orientation.signBasis (l_lift.orientationAt y) b0 : ℝ) = _
    rw [l_lift.signBasis_orientationAt b0 y, Units.val_mul, Int.cast_mul]
  let oyg : _root_.Orientation ℝ (TangentSpace 𝓘(ℝ, E) yg) (Fin 0) := ow.orientationAt yg
  have hpos_one : (Orientation.signBasis oyg cg0 : ℝ) * oyg.volumeForm cg0 = 1 := by
    rcases oyg.eq_or_eq_neg_of_isEmpty with ho | ho
    · have hob : cg0.orientation = oyg := by rw [cg0.orientation_isEmpty, ho]
      rw [← hob, _root_.Orientation.signBasis_orientation, hob, ho,
        Orientation.volumeForm_zero_pos]; simp
    · rw [ho, Orientation.signBasis_neg, Orientation.volumeForm_zero_neg,
        ← cg0.orientation_isEmpty, _root_.Orientation.signBasis_orientation]; simp
  calc (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) * ((l_lift.signAt y y : ℝ) * g y)
      = (pointwiseFormInner hσ φ.1 φ.1 y).re *
          ((Orientation.signBasis oyg cg0 : ℝ) * oyg.volumeForm cg0) := by
            dsimp only [oyg]; rw [hgy, hsb']; ring
    _ = (pointwiseFormInner hσ φ.1 φ.1 y).re := by rw [hpos_one, mul_one]

private theorem hermitianVolumeForm_apply_pos {n : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (x : M) (c : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hc : c.orientation = (complexTopOrientation E M hn).orientationAt x) :
    0 < (hermitianVolumeForm hσ hn).1 x c := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let ow := withMetricTopOrientation hσ hn; let _ := ow.fact_finrank_tangentSpace xg
  let cg : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) xg) := c
  have hcg : cg.orientation = ow.orientationAt xg := by
    rw [orientationAt_withMetricTopOrientation, WithMetric.ofWithMetric_toWithMetric]; exact hc
  rw [hermitianVolumeForm_apply]; change 0 < riemannianVolumeForm ow xg cg
  rw [riemannianVolumeForm_apply]; exact Orientation.volumeForm_apply_pos_iff.2 hcg

/-- Nonnegativity of `(hermitianL2Inner hσ hn φ φ).re` on compact Hermitian manifolds. -/
theorem re_hermitianL2Inner_self_nonneg [CompactSpace M] {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) : 0 ≤ (hermitianL2Inner hσ hn φ φ).re := by
  by_cases h : p ≤ n ∧ q ≤ n
  · rw [hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2, re_integralComplexTopForm]
    change 0 ≤ integralTopForm (complexTopOrientation E M hn) (selfNormTopForm hσ hn h.1 h.2 φ).1
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
      obtain ⟨_, hsum⟩ := integralTopForm_zero_dim_eq_sum hσ hn φ
      rw [hsum]; exact Finset.sum_nonneg fun y _ ↦ re_pointwiseFormInner_self_nonneg hσ φ.1 y
    · have : NeZero n := ⟨hn0⟩
      refine integralTopForm_nonneg (complexTopOrientation E M hn) fun x c hc ↦ ?_
      rw [selfNormTopForm_apply]; exact mul_nonneg (re_pointwiseFormInner_self_nonneg hσ φ.1 x)
        (hermitianVolumeForm_apply_pos hσ hn x c hc).le
  · rw [hermitianL2Inner_def]; split_ifs; simp

/-- **Positive definiteness of `HermitianManifold.hermitianL2Inner`**: on a compact Hermitian
complex manifold, `⟨φ, φ⟩_{L²} = 0` if and only if `φ = 0` (for all `n, p, q : ℕ`). -/
@[simp, grind =]
theorem hermitianL2Inner_self_eq_zero_iff [CompactSpace M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hermitianL2Inner hσ hn φ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, hermitianL2Inner_zero_left]⟩
  by_cases h : p ≤ n ∧ q ≤ n
  · have hre0 : (hermitianL2Inner hσ hn φ φ).re = 0 := congrArg Complex.re h0
    rw [hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2, re_integralComplexTopForm] at hre0
    change integralTopForm (complexTopOrientation E M hn) (selfNormTopForm hσ hn h.1 h.2 φ).1 = 0
      at hre0
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
      obtain ⟨_, hsum⟩ := integralTopForm_zero_dim_eq_sum hσ hn φ
      rw [hsum, Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ ↦ re_pointwiseFormInner_self_nonneg hσ φ.1 y)] at hre0
      refine Subtype.ext (Subtype.ext (funext fun y ↦ ?_))
      exact (pointwiseFormInner_self_eq_zero_iff hσ φ.1 y).mp
        (Complex.ext (hre0 y (Finset.mem_univ y)) (im_pointwiseFormInner_self hσ φ.1 y))
    · have : NeZero n := ⟨hn0⟩
      by_contra hne
      obtain ⟨x₀, hx₀⟩ : ∃ x, φ.1.1 x ≠ 0 := by
        by_contra! h'; exact hne (Subtype.ext (Subtype.ext (funext h')))
      let xg₀ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x₀
      let ow := withMetricTopOrientation hσ hn; let _ := ow.fact_finrank_tangentSpace xg₀
      let b₀ := (ow.orientationAt xg₀).finOrthonormalBasis (by omega) Fact.out
      let c₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) := b₀.toBasis
      have hc₀ : c₀.orientation = (complexTopOrientation E M hn).orientationAt x₀ := by
        rw [← WithMetric.ofWithMetric_toWithMetric hσ.toContMDiffRiemannianMetric x₀,
          ← orientationAt_withMetricTopOrientation hσ hn]
        exact Orientation.finOrthonormalBasis_orientation (by omega) Fact.out (ow.orientationAt xg₀)
      have hpos₀ : 0 < (selfNormTopForm hσ hn h.1 h.2 φ).1 x₀ c₀ := by
        rw [selfNormTopForm_apply]
        exact mul_pos ((re_pointwiseFormInner_self_nonneg hσ φ.1 x₀).lt_of_ne' fun hr ↦ hx₀ <|
          (pointwiseFormInner_self_eq_zero_iff hσ φ.1 x₀).mp
            (Complex.ext hr (im_pointwiseFormInner_self hσ φ.1 x₀)))
          (hermitianVolumeForm_apply_pos hσ hn x₀ c₀ hc₀)
      exact (integralTopForm_pos (complexTopOrientation E M hn)
        ((selfNormTopForm hσ hn h.1 h.2 φ).isSmoothForm.of_le bot_le)
        (_root_.isClosed_tsupport _).isCompact
        (fun x c hc ↦ by
          rw [selfNormTopForm_apply]; exact mul_nonneg (re_pointwiseFormInner_self_nonneg hσ φ.1 x)
            (hermitianVolumeForm_apply_pos hσ hn x c hc).le)
        ⟨x₀, c₀, hc₀, hpos₀⟩).ne' hre0
  · exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M) (by omega)).elim φ 0

/-- Vanishing of `(hermitianL2Inner hσ hn φ φ).re` characterizes `φ = 0`. -/
@[simp, grind =]
theorem re_hermitianL2Inner_self_eq_zero_iff [CompactSpace M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (hermitianL2Inner hσ hn φ φ).re = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ (hermitianL2Inner_self_eq_zero_iff hσ hn φ).mp
    (Complex.ext h (im_hermitianL2Inner_self hσ hn φ)), fun h ↦ ?_⟩
  rw [h, hermitianL2Inner_zero_left, Complex.zero_re]

end ComplexHodgeStar

end HermitianManifold
