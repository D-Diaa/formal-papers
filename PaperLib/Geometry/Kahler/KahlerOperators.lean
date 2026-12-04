/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential

import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry

/-!
# Complexified Hodge Star, Dolbeault Codifferentials, and Laplacians

Under standard Lean axioms, this module defines the complexified Riemannian and Dolbeault
operators on a Kähler manifold `(M, σ)` and establishes their algebraic properties:

1. **Definitions**: `PaperLib.Geometry.Kahler.complexHodgeStar` (`⋆_ℂ`),
   `PaperLib.Geometry.Kahler.kahlerLefschetz` (`L_σ`),
   `PaperLib.Geometry.Kahler.complexCodifferential` (`d*`),
   `PaperLib.Geometry.Kahler.delStar` (`∂*`),
   `PaperLib.Geometry.Kahler.delBarStar` (`∂̄*`),
   `PaperLib.Geometry.Kahler.complexHodgeLaplacian` (`Δ_d`),
   `PaperLib.Geometry.Kahler.delLaplacian` (`Δ_∂`), and
   `PaperLib.Geometry.Kahler.delBarLaplacian` (`Δ_∂̄`).
2. **Hodge star involutivity and bidegree law**: `⋆_ℂ ∘ ⋆_ℂ = (-1)^k` and
   `⋆_ℂ : A^{p, q}(M) → A^{n-q, n-p}(M)`.
3. **Dolbeault codifferential algebra**: `d* = ∂* + ∂̄*`, `(∂*)² = 0`, `(∂̄*)² = 0`,
   `∂* ∂̄* + ∂̄* ∂* = 0`, and the bidegree shifts `∂* : A^{p+1, q} → A^{p, q}`,
   `∂̄* : A^{p, q+1} → A^{p, q}`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley-Interscience, 1978,
  Chapter 0, Section 7, pp. 111–115.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge Studies in Advanced
  Mathematics 76, Cambridge University Press, 2002, Section 6.1, pp. 136–142.
-/

public section

noncomputable section

open Bundle CovariantDerivative exteriorPower Filter Finset Module Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
  TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler

universe u v

/-! ### Part 1: Complexified Hodge Star, Lefschetz Operator, and Dolbeault Codifferentials -/

section ComplexifyHelpers

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma coe_smul_complex {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (x : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (c • φ).1 x v = c * φ.1 x v := by
  rw [SmoothForm.smul_eq_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  simp

/-- Split a smooth complex `k`-form into its real and imaginary parts. -/
private lemma smoothForm_eq_ofReal_re_add_I_smul_im {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    φ = SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.reCLM φ) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.imCLM φ) := by
  ext x v
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    coe_smul_complex, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  simpa [mul_comm] using (Complex.re_add_im (φ.1 x v)).symm

/-- Complexify any `ℝ`-linear map `T : Ω^k(M; ℝ) →ₗ[ℝ] Ω^l(M; ℝ)` into a `ℂ`-linear map
`Ω^k(M; ℂ) →ₗ[ℂ] Ω^l(M; ℂ)` acting on real and imaginary parts. -/
private def complexifySmoothFormMap {k l : ℕ}
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ l where
  toFun φ :=
    SmoothForm.mapCoeff Complex.ofRealCLM (T (SmoothForm.mapCoeff Complex.reCLM φ)) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (T (SmoothForm.mapCoeff Complex.imCLM φ))
  map_add' φ ψ := by
    simp only [map_add, smul_add]
    abel
  map_smul' c φ := by
    have hre : SmoothForm.mapCoeff Complex.reCLM (c • φ) =
        c.re • SmoothForm.mapCoeff Complex.reCLM φ -
          c.im • SmoothForm.mapCoeff Complex.imCLM φ := by
      ext x v
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, coe_smul_complex,
        Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      exact Complex.mul_re c (φ.1 x v)
    have him : SmoothForm.mapCoeff Complex.imCLM (c • φ) =
        c.re • SmoothForm.mapCoeff Complex.imCLM φ +
          c.im • SmoothForm.mapCoeff Complex.reCLM φ := by
      ext x v
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, coe_smul_complex,
        Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      rw [Complex.mul_im]
    simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
    ext x v
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, coe_smul_complex, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma complexifySmoothFormMap_apply {k l : ℕ}
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexifySmoothFormMap T φ =
      SmoothForm.mapCoeff Complex.ofRealCLM (T (SmoothForm.mapCoeff Complex.reCLM φ)) +
        Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
          (T (SmoothForm.mapCoeff Complex.imCLM φ)) :=
  rfl

private lemma mapCoeff_re_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mapCoeff Complex.ofRealCLM α) = α := by
  ext x v
  simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private lemma mapCoeff_im_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.imCLM (SmoothForm.mapCoeff Complex.ofRealCLM α) = 0 := by
  ext x v
  simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private lemma complexifySmoothFormMap_ofReal {k l : ℕ}
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    complexifySmoothFormMap T (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM (T α) := by
  simp [complexifySmoothFormMap_apply, mapCoeff_re_ofReal, mapCoeff_im_ofReal]

private lemma complexifySmoothFormMap_re {k l : ℕ}
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.reCLM (complexifySmoothFormMap T φ) =
      T (SmoothForm.mapCoeff Complex.reCLM φ) := by
  ext x v
  simp only [complexifySmoothFormMap_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, coe_smul_complex,
    Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    add_zero]

private lemma complexifySmoothFormMap_im {k l : ℕ}
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff Complex.imCLM (complexifySmoothFormMap T φ) =
      T (SmoothForm.mapCoeff Complex.imCLM φ) := by
  ext x v
  simp only [complexifySmoothFormMap_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, coe_smul_complex,
    Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]

private lemma complexifySmoothFormMap_comp {k l m : ℕ}
    (S : SmoothForm 𝓘(ℝ, E) M ℝ l →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ m)
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l) :
    complexifySmoothFormMap (S.comp T) =
      (complexifySmoothFormMap S).comp (complexifySmoothFormMap T) := by
  ext φ x v
  change (complexifySmoothFormMap (S.comp T) φ).1 x v =
    (complexifySmoothFormMap S (complexifySmoothFormMap T φ)).1 x v
  rw [complexifySmoothFormMap_apply S, complexifySmoothFormMap_re, complexifySmoothFormMap_im]
  rfl

private lemma complexifySmoothFormMap_smul {k l : ℕ} (c : ℝ)
    (T : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l) :
    complexifySmoothFormMap (c • T) = (c : ℂ) • complexifySmoothFormMap T := by
  ext φ x v
  simp only [complexifySmoothFormMap_apply, LinearMap.smul_apply, map_smul, Submodule.coe_add,
    SetLike.val_smul, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, coe_smul_complex, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.real_smul]
  ring

private lemma complexifySmoothFormMap_mextDeriv {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexifySmoothFormMap (mextDerivₗ 𝓘(ℝ, E) k) φ = mextDerivₗ 𝓘(ℝ, E) k φ := by
  conv_rhs => rw [smoothForm_eq_ofReal_re_add_I_smul_im φ]
  rw [complexifySmoothFormMap_apply, map_add, SmoothForm.mextDerivₗ_smul,
    ← SmoothForm.mextDerivₗ_mapCoeff, ← SmoothForm.mextDerivₗ_mapCoeff]

/-- The **Lefschetz operator** `L_σ : A^k(M; ℂ) →ₗ[ℂ] A^{k+2}(M; ℂ)` defined by exterior
multiplication `L_σ(φ) = φ ∧ σ` (which equals `σ ∧ φ` since `deg σ = 2` is even). -/
def kahlerLefschetz (σ : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ (k + 2) where
  toFun φ := SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ
    (SmoothForm.mapCoeff Complex.ofRealCLM σ)
  map_add' φ ψ := by simp
  map_smul' c φ := by
    ext x v
    simp only [RingHom.id_apply, coe_smul_complex, SmoothForm.wedgeWith_apply,
      ContinuousLinearMap.mul_apply', Complex.real_smul]
    have hmul : ∀ τ : Equiv.Perm (Fin (k + 2)),
        (Equiv.Perm.sign τ • (c * φ.1 x (fun i ↦ v (τ (Fin.castAdd 2 i))) *
          (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x (fun j ↦ v (τ (Fin.natAdd k j)))) : ℂ) =
        c * (Equiv.Perm.sign τ • (φ.1 x (fun i ↦ v (τ (Fin.castAdd 2 i))) *
          (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x (fun j ↦ v (τ (Fin.natAdd k j))))) := by
      intro τ
      simp only [Units.smul_def, zsmul_eq_mul]
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    ring

end ComplexifyHelpers

section Definitions

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Canonical orientation of real dimension `2n` on a complex manifold of complex dimension `n`. -/
def kahlerOrientation {n : ℕ} (hn : Module.finrank ℂ E = n) :
    Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)) :=
  (TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))

/-- The **complexified Hodge star** `⋆_ℂ : A^k(M; ℂ) →ₗ[ℂ] A^l(M; ℂ)` (`k + l = 2n`) on a
Kähler manifold `(M, σ)` of complex dimension `n`, extending the real Riemannian Hodge star
`ℂ`-linearly on real and imaginary parts. -/
def complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + l = 2 * n) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ l :=
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  complexifySmoothFormMap (SmoothForm.hodgeStar (kahlerOrientation hn) hkl)

/-- The **complex codifferential** `d* : A^{k+1}(M; ℂ) →ₗ[ℂ] A^k(M; ℂ)` on a Kähler manifold
`(M, σ)` of complex dimension `n`, extending the Riemannian codifferential `ℂ`-linearly for
`k + 1 ≤ 2n` and equal to `0` for `k + 1 > 2n` (where `A^{k+1}(M; ℂ) = 0`). -/
def complexCodifferential {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  if hk : k + 1 ≤ 2 * n then
    let _ := TauCeti.kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    complexifySmoothFormMap
      (SmoothForm.codifferential (kahlerOrientation hn)
        (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega))
  else 0

/-- The **holomorphic Dolbeault codifferential** `∂* = -⋆_ℂ ∘ ∂̄ ∘ ⋆_ℂ` on `A^{k+1}(M; ℂ)` for
`k + 1 ≤ 2n` (and `0` for `k + 1 > 2n`). -/
def delStar {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  if hk : k + 1 ≤ 2 * n then
    (-1 : ℂ) •
      (complexHodgeStar hσ hn (show (2 * n - (k + 1)) + 1 + k = 2 * n by omega) ∘ₗ
        (ofComplexManifold E M).delBar ∘ₗ
        complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega))
  else 0

/-- The **antiholomorphic Dolbeault codifferential** `∂̄* = -⋆_ℂ ∘ ∂ ∘ ⋆_ℂ` on `A^{k+1}(M; ℂ)`
for `k + 1 ≤ 2n` (and `0` for `k + 1 > 2n`). -/
def delBarStar {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  if hk : k + 1 ≤ 2 * n then
    (-1 : ℂ) •
      (complexHodgeStar hσ hn (show (2 * n - (k + 1)) + 1 + k = 2 * n by omega) ∘ₗ
        (ofComplexManifold E M).del ∘ₗ
        complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega))
  else 0

/-- The **complex Hodge Laplacian** `Δ_d = d d* + d* d` on smooth complex `k`-forms (with `d* = 0`
in degree `0`). -/
def complexHodgeLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    (k : ℕ) → SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k
  | 0 => complexCodifferential hσ hn 0 ∘ₗ
      ((ofComplexManifold E M).del + (ofComplexManifold E M).delBar)
  | k + 1 =>
      ((ofComplexManifold E M).del + (ofComplexManifold E M).delBar) ∘ₗ
          complexCodifferential hσ hn k +
        complexCodifferential hσ hn (k + 1) ∘ₗ
          ((ofComplexManifold E M).del + (ofComplexManifold E M).delBar)

/-- The **`∂`-Laplacian** `Δ_∂ = ∂ ∂* + ∂* ∂` on smooth complex `k`-forms. -/
def delLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    (k : ℕ) → SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k
  | 0 => delStar hσ hn 0 ∘ₗ (ofComplexManifold E M).del
  | k + 1 =>
      (ofComplexManifold E M).del ∘ₗ delStar hσ hn k +
        delStar hσ hn (k + 1) ∘ₗ (ofComplexManifold E M).del

/-- The **`∂̄`-Laplacian** `Δ_∂̄ = ∂̄ ∂̄* + ∂̄* ∂̄` on smooth complex `k`-forms. -/
def delBarLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    (k : ℕ) → SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k
  | 0 => delBarStar hσ hn 0 ∘ₗ (ofComplexManifold E M).delBar
  | k + 1 =>
      (ofComplexManifold E M).delBar ∘ₗ delBarStar hσ hn k +
        delBarStar hσ hn (k + 1) ∘ₗ (ofComplexManifold E M).delBar

omit [FiniteDimensional ℂ E] in
/-- Definitional unfolding of the Lefschetz operator `L_σ`. -/
@[simp]
theorem kahlerLefschetz_apply (σ : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    kahlerLefschetz σ k φ =
      SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ
        (SmoothForm.mapCoeff Complex.ofRealCLM σ) := by rfl

/-- The complex codifferential vanishes above the top real degree `2n`. -/
theorem complexCodifferential_eq_zero_of_lt {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk : ¬ k + 1 ≤ 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexCodifferential hσ hn k φ = 0 := by
  simp [complexCodifferential, hk]

/-- Explicit formula for `∂*` in degrees `k + 1 ≤ 2n`. -/
theorem delStar_apply_of_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n k l : ℕ} (hn : Module.finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (hlk : l + 1 + k = 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delStar hσ hn k φ =
      (-1 : ℂ) • complexHodgeStar hσ hn hlk
        ((ofComplexManifold E M).delBar (complexHodgeStar hσ hn hkl φ)) := by
  have hk : k + 1 ≤ 2 * n := by omega
  have hl : 2 * n - (k + 1) = l := by omega
  subst hl
  simp only [delStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]

/-- `∂*` vanishes above the top real degree `2n`. -/
theorem delStar_eq_zero_of_lt {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk : ¬ k + 1 ≤ 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delStar hσ hn k φ = 0 := by
  simp [delStar, hk]

/-- Explicit formula for `∂̄*` in degrees `k + 1 ≤ 2n`. -/
theorem delBarStar_apply_of_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n k l : ℕ} (hn : Module.finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (hlk : l + 1 + k = 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delBarStar hσ hn k φ =
      (-1 : ℂ) • complexHodgeStar hσ hn hlk
        ((ofComplexManifold E M).del (complexHodgeStar hσ hn hkl φ)) := by
  have hk : k + 1 ≤ 2 * n := by omega
  have hl : 2 * n - (k + 1) = l := by omega
  subst hl
  simp only [delBarStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]

/-- `∂̄*` vanishes above the top real degree `2n`. -/
theorem delBarStar_eq_zero_of_lt {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk : ¬ k + 1 ≤ 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delBarStar hσ hn k φ = 0 := by
  simp [delBarStar, hk]

/-- Degree-zero unfolding of `Δ_d`. -/
theorem complexHodgeLaplacian_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    complexHodgeLaplacian hσ hn 0 φ =
      complexCodifferential hσ hn 0
        ((ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ) := by rfl

/-- Positive-degree unfolding of `Δ_d`. -/
theorem complexHodgeLaplacian_succ {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexHodgeLaplacian hσ hn (k + 1) φ =
      (ofComplexManifold E M).del (complexCodifferential hσ hn k φ) +
        (ofComplexManifold E M).delBar (complexCodifferential hσ hn k φ) +
        complexCodifferential hσ hn (k + 1)
          ((ofComplexManifold E M).del φ + (ofComplexManifold E M).delBar φ) := by rfl

/-- Degree-zero unfolding of `Δ_∂`. -/
theorem delLaplacian_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    delLaplacian hσ hn 0 φ = delStar hσ hn 0 ((ofComplexManifold E M).del φ) := by rfl

/-- Positive-degree unfolding of `Δ_∂`. -/
theorem delLaplacian_succ {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delLaplacian hσ hn (k + 1) φ =
      (ofComplexManifold E M).del (delStar hσ hn k φ) +
        delStar hσ hn (k + 1) ((ofComplexManifold E M).del φ) := by rfl

/-- Degree-zero unfolding of `Δ_∂̄`. -/
theorem delBarLaplacian_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    delBarLaplacian hσ hn 0 φ = delBarStar hσ hn 0 ((ofComplexManifold E M).delBar φ) := by rfl

/-- Positive-degree unfolding of `Δ_∂̄`. -/
theorem delBarLaplacian_succ {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    delBarLaplacian hσ hn (k + 1) φ =
      (ofComplexManifold E M).delBar (delBarStar hσ hn k φ) +
        delBarStar hσ hn (k + 1) ((ofComplexManifold E M).delBar φ) := by rfl

end Definitions

/-! ### Part 2: Hodge Star Type Law and Dolbeault Codifferential Algebra -/

section TypeLawAndCodiff

/-- Real-valued alternating derivation along an endomorphism `A : V →L[ℝ] V`, obtained by
restricting `ContinuousLinearMap.alternatingDerivation` from complexified forms. -/
private def realAltDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (A.alternatingDerivation (Complex.ofRealCLM.compContinuousAlternatingMap α))

private lemma realAltDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    realAltDeriv A α v = ∑ i, α (Function.update v i (A (v i))) := by
  simp [realAltDeriv, ContinuousLinearMap.alternatingDerivation_apply, map_sum]

/-- Real alternating derivation of a skew-adjoint endomorphism corresponds to `-lieMap` under
`alternatingFormEquiv`. -/
private lemma realAltDeriv_alternatingFormEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (x : ⋀[ℝ]^k V) :
    realAltDeriv A (alternatingFormEquiv V k x) =
      -(alternatingFormEquiv V k (lieMap k A.toLinearMap x)) := by
  ext v
  rw [realAltDeriv_apply, ContinuousAlternatingMap.neg_apply, alternatingFormEquiv_apply]
  have h1 : ⟪lieMap k A.toLinearMap x, ιMulti ℝ k v⟫ =
      -⟪x, lieMap k A.toLinearMap (ιMulti ℝ k v)⟫ := by
    rw [inner_lieMap_left hA]
  rw [h1, _root_.neg_neg, lieMap_apply_ιMulti, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatingFormEquiv_apply]
  rfl

/-- A skew-adjoint endomorphism's alternating derivation commutes with `formHodgeStar`. -/
private lemma formHodgeStar_realAltDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m k l : ℕ} [Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) (hkl : k + l = Module.finrank ℝ V) {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    o.formHodgeStar hkl (realAltDeriv A α) =
      realAltDeriv A (o.formHodgeStar hkl α) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [realAltDeriv_alternatingFormEquiv hA, map_neg,
    Orientation.formHodgeStar_alternatingFormEquiv,
    Orientation.formHodgeStar_alternatingFormEquiv,
    o.hodgeStar_lieMap hkl hA,
    realAltDeriv_alternatingFormEquiv hA]

/-- Pointwise complexified Hodge star on alternating `ℂ`-valued forms on an oriented real inner
product space `V`. -/
private def formHodgeStarC {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m k l : ℕ} [Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) (hkl : k + l = Module.finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) : V [⋀^Fin l]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap
      (o.formHodgeStar hkl (Complex.reCLM.compContinuousAlternatingMap α)) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap
      (o.formHodgeStar hkl (Complex.imCLM.compContinuousAlternatingMap α))

private lemma formHodgeStarC_alternatingDerivation {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m k l : ℕ} [Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) (hkl : k + l = Module.finrank ℝ V) {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    A.alternatingDerivation (formHodgeStarC o hkl α) =
      formHodgeStarC o hkl (A.alternatingDerivation α) := by
  have hcomp : ∀ (L : ℂ →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] ℂ),
      L.compContinuousAlternatingMap (A.alternatingDerivation β) =
        realAltDeriv A (L.compContinuousAlternatingMap β) := by
    intro L β; ext v
    simp [ContinuousLinearMap.alternatingDerivation_apply, realAltDeriv_apply, map_sum]
  have hcomp' : ∀ (β : V [⋀^Fin l]→L[ℝ] ℝ),
      A.alternatingDerivation (Complex.ofRealCLM.compContinuousAlternatingMap β) =
        Complex.ofRealCLM.compContinuousAlternatingMap (realAltDeriv A β) := by
    intro β; ext v
    simp [ContinuousLinearMap.alternatingDerivation_apply, realAltDeriv_apply, map_sum]
  simp only [formHodgeStarC, map_add, map_smul, hcomp', hcomp,
    formHodgeStar_realAltDeriv o hkl hA]

private lemma formHodgeStarC_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m k l : ℕ} [Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) (hkl : k + l = Module.finrank ℝ V)
    (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    formHodgeStarC o hkl (c • α) = c • formHodgeStarC o hkl α := by
  have hre : Complex.reCLM.compContinuousAlternatingMap (c • α) =
      c.re • Complex.reCLM.compContinuousAlternatingMap α -
        c.im • Complex.imCLM.compContinuousAlternatingMap α := by
    ext v; exact Complex.mul_re c (α v)
  have him : Complex.imCLM.compContinuousAlternatingMap (c • α) =
      c.re • Complex.imCLM.compContinuousAlternatingMap α +
        c.im • Complex.reCLM.compContinuousAlternatingMap α := by
    ext v
    change (c * α v).im = c.re * (α v).im + c.im * (α v).re
    rw [Complex.mul_im]
  ext v
  simp only [formHodgeStarC, hre, him, map_sub, map_add, map_smul,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ((c.re * (o.formHodgeStar hkl (Complex.reCLM.compContinuousAlternatingMap α)) v -
      c.im * (o.formHodgeStar hkl (Complex.imCLM.compContinuousAlternatingMap α)) v : ℝ) : ℂ) +
    Complex.I * ((c.re * (o.formHodgeStar hkl (Complex.imCLM.compContinuousAlternatingMap α)) v +
      c.im * (o.formHodgeStar hkl (Complex.reCLM.compContinuousAlternatingMap α)) v : ℝ) : ℂ) =
    c * (((o.formHodgeStar hkl (Complex.reCLM.compContinuousAlternatingMap α)) v : ℂ) +
      Complex.I * ((o.formHodgeStar hkl (Complex.imCLM.compContinuousAlternatingMap α)) v : ℂ))
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma coe_complexHodgeStar_apply (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    (complexHodgeStar hσ hn hkl φ).1 x =
      let _ := TauCeti.kahlerRiemannianBundle hσ
      let _ := (kahlerOrientation (M := M) hn).fact_finrank_tangentSpace x
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
      formHodgeStarC ((kahlerOrientation (M := M) hn).orientationAt x)
        (hkl.trans ((kahlerOrientation (M := M) hn).fact_finrank_tangentSpace x).out.symm)
        (φ.1 x) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ := (kahlerOrientation (M := M) hn).fact_finrank_tangentSpace x
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hre : RoughForm.mapCoeff Complex.reCLM φ.1 x =
      Complex.reCLM.compContinuousAlternatingMap (φ.1 x) := by
    ext w; simp
  have him : RoughForm.mapCoeff Complex.imCLM φ.1 x =
      Complex.imCLM.compContinuousAlternatingMap (φ.1 x) := by
    ext w; simp
  ext v
  simp only [complexHodgeStar, complexifySmoothFormMap_apply, Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, coe_smul_complex, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, formHodgeStarC,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hre, him]
  rfl

/-- **Involutivity of the complexified Hodge star**: `⋆_ℂ ∘ ⋆_ℂ = (-1)^k` on `k`-forms on a
Kähler manifold of even real dimension `2n`. -/
theorem complexHodgeStar_complexHodgeStar (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + l = 2 * n) (hlk : l + k = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn hlk (complexHodgeStar hσ hn hkl φ) = (-1 : ℂ) ^ k • φ := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hcomp : SmoothForm.hodgeStar (kahlerOrientation (M := M) hn) hlk ∘ₗ
      SmoothForm.hodgeStar (kahlerOrientation (M := M) hn) hkl =
      (-1 : ℝ) ^ (k * l) • LinearMap.id := by
    ext α x v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      SmoothForm.hodgeStar_hodgeStar (kahlerOrientation (M := M) hn) hkl hlk α]
  have hpar : (-1 : ℂ) ^ (k * l) = (-1 : ℂ) ^ k := by
    have hkl' : k * l + k * k = k * (2 * n) := by rw [← mul_add, hlk]
    refine neg_one_pow_congr ?_
    have hev : Even (k * l + k * k) := ⟨k * n, by rw [hkl']; ring⟩
    rw [Nat.even_add, Nat.even_mul, Nat.even_mul] at hev
    rw [Nat.even_mul]
    tauto
  change ((complexHodgeStar hσ hn hlk).comp (complexHodgeStar hσ hn hkl)) φ = _
  simp only [complexHodgeStar, ← complexifySmoothFormMap_comp, hcomp, complexifySmoothFormMap_smul,
    LinearMap.smul_apply]
  have hid : complexifySmoothFormMap (LinearMap.id : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] _) φ = φ := by
    rw [complexifySmoothFormMap_apply, LinearMap.id_apply, LinearMap.id_apply,
      ← smoothForm_eq_ofReal_re_add_I_smul_im]
  rw [hid]
  push_cast
  rw [hpar]

private lemma complexHodgeStar_complexHodgeStar_cast (hσ : σ.IsKahler E) {n k l₁ l₂ : ℕ}
    (hn : Module.finrank ℂ E = n) (h₁ : l₁ + k = 2 * n) (h₂ : k + l₂ = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ l₁) :
    complexHodgeStar hσ hn h₂ (complexHodgeStar hσ hn h₁ φ) =
      (-1 : ℂ) ^ l₁ • LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d)
        (by omega : l₁ = l₂) φ := by
  obtain rfl : l₁ = l₂ := by omega
  exact complexHodgeStar_complexHodgeStar hσ hn h₁ h₂ φ

omit [FiniteDimensional ℂ E] in
private lemma del_cast {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).del
        (LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm 𝓘(ℝ, E) M ℂ d) (congrArg (· + 1) h)
        ((ofComplexManifold E M).del φ) := by
  subst h; rfl

/-- **Type law for the complexified Hodge star**: `⋆_ℂ` maps `(p, q)`-forms to
`(n - q, n - p)`-forms whenever `p ≤ n` and `q ≤ n`. -/
theorem isOfType_complexHodgeStar (hσ : σ.IsKahler E) {n k l p q : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + l = 2 * n) (hp : p ≤ n) (hq : q ≤ n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    (complexHodgeStar hσ hn hkl φ).IsOfType (ofComplexManifold E M) (n - q) (n - p) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hJ : (ofComplexManifold E M).IsRiemannianHermitian :=
    (isKahlerStructure_ofComplexManifold hσ).isRiemannianHermitian
  have hdeg : p + q = k := hφ.add_eq
  refine SmoothForm.isOfType_iff.mpr ⟨by omega, Subtype.ext <| funext fun x ↦ ?_⟩
  have hpoint : ((ofComplexManifold E M).toEndomorphism x).alternatingDerivation
        ((complexHodgeStar hσ hn hkl φ).1 x) =
      ((((n - q : ℕ) : ℂ) - ((n - p : ℕ) : ℂ)) * Complex.I) •
        (complexHodgeStar hσ hn hkl φ).1 x := by
    rw [coe_complexHodgeStar_apply]
    dsimp only
    let _ := (kahlerOrientation (M := M) hn).fact_finrank_tangentSpace x
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
    have hskew : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
        ⟪(ofComplexManifold E M).toEndomorphism x u, w⟫ =
          -⟪u, (ofComplexManifold E M).toEndomorphism x w⟫ := by
      intro u w
      have h1 := hJ x u ((ofComplexManifold E M).toEndomorphism x w)
      rw [SmoothAlmostComplexStructure.apply_apply, inner_neg_right] at h1
      linarith
    have hφx := hφ.apply x
    rw [ContinuousAlternatingMap.isOfType_iff] at hφx
    rw [formHodgeStarC_alternatingDerivation _ _ hskew, hφx.2, formHodgeStarC_smul]
    congr 1
    have hsub : ((n - q : ℕ) : ℂ) - ((n - p : ℕ) : ℂ) = (p : ℂ) - (q : ℂ) := by
      rw [Nat.cast_sub hq, Nat.cast_sub hp]
      ring
    rw [hsub]
  ext v
  rw [coe_smul_complex]
  simpa using congrArg (fun (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin l]→L[ℝ] ℂ) ↦ η v) hpoint

/-- **Dolbeault decomposition of the codifferential**: `d* = ∂* + ∂̄*`. -/
theorem complexCodifferential_eq_delStar_add_delBarStar (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    complexCodifferential hσ hn k φ = delStar hσ hn k φ + delBarStar hσ hn k φ := by
  by_cases hk : k + 1 ≤ 2 * n
  · let _ := TauCeti.kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have hkl : k + 1 + (2 * n - (k + 1)) = 2 * n := by omega
    have hlk : (2 * n - (k + 1)) + 1 + k = 2 * n := by omega
    have hsign : (-1 : ℝ) ^ (2 * n * (k + 2) + 1) = -1 :=
      Odd.neg_one_pow ⟨n * (k + 2), by ring⟩
    simp only [complexCodifferential, delStar, delBarStar, hk, ↓reduceDIte]
    have hdef : SmoothForm.codifferential (kahlerOrientation (M := M) hn) hkl =
        (-1 : ℝ) • (SmoothForm.hodgeStar (kahlerOrientation (M := M) hn) hlk ∘ₗ
          mextDerivₗ 𝓘(ℝ, E) (2 * n - (k + 1)) ∘ₗ
          SmoothForm.hodgeStar (kahlerOrientation (M := M) hn) hkl) := by
      ext α : 1
      rw [SmoothForm.codifferential_apply (kahlerOrientation (M := M) hn) hkl hlk α, hsign]
      rfl
    rw [hdef, complexifySmoothFormMap_smul, complexifySmoothFormMap_comp,
      complexifySmoothFormMap_comp]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, complexifySmoothFormMap_mextDeriv,
      mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, smul_add,
      Complex.ofReal_neg, Complex.ofReal_one]
    change (-1 : ℂ) • complexHodgeStar hσ hn hlk _ + (-1 : ℂ) • complexHodgeStar hσ hn hlk _ = _
    rw [add_comm]
    rfl
  · simp [complexCodifferential, delStar, delBarStar, hk]

/-- The holomorphic codifferential squares to zero: `∂* ∘ ∂* = 0`. -/
@[simp]
theorem delStar_delStar (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    delStar hσ hn k (delStar hσ hn (k + 1) φ) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    simp only [delStar, hk, hk1, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rw [complexHodgeStar_complexHodgeStar_cast hσ hn, map_smul, delBar_cast,
      delBar_delBar_ofComplexManifold, LinearEquiv.map_zero, smul_zero, map_zero, smul_zero,
      smul_zero]
  · simp [delStar, hk]

/-- The antiholomorphic codifferential squares to zero: `∂̄* ∘ ∂̄* = 0`. -/
@[simp]
theorem delBarStar_delBarStar (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    delBarStar hσ hn k (delBarStar hσ hn (k + 1) φ) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    simp only [delBarStar, hk, hk1, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul]
    rw [complexHodgeStar_complexHodgeStar_cast hσ hn, map_smul, del_cast,
      del_del_ofComplexManifold, LinearEquiv.map_zero, smul_zero, map_zero, smul_zero, smul_zero]
  · simp [delBarStar, hk]

/-- The holomorphic and antiholomorphic codifferentials anticommute: `∂* ∂̄* + ∂̄* ∂* = 0`. -/
theorem delStar_delBarStar_add_delBarStar_delStar (hσ : σ.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 2)) :
    delStar hσ hn k (delBarStar hσ hn (k + 1) φ) +
      delBarStar hσ hn k (delStar hσ hn (k + 1) φ) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    simp only [delStar, delBarStar, hk, hk1, ↓reduceDIte, LinearMap.smul_apply,
      LinearMap.comp_apply, map_smul]
    rw [complexHodgeStar_complexHodgeStar_cast hσ hn,
      complexHodgeStar_complexHodgeStar_cast hσ hn]
    simp only [map_smul]
    rw [delBar_cast, del_cast, ← smul_add, ← smul_add, ← smul_add, ← map_add,
      ← LinearEquiv.map_add, add_comm ((ofComplexManifold E M).delBar _),
      del_delBar_add_delBar_del_ofComplexManifold, LinearEquiv.map_zero, map_zero, smul_zero,
      smul_zero, smul_zero]
  · simp [delStar, delBarStar, hk]

private lemma eq_zero_of_isOfType_finrank_lt_left {n k p q : ℕ} (hn : Module.finrank ℂ E = n)
    (hp : n < p) {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    φ = 0 := by
  ext x v
  let α : E [⋀^Fin k]→L[ℝ] ℂ := φ.1 x
  have h1x := (ContinuousAlternatingMap.isOfType_iff).mp (hφ.apply x)
  have h1 : α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p q := by
    refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨h1x.1, ?_⟩
    ext w
    have hw := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ) ↦ η w) h1x.2
    rw [toEndomorphism_ofComplexManifold] at hw
    exact hw
  have h2 : Module.finrank ℂ E < p := hn.symm ▸ hp
  have hz : α = 0 := h1.eq_zero_of_finrank_lt_left h2
  exact congrArg (fun (η : E [⋀^Fin k]→L[ℝ] ℂ) ↦ η v) hz

private lemma eq_zero_of_isOfType_finrank_lt_right {n k p q : ℕ} (hn : Module.finrank ℂ E = n)
    (hq : n < q) {φ : SmoothForm 𝓘(ℝ, E) M ℂ k} (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    φ = 0 := by
  ext x v
  let α : E [⋀^Fin k]→L[ℝ] ℂ := φ.1 x
  have h1x := (ContinuousAlternatingMap.isOfType_iff).mp (hφ.apply x)
  have h1 : α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p q := by
    refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨h1x.1, ?_⟩
    ext w
    have hw := congrArg (fun (η : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ) ↦ η w) h1x.2
    rw [toEndomorphism_ofComplexManifold] at hw
    exact hw
  have h2 : Module.finrank ℂ E < q := hn.symm ▸ hq
  have hz : α = 0 := h1.eq_zero_of_finrank_lt_right h2
  exact congrArg (fun (η : E [⋀^Fin k]→L[ℝ] ℂ) ↦ η v) hz

/-- `∂*` has bidegree `(-1, 0)`: it maps `(p + 1, q)`-forms to `(p, q)`-forms. -/
theorem isOfType_delStar (hσ : σ.IsKahler E) {n k p q : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (hφ : φ.IsOfType (ofComplexManifold E M) (p + 1) q) :
    (delStar hσ hn k φ).IsOfType (ofComplexManifold E M) p q := by
  have hdeg : p + 1 + q = k + 1 := hφ.add_eq
  by_cases hle : p + 1 ≤ n ∧ q ≤ n
  · have hk : k + 1 ≤ 2 * n := by omega
    simp only [delStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]
    have h1 := isOfType_complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega)
      hle.1 hle.2 hφ
    have h2 := h1.delBar
    have h3 := isOfType_complexHodgeStar hσ hn
      (show (2 * n - (k + 1)) + 1 + k = 2 * n by omega) (by omega) (by omega) h2
    have heq1 : n - (n - (p + 1) + 1) = p := by omega
    have heq2 : n - (n - q) = q := by omega
    rw [heq1, heq2] at h3
    exact h3.smul (-1 : ℂ)
  · have hzero : φ = 0 := by
      by_cases hp : n < p + 1
      · exact eq_zero_of_isOfType_finrank_lt_left hn hp hφ
      · exact eq_zero_of_isOfType_finrank_lt_right hn (by omega) hφ
    rw [hzero, map_zero]
    exact (SmoothForm.isOfType_zero_iff).mpr (by omega)

/-- `∂*` vanishes on `(0, q)`-forms. -/
theorem delStar_eq_zero_of_isOfType_zero (hσ : σ.IsKahler E) {n k q : ℕ}
    (hn : Module.finrank ℂ E = n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hφ : φ.IsOfType (ofComplexManifold E M) 0 q) :
    delStar hσ hn k φ = 0 := by
  have hdeg : 0 + q = k + 1 := hφ.add_eq
  by_cases hq : q ≤ n
  · have hk : k + 1 ≤ 2 * n := by omega
    simp only [delStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]
    have h1 := isOfType_complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega)
      (Nat.zero_le n) hq hφ
    have h2 := h1.delBar
    have hzero : (ofComplexManifold E M).delBar
        (complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega) φ) = 0 :=
      eq_zero_of_isOfType_finrank_lt_right hn (by omega) h2
    rw [hzero, map_zero, smul_zero]
  · rw [eq_zero_of_isOfType_finrank_lt_right hn (by omega) hφ, map_zero]

/-- `∂̄*` has bidegree `(0, -1)`: it maps `(p, q + 1)`-forms to `(p, q)`-forms. -/
theorem isOfType_delBarStar (hσ : σ.IsKahler E) {n k p q : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (hφ : φ.IsOfType (ofComplexManifold E M) p (q + 1)) :
    (delBarStar hσ hn k φ).IsOfType (ofComplexManifold E M) p q := by
  have hdeg : p + (q + 1) = k + 1 := hφ.add_eq
  by_cases hle : p ≤ n ∧ q + 1 ≤ n
  · have hk : k + 1 ≤ 2 * n := by omega
    simp only [delBarStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]
    have h1 := isOfType_complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega)
      hle.1 hle.2 hφ
    have h2 := h1.del
    have h3 := isOfType_complexHodgeStar hσ hn
      (show (2 * n - (k + 1)) + 1 + k = 2 * n by omega) (by omega) (by omega) h2
    have heq1 : n - (n - p) = p := by omega
    have heq2 : n - (n - (q + 1) + 1) = q := by omega
    rw [heq1, heq2] at h3
    exact h3.smul (-1 : ℂ)
  · have hzero : φ = 0 := by
      by_cases hp : n < p
      · exact eq_zero_of_isOfType_finrank_lt_left hn hp hφ
      · exact eq_zero_of_isOfType_finrank_lt_right hn (by omega) hφ
    rw [hzero, map_zero]
    exact (SmoothForm.isOfType_zero_iff).mpr (by omega)

/-- `∂̄*` vanishes on `(p, 0)`-forms. -/
theorem delBarStar_eq_zero_of_isOfType_zero (hσ : σ.IsKahler E) {n k p : ℕ}
    (hn : Module.finrank ℂ E = n) {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)}
    (hφ : φ.IsOfType (ofComplexManifold E M) p 0) :
    delBarStar hσ hn k φ = 0 := by
  have hdeg : p + 0 = k + 1 := hφ.add_eq
  by_cases hp : p ≤ n
  · have hk : k + 1 ≤ 2 * n := by omega
    simp only [delBarStar, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]
    have h1 := isOfType_complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega)
      hp (Nat.zero_le n) hφ
    have h2 := h1.del
    have hzero : (ofComplexManifold E M).del
        (complexHodgeStar hσ hn (show k + 1 + (2 * n - (k + 1)) = 2 * n by omega) φ) = 0 :=
      eq_zero_of_isOfType_finrank_lt_left hn (by omega) h2
    rw [hzero, map_zero, smul_zero]
  · rw [eq_zero_of_isOfType_finrank_lt_left hn (by omega) hφ, map_zero]

/-- On the complexification of a real `(k + 1)`-form with `k + 1 + l = 2n`, the complex
codifferential agrees with the real Riemannian codifferential. -/
theorem complexCodifferential_mapCoeff_ofReal (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    complexCodifferential hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.codifferential (kahlerOrientation hn) hkl α) := by
  have hk : k + 1 ≤ 2 * n := by omega
  have hl : 2 * n - (k + 1) = l := by omega
  subst hl
  simp only [complexCodifferential, hk, ↓reduceDIte, complexifySmoothFormMap_ofReal]

/-- On the complexification of a real `k`-form with `k + l = 2n`, the complex Hodge Laplacian
agrees with the real Riemannian Hodge Laplacian. -/
theorem complexHodgeLaplacian_mapCoeff_ofReal (hσ : σ.IsKahler E) {n k l : ℕ}
    (hn : Module.finrank ℂ E = n) (hkl : k + l = 2 * n) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    let _ := TauCeti.kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    complexHodgeLaplacian hσ hn k (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.hodgeLaplacian (kahlerOrientation hn) hkl α) := by
  let _ := TauCeti.kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd : ∀ (m : ℕ) (β : SmoothForm 𝓘(ℝ, E) M ℝ m),
      (ofComplexManifold E M).del (SmoothForm.mapCoeff Complex.ofRealCLM β) +
          (ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM β) =
        SmoothForm.mapCoeff Complex.ofRealCLM (mextDerivₗ 𝓘(ℝ, E) m β) := by
    intro m β
    rw [← mextDerivₗ_eq_del_add_delBar_ofComplexManifold, SmoothForm.mextDerivₗ_mapCoeff]
  cases k with
  | zero =>
    cases l with
    | zero =>
      simp only [complexHodgeLaplacian, LinearMap.comp_apply, LinearMap.add_apply, hd,
        SmoothForm.hodgeLaplacian_zero_zero]
      have hn0 : n = 0 := by omega
      subst hn0
      simp [complexCodifferential]
    | succ l' =>
      simp only [complexHodgeLaplacian, LinearMap.comp_apply, LinearMap.add_apply, hd]
      rw [complexCodifferential_mapCoeff_ofReal hσ hn (show 0 + 1 + l' = 2 * n by omega),
        SmoothForm.hodgeLaplacian_zero_add_one (kahlerOrientation hn) hkl
          (show 0 + 1 + l' = 2 * n by omega)]
  | succ k' =>
    cases l with
    | zero =>
      simp only [complexHodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply, hd]
      have hgt : ¬ (k' + 1 + 1 ≤ 2 * n) := by omega
      have h0 : complexCodifferential hσ hn (k' + 1)
          (SmoothForm.mapCoeff Complex.ofRealCLM (mextDerivₗ 𝓘(ℝ, E) (k' + 1) α)) = 0 := by
        simp [complexCodifferential, hgt]
      rw [h0, add_zero, complexCodifferential_mapCoeff_ofReal hσ hn hkl, hd,
        SmoothForm.hodgeLaplacian_add_one_zero (kahlerOrientation hn) hkl]
    | succ l' =>
      simp only [complexHodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply, hd]
      rw [complexCodifferential_mapCoeff_ofReal hσ hn hkl, hd,
        complexCodifferential_mapCoeff_ofReal hσ hn (show k' + 1 + 1 + l' = 2 * n by omega),
        SmoothForm.hodgeLaplacian_add_one_add_one (kahlerOrientation hn) hkl
          (show k' + 1 + 1 + l' = 2 * n by omega),
        map_add]
      exact add_comm _ _

end TypeLawAndCodiff

end PaperLib.Geometry.Kahler
