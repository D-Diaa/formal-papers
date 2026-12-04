/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.AeppliCurrent
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Complex Top-Form Stokes Theory and Cohomological Bott–Chern, Aeppli, and Serre Pairings

Let `M` be a smooth complex manifold without boundary modelled on a finite-dimensional complex
normed space `E` of complex dimension `n = Module.finrank ℂ E`. Building on
`PaperLib.Geometry.Hodge.AeppliCurrent`, this module develops under standard Lean axioms:

1. **Complex-valued top-form integration and boundaryless Stokes' theorem**:
   `HermitianManifold.integralComplexTopForm`, its real and complex scalar homogeneity,
   conjugation equivariance, `ℂ`-linearity (`HermitianManifold.integralComplexTopFormₗ`) on
   compact oriented smooth manifolds, and boundaryless `d`-exact Stokes vanishing
   (`HermitianManifold.integralComplexTopForm_mextDerivₗ_eq_zero`).
2. **Complex-dimension bidegree vanishing and complex `(∂, ∂̄)` Stokes' theorem**:
   canonical top orientation `HermitianManifold.complexTopOrientation`, vanishing (`Subsingleton`)
   of `(p, q)`-forms and of scalar Dolbeault, Bott–Chern, and Aeppli cohomologies whenever
   `n < p` or `n < q`, and complex Stokes vanishing `∫_M ∂η = 0` and `∫_M ∂̄η = 0` for arbitrary
   smooth `(2n - 1)`-forms `η` on compact Hausdorff complex `n`-manifolds.
3. **Metric-independent Bott–Chern/Aeppli, Dolbeault–Serre, and real `(p, p)` wedge pairings**:
   form-level top-bidegree wedge integration `HermitianManifold.typeWedgeIntegral`, coboundary
   orthogonality, canonical `ℂ`-bilinear cohomological pairings
   `HermitianManifold.bottChernAeppliPairing` on
   `H^{p, q}_BC(M; ℂ) × H^{n - p, n - q}_A(M; ℂ)` and `HermitianManifold.dolbeaultSerrePairing` on
   `H^{p, q}_{∂̄}(M; ℂ) × H^{n - p, n - q}_{∂̄}(M; ℂ)`, compatibility with the comparison maps
   `toDolbeault` and `toAeppli`, conjugation equivariance on diagonal bidegrees, and the induced
   real `(p, p)` pairing `HermitianManifold.bottChernAeppliRealPairing` on
   `H^{p, p}_BC(M; ℝ) × H^{n - p, n - p}_A(M; ℝ)`.
4. **Kähler curve pairing positivity and Riemann sphere evaluation**:
   strict positivity of top-form integration and of both `(0, 0) × (1, 1)` and `(1, 1) × (0, 0)`
   Bott–Chern/Aeppli and Dolbeault–Serre pairings on any compact nonempty Hausdorff Kähler curve,
   instantiated unconditionally on the Riemann sphere `OnePoint ℂ` via the Fubini–Study form.

## Main declarations

- `HermitianManifold.integralComplexTopForm`, `HermitianManifold.integralComplexTopFormₗ`,
  `HermitianManifold.integralComplexTopForm_mextDerivₗ_eq_zero`,
  `HermitianManifold.integralComplexTopForm_del_eq_zero`,
  `HermitianManifold.integralComplexTopForm_delBar_eq_zero`
- `HermitianManifold.complexTopOrientation`,
  `HermitianManifold.subsingleton_typeForms_of_finrank_lt`,
  `HermitianManifold.subsingleton_dolbeaultCohomology_of_finrank_lt`,
  `HermitianManifold.subsingleton_bottChernCohomology_of_finrank_lt`,
  `HermitianManifold.subsingleton_aeppliCohomology_of_finrank_lt`
- `HermitianManifold.typeWedgeIntegral`, `HermitianManifold.bottChernAeppliPairing`,
  `HermitianManifold.dolbeaultSerrePairing`, `HermitianManifold.bottChernAeppliRealPairing`,
  `HermitianManifold.bottChernAeppliPairing_toAeppli_eq_dolbeaultSerrePairing`,
  `HermitianManifold.bottChernAeppliPairing_conjEquiv_diag`
- `HermitianManifold.exists_pos_cohomologyPairings_of_isKahler_curve`,
  `HermitianManifold.exists_pos_cohomologyPairings_onePoint`
-/

public section

noncomputable section

open Module Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace HermitianManifold

/-! ### 1. Complex-valued top-form integration and boundaryless Stokes' theorem -/

section ComplexIntegration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Oriented integral of a smooth `ℂ`-valued `k`-form on `(M, o)`, assembled from the oriented real
integrals of its real and imaginary coefficient forms. -/
def integralComplexTopForm {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) : ℂ :=
  ⟨integralTopForm o (SmoothForm.mapCoeff Complex.reCLM φ).1,
    integralTopForm o (SmoothForm.mapCoeff Complex.imCLM φ).1⟩

/-- Definitional formula for `HermitianManifold.integralComplexTopForm`. -/
theorem integralComplexTopForm_def {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) :
    integralComplexTopForm o φ =
      ⟨integralTopForm o (SmoothForm.mapCoeff Complex.reCLM φ).1,
        integralTopForm o (SmoothForm.mapCoeff Complex.imCLM φ).1⟩ := by rfl

/-- Real part of `HermitianManifold.integralComplexTopForm`. -/
@[simp, grind =]
theorem re_integralComplexTopForm {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) :
    (integralComplexTopForm o φ).re =
      integralTopForm o (SmoothForm.mapCoeff Complex.reCLM φ).1 := by rfl

/-- Imaginary part of `HermitianManifold.integralComplexTopForm`. -/
@[simp, grind =]
theorem im_integralComplexTopForm {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) :
    (integralComplexTopForm o φ).im =
      integralTopForm o (SmoothForm.mapCoeff Complex.imCLM φ).1 := by rfl

/-- Vanishing of `HermitianManifold.integralComplexTopForm` on the zero form. -/
@[simp, grind =]
theorem integralComplexTopForm_zero {k : ℕ} (o : Manifold.Orientation I M (Fin k)) :
    integralComplexTopForm o (0 : SmoothForm I M ℂ k) = 0 := by
  apply Complex.ext
  · rw [re_integralComplexTopForm, LinearMap.map_zero]; exact integralTopForm_zero o
  · rw [im_integralComplexTopForm, LinearMap.map_zero]; exact integralTopForm_zero o

/-- Real scalar homogeneity of `HermitianManifold.integralComplexTopForm`. -/
theorem integralComplexTopForm_smul_real {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (r : ℝ) (φ : SmoothForm I M ℂ k) :
    integralComplexTopForm o (r • φ) = r • integralComplexTopForm o φ := by
  apply Complex.ext
  · rw [re_integralComplexTopForm, LinearMap.map_smul, SmoothForm.smul_toRoughForm,
      integralTopForm_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_integralComplexTopForm]
  · rw [im_integralComplexTopForm, LinearMap.map_smul, SmoothForm.smul_toRoughForm,
      integralTopForm_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, im_integralComplexTopForm]

/-- Negation equivariance of `HermitianManifold.integralComplexTopForm`. -/
@[simp]
theorem integralComplexTopForm_neg {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) :
    integralComplexTopForm o (-φ) = -integralComplexTopForm o φ := by
  rw [← neg_one_smul ℝ φ, integralComplexTopForm_smul_real, neg_one_smul]

/-- Coefficient conjugation commutes with `HermitianManifold.integralComplexTopForm`. -/
theorem integralComplexTopForm_conj {k : ℕ} (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℂ k) :
    integralComplexTopForm o (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      conj (integralComplexTopForm o φ) := by
  have hre : SmoothForm.mapCoeff Complex.reCLM
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      SmoothForm.mapCoeff Complex.reCLM φ := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mapCoeff_comp]; ext x v; simp
  have him : SmoothForm.mapCoeff Complex.imCLM
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      -SmoothForm.mapCoeff Complex.imCLM φ := by
    ext x v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  apply Complex.ext
  · rw [re_integralComplexTopForm, hre, Complex.conj_re, re_integralComplexTopForm]
  · rw [im_integralComplexTopForm, him, Submodule.coe_neg, ← neg_one_smul ℝ,
      integralTopForm_smul, Complex.conj_im, im_integralComplexTopForm]; ring

/-- Additivity of `HermitianManifold.integralComplexTopForm` on compact smooth manifolds. -/
theorem integralComplexTopForm_add_of_compactSpace [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (φ ψ : SmoothForm I M ℂ k) :
    integralComplexTopForm o (φ + ψ) =
      integralComplexTopForm o φ + integralComplexTopForm o ψ := by
  apply Complex.ext
  · rw [re_integralComplexTopForm, LinearMap.map_add, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        ((SmoothForm.mapCoeff Complex.reCLM φ).isSmoothForm.of_le (by simp))
        ((SmoothForm.mapCoeff Complex.reCLM ψ).isSmoothForm.of_le (by simp)),
      Complex.add_re, re_integralComplexTopForm, re_integralComplexTopForm]
  · rw [im_integralComplexTopForm, LinearMap.map_add, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        ((SmoothForm.mapCoeff Complex.imCLM φ).isSmoothForm.of_le (by simp))
        ((SmoothForm.mapCoeff Complex.imCLM ψ).isSmoothForm.of_le (by simp)),
      Complex.add_im, im_integralComplexTopForm, im_integralComplexTopForm]

/-- Complex scalar homogeneity of `HermitianManifold.integralComplexTopForm` on compact smooth
manifolds. -/
theorem integralComplexTopForm_smul_of_compactSpace [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (c : ℂ) (φ : SmoothForm I M ℂ k) :
    integralComplexTopForm o (c • φ) = c * integralComplexTopForm o φ := by
  have hre : SmoothForm.mapCoeff Complex.reCLM (c • φ) =
      c.re • SmoothForm.mapCoeff Complex.reCLM φ +
        (-c.im) • SmoothForm.mapCoeff Complex.imCLM φ := by
    ext x v
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_re, sub_eq_add_neg]
  have him : SmoothForm.mapCoeff Complex.imCLM (c • φ) =
      c.re • SmoothForm.mapCoeff Complex.imCLM φ +
        c.im • SmoothForm.mapCoeff Complex.reCLM φ := by
    ext x v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_im]
  apply Complex.ext
  · rw [re_integralComplexTopForm, hre, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        ((c.re • SmoothForm.mapCoeff Complex.reCLM φ).isSmoothForm.of_le (by simp))
        (((-c.im) • SmoothForm.mapCoeff Complex.imCLM φ).isSmoothForm.of_le (by simp)),
      SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
      integralTopForm_smul, integralTopForm_smul, Complex.mul_re,
      re_integralComplexTopForm, im_integralComplexTopForm]; ring
  · rw [im_integralComplexTopForm, him, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        ((c.re • SmoothForm.mapCoeff Complex.imCLM φ).isSmoothForm.of_le (by simp))
        ((c.im • SmoothForm.mapCoeff Complex.reCLM φ).isSmoothForm.of_le (by simp)),
      SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
      integralTopForm_smul, integralTopForm_smul, Complex.mul_im,
      re_integralComplexTopForm, im_integralComplexTopForm]

/-- Bundled `ℂ`-linear top-form integral on a compact oriented smooth manifold. -/
def integralComplexTopFormₗ [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) : SmoothForm I M ℂ k →ₗ[ℂ] ℂ where
  toFun := integralComplexTopForm o
  map_add' := integralComplexTopForm_add_of_compactSpace o
  map_smul' c φ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact integralComplexTopForm_smul_of_compactSpace o c φ

/-- Evaluation of `HermitianManifold.integralComplexTopFormₗ`. -/
@[simp, grind =]
theorem integralComplexTopFormₗ_apply [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (φ : SmoothForm I M ℂ k) :
    integralComplexTopFormₗ o φ = integralComplexTopForm o φ := by rfl

/-- **Complex boundaryless Stokes' theorem (`d`)**: on a compact Hausdorff boundaryless smooth
manifold, `∫_M dη = 0` for every smooth `ℂ`-valued `k`-form `η`. -/
theorem integralComplexTopForm_mextDerivₗ_eq_zero [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] {k : ℕ} (o : Manifold.Orientation I M (Fin (k + 1)))
    (η : SmoothForm I M ℂ k) :
    integralComplexTopForm o (mextDerivₗ I k η) = 0 := by
  apply Complex.ext
  · rw [re_integralComplexTopForm, ← SmoothForm.mextDerivₗ_mapCoeff, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o
      ((SmoothForm.mapCoeff Complex.reCLM η).isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact
  · rw [im_integralComplexTopForm, ← SmoothForm.mextDerivₗ_mapCoeff, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o
      ((SmoothForm.mapCoeff Complex.imCLM η).isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact

/-- Transported form of `HermitianManifold.integralComplexTopForm_mextDerivₗ_eq_zero` across a
degree equality `k + 1 = m`. -/
theorem integralComplexTopForm_cast_mextDerivₗ_eq_zero [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] {k m : ℕ} (hkm : k + 1 = m)
    (o : Manifold.Orientation I M (Fin m)) (η : SmoothForm I M ℂ k) :
    integralComplexTopForm o
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm I M ℂ) hkm (mextDerivₗ I k η)) = 0 := by
  subst m; exact integralComplexTopForm_mextDerivₗ_eq_zero o η

end ComplexIntegration

/-! ### 2. Complex-dimension bidegree vanishing and complex `(∂, ∂̄)` Stokes' theorem -/

section ComplexManifoldStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

variable (E M) in
/-- Canonical complex orientation on a complex manifold `M` of complex dimension
`finrank ℂ E = n`, indexed by `Fin (2 * n)`. -/
def complexTopOrientation {n : ℕ} (hn : finrank ℂ E = n) :
    Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)) :=
  (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))

/-- Definitional formula for `HermitianManifold.complexTopOrientation`. -/
theorem complexTopOrientation_def {n : ℕ} (hn : finrank ℂ E = n) :
    complexTopOrientation E M hn =
      (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)) := by rfl

/-- When `finrank ℂ E < p` or `finrank ℂ E < q`, the scalar `(p, q)`-form space vanishes. -/
theorem subsingleton_typeForms_of_finrank_lt {p q : ℕ} (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton ((ofComplexManifold E M).typeForms (F := ℂ) p q) := by
  refine Subsingleton.intro fun φ ψ ↦ Subtype.ext ?_
  have hφ := ((ofComplexManifold E M).mem_typeForms p q φ.1).mp φ.2
  have hψ := ((ofComplexManifold E M).mem_typeForms p q ψ.1).mp ψ.2
  rcases h with hp | hq
  · rw [hφ.eq_zero_of_finrank_lt_left hp, hψ.eq_zero_of_finrank_lt_left hp]
  · rw [hφ.eq_zero_of_finrank_lt_right hq, hψ.eq_zero_of_finrank_lt_right hq]

/-- Scalar Dolbeault cohomology `H^{p, q}_{∂̄}(M; ℂ)` vanishes when `finrank ℂ E < p` or
`finrank ℂ E < q`. -/
theorem subsingleton_dolbeaultCohomology_of_finrank_lt {p q : ℕ}
    (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton (dolbeaultCohomology E M ℂ p q) := by
  have hsub := subsingleton_typeForms_of_finrank_lt (E := E) (M := M) h
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q x
  obtain ⟨ψ, rfl⟩ := dolbeaultCohomology.mk_surjective p q y
  exact congrArg (dolbeaultCohomology.mk p q) (Subtype.ext (hsub.elim φ.1 ψ.1))

/-- Scalar Bott–Chern cohomology `H^{p, q}_BC(M; ℂ)` vanishes when `finrank ℂ E < p` or
`finrank ℂ E < q`. -/
theorem subsingleton_bottChernCohomology_of_finrank_lt {p q : ℕ}
    (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton (bottChernCohomology E M ℂ p q) := by
  have hsub := subsingleton_typeForms_of_finrank_lt (E := E) (M := M) h
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  obtain ⟨ψ, rfl⟩ := bottChernCohomology.mk_surjective p q y
  exact congrArg (bottChernCohomology.mk p q) (Subtype.ext (hsub.elim φ.1 ψ.1))

/-- Scalar Aeppli cohomology `H^{p, q}_A(M; ℂ)` vanishes when `finrank ℂ E < p` or
`finrank ℂ E < q`. -/
theorem subsingleton_aeppliCohomology_of_finrank_lt {p q : ℕ}
    (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton (aeppliCohomology E M ℂ p q) := by
  have hsub := subsingleton_typeForms_of_finrank_lt (E := E) (M := M) h
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨φ, rfl⟩ := aeppliCohomology.mk_surjective p q x
  obtain ⟨ψ, rfl⟩ := aeppliCohomology.mk_surjective p q y
  exact congrArg (aeppliCohomology.mk p q) (Subtype.ext (hsub.elim φ.1 ψ.1))

/-- **Complex Stokes' theorem for `∂`**: on a compact Hausdorff complex manifold `M` of complex
dimension `n`, `∫_M ∂η = 0` for every smooth `(2n - 1)`-form `η` (`k + 1 = 2 * n`). -/
theorem integralComplexTopForm_del_eq_zero [CompactSpace M] [T2Space M]
    {n k : ℕ} (hn : finrank ℂ E = n) (hk : k + 1 = 2 * n)
    (η : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
        ((ofComplexManifold E M).del η)) = 0 := by
  let J := ofComplexManifold E M
  let castTop : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) ≃ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℂ (2 * n) :=
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
  have hint_piece (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal k) :
      integralComplexTopFormₗ (complexTopOrientation E M hn)
        (castTop (J.del (J.typeProjection x.1 x.2 η))) = 0 := by
    have hsum_x : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    have htype : (J.typeProjection x.1 x.2 η).IsOfType J x.1 x.2 :=
      J.isOfType_typeProjection hsum_x η
    by_cases hp : x.1 + 1 = n
    · have hq : x.2 = n := by omega
      have hbar_zero : J.delBar (J.typeProjection x.1 x.2 η) = 0 :=
        htype.delBar.eq_zero_of_finrank_lt_right (by omega)
      have hdel_eq_d : J.del (J.typeProjection x.1 x.2 η) =
          mextDerivₗ 𝓘(ℝ, E) k (J.typeProjection x.1 x.2 η) := by
        rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hbar_zero, add_zero]
      rw [integralComplexTopFormₗ_apply, hdel_eq_d]
      exact integralComplexTopForm_cast_mextDerivₗ_eq_zero hk _ _
    · have hout : finrank ℂ E < x.1 + 1 ∨ finrank ℂ E < x.2 := by omega
      have hdel_zero : J.del (J.typeProjection x.1 x.2 η) = 0 := by
        rcases hout with h1 | h2
        · exact htype.del.eq_zero_of_finrank_lt_left h1
        · exact htype.del.eq_zero_of_finrank_lt_right h2
      rw [hdel_zero, LinearEquiv.map_zero, LinearMap.map_zero]
  have hη : η = ∑ x ∈ Finset.antidiagonal k, J.typeProjection x.1 x.2 η :=
    (J.sum_typeProjection η).symm
  change integralComplexTopFormₗ (complexTopOrientation E M hn) (castTop (J.del η)) = 0
  conv_lhs => rw [hη]
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_eq_zero hint_piece

/-- **Complex Stokes' theorem for `∂̄`**: on a compact Hausdorff complex manifold `M` of complex
dimension `n`, `∫_M ∂̄η = 0` for every smooth `(2n - 1)`-form `η` (`k + 1 = 2 * n`). -/
theorem integralComplexTopForm_delBar_eq_zero [CompactSpace M] [T2Space M]
    {n k : ℕ} (hn : finrank ℂ E = n) (hk : k + 1 = 2 * n)
    (η : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
        ((ofComplexManifold E M).delBar η)) = 0 := by
  have hsum : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
      (mextDerivₗ 𝓘(ℝ, E) k η) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
        ((ofComplexManifold E M).del η) +
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk
        ((ofComplexManifold E M).delBar η) := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, LinearEquiv.map_add]
  have hd0 := integralComplexTopForm_cast_mextDerivₗ_eq_zero hk (complexTopOrientation E M hn) η
  rw [hsum, integralComplexTopForm_add_of_compactSpace,
    integralComplexTopForm_del_eq_zero hn hk η, zero_add] at hd0
  exact hd0

end ComplexManifoldStokes

/-! ### 3. Metric-independent Bott–Chern/Aeppli, Dolbeault–Serre, and real `(p, p)` pairings -/

section WedgePairings

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M]

open SmoothAlmostComplexStructure

private def evalTypeTopForm {n a b : ℕ} (hn : finrank ℂ E = n) (hab : a + b = 2 * n) :
    (ofComplexManifold E M).typeForms (F := ℂ) a b →ₗ[ℂ] ℂ where
  toFun η := integralComplexTopFormₗ (complexTopOrientation E M hn)
    (LinearEquiv.cast (R := ℂ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) hab η.1)
  map_add' η₁ η₂ := by
    change integralComplexTopFormₗ _ (LinearEquiv.cast _ (η₁.1 + η₂.1)) = _
    rw [LinearEquiv.map_add, LinearMap.map_add]
  map_smul' c η := by
    change integralComplexTopFormₗ _ (LinearEquiv.cast _ (c • η.1)) = _
    rw [LinearEquiv.map_smul, LinearMap.map_smul]; rfl

/-- Form-level top-bidegree wedge integral `∫_M α ∧ β` of a `(p, q)`-form `α` against a
complementary `(n - p, n - q)`-form `β` on a compact complex `n`-manifold. -/
def typeWedgeIntegral {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q) →ₗ[ℂ] ℂ where
  toFun α := evalTypeTopForm hn (by omega : (p + (n - p)) + (q + (n - q)) = 2 * n) ∘ₗ
    (ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) p q (n - p) (n - q) α
  map_add' α₁ α₂ := by ext β; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c α := by
    ext β; simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul]

/-- Pointwise evaluation formula for `HermitianManifold.typeWedgeIntegral`. -/
theorem typeWedgeIntegral_apply {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)) :
    typeWedgeIntegral hn hp hq α β =
      integralComplexTopForm (complexTopOrientation E M hn)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
          (by omega : (p + q) + ((n - p) + (n - q)) = 2 * n)
          (SmoothForm.wedgeWith
            ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α.1 β.1)) := by
  change integralComplexTopFormₗ (complexTopOrientation E M hn)
    (LinearEquiv.cast (R := ℂ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m)
      (by omega : (p + (n - p)) + (q + (n - q)) = 2 * n)
      ((ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ)
        p q (n - p) (n - q) α β).1) = _
  rw [integralComplexTopFormₗ_apply]
  have hcast {a b : ℕ} (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a) :
      LinearEquiv.cast (R := ℂ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) hab η =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab η := by subst b; rfl
  rw [hcast, coe_wedgeWithType, SmoothForm.cast_cast]

omit [FiniteDimensional ℂ E] [CompactSpace M] in
private theorem cast_smoothForm_self {a : ℕ} (h : a = a) (φ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) h φ = φ := rfl

/-- Conjugation symmetry of `HermitianManifold.typeWedgeIntegral` on diagonal `(p, p)`
bidegrees. -/
theorem typeWedgeIntegral_conjTypeEquiv_diag {n p : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p p)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - p)) :
    typeWedgeIntegral hn hp hp (conjTypeEquiv p p α) (conjTypeEquiv (n - p) (n - p) β) =
      conj (typeWedgeIntegral hn hp hp α β) := by
  rw [typeWedgeIntegral_apply, typeWedgeIntegral_apply, coe_conjTypeEquiv, coe_conjTypeEquiv,
    cast_smoothForm_self, cast_smoothForm_self]
  have hwedge_conj : SmoothForm.wedgeWith
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α.1)
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β.1) =
      SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          α.1 β.1) := by
    ext x v
    simp [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_apply, map_mul]
  rw [hwedge_conj, ← SmoothForm.mapCoeff_cast, integralComplexTopForm_conj]

private def rawAeppliCocycleEval {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : BottChern.closedForms E M ℂ p q) :
    Aeppli.closedForms E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ where
  toFun β := typeWedgeIntegral hn hp hq α.1 β.1
  map_add' β₁ β₂ := LinearMap.map_add (typeWedgeIntegral hn hp hq α.1) β₁.1 β₂.1
  map_smul' c β := LinearMap.map_smul (typeWedgeIntegral hn hp hq α.1) c β.1

private def rawDolbeaultCocycleEval {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : Dolbeault.closedForms E M ℂ p q) :
    Dolbeault.closedForms E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ where
  toFun β := typeWedgeIntegral hn hp hq α.1 β.1
  map_add' β₁ β₂ := LinearMap.map_add (typeWedgeIntegral hn hp hq α.1) β₁.1 β₂.1
  map_smul' c β := LinearMap.map_smul (typeWedgeIntegral hn hp hq α.1) c β.1

variable [T2Space M]

private theorem integral_del_wedge_eq_zero {n k l : ℕ} (hn : finrank ℂ E = n)
    (hkl : k + 1 + l = 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkl
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          ((ofComplexManifold E M).del φ) ψ)) +
    ((-1 : ℝ) ^ k : ℂ) *
      integralComplexTopForm (complexTopOrientation E M hn)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
          (by omega : k + (l + 1) = 2 * n)
          (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
            φ ((ofComplexManifold E M).del ψ))) = 0 := by
  let J := ofComplexManifold E M
  have hleib := J.del_wedgeWith (μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_left_comm]) φ ψ
  have h0 := integralComplexTopForm_del_eq_zero hn (by omega : (k + l) + 1 = 2 * n)
    (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ ψ)
  rw [hleib, LinearEquiv.map_add, LinearEquiv.map_smul, SmoothForm.cast_cast, SmoothForm.cast_cast,
    integralComplexTopForm_add_of_compactSpace, integralComplexTopForm_smul_real,
    Complex.real_smul] at h0
  simpa using h0

private theorem integral_delBar_wedge_eq_zero {n k l : ℕ} (hn : finrank ℂ E = n)
    (hkl : k + 1 + l = 2 * n) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkl
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          ((ofComplexManifold E M).delBar φ) ψ)) +
    ((-1 : ℝ) ^ k : ℂ) *
      integralComplexTopForm (complexTopOrientation E M hn)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
          (by omega : k + (l + 1) = 2 * n)
          (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
            φ ((ofComplexManifold E M).delBar ψ))) = 0 := by
  let J := ofComplexManifold E M
  have hleib := J.delBar_wedgeWith (μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_left_comm]) φ ψ
  have h0 := integralComplexTopForm_delBar_eq_zero hn (by omega : (k + l) + 1 = 2 * n)
    (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ ψ)
  rw [hleib, LinearEquiv.map_add, LinearEquiv.map_smul, SmoothForm.cast_cast, SmoothForm.cast_cast,
    integralComplexTopForm_add_of_compactSpace, integralComplexTopForm_smul_real,
    Complex.real_smul] at h0
  simpa using h0

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem cast_wedgeWith_left {a b c d : ℕ} (hab : a = b) (hcd : b + c = d)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ a) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ c) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hcd
      (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab φ) ψ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : a + c = d)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ ψ) := by
  subst b; subst d; rfl

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private theorem cast_wedgeWith_right {a b c d : ℕ} (hbc : b = c) (had : a + c = d)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ a) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ b) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) had
      (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        φ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hbc ψ)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : a + b = d)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ ψ) := by
  subst c; subst d; rfl

/-- Bott–Chern coboundaries pair to `0` against Aeppli cocycles under `typeWedgeIntegral`. -/
theorem typeWedgeIntegral_eq_zero_of_bottChernExact_left {n p q : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q} (hα : α ∈ BottChern.exactForms E M ℂ p q)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)}
    (hβ : β ∈ Aeppli.closedForms E M ℂ (n - p) (n - q)) :
    typeWedgeIntegral hn hp hq α β = 0 := by
  cases p with
  | zero =>
    rw [BottChern.exactForms_zero_left, Submodule.mem_bot] at hα
    rw [hα, LinearMap.map_zero, LinearMap.zero_apply]
  | succ p =>
    cases q with
    | zero =>
      rw [BottChern.exactForms_zero_right, Submodule.mem_bot] at hα
      rw [hα, LinearMap.map_zero, LinearMap.zero_apply]
    | succ q =>
      obtain ⟨γ, rfl⟩ := (BottChern.mem_exactForms_succ_succ p q α).mp hα
      let J := ofComplexManifold E M
      have hβ_dd : J.delBar (J.del β.1) = 0 := by
        rw [delBar_del_ofComplexManifold, (Aeppli.mem_closedForms _ _ β).mp hβ, neg_zero]
      rw [typeWedgeIntegral_apply, coe_delDelBarType, cast_wedgeWith_left]
      have h1 := integral_del_wedge_eq_zero hn
        (by omega : (p + q + 1) + 1 + ((n - (p + 1)) + (n - (q + 1))) = 2 * n) (J.delBar γ.1) β.1
      have h2 := integral_delBar_wedge_eq_zero hn
        (by omega : (p + q) + 1 + (((n - (p + 1)) + (n - (q + 1))) + 1) = 2 * n) γ.1 (J.del β.1)
      rw [hβ_dd, LinearMap.map_zero, LinearEquiv.map_zero, integralComplexTopForm_zero,
        mul_zero, add_zero] at h2
      rw [h2, mul_zero, add_zero] at h1; exact h1

private theorem integral_wedge_delExact_right {n p q r s : ℕ}
    (hn : finrank ℂ E = n) (hdeg : (p + q) + (r + s) = 2 * n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hα_del : (ofComplexManifold E M).del α.1 = 0)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) r s}
    (hβ : β ∈ Aeppli.delExactForms E M ℂ r s) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hdeg
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          α.1 β.1)) = 0 := by
  cases r with
  | zero =>
    rw [Aeppli.delExactForms_zero, Submodule.mem_bot] at hβ
    rw [hβ, Submodule.coe_zero, map_zero, map_zero, integralComplexTopForm_zero]
  | succ r =>
    obtain ⟨μ, rfl⟩ := (Aeppli.mem_delExactForms_succ r s β).mp hβ
    rw [coe_delType, cast_wedgeWith_right]
    have h := integral_del_wedge_eq_zero hn (by omega : (p + q) + 1 + (r + s) = 2 * n) α.1 μ.1
    rw [hα_del, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
      integralComplexTopForm_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp : ((-1 : ℝ) ^ (p + q) : ℂ) ≠ 0)

private theorem integral_wedge_delBarExact_right {n p q r s : ℕ}
    (hn : finrank ℂ E = n) (hdeg : (p + q) + (r + s) = 2 * n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hα_delBar : (ofComplexManifold E M).delBar α.1 = 0)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) r s}
    (hβ : β ∈ Aeppli.delBarExactForms E M ℂ r s) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hdeg
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
          α.1 β.1)) = 0 := by
  cases s with
  | zero =>
    rw [Aeppli.delBarExactForms_zero, Submodule.mem_bot] at hβ
    rw [hβ, Submodule.coe_zero, map_zero, map_zero, integralComplexTopForm_zero]
  | succ s =>
    obtain ⟨ν, rfl⟩ := (Aeppli.mem_delBarExactForms_succ r s β).mp hβ
    rw [coe_delBarType]
    have h := integral_delBar_wedge_eq_zero hn (by omega : (p + q) + 1 + (r + s) = 2 * n) α.1 ν.1
    rw [hα_delBar, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
      integralComplexTopForm_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp : ((-1 : ℝ) ^ (p + q) : ℂ) ≠ 0)

/-- Bott–Chern cocycles pair to `0` against Aeppli coboundaries under `typeWedgeIntegral`. -/
theorem typeWedgeIntegral_eq_zero_of_aeppliExact_right {n p q : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hα : α ∈ BottChern.closedForms E M ℂ p q)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)}
    (hβ : β ∈ Aeppli.exactForms E M ℂ (n - p) (n - q)) :
    typeWedgeIntegral hn hp hq α β = 0 := by
  obtain ⟨hα_del, hα_delBar⟩ := (BottChern.mem_closedForms p q α).mp hα
  rw [Aeppli.exactForms_def, Submodule.mem_sup] at hβ
  obtain ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩ := hβ
  rw [LinearMap.map_add, typeWedgeIntegral_apply, typeWedgeIntegral_apply,
    integral_wedge_delExact_right hn _ hα_del hβ₁,
    integral_wedge_delBarExact_right hn _ hα_delBar hβ₂, add_zero]

/-- Dolbeault coboundaries pair to `0` against Dolbeault cocycles under `typeWedgeIntegral`. -/
theorem typeWedgeIntegral_eq_zero_of_dolbeaultExact_left {n p q : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q} (hα : α ∈ Dolbeault.exactForms E M ℂ p q)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)}
    (hβ : β ∈ Dolbeault.closedForms E M ℂ (n - p) (n - q)) :
    typeWedgeIntegral hn hp hq α β = 0 := by
  cases q with
  | zero =>
    rw [Dolbeault.exactForms_zero, Submodule.mem_bot] at hα
    rw [hα, LinearMap.map_zero, LinearMap.zero_apply]
  | succ q =>
    rw [← Aeppli.delBarExactForms_def] at hα
    obtain ⟨μ, rfl⟩ := (Aeppli.mem_delBarExactForms_succ p q α).mp hα
    have hβ0 : (ofComplexManifold E M).delBar β.1 = 0 := (Dolbeault.mem_closedForms _ _ β).mp hβ
    rw [typeWedgeIntegral_apply, coe_delBarType]
    have h := integral_delBar_wedge_eq_zero hn
      (by omega : (p + q) + 1 + ((n - p) + (n - (q + 1))) = 2 * n) μ.1 β.1
    rw [hβ0, LinearMap.map_zero, LinearEquiv.map_zero, integralComplexTopForm_zero,
      mul_zero, add_zero] at h; exact h

/-- Dolbeault cocycles pair to `0` against Dolbeault coboundaries under `typeWedgeIntegral`. -/
theorem typeWedgeIntegral_eq_zero_of_dolbeaultExact_right {n p q : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hα : α ∈ Dolbeault.closedForms E M ℂ p q)
    {β : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) (n - q)}
    (hβ : β ∈ Dolbeault.exactForms E M ℂ (n - p) (n - q)) :
    typeWedgeIntegral hn hp hq α β = 0 := by
  rw [← Aeppli.delBarExactForms_def] at hβ; rw [typeWedgeIntegral_apply]
  exact integral_wedge_delBarExact_right hn _ ((Dolbeault.mem_closedForms p q α).mp hα) hβ

private def cocycleAeppliFunctional {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : BottChern.closedForms E M ℂ p q) :
    aeppliCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ :=
  LinearMap.liftOfSurjective
    (f := aeppliCohomology.mk (E := E) (M := M) (F := ℂ) (n - p) (n - q))
    (aeppliCohomology.mk_surjective (n - p) (n - q))
    ⟨rawAeppliCocycleEval hn hp hq α, fun β hβ ↦ by
      rw [LinearMap.mem_ker, aeppliCohomology.mk_eq_zero_iff] at hβ
      exact typeWedgeIntegral_eq_zero_of_aeppliExact_right hn hp hq α.2 hβ⟩

private theorem cocycleAeppliFunctional_mk {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α : BottChern.closedForms E M ℂ p q)
    (β : Aeppli.closedForms E M ℂ (n - p) (n - q)) :
    cocycleAeppliFunctional hn hp hq α (aeppliCohomology.mk (n - p) (n - q) β) =
      typeWedgeIntegral hn hp hq α.1 β.1 :=
  LinearMap.equivOfSurjective_apply _ _

private def bottChernCocycleAeppliPairing {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) :
    BottChern.closedForms E M ℂ p q →ₗ[ℂ] aeppliCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ where
  toFun := cocycleAeppliFunctional hn hp hq
  map_add' α₁ α₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨β, rfl⟩ := aeppliCohomology.mk_surjective (n - p) (n - q) y
    rw [LinearMap.add_apply, cocycleAeppliFunctional_mk, cocycleAeppliFunctional_mk,
      cocycleAeppliFunctional_mk, Submodule.coe_add, LinearMap.map_add, LinearMap.add_apply]
  map_smul' c α := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨β, rfl⟩ := aeppliCohomology.mk_surjective (n - p) (n - q) y
    rw [LinearMap.smul_apply, cocycleAeppliFunctional_mk, cocycleAeppliFunctional_mk,
      Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- **Metric-independent Bott–Chern/Aeppli wedge pairing**
`H^{p, q}_BC(M; ℂ) × H^{n - p, n - q}_A(M; ℂ) → ℂ` on a compact Hausdorff complex `n`-manifold. -/
def bottChernAeppliPairing {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    bottChernCohomology E M ℂ p q →ₗ[ℂ]
      aeppliCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ :=
  LinearMap.liftOfSurjective (f := bottChernCohomology.mk (E := E) (M := M) (F := ℂ) p q)
    (bottChernCohomology.mk_surjective p q)
    ⟨bottChernCocycleAeppliPairing hn hp hq, fun α hα ↦ by
      rw [LinearMap.mem_ker, bottChernCohomology.mk_eq_zero_iff] at hα
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨β, rfl⟩ := aeppliCohomology.mk_surjective (n - p) (n - q) y
      change cocycleAeppliFunctional hn hp hq α (aeppliCohomology.mk (n - p) (n - q) β) = 0
      rw [cocycleAeppliFunctional_mk]
      exact typeWedgeIntegral_eq_zero_of_bottChernExact_left hn hp hq hα β.2⟩

private theorem bottChernAeppliPairing_mk_aux {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α : BottChern.closedForms E M ℂ p q) :
    bottChernAeppliPairing hn hp hq (bottChernCohomology.mk p q α) =
      cocycleAeppliFunctional hn hp hq α :=
  LinearMap.equivOfSurjective_apply _ _

/-- Evaluation of `HermitianManifold.bottChernAeppliPairing` on Bott–Chern and Aeppli cocycle
representatives. -/
@[simp, grind =]
theorem bottChernAeppliPairing_mk {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : BottChern.closedForms E M ℂ p q) (β : Aeppli.closedForms E M ℂ (n - p) (n - q)) :
    bottChernAeppliPairing hn hp hq (bottChernCohomology.mk p q α)
        (aeppliCohomology.mk (n - p) (n - q) β) =
      typeWedgeIntegral hn hp hq α.1 β.1 := by
  rw [bottChernAeppliPairing_mk_aux, cocycleAeppliFunctional_mk]

private def cocycleDolbeaultFunctional {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α : Dolbeault.closedForms E M ℂ p q) :
    dolbeaultCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ :=
  LinearMap.liftOfSurjective
    (f := dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) (n - p) (n - q))
    (dolbeaultCohomology.mk_surjective (n - p) (n - q))
    ⟨rawDolbeaultCocycleEval hn hp hq α, fun β hβ ↦ by
      rw [LinearMap.mem_ker, dolbeaultCohomology.mk_eq_zero_iff] at hβ
      exact typeWedgeIntegral_eq_zero_of_dolbeaultExact_right hn hp hq α.2 hβ⟩

private theorem cocycleDolbeaultFunctional_mk {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α : Dolbeault.closedForms E M ℂ p q)
    (β : Dolbeault.closedForms E M ℂ (n - p) (n - q)) :
    cocycleDolbeaultFunctional hn hp hq α (dolbeaultCohomology.mk (n - p) (n - q) β) =
      typeWedgeIntegral hn hp hq α.1 β.1 :=
  LinearMap.equivOfSurjective_apply _ _

private def dolbeaultCocycleSerrePairing {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) :
    Dolbeault.closedForms E M ℂ p q →ₗ[ℂ]
      dolbeaultCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ where
  toFun := cocycleDolbeaultFunctional hn hp hq
  map_add' α₁ α₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨β, rfl⟩ := dolbeaultCohomology.mk_surjective (n - p) (n - q) y
    rw [LinearMap.add_apply, cocycleDolbeaultFunctional_mk, cocycleDolbeaultFunctional_mk,
      cocycleDolbeaultFunctional_mk, Submodule.coe_add, LinearMap.map_add, LinearMap.add_apply]
  map_smul' c α := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨β, rfl⟩ := dolbeaultCohomology.mk_surjective (n - p) (n - q) y
    rw [LinearMap.smul_apply, cocycleDolbeaultFunctional_mk, cocycleDolbeaultFunctional_mk,
      Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- **Dolbeault–Serre wedge pairing**
`H^{p, q}_{∂̄}(M; ℂ) × H^{n - p, n - q}_{∂̄}(M; ℂ) → ℂ` on a compact Hausdorff complex
`n`-manifold. -/
def dolbeaultSerrePairing {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    dolbeaultCohomology E M ℂ p q →ₗ[ℂ]
      dolbeaultCohomology E M ℂ (n - p) (n - q) →ₗ[ℂ] ℂ :=
  LinearMap.liftOfSurjective (f := dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) p q)
    (dolbeaultCohomology.mk_surjective p q)
    ⟨dolbeaultCocycleSerrePairing hn hp hq, fun α hα ↦ by
      rw [LinearMap.mem_ker, dolbeaultCohomology.mk_eq_zero_iff] at hα
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨β, rfl⟩ := dolbeaultCohomology.mk_surjective (n - p) (n - q) y
      change cocycleDolbeaultFunctional hn hp hq α (dolbeaultCohomology.mk (n - p) (n - q) β) = 0
      rw [cocycleDolbeaultFunctional_mk]
      exact typeWedgeIntegral_eq_zero_of_dolbeaultExact_left hn hp hq hα β.2⟩

private theorem dolbeaultSerrePairing_mk_aux {n p q : ℕ} (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (α : Dolbeault.closedForms E M ℂ p q) :
    dolbeaultSerrePairing hn hp hq (dolbeaultCohomology.mk p q α) =
      cocycleDolbeaultFunctional hn hp hq α :=
  LinearMap.equivOfSurjective_apply _ _

/-- Evaluation of `HermitianManifold.dolbeaultSerrePairing` on Dolbeault cocycle
representatives. -/
@[simp, grind =]
theorem dolbeaultSerrePairing_mk {n p q : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (α : Dolbeault.closedForms E M ℂ p q) (β : Dolbeault.closedForms E M ℂ (n - p) (n - q)) :
    dolbeaultSerrePairing hn hp hq (dolbeaultCohomology.mk p q α)
        (dolbeaultCohomology.mk (n - p) (n - q) β) =
      typeWedgeIntegral hn hp hq α.1 β.1 := by
  rw [dolbeaultSerrePairing_mk_aux, cocycleDolbeaultFunctional_mk]

/-- **Comparison compatibility** between the Bott–Chern/Aeppli pairing and the Dolbeault–Serre
pairing: `⟨x, toAeppli y⟩_{BC, A} = ⟨toDolbeault x, y⟩_{∂̄}`. -/
theorem bottChernAeppliPairing_toAeppli_eq_dolbeaultSerrePairing {n p q : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (x : bottChernCohomology E M ℂ p q) (y : dolbeaultCohomology E M ℂ (n - p) (n - q)) :
    bottChernAeppliPairing hn hp hq x (dolbeaultCohomology.toAeppli (n - p) (n - q) y) =
      dolbeaultSerrePairing hn hp hq (bottChernCohomology.toDolbeault p q x) y := by
  obtain ⟨α, rfl⟩ := bottChernCohomology.mk_surjective p q x
  obtain ⟨β, rfl⟩ := dolbeaultCohomology.mk_surjective (n - p) (n - q) y
  rw [dolbeaultCohomology.toAeppli_mk, bottChernCohomology.toDolbeault_mk,
    bottChernAeppliPairing_mk, dolbeaultSerrePairing_mk]
  rfl

/-- Conjugation equivariance of `HermitianManifold.bottChernAeppliPairing` on `(p, p)` and
`(n - p, n - p)` classes. -/
theorem bottChernAeppliPairing_conjEquiv_diag {n p : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n)
    (x : bottChernCohomology E M ℂ p p) (y : aeppliCohomology E M ℂ (n - p) (n - p)) :
    bottChernAeppliPairing hn hp hp (bottChernCohomology.conjEquiv p p x)
        (aeppliCohomology.conjEquiv (n - p) (n - p) y) =
      conj (bottChernAeppliPairing hn hp hp x y) := by
  obtain ⟨α, rfl⟩ := bottChernCohomology.mk_surjective p p x
  obtain ⟨β, rfl⟩ := aeppliCohomology.mk_surjective (n - p) (n - p) y
  rw [bottChernCohomology.conjEquiv_mk, aeppliCohomology.conjEquiv_mk,
    bottChernAeppliPairing_mk, bottChernAeppliPairing_mk,
    BottChern.coe_closedFormsConjEquiv, Aeppli.coe_closedFormsConjEquiv]
  exact typeWedgeIntegral_conjTypeEquiv_diag hn hp α.1 β.1

/-- On conjugation-fixed real `(p, p)` Bott–Chern and `(n - p, n - p)` Aeppli classes, the complex
pairing takes real values (`im = 0`). -/
theorem im_bottChernAeppliPairing_realSubspace_eq_zero {n p : ℕ}
    (hn : finrank ℂ E = n) (hp : p ≤ n)
    (x : bottChernCohomology.realSubspace E M p)
    (y : aeppliCohomology.realSubspace E M (n - p)) :
    (bottChernAeppliPairing hn hp hp x.1 y.1).im = 0 := by
  have hx := (bottChernCohomology.mem_realSubspace_iff p x.1).mp x.2
  have hy := (aeppliCohomology.mem_realSubspace_iff (n - p) y.1).mp y.2
  have hconj := bottChernAeppliPairing_conjEquiv_diag hn hp x.1 y.1
  rw [hx, hy] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- **Real `(p, p)` Bott–Chern/Aeppli pairing**
`H^{p, p}_BC(M; ℝ) × H^{n - p, n - p}_A(M; ℝ) → ℝ`. -/
def bottChernAeppliRealPairing {n p : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n) :
    bottChernCohomology.realSubspace E M p →ₗ[ℝ]
      aeppliCohomology.realSubspace E M (n - p) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun y := (bottChernAeppliPairing hn hp hp x.1 y.1).re
      map_add' y₁ y₂ := by simp [map_add]
      map_smul' r y := by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul]
        rw [LinearMap.map_smul_of_tower, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  map_add' x₁ x₂ := by ext y; simp [map_add]
  map_smul' r x := by
    ext y
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Real-part evaluation formula for `HermitianManifold.bottChernAeppliRealPairing`. -/
theorem bottChernAeppliRealPairing_apply {n p : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n)
    (x : bottChernCohomology.realSubspace E M p)
    (y : aeppliCohomology.realSubspace E M (n - p)) :
    bottChernAeppliRealPairing hn hp x y = (bottChernAeppliPairing hn hp hp x.1 y.1).re := by rfl

/-- Complexifying `HermitianManifold.bottChernAeppliRealPairing` recovers
`HermitianManifold.bottChernAeppliPairing` on real `(p, p)` classes. -/
@[simp, grind =]
theorem ofReal_bottChernAeppliRealPairing {n p : ℕ} (hn : finrank ℂ E = n) (hp : p ≤ n)
    (x : bottChernCohomology.realSubspace E M p)
    (y : aeppliCohomology.realSubspace E M (n - p)) :
    (bottChernAeppliRealPairing hn hp x y : ℂ) = bottChernAeppliPairing hn hp hp x.1 y.1 :=
  Complex.ext rfl (im_bottChernAeppliPairing_realSubspace_eq_zero hn hp x y).symm

end WedgePairings

/-! ### 4. Kähler curve pairing positivity and Riemann sphere evaluation -/

section KahlerCurveNonVacuity

open SmoothAlmostComplexStructure

private def constOneSmoothMap {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun _ ↦ 1, contMDiff_const⟩

private def unitTypeZeroForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 0 :=
  ⟨SmoothForm.ofFunction constOneSmoothMap,
    ((ofComplexManifold E M).mem_typeForms 0 0 _).mpr (SmoothForm.isOfType_zero_zero _ _)⟩

private theorem coe_unitTypeZeroForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    (unitTypeZeroForm (E := E) (M := M)).1 = SmoothForm.ofFunction constOneSmoothMap := rfl

@[simp]
private theorem unitTypeZeroForm_eval {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (x : M) (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
    (unitTypeZeroForm (E := E) (M := M)).1.1 x v = 1 := by
  rw [coe_unitTypeZeroForm, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl

private theorem mextDerivₗ_unitTypeZeroForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    mextDerivₗ 𝓘(ℝ, E) 0 (unitTypeZeroForm (E := E) (M := M)).1 = 0 := by
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [mextDerivₗ_apply, coe_unitTypeZeroForm, SmoothForm.coe_ofFunction, hv,
    mextDeriv_ofFunction_apply]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun _ : M ↦ (1 : ℂ)) x (v 0) = 0
  rw [mfderiv_const, zero_apply]

private def unitBottChernCocycle {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    BottChern.closedForms E M ℂ 0 0 :=
  ⟨unitTypeZeroForm, (BottChern.mem_closedForms 0 0 _).mpr
    ⟨by rw [(SmoothForm.isOfType_zero_zero _ _).del_eq, mextDerivₗ_unitTypeZeroForm, map_zero],
      by rw [(SmoothForm.isOfType_zero_zero _ _).delBar_eq, mextDerivₗ_unitTypeZeroForm,
        map_zero]⟩⟩

private theorem conjTypeEquiv_unitTypeZeroForm {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    conjTypeEquiv 0 0 (unitTypeZeroForm (E := E) (M := M)) = unitTypeZeroForm := by
  apply Subtype.ext; rw [coe_conjTypeEquiv, cast_smoothForm_self]
  ext x v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- **Kähler curve pairing positivity**: on any compact nonempty Hausdorff complex curve `M`
(`finrank ℂ E = 1`) carrying a Kähler `2`-form `σ`, the oriented real integral `∫_M σ` is strictly
positive, and the unit `(0, 0)` class and Kähler `(1, 1)` class pair to `∫_M σ > 0` under
`bottChernAeppliRealPairing` (in both `(0, 0) × (1, 1)` and `(1, 1) × (0, 0)`), hence to a nonzero
complex scalar under `bottChernAeppliPairing` and `dolbeaultSerrePairing`. -/
theorem exists_pos_cohomologyPairings_of_isKahler_curve {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (hn : finrank ℂ E = 1) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    0 < integralTopForm (complexTopOrientation E M hn) σ.1 ∧
    ∃ (c₀ : bottChernCohomology.realSubspace E M 0)
      (a₁ : aeppliCohomology.realSubspace E M (1 - 0))
      (c₁ : bottChernCohomology.realSubspace E M 1)
      (a₀ : aeppliCohomology.realSubspace E M (1 - 1)),
      bottChernAeppliRealPairing hn (Nat.zero_le 1) c₀ a₁ =
        integralTopForm (complexTopOrientation E M hn) σ.1 ∧
      bottChernAeppliRealPairing hn (le_refl 1) c₁ a₀ =
        integralTopForm (complexTopOrientation E M hn) σ.1 ∧
      bottChernAeppliPairing hn (Nat.zero_le 1) (Nat.zero_le 1) c₀.1 a₁.1 ≠ 0 ∧
      dolbeaultSerrePairing hn (Nat.zero_le 1) (Nat.zero_le 1)
        (bottChernCohomology.toDolbeault 0 0 c₀.1)
        (bottChernCohomology.toDolbeault 1 1 c₁.1) ≠ 0 := by
  obtain ⟨_, hstrict⟩ := (SmoothTwoForm.isKahler_iff_isClosed_and_isStrictlyPosPPFormOn σ).mp hσ
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hpos_int : 0 < integralTopForm (complexTopOrientation E M hn) σ.1 := by
    have hmp := integralTopForm_mpullback_pos_of_isStrictlyPosPPFormOn
      (EN := E) (EM := E) (N := M) (M := M) hn (le_refl 1) contMDiff_id
      (isPseudoholomorphic_id _) hstrict (mem_univ x₀)
      (by rw [mfderiv_id]; exact Function.injective_id)
    rwa [SmoothForm.mpullback_id] at hmp
  let ηC : SmoothForm 𝓘(ℝ, E) M ℂ 2 := SmoothForm.mapCoeff Complex.ofRealCLM σ
  have hη_type : ηC.IsOfType (ofComplexManifold E M) 1 1 := hstrict.1.isOfType
  let ηType : (ofComplexManifold E M).typeForms (F := ℂ) 1 1 :=
    ⟨ηC, ((ofComplexManifold E M).mem_typeForms 1 1 ηC).mpr hη_type⟩
  let ηBC_coc : BottChern.closedForms E M ℂ 1 1 :=
    ⟨ηType, (BottChern.mem_closedForms 1 1 ηType).mpr
      ⟨hη_type.del.eq_zero_of_finrank_lt_left (by omega),
        hη_type.delBar.eq_zero_of_finrank_lt_right (by omega)⟩⟩
  have hη_conj : conjTypeEquiv 1 1 ηType = ηType := by
    apply Subtype.ext; rw [coe_conjTypeEquiv, cast_smoothForm_self]
    ext x v; simp [ηType, ηC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  let c₀ : bottChernCohomology.realSubspace E M 0 :=
    ⟨bottChernCohomology.mk 0 0 unitBottChernCocycle, by
      rw [bottChernCohomology.mem_realSubspace_iff, bottChernCohomology.conjEquiv_mk]
      exact congrArg _ (Subtype.ext ((BottChern.coe_closedFormsConjEquiv 0 0 _).trans
        conjTypeEquiv_unitTypeZeroForm))⟩
  let c₁ : bottChernCohomology.realSubspace E M 1 :=
    ⟨bottChernCohomology.mk 1 1 ηBC_coc, by
      rw [bottChernCohomology.mem_realSubspace_iff, bottChernCohomology.conjEquiv_mk]
      exact congrArg _ (Subtype.ext ((BottChern.coe_closedFormsConjEquiv 1 1 _).trans hη_conj))⟩
  let a₁ : aeppliCohomology.realSubspace E M (1 - 0) :=
    ⟨bottChernCohomology.toAeppli 1 1 c₁.1, by
      rw [aeppliCohomology.mem_realSubspace_iff, bottChernCohomology.toAeppli_mk,
        aeppliCohomology.conjEquiv_mk]
      exact congrArg _ (Subtype.ext ((Aeppli.coe_closedFormsConjEquiv 1 1 _).trans hη_conj))⟩
  let a₀ : aeppliCohomology.realSubspace E M (1 - 1) :=
    ⟨bottChernCohomology.toAeppli 0 0 c₀.1, by
      rw [aeppliCohomology.mem_realSubspace_iff, bottChernCohomology.toAeppli_mk,
        aeppliCohomology.conjEquiv_mk]
      exact congrArg _ (Subtype.ext ((Aeppli.coe_closedFormsConjEquiv 0 0 _).trans
        conjTypeEquiv_unitTypeZeroForm))⟩
  have hint_ηC : integralComplexTopForm (complexTopOrientation E M hn) ηC =
      (integralTopForm (complexTopOrientation E M hn) σ.1 : ℂ) := by
    have hre_η : SmoothForm.mapCoeff Complex.reCLM ηC = σ := by
      ext x v; simp [ηC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    have him_η : SmoothForm.mapCoeff Complex.imCLM ηC = 0 := by
      ext x v; simp [ηC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    apply Complex.ext
    · rw [re_integralComplexTopForm, hre_η, Complex.ofReal_re]
    · rw [im_integralComplexTopForm, him_η, Submodule.coe_zero, integralTopForm_zero,
        Complex.ofReal_im]
  have hwedge_left : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
      (by omega : (0 + 0) + ((1 - 0) + (1 - 0)) = 2 * 1)
      (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (unitTypeZeroForm (E := E) (M := M)).1 ηC) = ηC := by
    have hcast : ∀ {a b : ℕ} (hab : a = b) (φ : SmoothForm 𝓘(ℝ, E) M ℂ a)
        (x : M) (v : Fin b → TangentSpace 𝓘(ℝ, E) x),
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab φ).1 x v =
          φ.1 x (v ∘ Fin.cast hab) := by intro a b hab φ x v; subst hab; rfl
    ext x v; rw [hcast, SmoothForm.wedgeWith_comm _ (fun a b ↦ mul_comm a b)]; simp
  have hwedge_right : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ)
      (by omega : (1 + 1) + ((1 - 1) + (1 - 1)) = 2 * 1)
      (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ηC (unitTypeZeroForm (E := E) (M := M)).1) = ηC := by
    rw [cast_smoothForm_self]; ext x v; simp
  have hpair01 : bottChernAeppliPairing hn (Nat.zero_le 1) (Nat.zero_le 1) c₀.1 a₁.1 =
      (integralTopForm (complexTopOrientation E M hn) σ.1 : ℂ) := by
    dsimp only [c₀, c₁, a₁]
    rw [bottChernCohomology.toAeppli_mk, bottChernAeppliPairing_mk, typeWedgeIntegral_apply]
    exact (congrArg _ hwedge_left).trans hint_ηC
  have hpair10 : bottChernAeppliPairing hn (le_refl 1) (le_refl 1) c₁.1 a₀.1 =
      (integralTopForm (complexTopOrientation E M hn) σ.1 : ℂ) := by
    dsimp only [c₀, c₁, a₀]
    rw [bottChernCohomology.toAeppli_mk, bottChernAeppliPairing_mk, typeWedgeIntegral_apply]
    exact (congrArg _ hwedge_right).trans hint_ηC
  have hne : (integralTopForm (complexTopOrientation E M hn) σ.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos_int.ne'
  refine ⟨hpos_int, c₀, a₁, c₁, a₀, ?_, ?_, hpair01.symm ▸ hne, ?_⟩
  · rw [bottChernAeppliRealPairing_apply, hpair01, Complex.ofReal_re]
  · rw [bottChernAeppliRealPairing_apply, hpair10, Complex.ofReal_re]
  · rw [← bottChernAeppliPairing_toAeppli_eq_dolbeaultSerrePairing]
    have ha₁_eq : dolbeaultCohomology.toAeppli 1 1 (bottChernCohomology.toDolbeault 1 1 c₁.1) =
        a₁.1 := by
      dsimp only [c₁, a₁]; rw [bottChernCohomology.toDolbeault_mk,
        dolbeaultCohomology.toAeppli_mk, bottChernCohomology.toAeppli_mk]; rfl
    rw [ha₁_eq, hpair01]; exact hne

/-- **Unconditional Riemann sphere non-vacuity**: on the compact Riemann sphere `OnePoint ℂ`
(`finrank ℂ ℂ = 1`) equipped with the Fubini–Study Kähler form `OnePoint.fubiniStudyForm`, the
pairings `bottChernAeppliRealPairing`, `bottChernAeppliPairing`, and `dolbeaultSerrePairing` all
evaluate to strictly positive / nonzero values. -/
theorem exists_pos_cohomologyPairings_onePoint :
    ∃ (hn : finrank ℂ ℂ = 1)
      (c₀ : bottChernCohomology.realSubspace ℂ (OnePoint ℂ) 0)
      (a₁ : aeppliCohomology.realSubspace ℂ (OnePoint ℂ) (1 - 0))
      (c₁ : bottChernCohomology.realSubspace ℂ (OnePoint ℂ) 1)
      (a₀ : aeppliCohomology.realSubspace ℂ (OnePoint ℂ) (1 - 1)),
      0 < bottChernAeppliRealPairing hn (Nat.zero_le 1) c₀ a₁ ∧
      0 < bottChernAeppliRealPairing hn (le_refl 1) c₁ a₀ ∧
      bottChernAeppliPairing hn (Nat.zero_le 1) (Nat.zero_le 1) c₀.1 a₁.1 ≠ 0 ∧
      dolbeaultSerrePairing hn (Nat.zero_le 1) (Nat.zero_le 1)
        (bottChernCohomology.toDolbeault 0 0 c₀.1)
        (bottChernCohomology.toDolbeault 1 1 c₁.1) ≠ 0 := by
  have hn : finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hFS : OnePoint.fubiniStudyForm.IsKahler ℂ :=
    SmoothTwoForm.isKahler_iff.mpr
      ⟨OnePoint.isSymplectic_fubiniStudyForm.isClosed, OnePoint.compatible_fubiniStudyForm⟩
  obtain ⟨hpos, c₀, a₁, c₁, a₀, hr01, hr10, hbc, hdol⟩ :=
    exists_pos_cohomologyPairings_of_isKahler_curve hn hFS
  exact ⟨hn, c₀, a₁, c₁, a₀, hr01 ▸ hpos, hr10 ▸ hpos, hbc, hdol⟩

end KahlerCurveNonVacuity

end HermitianManifold
