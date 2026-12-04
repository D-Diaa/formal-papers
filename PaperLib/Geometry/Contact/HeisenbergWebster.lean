/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.WebsterHodge

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Standard Heisenberg–Webster Model and Hypothesis-Sharpness Witnesses

Concrete instantiation of compatible contact endomorphisms, the Webster Riemannian metric,
geodesic Reeb flow, and three-dimensional Hodge duality on `(ℝ × ℝ × ℝ, dz - x dy)`, together with
hypothesis-sharpness counterexamples, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Standard Heisenberg–Webster model**: `ContactGeometry.standardContactEndo` on
   `ℝ × ℝ × ℝ` with `TauCeti.standardContactForm`, inducing the left-invariant Heisenberg metric on
   `ContactGeometry.StandardWebsterManifold` (`v₁ w₁ + v₂ w₂ + (v₃ - x v₂)(w₃ - x w₂)`),
   self-parallel Reeb field `∇_R R = 0`, and `d*(dα) = α ≠ 0`.
2. **Sharpness counterexamples**:
   - `-standardContactEndo` satisfies the algebraic identities of `IsCompatibleContactEndo` yet
     fails horizontal taming positivity (`not_isCompatibleContactEndo_neg_standardContactEndo`).
   - On flat Euclidean `EuclideanSpace ℝ (Fin 3)`, the rescaled contact form
     `expZContactForm = exp(p₂) • (dp₂ - p₀ dp₁)` violates metric duality with `R_β` and satisfies
     `(∇_{R_β} R_β)(0) ≠ 0` (`leviCivitaConnection_expZContactForm_reeb_ne_zero`).

## Main definitions

* `ContactGeometry.standardContactEndo`: the standard compatible contact endomorphism on
  `(ℝ × ℝ × ℝ, dz - x dy)`.
* `ContactGeometry.StandardWebsterManifold`: the `3`-dimensional Heisenberg–Webster Riemannian
  manifold on `ℝ × ℝ × ℝ`.
* `ContactGeometry.expZContactForm`: the rescaled contact form `exp(p₂) • (dp₂ - p₀ dp₁)` on
  `EuclideanSpace ℝ (Fin 3)`.

## Main results

* `ContactGeometry.standardContactEndo_def`, `ContactGeometry.standardContactEndo_apply`,
  `ContactGeometry.isCompatibleContactEndo_standardContactEndo`,
  `ContactGeometry.standardWebsterMetric_inner`: coordinate formulas, compatibility, and explicit
  Heisenberg inner product.
* `ContactGeometry.leviCivitaConnection_standardWebsterReeb_self_eq_zero`,
  `ContactGeometry.codifferential_mextDeriv_standardWebsterAlpha`,
  `ContactGeometry.codifferential_mextDeriv_standardWebsterAlpha_ne_zero`: geodesic Reeb flow and
  three-dimensional codifferential witness `d*(dα) = α ≠ 0`.
* `ContactGeometry.not_isCompatibleContactEndo_neg_standardContactEndo`,
  `ContactGeometry.expZContactForm_apply`, `ContactGeometry.isContactForm_expZContactForm`,
  `ContactGeometry.reebVectorField_expZContactForm`,
  `ContactGeometry.leviCivitaConnection_expZContactForm_reeb_ne_zero`: sharpness of horizontal
  positivity and metric duality.

## References

* S. M. Webster, *Pseudo-Hermitian structures on a real hypersurface*, J. Differential Geom. 13
  (1978), 25–41, `doi:10.4310/jdg/1214434345`.
* M. Rumin, *Formes différentielles sur les variétés de contact*, J. Differential Geom. 39 (1994),
  281–330, `doi:10.4310/jdg/1214454873`.
* S. Dragomir and G. Tomassini, *Differential Geometry and Analysis on CR Manifolds*, Progress in
  Mathematics 246, Birkhäuser, 2006, `doi:10.1007/0-8176-4483-0`.
* D. E. Blair, *Riemannian Geometry of Contact and Symplectic Manifolds*, 2nd ed., Progress in
  Mathematics 203, Birkhäuser, 2010, `doi:10.1007/978-0-8176-4959-3`.

## Tags

contact geometry, Heisenberg group, Webster metric, Reeb vector field, Hodge star
-/

public section

noncomputable section

open Bundle CovariantDerivative Module Set VectorField
open scoped ContDiff Manifold Topology

namespace ContactGeometry

open TauCeti TauCeti.Manifold TauCeti.SmoothForm

section StandardWitnesses

private abbrev R3 := ℝ × ℝ × ℝ

private def smulRightEndoSection {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (η : ContMDiffSection I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun x := (η x).smulRight (X x)
  contMDiff_toFun x := by
    apply (TauCeti.contMDiffAt_hom_bundle_iff _ x).2
    intro v
    have hp : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
        (TotalSpace.proj : TangentBundle I M → M) ⟨x, v⟩ := contMDiffAt_proj (TangentSpace I)
    have hηp : ContMDiffAt (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : TangentBundle I M ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M ℝ y)
            q.proj (η q.proj)) ⟨x, v⟩ :=
      η.contMDiff.contMDiffAt.comp (⟨x, v⟩ : TangentBundle I M) hp
    have hηq := hηp.clm_bundle_apply (contMDiffAt_id (I := I.prod 𝓘(ℝ, E)))
    exact (contMDiffAt_totalSpace_iff.mp hηq).2.smul_totalSpace
      (hX.contMDiffAt.comp (⟨x, v⟩ : TangentBundle I M) hp)

private def stdDxForm : SmoothForm 𝓘(ℝ, R3) R3 ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

private def stdDyForm : SmoothForm 𝓘(ℝ, R3) R3 ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private abbrev stdE₁ (p : R3) : TangentSpace 𝓘(ℝ, R3) p :=
  (NormedSpace.fromTangentSpace p).symm ((1, 0, 0) : R3)

private abbrev stdE₂ (p : R3) : TangentSpace 𝓘(ℝ, R3) p :=
  (NormedSpace.fromTangentSpace p).symm ((0, 1, p.1) : R3)

private theorem contMDiff_stdE₁ : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% stdE₁) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (contDiff_const (c := ((1, 0, 0) : R3)))

private theorem contMDiff_stdE₂ : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% stdE₂) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (show ContDiff ℝ ∞ fun p : R3 ↦ ((0 : ℝ), (1 : ℝ), p.1) by fun_prop)

/-- The standard compatible contact endomorphism section on `(ℝ × ℝ × ℝ, dz - x dy)`, sending
`v = (v₁, v₂, v₃)` at `p = (x, y, z)` to `(v₂, -v₁, -x v₁)`. -/
def standardContactEndo :
    ContMDiffSection 𝓘(ℝ, ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ ↦
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  smulRightEndoSection (degreeOneEquiv stdDyForm) contMDiff_stdE₁ -
    smulRightEndoSection (degreeOneEquiv stdDxForm) contMDiff_stdE₂

/-- Coordinate evaluation of `standardContactEndo` via `NormedSpace.fromTangentSpace`. -/
theorem standardContactEndo_def (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    NormedSpace.fromTangentSpace p (standardContactEndo p v) =
      ((NormedSpace.fromTangentSpace p v).2.1,
        -(NormedSpace.fromTangentSpace p v).1,
        -p.1 * (NormedSpace.fromTangentSpace p v).1) := by
  let u : R3 := NormedSpace.fromTangentSpace p v
  have hdx : degreeOneEquiv stdDxForm p v = u.1 := by
    rw [degreeOneEquiv_apply_apply_vec, stdDxForm, SmoothForm.const_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rfl
  have hdy : degreeOneEquiv stdDyForm p v = u.2.1 := by
    rw [degreeOneEquiv_apply_apply_vec, stdDyForm, SmoothForm.const_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rfl
  change NormedSpace.fromTangentSpace p
    ((degreeOneEquiv stdDyForm p v) • stdE₁ p - (degreeOneEquiv stdDxForm p v) • stdE₂ p) =
    (u.2.1, -u.1, -p.1 * u.1)
  rw [hdx, hdy, map_sub, map_smul, map_smul, stdE₁, stdE₂,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp [mul_comm]

@[simp, grind =]
theorem standardContactEndo_apply (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    standardContactEndo p v =
      (NormedSpace.fromTangentSpace p).symm
        ((NormedSpace.fromTangentSpace p v).2.1,
          -(NormedSpace.fromTangentSpace p v).1,
          -p.1 * (NormedSpace.fromTangentSpace p v).1) := by
  apply (NormedSpace.fromTangentSpace p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, standardContactEndo_def]

/-- Positive witness: `standardContactEndo` is a compatible contact endomorphism for
`TauCeti.standardContactForm` (`dz - x dy`) on `ℝ × ℝ × ℝ`. -/
theorem isCompatibleContactEndo_standardContactEndo :
    IsCompatibleContactEndo standardContactForm standardContactEndo where
  φ_reeb p := by
    apply (NormedSpace.fromTangentSpace p).injective
    rw [standardContactEndo_def, map_zero, reebVectorField_standardContactForm,
      NormedSpace.fromTangentSpace_apply, standardReebField_apply]
    ext <;> simp
  φ_apply_φ p v := by
    let u : R3 := NormedSpace.fromTangentSpace p v
    have hαv : standardContactForm.1 p ![v] = u.2.2 - p.1 * u.2.1 :=
      standardContactForm_apply p v
    apply (NormedSpace.fromTangentSpace p).injective
    rw [standardContactEndo_def, standardContactEndo_def, map_add, map_neg, map_smul,
      hαv, reebVectorField_standardContactForm,
      NormedSpace.fromTangentSpace_apply p (standardReebField p), standardReebField_apply]
    change (-u.1, -u.2.1, -p.1 * u.2.1) = -u + (u.2.2 - p.1 * u.2.1) • ((0, 0, 1) : R3)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    change -p.1 * u.2.1 = -u.2.2 + (u.2.2 - p.1 * u.2.1) * 1
    ring
  mextDeriv_φ_φ p u v := by
    let u' : R3 := NormedSpace.fromTangentSpace p u
    let v' : R3 := NormedSpace.fromTangentSpace p v
    rw [mextDeriv_standardContactForm_apply, mextDeriv_standardContactForm_apply,
      standardContactEndo_apply, standardContactEndo_apply]
    change v'.2.1 * (-u'.1) - u'.2.1 * (-v'.1) = v'.1 * u'.2.1 - u'.1 * v'.2.1
    ring
  pos_mextDeriv_φ p v hv hne := by
    let v' : R3 := NormedSpace.fromTangentSpace p v
    rw [mem_kerDistribution, standardContactForm_apply, sub_eq_zero] at hv
    rw [mextDeriv_standardContactForm_apply, standardContactEndo_apply]
    change 0 < v'.2.1 * v'.2.1 - v'.1 * (-v'.1)
    have hv'_ne : v' ≠ 0 := fun h ↦ hne ((NormedSpace.fromTangentSpace p).injective
      (h.trans (map_zero _).symm))
    have hne_hor : v'.1 ≠ 0 ∨ v'.2.1 ≠ 0 := by
      rw [← not_and_or]
      rintro ⟨h1, h2⟩
      have h3 : v'.2.2 = 0 := by
        simpa [v', NormedSpace.fromTangentSpace_apply] using
          hv.trans (by rw [show v.2.1 = 0 from h2, mul_zero])
      exact hv'_ne (Prod.ext h1 (Prod.ext h2 h3))
    rcases hne_hor with h1 | h2
    · nlinarith [mul_self_pos.mpr h1, sq_nonneg v'.2.1]
    · nlinarith [mul_self_pos.mpr h2, sq_nonneg v'.1]

/-- The standard `3`-dimensional Heisenberg–Webster manifold on `ℝ × ℝ × ℝ`. -/
abbrev StandardWebsterManifold : Type :=
  WebsterManifold isContactForm_standardContactForm isCompatibleContactEndo_standardContactEndo

/-- Explicit Heisenberg metric formula `v₁ w₁ + v₂ w₂ + (v₃ - x v₂)(w₃ - x w₂)` on `ℝ × ℝ × ℝ`. -/
theorem standardWebsterMetric_inner (p : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (websterMetric isContactForm_standardContactForm
      isCompatibleContactEndo_standardContactEndo).inner p v w =
      v.1 * w.1 + v.2.1 * w.2.1 + (v.2.2 - p.1 * v.2.1) * (w.2.2 - p.1 * w.2.1) := by
  let v' : R3 := NormedSpace.fromTangentSpace p v
  let w' : R3 := NormedSpace.fromTangentSpace p w
  rw [websterMetric_inner, mextDeriv_standardContactForm_apply, standardContactEndo_apply,
    standardContactForm_apply, standardContactForm_apply]
  change w'.2.1 * v'.2.1 - v'.1 * (-w'.1) + (v'.2.2 - p.1 * v'.2.1) * (w'.2.2 - p.1 * w'.2.1) =
    v'.1 * w'.1 + v'.2.1 * w'.2.1 + (v'.2.2 - p.1 * v'.2.1) * (w'.2.2 - p.1 * w'.2.1)
  ring

/-- Positive witness on `StandardWebsterManifold`: `∇_R R = 0` under the Heisenberg–Webster metric.
-/
theorem leviCivitaConnection_standardWebsterReeb_self_eq_zero (x : StandardWebsterManifold) :
    leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) StandardWebsterManifold
      (websterReeb isContactForm_standardContactForm isCompatibleContactEndo_standardContactEndo) x
      (websterReeb isContactForm_standardContactForm
        isCompatibleContactEndo_standardContactEndo x) = 0 :=
  leviCivitaConnection_websterReeb_self_eq_zero isContactForm_standardContactForm
    isCompatibleContactEndo_standardContactEndo x

/-- Positive witness on `StandardWebsterManifold`: `d*(dα) = α`. -/
theorem codifferential_mextDeriv_standardWebsterAlpha :
    codifferential (websterVolumeOrientation isContactForm_standardContactForm
        isCompatibleContactEndo_standardContactEndo (by simp)) (by norm_num : 1 + 1 + 1 = 3)
      (mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (websterAlpha isContactForm_standardContactForm
        isCompatibleContactEndo_standardContactEndo)) =
      websterAlpha isContactForm_standardContactForm isCompatibleContactEndo_standardContactEndo :=
  codifferential_mextDeriv_websterAlpha isContactForm_standardContactForm
    isCompatibleContactEndo_standardContactEndo (by simp)

/-- Sharpness witness on `StandardWebsterManifold`: `d*(dα) ≠ 0`, contrasting contact-Riemannian
3-manifolds with flat cosymplectic `ℝ³` where `d*(dη) = 0`. -/
theorem codifferential_mextDeriv_standardWebsterAlpha_ne_zero :
    codifferential (websterVolumeOrientation isContactForm_standardContactForm
        isCompatibleContactEndo_standardContactEndo (by simp)) (by norm_num : 1 + 1 + 1 = 3)
      (mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (websterAlpha isContactForm_standardContactForm
        isCompatibleContactEndo_standardContactEndo)) ≠ 0 :=
  codifferential_mextDeriv_websterAlpha_ne_zero isContactForm_standardContactForm
    isCompatibleContactEndo_standardContactEndo (by simp)

/-- Sharpness witness for taming positivity: `-standardContactEndo` annihilates `R_α`, satisfies
`(-φ)² v = -v + α(v) • R_α`, and preserves `dα`, yet is *not* a compatible contact endomorphism. -/
theorem not_isCompatibleContactEndo_neg_standardContactEndo :
    (∀ p, (-standardContactEndo) p (standardContactForm.reebVectorField p) = 0) ∧
      (∀ p v, (-standardContactEndo) p ((-standardContactEndo) p v) =
        -v + standardContactForm.1 p ![v] • standardContactForm.reebVectorField p) ∧
      (∀ p u v, mextDeriv standardContactForm.1 p
        ![(-standardContactEndo) p u, (-standardContactEndo) p v] =
          mextDeriv standardContactForm.1 p ![u, v]) ∧
      ¬ IsCompatibleContactEndo standardContactForm (-standardContactEndo) := by
  have hcomp := isCompatibleContactEndo_standardContactEndo
  refine ⟨fun p ↦ ?_, fun p v ↦ ?_, fun p u v ↦ ?_, fun hneg ↦ ?_⟩
  · change -(standardContactEndo p (standardContactForm.reebVectorField p)) = 0
    rw [hcomp.φ_reeb, neg_zero]
  · change -(standardContactEndo p (-(standardContactEndo p v))) = _
    rw [map_neg, neg_neg, hcomp.φ_apply_φ]
  · let B := (mextDerivₗ 𝓘(ℝ, R3) 1 standardContactForm).bilinFormAt p
    rw [mextDeriv_eq_bilinFormAt standardContactForm p,
      mextDeriv_eq_bilinFormAt standardContactForm p]
    change B (-(standardContactEndo p u)) (-(standardContactEndo p v)) = B u v
    rw [B.map_neg, LinearMap.neg_apply, (B (standardContactEndo p u)).map_neg, neg_neg,
      ← mextDeriv_eq_bilinFormAt standardContactForm p,
      ← mextDeriv_eq_bilinFormAt standardContactForm p]
    exact hcomp.mextDeriv_φ_φ p u v
  · let v0 : TangentSpace 𝓘(ℝ, R3) (0 : R3) :=
      (NormedSpace.fromTangentSpace (0 : R3)).symm (1, 0, 0)
    let w0 : TangentSpace 𝓘(ℝ, R3) (0 : R3) :=
      (NormedSpace.fromTangentSpace (0 : R3)).symm (0, 1, 0)
    have hcv : NormedSpace.fromTangentSpace (0 : R3) v0 = (1, 0, 0) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hcw : NormedSpace.fromTangentSpace (0 : R3) w0 = (0, 1, 0) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hv0_ker : v0 ∈ standardContactForm.kerDistribution (0 : R3) := by
      rw [mem_kerDistribution, standardContactForm_apply]
      change (1, 0, 0).2.2 - (0 : R3).1 * (1, 0, 0).2.1 = 0
      norm_num
    have hv0_ne : v0 ≠ 0 := by
      intro h
      have h1 : (1 : ℝ) = 0 := congrArg Prod.fst (hcv.symm.trans (by rw [h, map_zero]))
      exact one_ne_zero h1
    have hpos := hneg.pos_mextDeriv_φ (0 : R3) v0 hv0_ker hv0_ne
    have hneg_v0 : (-standardContactEndo) (0 : R3) v0 = w0 := by
      apply (NormedSpace.fromTangentSpace (0 : R3)).injective
      change -(NormedSpace.fromTangentSpace (0 : R3)
        (standardContactEndo (0 : R3) v0)) = NormedSpace.fromTangentSpace (0 : R3) w0
      rw [standardContactEndo_def, hcv, hcw]
      ext <;> simp
    rw [hneg_v0, mextDeriv_standardContactForm_apply] at hpos
    change 0 < (0, 1, 0).1 * (1, 0, 0).2.1 - (1, 0, 0).1 * (0, 1, 0).2.1 at hpos
    norm_num at hpos

/-! ### Sharpness of Metric Duality in the Reeb Geodesic Theorem -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def e3ToR3 : E3 ≃L[ℝ] R3 where
  toFun p := (p 0, p 1, p 2)
  invFun q := !₂[q.1, q.2.1, q.2.2]
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)
  continuous_invFun := by
    have h : Continuous (fun q : R3 ↦
        q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          q.2.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          q.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by fun_prop
    refine h.congr fun q ↦ ?_
    ext i; fin_cases i <;> simp

private def stdContactE3 : SmoothForm 𝓘(ℝ, E3) E3 ℝ 1 :=
  SmoothForm.mpullback e3ToR3 e3ToR3.contDiff.contMDiff standardContactForm

private theorem stdContactE3_apply (q : E3) (v : TangentSpace 𝓘(ℝ, E3) q) :
    stdContactE3.1 q ![v] =
      NormedSpace.fromTangentSpace q v 2 - q 0 * NormedSpace.fromTangentSpace q v 1 := by
  let u : E3 := NormedSpace.fromTangentSpace q v
  rw [stdContactE3, SmoothForm.mpullback_apply]
  have hv : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, R3) e3ToR3 q (![v] i)) =
      ![(NormedSpace.fromTangentSpace (e3ToR3 q)).symm (u 0, u 1, u 2)] := by
    ext i
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero, Matrix.cons_val_zero, mfderiv_eq_fderiv,
      e3ToR3.fderiv]
    rfl
  rw [hv, standardContactForm_apply]
  rfl

private theorem mextDeriv_stdContactE3_apply (q : E3) (u w : TangentSpace 𝓘(ℝ, E3) q) :
    mextDeriv stdContactE3.1 q ![u, w] =
      NormedSpace.fromTangentSpace q w 0 * NormedSpace.fromTangentSpace q u 1 -
        NormedSpace.fromTangentSpace q u 0 * NormedSpace.fromTangentSpace q w 1 := by
  have hd := eval₂_mpullback e3ToR3 e3ToR3.contDiff.contMDiff
    (mextDerivₗ 𝓘(ℝ, R3) 1 standardContactForm) q u w
  rw [← mextDerivₗ_mpullback] at hd
  simp only [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, mfderiv_eq_fderiv] at hd
  rw [e3ToR3.fderiv] at hd
  exact hd.trans (mextDeriv_standardContactForm_apply (e3ToR3 q)
    ((NormedSpace.fromTangentSpace (e3ToR3 q)).symm (e3ToR3 (NormedSpace.fromTangentSpace q u)))
    ((NormedSpace.fromTangentSpace (e3ToR3 q)).symm (e3ToR3 (NormedSpace.fromTangentSpace q w))))

/-- The rescaled contact one-form `β = exp(p₂) • (dp₂ - p₀ dp₁)` on `EuclideanSpace ℝ (Fin 3)`. -/
def expZContactForm : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 1 :=
  ⟨fun p ↦ Real.exp (p 2) • stdContactE3.1 p,
    (stdContactE3.isSmoothForm.fun_smul
      ((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff))
        |>.mem_smoothBundleForms⟩

/-- Pointwise evaluation formula for `expZContactForm`. -/
theorem expZContactForm_apply (p : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    expZContactForm.1 p ![v] =
      Real.exp (p 2) *
        (NormedSpace.fromTangentSpace p v 2 - p 0 * NormedSpace.fromTangentSpace p v 1) := by
  change Real.exp (p 2) * stdContactE3.1 p ![v] = _
  rw [stdContactE3_apply]

/-- `expZContactForm` is a genuine contact form on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isContactForm_expZContactForm : expZContactForm.IsContactForm := by
  have hαE : stdContactE3.IsContactForm :=
    isContactForm_standardContactForm.mpullback e3ToR3 e3ToR3.contDiff.contMDiff fun p ↦ by
      rw [mfderiv_eq_fderiv, e3ToR3.fderiv]
      exact (NormedSpace.fromTangentSpace (e3ToR3 p)).symm.bijective.comp
        (e3ToR3.bijective.comp (NormedSpace.fromTangentSpace p).bijective)
  have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 (fun p : E3 ↦ Real.exp (p 2)) :=
    ((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff)
      |>.of_le le_top
  exact (isContactForm_iff_of_eq_smul (α := stdContactE3) (β := expZContactForm)
    hf (fun p ↦ Real.exp_ne_zero (p 2)) fun _ ↦ rfl).2 hαE

/-- Explicit coordinate formula `(-x₀ * exp(-x₂), 0, exp(-x₂))` for the Reeb vector field of
`expZContactForm` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem reebVectorField_expZContactForm (p : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.fromTangentSpace p (expZContactForm.reebVectorField p) =
      !₂[-p 0 * Real.exp (-p 2), 0, Real.exp (-p 2)] := by
  let r : TangentSpace 𝓘(ℝ, E3) p :=
    (NormedSpace.fromTangentSpace p).symm !₂[-p 0 * Real.exp (-p 2), 0, Real.exp (-p 2)]
  suffices hr : r = expZContactForm.reebVectorField p by
    rw [← hr]; exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [isContactForm_expZContactForm.eq_reebVectorField_iff]
  have hexp : Real.exp (p 2) * Real.exp (-p 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hr_cast : NormedSpace.fromTangentSpace p r =
      !₂[-p 0 * Real.exp (-p 2), 0, Real.exp (-p 2)] :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  refine ⟨?_, fun w ↦ ?_⟩
  · -- Step 1: Normalization `β(r) = 1`.
    rw [expZContactForm_apply, hr_cast]
    simp [hexp]
  · -- Step 2: Kernel condition `dβ(r, w) = 0` via the Leibniz rule for `exp(p₂) • α_std`.
    let f : E3 → ℝ := Real.exp ∘ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have hβ : expZContactForm.1 = fun q ↦ f q • stdContactE3.1 q := rfl
    have hf := (Real.hasDerivAt_exp (p 2)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    let w' : E3 := NormedSpace.fromTangentSpace p w
    rw [hβ, mextDeriv_fun_smul_apply hf.differentiableAt.mdifferentiableAt
      (stdContactE3.mdifferentiableAt p), mvfderiv_eq_fderiv, hf.fderiv,
      stdContactE3_apply, stdContactE3_apply, mextDeriv_stdContactE3_apply]
    change (Real.exp (p 2) * (NormedSpace.fromTangentSpace p r 2)) * (w' 2 - p 0 * w' 1) -
        (Real.exp (p 2) * w' 2) *
          (NormedSpace.fromTangentSpace p r 2 - p 0 * NormedSpace.fromTangentSpace p r 1) +
        Real.exp (p 2) *
          (w' 0 * NormedSpace.fromTangentSpace p r 1 -
            NormedSpace.fromTangentSpace p r 0 * w' 1) = 0
    rw [hr_cast]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring

/-- Sharpness witness for metric duality in
`IsContactForm.leviCivitaConnection_reebVectorField_self_eq_zero_of_inner_eq`: on
`EuclideanSpace ℝ (Fin 3)` with its flat Euclidean metric, `expZContactForm` is a smooth contact
form whose Reeb vector field violates `⟪R_β, ·⟫ = β` and satisfies `(∇_{R_β} R_β)(0) ≠ 0`. -/
theorem leviCivitaConnection_expZContactForm_reeb_ne_zero :
    expZContactForm.IsContactForm ∧
      leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        expZContactForm.reebVectorField 0 (expZContactForm.reebVectorField 0) ≠ 0 := by
  refine ⟨isContactForm_expZContactForm, ?_⟩
  -- Step 1: Identify `R_β` with its explicit smooth coordinate vector field `V` on `E3`.
  let V : E3 → E3 := fun p ↦
    (-p 0 * Real.exp (-p 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.exp (-p 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hV_eq : ∀ p : E3, (expZContactForm.reebVectorField p : E3) = V p := fun p ↦ by
    have h := reebVectorField_expZContactForm p
    change NormedSpace.fromTangentSpace p (expZContactForm.reebVectorField p) = V p
    rw [h]; ext i; fin_cases i <;> simp [V]
  have hV_diff : DifferentiableAt ℝ V 0 := by
    have h0 : DifferentiableAt ℝ (fun p : E3 ↦ p 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun p : E3 ↦ p 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
    have hexp2 : DifferentiableAt ℝ (fun p : E3 ↦ Real.exp (-p 2)) 0 :=
      Real.differentiable_exp.differentiableAt.comp (0 : E3) h2.neg
    exact ((h0.neg.mul hexp2).smul_const _).add (hexp2.smul_const _)
  have hev : (expZContactForm.reebVectorField : ∀ y : E3, TangentSpace 𝓘(ℝ, E3) y) =ᶠ[𝓝 (0 : E3)]
      V := Filter.Eventually.of_forall hV_eq
  have hR_diff : DifferentiableAt ℝ (expZContactForm.reebVectorField :
      ∀ y : E3, TangentSpace 𝓘(ℝ, E3) y) 0 := hV_diff.congr_of_eventuallyEq hev
  -- Step 2: Evaluate the flat Levi-Civita derivative via the 2nd coordinate directional derivative.
  have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (F := E3)
    (V := expZContactForm.reebVectorField) (x := (0 : E3)) hR_diff (V 0)
  intro hzero
  have hcast : (tangentSpaceCastModel 𝓘(ℝ, E3) (0 : E3)).symm (V 0) =
      expZContactForm.reebVectorField 0 :=
    (tangentSpaceCastModel 𝓘(ℝ, E3) (0 : E3)).injective
      ((ContinuousLinearEquiv.apply_symm_apply _ _).trans (hV_eq 0).symm)
  rw [hcast, hzero, map_zero, hev.fderiv_eq] at hconn
  have hV_fderiv : HasFDerivAt V (fderiv ℝ V 0) ((id (0 : ℝ)) • V 0) := by
    simpa using hV_diff.hasFDerivAt
  have hdir := hV_fderiv.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (V 0))
  have hcoord2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdir
  rw [one_smul, ← hconn] at hcoord2
  have hfun2 : ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ V ∘ fun t : ℝ ↦ id t • V 0) =
      Real.exp ∘ Neg.neg := by
    funext t; simp [V]
  rw [hfun2] at hcoord2
  have hexp_deriv := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have h1 := hcoord2.unique hexp_deriv
  simp at h1

end StandardWitnesses

end ContactGeometry
