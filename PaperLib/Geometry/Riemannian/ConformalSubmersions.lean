/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.Foliation.Operators
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.ONeill.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.SubmersionGeodesic
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Integrability
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Exponential Conformal Transformations, Warped-Product Submersions, and O'Neill Equations

Core theory of exponential conformal metric rescalings `e^(2u) g`, conformal Killing invariance
under exponential rescaling, warped-product Riemannian submersions `Prod.fst : M × N → M`, and
O'Neill's vertical and mixed submersion curvature equations `{1}`, `{2}`, `{3}` under standard
Lean axioms (with a private dichotomy example comparing the Heisenberg submersion `Nil → ℝ²`
against the exponential warped product `ℝ ×_{exp} ℝ`).

## Main definitions

* `PaperLib.Geometry.Riemannian.expConformalMetric`: exponential conformal rescaling `e^(2u) g` of
  a `C^n` Riemannian metric `g`.
* `PaperLib.Geometry.Riemannian.submersionVerticalCurvatureOp`: fiber (vertical) curvature
  operator `R^v(U, V)W` along a smooth map `f : M → N`.

## Main results

* `PaperLib.Geometry.Riemannian.expConformalMetric_def`,
  `PaperLib.Geometry.Riemannian.expConformalMetric_inner`,
  `PaperLib.Geometry.Riemannian.sectionalCurvature_expConformalMetric`,
  `PaperLib.Geometry.Riemannian.sectionalCurvature_expConformalMetric_of_orthonormal`,
  `PaperLib.Geometry.Riemannian.ricciTensor_expConformalMetric`,
  `PaperLib.Geometry.Riemannian.scalarCurvature_expConformalMetric`: pointwise inner product and
  sectional, Ricci, and scalar curvature formulas for `e^(2u) g`.
* `PaperLib.Geometry.Riemannian.isConformalKillingFieldWith_expConformalMetric`,
  `PaperLib.Geometry.Riemannian.isConformalKillingField_expConformalMetric`: conformal Killing
  invariance under exponential conformal rescaling with shifted factor `σ + du(X)`.
* `PaperLib.Geometry.Riemannian.isRiemannianSubmersion_fst_of_isWarpedProduct`,
  `PaperLib.Geometry.Riemannian.oneillA_fst_of_isWarpedProduct`,
  `PaperLib.Geometry.Riemannian.oneillT_fst_vertical_of_isWarpedProduct`,
  `PaperLib.Geometry.Riemannian.oneillT_fst_horizontal_of_isWarpedProduct`: warped-product
  submersion and O'Neill tensor evaluations.
* `PaperLib.Geometry.Riemannian.submersionVerticalCurvatureOp_def`,
  `PaperLib.Geometry.Riemannian.submersionVerticalCurvatureOp_mem_ker`,
  `PaperLib.Geometry.Riemannian.riemannCurvatureTensor_submersion_vertical`,
  `PaperLib.Geometry.Riemannian.riemannCurvatureTensor_submersion_mixed_one`,
  `PaperLib.Geometry.Riemannian.riemannCurvatureTensor_submersion_mixed_two`: O'Neill curvature
  equations `{1}` (vertical Gauss), `{2}` (vertical Codazzi), and `{3}` (mixed).

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity* (1983), Pure and Applied
  Mathematics 103, Chapter 7 (Warped Products), ISBN 0-12-526740-1.
* A. L. Besse, *Einstein Manifolds* (1987), Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 10,
  Chapter 1, §1.J (Theorem 1.159) and Chapter 9, §§9.A–9.D (Theorem 9.28), ISBN 3-540-15279-2.
* J. M. Lee, *Introduction to Riemannian Manifolds* (2018), Graduate Texts in Mathematics 176,
  Chapter 7 (Conformal Changes of Metric), doi:10.1007/978-3-319-91755-9, ISBN 978-3-319-91754-2.

## Tags

conformal rescaling, conformal Killing field, warped product, Riemannian submersion,
O'Neill equations
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Exponential conformal change and conformal Killing invariance -/

section ExponentialConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Defs

variable [IsManifold I 1 M]

/-- Exponential conformal rescaling `e^(2u) g` of a `C^n` Riemannian metric `g` by `u : M → ℝ`. -/
@[expose] def expConformalMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) n u) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  g.rescale (fun x ↦ Real.exp (2 * u x))
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _)

/-- Unfolding identity for `expConformalMetric`. -/
theorem expConformalMetric_def {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) n u) :
    expConformalMetric g u hu = g.rescale (fun x ↦ Real.exp (2 * u x))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _) := rfl

/-- Pointwise inner product of the exponentially rescaled metric `e^(2u) g`. -/
@[simp, grind =]
theorem expConformalMetric_inner {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) n u) (x : M) (v w : TangentSpace I x) :
    (expConformalMetric g u hu).inner x v w = Real.exp (2 * u x) * g.inner x v w := by
  rw [expConformalMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner]

end Defs

section ConformalCurvature

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **Sectional curvature of `e^(2u) g`** on any linearly independent pair `(v, w)` at `x`. -/
theorem sectionalCurvature_expConformalMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x)
    (hvw : LinearIndependent ℝ ![v, w]) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(expConformalMetric g u hu).toRiemannianMetric⟩;
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v w) =
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Real.exp (-2 * u x) * ((leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x v w +
      (2 * ⟪v, w⟫ * hessian I u x v w - ⟪v, v⟫ * hessian I u x w w -
        ⟪w, w⟫ * hessian I u x v v + ⟪v, v⟫ * mvfderiv I u x w ^ 2 +
        ⟪w, w⟫ * mvfderiv I u x v ^ 2 - 2 * ⟪v, w⟫ * mvfderiv I u x v * mvfderiv I u x w) /
          (Matrix.gram ℝ ![v, w]).det - ‖mgradient I u x‖ ^ 2) := by
  simpa only [expConformalMetric, Real.exp_neg, neg_mul] using
    g.sectionalCurvature_leviCivitaConnection_rescale (f := fun y ↦ Real.exp (2 * u y))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _)
      (fun _ ↦ rfl) x v w hvw

/-- **Sectional curvature of `e^(2u) g`** on a `g`-orthonormal pair `(v, w)`. -/
theorem sectionalCurvature_expConformalMetric_of_orthonormal
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x)
    (hvw : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      Orthonormal ℝ ![v, w]) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(expConformalMetric g u hu).toRiemannianMetric⟩;
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v w) =
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Real.exp (-2 * u x) * ((leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x v w -
      hessian I u x v v - hessian I u x w w +
      mvfderiv I u x v ^ 2 + mvfderiv I u x w ^ 2 - ‖mgradient I u x‖ ^ 2) := by
  simpa only [expConformalMetric, Real.exp_neg, neg_mul] using
    g.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal
      (f := fun y ↦ Real.exp (2 * u y))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _)
      (fun _ ↦ rfl) x v w hvw

/-- **Ricci curvature of `e^(2u) g`**. -/
theorem ricciTensor_expConformalMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(expConformalMetric g u hu).toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x v w) =
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    (leviCivitaConnection I M).ricciTensor x v w -
      (Module.finrank ℝ E - 2) * (hessian I u x v w - mvfderiv I u x v * mvfderiv I u x w) +
      (-laplaceBeltrami I u x - (Module.finrank ℝ E - 2) * ‖mgradient I u x‖ ^ 2) * ⟪v, w⟫ :=
  g.ricciTensor_leviCivitaConnection_rescale (f := fun y ↦ Real.exp (2 * u y))
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _)
    (fun _ ↦ rfl) x v w

/-- **Scalar curvature of `e^(2u) g`**. -/
theorem scalarCurvature_expConformalMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (expConformalMetric g u hu).scalarCurvature x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      Real.exp (-2 * u x) * (g.scalarCurvature x - 2 * (Module.finrank ℝ E - 1) *
        laplaceBeltrami I u x -
        (Module.finrank ℝ E - 1) * (Module.finrank ℝ E - 2) * ‖mgradient I u x‖ ^ 2) := by
  simpa only [expConformalMetric, Real.exp_neg, neg_mul] using
    g.scalarCurvature_rescale (f := fun y ↦ Real.exp (2 * u y))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)) (fun _ ↦ Real.exp_pos _)
      (fun _ ↦ rfl) x

end ConformalCurvature

section ConformalKillingInvariance

variable [IsManifold I ∞ M]

private lemma inverse_eq_self_of_eq_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (hT : T = ContinuousLinearMap.id ℝ V) (v : V) :
    T.inverse v = v := by
  rw [hT, ContinuousLinearMap.inverse_id]; rfl

private lemma mpullback_ofWithMetric_apply {n : ℕ∞ω}
    (g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (y : WithMetric g') :
    mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) X y = X y.ofWithMetric := by
  rw [mpullback_apply]
  exact inverse_eq_self_of_eq_id (V := E) _ (WithMetric.mfderiv_ofWithMetric y) _

private lemma mpullback_toWithMetric_apply {n : ℕ∞ω}
    (g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (Y' : Π y : WithMetric g', TangentSpace I y) (x : M) :
    mpullback I I (WithMetric.toWithMetric g') Y' x = Y' (WithMetric.toWithMetric g' x) := by
  rw [mpullback_apply]
  exact inverse_eq_self_of_eq_id (V := E) _ (WithMetric.mfderiv_toWithMetric x) _

variable [FiniteDimensional ℝ E]

/-- **Conformal invariance of conformal Killing vector fields**: if `X` is conformal Killing on
`(M, g)` with factor `σ`, then `mpullback I I ofWithMetric X` on
`WithMetric (expConformalMetric g u hu)` is conformal Killing with factor `σ + du(X)`. -/
theorem isConformalKillingFieldWith_expConformalMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {σ : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hX : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsConformalKillingFieldWith I σ X) :
    let g' := expConformalMetric g u hu
    IsConformalKillingFieldWith I
      (fun y : WithMetric g' ↦ σ y.ofWithMetric + mvfderiv I u y.ofWithMetric (X y.ofWithMetric))
      (mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) X) := by
  intro g'; let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) (WithMetric g') := IsManifold.of_le (n := ∞) (by simp)
  -- Step 1: Establish smoothness of the pulled-back field `X'` and transport test fields `Y', Z'`.
  have hinv_of (y : WithMetric g') :
      (mfderiv I I (WithMetric.ofWithMetric : WithMetric g' → M) y).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, (WithMetric.mfderiv_ofWithMetric y).symm⟩
  have hinv_to (x : M) : (mfderiv I I (WithMetric.toWithMetric g') x).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, (WithMetric.mfderiv_toWithMetric x).symm⟩
  let X' := mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) X
  refine ⟨hX.contMDiff.mpullback_vectorField (WithMetric.contMDiff_ofWithMetric (k := ∞))
    hinv_of (by simp), fun Y' Z' hY' hZ' y ↦ ?_⟩
  let Y := mpullback I I (WithMetric.toWithMetric g') Y'
  let Z := mpullback I I (WithMetric.toWithMetric g') Z'
  have hY := hY'.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (k := ∞)) hinv_to
    (by simp)
  have hZ := hZ'.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (k := ∞)) hinv_to
    (by simp)
  -- Step 2: Express the rescaled inner product and Lie brackets via `ψ = e^(2u)` and `φ = ⟪Y, Z⟫`.
  let ψ : M → ℝ := fun x ↦ Real.exp (2 * u x); let φ : M → ℝ := fun x ↦ inner ℝ (Y x) (Z x)
  have hderiv_comp (F : M → ℝ) :
      mvfderiv I (F ∘ (WithMetric.ofWithMetric : WithMetric g' → M)) y (X' y) =
        mvfderiv I F y.ofWithMetric (X y.ofWithMetric) :=
    (WithMetric.mvfderiv_comp_ofWithMetric_apply F y (X' y)).trans <| congrArg _
      ((WithMetric.mfderiv_ofWithMetric_apply y (X' y)).trans (mpullback_ofWithMetric_apply g' X y))
  have hderiv_ψ : mvfderiv I ψ y.ofWithMetric (X y.ofWithMetric) =
      2 * ψ y.ofWithMetric * mvfderiv I u y.ofWithMetric (X y.ofWithMetric) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (ψ y.ofWithMetric * 2)
        (u y.ofWithMetric) := by
      simpa [ψ] using ((hasDerivAt_id (u y.ofWithMetric)).const_mul 2).exp
    rw [← inner_mgradient, show ψ = (fun t : ℝ ↦ Real.exp (2 * t)) ∘ u from rfl,
      mgradient_comp_hasDerivAt hd (hu.mdifferentiable (by simp) y.ofWithMetric),
      real_inner_smul_left, inner_mgradient]; dsimp only [ψ, Function.comp_apply]; ring
  have hinner_eq (A B : Π z : WithMetric g', TangentSpace I z) (z : WithMetric g') :
      inner ℝ (A z) (B z) = ψ z.ofWithMetric * g.inner z.ofWithMetric
        (mfderiv I I WithMetric.ofWithMetric z (A z))
        (mfderiv I I WithMetric.ofWithMetric z (B z)) := by
    rw [WithMetric.inner_def, expConformalMetric_inner]
  have hmfd_p (W' : Π z : WithMetric g', TangentSpace I z) (z : WithMetric g') :
      mfderiv I I WithMetric.ofWithMetric z (W' z) =
        mpullback I I (WithMetric.toWithMetric g') W' z.ofWithMetric :=
    (WithMetric.mfderiv_ofWithMetric_apply z (W' z)).trans
      (mpullback_toWithMetric_apply g' W' z.ofWithMetric).symm
  have hmfd_br (W' : Π z : WithMetric g', TangentSpace I z)
      (hW : ContMDiff I I.tangent ∞ (T% (mpullback I I (WithMetric.toWithMetric g') W'))) :
      mfderiv I I WithMetric.ofWithMetric y (mlieBracket I X' W' y) =
        mlieBracket I X (mpullback I I (WithMetric.toWithMetric g') W') y.ofWithMetric := by
    have hp : W' = mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M)
        (mpullback I I (WithMetric.toWithMetric g') W') := funext fun z ↦ by
      rw [mpullback_ofWithMetric_apply, mpullback_toWithMetric_apply]
    rw [WithMetric.mfderiv_ofWithMetric_apply, congrArg (fun V' ↦ mlieBracket I X' V' y) hp,
      ← mpullback_mlieBracket (I := I) (I' := I) (n := ∞)
        (f := (WithMetric.ofWithMetric : WithMetric g' → M))
        (hX.contMDiff.mdifferentiable (by simp) y.ofWithMetric)
        (hW.mdifferentiable (by simp) y.ofWithMetric)
        (WithMetric.contMDiff_ofWithMetric (k := ∞)).contMDiffAt (by simp),
      mpullback_ofWithMetric_apply]
  -- Step 3: Differentiate `⟪Y', Z'⟫ = ψ · φ` along `X'` by the product rule and apply `hX`.
  have hfun_eq : (fun z : WithMetric g' ↦ inner ℝ (Y' z) (Z' z)) =
      fun z ↦ (ψ ∘ WithMetric.ofWithMetric) z * (φ ∘ WithMetric.ofWithMetric) z := funext fun z ↦ by
    rw [hinner_eq, hmfd_p, hmfd_p, ← Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]; rfl
  have hof_md := (WithMetric.contMDiff_ofWithMetric (g := g') (k := ∞)).mdifferentiable (by simp) y
  have hψ_md : MDifferentiableAt I 𝓘(ℝ) (ψ ∘ WithMetric.ofWithMetric) y :=
    ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)).mdifferentiable
      (by simp) y.ofWithMetric).comp y hof_md
  have hφ_md : MDifferentiableAt I 𝓘(ℝ) (φ ∘ WithMetric.ofWithMetric) y :=
    (mdifferentiableAt_inner (hY.mdifferentiable (by simp) y.ofWithMetric)
      (hZ.mdifferentiable (by simp) y.ofWithMetric)).comp y hof_md
  rw [hfun_eq, mvfderiv_fun_mul hψ_md hφ_md,
    add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, Function.comp_apply,
    Function.comp_apply, hderiv_comp ψ, hderiv_comp φ, hderiv_ψ,
    hinner_eq (mlieBracket I X' Y') Z' y, hinner_eq Y' (mlieBracket I X' Z') y, hinner_eq Y' Z' y,
    hmfd_br Y' hY, hmfd_br Z' hZ, hmfd_p Y' y, hmfd_p Z' y,
    show mvfderiv I φ y.ofWithMetric (X y.ofWithMetric) = _ from
      hX.mvfderiv_inner hY hZ y.ofWithMetric]
  simp only [φ, Y, Z, Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]; ring

/-- Being a conformal Killing vector field is invariant under exponential conformal rescaling. -/
theorem isConformalKillingField_expConformalMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {X : Π x : M, TangentSpace I x}
    (hX : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsConformalKillingField I X) :
    let g' := expConformalMetric g u hu
    IsConformalKillingField I (mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) X) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hX
  exact (isConformalKillingFieldWith_expConformalMetric g hu hσ).isConformalKillingField

end ConformalKillingInvariance

end ExponentialConformal

/-! ### 2. Warped products and O'Neill submersion curvature equations -/

section WarpedProductSubmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private lemma mem_ker_mfderiv_fst_iff (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    v ∈ (mfderiv (I.prod J) I (@Prod.fst M N) p).ker ↔ (tangentSpaceProdEquiv p v).1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- First projection `Prod.fst : M × N → M` of a warped product is a Riemannian submersion. -/
theorem isRiemannianSubmersion_fst_of_isWarpedProduct (f : M → ℝ)
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)] (h : IsWarpedProduct I J N f) :
    IsRiemannianSubmersion (I.prod J) I (@Prod.fst M N) := by
  refine ⟨Manifold.isSubmersion_fst, fun p v hv ↦ ?_⟩
  have hzero := hv ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p v).2))
    (by rw [mem_ker_mfderiv_fst_iff I J, ContinuousLinearEquiv.apply_symm_apply])
  rw [h.inner_eq, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add] at hzero
  have hv₂ : (tangentSpaceProdEquiv p v).2 = 0 := by
    by_cases hf₀ : f p.1 = 0
    · exact h.eq_zero_of_warping_eq_zero hf₀ _
    · exact (inner_self_eq_zero (𝕜 := ℝ)).mp
        ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hf₀))
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h.inner_eq, hv₂, inner_zero_left,
    mul_zero, add_zero, mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private lemma starProjection_orthogonal_ker_fst_wp {f : M → ℝ}
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)] (h : IsWarpedProduct I J N f)
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    (mfderiv (I.prod J) I (@Prod.fst M N) p).kerᗮ.starProjection v =
      (tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p v).1, 0) := by
  have hsub := isRiemannianSubmersion_fst_of_isWarpedProduct f h
  have h_hor : (tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p v).1, 0) =
      hsub.horizontalLift p (mfderiv (I.prod J) I (@Prod.fst M N) p v) := by
    rw [hsub.eq_horizontalLift_iff]; refine ⟨fun w hw ↦ ?_, ?_⟩
    · rw [h.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
        (mem_ker_mfderiv_fst_iff I J p w).mp hw, inner_zero_left, inner_zero_right, mul_zero,
        add_zero]
    · have heq := ContinuousLinearEquiv.apply_symm_apply (tangentSpaceProdEquiv p)
        ((tangentSpaceProdEquiv p v).1, (0 : TangentSpace J p.2))
      rw [tangentSpaceProdEquiv_apply] at heq
      rw [mfderiv_fst, heq, tangentSpaceProdEquiv_apply]; rfl
  rw [h_hor, hsub.horizontalLift_mfderiv p v]

private lemma starProjection_ker_fst_wp {f : M → ℝ}
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)] (h : IsWarpedProduct I J N f)
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    (mfderiv (I.prod J) I (@Prod.fst M N) p).ker.starProjection v =
      (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p v).2) := by
  rw [eq_sub_of_add_eq
      ((mfderiv (I.prod J) I (@Prod.fst M N) p).ker.starProjection_add_starProjection_orthogonal v),
    starProjection_orthogonal_ker_fst_wp h]
  exact (tangentSpaceProdEquiv p).injective (by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (sub_self _) (sub_zero _))

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Horizontal O'Neill tensor `A` of `Prod.fst` vanishes on a smooth warped product. -/
theorem oneillA_fst_of_isWarpedProduct {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (p : M × N) :
    let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
        (fun q : M × N ↦ TangentSpace (I.prod J) q) := h.isContMDiffRiemannianBundle hf
    (isRiemannianSubmersion_fst_of_isWarpedProduct f h).oneillA p = 0 := by
  intro _; ext u w
  let Y₁ := FiberBundle.extend E (tangentSpaceProdEquiv p w).1
  let Y₂ := FiberBundle.extend F (tangentSpaceProdEquiv p w).2
  let Y := prodVectorField Y₁ Y₂
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_prodVectorField
    (FiberBundle.mdifferentiableAt_extend I E _) (FiberBundle.mdifferentiableAt_extend J F _)
  have hYp : Y p = w := (tangentSpaceProdEquiv p).injective <| by
    dsimp only [Y, Y₁, Y₂]
    rw [tangentSpaceProdEquiv_prodVectorField, FiberBundle.extend_apply_self,
      FiberBundle.extend_apply_self]
  have hH : (fun q ↦ (mfderiv (I.prod J) I (@Prod.fst M N) q).kerᗮ.starProjection (Y q)) =
      prodVectorField Y₁ (0 : Π y : N, TangentSpace J y) := funext fun q ↦
    (tangentSpaceProdEquiv q).injective <| by
      dsimp only [Y]; rw [starProjection_orthogonal_ker_fst_wp h,
        ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField,
        tangentSpaceProdEquiv_prodVectorField]; rfl
  have hV : (fun q ↦ (mfderiv (I.prod J) I (@Prod.fst M N) q).ker.starProjection (Y q)) =
      prodVectorField (0 : Π x : M, TangentSpace I x) Y₂ := funext fun q ↦
    (tangentSpaceProdEquiv q).injective <| by
      dsimp only [Y]; rw [starProjection_ker_fst_wp h, ContinuousLinearEquiv.apply_symm_apply,
        tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [← hYp, (isRiemannianSubmersion_fst_of_isWarpedProduct f h).oneillA_apply hY, hH, hV]
  set uH := (mfderiv (I.prod J) I (@Prod.fst M N) p).kerᗮ.starProjection u
  have huH2 : (tangentSpaceProdEquiv p uH).2 = 0 := by
    dsimp only [uH]; rw [starProjection_orthogonal_ker_fst_wp h,
      ContinuousLinearEquiv.apply_symm_apply]
  have hp1 : (mfderiv (I.prod J) I (@Prod.fst M N) p).ker.starProjection
      (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y₁ 0) p uH) = 0 := by
    rw [starProjection_ker_fst_wp h]; apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,
      h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
        (hf.mdifferentiable (by simp) p.1) (FiberBundle.mdifferentiableAt_extend I E _) uH, huH2]
    simp only [smul_zero, map_zero]; rfl
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  have hp2 : (mfderiv (I.prod J) I (@Prod.fst M N) p).kerᗮ.starProjection
      (leviCivitaConnection (I.prod J) (M × N) (prodVectorField 0 Y₂) p uH) = 0 := by
    rw [starProjection_orthogonal_ker_fst_wp h]; apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,
      h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        (hf.mdifferentiable (by simp) p.1) h0M (FiberBundle.mdifferentiableAt_extend J F _) uH,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero, huH2]
    simp only [zero_apply, inner_zero_left, mul_zero, zero_smul, sub_zero, map_zero]; rfl
  rw [hp1, hp2, zero_add]; simp

/-- On vertical vectors `u, w ∈ ker(d(Prod.fst)_p)` of a warped product, O'Neill's vertical tensor
satisfies `T_u w = (-f(p.1) ⟪u₂, w₂⟫ grad f(p.1), 0)`. -/
theorem oneillT_fst_vertical_of_isWarpedProduct {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (p : M × N) {u w : TangentSpace (I.prod J) p}
    (hu : u ∈ (mfderiv (I.prod J) I (@Prod.fst M N) p).ker)
    (hw : w ∈ (mfderiv (I.prod J) I (@Prod.fst M N) p).ker) :
    let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
        (fun q : M × N ↦ TangentSpace (I.prod J) q) := h.isContMDiffRiemannianBundle hf
    (isRiemannianSubmersion_fst_of_isWarpedProduct f h).oneillT p u w =
      (tangentSpaceProdEquiv p).symm
        (-(f p.1 * inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2) •
          mgradient I f p.1, 0) := by
  intro _
  have h0M : MDiffAt (T% (0 : Π x : M, TangentSpace I x)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  let W := prodVectorField (0 : Π x : M, TangentSpace I x)
    (FiberBundle.extend F (tangentSpaceProdEquiv p w).2)
  have hWd : MDiffAt (T% W) p :=
    mdifferentiableAt_prodVectorField h0M (FiberBundle.mdifferentiableAt_extend J F _)
  have hWv : ∀ q, W q ∈ (mfderiv (I.prod J) I (@Prod.fst M N) q).ker := fun q ↦
    (mem_ker_mfderiv_fst_iff I J q _).mpr (by simp [W])
  have hWp : W p = w := (tangentSpaceProdEquiv p).injective <| by
    simp only [W, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      FiberBundle.extend_apply_self]
    exact Prod.ext ((mem_ker_mfderiv_fst_iff I J p w).mp hw).symm rfl
  conv_lhs => rw [← hWp]
  rw [(isRiemannianSubmersion_fst_of_isWarpedProduct f h).oneillT_apply_of_eventually_mem_ker hWd
    (.of_forall hWv) u, Submodule.starProjection_eq_self_iff.mpr hu,
    starProjection_orthogonal_ker_fst_wp h]; dsimp only [W]
  rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (hf.mdifferentiable (by simp) p.1) h0M (FiberBundle.mdifferentiableAt_extend J F _) u,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]
  simp only [zero_apply, zero_sub, neg_smul, FiberBundle.extend_apply_self]

/-- On vertical `u ∈ ker(d(Prod.fst)_p)` and horizontal `ξ ∈ (ker(d(Prod.fst)_p))ᗮ`, O'Neill's
tensor satisfies `T_u ξ = (0, (df_{p.1}(ξ₁) / f(p.1)) • u₂)`. -/
theorem oneillT_fst_horizontal_of_isWarpedProduct {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (p : M × N) {u ξ : TangentSpace (I.prod J) p}
    (hu : u ∈ (mfderiv (I.prod J) I (@Prod.fst M N) p).ker)
    (hξ : ξ ∈ (mfderiv (I.prod J) I (@Prod.fst M N) p).kerᗮ) :
    let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
        (fun q : M × N ↦ TangentSpace (I.prod J) q) := h.isContMDiffRiemannianBundle hf
    (isRiemannianSubmersion_fst_of_isWarpedProduct f h).oneillT p u ξ =
      (tangentSpaceProdEquiv p).symm
        (0, (mvfderiv I f p.1 (tangentSpaceProdEquiv p ξ).1 / f p.1) •
          (tangentSpaceProdEquiv p u).2) := by
  intro _; have hsub := isRiemannianSubmersion_fst_of_isWarpedProduct f h
  let X := prodVectorField (FiberBundle.extend E (tangentSpaceProdEquiv p ξ).1)
    (0 : Π y : N, TangentSpace J y)
  have hXd : MDiffAt (T% X) p := mdifferentiableAt_prodVectorField
    (FiberBundle.mdifferentiableAt_extend I E _) (mdifferentiableAt_zeroSection ℝ _)
  have hXh : ∀ q, X q ∈ (mfderiv (I.prod J) I (@Prod.fst M N) q).kerᗮ := fun q ↦ by
    rw [← Submodule.starProjection_eq_self_iff, starProjection_orthogonal_ker_fst_wp h]
    exact (tangentSpaceProdEquiv q).injective <| by
      dsimp only [X]; rw [ContinuousLinearEquiv.apply_symm_apply,
        tangentSpaceProdEquiv_prodVectorField]; rfl
  have hXp : X p = ξ := (tangentSpaceProdEquiv p).injective <| by
    have hp := Submodule.starProjection_eq_self_iff.mpr hξ
    rw [starProjection_orthogonal_ker_fst_wp h] at hp
    have hξ₂ : (tangentSpaceProdEquiv p ξ).2 = 0 :=
      (congrArg (fun z ↦ (tangentSpaceProdEquiv p z).2) hp).symm.trans
        (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _))
    simp only [X, tangentSpaceProdEquiv_prodVectorField, FiberBundle.extend_apply_self,
      Pi.zero_apply]; exact Prod.ext rfl hξ₂.symm
  conv_lhs => rw [← hXp]
  rw [hsub.oneillT_apply_of_eventually_mem_orthogonal_ker hXd (.of_forall hXh) u,
    Submodule.starProjection_eq_self_iff.mpr hu, starProjection_ker_fst_wp h,
    h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      (hf.mdifferentiable (by simp) p.1) (FiberBundle.mdifferentiableAt_extend I E _) u,
    FiberBundle.extend_apply_self]

end WarpedProductSubmersion

section ONeillEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma leviCivita_sub_eq_mlieBracket {A B : Π y : M, TangentSpace I y} {x : M}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    leviCivitaConnection I M B x (A x) - leviCivitaConnection I M A x (B x) =
      mlieBracket I A B x := by
  have ht := (leviCivitaConnection I M).torsion_apply
    ((hA x).mdifferentiableAt (by simp)) ((hB x).mdifferentiableAt (by simp))
  rw [torsion_leviCivitaConnection_eq_zero I] at ht; exact sub_eq_zero.mp (by simpa using ht.symm)

private lemma hom_hom_apply_tangent
    (S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
    {x : M} (hS : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x)
    {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x)
    (a : TangentSpace I x) :
    ((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
        S x a) (A x) (B x) =
      leviCivitaConnection I M (fun y ↦ S y (A y) (B y)) x a -
        S x (leviCivitaConnection I M A x a) (B x) -
        S x (A x) (leviCivitaConnection I M B x a) := by
  have h1 := DFunLike.congr_fun (CovariantDerivative.hom_apply (leviCivitaConnection I M)
    ((leviCivitaConnection I M).hom (leviCivitaConnection I M)) hS hA a) (B x)
  have h2 := CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
    (hS.clm_bundle_apply hA) hB a
  rw [h1, sub_apply, h2]; abel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

variable (I J) in
/-- Fiber (vertical) curvature operator `R^v(U, V)W` along `f : M → N`, defined on vector fields
via the projected vertical connection `foliatedConn` on `ker(df)`. -/
@[expose] def submersionVerticalCurvatureOp (f : M → N)
    (U V W : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  foliatedConn I D (fun y ↦ foliatedConn I D W y (V y)) x (U x) -
    foliatedConn I D (fun y ↦ foliatedConn I D W y (U y)) x (V x) -
    foliatedConn I D W x (mlieBracket I U V x)

/-- Unfolding identity for `submersionVerticalCurvatureOp`. -/
theorem submersionVerticalCurvatureOp_def (f : M → N)
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    submersionVerticalCurvatureOp I J f U V W x =
      foliatedConn I (fun y ↦ (mfderiv I J f y).ker)
          (fun y ↦ foliatedConn I (fun z ↦ (mfderiv I J f z).ker) W y (V y)) x (U x) -
        foliatedConn I (fun y ↦ (mfderiv I J f y).ker)
          (fun y ↦ foliatedConn I (fun z ↦ (mfderiv I J f z).ker) W y (U y)) x (V x) -
        foliatedConn I (fun y ↦ (mfderiv I J f y).ker) W x (mlieBracket I U V x) := rfl

/-- `submersionVerticalCurvatureOp I J f U V W x` lies in `(mfderiv I J f x).ker`. -/
theorem submersionVerticalCurvatureOp_mem_ker (f : M → N)
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    submersionVerticalCurvatureOp I J f U V W x ∈ (mfderiv I J f x).ker := by
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  rw [submersionVerticalCurvatureOp_def]
  exact sub_mem (sub_mem (foliatedConn_mem D _ _ _) (foliatedConn_mem D _ _ _))
    (foliatedConn_mem D _ _ _)

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private lemma mdifferentiableAt_starProjection_ker_cov {f : M → N}
    (h : IsRiemannianSubmersion I J f) {A B : Π y : M, TangentSpace I y} {x : M}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    MDiffAt (T% (fun y ↦ (mfderiv I J f y).ker.starProjection
      (leviCivitaConnection I M A y (B y)))) x := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact ((h.contMDiff_starProjection_ker (n := ∞) (by simp)).clm_bundle_apply
    ((leviCivitaConnection I M).contMDiff_apply hB (by simpa using hA))).mdifferentiableAt (by simp)

private lemma leviCivita_vertical_split {f : M → N} (h : IsRiemannianSubmersion I J f)
    {B W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (hBv : ∀ y, B y ∈ (mfderiv I J f y).ker) (hWv : ∀ y, W y ∈ (mfderiv I J f y).ker) :
    (fun y ↦ leviCivitaConnection I M W y (B y)) =
      (fun y ↦ foliatedConn I (fun z ↦ (mfderiv I J f z).ker) W y (B y)) +
        fun y ↦ h.oneillT y (B y) (W y) := funext fun y ↦ by
  have hT := h.oneillT_apply_of_eventually_mem_ker ((hW y).mdifferentiableAt (by simp))
    (.of_forall hWv) (B y)
  rw [Submodule.starProjection_eq_self_iff.mpr (hBv y)] at hT
  rw [Pi.add_apply, foliatedConn_apply, hT, Submodule.starProjection_add_starProjection_orthogonal]

private lemma inner_leviCivita_vertical_orthogonal {f : M → N} (h : IsRiemannianSubmersion I J f)
    {Z : Π y : M, TangentSpace I y} {x : M} (hZ : MDiffAt (T% Z) x)
    (hZv : ∀ y, Z y ∈ (mfderiv I J f y).ker) (a : TangentSpace I x)
    (ha : a ∈ (mfderiv I J f x).ker) {H₀ : TangentSpace I x} (hH₀ : H₀ ∈ (mfderiv I J f x).kerᗮ) :
    ⟪H₀, leviCivitaConnection I M Z x a⟫ = ⟪H₀, h.oneillT x a (Z x)⟫ := by
  have hT := h.oneillT_apply_of_eventually_mem_ker hZ (.of_forall hZv) a
  rw [Submodule.starProjection_eq_self_iff.mpr ha] at hT
  rw [← Submodule.starProjection_eq_self_iff.mpr hH₀,
    Submodule.inner_starProjection_left_eq_right, real_inner_comm, hT,
    Submodule.starProjection_eq_self_iff.mpr hH₀, real_inner_comm]

variable [T2Space M]

private lemma mdifferentiableAt_oneillT_apply {f : M → N} (h : IsRiemannianSubmersion I J f)
    {A B : Π y : M, TangentSpace I y} {x : M} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    MDiffAt (T% (fun y ↦ h.oneillT y (A y) (B y))) x :=
  (((h.contMDiff_oneillT.mdifferentiable (by simp)) x).clm_bundle_apply
    ((hA x).mdifferentiableAt (by simp))).clm_bundle_apply ((hB x).mdifferentiableAt (by simp))

private lemma mdifferentiableAt_oneillA_apply {f : M → N} (h : IsRiemannianSubmersion I J f)
    {A B : Π y : M, TangentSpace I y} {x : M} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    MDiffAt (T% (fun y ↦ h.oneillA y (A y) (B y))) x :=
  (((h.contMDiff_oneillA.mdifferentiable (by simp)) x).clm_bundle_apply
    ((hA x).mdifferentiableAt (by simp))).clm_bundle_apply ((hB x).mdifferentiableAt (by simp))

private lemma leviCivita_cov_vertical_eq {f : M → N} (h : IsRiemannianSubmersion I J f)
    {B W : Π y : M, TangentSpace I y} {x : M} (hB : CMDiff ∞ (T% B)) (hW : CMDiff ∞ (T% W))
    (hBv : ∀ y, B y ∈ (mfderiv I J f y).ker) (hWv : ∀ y, W y ∈ (mfderiv I J f y).ker)
    (a : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M W y (B y)) x a =
      leviCivitaConnection I M (fun y ↦ foliatedConn I (fun z ↦ (mfderiv I J f z).ker) W y (B y))
        x a + leviCivitaConnection I M (fun y ↦ h.oneillT y (B y) (W y)) x a := by
  have h1 : MDiffAt (T% (fun y ↦ foliatedConn I (fun z ↦ (mfderiv I J f z).ker) W y (B y))) x := by
    simpa only [foliatedConn_apply] using
      mdifferentiableAt_starProjection_ker_cov h hW hB (x := x)
  rw [leviCivita_vertical_split h hW hBv hWv, DFunLike.congr_fun
    ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add h1
      (mdifferentiableAt_oneillT_apply h hB hW (x := x))) a, add_apply]

private lemma exists_contMDiff_vertical_eq {f : M → N} (h : IsRiemannianSubmersion I J f)
    {x : M} {q : TangentSpace I x} (hq : q ∈ (mfderiv I J f x).ker) :
    ∃ Q : Π y : M, TangentSpace I y, CMDiff ∞ (T% Q) ∧
      (∀ y, Q y ∈ (mfderiv I J f y).ker) ∧ Q x = q := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) q
  exact ⟨fun y ↦ (mfderiv I J f y).ker.starProjection (s y),
    (h.contMDiff_starProjection_ker (n := ∞) (by simp)).clm_bundle_apply hs,
    fun _ ↦ Submodule.starProjection_apply_mem _ _,
    by simp [hsx, Submodule.starProjection_eq_self_iff.mpr hq]⟩

/-- **O'Neill vertical curvature equation (`{1}` / Gauss equation for fibers)**: for smooth vertical
vector fields `U, V, W` and any vertical vector `z ∈ ker(df_x)`,
`Rm^M(U, V, W, z) = ⟪R^v(U, V)W, z⟫ + ⟪T_U W, T_V z⟫ - ⟪T_V W, T_U z⟫`. -/
theorem riemannCurvatureTensor_submersion_vertical {f : M → N} (h : IsRiemannianSubmersion I J f)
    {U V W : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hUv : ∀ y, U y ∈ (mfderiv I J f y).ker)
    (hVv : ∀ y, V y ∈ (mfderiv I J f y).ker) (hWv : ∀ y, W y ∈ (mfderiv I J f y).ker)
    (x : M) {z : TangentSpace I x} (hz : z ∈ (mfderiv I J f x).ker) :
    (leviCivitaConnection I M).riemannCurvatureTensor x (U x) (V x) (W x) z =
      inner ℝ (submersionVerticalCurvatureOp I J f U V W x) z +
        inner ℝ (h.oneillT x (U x) (W x)) (h.oneillT x (V x) z) -
        inner ℝ (h.oneillT x (V x) (W x)) (h.oneillT x (U x) z) := by
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  obtain ⟨Z, hZ_cd, hZv, hZx⟩ := exists_contMDiff_vertical_eq h hz
  have hproj (Y : Π y : M, TangentSpace I y) (v : TangentSpace I x) :
      ⟪leviCivitaConnection I M Y x v, z⟫ = ⟪foliatedConn I D Y x v, z⟫ := by
    rw [foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hz]
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B))
      (hAv : ∀ y, A y ∈ D y) (hBv : ∀ y, B y ∈ D y) :
      ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M W y (B y)) x (A x), z⟫ =
        ⟪foliatedConn I D (fun y ↦ foliatedConn I D W y (B y)) x (A x), z⟫ -
          ⟪h.oneillT x (B x) (W x), h.oneillT x (A x) z⟫ := by
    rw [leviCivita_cov_vertical_eq h hB hW hBv hWv, inner_add_left, hproj]
    have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      A (mdifferentiableAt_oneillT_apply h hB hW (x := x)) ((hZ_cd x).mdifferentiableAt (by simp))
    have hzero : (fun y ↦ ⟪h.oneillT y (B y) (W y), Z y⟫) = fun _ ↦ 0 := funext fun y ↦
      Submodule.inner_left_of_mem_orthogonal (hZv y) (h.oneillT_apply_mem_orthogonal_ker _ (hWv y))
    rw [hzero, mvfderiv_const, zero_apply] at hm; dsimp only at hm; rw [hZx] at hm
    have hTA := inner_leviCivita_vertical_orthogonal h ((hZ_cd x).mdifferentiableAt (by simp)) hZv
      (A x) (hAv x) (h.oneillT_apply_mem_orthogonal_ker (B x) (hWv x))
    rw [hZx] at hTA; linarith
  rw [riemannCurvatureTensor_apply, (leviCivitaConnection I M).curvatureTensor_apply x hU hV hW,
    curvatureOperator_apply, inner_sub_left, inner_sub_left, hstep U V hV hUv hVv,
    hstep V U hU hVv hUv, hproj W (mlieBracket I U V x), submersionVerticalCurvatureOp_def]
  simp only [inner_sub_left]; ring

/-- **O'Neill mixed curvature equation (`{2}` / Codazzi equation for fibers)**: for vertical vectors
`u, v, w ∈ ker(df_x)` and a horizontal vector `ξ ∈ (ker(df_x))ᗮ`,
`Rm^M(u, v, w, ξ) = ⟪((∇_u T)_v w - (∇_v T)_u w), ξ⟫`. -/
theorem riemannCurvatureTensor_submersion_mixed_one {f : M → N} (h : IsRiemannianSubmersion I J f)
    (x : M) {u v w ξ : TangentSpace I x} (hu : u ∈ (mfderiv I J f x).ker)
    (hv : v ∈ (mfderiv I J f x).ker) (hw : w ∈ (mfderiv I J f x).ker)
    (hξ : ξ ∈ (mfderiv I J f x).kerᗮ) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w ξ =
      inner ℝ
        ((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
          h.oneillT x u v w -
         (leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
          h.oneillT x v u w) ξ := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  -- Step 1: Extend vertical tangent vectors `u, v, w` to smooth vertical vector fields `U, V, W`.
  obtain ⟨U, hU, hUv, hUx⟩ := exists_contMDiff_vertical_eq h hu
  obtain ⟨V, hV, hVv, hVx⟩ := exists_contMDiff_vertical_eq h hv
  obtain ⟨W, hW, hWv, hWx⟩ := exists_contMDiff_vertical_eq h hw
  -- Step 2: Expand `(∇_a T)_{A} B` against horizontal `ξ` using the vertical/horizontal split.
  have hhom_step (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) (hBv : ∀ y, B y ∈ D y) (a : TangentSpace I x) (ha : a ∈ D x) :
      ⟪(leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
          h.oneillT x a (A x) (B x), ξ⟫ =
        ⟪leviCivitaConnection I M (fun y ↦ h.oneillT y (A y) (B y)) x a, ξ⟫ -
          ⟪h.oneillT x (foliatedConn I D A x a) (B x), ξ⟫ -
          ⟪h.oneillT x (A x) (foliatedConn I D B x a), ξ⟫ := by
    rw [hom_hom_apply_tangent h.oneillT ((h.contMDiff_oneillT.mdifferentiable (by simp)) x)
      ((hA x).mdifferentiableAt (by simp)) ((hB x).mdifferentiableAt (by simp))]
    have hsplitA : leviCivitaConnection I M A x a =
        foliatedConn I D A x a + (D x)ᗮ.starProjection (leviCivitaConnection I M A x a) := by
      rw [foliatedConn_apply]; exact (Submodule.starProjection_add_starProjection_orthogonal _).symm
    have hTb := h.oneillT_apply_of_eventually_mem_ker ((hB x).mdifferentiableAt (by simp))
      (.of_forall hBv) a
    rw [Submodule.starProjection_eq_self_iff.mpr ha] at hTb
    have hsplitB : leviCivitaConnection I M B x a =
        foliatedConn I D B x a + h.oneillT x a (B x) := by
      rw [foliatedConn_apply, hTb, Submodule.starProjection_add_starProjection_orthogonal]
    have hT_A_h : h.oneillT x ((D x)ᗮ.starProjection (leviCivitaConnection I M A x a)) (B x) = 0 :=
      by rw [← h.oneillT_starProjection_ker, (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (Submodule.starProjection_apply_mem (D x)ᗮ _), map_zero, zero_apply]
    rw [inner_sub_left, inner_sub_left, hsplitA, hsplitB, map_add, add_apply, hT_A_h, add_zero,
      map_add, inner_add_left, Submodule.inner_right_of_mem_orthogonal
        (h.oneillT_apply_mem_ker (A x) (h.oneillT_apply_mem_orthogonal_ker a (hBv x))) hξ, add_zero]
  -- Step 3: Compute `⟪∇_A ∇_W B, ξ⟫`, involutivity of `[U, V]`, and conclude Codazzi `{2}`.
  have hnab (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B))
      (hAv : ∀ y, A y ∈ D y) (hBv : ∀ y, B y ∈ D y) :
      ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M W y (B y)) x (A x), ξ⟫ =
        ⟪h.oneillT x (A x) (foliatedConn I D W x (B x)), ξ⟫ +
          ⟪leviCivitaConnection I M (fun y ↦ h.oneillT y (B y) (W y)) x (A x), ξ⟫ := by
    have h1' : MDiffAt (T% (fun y ↦ foliatedConn I D W y (B y))) x := by
      simpa only [foliatedConn_apply] using
        mdifferentiableAt_starProjection_ker_cov h hW hB (x := x)
    rw [leviCivita_cov_vertical_eq h hB hW hBv hWv, inner_add_left, real_inner_comm ξ _,
      inner_leviCivita_vertical_orthogonal h h1' (fun _ ↦ foliatedConn_mem D _ _ _) (A x) (hAv x)
        hξ, real_inner_comm _ ξ]
  have hbr_ker : mlieBracket I U V x ∈ D x :=
    (h.isSubmersion.contMDiff x).mlieBracket_mem_ker_mfderiv
      (by simp [minSmoothness_of_isRCLikeNormedField]) ((hU x).mdifferentiableAt (by simp))
      ((hV x).mdifferentiableAt (by simp)) (.of_forall hUv) (.of_forall hVv)
  have htor : foliatedConn I D V x (U x) - foliatedConn I D U x (V x) = mlieBracket I U V x := by
    rw [foliatedConn_apply, foliatedConn_apply, ← map_sub, leviCivita_sub_eq_mlieBracket hU hV,
      Submodule.starProjection_eq_self_iff.mpr hbr_ker]
  rw [riemannCurvatureTensor_apply, ← hUx, ← hVx, ← hWx,
    (leviCivitaConnection I M).curvatureTensor_apply x hU hV hW, curvatureOperator_apply,
    inner_sub_left, inner_sub_left, hnab U V hV hUv hVv, hnab V U hU hVv hUv,
    real_inner_comm ξ (leviCivitaConnection I M W x _),
    inner_leviCivita_vertical_orthogonal h ((hW x).mdifferentiableAt (by simp)) hWv _ hbr_ker hξ,
    real_inner_comm _ ξ, ← htor, map_sub, sub_apply, inner_sub_left]
  have ha1 := hhom_step V W hV hW hWv (U x) (hUv x)
  have ha2 := hhom_step U W hU hW hWv (V x) (hVv x)
  rw [hUx, hVx, hWx] at ha1 ha2 ⊢; rw [inner_sub_left, ha1, ha2]; ring

private def mixedTwoMid {f : M → N} (h : IsRiemannianSubmersion I J f) (x : M)
    (X Y U V : Π y : M, TangentSpace I y) : ℝ :=
  ⟪leviCivitaConnection I M (fun y ↦ h.oneillT y (U y) (V y)) x (X x), Y x⟫ -
    ⟪h.oneillT x (U x) ((mfderiv I J f x).ker.starProjection
      (leviCivitaConnection I M V x (X x))), Y x⟫ +
    ⟪leviCivitaConnection I M (fun y ↦ h.oneillA y (X y) (Y y)) x (U x), V x⟫ +
    ⟪h.oneillA x (X x) (V x), leviCivitaConnection I M Y x (U x)⟫ -
    ⟪h.oneillT x ((mfderiv I J f x).ker.starProjection
      (leviCivitaConnection I M U x (X x))) (V x), Y x⟫

private lemma curvatureTensor_submersion_mixed_two_eq {f : M → N} (h : IsRiemannianSubmersion I J f)
    (x : M) {X Y U V : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hXh : ∀ y, X y ∈ (mfderiv I J f y).kerᗮ) (hYh : ∀ y, Y y ∈ (mfderiv I J f y).kerᗮ)
    (hUv : ∀ y, U y ∈ (mfderiv I J f y).ker) (hVv : ∀ y, V y ∈ (mfderiv I J f y).ker)
    (hXU_ker : mlieBracket I X U x ∈ (mfderiv I J f x).ker) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (X x) (U x) (V x), Y x⟫ =
      mixedTwoMid h x X Y U V - ⟪h.oneillT x (U x) (X x), h.oneillT x (V x) (Y x)⟫ := by
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  -- Step 1: Decompose `∇_V X` and evaluate `⟪∇_X ∇_V U, Y⟫`.
  have hX_split : (fun y ↦ leviCivitaConnection I M V y (X y)) =
      (fun y ↦ (D y).starProjection (leviCivitaConnection I M V y (X y))) +
        fun y ↦ h.oneillA y (X y) (V y) := funext fun y ↦ by
    have hA := h.oneillA_apply_of_eventually_mem_ker ((hV y).mdifferentiableAt (by simp))
      (.of_forall hVv) (X y)
    rw [Submodule.starProjection_eq_self_iff.mpr (hXh y)] at hA
    rw [Pi.add_apply, hA, Submodule.starProjection_add_starProjection_orthogonal]
  have ht1 : ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M V y (U y)) x (X x), Y x⟫ =
      ⟪h.oneillA x (X x) (foliatedConn I D V x (U x)), Y x⟫ +
        ⟪leviCivitaConnection I M (fun y ↦ h.oneillT y (U y) (V y)) x (X x), Y x⟫ := by
    have hCovU_fc : MDiffAt (T% (fun y ↦ foliatedConn I D V y (U y))) x := by
      simpa only [foliatedConn_apply] using
        mdifferentiableAt_starProjection_ker_cov h hV hU (x := x)
    rw [leviCivita_cov_vertical_eq h hU hV hUv hVv, inner_add_left]
    have hA := h.oneillA_apply_of_eventually_mem_ker hCovU_fc
      (.of_forall fun y ↦ foliatedConn_mem D _ _ _) (X x)
    rw [Submodule.starProjection_eq_self_iff.mpr (hXh x)] at hA
    conv_lhs => arg 1; rw [← Submodule.starProjection_eq_self_iff.mpr (hYh x),
      ← Submodule.inner_starProjection_left_eq_right, ← hA]
  -- Step 2: Evaluate `⟪∇_U ∇_V X, Y⟫` via metric compatibility and skew-symmetry of `A`.
  have ht2 : ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M V y (X y)) x (U x), Y x⟫ =
      ⟪h.oneillT x (U x) ((D x).starProjection (leviCivitaConnection I M V x (X x))), Y x⟫ -
        (⟪leviCivitaConnection I M (fun y ↦ h.oneillA y (X y) (Y y)) x (U x), V x⟫ -
          ⟪h.oneillA x (X x) (foliatedConn I D V x (U x)), Y x⟫ +
          ⟪h.oneillA x (X x) (V x), leviCivitaConnection I M Y x (U x)⟫) := by
    have hCovVX_md := mdifferentiableAt_starProjection_ker_cov h hV hX (x := x)
    have hCovAV_md := mdifferentiableAt_oneillA_apply h hX hV (x := x)
    have hm1 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      U hCovAV_md ((hY x).mdifferentiableAt (by simp))
    have hm2 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      U (mdifferentiableAt_oneillA_apply h hX hY (x := x)) ((hV x).mdifferentiableAt (by simp))
    have heq : (fun y ↦ ⟪h.oneillA y (X y) (Y y), V y⟫) =
        -(fun y ↦ ⟪h.oneillA y (X y) (V y), Y y⟫) := funext fun y ↦ by
      rw [Pi.neg_apply, h.inner_oneillA, real_inner_comm]
    rw [heq, mvfderiv_neg, neg_apply, hm1] at hm2
    have h1_c : ⟪h.oneillA x (X x) (Y x), leviCivitaConnection I M V x (U x)⟫ =
        -⟪h.oneillA x (X x) (foliatedConn I D V x (U x)), Y x⟫ := by
      rw [← Submodule.starProjection_eq_self_iff.mpr (h.oneillA_apply_mem_ker (X x) (hYh x)),
        Submodule.inner_starProjection_left_eq_right, ← foliatedConn_apply D,
        real_inner_comm, h.inner_oneillA]; ring
    rw [hX_split, DFunLike.congr_fun ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
        hCovVX_md hCovAV_md) (U x), add_apply, inner_add_left,
      real_inner_comm (Y x) (leviCivitaConnection I M _ x (U x)),
      inner_leviCivita_vertical_orthogonal h hCovVX_md
        (fun _ ↦ Submodule.starProjection_apply_mem _ _) (U x) (hUv x) (hYh x),
      real_inner_comm _ (Y x)]; linarith
  -- Step 3: Evaluate the bracket term `⟪∇_[X, U] V, Y⟫` and combine into `mixedTwoMid`.
  have hbr_T : ⟪leviCivitaConnection I M V x (mlieBracket I X U x), Y x⟫ =
      ⟪h.oneillT x ((D x).starProjection (leviCivitaConnection I M U x (X x))) (V x), Y x⟫ +
        ⟪h.oneillT x (U x) (X x), h.oneillT x (V x) (Y x)⟫ := by
    rw [real_inner_comm (Y x) _, inner_leviCivita_vertical_orthogonal h
      ((hV x).mdifferentiableAt (by simp)) hVv _ hXU_ker (hYh x), real_inner_comm _ (Y x)]
    have hT' := h.oneillT_apply_of_eventually_mem_orthogonal_ker
      ((hX x).mdifferentiableAt (by simp)) (.of_forall hXh) (U x)
    rw [Submodule.starProjection_eq_self_iff.mpr (hUv x)] at hT'
    have hsplit_XU : mlieBracket I X U x =
        (D x).starProjection (leviCivitaConnection I M U x (X x)) - h.oneillT x (U x) (X x) := by
      rw [← Submodule.starProjection_eq_self_iff.mpr hXU_ker,
        ← leviCivita_sub_eq_mlieBracket hX hU, map_sub, hT']
    have h2T : ⟪h.oneillT x (h.oneillT x (U x) (X x)) (V x), Y x⟫ =
        -⟪h.oneillT x (U x) (X x), h.oneillT x (V x) (Y x)⟫ := by
      rw [h.oneillT_comm (h.oneillT_apply_mem_ker (U x) (hXh x)) (hVv x), h.inner_oneillT]
    rw [hsplit_XU, map_sub, sub_apply, inner_sub_left, h2T, sub_neg_eq_add]
  rw [mixedTwoMid, (leviCivitaConnection I M).curvatureTensor_apply x hX hU hV,
    curvatureOperator_apply, inner_sub_left, inner_sub_left, ht1, ht2, hbr_T]; ring

private lemma hom_oneillT_add_hom_oneillA_mixed_two {f : M → N} (h : IsRiemannianSubmersion I J f)
    (x : M) {X Y U V : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hXh : ∀ y, X y ∈ (mfderiv I J f y).kerᗮ) (hYh : ∀ y, Y y ∈ (mfderiv I J f y).kerᗮ)
    (hUv : ∀ y, U y ∈ (mfderiv I J f y).ker) (hVv : ∀ y, V y ∈ (mfderiv I J f y).ker)
    (hXU_ker : mlieBracket I X U x ∈ (mfderiv I J f x).ker)
    (hUY_ker : mlieBracket I U Y x ∈ (mfderiv I J f x).ker) :
    ⟪(leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
          h.oneillT x (X x) (U x) (V x), Y x⟫ +
        ⟪(leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom (leviCivitaConnection I M))
          h.oneillA x (U x) (X x) (Y x), V x⟫ =
      mixedTwoMid h x X Y U V - ⟪h.oneillA x (X x) (U x), h.oneillA x (Y x) (V x)⟫ := by
  let D : Π y : M, Submodule ℝ (TangentSpace I y) := fun y ↦ (mfderiv I J f y).ker
  -- Step 1: Expand `(∇_X T)_U V` and `(∇_U A)_X Y` via the homomorphism connection Leibniz rule.
  have hhom_T := hom_hom_apply_tangent h.oneillT ((h.contMDiff_oneillT.mdifferentiable (by simp)) x)
    ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp)) (X x)
  have hhom_A := hom_hom_apply_tangent h.oneillA ((h.contMDiff_oneillA.mdifferentiable (by simp)) x)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) (U x)
  have h2_c : ⟪h.oneillT x (U x) (leviCivitaConnection I M V x (X x)), Y x⟫ =
      ⟪h.oneillT x (U x) ((D x).starProjection (leviCivitaConnection I M V x (X x))), Y x⟫ := by
    have hA := h.oneillA_apply_of_eventually_mem_ker ((hV x).mdifferentiableAt (by simp))
      (.of_forall hVv) (X x)
    rw [Submodule.starProjection_eq_self_iff.mpr (hXh x)] at hA
    conv_lhs => rw [← (D x).starProjection_add_starProjection_orthogonal
      (leviCivitaConnection I M V x (X x)), ← hA]
    rw [map_add, inner_add_left, Submodule.inner_right_of_mem_orthogonal
      (h.oneillT_apply_mem_ker (U x) (h.oneillA_apply_mem_orthogonal_ker (X x) (hVv x))) (hYh x),
      add_zero]
  -- Step 2: Express horizontal projections of `∇_X U` and `∇_Y U` via `oneillA`.
  have hP_hor {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (hZh : ∀ y, Z y ∈ (D y)ᗮ)
      (hZU : mlieBracket I U Z x ∈ D x) :
      (D x)ᗮ.starProjection (leviCivitaConnection I M Z x (U x)) = h.oneillA x (Z x) (U x) := by
    have hA := h.oneillA_apply_of_eventually_mem_ker ((hU x).mdifferentiableAt (by simp))
      (.of_forall hUv) (Z x)
    rw [Submodule.starProjection_eq_self_iff.mpr (hZh x)] at hA
    have h1 : leviCivitaConnection I M Z x (U x) =
        leviCivitaConnection I M U x (Z x) + mlieBracket I U Z x := by
      rw [← leviCivita_sub_eq_mlieBracket hU hZ]; abel
    rw [h1, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hZU, add_zero, hA]
  have hUX_ker : mlieBracket I U X x ∈ D x := by
    rw [mlieBracket_swap_apply (V := U) (W := X)]; exact Submodule.neg_mem _ hXU_ker
  have hA1 : ⟪h.oneillA x (leviCivitaConnection I M X x (U x)) (Y x), V x⟫ =
      ⟪h.oneillA x (X x) (U x), h.oneillA x (Y x) (V x)⟫ := by
    rw [← h.oneillA_starProjection_orthogonal_ker, hP_hor hX hXh hUX_ker,
      h.oneillA_antisymm (h.oneillA_apply_mem_orthogonal_ker (X x) (hUv x)) (hYh x),
      inner_neg_left, h.inner_oneillA, neg_neg]
  have hA2 : ⟪h.oneillA x (X x) (leviCivitaConnection I M Y x (U x)), V x⟫ =
      -⟪h.oneillA x (X x) (V x), leviCivitaConnection I M Y x (U x)⟫ := by
    have hsp : leviCivitaConnection I M Y x (U x) =
        (D x).starProjection (leviCivitaConnection I M Y x (U x)) + h.oneillA x (Y x) (U x) := by
      rw [← hP_hor hY hYh hUY_ker, Submodule.starProjection_add_starProjection_orthogonal]
    conv_lhs => rw [hsp, map_add, inner_add_left, Submodule.inner_left_of_mem_orthogonal (hVv x)
      (h.oneillA_apply_mem_orthogonal_ker (X x) (Submodule.starProjection_apply_mem _ _)), zero_add]
    conv_rhs => rw [hsp, inner_add_right, Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem _ _) (h.oneillA_apply_mem_orthogonal_ker (X x) (hVv x)),
      zero_add]
    rw [h.inner_oneillA, real_inner_comm]
  -- Step 3: Assemble the combined sum into `mixedTwoMid - ⟪A_X U, A_Y V⟫`.
  rw [mixedTwoMid, hhom_T, hhom_A, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    ← h.oneillT_starProjection_ker x (leviCivitaConnection I M U x (X x)), h2_c, hA1, hA2]; ring

variable [T2Space N]

omit [T2Space M] in
private lemma exists_contMDiff_basic_horizontal_eq {f : M → N} (h : IsRiemannianSubmersion I J f)
    {x : M} {ξ : TangentSpace I x} (hξ : ξ ∈ (mfderiv I J f x).kerᗮ) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧
      (∀ y, X y ∈ (mfderiv I J f y).kerᗮ) ∧ X x = ξ ∧
      ∀ {U : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) →
        (∀ y, U y ∈ (mfderiv I J f y).ker) → mlieBracket I X U x ∈ (mfderiv I J f x).ker := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold J ((∞ : ℕ∞ω) + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨X₀, hX₀, hX₀x⟩ :=
    FiberBundle.exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (mfderiv I J f x ξ)
  have hX : CMDiff ∞ (T% (fun y ↦ h.horizontalLift y (X₀ (f y)))) :=
    fun y ↦ h.contMDiffAt_horizontalLift (hX₀ (f y)) (by simp)
  exact ⟨_, hX, fun y ↦ h.horizontalLift_mem_orthogonal_ker y _,
    by simp [hX₀x, h.horizontalLift_mfderiv_of_mem x hξ], fun hU hUv ↦
      (h.isSubmersion.contMDiff x).mlieBracket_mem_ker_mfderiv_of_eventually_related
        (by simp [minSmoothness_of_isRCLikeNormedField]) ((hX x).mdifferentiableAt (by simp))
        ((hU x).mdifferentiableAt (by simp)) ((hX₀ (f x)).mdifferentiableAt (by simp))
        (.of_forall fun y ↦ h.mfderiv_horizontalLift y _) (.of_forall hUv)⟩

/-- **O'Neill mixed curvature equation (`{3}`)**: for horizontal vectors `ξ, η ∈ (ker(df_x))ᗮ`
and vertical vectors `u, v ∈ ker(df_x)`,
`Rm^M(ξ, u, v, η) = ⟪((∇_ξ T)_u v), η⟫ + ⟪((∇_u A)_ξ η), v⟫ - ⟪T_u ξ, T_v η⟫ + ⟪A_ξ u, A_η v⟫`. -/
theorem riemannCurvatureTensor_submersion_mixed_two {f : M → N} (h : IsRiemannianSubmersion I J f)
    (x : M) {ξ η u v : TangentSpace I x} (hξ : ξ ∈ (mfderiv I J f x).kerᗮ)
    (hη : η ∈ (mfderiv I J f x).kerᗮ) (hu : u ∈ (mfderiv I J f x).ker)
    (hv : v ∈ (mfderiv I J f x).ker) :
    (leviCivitaConnection I M).riemannCurvatureTensor x ξ u v η =
      inner ℝ ((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom
          (leviCivitaConnection I M)) h.oneillT x ξ u v) η +
        inner ℝ ((leviCivitaConnection I M).hom ((leviCivitaConnection I M).hom
          (leviCivitaConnection I M)) h.oneillA x u ξ η) v -
        inner ℝ (h.oneillT x u ξ) (h.oneillT x v η) +
        inner ℝ (h.oneillA x ξ u) (h.oneillA x η v) := by
  obtain ⟨X, hX, hXh, hXx, hXbr⟩ := exists_contMDiff_basic_horizontal_eq h hξ
  obtain ⟨Y, hY, hYh, hYx, hYbr⟩ := exists_contMDiff_basic_horizontal_eq h hη
  obtain ⟨U, hU, hUv, hUx⟩ := exists_contMDiff_vertical_eq h hu
  obtain ⟨V, hV, hVv, hVx⟩ := exists_contMDiff_vertical_eq h hv
  have hUY_ker : mlieBracket I U Y x ∈ (mfderiv I J f x).ker := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    rw [mlieBracket_swap_apply (V := U) (W := Y)]; exact Submodule.neg_mem _ (hYbr hU hUv)
  have hcurv := curvatureTensor_submersion_mixed_two_eq h x hX hY hU hV hXh hYh hUv hVv
    (hXbr hU hUv)
  have hhom := hom_oneillT_add_hom_oneillA_mixed_two h x hX hY hU hV hXh hYh hUv hVv
    (hXbr hU hUv) hUY_ker
  rw [riemannCurvatureTensor_apply, ← hXx, ← hUx, ← hVx, ← hYx, hcurv]; linarith

-- **Submersion O'Neill dichotomy example**: the Heisenberg submersion `Nil.baseProj` has
-- totally geodesic fibers (`T = 0`, `A ≠ 0`), whereas the exponential warped product `ℝ ×_{exp} ℝ`
-- has integrable horizontal distribution (`A = 0`) and non-totally-geodesic fibers (`T ≠ 0`).
example :
    ((∀ p : Nil, Nil.isRiemannianSubmersion_baseProj.oneillT p = 0) ∧
        (∃ p : Nil, Nil.isRiemannianSubmersion_baseProj.oneillA p ≠ 0)) ∧
      (let gℝ : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        let gw := gℝ.warpedProdTangentSpace Real.exp
          (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero gℝ
        let _ : RiemannianBundle (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
          ⟨gw.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × ℝ)
            (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :=
          Bundle.instIsContMDiffRiemannianBundle gw
        ∃ (hw : IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ) ℝ Real.exp), (∀ p : ℝ × ℝ,
            (isRiemannianSubmersion_fst_of_isWarpedProduct Real.exp hw).oneillA p = 0) ∧
          (isRiemannianSubmersion_fst_of_isWarpedProduct Real.exp hw).oneillT
            ((0 : ℝ), (0 : ℝ)) ≠ 0) := by
  refine ⟨⟨Nil.oneillT_baseProj_eq_zero,
    Nil.exists_oneillA_baseProj_ne_zero.elim fun p hp ↦ ⟨p, hp.2⟩⟩, ?_⟩; intro gℝ gw _ _
  have hw : IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ) ℝ Real.exp := ⟨fun p v w ↦ by
    change gw.inner p v w = _; dsimp only [gw]
    rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]
    simp only [gℝ, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl⟩
  refine ⟨hw, fun p ↦ oneillA_fst_of_isWarpedProduct (Real.contDiff_exp (n := ∞)).contMDiff hw p,
    fun hT0 ↦ ?_⟩
  let p₀ : ℝ × ℝ := ((0 : ℝ), (0 : ℝ))
  let u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p₀ :=
    (tangentSpaceProdEquiv p₀).symm (0, (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ))
  have hu : u ∈ (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (@Prod.fst ℝ ℝ) p₀).ker := by
    rw [mem_ker_mfderiv_fst_iff 𝓘(ℝ) 𝓘(ℝ), ContinuousLinearEquiv.apply_symm_apply]
  have hval := oneillT_fst_vertical_of_isWarpedProduct
    (Real.contDiff_exp (n := ∞)).contMDiff hw p₀ hu hu
  dsimp only at hval; rw [hT0, zero_apply, zero_apply] at hval
  have h1 := congrArg (fun z ↦ (tangentSpaceProdEquiv p₀ z).1) hval.symm
  simp only [u, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero] at h1
  have hgrad : mgradient 𝓘(ℝ) Real.exp 0 = (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm (1 : ℝ) := by
    apply ext_inner_right ℝ; intro z
    rw [inner_mgradient, mvfderiv, (Real.hasDerivAt_exp 0).hasFDerivAt.hasMFDerivAt.mfderiv]
    simp [Real.exp_zero]; rfl
  rw [hgrad, real_inner_self_eq_norm_sq] at h1; norm_num at h1

end ONeillEquations

end PaperLib.Geometry.Riemannian

end
