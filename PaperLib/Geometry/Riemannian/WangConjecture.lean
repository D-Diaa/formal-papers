/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryGeometry
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Wang and Guo–Wang Conjectures for Harmonic Functions with Nonlinear Neumann Boundary Condition

Formalization under standard Lean axioms of the open conjectures of Wang (2021) and Guo–Wang
(2020) for positive harmonic functions solving `∂u/∂ν + λ u = u^q` on compact Riemannian
`(n + 1)`-manifolds with boundary (`2 ≤ n`), the Escobar–Wang model bubble on `FlatClosedBall n`,
its umbilic-Hessian classification, and curvature/rigidity verification on `FlatClosedBall n`.
Following `Mathlib`'s `RiemannHypothesis` pattern, open conjectures are `Prop` predicates.

## Main declarations

* `PaperLib.Geometry.Riemannian.IsPositiveHarmonicNonlinearNeumann`,
  `PaperLib.Geometry.Riemannian.HasBoundarySecondFundamentalFormGE`,
  `PaperLib.Geometry.Riemannian.HasNonnegRicci`,
  `PaperLib.Geometry.Riemannian.isPositiveHarmonicNonlinearNeumann_const`,
  `PaperLib.Geometry.Riemannian.isConvexBoundary_of_hasBoundarySecondFundamentalFormGE`,
  `PaperLib.Geometry.Riemannian.scalarCurvature_nonneg_of_hasNonnegRicci`
* `PaperLib.Geometry.Riemannian.modelBallHarmonicBubble`,
  `PaperLib.Geometry.Riemannian.isPositiveHarmonicNonlinearNeumann_modelBallHarmonicBubble`,
  `PaperLib.Geometry.Riemannian.not_const_modelBallHarmonicBubble_of_ne_zero`
* `PaperLib.Geometry.Riemannian.flatClosedBall_classification_of_umbilic_hessian`,
  `PaperLib.Geometry.Riemannian.flatClosedBall_classification_critical_of_umbilic_hessian`
* `PaperLib.Geometry.Riemannian.WangConjectureAt`,
  `PaperLib.Geometry.Riemannian.WangConjecture`,
  `PaperLib.Geometry.Riemannian.GuoWangConjectureAt`,
  `PaperLib.Geometry.Riemannian.GuoWangConjecture`,
  `PaperLib.Geometry.Riemannian.hasNonnegRicci_flatClosedBall`,
  `PaperLib.Geometry.Riemannian.exists_not_hasNonnegRicci`,
  `PaperLib.Geometry.Riemannian.hasBoundarySecondFundamentalFormGE_one_flatClosedBall`,
  `PaperLib.Geometry.Riemannian.hasBoundarySecondFundamentalFormGE_flatClosedBall_iff`,
  `PaperLib.Geometry.Riemannian.guoWangConjectureAt_of_wangConjectureAt`,
  `PaperLib.Geometry.Riemannian.guoWangConjectureAt_of_wangConjecture`,
  `PaperLib.Geometry.Riemannian.guoWangConjecture_of_wangConjecture`

## References

* J. F. Escobar, *Conformal Deformation of a Riemannian Metric to a Scalar Flat Metric with
  Constant Mean Curvature on the Boundary*, Ann. of Math. 136 (1992), doi:10.2307/2946545.
* J. F. Escobar, *The Yamabe problem on manifolds with boundary*, J. Differential Geom. 35 (1992),
  doi:10.4310/jdg/1214447805.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Amer. Math. Soc.,
  2000, doi:10.1090/cln/005.
* T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Springer, 1982,
  doi:10.1007/978-1-4612-5734-9.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, doi:10.1007/978-3-642-61798-0.
* Q. Guo, F. Hang, and X. Wang, *Liouville-type theorems on manifolds with nonnegative curvature
  and strictly convex boundary*, Math. Res. Lett. 28 (2021), doi:10.4310/mrl.2021.v28.n5.a6.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter InnerProductSpace Metric Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold RealInnerProductSpace

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Positive Harmonic Nonlinear-Neumann PDE and Curvature Lower Bounds -/

section PDEAndCurvaturePredicates

section SmoothPDE

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instSmoothPDEIsContMDiffRiemannianBundleOne :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- Smooth (`C^∞`) positive solution of `Δ u = 0` on `M` and `⟪∇ u, ν⟫ + lam * u = u ^ q` on
`∂M`. -/
def IsPositiveHarmonicNonlinearNeumann (q lam : ℝ) (u : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u ∧ (∀ x : M, 0 < u x) ∧
    (∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0) ∧
    ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
      inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) + lam * u x = (u x) ^ q

/-- Characterization of `IsPositiveHarmonicNonlinearNeumann`. -/
@[grind =]
theorem isPositiveHarmonicNonlinearNeumann_iff (q lam : ℝ) (u : M → ℝ) :
    IsPositiveHarmonicNonlinearNeumann n M q lam u ↔ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u ∧
      (∀ x : M, 0 < u x) ∧ (∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0) ∧
      ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) + lam * u x = (u x) ^ q :=
  Iff.rfl

/-- **Constant solution witness**: for `q > 1` and `lam > 0`, `u ≡ lam ^ (1 / (q - 1))` solves
`IsPositiveHarmonicNonlinearNeumann n M q lam`. -/
theorem isPositiveHarmonicNonlinearNeumann_const {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam) :
    IsPositiveHarmonicNonlinearNeumann n M q lam (fun _ : M ↦ lam ^ (1 / (q - 1))) := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  let c : ℝ := lam ^ (1 / (q - 1))
  have hgrad0 : ∀ x : M, mgradient (𝓡∂ (n + 1)) (fun _ : M ↦ c) x = 0 := fun x ↦
    ext_inner_right ℝ fun v ↦ by rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  refine ⟨contMDiff_const, fun _ ↦ Real.rpow_pos_of_pos hlam _, fun x ↦ ?_, fun x _ ↦ ?_⟩
  · have hmd : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) (fun _ : M ↦ c))) x :=
      (contMDiffAt_mgradient (n := 1) (contMDiff_const (c := c) x)).mdifferentiableAt (by simp)
    have hsub := (leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.sub hmd hmd
    rw [sub_self, sub_self] at hsub
    rw [laplaceBeltrami_def, show mgradient (𝓡∂ (n + 1)) (fun _ : M ↦ c) = 0 from funext hgrad0,
      divergence_def, hsub]; simp
  · rw [hgrad0 x, inner_zero_left, zero_add, ← Real.rpow_one_add' hlam.le (by positivity),
      ← Real.rpow_mul hlam.le]
    have : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'; congr 1; field_simp; ring

end SmoothPDE

section C2Boundary

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Tangential boundary second fundamental form lower bound `II_x(v, v) ≥ c ‖v‖ ^ 2` on `∂M`. -/
def HasBoundarySecondFundamentalFormGE (c : ℝ) : Prop :=
  ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x),
    inner ℝ v (unitOutwardNormal hx) = 0 → c * ‖v‖ ^ 2 ≤ boundarySecondFundamentalForm hx v v

/-- Characterization of `HasBoundarySecondFundamentalFormGE`. -/
@[grind =]
theorem hasBoundarySecondFundamentalFormGE_iff (c : ℝ) :
    HasBoundarySecondFundamentalFormGE n M c ↔
      ∀ (x : M) (hx : x ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) x),
        inner ℝ v (unitOutwardNormal hx) = 0 →
          c * ‖v‖ ^ 2 ≤ boundarySecondFundamentalForm hx v v := Iff.rfl

variable {n M} in
/-- Any nonnegative tangential lower bound `II ≥ c ≥ 0` implies `IsConvexBoundary`. -/
theorem isConvexBoundary_of_hasBoundarySecondFundamentalFormGE
    {c : ℝ} (hc : 0 ≤ c) (hII : HasBoundarySecondFundamentalFormGE n M c) :
    IsConvexBoundary n M := by
  rw [isConvexBoundary_iff]; intro x hx v
  let ν := unitOutwardNormal hx; let vT := v - inner ℝ v ν • ν
  have hvT : inner ℝ vT ν = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal]
    ring
  have hII_eq : boundarySecondFundamentalForm hx v v = boundarySecondFundamentalForm hx vT vT := by
    conv_lhs => rw [show v = vT + inner ℝ v ν • ν by simp [vT]]
    simp only [ν, boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
      boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
      boundarySecondFundamentalForm_unitOutwardNormal_left,
      boundarySecondFundamentalForm_unitOutwardNormal_right, mul_zero, add_zero]
  rw [hII_eq]; exact (mul_nonneg hc (sq_nonneg ‖vT‖)).trans (hII x hx vT hvT)

end C2Boundary

section SmoothRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Nonnegative Ricci curvature `Ric(v, v) ≥ 0` on a smooth Riemannian manifold `M`. -/
def HasNonnegRicci : Prop :=
  ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v

/-- Characterization of `HasNonnegRicci`. -/
@[grind =]
theorem hasNonnegRicci_iff : HasNonnegRicci I M ↔
    ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v := Iff.rfl

variable {I M} in
/-- Nonnegative Ricci curvature implies nonnegative scalar curvature everywhere on `M`. -/
theorem scalarCurvature_nonneg_of_hasNonnegRicci (h : HasNonnegRicci I M) (x : M) :
    0 ≤ (leviCivitaConnection I M).scalarCurvature x := by
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦ h x _

end SmoothRicci

end PDEAndCurvaturePredicates

/-! ### Private Euclidean Quadratic, Tangent-Lift, and Power-Chain Helpers -/

section PrivateHelpers

private lemma euclidean_rb (n : ℕ) (k : ℕ∞ω) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k
      (EuclideanSpace ℝ (Fin (n + 1))) (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

private lemma unitDir_norm_and_inner {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ inner ℝ (‖v‖⁻¹ • v) v = ‖v‖ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne'], ?_⟩
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hpos.ne']

private def quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := (α / 2) * ‖y‖ ^ 2 + inner ℝ y b + c

private lemma contDiff_quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    {k : ℕ∞ω} : ContDiff ℝ k (quadPoly α b c) := ((contDiff_const.mul (contDiff_norm_sq ℝ)).add
  (contDiff_id.inner ℝ contDiff_const)).add contDiff_const

private lemma hasFDerivAt_quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (quadPoly α b c) (innerSL ℝ (α • y + b)) y := by
  have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ inner ℝ w b)
      (innerSL ℝ b) y := by
    rw [show (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ inner ℝ w b) = ⇑(innerSL ℝ b) from by
      ext w; simp [real_inner_comm]]; exact (innerSL ℝ b).hasFDerivAt
  unfold quadPoly
  convert (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (α / 2)).fun_add hin).fun_add
    (hasFDerivAt_const c y) using 1
  ext w; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, add_zero]; ring

private lemma gradient_quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ∇ (quadPoly α b c) y = α • y + b :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, (hasFDerivAt_quadPoly α b c y).fderiv, innerSL_apply_apply]

private lemma fderiv_fderiv_quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : fderiv ℝ (fderiv ℝ (quadPoly α b c)) y =
      α • (innerSL ℝ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) := by
  let T := α • (innerSL ℝ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  have hf_eq : fderiv ℝ (quadPoly α b c) = fun z ↦ T z + innerSL ℝ b := by
    ext z w; rw [(hasFDerivAt_quadPoly α b c z).fderiv]
    simp only [T, smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left]
  rw [hf_eq]; simpa only [add_zero] using
    (T.hasFDerivAt.fun_add (hasFDerivAt_const (𝕜 := ℝ) (innerSL ℝ b) y)).fderiv

private lemma laplacian_quadPoly {n : ℕ} (α : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Δ (quadPoly α b c) y = ((n + 1 : ℕ) : ℝ) * α := by
  let eb := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (quadPoly α b c) eb]
  have hsum : ∑ i : Fin (n + 1), iteratedFDeriv ℝ 2 (quadPoly α b c) y ![eb i, eb i] =
      ∑ _i : Fin (n + 1), α := Finset.sum_congr rfl fun i _ ↦ by
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_quadPoly]; change α * inner ℝ (eb i) (eb i) = α
    rw [real_inner_self_eq_norm_sq, eb.orthonormal.norm_eq_one i, one_pow, mul_one]
  dsimp only; rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma laplacian_const_mul_rpow {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hf : ContDiffAt ℝ 2 f y) (hf_pos : 0 < f y) (c p : ℝ) :
    Δ (fun z ↦ c * (f z) ^ p) y =
      c * p * (f y) ^ (p - 2) * ((p - 1) * ‖∇ f y‖ ^ 2 + f y * Δ f y) := by
  let F : ℝ → ℝ := fun t ↦ c * t ^ p
  have hF_cd : ContDiffAt ℝ 2 F (f y) :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (n := 2) hf_pos.ne').of_le le_rfl)
  have hd1 : deriv F (f y) = c * p * (f y) ^ (p - 1) := by
    rw [((Real.hasDerivAt_rpow_const (Or.inl hf_pos.ne')).const_mul c).deriv]; ring
  have hF1 : deriv F =ᶠ[𝓝 (f y)] fun t ↦ c * p * t ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hf_pos] with t ht
    rw [((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul c).deriv]; ring
  have hd2 : deriv (deriv F) (f y) = c * p * (p - 1) * (f y) ^ (p - 2) := by
    rw [hF1.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hf_pos.ne')).const_mul (c * p)).deriv]
    ring_nf
  have hrpow : (f y) ^ (p - 2) * f y = (f y) ^ (p - 1) := by
    rw [← Real.rpow_add_one hf_pos.ne' (p - 2)]; congr 1; ring
  change Δ (F ∘ f) y = _; rw [hF_cd.laplacian_comp hf, hd1, hd2, ← hrpow]; ring

private noncomputable def liftBallTangent {n : ℕ} (x : FlatClosedBall n)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : TangentSpace (𝓡∂ (n + 1)) x :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric (flatClosedBallMetric n))
    x.ofWithMetric ((TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm u)

private lemma mfderiv_flatClosedBallVal_liftBallTangent {n : ℕ} (x : FlatClosedBall n)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (flatClosedBallVal n) x (liftBallTangent x u)) = u := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let w₀_base := (TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm u
  have hw₀ : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) WithMetric.ofWithMetric x (liftBallTangent x u) =
      w₀_base := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric w₀_base
  have hcomp : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
      (liftBallTangent x u) = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        Subtype.val x.ofWithMetric w₀_base := by
    rw [show flatClosedBallVal n = Subtype.val ∘ WithMetric.ofWithMetric from
      funext (flatClosedBallVal_def n), WithMetric.mfderiv_comp_ofWithMetric,
      ContinuousLinearMap.comp_apply, hw₀]
  have hte := ContinuousLinearMap.ext_iff.mp
    (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n + 1) x.ofWithMetric)
    w₀_base
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hte
  rw [hcomp, flatClosedBallVal_def]; exact hte.symm.trans
    ((TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).apply_symm_apply u)

private lemma inner_liftBallTangent {n : ℕ} (x : FlatClosedBall n)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (liftBallTangent x u) (liftBallTangent x v) = inner ℝ u v := by
  rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv x,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    mfderiv_flatClosedBallVal_liftBallTangent, mfderiv_flatClosedBallVal_liftBallTangent]

end PrivateHelpers

/-! ### 2. Escobar–Wang Model Bubble on `FlatClosedBall n` -/

section ModelBubble

/-- The Escobar–Wang model harmonic bubble on `FlatClosedBall n`, parametrized by
`a : EuclideanSpace ℝ (Fin (n + 1))` with `‖a‖ < 1`. -/
def modelBallHarmonicBubble (n : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1)))
    (x : FlatClosedBall n) : ℝ :=
  (((n - 1 : ℝ) / 2) * ((1 - ‖a‖ ^ 2) / (‖a‖ ^ 2 * ‖flatClosedBallVal n x‖ ^ 2 -
    2 * inner ℝ (flatClosedBallVal n x) a + 1))) ^ ((n - 1 : ℝ) / 2)

/-- Definitional unfolding of `modelBallHarmonicBubble`. -/
theorem modelBallHarmonicBubble_def (n : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1)))
    (x : FlatClosedBall n) : modelBallHarmonicBubble n a x =
      (((n - 1 : ℝ) / 2) * ((1 - ‖a‖ ^ 2) / (‖a‖ ^ 2 * ‖flatClosedBallVal n x‖ ^ 2 -
        2 * inner ℝ (flatClosedBallVal n x) a + 1))) ^ ((n - 1 : ℝ) / 2) := by
  rw [modelBallHarmonicBubble]

/-- At `a = 0`, the Escobar–Wang model bubble reduces to `((n - 1) / 2) ^ ((n - 1) / 2)`. -/
theorem modelBallHarmonicBubble_zero (n : ℕ) (x : FlatClosedBall n) :
    modelBallHarmonicBubble n 0 x = ((n - 1 : ℝ) / 2) ^ ((n - 1 : ℝ) / 2) := by
  simp [modelBallHarmonicBubble]

private def bubbleDenom {n : ℕ} (a y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ‖a‖ ^ 2 * ‖y‖ ^ 2 - 2 * inner ℝ y a + 1

private lemma bubbleDenom_eq_quadPoly {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    bubbleDenom a = quadPoly (2 * ‖a‖ ^ 2) ((-2 : ℝ) • a) 1 := by
  ext y; simp only [bubbleDenom, quadPoly, inner_smul_right]; ring

private lemma bubbleDenom_pos {n : ℕ} {a y : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hy : ‖y‖ ≤ 1) : 0 < bubbleDenom a y := by
  have hcs : inner ℝ y a ≤ ‖y‖ * ‖a‖ := real_inner_le_norm y a
  exact (sq_pos_of_pos (by nlinarith [norm_nonneg a] : 0 < 1 - ‖a‖ * ‖y‖)).trans_le
    (by dsimp [bubbleDenom]; nlinarith)

/-- Positivity of `modelBallHarmonicBubble n a` on `FlatClosedBall n` when `2 ≤ n` and `‖a‖ < 1`. -/
theorem modelBallHarmonicBubble_pos {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1) (x : FlatClosedBall n) :
    0 < modelBallHarmonicBubble n a x := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) / 2 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [modelBallHarmonicBubble_def]
  exact Real.rpow_pos_of_pos (mul_pos hn1 (div_pos (by nlinarith [norm_nonneg a])
    (bubbleDenom_pos ha (norm_flatClosedBallVal_le n x)))) _

private noncomputable def bubbleAmbient {n : ℕ} (a y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2)) ^ ((n - 1 : ℝ) / 2) *
    (bubbleDenom a y) ^ (-((n - 1 : ℝ) / 2))

private lemma bubbleAmbient_comp_flatClosedBallVal {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1) (x : FlatClosedBall n) :
    bubbleAmbient a (flatClosedBallVal n x) = modelBallHarmonicBubble n a x := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) / 2 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd := bubbleDenom_pos ha (norm_flatClosedBallVal_le n x)
  rw [modelBallHarmonicBubble_def, ← bubbleDenom, bubbleAmbient,
    show ((n - 1 : ℝ) / 2) * ((1 - ‖a‖ ^ 2) / bubbleDenom a (flatClosedBallVal n x)) =
      (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2)) * (bubbleDenom a (flatClosedBallVal n x))⁻¹ by ring,
    Real.mul_rpow (mul_pos hn1 ha2).le (inv_nonneg.mpr hd.le), Real.inv_rpow hd.le,
    Real.rpow_neg hd.le]

private lemma contDiffAt_bubbleAmbient {n : ℕ} {a y : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hy : ‖y‖ ≤ 1) : ContDiffAt ℝ ∞ (bubbleAmbient a) y := by
  have hD : ContDiff ℝ ∞ (bubbleDenom a) := by
    rw [bubbleDenom_eq_quadPoly]; exact contDiff_quadPoly _ _ _
  exact contDiffAt_const.mul
    ((Real.contDiffAt_rpow_const_of_ne (bubbleDenom_pos ha hy).ne').comp y hD.contDiffAt)

/-- Smoothness (`C^∞`) of the Escobar–Wang model bubble on `FlatClosedBall n`. -/
theorem contMDiff_modelBallHarmonicBubble {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (modelBallHarmonicBubble n a) := fun x ↦ by
  rw [show modelBallHarmonicBubble n a = bubbleAmbient a ∘ flatClosedBallVal n from
    funext fun z ↦ (bubbleAmbient_comp_flatClosedBallVal hn ha z).symm]
  exact (contDiffAt_bubbleAmbient ha (norm_flatClosedBallVal_le n x)).contMDiffAt.comp x
    (contMDiff_flatClosedBallVal n x)

/-- Harmonicity of the Escobar–Wang model bubble everywhere on `FlatClosedBall n`. -/
theorem laplaceBeltrami_modelBallHarmonicBubble_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1) (x : FlatClosedBall n) :
    laplaceBeltrami (𝓡∂ (n + 1)) (modelBallHarmonicBubble n a) x = 0 := by
  rw [show modelBallHarmonicBubble n a = bubbleAmbient a ∘ flatClosedBallVal n from
      funext fun z ↦ (bubbleAmbient_comp_flatClosedBallVal hn ha z).symm,
    laplaceBeltrami_comp_flatClosedBallVal
      ((contDiffAt_bubbleAmbient ha (norm_flatClosedBallVal_le n x)).of_le (by simp))]
  let y := flatClosedBallVal n x
  have hD_cd : ContDiffAt ℝ 2 (bubbleDenom a) y := by
    rw [bubbleDenom_eq_quadPoly]; exact (contDiff_quadPoly _ _ _).contDiffAt
  have hgrad_sq : ‖∇ (bubbleDenom a) y‖ ^ 2 = 4 * ‖a‖ ^ 2 * bubbleDenom a y := by
    rw [bubbleDenom_eq_quadPoly, gradient_quadPoly, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y a, quadPoly, real_inner_self_eq_norm_sq y, real_inner_self_eq_norm_sq a]
    ring
  rw [show bubbleAmbient a = (fun z ↦ (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2)) ^ ((n - 1 : ℝ) / 2) *
      (bubbleDenom a z) ^ (-((n - 1 : ℝ) / 2))) from rfl,
    laplacian_const_mul_rpow hD_cd (bubbleDenom_pos ha (norm_flatClosedBallVal_le n x)),
    hgrad_sq, bubbleDenom_eq_quadPoly, laplacian_quadPoly]
  simp only [Nat.cast_add, Nat.cast_one]; ring

/-- Pushforward of `unitOutwardNormal` on `FlatClosedBall n` equals `flatClosedBallVal n x`. -/
theorem mfderiv_flatClosedBallVal_unitOutwardNormal {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    NormedSpace.fromTangentSpace (flatClosedBallVal n x)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (flatClosedBallVal n) x (unitOutwardNormal hx)) = flatClosedBallVal n x := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let w₀ : TangentSpace (𝓡∂ (n + 1)) x := liftBallTangent x (flatClosedBallVal n x)
  have hmf_w₀ := mfderiv_flatClosedBallVal_liftBallTangent x (flatClosedBallVal n x)
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hnorm_w₀ : ‖w₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_liftBallTangent, ← norm_eq_sqrt_real_inner,
      (mem_boundary_flatClosedBall_iff n x).mp hx]
  have hout_w₀ : TauCeti.IsOutwardPointing x w₀ := by
    let w₀_base := (TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm
      (x.ofWithMetric : E)
    have hw₀_val : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) WithMetric.ofWithMetric x w₀ = w₀_base := by
      simpa only [w₀, liftBallTangent, flatClosedBallVal_def] using
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric w₀_base
    have hx' : x.ofWithMetric ∈ (𝓡∂ (n + 1)).boundary (Metric.closedBall (0 : E) 1) := by
      simpa only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
        ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply] using hx
    have hrad := TauCeti.isOutwardPointing_closedBall_radial x.ofWithMetric hx'
    rw [TauCeti.isOutwardPointing_iff] at hrad ⊢; refine ⟨hx, ?_⟩
    rw [show (extChartAt (𝓡∂ (n + 1)) x : FlatClosedBall n → E) =
      (extChartAt (𝓡∂ (n + 1)) x.ofWithMetric) ∘ WithMetric.ofWithMetric from
      funext (WithMetric.extChartAt_apply x), WithMetric.mfderiv_comp_ofWithMetric,
      ContinuousLinearMap.comp_apply, hw₀_val]; exact hrad.2
  have horth_w₀ : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary (FlatClosedBall n)),
      inner ℝ w₀ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary (FlatClosedBall n) → FlatClosedBall n)
        ⟨x, hx⟩ v) = 0 := fun v ↦ by
    let bx : (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := ⟨x, hx⟩
    let g : FlatClosedBall n → ℝ := fun z ↦ ‖flatClosedBallVal n z‖ ^ 2
    have hconst : g ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary (FlatClosedBall n) → FlatClosedBall n) =
        fun _ ↦ (1 : ℝ) := by ext ⟨z, hz⟩; simp [g, (mem_boundary_flatClosedBall_iff n z).mp hz]
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
        ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :=
      TauCeti.isManifold_boundary (FlatClosedBall n)
    have hg_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g x :=
      ((contMDiff_comp_flatClosedBallVal (contDiff_norm_sq ℝ (n := 1))).mdifferentiable
        one_ne_zero) x
    have hinc_md := ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1)
      (FlatClosedBall n)).contMDiff.mdifferentiable one_ne_zero) bx
    let Z := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary (FlatClosedBall n) → FlatClosedBall n) bx v
    have hmv0 : mvfderiv (𝓡∂ (n + 1)) g x Z = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp bx hg_md hinc_md, hconst, mfderiv_const]; rfl
    have hmv_eq : mvfderiv (𝓡∂ (n + 1)) g x Z = 2 * inner ℝ w₀ Z := by
      rw [← hiso.inner_mfderiv x w₀ Z,
        show g = (fun y : E ↦ ‖y‖ ^ 2) ∘ flatClosedBallVal n from rfl, mvfderiv,
        mfderiv_comp x ((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable one_ne_zero _)
          (hiso.mdifferentiableAt x)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, mfderiv_eq_fderiv,
        fderiv_norm_sq_apply]
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, hmf_w₀]
      simp [NormedSpace.fromTangentSpace]
    linarith
  rwa [← eq_unitOutwardNormal_of_isUnitOutwardNormal hx
    ((isUnitOutwardNormal_iff hx w₀).mpr ⟨hnorm_w₀, hout_w₀, horth_w₀⟩)]

private lemma inner_mgradient_comp_flatClosedBallVal_unitOutwardNormal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : FlatClosedBall n}
    (hf : ContDiffAt ℝ 1 f (flatClosedBallVal n x))
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) (f ∘ flatClosedBallVal n) x) (unitOutwardNormal hx) =
      inner ℝ (∇ f (flatClosedBallVal n x)) (flatClosedBallVal n x) := by
  let _ := euclidean_rb n 1; have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  rw [← hiso.inner_mfderiv x,
    hiso.mfderiv_mgradient_comp (hf.contMDiffAt.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, TauCeti.Manifold.mgradient_eq_gradient,
    mfderiv_flatClosedBallVal_unitOutwardNormal hx]; rfl

/-- Critical boundary condition for `modelBallHarmonicBubble n a` on `∂(FlatClosedBall n)`:
`⟪∇ u_a, ν⟫ + ((n - 1) / 2) u_a = u_a ^ ((n + 1) / (n - 1))`. -/
theorem boundary_condition_modelBallHarmonicBubble {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1)
    {x : FlatClosedBall n} (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) (modelBallHarmonicBubble n a) x) (unitOutwardNormal hx) +
        ((n - 1 : ℝ) / 2) * modelBallHarmonicBubble n a x =
      (modelBallHarmonicBubble n a x) ^ ((n + 1 : ℝ) / (n - 1 : ℝ)) := by
  let y := flatClosedBallVal n x
  have hy_norm : ‖y‖ = 1 := (mem_boundary_flatClosedBall_iff n x).mp hx
  have hd_pos := bubbleDenom_pos ha hy_norm.le
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) / 2 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := by linarith
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let c : ℝ := (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2)) ^ ((n - 1 : ℝ) / 2)
  let p : ℝ := -((n - 1 : ℝ) / 2)
  have hgrad_inner :
      inner ℝ (mgradient (𝓡∂ (n + 1)) (modelBallHarmonicBubble n a) x) (unitOutwardNormal hx) =
        inner ℝ (∇ (bubbleAmbient a) y) y := by
    rw [show modelBallHarmonicBubble n a = bubbleAmbient a ∘ flatClosedBallVal n from
      funext fun z ↦ (bubbleAmbient_comp_flatClosedBallVal hn ha z).symm]
    exact inner_mgradient_comp_flatClosedBallVal_unitOutwardNormal
      ((contDiffAt_bubbleAmbient ha hy_norm.le).of_le (by simp)) hx
  have hD_fd : HasFDerivAt (bubbleDenom a) (fderiv ℝ (bubbleDenom a) y) y := by
    rw [bubbleDenom_eq_quadPoly]
    exact ((contDiff_quadPoly _ _ _ (k := 1)).differentiable one_ne_zero y).hasFDerivAt
  have hgrad_amb : ∇ (bubbleAmbient a) y =
      (c * p * (bubbleDenom a y) ^ (p - 1)) • ∇ (bubbleDenom a) y := by
    have hF_hd : HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * p * (bubbleDenom a y) ^ (p - 1))
        (bubbleDenom a y) := by
      convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl hd_pos.ne')).const_mul c using 1; ring
    have hf := (hF_hd.comp_hasFDerivAt y hD_fd).fderiv
    exact ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left,
        show bubbleAmbient a = (fun t : ℝ ↦ c * t ^ p) ∘ bubbleDenom a from rfl, hf, smul_apply,
        ← inner_gradient_left, real_inner_smul_left]; rfl
  have hgradD_y : inner ℝ (∇ (bubbleDenom a) y) y = bubbleDenom a y - (1 - ‖a‖ ^ 2) := by
    rw [bubbleDenom_eq_quadPoly, gradient_quadPoly, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hy_norm]
    simp only [quadPoly, hy_norm, one_pow, mul_one, inner_smul_right, real_inner_comm y a]; ring
  let R : ℝ := ((n - 1 : ℝ) / 2) * ((1 - ‖a‖ ^ 2) / bubbleDenom a y)
  have hR_pos : 0 < R := mul_pos hn1 (div_pos ha2 hd_pos)
  have hbubble_val : modelBallHarmonicBubble n a x = c * (bubbleDenom a y) ^ p :=
    (bubbleAmbient_comp_flatClosedBallVal hn ha x).symm
  have hinner_val :
      inner ℝ (mgradient (𝓡∂ (n + 1)) (modelBallHarmonicBubble n a) x) (unitOutwardNormal hx) =
        -((n - 1 : ℝ) / 2) * modelBallHarmonicBubble n a x + R * modelBallHarmonicBubble n a x := by
    rw [hgrad_inner, hgrad_amb, real_inner_smul_left, hgradD_y, Real.rpow_sub_one hd_pos.ne' p,
      hbubble_val]; simp only [R, p]; field_simp [hd_pos.ne']; ring
  have hR_pow : modelBallHarmonicBubble n a x = R ^ ((n - 1 : ℝ) / 2) := by
    rw [modelBallHarmonicBubble_def]; rfl
  have hadd : R * R ^ ((n - 1 : ℝ) / 2) = R ^ ((n - 1 : ℝ) / 2 + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hR_pos.ne']
  have hrhs : (R ^ ((n - 1 : ℝ) / 2)) ^ ((n + 1 : ℝ) / (n - 1 : ℝ)) =
      R ^ ((n - 1 : ℝ) / 2 + 1) := by rw [← Real.rpow_mul hR_pos.le]; congr 1; field_simp; ring
  rw [hinner_val, hR_pow]; linarith

/-- Packaged PDE theorem: for `2 ≤ n` and `‖a‖ < 1`, `modelBallHarmonicBubble n a` satisfies
`IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) ((n + 1) / (n - 1)) ((n - 1) / 2)`. -/
theorem isPositiveHarmonicNonlinearNeumann_modelBallHarmonicBubble {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n)
      ((n + 1 : ℝ) / (n - 1 : ℝ)) ((n - 1 : ℝ) / 2) (modelBallHarmonicBubble n a) :=
  ⟨contMDiff_modelBallHarmonicBubble hn ha, modelBallHarmonicBubble_pos hn ha,
   laplaceBeltrami_modelBallHarmonicBubble_eq_zero hn ha,
   fun _ hx ↦ boundary_condition_modelBallHarmonicBubble hn ha hx⟩

/-- Non-constancy of `modelBallHarmonicBubble n a` whenever `a ≠ 0`, `‖a‖ < 1`, and `2 ≤ n`. -/
theorem not_const_modelBallHarmonicBubble_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    ¬ ∃ c : ℝ, ∀ x : FlatClosedBall n, modelBallHarmonicBubble n a x = c := by
  let y₁ := ‖a‖⁻¹ • a
  obtain ⟨hy₁, hin1⟩ : ‖y₁‖ = 1 ∧ inner ℝ y₁ a = ‖a‖ := unitDir_norm_and_inner ha0
  let x₁ : FlatClosedBall n :=
    WithMetric.toWithMetric (flatClosedBallMetric n) ⟨y₁, mem_closedBall_zero_iff.mpr hy₁.le⟩
  let x₂ : FlatClosedBall n := WithMetric.toWithMetric (flatClosedBallMetric n)
    ⟨-y₁, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hy₁.le)⟩
  have hx₁_val : flatClosedBallVal n x₁ = y₁ := flatClosedBallVal_toWithMetric n _
  have hx₂_val : flatClosedBallVal n x₂ = -y₁ := flatClosedBallVal_toWithMetric n _
  have hD_lt : bubbleDenom a (flatClosedBallVal n x₁) < bubbleDenom a (flatClosedBallVal n x₂) := by
    rw [hx₁_val, hx₂_val, bubbleDenom, bubbleDenom, norm_neg, hy₁, inner_neg_left, hin1]
    nlinarith [norm_pos_iff.mpr ha0]
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) / 2 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hu_lt : modelBallHarmonicBubble n a x₂ < modelBallHarmonicBubble n a x₁ := by
    rw [modelBallHarmonicBubble_def, modelBallHarmonicBubble_def]; exact Real.rpow_lt_rpow
      (mul_pos hn1 (div_pos ha2 (bubbleDenom_pos ha (norm_flatClosedBallVal_le n x₂)))).le
      (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left ha2
        (bubbleDenom_pos ha (norm_flatClosedBallVal_le n x₁)) hD_lt) hn1) hn1
  rintro ⟨c, hc⟩; linarith [hc x₁, hc x₂]

end ModelBubble

/-! ### 2b. Classification of Umbilic-Hessian Solutions on `FlatClosedBall n` -/

section UmbilicClassification

private noncomputable def toFlatClosedBall {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    FlatClosedBall n := if hy : ‖y‖ ≤ 1 then
    WithMetric.toWithMetric (flatClosedBallMetric n) ⟨y, mem_closedBall_zero_iff.mpr hy⟩
  else WithMetric.toWithMetric (flatClosedBallMetric n) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma toFlatClosedBall_flatClosedBallVal {n : ℕ} (x : FlatClosedBall n) :
    toFlatClosedBall (flatClosedBallVal n x) = x := by
  simp only [toFlatClosedBall, norm_flatClosedBallVal_le n x, ↓reduceDIte]
  exact flatClosedBallVal_injective n (flatClosedBallVal_toWithMetric n _)

private lemma flatClosedBallVal_toFlatClosedBall {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ ≤ 1) :
    flatClosedBallVal n (toFlatClosedBall y) = y := by
  simp only [toFlatClosedBall, hy, ↓reduceDIte, flatClosedBallVal_toWithMetric]

private lemma contMDiffAt_toFlatClosedBall {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞
      (toFlatClosedBall (n := n)) y := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let g₀ : E → Metric.closedBall (0 : E) 1 := fun z ↦
    if hz : ‖z‖ ≤ 1 then ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hsub : (Subtype.val ∘ g₀) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    simp [g₀, (mem_ball_zero_iff.mp hz).le]
  rw [show toFlatClosedBall (n := n) = WithMetric.toWithMetric (flatClosedBallMetric n) ∘ g₀ from by
    ext z; by_cases hz : ‖z‖ ≤ 1 <;> simp [toFlatClosedBall, g₀, hz]]
  exact (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric n) (k := ∞)).contMDiffAt.comp
    y ((TauCeti.contMDiffAt_iff_comp_subtypeVal_closedBall (n := n + 1)).mpr
      (contMDiffAt_id.congr_of_eventuallyEq hsub))

private lemma sub_eq_on_unitBall_of_hasFDerivAt_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {L : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F}
    (hf : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, HasFDerivAt f (L z) z)
    (hg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, HasFDerivAt g (L z) z)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ Metric.ball 0 1) : f y - g y = f 0 - g 0 := by
  have hsub : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      HasFDerivAt (f - g) (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F) z := fun z hz ↦ by
    simpa only [sub_self] using (hf z hz).sub (hg z hz)
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hsub z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ by
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt (𝕜 := ℝ) hz)
        (hsub z hz).differentiableAt, (hsub z hz).fderiv]) hy (by simp)

private lemma quadratic_of_umbilic_on_ball {n : ℕ} (hn : 2 ≤ n)
    {V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hV : ContDiffOn ℝ ∞ V (Metric.ball 0 1))
    (humb : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ u w : EuclideanSpace ℝ (Fin (n + 1)),
        iteratedFDeriv ℝ 2 V y ![u, w] = (Δ V y / ((n + 1 : ℕ) : ℝ)) * inner ℝ u w) :
    ∃ (c₂ : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))) (c₀ : ℝ),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, V y = quadPoly c₂ b c₀ y := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let B : Set E := Metric.ball 0 1
  have hV_cd : ∀ y ∈ B, ContDiffAt ℝ ∞ V y := fun y hy ↦
    hV.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hG_cd : ∀ y ∈ B, ContDiffAt ℝ ∞ (∇ V) y := fun y hy ↦ by
    rw [show ∇ V = ⇑(InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ V from by ext z; rfl]
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
      ((hV_cd y hy).fderiv_right (m := ∞) (by simp))
  let eb := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let φ : E → ℝ := fun y ↦ Δ V y / ((n + 1 : ℕ) : ℝ)
  have hφ_diff : ∀ y ∈ B, DifferentiableAt ℝ φ y := fun y hy ↦ by
    have h2 := ((hV_cd y hy).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hlap : Δ V =ᶠ[𝓝 y] fun z ↦ ∑ i : Fin (n + 1), fderiv ℝ (fderiv ℝ V) z (eb i) (eb i) := by
      filter_upwards with z; rw [laplacian_eq_iteratedFDeriv_orthonormalBasis V eb]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedFDeriv_two_apply]; rfl
    have hsum : DifferentiableAt ℝ
        (fun z ↦ ∑ i : Fin (n + 1), fderiv ℝ (fderiv ℝ V) z (eb i) (eb i)) y :=
      DifferentiableAt.fun_sum fun i _ ↦
        ((h2.differentiableAt (by simp)).clm_apply (differentiableAt_const _)).clm_apply
          (differentiableAt_const _)
    exact (hsum.congr_of_eventuallyEq hlap).mul_const (((n + 1 : ℕ) : ℝ))⁻¹
  have hfG : ∀ y ∈ B, fderiv ℝ (∇ V) y = φ y • ContinuousLinearMap.id ℝ E := fun y hy ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
    have hdual : inner ℝ (fderiv ℝ (∇ V) y u) w = fderiv ℝ (fderiv ℝ V) y u w := by
      rw [← InnerProductSpace.toDual_apply_apply,
        show (InnerProductSpace.toDual ℝ E) (fderiv ℝ (∇ V) y u) =
          fderiv ℝ ((InnerProductSpace.toDual ℝ E) ∘ ∇ V) y u from by
          rw [(InnerProductSpace.toDual ℝ E).comp_fderiv]; rfl, toDual_comp_gradient]
    have h2 := humb y hy u w; rw [iteratedFDeriv_two_apply] at h2
    change fderiv ℝ (fderiv ℝ V) y u w = (Δ V y / ((n + 1 : ℕ) : ℝ)) * inner ℝ u w at h2
    rw [hdual, h2]; simp only [φ, smul_apply, real_inner_smul_left]; rfl
  have hφ_const : ∀ y ∈ B, φ y = φ 0 := fun y hy ↦ by
    simpa using sub_eq_on_unitBall_of_hasFDerivAt_eq (fun z hz ↦ by
      have hsymm := (hG_cd z hz).isSymmSndFDerivAt (by simp)
      have hfev : fderiv ℝ (∇ V) =ᶠ[𝓝 z] fun w ↦ φ w • ContinuousLinearMap.id ℝ E := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact hfG w hw
      have hf2 : fderiv ℝ (fderiv ℝ (∇ V)) z =
          (fderiv ℝ φ z).smulRight (ContinuousLinearMap.id ℝ E) := by
        rw [hfev.fderiv_eq,
          ((hφ_diff z hz).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ E)).fderiv]
      have hf0 : fderiv ℝ φ z = 0 := by
        apply ContinuousLinearMap.coe_injective; apply eb.toBasis.ext; intro i
        let j : Fin (n + 1) := if i = 0 then ⟨1, by omega⟩ else 0
        have hji : j ≠ i := by
          by_cases hi : i = 0
          · subst hi; simp [j, Fin.ext_iff]
          · simpa [j, hi] using Ne.symm hi
        have heq := congrArg (fun w ↦ inner ℝ w (eb j)) (hsymm.eq (eb i) (eb j))
        simp only [hf2, ContinuousLinearMap.smulRight_apply, smul_apply, real_inner_smul_left]
          at heq
        change (fderiv ℝ φ z) (eb i) * inner ℝ (eb j) (eb j) =
          (fderiv ℝ φ z) (eb j) * inner ℝ (eb i) (eb j) at heq
        rw [real_inner_self_eq_norm_sq, eb.orthonormal.norm_eq_one j,
          eb.orthonormal.inner_eq_zero hji.symm, one_pow, mul_one, mul_zero] at heq
        simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, zero_apply] using heq
      simpa only [hf0] using (hφ_diff z hz).hasFDerivAt) (fun z _ ↦ hasFDerivAt_const (0 : ℝ) z) hy
  let c₂ : ℝ := φ 0
  have hG_lin : ∀ y ∈ B, ∇ V y - c₂ • y = ∇ V 0 := fun y hy ↦ by
    simpa using sub_eq_on_unitBall_of_hasFDerivAt_eq (fun z hz ↦ by
      have := ((hG_cd z hz).differentiableAt (by simp)).hasFDerivAt
      rwa [hfG z hz, hφ_const z hz] at this) (fun z _ ↦ (hasFDerivAt_id z).const_smul c₂) hy
  let b : E := ∇ V 0
  have hV_quad : ∀ y ∈ B, V y - quadPoly c₂ b (V 0) y = V 0 - quadPoly c₂ b (V 0) 0 := fun y hy ↦
    sub_eq_on_unitBall_of_hasFDerivAt_eq (fun z hz ↦ by
      have hfd : fderiv ℝ V z = innerSL ℝ (c₂ • z + b) := by
        ext w; rw [← inner_gradient_left, sub_eq_iff_eq_add.mp (hG_lin z hz), add_comm (∇ V 0),
          innerSL_apply_apply]
      rw [← hfd]; exact ((hV_cd z hz).differentiableAt (by simp)).hasFDerivAt)
      (fun z _ ↦ hasFDerivAt_quadPoly c₂ b (V 0) z) hy
  refine ⟨c₂, b, V 0, fun y hy ↦ ?_⟩; have h := hV_quad y hy
  simp only [quadPoly, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, inner_zero_left, add_zero, zero_add, sub_self] at h; dsimp only [quadPoly]; linarith

private lemma umbilic_hessian_on_ball {n : ℕ} {v : FlatClosedBall n → ℝ}
    (hv_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ v)
    (humb : ∀ (x : FlatClosedBall n) (X Y : TangentSpace (𝓡∂ (n + 1)) x),
      hessian (𝓡∂ (n + 1)) v x X Y =
        (laplaceBeltrami (𝓡∂ (n + 1)) v x / ((n + 1 : ℕ) : ℝ)) * inner ℝ X Y) :
    ContDiffOn ℝ ∞ (v ∘ toFlatClosedBall) (Metric.ball 0 1) ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ u₁ w₁ : EuclideanSpace ℝ (Fin (n + 1)),
          iteratedFDeriv ℝ 2 (v ∘ toFlatClosedBall) y ![u₁, w₁] =
            (Δ (v ∘ toFlatClosedBall) y / ((n + 1 : ℕ) : ℝ)) * inner ℝ u₁ w₁ := by
  let _ := euclidean_rb n 1; let E := EuclideanSpace ℝ (Fin (n + 1))
  let V : E → ℝ := v ∘ toFlatClosedBall
  have hV_cd : ContDiffOn ℝ ∞ V (Metric.ball 0 1) := fun y hy ↦
    (contMDiffAt_iff_contDiffAt.mp ((hv_cd (toFlatClosedBall y)).comp y
      (contMDiffAt_toFlatClosedBall (mem_ball_zero_iff.mp hy)))).contDiffWithinAt
  refine ⟨hV_cd, fun y hy u₁ w₁ ↦ ?_⟩
  have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy; let x := toFlatClosedBall (n := n) y
  have hx_val : flatClosedBallVal n x = y := flatClosedBallVal_toFlatClosedBall hy_lt.le
  have hV_at2 : ContDiffAt ℝ 2 V (flatClosedBallVal n x) := by
    rw [hx_val]; exact (hV_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp)
  have hV_grad : DifferentiableAt ℝ (∇ V) (flatClosedBallVal n x) :=
    (hV_at2.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let X₀ : TangentSpace 𝓘(ℝ, E) y := (NormedSpace.fromTangentSpace y).symm u₁
  let W₀ : TangentSpace 𝓘(ℝ, E) y := (NormedSpace.fromTangentSpace y).symm w₁
  let X := mfderiv 𝓘(ℝ, E) (𝓡∂ (n + 1)) toFlatClosedBall y X₀
  let W := mfderiv 𝓘(ℝ, E) (𝓡∂ (n + 1)) toFlatClosedBall y W₀
  have hid_ev : (flatClosedBallVal n ∘ toFlatClosedBall (n := n)) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact flatClosedBallVal_toFlatClosedBall (mem_ball_zero_iff.mp hz).le
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hdf : ∀ Z : TangentSpace 𝓘(ℝ, E) y, NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) x
        (mfderiv 𝓘(ℝ, E) (𝓡∂ (n + 1)) toFlatClosedBall y Z)) =
      NormedSpace.fromTangentSpace y Z := fun Z ↦ by
    have hcomp := congrArg (fun L ↦ L Z) (mfderiv_comp y
      (hiso.mdifferentiableAt x) ((contMDiffAt_toFlatClosedBall hy_lt).mdifferentiableAt (by simp)))
    rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hid_ev.fderiv_eq, fderiv_id] at hcomp
    have h2 := congrArg (NormedSpace.fromTangentSpace (flatClosedBallVal n x)) hcomp.symm
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, x, ContinuousLinearEquiv.apply_symm_apply] using h2
  have hV_comp : v = V ∘ flatClosedBallVal n := by
    ext z; simp [V, toFlatClosedBall_flatClosedBallVal]
  have hhess := hiso.hessian_comp (x := x) (contMDiffAt_iff_contDiffAt.mpr hV_at2) X W
  have hlap := laplaceBeltrami_comp_flatClosedBallVal (n := n) (x := x) hV_at2
  rw [← hV_comp] at hhess hlap
  have hin : inner ℝ X W = inner ℝ u₁ w₁ := by
    rw [← hiso.inner_mfderiv x X W, inner_tangentSpace_vectorSpace, hdf X₀, hdf W₀]; simp [X₀, W₀]
  have hmodel := hessian_eq_iteratedFDeriv_model_space hV_grad
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) x X)
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) x W)
  rw [hdf X₀, hdf W₀] at hmodel
  simp only [X₀, W₀, ContinuousLinearEquiv.apply_symm_apply, hx_val] at hmodel
  have hhess_eq := humb x X W; rwa [hhess, hlap, hin, hmodel, hx_val] at hhess_eq

private lemma extend_quadPoly_to_closedBall {n : ℕ} {v : FlatClosedBall n → ℝ}
    (hv_cont : Continuous v) {c₂ : ℝ} {b : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
    (hV_eq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (v ∘ toFlatClosedBall) y = quadPoly c₂ b c₀ y) :
    ∀ x : FlatClosedBall n, v x = quadPoly c₂ b c₀ (flatClosedBallVal n x) := fun x ↦ by
  let yk : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k ↦ (1 - 1 / ((k : ℝ) + 2)) • flatClosedBallVal n x
  let seq : ℕ → FlatClosedBall n := fun k ↦ toFlatClosedBall (yk k)
  have hseq_norm (k : ℕ) : ‖yk k‖ < 1 := by
    have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk2 : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_flatClosedBallVal_le n x]
  have hseq_tend : Tendsto yk atTop (𝓝 (flatClosedBallVal n x)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa only [yk, one_smul] using h1.smul_const (flatClosedBallVal n x)
  have hseq_ball : Tendsto seq atTop (𝓝 x) := by
    have hsub : Tendsto (fun k ↦ (seq k).ofWithMetric) atTop (𝓝 x.ofWithMetric) := by
      rw [tendsto_subtype_rng, ← flatClosedBallVal_def]; exact hseq_tend.congr fun k ↦ by
        simpa only [seq, flatClosedBallVal_def] using
          (flatClosedBallVal_toFlatClosedBall (hseq_norm k).le).symm
    have hc := (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric n) (k := 0)).continuous
    simpa only [Function.comp_def, WithMetric.toWithMetric_ofWithMetric] using
      (hc.tendsto x.ofWithMetric).comp hsub
  exact tendsto_nhds_unique (hv_cont.tendsto x |>.comp hseq_ball)
    (((contDiff_quadPoly c₂ b c₀ (k := 0)).continuous.tendsto (flatClosedBallVal n x) |>.comp
      hseq_tend).congr fun k ↦ (hV_eq _ (mem_ball_zero_iff.mpr (hseq_norm k))).symm)

private lemma classify_quadPoly_params {n : ℕ} (hn : 2 ≤ n)
    {q lam c₂ c₀ : ℝ} {b : EuclideanSpace ℝ (Fin (n + 1))}
    (hq1 : 1 < q) (hc₀_pos : 0 < c₀) (hc₂ : c₂ ≠ 0)
    (hQ_harm : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (q / (q - 1)) * ‖c₂ • y + b‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * c₂ * quadPoly c₂ b c₀ y)
    (hbd_Q : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ‖y‖ = 1 →
      c₂ + inner ℝ b y = (q - 1) * (lam * quadPoly c₂ b c₀ y - 1)) :
    q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
      ∃ a : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ < 1 ∧
        c₀ = (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2))⁻¹ ∧
        ∀ y : EuclideanSpace ℝ (Fin (n + 1)), c₀ * bubbleDenom a y = quadPoly c₂ b c₀ y := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
  let y₁ : E := (1 / 2 : ℝ) • e₀; let y₂ : E := -((1 / 2 : ℝ) • e₀)
  have h0_eq := hQ_harm 0 (by simp)
  have h1_eq := hQ_harm y₁ (by rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀]; norm_num)
  have h2_eq := hQ_harm y₂
    (by rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs, he₀]; norm_num)
  rw [smul_zero, zero_add, show quadPoly c₂ b c₀ 0 = c₀ by simp [quadPoly]] at h0_eq
  have hnorm_sum : ‖c₂ • y₁ + b‖ ^ 2 + ‖c₂ • y₂ + b‖ ^ 2 =
      2 * ((1 / 4 : ℝ) * c₂ ^ 2 + ‖b‖ ^ 2) := by
    rw [show c₂ • y₂ + b = -(c₂ • y₁) + b from by simp [y₁, y₂],
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, y₁, smul_smul,
      real_inner_self_eq_norm_sq e₀, he₀, real_inner_self_eq_norm_sq b]; ring
  have hQ_sum : quadPoly c₂ b c₀ y₁ + quadPoly c₂ b c₀ y₂ = (1 / 4 : ℝ) * c₂ + 2 * c₀ := by
    simp only [quadPoly, y₁, y₂, norm_neg, norm_smul, Real.norm_eq_abs, he₀, inner_neg_left,
      real_inner_smul_left]; norm_num; ring
  have hadd_eq : (q / (q - 1)) * (2 * ((1 / 4 : ℝ) * c₂ ^ 2 + ‖b‖ ^ 2)) =
      ((n + 1 : ℕ) : ℝ) * c₂ * ((1 / 4 : ℝ) * c₂ + 2 * c₀) := by
    rw [← hnorm_sum, mul_add, h1_eq, h2_eq, ← mul_add, hQ_sum]
  have hdiff_c2 : ((q / (q - 1)) * (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)) * c₂ ^ 2 = 0 :=
    by linarith
  have hdim_eq : q / (q - 1) = ((n + 1 : ℕ) : ℝ) / 2 := by
    linarith [(mul_eq_zero.mp hdiff_c2).resolve_right (pow_ne_zero 2 hc₂)]
  have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := hn1_pos.ne'; have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hq_val : q = (n + 1 : ℝ) / (n - 1 : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one] at hdim_eq; field_simp at hdim_eq ⊢; linarith
  have hb_norm_sq : ‖b‖ ^ 2 = 2 * c₀ * c₂ := by
    rw [hdim_eq] at h0_eq; have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hb_ne : b ≠ 0 := fun hb0 ↦ hc₂ (by rw [hb0, norm_zero] at hb_norm_sq; nlinarith)
  let yb₁ : E := ‖b‖⁻¹ • b
  obtain ⟨hyb₁, hin1⟩ : ‖yb₁‖ = 1 ∧ inner ℝ yb₁ b = ‖b‖ := unitDir_norm_and_inner hb_ne
  have hbd1 := hbd_Q yb₁ hyb₁; have hbd2 := hbd_Q (-yb₁) (by rw [norm_neg]; exact hyb₁)
  rw [real_inner_comm, hin1, show quadPoly c₂ b c₀ yb₁ = c₂ / 2 + ‖b‖ + c₀ by
    rw [quadPoly, hyb₁, hin1]; ring] at hbd1
  rw [inner_neg_right, real_inner_comm, hin1, show quadPoly c₂ b c₀ (-yb₁) = c₂ / 2 - ‖b‖ + c₀ by
    rw [quadPoly, norm_neg, hyb₁, inner_neg_left, hin1]; ring] at hbd2
  have hq1_val : q - 1 = 2 / (n - 1 : ℝ) := by rw [hq_val]; field_simp; ring
  have hlam_val : lam = (n - 1 : ℝ) / 2 := by
    have hqlam : (q - 1) * lam = 1 := by nlinarith [norm_pos_iff.mpr hb_ne]
    rw [hq1_val] at hqlam; field_simp at hqlam ⊢; linarith
  have hc_diff : c₀ - c₂ / 2 = 2 / (n - 1 : ℝ) := by
    have hsum_bd : 2 * c₂ = (q - 1) * (lam * (c₂ + 2 * c₀) - 2) := by linarith
    rw [hq1_val, hlam_val] at hsum_bd
    have hsimp : (2 / (n - 1 : ℝ)) * (((n - 1 : ℝ) / 2) * (c₂ + 2 * c₀) - 2) =
        c₂ + 2 * c₀ - 2 * (2 / (n - 1 : ℝ)) := by field_simp
    linarith
  obtain ⟨a, ha_def⟩ : ∃ a : E, a = -((2 * c₀)⁻¹ • b) := ⟨_, rfl⟩
  have ha_norm_sq : ‖a‖ ^ 2 = c₂ / (2 * c₀) := by
    have h2c : (0 : ℝ) < (2 * c₀)⁻¹ := inv_pos.mpr (by positivity)
    rw [ha_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos h2c, mul_pow, inv_pow,
      hb_norm_sq]; field_simp [hc₀_pos.ne']
  have ha_one_sub : 1 - ‖a‖ ^ 2 = (2 / (n - 1 : ℝ)) / c₀ := by
    rw [ha_norm_sq, ← hc_diff]; field_simp [hc₀_pos.ne']
  have ha_lt : ‖a‖ < 1 := (sq_lt_sq₀ (norm_nonneg a) zero_le_one).mp
    (by have : 0 < 1 - ‖a‖ ^ 2 := by rw [ha_one_sub]; positivity
        linarith)
  refine ⟨hq_val, hlam_val, a, ha_lt, by rw [ha_one_sub]; field_simp [hc₀_pos.ne'], fun y ↦ ?_⟩
  rw [bubbleDenom, ha_norm_sq, ha_def, inner_neg_right, real_inner_smul_right, quadPoly]
  field_simp [hc₀_pos.ne']; ring

/-- **Escobar/Obata classification of umbilic-Hessian solutions on `FlatClosedBall n`**
(proved under standard Lean axioms).
If `u` solves `IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) q lam u` with `2 ≤ n` and
`1 < q`, and `v = u ^ (-(q - 1))` has umbilic Hessian `Hess v = (Δ v / (n + 1)) g`, then `u` is
constant or `q = (n + 1) / (n - 1)`, `lam = (n - 1) / 2`, and `u = modelBallHarmonicBubble n a`. -/
theorem flatClosedBall_classification_of_umbilic_hessian {n : ℕ} (hn : 2 ≤ n)
    {q lam : ℝ} (hq1 : 1 < q) {u v : FlatClosedBall n → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) q lam u)
    (hv_eq : ∀ x : FlatClosedBall n, v x = (u x) ^ (-(q - 1)))
    (humb : ∀ (x : FlatClosedBall n) (X Y : TangentSpace (𝓡∂ (n + 1)) x),
      hessian (𝓡∂ (n + 1)) v x X Y =
        (laplaceBeltrami (𝓡∂ (n + 1)) v x / ((n + 1 : ℕ) : ℝ)) * inner ℝ X Y) :
    (∃ c : ℝ, ∀ x : FlatClosedBall n, u x = c) ∨
      (q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
        ∃ a : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ < 1 ∧ u = modelBallHarmonicBubble n a) := by
  rcases hu with ⟨hu_cd, hu_pos, hu_harm, hu_bd⟩; let E := EuclideanSpace ℝ (Fin (n + 1))
  have hv_fun : v = fun z ↦ (u z) ^ (-(q - 1)) := funext hv_eq
  have hv_pos : ∀ z, 0 < v z := fun z ↦ by rw [hv_eq]; exact Real.rpow_pos_of_pos (hu_pos z) _
  have hv_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ v := fun z ↦ by
    rw [hv_fun]; exact (Real.contDiffAt_rpow_const_of_ne (hu_pos z).ne').contMDiffAt.comp z
      (hu_cd z)
  obtain ⟨hV_cd, humb_ball⟩ := umbilic_hessian_on_ball hv_cd humb
  obtain ⟨c₂, b, c₀, hV_eq⟩ := quadratic_of_umbilic_on_ball hn hV_cd humb_ball
  have hv_global := extend_quadPoly_to_closedBall hv_cd.continuous hV_eq
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'; let β : ℝ := -(1 / (q - 1))
  have hβ_ne : β ≠ 0 := by simp [β, hq1_ne]
  have h1_sub_β : 1 - β = q / (q - 1) := by simp only [β]; field_simp; ring
  have huv_eq : ∀ z : FlatClosedBall n, u z = (v z) ^ β := fun z ↦ by
    rw [hv_eq, ← Real.rpow_mul (hu_pos z).le,
      show -(q - 1) * -(1 / (q - 1)) = 1 by field_simp, Real.rpow_one]
  have hQ_pos_ball : ∀ y ∈ Metric.ball (0 : E) 1, 0 < quadPoly c₂ b c₀ y := fun y hy ↦ by
    have := hv_global (toFlatClosedBall y)
    rw [flatClosedBallVal_toFlatClosedBall (mem_ball_zero_iff.mp hy).le] at this
    rw [← this]; exact hv_pos _
  have hu_comp : u = (fun z : E ↦ (1 : ℝ) * (quadPoly c₂ b c₀ z) ^ β) ∘ flatClosedBallVal n := by
    ext z; simp [huv_eq, hv_global]
  have hQ_harm_id : ∀ y ∈ Metric.ball (0 : E) 1,
      (q / (q - 1)) * ‖c₂ • y + b‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * c₂ * quadPoly c₂ b c₀ y := by
    intro y hy; have hQ_pos := hQ_pos_ball y hy
    have hy_val : flatClosedBallVal n (toFlatClosedBall y) = y :=
      flatClosedBallVal_toFlatClosedBall (mem_ball_zero_iff.mp hy).le
    have hF_cd : ContDiffAt ℝ 2 (fun z : E ↦ (1 : ℝ) * (quadPoly c₂ b c₀ z) ^ β)
        (flatClosedBallVal n (toFlatClosedBall y)) := by
      rw [hy_val]; exact contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (n := 2)
        hQ_pos.ne').of_le le_rfl |>.comp y (contDiff_quadPoly c₂ b c₀ (k := 2)).contDiffAt)
    have hlap0 : Δ (fun z : E ↦ (1 : ℝ) * (quadPoly c₂ b c₀ z) ^ β) y = 0 := by
      have h1 := laplaceBeltrami_comp_flatClosedBallVal (n := n) (x := toFlatClosedBall y) hF_cd
      rw [← hu_comp, hu_harm (toFlatClosedBall y), hy_val] at h1; exact h1.symm
    rw [laplacian_const_mul_rpow (contDiff_quadPoly c₂ b c₀ (k := 2)).contDiffAt
      hQ_pos 1 β, gradient_quadPoly, laplacian_quadPoly] at hlap0
    have hfac_ne : (1 : ℝ) * β * (quadPoly c₂ b c₀ y) ^ (β - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero one_ne_zero hβ_ne) (Real.rpow_pos_of_pos hQ_pos _).ne'
    rw [← h1_sub_β]; linarith [(mul_eq_zero.mp hlap0).resolve_left hfac_ne]
  have hc₀_pos : 0 < c₀ := by simpa [quadPoly] using hQ_pos_ball 0 (by simp)
  by_cases hc₂ : c₂ = 0
  · have hb0 : b = 0 := by
      have h0 := hQ_harm_id 0 (by simp)
      simp only [hc₂, zero_smul, zero_add, mul_zero, zero_mul] at h0
      have hqp : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖b‖]))
    exact Or.inl ⟨c₀ ^ β, fun x ↦ by rw [huv_eq x, hv_global x]; simp [quadPoly, hc₂, hb0]⟩
  · have hbd_Q : ∀ y : E, ‖y‖ = 1 →
        c₂ + inner ℝ b y = (q - 1) * (lam * quadPoly c₂ b c₀ y - 1) := fun y hy_norm ↦ by
      let x := toFlatClosedBall (n := n) y
      have hx_val : flatClosedBallVal n x = y := flatClosedBallVal_toFlatClosedBall hy_norm.le
      have hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
        rw [mem_boundary_flatClosedBall_iff, hx_val, hy_norm]
      have hgrad_v : inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (unitOutwardNormal hx) =
          c₂ + inner ℝ b y := by
        rw [show v = quadPoly c₂ b c₀ ∘ flatClosedBallVal n from funext hv_global,
          inner_mgradient_comp_flatClosedBallVal_unitOutwardNormal
            (contDiff_quadPoly c₂ b c₀ (k := 1)).contDiffAt hx,
          hx_val, gradient_quadPoly, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hy_norm, one_pow, mul_one]
      have hpow_cd : HasDerivAt (fun t : ℝ ↦ t ^ (-(q - 1)))
          (-(q - 1) * (u x) ^ (-(q - 1) - 1)) (u x) :=
        Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')
      have hux_q : (u x) ^ (-(q - 1) - 1) * (u x) ^ q = 1 := by
        rw [← Real.rpow_add (hu_pos x), show -(q - 1) - 1 + q = 0 by ring, Real.rpow_zero]
      have hux_1 : (u x) ^ (-(q - 1) - 1) * u x = quadPoly c₂ b c₀ y := by
        rw [← hx_val, ← hv_global x, hv_eq, ← Real.rpow_add_one (hu_pos x).ne']; congr 1; ring
      have hbd_u : inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (unitOutwardNormal hx) =
          (u x) ^ q - lam * u x := by linarith [hu_bd x hx]
      rw [← hgrad_v, hv_fun]
      change inner ℝ (mgradient (𝓡∂ (n + 1)) ((fun t : ℝ ↦ t ^ (-(q - 1))) ∘ u) x)
        (unitOutwardNormal hx) = _
      rw [mgradient_comp_hasDerivAt hpow_cd ((hu_cd x).mdifferentiableAt (by simp)),
        real_inner_smul_left, hbd_u]
      linear_combination -(q - 1) * hux_q + (q - 1) * lam * hux_1
    obtain ⟨hq_val, hlam_val, a, ha_lt, hc₀_inv, hbubble⟩ :=
      classify_quadPoly_params hn hq1 hc₀_pos hc₂ hQ_harm_id hbd_Q
    refine Or.inr ⟨hq_val, hlam_val, a, ha_lt, funext fun x ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) / 2 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hn1_ne : (n - 1 : ℝ) ≠ 0 := by linarith
    have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hbase_pos :=
      mul_pos hn1_pos (div_pos ha2 (bubbleDenom_pos ha_lt (norm_flatClosedBallVal_le n x)))
    have hβ_eq : β = -((n - 1 : ℝ) / 2) := by simp only [β, hq_val]; field_simp; ring
    have hrecip : (((n - 1 : ℝ) / 2) * (1 - ‖a‖ ^ 2))⁻¹ * bubbleDenom a (flatClosedBallVal n x) =
        (((n - 1 : ℝ) / 2) * ((1 - ‖a‖ ^ 2) / bubbleDenom a (flatClosedBallVal n x)))⁻¹ := by
      field_simp
    rw [huv_eq x, hv_global x, ← hbubble, hc₀_inv, modelBallHarmonicBubble_def, hrecip, hβ_eq,
      Real.rpow_neg (inv_nonneg.mpr hbase_pos.le), Real.inv_rpow hbase_pos.le, inv_inv]; rfl

/-- Critical-exponent specialization of `flatClosedBall_classification_of_umbilic_hessian` for
`q = (n + 1) / (n - 1)` and `v = u ^ (-2 / (n - 1))`. -/
theorem flatClosedBall_classification_critical_of_umbilic_hessian {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} {u v : FlatClosedBall n → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n)
      ((n + 1 : ℝ) / (n - 1 : ℝ)) lam u)
    (hv_eq : ∀ x : FlatClosedBall n, v x = (u x) ^ (-2 / (n - 1 : ℝ)))
    (humb : ∀ (x : FlatClosedBall n) (X Y : TangentSpace (𝓡∂ (n + 1)) x),
      hessian (𝓡∂ (n + 1)) v x X Y =
        (laplaceBeltrami (𝓡∂ (n + 1)) v x / ((n + 1 : ℕ) : ℝ)) * inner ℝ X Y) :
    (∃ c : ℝ, ∀ x : FlatClosedBall n, u x = c) ∨
      (lam = (n - 1 : ℝ) / 2 ∧
        ∃ a : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ < 1 ∧ u = modelBallHarmonicBubble n a) := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hq1 : 1 < (n + 1 : ℝ) / (n - 1 : ℝ) := by rw [one_lt_div hn1]; linarith
  have hexp : -2 / (n - 1 : ℝ) = -(((n + 1 : ℝ) / (n - 1 : ℝ)) - 1) := by field_simp; ring
  rcases flatClosedBall_classification_of_umbilic_hessian hn hq1 hu
      (fun x ↦ by rw [hv_eq, hexp]) humb with hc | ⟨-, hlam, ha⟩
  · exact Or.inl hc
  · exact Or.inr ⟨hlam, ha⟩

end UmbilicClassification

/-! ### 3. Curvature/Rigidity on `FlatClosedBall n`, Non-Vacuity Witnesses, and Open Conjectures -/

section FlatClosedBallInstances

/-- `FlatClosedBall n` inherits `C^1` Riemannian bundle regularity from its smooth metric. -/
instance instIsContMDiffRiemannianBundleOneFlatClosedBall (n : ℕ) :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : FlatClosedBall n ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- `FlatClosedBall n` is nontrivial (`0` and `e₀` have ambient norms `0 ≠ 1`). -/
instance instNontrivialFlatClosedBall (n : ℕ) : Nontrivial (FlatClosedBall n) := by
  refine ⟨⟨toFlatClosedBall 0, toFlatClosedBall (EuclideanSpace.single 0 1), fun h ↦ ?_⟩⟩
  have h1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    rw [PiLp.norm_single]; norm_num
  have hval := congrArg (fun x ↦ ‖flatClosedBallVal n x‖) h
  rw [flatClosedBallVal_toFlatClosedBall (by simp), flatClosedBallVal_toFlatClosedBall h1.le,
    norm_zero, h1] at hval; exact zero_ne_one hval

end FlatClosedBallInstances

section CanonicalConjectures

/-- The Ricci tensor of `FlatClosedBall n` vanishes identically everywhere (including on `∂`). -/
theorem ricciTensor_flatClosedBall_eq_zero (n : ℕ) (x : FlatClosedBall n) :
    (leviCivitaConnection (𝓡∂ (n + 1)) (FlatClosedBall n)).ricciTensor x = 0 := by
  let _ := euclidean_rb n ∞; let _ := euclidean_rb n 1; ext u v
  rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).ricciTensor_mfderiv x u v,
    ricciTensor_leviCivitaConnection_model_space]; rfl

/-- `FlatClosedBall n` has nonnegative Ricci curvature
(`HasNonnegRicci (𝓡∂ (n + 1)) (FlatClosedBall n)`). -/
theorem hasNonnegRicci_flatClosedBall (n : ℕ) :
    HasNonnegRicci (𝓡∂ (n + 1)) (FlatClosedBall n) := by
  rw [hasNonnegRicci_iff]; intro x v; rw [ricciTensor_flatClosedBall_eq_zero n x]; rfl

private lemma scalarCurvature_rescale_eq_of_metric_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (g : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)) (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {f φ : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (x : M) :
    (g.rescale f hf hf_pos).scalarCurvature x = (f x)⁻¹ *
      ((leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x -
        2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1) *
          laplaceBeltrami (𝓡∂ (n + 1)) φ x -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1) *
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 2) *
          ‖mgradient (𝓡∂ (n + 1)) φ x‖ ^ 2) := by
  obtain ⟨_⟩ := inst; subst hg
  simpa only [g.scalarCurvature_def] using g.scalarCurvature_rescale hf hf_pos hfφ x

private noncomputable def negRicciFactor (n : ℕ) (x : FlatClosedBall n) : ℝ :=
  Real.exp (2 * quadPoly 1 0 0 (flatClosedBallVal n x))

private lemma contMDiff_negRicciFactor (n : ℕ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (negRicciFactor n) := contMDiff_comp_flatClosedBallVal
  (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_quadPoly 1 0 0)))

private lemma negRicciFactor_pos (n : ℕ) (x : FlatClosedBall n) : 0 < negRicciFactor n x :=
  Real.exp_pos _

private noncomputable def negRicciMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : FlatClosedBall n ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  (TauCeti.WithMetric.metric (flatClosedBallMetric n)).rescale (negRicciFactor n)
    (contMDiff_negRicciFactor n) (negRicciFactor_pos n)

private lemma not_hasNonnegRicci_negRicciMetric {n : ℕ} (hn : 1 ≤ n) :
    ¬ @HasNonnegRicci _ _ _ _ _ _ (𝓡∂ (n + 1)) (FlatClosedBall n) _ _ _ _
      ⟨(negRicciMetric n).toRiemannianMetric⟩
      (Bundle.instIsContMDiffRiemannianBundle (negRicciMetric n)) := fun hric ↦ by
  let _ := euclidean_rb n 1; let x₀ : FlatClosedBall n := toFlatClosedBall 0
  have hx₀ : flatClosedBallVal n x₀ = 0 := flatClosedBallVal_toFlatClosedBall (by simp)
  have hscal_nonneg : 0 ≤ (negRicciMetric n).scalarCurvature x₀ := by
    rw [(negRicciMetric n).scalarCurvature_def]
    exact @scalarCurvature_nonneg_of_hasNonnegRicci _ _ _ _ _ _ (𝓡∂ (n + 1))
      (FlatClosedBall n) _ _ _ _ ⟨(negRicciMetric n).toRiemannianMetric⟩
      (Bundle.instIsContMDiffRiemannianBundle (negRicciMetric n)) hric x₀
  let φ : FlatClosedBall n → ℝ := quadPoly 1 0 0 ∘ flatClosedBallVal n
  have hlap : laplaceBeltrami (𝓡∂ (n + 1)) φ x₀ = ((n + 1 : ℕ) : ℝ) := by
    rw [laplaceBeltrami_comp_flatClosedBallVal (contDiff_quadPoly 1 0 0 (k := 2)).contDiffAt,
      laplacian_quadPoly, mul_one]
  have hgrad : mgradient (𝓡∂ (n + 1)) φ x₀ = 0 := by
    apply (isLocalRiemannianIsometry_flatClosedBallVal n).mfderiv_injective x₀
    apply (NormedSpace.fromTangentSpace (flatClosedBallVal n x₀)).injective
    rw [map_zero, map_zero, (isLocalRiemannianIsometry_flatClosedBallVal n).mfderiv_mgradient_comp
      ((contDiff_quadPoly 1 0 0 (k := 1)).contMDiff.mdifferentiable one_ne_zero _),
      TauCeti.Manifold.mgradient_eq_gradient, hx₀, gradient_quadPoly, smul_zero, add_zero]; rfl
  have hf0 : negRicciFactor n x₀ = 1 := by simp [negRicciFactor, quadPoly, hx₀]
  have hscal_val : (negRicciMetric n).scalarCurvature x₀ = _ :=
    scalarCurvature_rescale_eq_of_metric_eq (TauCeti.WithMetric.metric (flatClosedBallMetric n))
      rfl (contMDiff_negRicciFactor n) (negRicciFactor_pos n) (φ := φ) (fun _ ↦ rfl) x₀
  rw [hf0, scalarCurvature_flatClosedBall_eq_zero, hlap, hgrad, norm_zero,
    finrank_euclideanSpace_fin] at hscal_val
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  simp only [inv_one, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_sub] at hscal_val
  nlinarith

/-- **Negative witness for `HasNonnegRicci`**: for every `n ≥ 1`, there exists a compact connected
nontrivial smooth Riemannian `(n + 1)`-manifold with boundary failing
`HasNonnegRicci (𝓡∂ (n + 1)) M`. -/
theorem exists_not_hasNonnegRicci {n : ℕ} (hn : 1 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : Nontrivial M) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) M)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x))
      (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)), ¬ HasNonnegRicci (𝓡∂ (n + 1)) M :=
  ⟨FlatClosedBall n, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨(negRicciMetric n).toRiemannianMetric⟩,
    Bundle.instIsContMDiffRiemannianBundle (negRicciMetric n),
    not_hasNonnegRicci_negRicciMetric hn⟩

/-- On `∂(FlatClosedBall n)`, `II_x(v, w) = ⟪v, w⟫` for tangential vectors `v, w`. -/
theorem boundarySecondFundamentalForm_flatClosedBall_eq_inner {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) {v w : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : inner ℝ v (unitOutwardNormal hx) = 0) (hw : inner ℝ w (unitOutwardNormal hx) = 0) :
    boundarySecondFundamentalForm hx v w = inner ℝ v w := by
  let _ := euclidean_rb n 1
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) (FlatClosedBall n) := IsManifold.of_le (n := ∞) (by simp)
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := quadPoly 1 0 0
  let φ : FlatClosedBall n → ℝ := ψ ∘ flatClosedBallVal n
  let N : (y : FlatClosedBall n) → TangentSpace (𝓡∂ (n + 1)) y := mgradient (𝓡∂ (n + 1)) φ
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_quadPoly 1 0 0
  have hN_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% N) x :=
    (contMDiffAt_mgradient (n := 1)
      (((contMDiff_comp_flatClosedBallVal hψ_cd) x).of_le (by simp))).mdifferentiableAt (by simp)
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hN_bd : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n),
      N y = unitOutwardNormal hy := by
    filter_upwards with y hy; apply hiso.mfderiv_injective y
    apply (NormedSpace.fromTangentSpace (flatClosedBallVal n y)).injective; dsimp only [N, φ]
    rw [hiso.mfderiv_mgradient_comp (((contDiff_quadPoly 1 0 0 (k := 1)).contMDiff.mdifferentiable
        one_ne_zero) (flatClosedBallVal n y)), TauCeti.Manifold.mgradient_eq_gradient,
      gradient_quadPoly, one_smul, add_zero, mfderiv_flatClosedBallVal_unitOutwardNormal hy]; rfl
  have hψ_grad : DifferentiableAt ℝ (∇ ψ) (flatClosedBallVal n x) :=
    (((contDiff_quadPoly 1 0 0 (k := 2)).contDiffAt).gradient_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  rw [boundarySecondFundamentalForm_eq_inner_normal_deriv hx hN_md hN_bd hv hw,
    show N = mgradient (𝓡∂ (n + 1)) φ from rfl, ← hessian_def,
    show φ = ψ ∘ flatClosedBallVal n from rfl,
    hiso.hessian_comp (x := x) ((hψ_cd.contDiffAt.of_le (by simp)).contMDiffAt) v w,
    hessian_eq_iteratedFDeriv_model_space hψ_grad, iteratedFDeriv_two_apply,
    fderiv_fderiv_quadPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul]
  rw [innerSL_apply_apply, ← TauCeti.Manifold.inner_tangentSpace_vectorSpace, hiso.inner_mfderiv]

/-- `FlatClosedBall n` satisfies `HasBoundarySecondFundamentalFormGE n (FlatClosedBall n) 1`. -/
theorem hasBoundarySecondFundamentalFormGE_one_flatClosedBall (n : ℕ) :
    HasBoundarySecondFundamentalFormGE n (FlatClosedBall n) 1 := by
  rw [hasBoundarySecondFundamentalFormGE_iff]; intro x hx v hv
  rw [boundarySecondFundamentalForm_flatClosedBall_eq_inner hx hv hv,
    real_inner_self_eq_norm_sq, one_mul]

/-- **Sharpness / negative witness**: for `n ≥ 1` and `c > 1`,
`HasBoundarySecondFundamentalFormGE n (FlatClosedBall n) c` fails. -/
theorem not_hasBoundarySecondFundamentalFormGE_flatClosedBall_of_one_lt {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 1 < c) : ¬ HasBoundarySecondFundamentalFormGE n (FlatClosedBall n) c := by
  intro h; let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_single]; norm_num
  let x : FlatClosedBall n := toFlatClosedBall e₀
  have hx_val : flatClosedBallVal n x = e₀ := flatClosedBallVal_toFlatClosedBall he₀.le
  have hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
    rw [mem_boundary_flatClosedBall_iff, hx_val, he₀]
  let v : TangentSpace (𝓡∂ (n + 1)) x := liftBallTangent x e₁
  have hv_orth : inner ℝ v (unitOutwardNormal hx) = 0 := by
    rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv x,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace, mfderiv_flatClosedBallVal_liftBallTangent,
      mfderiv_flatClosedBallVal_unitOutwardNormal hx, hx_val]; simp [e₀, e₁, PiLp.inner_apply]
  have hle := h x hx v hv_orth
  rw [boundarySecondFundamentalForm_flatClosedBall_eq_inner hx hv_orth hv_orth,
    inner_liftBallTangent, real_inner_self_eq_norm_sq, he₁, one_pow, ← real_inner_self_eq_norm_sq,
    inner_liftBallTangent, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one] at hle; linarith

/-- On `FlatClosedBall n` (`n ≥ 1`), `HasBoundarySecondFundamentalFormGE` holds iff `c ≤ 1`. -/
theorem hasBoundarySecondFundamentalFormGE_flatClosedBall_iff {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    HasBoundarySecondFundamentalFormGE n (FlatClosedBall n) c ↔ c ≤ 1 := by
  refine ⟨fun h ↦ le_of_not_gt fun hc ↦
    not_hasBoundarySecondFundamentalFormGE_flatClosedBall_of_one_lt hn hc h, fun hc ↦ ?_⟩
  rw [hasBoundarySecondFundamentalFormGE_iff]; intro x hx v hv
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)).trans
    ((hasBoundarySecondFundamentalFormGE_one_flatClosedBall n) x hx v hv)

/-- **Negative witness for `IsPositiveHarmonicNonlinearNeumann`**: `u ≡ 2` on `FlatClosedBall n`
fails the boundary condition with `(q, lam) = (2, 1)`. -/
theorem not_isPositiveHarmonicNonlinearNeumann_const_two_flatClosedBall (n : ℕ) :
    ¬ IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) 2 1 (fun _ ↦ 2) := by
  rintro ⟨-, -, -, hbd⟩; obtain ⟨x, hx⟩ := boundary_flatClosedBall_nonempty n; have h := hbd x hx
  have hgrad0 : mgradient (𝓡∂ (n + 1)) (fun _ : FlatClosedBall n ↦ (2 : ℝ)) x = 0 :=
    ext_inner_right ℝ fun v ↦ by rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  rw [hgrad0, inner_zero_left] at h; norm_num at h

section WangConjectureDefs

local instance instWangIsContMDiffRiemannianBundleOne (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- **Wang's Conjecture (2021) at a fixed Riemannian `(n + 1)`-manifold `M`** (`CompactSpace M`,
`ConnectedSpace M`, `2 ≤ n`, `Ric ≥ 0`, `II ≥ 1`). -/
def WangConjectureAt (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] : Prop :=
  CompactSpace M → ConnectedSpace M → 2 ≤ n →
    HasNonnegRicci (𝓡∂ (n + 1)) M → HasBoundarySecondFundamentalFormGE n M 1 →
    ∀ {q lam : ℝ}, 1 < q → q ≤ (n + 1 : ℝ) / (n - 1 : ℝ) → 0 < lam → lam ≤ 1 / (q - 1) →
      ∀ u : M → ℝ, IsPositiveHarmonicNonlinearNeumann n M q lam u → (∃ c : ℝ, ∀ x : M, u x = c) ∨
        (q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
          ∃ (e : TauCeti.RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M (FlatClosedBall n))
            (a : EuclideanSpace ℝ (Fin (n + 1))), ‖a‖ < 1 ∧
              ∀ x : M, u x = modelBallHarmonicBubble n a (e x))

/-- Characterization of `WangConjectureAt`. -/
@[grind =]
theorem wangConjectureAt_iff (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] : WangConjectureAt n M ↔
      (CompactSpace M → ConnectedSpace M → 2 ≤ n →
        HasNonnegRicci (𝓡∂ (n + 1)) M → HasBoundarySecondFundamentalFormGE n M 1 →
        ∀ {q lam : ℝ}, 1 < q → q ≤ (n + 1 : ℝ) / (n - 1 : ℝ) → 0 < lam → lam ≤ 1 / (q - 1) →
          ∀ u : M → ℝ, IsPositiveHarmonicNonlinearNeumann n M q lam u →
            (∃ c : ℝ, ∀ x : M, u x = c) ∨ (q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
              ∃ (e : TauCeti.RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M (FlatClosedBall n))
                (a : EuclideanSpace ℝ (Fin (n + 1))), ‖a‖ < 1 ∧
                  ∀ x : M, u x = modelBallHarmonicBubble n a (e x))) := Iff.rfl

end WangConjectureDefs

/-- **Wang's Conjecture in dimension `n + 1`** (`2 ≤ n`), universally quantified in `Type u`. -/
def WangConjecture.{u} (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)], WangConjectureAt n M

/-- Characterization of `WangConjecture`. -/
@[grind =]
theorem wangConjecture_iff.{u} (n : ℕ) : WangConjecture.{u} n ↔
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
      [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)], WangConjectureAt n M := Iff.rfl

/-- **Guo–Wang Conjecture (2020) on `FlatClosedBall n`**. -/
def GuoWangConjectureAt (n : ℕ) : Prop :=
  2 ≤ n → ∀ {q lam : ℝ}, 1 < q → q ≤ (n + 1 : ℝ) / (n - 1 : ℝ) → 0 < lam → lam ≤ 1 / (q - 1) →
    ∀ u : FlatClosedBall n → ℝ, IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) q lam u →
      (∃ c : ℝ, ∀ x : FlatClosedBall n, u x = c) ∨
        (q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
          ∃ a : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ < 1 ∧
            ∀ x : FlatClosedBall n, u x = modelBallHarmonicBubble n a x)

/-- Characterization of `GuoWangConjectureAt`. -/
@[grind =]
theorem guoWangConjectureAt_iff (n : ℕ) : GuoWangConjectureAt n ↔
    (2 ≤ n → ∀ {q lam : ℝ}, 1 < q → q ≤ (n + 1 : ℝ) / (n - 1 : ℝ) → 0 < lam → lam ≤ 1 / (q - 1) →
      ∀ u : FlatClosedBall n → ℝ,
        IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n) q lam u →
        (∃ c : ℝ, ∀ x : FlatClosedBall n, u x = c) ∨
          (q = (n + 1 : ℝ) / (n - 1 : ℝ) ∧ lam = (n - 1 : ℝ) / 2 ∧
            ∃ a : EuclideanSpace ℝ (Fin (n + 1)), ‖a‖ < 1 ∧
              ∀ x : FlatClosedBall n, u x = modelBallHarmonicBubble n a x)) := Iff.rfl

/-- **Global Guo–Wang Conjecture** across all dimensions `n ≥ 2` (`N = n + 1 ≥ 3`). -/
def GuoWangConjecture : Prop := ∀ n : ℕ, 2 ≤ n → GuoWangConjectureAt n

/-- Characterization of `GuoWangConjecture`. -/
@[grind =]
theorem guoWangConjecture_iff :
    GuoWangConjecture ↔ ∀ n : ℕ, 2 ≤ n → GuoWangConjectureAt n := Iff.rfl

private lemma self_isometry_flatClosedBall_norm_and_inner {n : ℕ}
    (e : TauCeti.RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (FlatClosedBall n) (FlatClosedBall n)) :
    (∀ x : FlatClosedBall n, ‖flatClosedBallVal n (e x)‖ = ‖flatClosedBallVal n x‖) ∧
      ∀ x y : FlatClosedBall n, inner ℝ (flatClosedBallVal n (e x)) (flatClosedBallVal n (e y)) =
        inner ℝ (flatClosedBallVal n x) (flatClosedBallVal n y) := by
  have hed : ∀ a b : FlatClosedBall n,
      dist (flatClosedBallVal n (e a)) (flatClosedBallVal n (e b)) =
        dist (flatClosedBallVal n a) (flatClosedBallVal n b) := fun a b ↦ by
    rw [dist_edist, dist_edist, ← riemannianEDist_flatClosedBall_eq n (e a) (e b),
      e.riemannianEDist_eq a b, riemannianEDist_flatClosedBall_eq n a b]
  let z₀ : FlatClosedBall n := toFlatClosedBall 0
  have hz₀ : flatClosedBallVal n z₀ = 0 := flatClosedBallVal_toFlatClosedBall (by simp)
  have he0 : flatClosedBallVal n (e z₀) = 0 := by
    by_contra hp; have hp_pos : 0 < ‖flatClosedBallVal n (e z₀)‖ := norm_pos_iff.mpr hp
    let y := -(‖flatClosedBallVal n (e z₀)‖⁻¹ • flatClosedBallVal n (e z₀))
    have hy_norm : ‖y‖ = 1 := by simpa [y] using (unitDir_norm_and_inner hp).1
    let w : FlatClosedBall n := e.symm (toFlatClosedBall y)
    have hew : flatClosedBallVal n (e w) = y := by
      simp [w, flatClosedBallVal_toFlatClosedBall hy_norm.le]
    have hd_le : dist (flatClosedBallVal n (e z₀)) (flatClosedBallVal n (e w)) ≤ 1 := by
      rw [hed z₀ w, hz₀, dist_zero_left]; exact norm_flatClosedBallVal_le n w
    have hd_val : dist (flatClosedBallVal n (e z₀)) (flatClosedBallVal n (e w)) =
        1 + ‖flatClosedBallVal n (e z₀)‖ := by
      rw [hew, dist_eq_norm, show flatClosedBallVal n (e z₀) - y =
          (1 + ‖flatClosedBallVal n (e z₀)‖⁻¹) • flatClosedBallVal n (e z₀) by
          simp only [y, sub_neg_eq_add, add_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp [hp_pos.ne']; ring
    linarith
  have hnorm : ∀ x : FlatClosedBall n, ‖flatClosedBallVal n (e x)‖ = ‖flatClosedBallVal n x‖ :=
    fun x ↦ by simpa only [he0, hz₀, dist_zero_right] using hed x z₀
  refine ⟨hnorm, fun x y ↦ ?_⟩
  have hsub : ‖flatClosedBallVal n (e x) - flatClosedBallVal n (e y)‖ ^ 2 =
      ‖flatClosedBallVal n x - flatClosedBallVal n y‖ ^ 2 := by
    simpa only [dist_eq_norm] using congrArg (· ^ 2) (hed x y)
  rw [norm_sub_sq_real, norm_sub_sq_real, hnorm x, hnorm y] at hsub; linarith

/-- `WangConjectureAt n (FlatClosedBall n)` implies `GuoWangConjectureAt n`. -/
theorem guoWangConjectureAt_of_wangConjectureAt {n : ℕ}
    (h : WangConjectureAt n (FlatClosedBall n)) : GuoWangConjectureAt n := by
  rw [guoWangConjectureAt_iff]; dsimp only [WangConjectureAt] at h
  intro hn q lam hq1 hq2 hlam1 hlam2 u hu
  rcases h inferInstance inferInstance hn (hasNonnegRicci_flatClosedBall n)
      (hasBoundarySecondFundamentalFormGE_one_flatClosedBall n) hq1 hq2 hlam1 hlam2 u hu with
    hc | ⟨hq, hlam, e, a, ha, heq⟩
  · exact Or.inl hc
  · obtain ⟨hnorm, hinner⟩ := self_isometry_flatClosedBall_norm_and_inner e
    let xa : FlatClosedBall n := e.symm (toFlatClosedBall a)
    have hxa_map : flatClosedBallVal n (e xa) = a := by
      simp [xa, flatClosedBallVal_toFlatClosedBall ha.le]
    let a' := flatClosedBallVal n xa
    have ha'_norm : ‖a'‖ = ‖a‖ := by rw [← hxa_map]; exact (hnorm xa).symm
    refine Or.inr ⟨hq, hlam, a', ha'_norm.trans_lt ha, fun x ↦ ?_⟩
    rw [heq x, modelBallHarmonicBubble_def, modelBallHarmonicBubble_def, ha'_norm, hnorm x,
      show inner ℝ (flatClosedBallVal n (e x)) a = inner ℝ (flatClosedBallVal n x) a' by
        rw [← hxa_map]; exact hinner x xa]

/-- `WangConjecture.{0} n` implies `GuoWangConjectureAt n`. -/
theorem guoWangConjectureAt_of_wangConjecture {n : ℕ} (h : WangConjecture.{0} n) :
    GuoWangConjectureAt n := guoWangConjectureAt_of_wangConjectureAt (h (FlatClosedBall n))

/-- Global `WangConjecture.{0}` implies `GuoWangConjecture`. -/
theorem guoWangConjecture_of_wangConjecture (h : ∀ n : ℕ, 2 ≤ n → WangConjecture.{0} n) :
    GuoWangConjecture := fun n hn ↦ guoWangConjectureAt_of_wangConjecture (h n hn)

/-- **Sharpness / non-vacuity witness on `FlatClosedBall n`**: for `n ≥ 2`, there exists a
nonconstant positive smooth harmonic solution on `FlatClosedBall n` at the critical parameters. -/
theorem exists_not_const_isPositiveHarmonicNonlinearNeumann_flatClosedBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : FlatClosedBall n → ℝ,
      IsPositiveHarmonicNonlinearNeumann n (FlatClosedBall n)
        ((n + 1 : ℝ) / (n - 1 : ℝ)) ((n - 1 : ℝ) / 2) u ∧
      ¬ ∃ c : ℝ, ∀ x : FlatClosedBall n, u x = c := by
  let a : EuclideanSpace ℝ (Fin (n + 1)) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have ha_ne : a ≠ 0 := fun h ↦ by have := congrArg (· 0) h; norm_num [a] at this
  have ha_lt : ‖a‖ < 1 := by rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single]; norm_num
  exact ⟨modelBallHarmonicBubble n a,
    isPositiveHarmonicNonlinearNeumann_modelBallHarmonicBubble hn ha_lt,
    not_const_modelBallHarmonicBubble_of_ne_zero hn ha_ne ha_lt⟩

end CanonicalConjectures

end PaperLib.Geometry.Riemannian

end
