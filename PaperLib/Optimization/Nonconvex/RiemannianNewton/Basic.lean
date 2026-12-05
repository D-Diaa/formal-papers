/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Geometry.Riemannian.SubmersionGeodesic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Riemannian Newton's Method, Submersion Degeneracy, and Spectral-Truncated Steps

Intrinsic theory of Riemannian Newton's Method (RNM), its spectral-truncated modification (mRNM),
and Riemannian submersion optimization on canonical `TauCeti` smooth Riemannian manifolds.

## Main declarations

- **Hessian & geodesic 2nd derivative**: `mhessianOp`, `inner_mhessianOp`, `inner_mhessianOp_symm`,
  `isSymmetric_mhessianOp`, `inner_mhessianOp_eq_criticalHessian`, `mhessianOp_model_space_apply`,
  `deriv_deriv_comp_of_isGeodesicCurveOn`, `deriv_deriv_comp_of_isGeodesicCurve`,
  `deriv_deriv_comp_riemannianExp_smul_zero`.
- **Newton equation & iteration**: `IsManifoldNewtonStep`, `IsRiemannianNewtonSeq`,
  `isManifoldNewtonStep_iff_forall_hessian`, `IsManifoldNewtonStep.mvfderiv_lt_zero`,
  `isManifoldNewtonStep_iff_forall_hessian_eq_neg_mvfderiv`,
  `IsManifoldNewtonStep.unique_of_injective`, `isRiemannianNewtonSeq_const_of_mgradient_eq_zero`,
  `IsRiemannianNewtonSeq.succ_eq_self_of_mgradient_eq_zero`.
- **Submersion optimization**: `mgradient_comp_submersion`, `mgradient_comp_eq_zero_iff`,
  `starProjection_mhessianOp_comp_horizontalLift`, `hessian_comp_horizontalLift`,
  `mhessianOp_comp_eq_zero_of_mem_ker`, `hessian_comp_eq_zero_of_mem_ker`,
  `mem_expDomain_of_horizontalLift_mem_expDomain`, `map_riemannianExp_horizontalLift`.
- **Linear Newton & mRNM**: `IsLinearNewtonStep`, `IsAugmentedNewtonSolution`, `opMatrix`,
  `mulVec_opMatrix_iff_isLinearNewtonStep`, `truncatedNewtonStep`,
  `norm_sq_truncatedNewtonStep_antitone`, `isLinearNewtonStep_truncatedNewtonStep`,
  `isAugmentedNewtonSolution_truncatedNewtonStep_of_ker`, `IsOrthogonalSplitting`,
  `projQuotientHess`, `projQuotientHess_eigenvector_iff`,
  `mhessianOp_comp_horizontalLift_eigenvector_iff`.
- **`[Nontrivial]` witnesses**: `exists_isManifoldNewtonStep_and_not`,
  `exists_isRiemannianNewtonSeq_and_not`, `exists_submersion_critical_vertical_degeneracy`,
  `exists_isLinearNewtonStep_and_not`, `exists_isAugmentedNewtonSolution_and_not`,
  `exists_truncatedNewtonStep_active_and_zero`, `exists_isOrthogonalSplitting_and_not`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace PaperLib.Optimization.RiemannianNewton

private lemma eventually_mdifferentiableAt_of_contMDiffAt_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
  rcases (contMDiffWithinAt_univ.2 hf).contMDiffOn' le_rfl (by simp) with ⟨u, hu, hxu, hfu⟩
  simp only [Set.insert_eq_of_mem, Set.mem_univ, Set.univ_inter] at hfu
  filter_upwards [hu.mem_nhds hxu] with y hy
  exact ((hfu y hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hu.mem_nhds hy)

section ManifoldCore

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Riemannian Hessian Linear Operator and Geodesic Second Derivative -/

section ManifoldC2

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma contMDiffAt_one_mgradient {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    CMDiffAt 1 (T% (mgradient I f)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  simpa only [one_add_one_eq_two] using contMDiffAt_mgradient (I := I) (f := f) (x := x) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)

variable (I) in
/-- The **Riemannian Hessian linear operator** `H_f(x) : T_x M →L[ℝ] T_x M`, defined as
`v ↦ ∇_v (grad f)`. -/
def mhessianOp (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  leviCivitaConnection I M (mgradient I f) x

theorem mhessianOp_def (f : M → ℝ) (x : M) :
    mhessianOp I f x = leviCivitaConnection I M (mgradient I f) x := by rw [mhessianOp]

@[simp]
theorem inner_mhessianOp (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    ⟪mhessianOp I f x v, w⟫_ℝ = hessian I f x v w := by rw [mhessianOp_def, hessian_def]

/-- Self-adjointness of `mhessianOp I f x` for a `C²` function at `x`. -/
theorem inner_mhessianOp_symm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v w : TangentSpace I x) : ⟪mhessianOp I f x v, w⟫_ℝ = ⟪v, mhessianOp I f x w⟫_ℝ := by
  rw [inner_mhessianOp, hessian_symm x hf v w, ← inner_mhessianOp, real_inner_comm]

/-- Symmetry of the underlying linear map of `mhessianOp I f x` for a `C²` function at `x`. -/
theorem isSymmetric_mhessianOp {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (mhessianOp I f x).toLinearMap.IsSymmetric := fun v w ↦ inner_mhessianOp_symm hf v w

/-- At a critical point `grad f x = 0`, `mhessianOp` agrees with `TauCeti.criticalHessian`. -/
theorem inner_mhessianOp_eq_criticalHessian [I.Boundaryless] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : mgradient I f x = 0) (v w : TangentSpace I x) :
    ⟪mhessianOp I f x v, w⟫_ℝ = TauCeti.criticalHessian I f x v w := by
  rw [inner_mhessianOp]; exact hessian_eq_criticalHessian hf (mgradient_eq_zero_iff.mp hcrit) v w

private lemma hessian_diag_eq_of_eq {f : M → ℝ} {p q : M} (hpq : p = q)
    {v : TangentSpace I p} {w : TangentSpace I q}
    (hvw : cast (congrArg (TangentSpace I) hpq) v = w) : hessian I f p v v = hessian I f q w w := by
  subst hpq; simp only [cast_eq] at hvw; rw [hvw]

/-- **Geodesic second-derivative formula (open set).** Along a geodesic `γ` on an open set `s`
containing `t`, if `f` is `C²` at `γ t`, then `(f ∘ γ)''(t) = hessian I f (γ t) γ'(t) γ'(t)`. -/
theorem hasDerivAt_deriv_comp_of_isGeodesicCurveOn {f : M → ℝ} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s) (hγ : IsGeodesicCurveOn I γ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hγt := (hγ.mdifferentiableOn t ht).mdifferentiableAt (hs.mem_nhds ht)
  have hderiv_ev :
      deriv (f ∘ γ) =ᶠ[𝓝 t] fun r ↦ ⟪mgradient I f (γ r), curveVelocity I γ r⟫_ℝ := by
    filter_upwards [hs.mem_nhds ht,
      hγt.continuousAt.preimage_mem_nhds (eventually_mdifferentiableAt_of_contMDiffAt_two hf)]
      with r hr hfr
    rw [(hasDerivAt_comp_curve hfr (hasMFDerivAt_curveVelocity
      ((hγ.mdifferentiableOn r hr).mdifferentiableAt (hs.mem_nhds hr)))).deriv, inner_mgradient]
  have hG := (contMDiffAt_one_mgradient hf).mdifferentiableAt one_ne_zero
  have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve hγt
    (differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) (hG.comp t hγt)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
    (differentiableAt_sectionCoord_curveVelocity γ hγ.contMDiffOn hs ht)
  have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def]; exact ((isGeodesicCurveOn_iff_of_isOpen hs).mp hγ).2 t ht
  rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
    (hasMFDerivAt_curveVelocity hγt) hG, ← mhessianOp_def, hacc, inner_zero_right, add_zero,
    inner_mhessianOp] at hprod
  exact hprod.congr_of_eventuallyEq hderiv_ev

/-- **Geodesic second-derivative formula (open set, `deriv` form).** -/
theorem deriv_deriv_comp_of_isGeodesicCurveOn {f : M → ℝ} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s) (hγ : IsGeodesicCurveOn I γ s)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) :
    deriv (deriv (f ∘ γ)) t = hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) :=
  (hasDerivAt_deriv_comp_of_isGeodesicCurveOn hs ht hγ hf).deriv

/-- **Geodesic second-derivative formula (all-time geodesic).** Along `γ` with `γ 0 = x` and
initial velocity `v`, `(f ∘ γ)''(0) = hessian I f x v v`. -/
theorem deriv_deriv_comp_of_isGeodesicCurve {f : M → ℝ} {γ : ℝ → M} {x : M}
    {v : TangentSpace I x} (hγ : IsGeodesicCurve I γ) (hx : γ 0 = x)
    (hv : cast (congrArg (TangentSpace I) hx) (curveVelocity I γ 0) = v)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) : deriv (deriv (f ∘ γ)) 0 = hessian I f x v v := by
  subst hx; simp only [cast_eq] at hv; rw [← hv]
  exact deriv_deriv_comp_of_isGeodesicCurveOn isOpen_univ (mem_univ 0)
    (isGeodesicCurveOn_univ.mpr hγ) hf

/-! ### 2. Riemannian Newton Equation and Iteration on Manifolds -/

variable (I) in
/-- A tangent vector `v ∈ T_x M` is a **Riemannian Newton step** when `H_f(x)(v) = -grad f(x)`. -/
def IsManifoldNewtonStep (f : M → ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  mhessianOp I f x v = -mgradient I f x

@[simp]
theorem isManifoldNewtonStep_iff {f : M → ℝ} {x : M} {v : TangentSpace I x} :
    IsManifoldNewtonStep I f x v ↔ mhessianOp I f x v = -mgradient I f x := Iff.rfl

/-- Variational characterization of a Riemannian Newton step via `hessian` and `mgradient`. -/
theorem isManifoldNewtonStep_iff_forall_hessian {f : M → ℝ} {x : M} {v : TangentSpace I x} :
    IsManifoldNewtonStep I f x v ↔
      ∀ w : TangentSpace I x, hessian I f x v w = -⟪mgradient I f x, w⟫_ℝ :=
  ⟨fun h w ↦ by rw [← inner_mhessianOp, h, inner_neg_left],
   fun h ↦ ext_inner_right ℝ fun w ↦ by rw [inner_mhessianOp, h w, inner_neg_left]⟩

/-- Variational characterization of a Riemannian Newton step via `hessian` and `mvfderiv`. -/
theorem isManifoldNewtonStep_iff_forall_hessian_eq_neg_mvfderiv {f : M → ℝ} {x : M}
    {v : TangentSpace I x} :
    IsManifoldNewtonStep I f x v ↔
      ∀ w : TangentSpace I x, hessian I f x v w = -mvfderiv I f x w := by
  simp only [isManifoldNewtonStep_iff_forall_hessian, inner_mgradient]

/-- The zero tangent vector is a Riemannian Newton step at `x` iff `mgradient I f x = 0`. -/
theorem isManifoldNewtonStep_zero_iff {f : M → ℝ} {x : M} :
    IsManifoldNewtonStep I f x 0 ↔ mgradient I f x = 0 := by simp [IsManifoldNewtonStep, eq_comm]

/-- Uniqueness of the Riemannian Newton step whenever `mhessianOp I f x` is injective. -/
theorem IsManifoldNewtonStep.unique_of_injective {f : M → ℝ} {x : M} {v₁ v₂ : TangentSpace I x}
    (hinj : Function.Injective (mhessianOp I f x))
    (h₁ : IsManifoldNewtonStep I f x v₁) (h₂ : IsManifoldNewtonStep I f x v₂) : v₁ = v₂ :=
  hinj (h₁.trans h₂.symm)

/-- Strict positive definiteness of `hessian I f x` implies injectivity of `mhessianOp I f x`. -/
theorem injective_mhessianOp_of_pos_hessian {f : M → ℝ} {x : M}
    (hpos : ∀ w : TangentSpace I x, w ≠ 0 → 0 < hessian I f x w w) :
    Function.Injective (mhessianOp I f x) := by
  intro v₁ v₂ h; by_contra hne; have hlt := hpos (v₁ - v₂) (sub_ne_zero.mpr hne)
  rw [← inner_mhessianOp, map_sub, h, sub_self, inner_zero_left] at hlt; exact lt_irrefl 0 hlt

/-- Uniqueness of the Riemannian Newton step when `hessian I f x` is strictly positive definite. -/
theorem IsManifoldNewtonStep.unique_of_pos_hessian {f : M → ℝ} {x : M} {v₁ v₂ : TangentSpace I x}
    (hpos : ∀ w : TangentSpace I x, w ≠ 0 → 0 < hessian I f x w w)
    (h₁ : IsManifoldNewtonStep I f x v₁) (h₂ : IsManifoldNewtonStep I f x v₂) : v₁ = v₂ :=
  h₁.unique_of_injective (injective_mhessianOp_of_pos_hessian hpos) h₂

/-- **Strict descent of the Riemannian Newton step.** If `hessian I f x` is strictly positive
definite at a non-critical point `x`, then `df_x(v) < 0`. -/
theorem IsManifoldNewtonStep.mvfderiv_lt_zero {f : M → ℝ} {x : M} {v : TangentSpace I x}
    (hv : IsManifoldNewtonStep I f x v)
    (hpos : ∀ w : TangentSpace I x, w ≠ 0 → 0 < hessian I f x w w)
    (hgrad : mgradient I f x ≠ 0) : mvfderiv I f x v < 0 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hgrad (isManifoldNewtonStep_zero_iff.mp (h0 ▸ hv))
  have hval : mvfderiv I f x v = -hessian I f x v v := by
    rw [← inner_mgradient, ← inner_mhessianOp, hv, inner_neg_left, neg_neg]
  rw [hval]; linarith [hpos v hv0]

end ManifoldC2

section ManifoldSmooth

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Geodesic second-derivative formula along `riemannianExp`.** For `C²` `f` at `x`,
`(d²/dt²)|_{t=0} f(exp_x(t • v)) = hessian I f x v v`. -/
theorem deriv_deriv_comp_riemannianExp_smul_zero [I.Boundaryless] [T2Space M] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v : TangentSpace I x) :
    deriv (deriv (fun t : ℝ ↦ f (riemannianExp I M x (t • v)))) 0 = hessian I f x v v := by
  have hfun : (fun t : ℝ ↦ f (riemannianExp I M x (t • v))) = f ∘ maximalGeodesic I M x v :=
    funext fun t ↦ by simp [riemannianExp_smul]
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x v
  have hopen := isOpen_geodesicInterval (I := I) (M := M) (p := x) (v := v)
  have h0 : (0 : ℝ) ∈ geodesicInterval I M x v := zero_mem_geodesicInterval
  rw [hfun, deriv_deriv_comp_of_isGeodesicCurveOn hopen h0 hgeo.isGeodesicCurveOn
    (by simpa only [hgeo.base_eq] using hf)]
  have hvel := hgeo.velocity_eq; rw [curveVelocityWithin_of_mem_nhds (hopen.mem_nhds h0)] at hvel
  exact hessian_diag_eq_of_eq hgeo.base_eq hvel

variable (I) in
/-- A **Riemannian Newton sequence** consists of iterates `x n` and Newton steps `v n` guarded by
`v n ∈ expDomain I M (x n)` so `riemannianExp` never hits its totalized junk value. -/
def IsRiemannianNewtonSeq (f : M → ℝ) (x : ℕ → M) (v : (n : ℕ) → TangentSpace I (x n)) : Prop :=
  ∀ n, IsManifoldNewtonStep I f (x n) (v n) ∧ v n ∈ expDomain I M (x n) ∧
    x (n + 1) = riemannianExp I M (x n) (v n)

theorem isRiemannianNewtonSeq_iff {f : M → ℝ} {x : ℕ → M} {v : (n : ℕ) → TangentSpace I (x n)} :
    IsRiemannianNewtonSeq I f x v ↔
      ∀ n, IsManifoldNewtonStep I f (x n) (v n) ∧ v n ∈ expDomain I M (x n) ∧
        x (n + 1) = riemannianExp I M (x n) (v n) := Iff.rfl

/-- **Stationary fixed-point theorem.** Every critical point `x₀` admits the constant sequence. -/
theorem isRiemannianNewtonSeq_const_of_mgradient_eq_zero [I.Boundaryless] [T2Space M]
    {f : M → ℝ} {x₀ : M} (hcrit : mgradient I f x₀ = 0) :
    IsRiemannianNewtonSeq I f (fun _ ↦ x₀) (fun _ ↦ (0 : TangentSpace I x₀)) :=
  fun _ ↦ ⟨isManifoldNewtonStep_zero_iff.mpr hcrit, zero_mem_expDomain x₀,
    (riemannianExp_zero x₀).symm⟩

/-- At a nondegenerate critical point `x n`, any Riemannian Newton sequence satisfies `v n = 0` and
`x (n + 1) = x n`. -/
theorem IsRiemannianNewtonSeq.succ_eq_self_of_mgradient_eq_zero [I.Boundaryless] [T2Space M]
    {f : M → ℝ} {x : ℕ → M} {v : (n : ℕ) → TangentSpace I (x n)}
    (h : IsRiemannianNewtonSeq I f x v) {n : ℕ} (hcrit : mgradient I f (x n) = 0)
    (hinj : Function.Injective (mhessianOp I f (x n))) : v n = 0 ∧ x (n + 1) = x n := by
  have hv0 : v n = 0 := (h n).1.unique_of_injective hinj (isManifoldNewtonStep_zero_iff.mpr hcrit)
  exact ⟨hv0, by rw [(h n).2.2, hv0, riemannianExp_zero]⟩

end ManifoldSmooth
end ManifoldCore

section ModelSpaceHessian

open scoped Gradient
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a finite-dimensional real inner-product space, `mhessianOp` agrees with `fderiv ℝ (∇ f)`. -/
theorem mhessianOp_model_space_apply {f : F → ℝ} {x : F} (hgrad : DifferentiableAt ℝ (∇ f) x)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    NormedSpace.fromTangentSpace x (mhessianOp 𝓘(ℝ, F) f x v) =
      fderiv ℝ (∇ f) x (NormedSpace.fromTangentSpace x v) := by
  have hm : mgradient 𝓘(ℝ, F) f = ∇ f := funext fun y ↦ mgradient_eq_gradient f y
  have hmgrad : DifferentiableAt ℝ (mgradient 𝓘(ℝ, F) f) x := by rw [hm]; exact hgrad
  have hconn := leviCivitaConnection_eq_fderiv_model_space hmgrad (NormedSpace.fromTangentSpace x v)
  rw [mhessianOp_def]
  simpa only [NormedSpace.fromTangentSpace, ContinuousLinearEquiv.symm_apply_apply, hm] using hconn

/-- On a real inner-product space, `y ↦ (1 / 2) * ‖y‖ ^ 2` has `mgradient = id`. -/
theorem mgradient_half_norm_sq_model_space (x : F) :
    mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  apply (NormedSpace.fromTangentSpace x).injective; refine ext_inner_right ℝ fun v ↦ ?_
  have h : ⟪mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x,
      (NormedSpace.fromTangentSpace x).symm v⟫_ℝ =
      fderiv ℝ (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x v := by
    rw [inner_mgradient, mvfderiv_eq_fderiv]; simp
  rw [inner_tangentSpace_vectorSpace] at h; simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, fderiv_const_mul ((contDiff_norm_sq ℝ (E := F) (n := 1)).differentiable one_ne_zero x),
    smul_apply, fderiv_norm_sq_apply, smul_eq_mul, smul_apply, innerSL_apply_apply, nsmul_eq_mul]
  change (1 / 2 : ℝ) * ((2 : ℝ) * ⟪x, v⟫_ℝ) = ⟪x, v⟫_ℝ; ring

/-- On a real inner-product space, `y ↦ (1 / 2) * ‖y‖ ^ 2` has `mhessianOp = id`. -/
theorem mhessianOp_half_norm_sq_model_space (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    mhessianOp 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x v = v := by
  have hgrad_eq : ∇ (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = id := funext fun y ↦
    (mgradient_eq_gradient_of_eq rfl (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y).symm.trans
      (mgradient_half_norm_sq_model_space y)
  apply (NormedSpace.fromTangentSpace x).injective
  rw [mhessianOp_model_space_apply (by rw [hgrad_eq]; exact differentiableAt_id) v,
    hgrad_eq, fderiv_id, ContinuousLinearMap.id_apply]

end ModelSpaceHessian

/-! ### 3. Riemannian Submersion Optimization (Total Space vs. Base) -/

section SubmersionOptimization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section GradientLifting
variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Gradient lifting under a Riemannian submersion.** -/
theorem mgradient_comp_submersion {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : MDifferentiableAt J 𝓘(ℝ) f (p x)) :
    mgradient I (f ∘ p) x = hp.horizontalLift x (mgradient J f (p x)) := hp.mgradient_comp hf

/-- Critical-point equivalence under a Riemannian submersion. -/
theorem mgradient_comp_eq_zero_iff {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : MDifferentiableAt J 𝓘(ℝ) f (p x)) :
    mgradient I (f ∘ p) x = 0 ↔ mgradient J f (p x) = 0 := by
  rw [hp.mgradient_comp hf]
  exact ⟨fun h ↦ (hp.horizontalLift x).injective (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- The lifted gradient `grad (f ∘ p) x` is always horizontal. -/
theorem mgradient_comp_mem_orthogonal_ker {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : MDifferentiableAt J 𝓘(ℝ) f (p x)) :
    mgradient I (f ∘ p) x ∈ (mfderiv I J p x).kerᗮ := by
  rw [hp.mgradient_comp hf]; exact hp.horizontalLift_mem_orthogonal_ker x _

end GradientLifting

section HessianSubmersion

variable [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

private lemma mdifferentiableAt_horizontalLift_one {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {s : Π y : N, TangentSpace J y} {x : M} (hs : CMDiffAt 1 (T% s) (p x)) :
    MDiffAt (T% (fun y ↦ hp.horizontalLift y (s (p y)))) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact (hp.contMDiffAt_horizontalLift hs (by norm_num)).mdifferentiableAt one_ne_zero

private lemma mhessianOp_comp_eq_leviCivita_horizontalLift {p : M → N}
    (hp : IsRiemannianSubmersion I J p) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) :
    mhessianOp I (f ∘ p) x =
      leviCivitaConnection I M (fun y ↦ hp.horizontalLift y (mgradient J f (p y))) x := by
  have hpc : ContMDiffAt I J 2 p x := (hp.isSubmersion.contMDiff.of_le (by simp)) x
  have hev : mgradient I (f ∘ p) =ᶠ[𝓝 x] fun y ↦ hp.horizontalLift y (mgradient J f (p y)) := by
    filter_upwards
      [hpc.continuousAt.preimage_mem_nhds (eventually_mdifferentiableAt_of_contMDiffAt_two hf)]
      with y hy using hp.mgradient_comp hy
  rw [mhessianOp_def]
  exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((contMDiffAt_one_mgradient (hf.comp x hpc)).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_horizontalLift_one hp (contMDiffAt_one_mgradient hf)) Filter.univ_mem hev

/-- **Horizontal Hessian operator projection.** `dp_x (H_{f ∘ p}(x)(L_x v')) = H_f(p x)(v')`. -/
theorem mfderiv_mhessianOp_comp_horizontalLift {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (v' : TangentSpace J (p x)) :
    mfderiv I J p x (mhessianOp I (f ∘ p) x (hp.horizontalLift x v')) =
      mhessianOp J f (p x) v' := by
  rw [mhessianOp_comp_eq_leviCivita_horizontalLift hp hf, mhessianOp_def]
  exact hp.mfderiv_covariantDerivative_horizontalLift
    (isLeviCivitaConnection_leviCivitaConnection I)
    (isLeviCivitaConnection_leviCivitaConnection J) (contMDiffAt_one_mgradient hf) v'

/-- **Horizontal Hessian lifting.** The horizontal orthogonal projection of `H_{f ∘ p}(x)(L_x v')`
equals `L_x (H_f(p x)(v'))`. -/
theorem starProjection_mhessianOp_comp_horizontalLift {p : M → N}
    (hp : IsRiemannianSubmersion I J p) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (v' : TangentSpace J (p x)) :
    (mfderiv I J p x).kerᗮ.starProjection (mhessianOp I (f ∘ p) x (hp.horizontalLift x v')) =
      hp.horizontalLift x (mhessianOp J f (p x) v') := by
  rw [← hp.horizontalLift_mfderiv, mfderiv_mhessianOp_comp_horizontalLift hp hf v']

/-- **Horizontal scalar Hessian invariance.** On horizontal lifts `L_x v'` and `L_x w'`, the
total-space scalar Hessian of `f ∘ p` coincides with the base scalar Hessian of `f`. -/
theorem hessian_comp_horizontalLift {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (v' w' : TangentSpace J (p x)) :
    hessian I (f ∘ p) x (hp.horizontalLift x v') (hp.horizontalLift x w') =
      hessian J f (p x) v' w' := by
  rw [← inner_mhessianOp, ← inner_mhessianOp]
  have hw := Submodule.starProjection_eq_self_iff.mpr (hp.horizontalLift_mem_orthogonal_ker x w')
  rw [← hw, ← Submodule.inner_starProjection_left_eq_right,
    starProjection_mhessianOp_comp_horizontalLift hp hf v', (hp.horizontalLift x).inner_map_map]

/-- **Critical-point vertical degeneracy of `mhessianOp`.** At `grad f (p x) = 0`, every vertical
vector `z ∈ ker (dp_x)` satisfies `H_{f ∘ p}(x)(z) = 0`. -/
theorem mhessianOp_comp_eq_zero_of_mem_ker {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (hcrit : mgradient J f (p x) = 0)
    {z : TangentSpace I x} (hz : z ∈ (mfderiv I J p x).ker) : mhessianOp I (f ∘ p) x z = 0 := by
  let _ : IsManifold J ((1 : ℕ∞ω) + 1) N := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold J 2 N)
  let _ : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  rw [mhessianOp_comp_eq_leviCivita_horizontalLift hp hf]
  set e := trivializationAt F (TangentSpace J) (p x); set b := Module.finBasis ℝ F
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (p x)
  have hpc : ContMDiffAt I J 2 p x := (hp.isSubmersion.contMDiff.of_le (by simp)) x
  have hpd := hpc.mdifferentiableAt (by simp); have hG := contMDiffAt_one_mgradient hf
  set σ : Fin (Module.finrank ℝ F) → N → ℝ :=
    fun i ↦ LinearMap.piApply (e.localFrameCoeff J b i) (mgradient J f)
  set E_lift : Fin (Module.finrank ℝ F) → Π y : M, TangentSpace I y :=
    fun i y ↦ hp.horizontalLift y (e.localFrame b i (p y))
  have hσ_diff (i) := mdifferentiableAt_localFrameCoeff b hbase (hG.mdifferentiableAt one_ne_zero) i
  have hσ_zero (i) : σ i (p x) = 0 := by
    change e.localFrameCoeff J b i (p x) (mgradient J f (p x)) = 0; rw [hcrit, map_zero]
  have hE_diff (i) : MDiffAt (T% (E_lift i)) x := mdifferentiableAt_horizontalLift_one hp
    (((e.isLocalFrameOn_localFrame_baseSet J 1 b).contMDiffOn i).contMDiffAt
      (e.open_baseSet.mem_nhds hbase))
  have hterm_diff (i) : MDiffAt (T% (fun y ↦ (σ i ∘ p) y • E_lift i y)) x :=
    ((hσ_diff i).comp x hpd).smul_section (hE_diff i)
  have hsum_eq : (fun y ↦ hp.horizontalLift y (mgradient J f (p y))) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, (σ i ∘ p) y • E_lift i y := by
    filter_upwards [hpc.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with y hy
    rw [e.eq_sum_localFrameCoeff_smul (I := J) (b := b) (s := mgradient J f) hy, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  let hcd := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [hcd.congr_of_eventuallyEq (mdifferentiableAt_horizontalLift_one hp hG)
    (MDifferentiableAt.sum_section fun i _ ↦ hterm_diff i) Filter.univ_mem hsum_eq]
  have hcov_sum : ∀ s : Finset (Fin (Module.finrank ℝ F)),
      leviCivitaConnection I M (fun y ↦ ∑ i ∈ s, (σ i ∘ p) y • E_lift i y) x z =
        ∑ i ∈ s, leviCivitaConnection I M (fun y ↦ (σ i ∘ p) y • E_lift i y) x z := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change leviCivitaConnection I M (0 : Π y : M, TangentSpace I y) x z = 0
      rw [congrFun (CovariantDerivative.zero (leviCivitaConnection I M)) x]; rfl
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hadd := congrArg (fun L ↦ L z)
        (hcd.add (hterm_diff a) (MDifferentiableAt.sum_section (s := s) fun i _ ↦ hterm_diff i))
      change leviCivitaConnection I M
        ((fun y ↦ (σ a ∘ p) y • E_lift a y) + fun y ↦ ∑ i ∈ s, (σ i ∘ p) y • E_lift i y) x z = _
      simpa only [add_apply, ih] using hadd
  rw [hcov_sum Finset.univ]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have happ := congrArg (fun L ↦ L z) (hcd.leibniz (hE_diff i) ((hσ_diff i).comp x hpd))
  change leviCivitaConnection I M ((σ i ∘ p) • E_lift i) x z = 0
  rw [happ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hzp : mfderiv I J p x z = 0 := hz
  have hdz : mvfderiv I (σ i ∘ p) x z = 0 := by
    rw [mvfderiv_comp_apply x (hσ_diff i) hpd z, hzp, map_zero]
  change σ i (p x) • _ + mvfderiv I (σ i ∘ p) x z • _ = 0
  rw [hσ_zero i, hdz, zero_smul, zero_smul, zero_add]

/-- **Critical-point vertical degeneracy of the scalar Hessian.** -/
theorem hessian_comp_eq_zero_of_mem_ker {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (hcrit : mgradient J f (p x) = 0)
    {z : TangentSpace I x} (hz : z ∈ (mfderiv I J p x).ker) (w : TangentSpace I x) :
    hessian I (f ∘ p) x z w = 0 := by
  rw [← inner_mhessianOp, mhessianOp_comp_eq_zero_of_mem_ker hp hf hcrit hz, inner_zero_left]

/-- Symmetric form of critical-point vertical degeneracy: `hessian I (f ∘ p) x w z = 0`. -/
theorem hessian_comp_eq_zero_of_mem_ker_right {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (hcrit : mgradient J f (p x) = 0)
    (w : TangentSpace I x) {z : TangentSpace I x} (hz : z ∈ (mfderiv I J p x).ker) :
    hessian I (f ∘ p) x w z = 0 := by
  rw [hessian_symm x (hf.comp x ((hp.isSubmersion.contMDiff.of_le (by simp)) x)) w z]
  exact hessian_comp_eq_zero_of_mem_ker hp hf hcrit hz w

/-- Whenever `ker (dp_x)` is nontrivial, `mhessianOp I (f ∘ p) x` is singular at critical points. -/
theorem not_injective_mhessianOp_comp_of_exists_ne_zero_ker {p : M → N}
    (hp : IsRiemannianSubmersion I J p) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (hcrit : mgradient J f (p x) = 0)
    (hvert : ∃ z ∈ (mfderiv I J p x).ker, z ≠ 0) :
    ¬ Function.Injective (mhessianOp I (f ∘ p) x) := by
  rcases hvert with ⟨z, hz, hz0⟩
  exact fun hinj ↦ hz0 (hinj ((mhessianOp_comp_eq_zero_of_mem_ker hp hf hcrit hz).trans
    (map_zero _).symm))

end HessianSubmersion

private lemma mem_orthogonal_ker_of_eq {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {q x : M} (hqx : q = x) {u : TangentSpace I q} {v : TangentSpace J (p x)}
    (huv : cast (congrArg (TangentSpace I) hqx) u = hp.horizontalLift x v) :
    u ∈ (mfderiv I J p q).kerᗮ := by
  subst hqx; simp only [cast_eq] at huv; rw [huv]; exact hp.horizontalLift_mem_orthogonal_ker q v

private lemma totalSpace_mk_mfderiv_eq_of_eq {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {q x : M} (hqx : q = x) {u : TangentSpace I q} {v : TangentSpace J (p x)}
    (huv : cast (congrArg (TangentSpace I) hqx) u = hp.horizontalLift x v) :
    TotalSpace.mk' F (p q) (mfderiv I J p q u) = TotalSpace.mk' F (p x) v := by
  subst hqx; simp only [cast_eq] at huv; rw [huv, hp.mfderiv_horizontalLift]

section ExponentialSubmersion

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]

omit [J.Boundaryless] [T2Space N] in
private lemma isGeodesicCurveOnFrom_comp_maximalGeodesic_horizontalLift {p : M → N}
    (hp : IsRiemannianSubmersion I J p) (x : M) (v : TangentSpace J (p x)) :
    IsGeodesicCurveOnFrom J (p ∘ maximalGeodesic I M x (hp.horizontalLift x v))
      (geodesicInterval I M x (hp.horizontalLift x v)) (p x) v := by
  have hγ := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x (hp.horizontalLift x v)
  refine ⟨hp.isGeodesicCurveOn_comp_of_mem_orthogonal_ker hγ.isGeodesicCurveOn
    isPreconnected_geodesicInterval hγ.zero_mem
    (mem_orthogonal_ker_of_eq hp hγ.base_eq hγ.velocity_eq), hγ.zero_mem, ?_⟩
  rw [curveVelocityWithin_map (hp.isSubmersion.contMDiff.mdifferentiableAt (by simp))
    (isOpen_geodesicInterval.uniqueDiffOn 0 hγ.zero_mem)
    (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem)]
  exact totalSpace_mk_mfderiv_eq_of_eq hp hγ.base_eq hγ.velocity_eq

/-- The maximal geodesic interval of a horizontal lift `L_x v` lies in that of `v`, and the
projected maximal geodesic agrees with the base maximal geodesic there. -/
theorem map_maximalGeodesic_horizontalLift {p : M → N} (hp : IsRiemannianSubmersion I J p)
    (x : M) (v : TangentSpace J (p x)) {t : ℝ}
    (ht : t ∈ geodesicInterval I M x (hp.horizontalLift x v)) :
    t ∈ geodesicInterval J N (p x) v ∧
      p (maximalGeodesic I M x (hp.horizontalLift x v) t) = maximalGeodesic J N (p x) v t := by
  set s := geodesicInterval I M x (hp.horizontalLift x v)
  have hopen : IsOpen s := isOpen_geodesicInterval
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.mp hopen 0 zero_mem_geodesicInterval
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hopen t ht
  have hmid : ∀ c ε, 0 < ε → Metric.ball c ε ⊆ s → c - ε / 2 ∈ s ∧ c + ε / 2 ∈ s := fun c ε hε hb ↦
    ⟨hb (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith),
     hb (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)⟩
  set a := min (0 - ε₀ / 2) (t - ε₁ / 2); set b := max (0 + ε₀ / 2) (t + ε₁ / 2)
  have ha : a ∈ s := by
    dsimp only [a]; rcases min_cases (0 - ε₀ / 2) (t - ε₁ / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    exacts [(hmid 0 ε₀ hε₀ hb₀).1, (hmid t ε₁ hε₁ hb₁).1]
  have hb : b ∈ s := by
    dsimp only [b]; rcases max_cases (0 + ε₀ / 2) (t + ε₁ / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    exacts [(hmid 0 ε₀ hε₀ hb₀).2, (hmid t ε₁ hε₁ hb₁).2]
  have h0ab : (0 : ℝ) ∈ Ioo a b := ⟨(min_le_left _ _).trans_lt (by linarith),
    (by linarith : (0 : ℝ) < 0 + ε₀ / 2).trans_le (le_max_left _ _)⟩
  have htab : t ∈ Ioo a b := ⟨(min_le_right _ _).trans_lt (by linarith),
    (by linarith : t < t + ε₁ / 2).trans_le (le_max_right _ _)⟩
  have hgeo := (isGeodesicCurveOnFrom_comp_maximalGeodesic_horizontalLift hp x v).mono
    (uniqueDiffOn_Ioo a b) (Ioo_subset_Icc_self.trans (ordConnected_geodesicInterval.out ha hb))
    h0ab
  exact ⟨hgeo.subset_geodesicInterval htab, (hgeo.eqOn_maximalGeodesic htab).symm⟩

/-- If `L_x v ∈ expDomain I M x`, then `v ∈ expDomain J N (p x)`. -/
theorem mem_expDomain_of_horizontalLift_mem_expDomain {p : M → N}
    (hp : IsRiemannianSubmersion I J p) (x : M) (v : TangentSpace J (p x))
    (hv : hp.horizontalLift x v ∈ expDomain I M x) : v ∈ expDomain J N (p x) :=
  mem_expDomain_iff.mpr (map_maximalGeodesic_horizontalLift hp x v (mem_expDomain_iff.mp hv)).1

/-- **Quotient exponential compatibility.** For `v ∈ T_{p x} N` with `L_x v ∈ expDomain I M x`,
`p (exp_x^M (L_x v)) = exp_{p x}^N (v)`. -/
theorem map_riemannianExp_horizontalLift {p : M → N} (hp : IsRiemannianSubmersion I J p)
    (x : M) (v : TangentSpace J (p x)) (hv : hp.horizontalLift x v ∈ expDomain I M x) :
    p (riemannianExp I M x (hp.horizontalLift x v)) = riemannianExp J N (p x) v := by
  rw [riemannianExp_def, riemannianExp_def]
  exact (map_maximalGeodesic_horizontalLift hp x v (mem_expDomain_iff.mp hv)).2

end ExponentialSubmersion
end SubmersionOptimization

/-! ### 4. Abstract Spectral-Truncated Newton Step (mRNM) and Linear Algebra -/

section LinearNewtonBasic

/-- A vector `v` solves the **linear Newton equation** `H v = -g`. -/
def IsLinearNewtonStep {V : Type*} [Neg V] (H : V → V) (g v : V) : Prop := H v = -g

@[simp]
theorem isLinearNewtonStep_iff {V : Type*} [Neg V] {H : V → V} {g v : V} :
    IsLinearNewtonStep H g v ↔ H v = -g := Iff.rfl

theorem IsLinearNewtonStep.unique_of_injective {V : Type*} [Neg V] {H : V → V} {g v₁ v₂ : V}
    (hinj : Function.Injective H) (h₁ : IsLinearNewtonStep H g v₁)
    (h₂ : IsLinearNewtonStep H g v₂) : v₁ = v₂ := hinj (h₁.trans h₂.symm)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A vector `v` solves the **augmented extrinsic Newton system** `(H v = -g, h v = 0)`. -/
def IsAugmentedNewtonSolution (H : V →ₗ[ℝ] V) (h : V →ₗ[ℝ] W) (g v : V) : Prop :=
  H v = -g ∧ h v = 0

@[simp]
theorem isAugmentedNewtonSolution_iff {H : V →ₗ[ℝ] V} {h : V →ₗ[ℝ] W} {g v : V} :
    IsAugmentedNewtonSolution H h g v ↔ H v = -g ∧ h v = 0 := Iff.rfl

/-- Uniqueness of the augmented Newton solution whenever `H` is injective on `ker h`. -/
theorem IsAugmentedNewtonSolution.unique_of_injOn_ker {H : V →ₗ[ℝ] V} {h : V →ₗ[ℝ] W} {g v₁ v₂ : V}
    (hinj : ∀ u ∈ LinearMap.ker h, H u = 0 → u = 0)
    (h₁ : IsAugmentedNewtonSolution H h g v₁) (h₂ : IsAugmentedNewtonSolution H h g v₂) :
    v₁ = v₂ :=
  sub_eq_zero.mp (hinj (v₁ - v₂)
    (by rw [LinearMap.mem_ker, map_sub, h₁.2, h₂.2, sub_self])
    (by rw [map_sub, h₁.1, h₂.1, sub_self]))

end LinearNewtonBasic

section InnerProductNewton

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section OpMatrix
variable {ι : Type*}

/-- The **intrinsic operator matrix** `(opMatrix b T) i j = ⟪b i, T (b j)⟫_ℝ`. -/
def opMatrix (b : ι → V) (T : V → V) : Matrix ι ι ℝ := fun i j ↦ ⟪b i, T (b j)⟫_ℝ

@[simp]
theorem opMatrix_apply (b : ι → V) (T : V → V) (i j : ι) :
    opMatrix b T i j = ⟪b i, T (b j)⟫_ℝ := by rw [opMatrix]

theorem opMatrix_def (b : ι → V) (T : V → V) :
    opMatrix b T = fun i j ↦ ⟪b i, T (b j)⟫_ℝ := by ext i j; exact opMatrix_apply b T i j

/-- The intrinsic operator matrix of a symmetric linear operator is symmetric. -/
theorem isSymm_opMatrix_of_isSymmetric (b : ι → V) {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) :
    (opMatrix b T).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, opMatrix_apply]
  rw [real_inner_comm (T (b i)) (b j), hT (b i) (b j)]

end OpMatrix

section FiniteFamily
variable {ι : Type*} [Fintype ι]

/-- For an orthonormal basis `b`, `T v = -g` iff `(opMatrix b T) *ᵥ (b.repr v) = -(b.repr g)`. -/
theorem isLinearNewtonStep_iff_mulVec_opMatrix (b : OrthonormalBasis ι ℝ V) (T : V →ₗ[ℝ] V)
    (g v : V) : IsLinearNewtonStep T g v ↔ (opMatrix b T).mulVec (b.repr v) = -(b.repr g) := by
  have hmul : (opMatrix b T).mulVec (b.repr v) = b.repr (T v) := by
    ext i; simp only [Matrix.mulVec, dotProduct, opMatrix_apply, b.repr_apply_apply]
    conv_rhs => rw [← b.sum_repr' v, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, mul_comm]
  rw [isLinearNewtonStep_iff, hmul]
  exact ⟨fun h ↦ by ext i; rw [h, map_neg, Pi.neg_apply, PiLp.neg_apply],
    fun h ↦ b.repr.injective (by ext i; simpa [map_neg] using congrFun h i)⟩

/-- Coordinate form of intrinsic basis equivalence:
`(opMatrix b T) *ᵥ x = fun i ↦ -⟪b i, g⟫_ℝ` iff `∑ j, x j • b j` solves `T v = -g`. -/
theorem mulVec_opMatrix_iff_isLinearNewtonStep (b : OrthonormalBasis ι ℝ V) (T : V →ₗ[ℝ] V)
    (g : V) (x : ι → ℝ) :
    (opMatrix b T).mulVec x = (fun i ↦ -⟪b i, g⟫_ℝ) ↔ IsLinearNewtonStep T g (∑ j, x j • b j) := by
  rw [isLinearNewtonStep_iff_mulVec_opMatrix b T g (∑ j, x j • b j)]
  have hrepr : (b.repr (∑ j, x j • b j) : ι → ℝ) = x := by
    ext j; rw [b.repr_apply_apply, inner_sum, Finset.sum_eq_single j]
    · simp [real_inner_smul_right, b.orthonormal.1 j]
    · intro k _ hkj; simp [real_inner_smul_right, b.orthonormal.2 hkj.symm]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  rw [hrepr]; constructor <;> intro h <;> ext i <;>
    simpa only [Pi.neg_apply, b.repr_apply_apply] using congrFun h i

/-- The **spectral-truncated Newton step** (mRNM) for a family `u : ι → V`, eigenvalues `eig`,
gradient `g`, and cutoff `δ ≥ 0`: inverts only modes with `δ < eig j`. -/
def truncatedNewtonStep (u : ι → V) (eig : ι → ℝ) (g : V) (δ : ℝ) : V :=
  -∑ j : ι, if δ < eig j then (⟪u j, g⟫_ℝ / eig j) • u j else 0

theorem truncatedNewtonStep_def (u : ι → V) (eig : ι → ℝ) (g : V) (δ : ℝ) :
    truncatedNewtonStep u eig g δ =
      -∑ j : ι, if δ < eig j then (⟪u j, g⟫_ℝ / eig j) • u j else 0 := by rw [truncatedNewtonStep]

@[simp]
theorem truncatedNewtonStep_zero_grad (u : ι → V) (eig : ι → ℝ) (δ : ℝ) :
    truncatedNewtonStep u eig (0 : V) δ = 0 := by simp [truncatedNewtonStep]

theorem inner_truncatedNewtonStep (u : ι → V) (eig : ι → ℝ) (g : V) (δ : ℝ) :
    ⟪g, truncatedNewtonStep u eig g δ⟫_ℝ =
      -∑ j : ι, if δ < eig j then ⟪u j, g⟫_ℝ ^ 2 / eig j else 0 := by
  simp only [truncatedNewtonStep, inner_neg_right, inner_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  exacts [by rw [real_inner_smul_right, real_inner_comm g (u j)]; ring, inner_zero_right _]

/-- Non-ascent of `truncatedNewtonStep` for every nonnegative cutoff `0 ≤ δ`. -/
theorem inner_truncatedNewtonStep_le_zero (u : ι → V) (eig : ι → ℝ) (g : V) {δ : ℝ} (hδ : 0 ≤ δ) :
    ⟪g, truncatedNewtonStep u eig g δ⟫_ℝ ≤ 0 := by
  rw [inner_truncatedNewtonStep]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ by
    split_ifs with h; exacts [div_nonneg (sq_nonneg _) (hδ.trans h.le), le_rfl])

/-- Strict descent of `truncatedNewtonStep` when an active mode has nonzero gradient projection. -/
theorem inner_truncatedNewtonStep_lt_zero (u : ι → V) (eig : ι → ℝ) (g : V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hact : ∃ j : ι, δ < eig j ∧ ⟪u j, g⟫_ℝ ≠ 0) : ⟪g, truncatedNewtonStep u eig g δ⟫_ℝ < 0 := by
  rw [inner_truncatedNewtonStep, neg_lt_zero]; rcases hact with ⟨j₀, hj₀, hgj₀⟩
  refine Finset.sum_pos' (fun j _ ↦ by
    split_ifs with h; exacts [div_nonneg (sq_nonneg _) (hδ.trans h.le), le_rfl])
    ⟨j₀, Finset.mem_univ j₀, by simp [hj₀, div_pos (sq_pos_of_ne_zero hgj₀) (hδ.trans_lt hj₀)]⟩

/-- Squared norm of `truncatedNewtonStep` for an orthonormal family `u`. -/
theorem norm_sq_truncatedNewtonStep {u : ι → V} (hu : Orthonormal ℝ u) (eig : ι → ℝ) (g : V)
    (δ : ℝ) : ‖truncatedNewtonStep u eig g δ‖ ^ 2 =
      ∑ j : ι, if δ < eig j then (⟪u j, g⟫_ℝ / eig j) ^ 2 else 0 := by
  classical
  let c : ι → ℝ := fun j ↦ if δ < eig j then ⟪u j, g⟫_ℝ / eig j else 0
  have hsum : truncatedNewtonStep u eig g δ = -∑ j : ι, c j • u j := by
    rw [truncatedNewtonStep_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [c]; split_ifs <;> simp
  rw [hsum, norm_neg, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu.1 j]
    dsimp only [c]; split_ifs <;> ring
  · intro k _ hkj; simp [real_inner_smul_left, real_inner_smul_right, hu.2 hkj.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- **Active-set monotonicity in `δ` (squared step norm).** -/
theorem norm_sq_truncatedNewtonStep_antitone {u : ι → V} (hu : Orthonormal ℝ u) (eig : ι → ℝ)
    (g : V) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    ‖truncatedNewtonStep u eig g δ₂‖ ^ 2 ≤ ‖truncatedNewtonStep u eig g δ₁‖ ^ 2 := by
  rw [norm_sq_truncatedNewtonStep hu, norm_sq_truncatedNewtonStep hu]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h2 h1 h1; exacts [le_rfl, absurd (hδ.trans_lt h2) h1, sq_nonneg _, le_rfl]

/-- **Active-set monotonicity in `δ` (directional derivative).** -/
theorem inner_truncatedNewtonStep_monotone (u : ι → V) (eig : ι → ℝ) (g : V) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    ⟪g, truncatedNewtonStep u eig g δ₁⟫_ℝ ≤ ⟪g, truncatedNewtonStep u eig g δ₂⟫_ℝ := by
  rw [inner_truncatedNewtonStep, inner_truncatedNewtonStep]
  refine neg_le_neg (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs with h2 h1 h1
  exacts [le_rfl, absurd (hδ.trans_lt h2) h1, div_nonneg (sq_nonneg _) (hδ₁.trans h1.le), le_rfl]

/-- **Exact Newton step recovery.** When `u` is an orthonormal eigenbasis of `H` with `δ < eig j`
for all `j` (`0 ≤ δ`), `truncatedNewtonStep u eig g δ` solves `H v = -g`. -/
theorem isLinearNewtonStep_truncatedNewtonStep (u : OrthonormalBasis ι ℝ V) {H : V →ₗ[ℝ] V}
    {eig : ι → ℝ} (heig : ∀ j, H (u j) = eig j • u j) (g : V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hall : ∀ j, δ < eig j) : IsLinearNewtonStep H g (truncatedNewtonStep u eig g δ) := by
  rw [isLinearNewtonStep_iff, truncatedNewtonStep, map_neg, map_sum]; congr 1
  conv_rhs => rw [← u.sum_repr' g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hall j, map_smul, heig j, smul_smul, div_mul_cancel₀ _ (hδ.trans_lt (hall j)).ne']

/-- **Vertical-kernel cancellation and augmented Newton recovery.** Given an orthonormal eigenbasis
`u` of `H` adapted to `K` (`eig j ≤ δ`) and `Kᗮ` (`δ < eig j`) with `0 ≤ δ`, for `g ∈ Kᗮ` the
truncated step lies in `Kᗮ` and solves `(H v = -g, P_K v = 0)`. -/
theorem isAugmentedNewtonSolution_truncatedNewtonStep_of_ker
    (u : OrthonormalBasis ι ℝ V) {H : V →ₗ[ℝ] V} {eig : ι → ℝ}
    (heig : ∀ j, H (u j) = eig j • u j) (K : Submodule ℝ V) [K.HasOrthogonalProjection]
    {g : V} (hg : g ∈ Kᗮ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsplit : ∀ j, (u j ∈ K ∧ eig j ≤ δ) ∨ (u j ∈ Kᗮ ∧ δ < eig j)) :
    IsAugmentedNewtonSolution H K.starProjection.toLinearMap g
      (truncatedNewtonStep u eig g δ) := by
  have hmem : truncatedNewtonStep u eig g δ ∈ Kᗮ := by
    rw [truncatedNewtonStep]; refine Submodule.neg_mem Kᗮ (Submodule.sum_mem Kᗮ fun j _ ↦ ?_)
    rcases hsplit j with ⟨_, hle⟩ | ⟨hhor, hgt⟩
    · simp [not_lt.mpr hle]
    · simp [hgt, Submodule.smul_mem Kᗮ _ hhor]
  refine ⟨?_, (Submodule.starProjection_apply_eq_zero_iff K).mpr hmem⟩
  rw [truncatedNewtonStep, map_neg, map_sum]; congr 1; conv_rhs => rw [← u.sum_repr' g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hsplit j with ⟨hvert, hle⟩ | ⟨_, hgt⟩
  · simp [not_lt.mpr hle, Submodule.inner_right_of_mem_orthogonal hvert hg]
  · simp [hgt, map_smul, heig j, smul_smul, div_mul_cancel₀ _ (hδ.trans_lt hgt).ne']

end FiniteFamily

/-- An **orthogonal splitting** of `V` into mutually orthogonal complementary subspaces. -/
def IsOrthogonalSplitting (Hspace Vspace : Submodule ℝ V) : Prop :=
  (∀ h ∈ Hspace, ∀ v ∈ Vspace, ⟪h, v⟫_ℝ = 0) ∧ Hspace ⊔ Vspace = ⊤

theorem isOrthogonalSplitting_iff {Hspace Vspace : Submodule ℝ V} :
    IsOrthogonalSplitting Hspace Vspace ↔
      (∀ h ∈ Hspace, ∀ v ∈ Vspace, ⟪h, v⟫_ℝ = 0) ∧ Hspace ⊔ Vspace = ⊤ := Iff.rfl

/-- An orthogonal splitting is a direct-sum complement (`IsCompl Hspace Vspace`). -/
theorem IsOrthogonalSplitting.isCompl {Hspace Vspace : Submodule ℝ V}
    (hs : IsOrthogonalSplitting Hspace Vspace) : IsCompl Hspace Vspace :=
  ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, hxV⟩ ↦
    (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (hs.1 x hxH x hxV))),
   codisjoint_iff.mpr hs.2⟩

/-- On a finite-dimensional real inner-product space, `Kᗮ` and `K` form an orthogonal splitting. -/
theorem isOrthogonalSplitting_orthogonal_left [FiniteDimensional ℝ V] (K : Submodule ℝ V) :
    IsOrthogonalSplitting Kᗮ K :=
  ⟨fun h hh v hv ↦ (real_inner_comm v h).trans (Submodule.inner_right_of_mem_orthogonal hv hh),
    by rw [sup_comm]; exact K.sup_orthogonal_of_hasOrthogonalProjection⟩

section ProjQuotient
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

/-- The **projected quotient Hessian** `L* ∘ H ∘ L` for a linear isometry `L : B →ₗᵢ[ℝ] V`. -/
def projQuotientHess (L : B →ₗᵢ[ℝ] V) (H : V →ₗ[ℝ] V) : B →ₗ[ℝ] B :=
  L.toContinuousLinearMap.adjoint.toLinearMap ∘ₗ H ∘ₗ L.toLinearMap

theorem projQuotientHess_def (L : B →ₗᵢ[ℝ] V) (H : V →ₗ[ℝ] V) :
    projQuotientHess L H = L.toContinuousLinearMap.adjoint.toLinearMap ∘ₗ H ∘ₗ L.toLinearMap := by
  rw [projQuotientHess]

@[simp]
theorem inner_projQuotientHess (L : B →ₗᵢ[ℝ] V) (H : V →ₗ[ℝ] V) (v w : B) :
    ⟪projQuotientHess L H v, w⟫_ℝ = ⟪H (L v), L w⟫_ℝ := by
  rw [projQuotientHess_def]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

/-- If `H` preserves `range L`, then `L` intertwines `projQuotientHess L H` and `H`. -/
theorem map_projQuotientHess_of_invariant (L : B →ₗᵢ[ℝ] V) {H : V →ₗ[ℝ] V}
    (hinv : ∀ u : B, H (L u) ∈ L.toLinearMap.range) (u : B) :
    L (projQuotientHess L H u) = H (L u) := by
  rcases hinv u with ⟨w, hw⟩; change L w = H (L u) at hw
  have : projQuotientHess L H u = w :=
    ext_inner_right ℝ fun z ↦ by rw [inner_projQuotientHess, ← hw, L.inner_map_map]
  rw [this, hw]

/-- **Spectral invariance under horizontal preservation.** When `H` preserves `range L`, `u` is an
eigenvector of `projQuotientHess L H` iff `L u` is an eigenvector of `H` (same eigenvalue). -/
theorem projQuotientHess_eigenvector_iff (L : B →ₗᵢ[ℝ] V) {H : V →ₗ[ℝ] V}
    (hinv : ∀ u : B, H (L u) ∈ L.toLinearMap.range) (u : B) (lam : ℝ) :
    projQuotientHess L H u = lam • u ↔ H (L u) = lam • L u :=
  ⟨fun h ↦ by rw [← map_projQuotientHess_of_invariant L hinv u, h, map_smul],
   fun h ↦ L.injective (by rw [map_projQuotientHess_of_invariant L hinv u, h, map_smul])⟩

end ProjQuotient
end InnerProductNewton

section SubmersionSpectralBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- Under a Riemannian submersion `p : M → N`, `projQuotientHess` of `mhessianOp I (f ∘ p) x` along
`hp.horizontalLift x` equals `mhessianOp J f (p x)`. -/
theorem projQuotientHess_submersion {p : M → N} (hp : IsRiemannianSubmersion I J p)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) :
    projQuotientHess (hp.horizontalLift x) (mhessianOp I (f ∘ p) x).toLinearMap =
      (mhessianOp J f (p x)).toLinearMap := by
  ext v; refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_projQuotientHess, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    inner_mhessianOp, inner_mhessianOp, hessian_comp_horizontalLift hp hf v w]

/-- **Critical-point eigenvector lifting under a Riemannian submersion.** At `grad f (p x) = 0`,
base eigenvectors of `mhessianOp J f (p x)` lift via `hp.horizontalLift x` to total-space
eigenvectors of `mhessianOp I (f ∘ p) x` with the same eigenvalue. -/
theorem mhessianOp_comp_horizontalLift_eigenvector_iff {p : M → N}
    (hp : IsRiemannianSubmersion I J p) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt J 𝓘(ℝ) 2 f (p x)) (hcrit : mgradient J f (p x) = 0)
    (u : TangentSpace J (p x)) (lam : ℝ) :
    mhessianOp J f (p x) u = lam • u ↔
      mhessianOp I (f ∘ p) x (hp.horizontalLift x u) = lam • hp.horizontalLift x u := by
  have hinv : ∀ w : TangentSpace J (p x),
      (mhessianOp I (f ∘ p) x).toLinearMap (hp.horizontalLift x w) ∈
        (hp.horizontalLift x).toLinearMap.range := by
    intro w; rw [hp.range_horizontalLift x]; intro z hz
    rw [real_inner_comm, ContinuousLinearMap.coe_coe, inner_mhessianOp]
    exact hessian_comp_eq_zero_of_mem_ker_right hp hf hcrit (hp.horizontalLift x w) hz
  have h := projQuotientHess_eigenvector_iff (hp.horizontalLift x) hinv u lam
  rw [projQuotientHess_submersion hp hf] at h; exact h

end SubmersionSpectralBridge

/-! ### 5. Explicit `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses
open scoped TauCeti
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "I22" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
private lemma single_zero_ne_zero : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ (0 : E2) := by
  intro h; have h0 := congrArg (fun v : E2 ↦ v 0) h; simp at h0

/-- Non-vacuity and non-tautology witness for `IsManifoldNewtonStep` on `E2`. -/
theorem exists_isManifoldNewtonStep_and_not :
    ∃ (f : E2 → ℝ) (x : E2) (v₁ v₂ : TangentSpace I2 x),
      IsManifoldNewtonStep I2 f x v₁ ∧ ¬ IsManifoldNewtonStep I2 f x v₂ := by
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2, x₀,
    (NormedSpace.fromTangentSpace x₀).symm (-x₀), 0, ?_, ?_⟩
  · rw [isManifoldNewtonStep_iff, mhessianOp_half_norm_sq_model_space,
      mgradient_half_norm_sq_model_space]; rfl
  · rw [isManifoldNewtonStep_iff, mhessianOp_half_norm_sq_model_space,
      mgradient_half_norm_sq_model_space]
    exact fun h ↦ single_zero_ne_zero
      (neg_eq_zero.mp (congrArg (NormedSpace.fromTangentSpace x₀) h).symm)

/-- Non-vacuity and non-tautology witness for `IsRiemannianNewtonSeq` on `E2`. -/
theorem exists_isRiemannianNewtonSeq_and_not :
    ∃ (f : E2 → ℝ) (x₁ x₂ : ℕ → E2)
      (v₁ : (n : ℕ) → TangentSpace I2 (x₁ n)) (v₂ : (n : ℕ) → TangentSpace I2 (x₂ n)),
      IsRiemannianNewtonSeq I2 f x₁ v₁ ∧ ¬ IsRiemannianNewtonSeq I2 f x₂ v₂ := by
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let x₁ : ℕ → E2 := fun n ↦ if n = 0 then x₀ else 0
  let v₁ : (n : ℕ) → TangentSpace I2 (x₁ n) :=
    fun n ↦ if n = 0 then (NormedSpace.fromTangentSpace (x₁ n)).symm (-x₀) else 0
  refine ⟨fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2, x₁, fun _ ↦ x₀, v₁, fun _ ↦ 0, fun n ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨?_, by simp [expDomain_model_space], ?_⟩
    · rw [isManifoldNewtonStep_iff, mhessianOp_half_norm_sq_model_space,
        mgradient_half_norm_sq_model_space]
      cases n <;> [rfl; (simp only [x₁, v₁, Nat.succ_ne_zero, ↓reduceIte]; exact neg_zero.symm)]
    · rw [riemannianExp_model_space]
      cases n <;> [exact (add_neg_cancel x₀).symm; exact (add_zero (0 : E2)).symm]
  · have h0 := (h 0).1
    rw [isManifoldNewtonStep_iff, mhessianOp_half_norm_sq_model_space,
      mgradient_half_norm_sq_model_space] at h0
    exact single_zero_ne_zero (neg_eq_zero.mp (congrArg (NormedSpace.fromTangentSpace x₀) h0).symm)

/-- Explicit `[Nontrivial]` submersion witness on `Prod.fst : E2 × E2 → E2`: at `(0, 0)`, the
lifted Hessian vanishes on a nonzero vertical vector while taking value `1` horizontally. -/
theorem exists_submersion_critical_vertical_degeneracy :
    ∃ (p₀ : E2 × E2) (z₀ h₀ : TangentSpace I22 p₀),
      z₀ ≠ 0 ∧ z₀ ∈ (mfderiv I22 I2 (@Prod.fst E2 E2) p₀).ker ∧
      mhessianOp I22 ((fun y : E2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ Prod.fst) p₀ z₀ = 0 ∧
      ¬ Function.Injective
        (mhessianOp I22 ((fun y : E2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ Prod.fst) p₀) ∧
      hessian I22 ((fun y : E2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ Prod.fst) p₀ h₀ h₀ = 1 := by
  let p₀ : E2 × E2 := (0, 0); let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let e₀' : TangentSpace I2 p₀.1 := (NormedSpace.fromTangentSpace p₀.1).symm e₀
  let hp := isRiemannianSubmersion_fst (I := I2) (J := I2) (M := E2) (N := E2)
  let z₀ := (tangentSpaceProdEquiv (I := I2) (J := I2) p₀).symm
    ((0 : TangentSpace I2 p₀.1), (NormedSpace.fromTangentSpace p₀.2).symm e₀)
  have hcrit := mgradient_half_norm_sq_model_space (0 : E2)
  have hz_ne : z₀ ≠ 0 := fun h ↦ single_zero_ne_zero (by
    have h2 := congrArg (fun u ↦
      NormedSpace.fromTangentSpace p₀.2 (tangentSpaceProdEquiv (I := I2) (J := I2) p₀ u).2) h
    simpa only [z₀, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero] using h2)
  have hz_ker : z₀ ∈ (mfderiv I22 I2 (@Prod.fst E2 E2) p₀).ker := by
    rw [LinearMap.mem_ker, mfderiv_fst]; simp only [z₀, tangentSpaceProdEquiv_symm_apply]; rfl
  have hf_at : ContMDiffAt I2 𝓘(ℝ) 2 (fun y : E2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (Prod.fst p₀) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))) _
  refine ⟨p₀, z₀, hp.horizontalLift p₀ e₀', hz_ne, hz_ker,
    mhessianOp_comp_eq_zero_of_mem_ker hp hf_at hcrit hz_ker,
    not_injective_mhessianOp_comp_of_exists_ne_zero_ker hp hf_at hcrit ⟨z₀, hz_ker, hz_ne⟩, ?_⟩
  rw [hessian_comp_horizontalLift hp hf_at e₀' e₀', ← inner_mhessianOp,
    mhessianOp_half_norm_sq_model_space]; change ⟪e₀, e₀⟫_ℝ = 1; simp [e₀]

/-- Positive and negative `[Nontrivial]` witnesses for `IsLinearNewtonStep` on `E2`. -/
theorem exists_isLinearNewtonStep_and_not :
    ∃ (H : E2 →ₗ[ℝ] E2) (g v₁ v₂ : E2),
      IsLinearNewtonStep H g v₁ ∧ ¬ IsLinearNewtonStep H g v₂ := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨LinearMap.id, e₀, -e₀, 0, by simp, fun hs ↦
    single_zero_ne_zero (neg_eq_zero.mp (by simpa using hs : (0 : E2) = -e₀).symm)⟩

/-- Positive and negative witnesses for `IsAugmentedNewtonSolution` on `E2`. -/
theorem exists_isAugmentedNewtonSolution_and_not :
    ∃ (H : E2 →ₗ[ℝ] E2) (h : E2 →ₗ[ℝ] ℝ) (g v₁ v₂ : E2),
      IsAugmentedNewtonSolution H h g v₁ ∧ ¬ IsAugmentedNewtonSolution H h g v₂ := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let h : E2 →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2) ∘ₗ (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
  refine ⟨LinearMap.id, h, e₀, -e₀, 0, ⟨by simp, by simp [h, e₀]⟩, fun hs ↦
    single_zero_ne_zero (neg_eq_zero.mp (by simpa using hs.1 : (0 : E2) = -e₀).symm)⟩

/-- Positive (active mode) and negative (full truncation) witnesses for `truncatedNewtonStep`. -/
theorem exists_truncatedNewtonStep_active_and_zero :
    ∃ (u : Fin 2 → E2) (eig : Fin 2 → ℝ) (g : E2) (δ₁ δ₂ : ℝ),
      0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ truncatedNewtonStep u eig g δ₁ ≠ 0 ∧
      truncatedNewtonStep u eig g δ₂ = 0 := by
  let u : Fin 2 → E2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let eig : Fin 2 → ℝ := ![2, 0]; let g : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨u, eig, g, 1 / 2, 3, by norm_num, by norm_num, ?_, ?_⟩
  · have hu0 : u 0 = g := by ext i; fin_cases i <;> simp [u, g]
    have hstep : truncatedNewtonStep u eig g (1 / 2) = -(1 / 2 : ℝ) • g := by
      rw [truncatedNewtonStep_def, Fin.sum_univ_two]; simp [eig, hu0, g, neg_smul]; norm_num
    rw [hstep]; exact smul_ne_zero (by norm_num) single_zero_ne_zero
  · rw [truncatedNewtonStep_def, Fin.sum_univ_two]; simp [eig]; norm_num

/-- Positive and negative `[Nontrivial]` witnesses for `IsOrthogonalSplitting` on `E2`. -/
theorem exists_isOrthogonalSplitting_and_not :
    ∃ H₁ V₁ H₂ V₂ : Submodule ℝ E2,
      IsOrthogonalSplitting H₁ V₁ ∧ ¬ IsOrthogonalSplitting H₂ V₂ := by
  refine ⟨(⊥ : Submodule ℝ E2)ᗮ, ⊥, ⊤, ⊤, isOrthogonalSplitting_orthogonal_left ⊥, fun h ↦ ?_⟩
  exact single_zero_ne_zero (inner_self_eq_zero.mp (h.1 _ Submodule.mem_top _ Submodule.mem_top))
end Witnesses
end PaperLib.Optimization.RiemannianNewton
