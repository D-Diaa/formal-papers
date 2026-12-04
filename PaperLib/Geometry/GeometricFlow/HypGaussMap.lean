module

public import PaperLib.Geometry.GeometricFlow.HypChartArea
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
public import TauCeti.Analysis.InnerProductSpace.NormDet

import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost
import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lorentzian Gauss-Map Jacobian, Hyperbolic Polar Duality, and Radial Evolution

Differential-geometric infrastructure (under standard Lean axioms) for the Lorentzian Gauss map,
polar dual spacelike graphs in de Sitter space $\mathbb{S}_+^{n, 1}$, and radial evolution:
rank-one determinant identity, exact Lorentz-to-sphere Gauss-map Jacobian and shifted Gram ratio,
geodesic convexity of hyperbolic polar duals, Gauss-map injectivity on strictly convex hyperbolic
domains, supporting-hyperplane normal identification, spherical normal inverse-function theorem,
and the radial evolution identity.

## Main results

* `PaperLib.SpaceForm.normDet_sq_add_rankOne`,
  `PaperLib.SpaceForm.normDet_sphereMap_lorentz`,
  `PaperLib.SpaceForm.normDet_sphereMap_lorentz_div_gram`.
* `PaperLib.SpaceForm.isHyperbolicConvex_deSitterHypDual`,
  `PaperLib.SpaceForm.injOn_hypUnitNormal_of_strictConvex`,
  `PaperLib.SpaceForm.hypUnitNormal_eq_deSitterCoordPt_of_dual`.
* `PaperLib.SpaceForm.exists_localInverse_sphereMap`,
  `PaperLib.SpaceForm.derivWithin_rho_eq_tilt_mul_lorentzForm`.

## References

* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 10.
* Y. Hu and H. Li, *Geometric inequalities for static convex domains in hyperbolic space*,
  Trans. Amer. Math. Soc. **375** (2022), no. 8, 5587–5615.
-/

public section
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

private lemma lorentzForm_self_neg_one {n : ℕ} {x : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n)) : TauCeti.lorentzForm x x = -1 := by
  have hm := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at hm
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith


private lemma lorentzForm_lin_comb_sq {n : ℕ} {a b : ℝ} {x y : DeSitterAmbient n}
    (hxx : TauCeti.lorentzForm x x = -1) (hyy : TauCeti.lorentzForm y y = 1)
    (hxy : TauCeti.lorentzForm x y = 0) :
    TauCeti.lorentzForm (a • x + b • y) (a • x + b • y) = b ^ 2 - a ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxx, hyy, hxy,
    TauCeti.lorentzForm_comm y x]; ring

private lemma mem_hyperboloid_cosh_sinh_aux {n : ℕ} {x ν : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm ν ν = 1) (hxν : TauCeti.lorentzForm x ν = 0) (s : ℝ) :
    Real.cosh s • x + Real.sinh s • ν ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
  have hx' := TauCeti.mem_hyperboloid.mp hx
  have hv_lor : TauCeti.lorentzForm (Real.cosh s • x + Real.sinh s • ν)
      (Real.cosh s • x + Real.sinh s • ν) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hx) hν hxν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have hν_lt : |ν.1| < x.1 := by_contra fun hge ↦ by
    push Not at hge
    have horth : x.1 * ν.1 = ⟪x.2, ν.2⟫ := by rw [TauCeti.lorentzForm_apply] at hxν; linarith
    have hν_sq : ν.1 ^ 2 + 1 = ‖ν.2‖ ^ 2 := by
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hν; linarith
    have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
      have hm := hx'.2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
    have hsq_le : x.1 ^ 2 * ν.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖ν.2‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (horth ▸ abs_real_inner_le_norm x.2 ν.2) 2
      rwa [sq_abs, mul_pow, mul_pow] at this
    rw [← hx_sq, ← hν_sq] at hsq_le
    have hge2 : x.1 ^ 2 ≤ ν.1 ^ 2 := by
      have := pow_le_pow_left₀ hx'.1.le hge 2; rwa [sq_abs] at this
    nlinarith
  have hlt := neg_lt_of_abs_lt (show |Real.sinh s * ν.1| < Real.cosh s * x.1 by
    rw [abs_mul]; exact mul_lt_mul'' (by
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s, sq_abs (Real.sinh s)])
      hν_lt (abs_nonneg _) (abs_nonneg _))
  exact TauCeti.mem_hyperboloid.mpr ⟨by change 0 < Real.cosh s * x.1 + Real.sinh s * ν.1; linarith,
    by rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv_lor
       rw [TauCeti.minkowskiNormSq_def]; linarith⟩

private lemma hasFDerivAt_lorentzForm_pair {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u v : V → DeSitterAmbient n} {du dv : V →L[ℝ] DeSitterAmbient n} {y : V}
    (hu : HasFDerivAt u du y) (hv : HasFDerivAt v dv y) :
    HasFDerivAt (fun z ↦ TauCeti.lorentzForm (u z) (v z))
      ((TauCeti.lorentzForm (u y)).comp dv + (TauCeti.lorentzForm (v y)).comp du) y := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  refine (((hu2.inner ℝ hv2).sub (hu1.mul hv1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      simp [TauCeti.lorentzForm_apply])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply, smul_eq_mul, TauCeti.lorentzForm_apply, Function.comp_apply,
    real_inner_comm (v y).2]; ring

private lemma lorentzForm_fderiv_self_zero {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hy : y ∈ Metric.ball 0 r)
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) {c : ℝ}
    (hconst : ∀ z ∈ Metric.ball 0 r, TauCeti.lorentzForm (φ z) (φ z) = c)
    (v : EuclideanSpace ℝ (Fin n)) : TauCeti.lorentzForm (φ y) (fderiv ℝ φ y v) = 0 := by
  have hhd := ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) =ᶠ[𝓝 y] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hconst
  have h0 : fderiv ℝ (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) y = 0 := by rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
    ((hasFDerivAt_lorentzForm_pair hhd hhd).fderiv.symm.trans h0)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv; linarith


private lemma lorentzWeingarten_pos_and_det {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K p i) :
    (∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪lorentzWeingarten φ (ν 0) v, v⟫) ∧
      LinearMap.det (lorentzWeingarten φ (ν 0)) = ∏ i : Fin n, hypPrincipalCurvatures K p i := by
  have hc_copy := hc; rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, _, _, _, _⟩
  have hSymm := isSymmetric_lorentzWeingarten
    ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)) (ν 0)
  let b := hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hb_eig : ∀ i : Fin n, lorentzWeingarten φ (ν 0) (b i) =
      hypPrincipalCurvatures K p i • b i := fun i ↦ by
    change lorentzWeingarten φ (ν 0) (hSymm.eigenvectorBasis _ i) = _
    rw [hSymm.apply_eigenvectorBasis _ i, RCLike.ofReal_real_eq_id, id_eq,
      ← congrFun (hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc_copy hSymm) i]
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, b.repr v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (b.repr.injective (by ext i; simpa using hall i))
    rw [show ⟪lorentzWeingarten φ (ν 0) v, v⟫ =
        ∑ i : Fin n, hypPrincipalCurvatures K p i * (b.repr v i) ^ 2 by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hb_eig, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [b.orthonormal.2 hji, mul_zero, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one]; ring]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩
  · rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis
        (lorentzWeingarten φ (ν 0)) =
        Matrix.diagonal (fun i : Fin n ↦ hypPrincipalCurvatures K p i) by
      ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change b.repr (lorentzWeingarten φ (ν 0) (b j)) i = _
      rw [hb_eig j, map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [b.orthonormal.2 hij, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij],
      Matrix.det_diagonal]

private lemma tubular_scale_eq_one {n : ℕ} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {y : EuclideanSpace ℝ (Fin n)} {s t : ℝ} {m : DeSitterAmbient n}
    (hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n)) (ht : 0 < t)
    (hφ : φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm (ν y) (ν y) = 1) (hφν : TauCeti.lorentzForm (φ y) (ν y) = 0)
    (hΦ : t • (Real.cosh s • φ y + Real.sinh s • ν y) = m) : t = 1 := by
  have hlor_c : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y)
      (Real.cosh s • φ y + Real.sinh s • ν y) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hφ) hν hφν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have h := congrArg (fun u ↦ TauCeti.lorentzForm u u) hΦ
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hlor_c,
    lorentzForm_self_neg_one hm] at h; nlinarith

private lemma hypChart_tubular_hasFDerivAt {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r))
    (hunit : ∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hIso : ∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) :
    let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
    let Φ : Dom → DeSitterAmbient n :=
      fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
    ∃ DΦ : Dom ≃L[ℝ] DeSitterAmbient n, ContDiffAt ℝ ⊤ Φ ((0, 0), 1) ∧
      HasFDerivAt Φ (DΦ : Dom →L[ℝ] DeSitterAmbient n) ((0, 0), 1) ∧
      ∀ dq : Dom, DΦ dq = fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0 := by
  intro Dom Φ; let a₀ : Dom := ((0, 0), 1)
  have hφ_cd := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_cd := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := contDiffAt_snd.smul
    (((Real.contDiff_cosh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
      (hφ_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))).add
      ((Real.contDiff_sinh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
        (hν_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))))
  let π11 : Dom →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] DeSitterAmbient n :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    refine (π2.hasFDerivAt.smul
      ((((Real.hasDerivAt_cosh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)).add
        (((Real.hasDerivAt_sinh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
          ((hν_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)))).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ ?_)
    change (1 : ℝ) • (Real.cosh 0 • fderiv ℝ φ 0 dq.1.1 + (Real.sinh 0 * dq.1.2) • φ 0 +
        (Real.sinh 0 • fderiv ℝ ν 0 dq.1.1 + (Real.cosh 0 * dq.1.2) • ν 0)) +
      dq.2 • (Real.cosh 0 • φ 0 + Real.sinh 0 • ν 0) =
      fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0
    simp [Real.cosh_zero, Real.sinh_zero]
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth := lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
    (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1)
  have hDΦ_inj : Injective DΦ_lin := fun q₁ q₂ hq ↦ by
    have hdq_eq : fderiv ℝ φ 0 (q₁ - q₂).1.1 + (q₁ - q₂).1.2 • ν 0 + (q₁ - q₂).2 • φ 0 = 0 := by
      change DΦ_lin (q₁ - q₂) = 0; rw [map_sub, hq, sub_self]
    have h1 : (q₁ - q₂).2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (φ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, hφ0_orth, hu0.2.2.1, lorentzForm_self_neg_one hu0.1,
        smul_eq_mul, mul_zero, add_zero, zero_add] at h; linarith
    have h2 : (q₁ - q₂).1.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (ν 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (ν 0) (fderiv ℝ φ 0 _),
        hu0.2.2.2, hu0.2.1, TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one] at h; exact h
    have h3 : (q₁ - q₂).1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      exact inner_self_eq_zero.mp (by rw [← hIso, hdq_eq, map_zero])
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ (DeSitterAmbient n) := by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq DΦ_lin.toLinearMap
      hDΦ_inj hdim_eq).toContinuousLinearEquiv,
    hΦ_cd, hΦ_deriv, fun _ ↦ rfl⟩

private lemma exists_hypChart_tubular_inv {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν) :
    let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
    ∃ (r δ : ℝ) (Ψ : DeSitterAmbient n → Dom),
      0 < r ∧ 0 < δ ∧ ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
      (∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) ∧
      ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) ∧
      Ψ (p.toHyperboloid : DeSitterAmbient n) = ((0, 0), 1) ∧
      (∀ v : DeSitterAmbient n,
        (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) v).1.2 = TauCeti.lorentzForm v (ν 0)) ∧
      (∀ v : DeSitterAmbient n, TauCeti.lorentzForm v (φ 0) = 0 →
        TauCeti.lorentzForm v (ν 0) = 0 →
        fderiv ℝ φ 0 (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) v).1.1 = v) ∧
      (∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n),
        ∀ hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n),
          (Ψ m).1.1 ∈ Metric.ball 0 r ∧ (Ψ m).1.2 ∈ Ioo (-δ) δ ∧
          m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 ∧
          (hypOfMem m hm ∈ K ↔ (Ψ m).1.2 ≤ 0)) ∧
      (∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : HypAmbient n,
        (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
          (x ∈ K ↔ s ≤ 0)) ∧
      (∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
        TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
        ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0) := by
  intro Dom; rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hunit, hIso, _, hmem⟩
  obtain ⟨DΦ, hΦ_cd, hΦ_hasDeriv, hDΦ_eq⟩ := hypChart_tubular_hasFDerivAt hr hφd hνd hunit hIso
  let Φ : Dom → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1); let Ψ := hΦ_cd.localInverse hΦ_hasDeriv (by simp)
  have hΦa0 : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
    simp [Φ, a₀, Real.cosh_zero, Real.sinh_zero, hφ0]
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) := by
    rw [← hΦa0]; exact hΦ_cd.to_localInverse hΦ_hasDeriv (by simp)
  have hΨ_right : ∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n), Φ (Ψ m) = m := by
    rw [← hΦa0]; exact (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_right_inverse
  have hΨ_left := (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p.toHyperboloid : DeSitterAmbient n) = a₀ := by
    rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hΨ_fderiv : fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) =
      (DΦ.symm : DeSitterAmbient n →L[ℝ] Dom) := by
    have heq := ((show HasFDerivAt Ψ (fderiv ℝ Ψ (Φ a₀)) (Φ a₀) by
      rw [hΦa0]; exact (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).comp a₀ hΦ_hasDeriv).unique
      ((hasFDerivAt_id a₀).congr_of_eventuallyEq hΨ_left)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun L : Dom →L[ℝ] Dom ↦ L (DΦ.symm v)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦa0] at h1
    simpa [DΦ.apply_symm_apply] using h1
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth : ∀ v, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (φ 0) = 0 := fun v ↦ by
    rw [TauCeti.lorentzForm_comm]
    exact lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
      (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1) v
  refine ⟨r, δ, Ψ, hr, hδ, hφd, hνd, hIso, hΨ_cd, hΨ_p, fun v ↦ ?_, fun v hvφ hvν ↦ ?_, ?_,
    fun y hy s hs x hx ↦ (hmem y hy s hs x hx).2, hunit⟩
  · rw [hΨ_fderiv]
    have h := congrArg (fun u ↦ TauCeti.lorentzForm u (ν 0))
      ((hDΦ_eq (DΦ.symm v)).symm.trans (DΦ.apply_symm_apply v))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0.2.2.2, hu0.2.1,
      hu0.2.2.1, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  · rw [hΨ_fderiv]; have hdv := (hDΦ_eq (DΦ.symm v)).symm.trans (DΦ.apply_symm_apply v)
    have hs0 : (DΦ.symm v).1.2 = 0 := by
      have h := congrArg (fun u ↦ TauCeti.lorentzForm u (ν 0)) hdv
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0.2.2.2, hu0.2.1,
        hu0.2.2.1, hvν, mul_zero, zero_add, add_zero, mul_one] at h; exact h
    have ht0 : (DΦ.symm v).2 = 0 := by
      have h := congrArg (fun u ↦ TauCeti.lorentzForm u (φ 0)) hdv
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hφ0_orth,
        TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, lorentzForm_self_neg_one hu0.1, hvφ,
        mul_zero, zero_add] at h; linarith
    simpa [hs0, ht0] using hdv
  · have ha := (continuousAt_fst.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Metric.ball 0 r ∈ 𝓝 (Ψ _).1.1; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
    have hb := (continuousAt_snd.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Ioo (-δ) δ ∈ 𝓝 (Ψ _).1.2; rw [hΨ_p]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    have hc' := (continuousAt_snd.comp hΨ_cd.continuousAt).eventually
      (by change {t : ℝ | 0 < t} ∈ 𝓝 (Ψ _).2; rw [hΨ_p]; exact lt_mem_nhds zero_lt_one)
    filter_upwards [ha, hb, hc', hΨ_right] with m hy hs hτpos hΦeq hm
    have hpr := hunit (Ψ m).1.1 hy
    have hτ1 : (Ψ m).2 = 1 := tubular_scale_eq_one hm hτpos hpr.1 hpr.2.1 hpr.2.2.1 hΦeq
    have hmeq : m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 := by
      have h := hΦeq.symm; dsimp only [Φ] at h; rwa [hτ1, one_smul] at h
    exact ⟨hy, hs, hmeq, (hmem (Ψ m).1.1 hy (Ψ m).1.2 hs (hypOfMem m hm)
      ((coe_toHyperboloid_hypOfMem hm).trans hmeq)).2⟩

private lemma eq_normal_or_neg_of_orth {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    {w : DeSitterAmbient n} (hw1 : TauCeti.lorentzForm w w = 1)
    (hwφ : TauCeti.lorentzForm (φ 0) w = 0)
    (hwtan : ∀ v, TauCeti.lorentzForm (fderiv ℝ φ 0 v) w = 0) : w = ν 0 ∨ w = -(ν 0) := by
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, hunit, hIso, _, _⟩
  have hu0 := hunit 0 (Metric.mem_ball_self hr); let c : ℝ := TauCeti.lorentzForm w (ν 0)
  have hw_smul : w = c • ν 0 := sub_eq_zero.mp (eq_zero_of_lorentzForm_orth_frame
    (a := φ 0) (b := ν 0) (F := fderiv ℝ φ 0) (lorentzForm_self_neg_one hu0.1) hu0.2.1 hu0.2.2.1
    (lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
      (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1))
    (fun v ↦ by rw [TauCeti.lorentzForm_comm]; exact hu0.2.2.2 v) hIso
    (by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm w,
          hwφ, TauCeti.lorentzForm_comm (ν 0), hu0.2.2.1, mul_zero, sub_self])
    (by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hu0.2.1, mul_one, sub_self])
    (fun v ↦ by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
          TauCeti.lorentzForm_comm w, hwtan v, TauCeti.lorentzForm_comm (ν 0), hu0.2.2.2 v,
          mul_zero, sub_self]))
  have hc_sq : c ^ 2 = 1 := by
    rw [hw_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hu0.2.1, mul_one] at hw1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with hc1 | hc1
  · exact Or.inl (by rw [hw_smul, hc1, one_smul])
  · exact Or.inr (by rw [hw_smul, hc1, neg_one_smul])

/-! ### 1. Rank-One Determinant Lemma and Exact Lorentz-to-Sphere Jacobian -/

/-- **Rank-one determinant lemma**: if `⟪T v, T w⟫ = ⟪v, w⟫ + ℓ v * ℓ w`, then
`T.normDet ^ 2 = 1 + ‖(InnerProductSpace.toDual ℝ U).symm ℓ‖ ^ 2`. -/
theorem normDet_sq_add_rankOne {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : U →ₗ[ℝ] V) (ℓ : U →L[ℝ] ℝ)
    (hinner : ∀ v w : U, ⟪T v, T w⟫ = ⟪v, w⟫ + ℓ v * ℓ w) :
    T.normDet ^ 2 = 1 + ‖(InnerProductSpace.toDual ℝ U).symm ℓ‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ U
  have h1 := LinearMap.normDet_sq_eq_det_gram T b
  have h2 := LinearMap.normDet_sq_eq_det_gram ℓ.normalGraphL.toLinearMap b
  rw [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  rw [h1, show Matrix.gram ℝ (fun i ↦ T (b i)) =
      Matrix.gram ℝ (fun i ↦ ℓ.normalGraphL.toLinearMap (b i)) by
    ext i j; simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_normalGraphL, hinner]; rw [WithLp.prod_inner_apply]
    change ⟪b i, b j⟫ + ℓ (b i) * ℓ (b j) =
      ⟪(TauCeti.normalGraphEmbedding ℓ (b i)).fst, (TauCeti.normalGraphEmbedding ℓ (b j)).fst⟫ +
      ⟪(TauCeti.normalGraphEmbedding ℓ (b i)).snd, (TauCeti.normalGraphEmbedding ℓ (b j)).snd⟫
    rw [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_fst,
      TauCeti.normalGraphEmbedding_snd, TauCeti.normalGraphEmbedding_snd,
      RCLike.inner_apply, conj_trivial]; ring,
    ← h2, ContinuousLinearMap.normDet_normalGraphL, Real.sq_sqrt (by positivity),
    LinearIsometryEquiv.norm_map]

private lemma lorentzForm_deSitterGraphUnitNormal_coords {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    TauCeti.lorentzForm (deSitterGraphUnitNormal ρ θ) (deSitterCoordPt (ρ θ) θ) = 0 ∧
      TauCeti.lorentzForm (deSitterGraphUnitNormal ρ θ)
        (Real.cosh (ρ θ), Real.sinh (ρ θ) • (θ : EuclideanAmbient n)) =
        -(deSitterTilt ρ θ)⁻¹ := by
  have hrad :
      fderiv ℝ (sphereRadialExt ρ) (θ : EuclideanAmbient n) (θ : EuclideanAmbient n) = 0 := by
    have hθne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
    have hd := (hρ.1.contDiffAt (isOpen_ne.mem_nhds hθne)).differentiableAt (by simp)
    have hray : (fun t : ℝ ↦ sphereRadialExt ρ (t • (θ : EuclideanAmbient n))) =ᶠ[𝓝 (1 : ℝ)]
        fun _ ↦ ρ θ := by
      filter_upwards [lt_mem_nhds zero_lt_one] with t ht
      have htne : t • (θ : EuclideanAmbient n) ≠ 0 := smul_ne_zero (ne_of_gt ht) hθne
      rw [sphereRadialExt_def, dite_eq_right htne]; congr 1; apply Subtype.ext
      change ‖t • (θ : EuclideanAmbient n)‖⁻¹ • (t • (θ : EuclideanAmbient n)) = _
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht), norm_eq_of_mem_sphere θ, mul_one,
        smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (θ : EuclideanAmbient n)) (θ : EuclideanAmbient n)
        (1 : ℝ) := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const (θ : EuclideanAmbient n)
    have hhd : HasFDerivAt (sphereRadialExt ρ)
        (fderiv ℝ (sphereRadialExt ρ) ((1 : ℝ) • (θ : EuclideanAmbient n)))
        ((1 : ℝ) • (θ : EuclideanAmbient n)) := by simpa only [one_smul] using hd.hasFDerivAt
    have h2 := (hhd.comp_hasDerivAt (1 : ℝ) h1).deriv
    change deriv (fun t : ℝ ↦ sphereRadialExt ρ (t • (θ : EuclideanAmbient n))) 1 = _ at h2
    rw [hray.deriv_eq, deriv_const, one_smul] at h2; exact h2.symm
  have hgen : ∀ a b : ℝ, TauCeti.lorentzForm (deSitterGraphUnitNormal ρ θ)
      (a, b • (θ : EuclideanAmbient n)) =
      (deSitterTilt ρ θ)⁻¹ * (Real.sinh (ρ θ) * b - Real.cosh (ρ θ) * a) := fun a b ↦ by
    rw [deSitterGraphUnitNormal_def, map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_apply]
    change (deSitterTilt ρ θ)⁻¹ * (⟪Real.sinh (ρ θ) • (θ : EuclideanAmbient n) +
      (Real.cosh (ρ θ))⁻¹ • _, b • (θ : EuclideanAmbient n)⟫ - Real.cosh (ρ θ) * a) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow, mul_one,
      InnerProductSpace.toDual_symm_apply, hrad]; ring
  exact ⟨by rw [deSitterCoordPt_def, hgen]; ring,
    by rw [hgen]; linear_combination -(deSitterTilt ρ θ)⁻¹ * Real.cosh_sq_sub_sinh_sq (ρ θ)⟩

private lemma deSitterTilt_pos_of_smooth {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : IsSmoothDeSitterGraph ρ) (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    0 < deSitterTilt ρ θ := by
  have hcosh := Real.cosh_pos (ρ θ); rw [deSitterTilt_def, Real.sqrt_pos, sub_pos]
  have hlt : sphereGradNorm ρ θ / Real.cosh (ρ θ) < 1 := (div_lt_one hcosh).mpr (hρ.2 θ).2
  have hnn : 0 ≤ sphereGradNorm ρ θ / Real.cosh (ρ θ) :=
    div_nonneg (by rw [sphereGradNorm_def]; exact norm_nonneg _) hcosh.le
  nlinarith

/-- **Exact Lorentz-to-sphere Gauss-map Jacobian at `0`**. -/
theorem normDet_sphereMap_lorentz {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K p i)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    {θ₀ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (hν0 : ν 0 = deSitterCoordPt (ρ θ₀) θ₀)
    (hp : (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ₀) :
    let θMap : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ ‖(ν y).2‖⁻¹ • (ν y).2
    Injective (fderiv ℝ θMap 0) ∧
      (fderiv ℝ θMap 0).normDet =
        (Real.cosh (ρ θ₀) ^ n)⁻¹ * (deSitterTilt ρ θ₀)⁻¹ *
          ∏ i : Fin n, hypPrincipalCurvatures K p i := by
  intro θMap; have hc_copy := hc; have hW_det := (lorentzWeingarten_pos_and_det hc hpos).2
  rcases hc with ⟨r, hr, _, _, _, _, _, hφ0, hφd, hνd, hunit, hIso, _, _⟩
  let u₀ : EuclideanAmbient n := (θ₀ : EuclideanAmbient n); have hu₀ : ‖u₀‖ = 1 :=
    norm_eq_of_mem_sphere θ₀
  set ρ₀ := ρ θ₀; have hcosh := Real.cosh_pos ρ₀
  have hν0_1 : (ν 0).1 = Real.sinh ρ₀ := by rw [hν0, deSitterCoordPt_def]
  have hν0_2 : (ν 0).2 = Real.cosh ρ₀ • u₀ := by rw [hν0, deSitterCoordPt_def]
  have hν0_norm : ‖(ν 0).2‖ = Real.cosh ρ₀ := by
    rw [hν0_2, norm_smul, Real.norm_of_nonneg hcosh.le, hu₀, mul_one]
  have hdν2 : HasFDerivAt (fun y ↦ (ν y).2)
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ ν 0)) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp 0
      ((hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
  have hnorm_d : HasFDerivAt (fun y ↦ ‖(ν y).2‖)
      ((innerSL ℝ u₀).comp ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp
        (fderiv ℝ ν 0))) 0 := by
    have hsqrt := hdν2.norm_sq.sqrt (by rw [hν0_norm]; exact (pow_pos hcosh 2).ne')
    rw [show (fun y ↦ Real.sqrt (‖(ν y).2‖ ^ 2)) = fun y ↦ ‖(ν y).2‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [hν0_norm, hν0_2, real_inner_smul_left, Real.sqrt_sq hcosh.le]; field_simp [hcosh.ne']
  have hθ_fderiv : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ θMap 0 v =
      (Real.cosh ρ₀)⁻¹ • ((fderiv ℝ ν 0 v).2 - ⟪u₀, (fderiv ℝ ν 0 v).2⟫ • u₀) := fun v ↦ by
    have hinv : HasFDerivAt (fun y ↦ ‖(ν y).2‖⁻¹) (-((Real.cosh ρ₀) ^ 2)⁻¹ • ((innerSL ℝ u₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ ν 0)))) 0 :=
      ((hasDerivAt_inv (by rw [hν0_norm]; exact hcosh.ne')).comp_hasFDerivAt 0 hnorm_d).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [hν0_norm])
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n ↦ L v)
      (hinv.smul hdν2).fderiv
    change fderiv ℝ θMap 0 v = _ at hv
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      neg_apply, neg_smul, smul_eq_mul] at hv
    rw [hν0_norm, hν0_2] at hv; rw [hv, smul_sub, smul_smul, sub_eq_add_neg, smul_smul]
    congr 1; rw [← neg_smul, ← neg_smul]; congr 1; field_simp [hcosh.ne']
  let F := fderiv ℝ φ 0; let W := LinearMap.toContinuousLinearMap (lorentzWeingarten φ (ν 0))
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp F -
      ((innerSL ℝ u₀).comp ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp F)).smulRight u₀
  have hθ_comp : fderiv ℝ θMap 0 = (Real.cosh ρ₀)⁻¹ • (T.comp W) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [hθ_fderiv v, fderiv_hypNormal_of_chart hc_copy]; simp [T, F, W, smul_sub]
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hF_orth_φ := lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
    (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1)
  have hF_u0 : ∀ a, ⟪u₀, (F a).2⟫ = (Real.sinh ρ₀ / Real.cosh ρ₀) * (F a).1 := fun a ↦ by
    have h := hu0.2.2.2 a; rw [TauCeti.lorentzForm_apply, hν0_1, hν0_2, real_inner_smul_right,
      real_inner_comm] at h; field_simp [hcosh.ne']; linarith
  let ℓ := (Real.cosh ρ₀)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).comp F)
  have hT_inner : ∀ a b, ⟪T a, T b⟫ = ⟪a, b⟫ + ℓ a * ℓ b := fun a b ↦ by
    change ⟪(F a).2 - ⟪u₀, (F a).2⟫ • u₀, (F b).2 - ⟪u₀, (F b).2⟫ • u₀⟫ =
      ⟪a, b⟫ + ((Real.cosh ρ₀)⁻¹ * (F a).1) * ((Real.cosh ρ₀)⁻¹ * (F b).1)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, real_inner_comm u₀ (F a).2,
      hF_u0 a, hF_u0 b]
    have hlor : ⟪(F a).2, (F b).2⟫ - (F a).1 * (F b).1 = ⟪a, b⟫ := by
      rw [← TauCeti.lorentzForm_apply]; exact hIso a b
    field_simp [hcosh.ne']
    linear_combination hlor * Real.cosh ρ₀ ^ 2 + (F a).1 * (F b).1 * Real.cosh_sq_sub_sinh_sq ρ₀
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (-((ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).comp F))
  have hξ_apply : ∀ a, ⟪ξ, a⟫ = -(F a).1 := fun a ↦ by simp [ξ, InnerProductSpace.toDual_symm_apply]
  let e₀ : DeSitterAmbient n := (1, 0)
  have he₀_decomp : e₀ = (φ 0).1 • φ 0 + (-(ν 0).1) • ν 0 + F ξ := sub_eq_zero.mp
    (eq_zero_of_lorentzForm_orth_frame (a := φ 0) (b := ν 0) (F := F)
      (lorentzForm_self_neg_one hu0.1) hu0.2.1 hu0.2.2.1 hF_orth_φ
      (fun a ↦ by rw [TauCeti.lorentzForm_comm]; exact hu0.2.2.2 a) hIso
      (by rw [map_sub, map_add, map_add, map_smul, map_smul, sub_apply, add_apply, add_apply,
            smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, lorentzForm_self_neg_one hu0.1,
            TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1,
            TauCeti.lorentzForm_comm (F ξ) (φ 0), hF_orth_φ, TauCeti.lorentzForm_apply]; simp [e₀])
      (by rw [map_sub, map_add, map_add, map_smul, map_smul, sub_apply, add_apply, add_apply,
            smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hu0.2.2.1, hu0.2.1, hu0.2.2.2,
            TauCeti.lorentzForm_apply]; simp [e₀])
      (fun a ↦ by
        rw [map_sub, map_add, map_add, map_smul, map_smul, sub_apply, add_apply, add_apply,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hF_orth_φ,
          TauCeti.lorentzForm_comm (ν 0), hu0.2.2.2, hIso, hξ_apply, TauCeti.lorentzForm_apply]
        simp [e₀]))
  have hξ_norm_sq : ‖ξ‖ ^ 2 = Real.cosh ρ₀ ^ 2 * ((deSitterTilt ρ θ₀)⁻¹ ^ 2 - 1) := by
    have h1 := congrArg (fun u ↦ TauCeti.lorentzForm u u) he₀_decomp
    rw [show TauCeti.lorentzForm e₀ e₀ = -1 by simp [e₀, TauCeti.lorentzForm_apply]] at h1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_neg_one hu0.1,
      hu0.2.1, hu0.2.2.1, TauCeti.lorentzForm_comm (ν 0) (φ 0),
      TauCeti.lorentzForm_comm (F ξ) (φ 0), TauCeti.lorentzForm_comm (ν 0) (F ξ)] at h1
    rw [show TauCeti.lorentzForm (φ 0) (F ξ) = 0 from hF_orth_φ ξ,
      show TauCeti.lorentzForm (F ξ) (ν 0) = 0 from hu0.2.2.2 ξ,
      show TauCeti.lorentzForm (F ξ) (F ξ) = ‖ξ‖ ^ 2 by rw [hIso ξ ξ, real_inner_self_eq_norm_sq],
      show (φ 0).1 = (deSitterTilt ρ θ₀)⁻¹ * Real.cosh ρ₀ by
        rw [hφ0, hp, deSitterGraphUnitNormal_def]; rfl, hν0_1] at h1
    linear_combination -h1 + Real.cosh_sq_sub_sinh_sq ρ₀
  have hT_normDet : T.toLinearMap.normDet = (deSitterTilt ρ θ₀)⁻¹ := by
    have hsq := normDet_sq_add_rankOne T.toLinearMap ℓ hT_inner
    rw [show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ =
        -(Real.cosh ρ₀)⁻¹ • ξ by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective; ext a
      rw [LinearIsometryEquiv.apply_symm_apply]
      change (Real.cosh ρ₀)⁻¹ * (F a).1 = ⟪-(Real.cosh ρ₀)⁻¹ • ξ, a⟫
      rw [real_inner_smul_left, hξ_apply]; ring, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr hcosh.le), mul_pow, inv_pow, hξ_norm_sq,
      inv_mul_cancel_left₀ (pow_pos hcosh 2).ne', add_sub_cancel] at hsq
    exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
      (inv_nonneg.mpr (deSitterTilt_pos_of_smooth hρ θ₀).le)).mp hsq
  have hT_inj : Injective T := fun a b hab ↦ by
    have h0 : ⟪T (a - b), T (a - b)⟫ = 0 := by rw [map_sub, hab, sub_self, inner_zero_left]
    rw [hT_inner, real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ℓ (a -
      b))])))
  have hW_inj : Injective W := Injective.of_comp (f := F) (by
    have h := injective_fderiv_hypNormal_of_chart hc_copy hpos
    rwa [fderiv_hypNormal_of_chart hc_copy] at h)
  refine ⟨?_, ?_⟩
  · rw [hθ_comp]
    exact (smul_right_injective _ (inv_ne_zero hcosh.ne')).comp (hT_inj.comp hW_inj)
  · rw [hθ_comp]
    change (((Real.cosh ρ₀)⁻¹ • (T.comp W)).toLinearMap).normDet = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.normDet_smul, finrank_euclideanSpace_fin,
      Real.norm_of_nonneg (inv_nonneg.mpr hcosh.le), inv_pow,
      show (T.comp W).toLinearMap = T.toLinearMap ∘ₗ W.toLinearMap from rfl,
      LinearMap.normDet_comp_of_finrank_eq W.toLinearMap T.toLinearMap rfl, hT_normDet,
      show W.toLinearMap.normDet = ∏ i : Fin n, hypPrincipalCurvatures K p i by
        change (lorentzWeingarten φ (ν 0)).normDet = _
        rw [LinearMap.normDet_eq_abs_det, hW_det, abs_of_pos (Finset.prod_pos fun i _ ↦ hpos i)],
      mul_assoc]

/-- **Shifted Lorentz-to-sphere Gauss-map Jacobian ratio** at `y₀ ∈ Metric.ball 0 r₀`. -/
theorem normDet_sphereMap_lorentz_div_gram {n : ℕ} {K : Set (HypAmbient n)}
    {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₀)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
        (x ∈ K ↔ s ≤ 0))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Metric.ball 0 r₀) (hinj : Injective (fderiv ℝ φ y₀))
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    {θ₀ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (hνy₀ : ν y₀ = deSitterCoordPt (ρ θ₀) θ₀) (hφy₀ : φ y₀ = deSitterGraphUnitNormal ρ θ₀)
    (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K (hypOfMem (φ y₀) (hunit y₀ hy₀).1) i) :
    let θMap : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ ‖(ν y).2‖⁻¹ • (ν y).2
    let q : HypAmbient n := hypOfMem (φ y₀) (hunit y₀ hy₀).1
    Injective (fderiv ℝ θMap y₀) ∧
      (fderiv ℝ θMap y₀).normDet / Real.sqrt (lorentzGramDet (fderiv ℝ φ y₀)) =
        (Real.cosh (ρ θ₀) ^ n)⁻¹ * (deSitterTilt ρ θ₀)⁻¹ *
          ∏ i : Fin n, hypPrincipalCurvatures K q i := by
  intro θMap q
  obtain ⟨M, hIsoM, hcM, _⟩ := isHypBoundaryChart_shift hδ₀ hφd hνd hunit hmem hy₀ hinj
  have hres := normDet_sphereMap_lorentz hcM hpos hρ (by simpa [map_zero, add_zero] using hνy₀)
    (by rw [coe_toHyperboloid_hypOfMem]; exact hφy₀)
  dsimp only at hres
  have hθ_cd : ContDiffAt ℝ ⊤ θMap y₀ := by
    have hν2_cd := contDiffAt_snd.comp y₀ (hνd.contDiffAt (isOpen_ball.mem_nhds hy₀))
    have hν2_ne : (ν y₀).2 ≠ 0 := by
      rw [hνy₀, deSitterCoordPt_def]; exact smul_ne_zero (Real.cosh_pos _).ne' fun h0 ↦ by
        have h1 := norm_eq_of_mem_sphere θ₀; simp [h0] at h1
    exact ((hν2_cd.norm ℝ hν2_ne).inv (norm_ne_zero_iff.mpr hν2_ne)).smul hν2_cd
  have hcomp_fd : fderiv ℝ (fun z ↦ ‖(ν (y₀ + M z)).2‖⁻¹ • (ν (y₀ + M z)).2) 0 =
      (fderiv ℝ θMap y₀).comp M.toContinuousLinearMap := by
    have h2 : HasFDerivAt θMap (fderiv ℝ θMap y₀) (y₀ + M 0) := by
      simpa [map_zero, add_zero] using (hθ_cd.differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp 0 (M.hasFDerivAt.const_add y₀)).fderiv
  have hgram_eq : 1 = (LinearMap.det M.toContinuousLinearMap.toLinearMap) ^ 2 *
      lorentzGramDet (fderiv ℝ φ y₀) := by
    rw [← lorentzGramDet_comp (fderiv ℝ φ y₀) M.toContinuousLinearMap,
      lorentzGramDet_of_orthonormal hIsoM]
  have hgram_pos : 0 < lorentzGramDet (fderiv ℝ φ y₀) := by
    have hMdet_ne : LinearMap.det M.toContinuousLinearMap.toLinearMap ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hgram_eq; norm_num at hgram_eq
    nlinarith [sq_pos_of_ne_zero hMdet_ne]
  have hM_normDet : M.toContinuousLinearMap.toLinearMap.normDet =
      (Real.sqrt (lorentzGramDet (fderiv ℝ φ y₀)))⁻¹ := by
    rw [LinearMap.normDet_eq_abs_det]
    refine (sq_eq_sq₀ (abs_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp ?_
    rw [sq_abs, inv_pow, Real.sq_sqrt hgram_pos.le]; field_simp [hgram_pos.ne']; linarith
  rw [hcomp_fd] at hres
  refine ⟨fun u v huv ↦ M.symm.injective (hres.1 (a₁ := M.symm u) (a₂ := M.symm v) (by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]; exact huv)), ?_⟩
  rw [← hres.2]; change (fderiv ℝ θMap y₀).normDet / Real.sqrt (lorentzGramDet (fderiv ℝ φ y₀)) =
    ((fderiv ℝ θMap y₀).comp M.toContinuousLinearMap).toLinearMap.normDet
  rw [show ((fderiv ℝ θMap y₀).comp M.toContinuousLinearMap).toLinearMap =
      (fderiv ℝ θMap y₀).toLinearMap ∘ₗ M.toContinuousLinearMap.toLinearMap from rfl,
    LinearMap.normDet_comp_of_finrank_eq M.toContinuousLinearMap.toLinearMap
      (fderiv ℝ θMap y₀).toLinearMap rfl, hM_normDet, div_eq_mul_inv]

/-! ### 2. Hyperbolic Convexity of `deSitterHypDual`, Gauss Map Injectivity, and Duality -/

/-- The hyperbolic polar dual `deSitterHypDual K'` is geodesically convex in $\mathbb{H}^{n+1}$. -/
theorem isHyperbolicConvex_deSitterHypDual {n : ℕ} (K' : Set (DeSitterAmbient n)) :
    IsHyperbolicConvex (deSitterHypDual K') := by
  rw [isHyperbolicConvex_iff]; intro p hp q hq r hr
  rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩; intro y hy
  rw [hreq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp y hy))
    (mul_nonpos_of_nonneg_of_nonpos hb (hq y hy))

private lemma eventually_neg_of_second_deriv_neg {f : ℝ → ℝ} (hf_cd : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0) {c : ℝ} (hc : c < 0) (hf'' : HasDerivAt (deriv f) c 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 := by
  have hslope : Tendsto (slope (deriv f) 0) (𝓝[>] 0) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp hf'').mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hneg_d : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv f s < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    rw [slope, hf'0, sub_zero, vsub_eq_sub, sub_zero, smul_eq_mul] at hs
    exact neg_of_mul_neg_right hs (inv_pos.mpr hs0).le
  obtain ⟨ε₁, hε₁, hε₁_spec⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_d)
  obtain ⟨ε₂, hε₂, hε₂_diff⟩ := Metric.eventually_nhds_iff.mp
    ((hf_cd.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with t ht
  obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht.1
    (fun s hs ↦ (hε₂_diff (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (ht.2.trans_le (min_le_right _ _)))).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hε₂_diff (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
      exact hs.2.trans (ht.2.trans_le (min_le_right _ _)))).hasDerivAt)
  have hξ_neg : deriv f ξ < 0 := hε₁_spec (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans (ht.2.trans_le (min_le_left _ _))) hξ.1
  rw [hf0, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hslope_eq; nlinarith [ht.1]

private lemma lorentzForm_chart_comp_neg_eventually {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν) (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K p i)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hy_cd : ContDiffAt ℝ ⊤ y 0) (hy0 : y 0 = 0) (hy_d0 : HasDerivAt y v 0) (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), TauCeti.lorentzForm (φ (y t)) (ν 0) < 0 := by
  have hWvv_pos := (lorentzWeingarten_pos_and_det hc hpos).1 v hv
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, hunit, _, _, _⟩
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  let ℓ : DeSitterAmbient n →L[ℝ] ℝ := TauCeti.lorentzForm.flip (ν 0); let g := ℓ ∘ φ
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    (ℓ.contDiff.contDiffAt.comp 0 (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr))).of_le (by simp)
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by
    rw [(ℓ.hasFDerivAt.comp 0 ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt
      (by simp)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun w ↦ by simp [ℓ, hu0.2.2.2 w]
  have hg_snd : fderiv ℝ (fderiv ℝ g) 0 v v = -⟪lorentzWeingarten φ (ν 0) v, v⟫ := by
    have h1 : fderiv ℝ g =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun z ↦ ℓ.comp (fderiv ℝ φ z) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz ↦ (ℓ.hasFDerivAt.comp z
        ((hφd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hφ'0 := (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp)).hasFDerivAt
    have hv' := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      L v v) (h1.fderiv_eq.trans ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (DeSitterAmbient n) ℝ ℓ).hasFDerivAt.comp 0 hφ'0).fderiv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ℓ,
      ContinuousLinearMap.flip_apply] at hv'
    rw [hv', inner_lorentzWeingarten_apply, map_neg, neg_apply,
      TauCeti.lorentzForm_comm (ν 0)]; ring
  let f : ℝ → ℝ := g ∘ y
  have hf'_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv f t = fderiv ℝ g (y t) (deriv y t) := by
    have hg_ev : ∀ᶠ z in 𝓝 (y 0), DifferentiableAt ℝ g z := by
      rw [hy0]; exact (hg_cd.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    have hy_ev := (hy_cd.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
    filter_upwards [hy_cd.continuousAt.eventually hg_ev, hy_ev] with t hgt hyt
    exact (hgt.hasFDerivAt.comp_hasDerivAt t hyt.hasDerivAt).deriv
  have hf'' : HasDerivAt (deriv f) (-⟪lorentzWeingarten φ (ν 0) v, v⟫) 0 := by
    have hdg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (y 0) := by
      rw [hy0]; exact ((hg_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤
        2)).differentiableAt
        (by simp)).hasFDerivAt
    have hdy' : DifferentiableAt ℝ (deriv y) 0 :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (1 : ℝ)).differentiableAt.comp 0
        ((hy_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp))
    refine (((hdg.comp_hasDerivAt 0 hy_d0).clm_apply hdy'.hasDerivAt).congr_of_eventuallyEq
      hf'_ev).congr_deriv ?_
    simp only [Function.comp_apply, hy0, hg_fderiv0, zero_apply, add_zero, hy_d0.deriv, hg_snd]
  exact eventually_neg_of_second_deriv_neg
    ((show ContDiffAt ℝ 2 g (y 0) by rwa [hy0]).comp 0 (hy_cd.of_le (by simp)))
    (by simp [hy0, hu0.2.2.1])
    (by change deriv f 0 = 0; rw [hf'_ev.self_of_nhds, hy0, hg_fderiv0, zero_apply])
    (neg_lt_zero.mpr hWvv_pos) hf''

/-- On a smooth strictly convex geodesically convex domain `K ⊂ ℍ^{n+1}`, the outward unit normal
map `hypUnitNormal K` is injective on `frontier K`. -/
theorem injOn_hypUnitNormal_of_strictConvex {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K) :
    InjOn (hypUnitNormal K) (frontier K) := by
  intro p hp q hq hν_eq; by_contra hpq
  have hpK := hstrict.1.1.isClosed.frontier_subset hp
  have hqK := hstrict.1.1.isClosed.frontier_subset hq
  obtain ⟨φ, ν, hc⟩ := hstrict.1.2.2 p hp
  have hν0_eq : ν 0 = hypUnitNormal K p := (hypUnitNormal_eq_of_isHypBoundaryChart hc).symm
  have hφ0 : φ 0 = (p.toHyperboloid : DeSitterAmbient n) := by
    rcases hc with ⟨_, _, _, _, _, _, _, h, _, _, _, _, _, _⟩; exact h
  obtain ⟨r, δ, Ψ, hr, _, _, hνd, hIso, hΨ_cd, hΨ_p, _, hΨ_tan, hΨ_mem, _, hunit⟩ :=
    exists_hypChart_tubular_inv hc
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hqν0 : TauCeti.lorentzForm (q.toHyperboloid : DeSitterAmbient n) (ν 0) = 0 := by
    obtain ⟨φq, νq, hcq⟩ := hstrict.1.2.2 q hq
    have hνq0 : νq 0 = ν 0 := by rw [← hypUnitNormal_eq_of_isHypBoundaryChart hcq, ← hν_eq, hν0_eq]
    rcases hcq with ⟨rq, hrq, _, _, _, _, _, hq0, _, _, huq, _, _, _⟩
    rw [← hq0, ← hνq0]; exact (huq 0 (Metric.mem_ball_self hrq)).2.2.1
  set d := dist p q; have hd_pos : 0 < d := dist_pos.mpr hpq
  have hsinhd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  have hpq_lor : TauCeti.lorentzForm (p.toHyperboloid : DeSitterAmbient n) q.toHyperboloid =
      -Real.cosh d := by
    have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) p q
    simp only [neg_neg, Real.sqrt_one, one_mul] at hch; linarith
  let u : DeSitterAmbient n := (Real.sinh d)⁻¹ •
    ((q.toHyperboloid : DeSitterAmbient n) - Real.cosh d • (p.toHyperboloid : DeSitterAmbient n))
  have hp_lor := lorentzForm_self_neg_one p.toHyperboloid.2
  have hpu : TauCeti.lorentzForm (p.toHyperboloid : DeSitterAmbient n) u = 0 := by
    simp only [u, map_smul, map_sub, smul_eq_mul, hpq_lor, hp_lor]; ring
  have huu : TauCeti.lorentzForm u u = 1 := by
    simp only [u, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
      lorentzForm_self_neg_one q.toHyperboloid.2, hp_lor,
      TauCeti.lorentzForm_comm (q.toHyperboloid : DeSitterAmbient n), hpq_lor]
    field_simp [hsinhd.ne']; linear_combination Real.cosh_sq_sub_sinh_sq d
  have huν0 : TauCeti.lorentzForm u (ν 0) = 0 := by
    simp only [u, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hqν0, ← hφ0, hu0.2.2.1]
    ring
  let γ : ℝ → DeSitterAmbient n := fun t ↦
    Real.cosh t • (p.toHyperboloid : DeSitterAmbient n) + Real.sinh t • u
  have hγ_cd : ContDiff ℝ ⊤ γ :=
    (Real.contDiff_cosh.smul contDiff_const).add (Real.contDiff_sinh.smul contDiff_const)
  have hγ0 : γ 0 = (p.toHyperboloid : DeSitterAmbient n) := by
    simp [γ, Real.cosh_zero, Real.sinh_zero]
  have hγ_d0 : HasDerivAt γ u 0 :=
    (((Real.hasDerivAt_cosh 0).smul_const (p.toHyperboloid : DeSitterAmbient n)).add
      ((Real.hasDerivAt_sinh 0).smul_const u)).congr_deriv (by simp [Real.sinh_zero,
        Real.cosh_zero])
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (Ψ (γ t)).1.1
  let σ : ℝ → ℝ := fun t ↦ (Ψ (γ t)).1.2
  have hy_cd : ContDiffAt ℝ ⊤ y 0 := contDiffAt_fst.comp 0
    (contDiffAt_fst.comp 0 ((show ContDiffAt ℝ ⊤ Ψ (γ 0) by rwa [hγ0]).comp 0 hγ_cd.contDiffAt))
  have hy0 : y 0 = 0 := by simp [y, hγ0, hΨ_p]
  set v : EuclideanSpace ℝ (Fin n) := (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) u).1.1
  have hy_d0 : HasDerivAt y v 0 := by
    let π11 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    have hΨ_d := ((show ContDiffAt ℝ ⊤ Ψ (γ 0) by rwa [hγ0]).differentiableAt (by simp)).hasFDerivAt
    exact (π11.hasFDerivAt.comp_hasDerivAt 0 (hΨ_d.comp_hasDerivAt 0 hγ_d0)).congr_deriv
      (by simp [π11, hγ0, v])
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hIso,
        hΨ_tan u (by rw [hφ0, TauCeti.lorentzForm_comm]; exact hpu) huν0, huu]
    rw [h0, norm_zero] at hn; norm_num at hn
  have hν_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < TauCeti.lorentzForm (ν (y t)) (ν 0) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), 0 < TauCeti.lorentzForm (ν 0) (ν z) :=
      ((TauCeti.lorentzForm (ν 0)).continuous.continuousAt.comp
        (hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).continuousAt).eventually
        (by change {s : ℝ | 0 < s} ∈ 𝓝 (TauCeti.lorentzForm (ν 0) (ν 0))
            rw [hu0.2.1]; exact lt_mem_nhds zero_lt_one)
    exact (hy_cd.continuousAt.eventually (by rwa [hy0])).mono fun t ht ↦ by
      rwa [TauCeti.lorentzForm_comm]
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hγ_mem_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ hm : γ t ∈ TauCeti.hyperboloid (EuclideanAmbient n),
      (Ψ (γ t)).1.1 ∈ Metric.ball 0 r ∧ (Ψ (γ t)).1.2 ∈ Ioo (-δ) δ ∧
        γ t = Real.cosh (Ψ (γ t)).1.2 • φ (Ψ (γ t)).1.1 +
          Real.sinh (Ψ (γ t)).1.2 • ν (Ψ (γ t)).1.1 ∧
        (hypOfMem (γ t) hm ∈ K ↔ (Ψ (γ t)).1.2 ≤ 0) :=
    hγ_cd.continuous.continuousAt.eventually (by rwa [hγ0])
  have hioo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd_pos
  obtain ⟨t, ht0, hft, htd, hmt, hνpos⟩ := (hself.and
    ((lorentzForm_chart_comp_neg_eventually hc (hstrict.2 p hp) hy_cd hy0 hy_d0 hv_ne).and
      (hioo.and (nhdsWithin_le_nhds (hγ_mem_ev.and hν_pos_ev))))).exists
  have hγ_mem := mem_hyperboloid_cosh_sinh_aux p.toHyperboloid.2 huu hpu t
  obtain ⟨_, _, hΦeq, hKiff⟩ := hmt hγ_mem
  have hσ_le : σ t ≤ 0 := hKiff.mp <| isHyperbolicConvex_iff.mp hconv p hpK q hqK
    (mem_hyperbolicGeodesicSegment.mpr ⟨Real.sinh (d - t) / Real.sinh d, Real.sinh t / Real.sinh d,
      div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [htd.2])) hsinhd.le,
      div_nonneg (Real.sinh_nonneg_iff.mpr ht0.le) hsinhd.le, by
        rw [coe_toHyperboloid_hypOfMem]; dsimp only [γ, u]
        rw [smul_smul, smul_sub, smul_smul, Real.sinh_sub, sub_div, sub_smul,
          mul_div_cancel_left₀ _ hsinhd.ne', show Real.sinh t * (Real.sinh d)⁻¹ =
            Real.sinh t / Real.sinh d by ring, show Real.cosh d * Real.sinh t / Real.sinh d =
            Real.sinh t / Real.sinh d * Real.cosh d by ring]; module⟩)
  have h0_eq : TauCeti.lorentzForm (γ t) (ν 0) =
      Real.cosh (σ t) * TauCeti.lorentzForm (φ (y t)) (ν 0) +
        Real.sinh (σ t) * TauCeti.lorentzForm (ν (y t)) (ν 0) := by
    conv_lhs => rw [hΦeq]
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [show TauCeti.lorentzForm (γ t) (ν 0) = 0 by
    simp only [γ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← hφ0, hu0.2.2.1, huν0]
    ring] at h0_eq
  nlinarith [Real.cosh_pos (σ t), Real.sinh_nonpos_iff.mpr hσ_le]

/-- Supporting-hyperplane identification of `hypUnitNormal K p` for a dual de Sitter graph `ρ`. -/
theorem hypUnitNormal_eq_deSitterCoordPt_of_dual {n : ℕ} {K : Set (HypAmbient n)}
    (hK : IsHypStrictConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ',
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ') θ') ≤ 0)
    {p : HypAmbient n} (hp : p ∈ frontier K) {θ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (hp_eq : (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ) :
    hypUnitNormal K p = deSitterCoordPt (ρ θ) θ := by
  let y₀ : DeSitterAmbient n := deSitterCoordPt (ρ θ) θ
  have hy₀_lor : TauCeti.lorentzForm y₀ y₀ = 1 :=
    mem_deSitterSpace_iff.mp (deSitterCoordPt_mem_deSitterSpace (ρ θ) θ)
  have hp_y₀ : TauCeti.lorentzForm (p.toHyperboloid : DeSitterAmbient n) y₀ = 0 := by
    rw [hp_eq]; exact (lorentzForm_deSitterGraphUnitNormal_coords hρ θ).1
  obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp; rw [hypUnitNormal_eq_of_isHypBoundaryChart hc]
  have hc_copy := hc; rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hunit, _, _, hmem⟩
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hy₀_tan : ∀ v : EuclideanSpace ℝ (Fin n), TauCeti.lorentzForm (fderiv ℝ φ 0 v) y₀ = 0 := by
    intro v
    have hg_max : IsLocalMax (fun y ↦ TauCeti.lorentzForm (φ y) y₀) 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
        set xy : HypAmbient n := hypOfMem (φ y) (hunit y hy).1
        have hxyK : xy ∈ K := ((hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ xy (by
          rw [coe_toHyperboloid_hypOfMem, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
            add_zero])).2).mpr le_rfl
        have hle := hsupp xy hxyK θ; rw [coe_toHyperboloid_hypOfMem] at hle
        change TauCeti.lorentzForm (φ y) y₀ ≤ TauCeti.lorentzForm (φ 0) y₀
        rw [hφ0, hp_y₀]; exact hle
    have hd := (TauCeti.lorentzForm.flip y₀).hasFDerivAt.comp 0
      ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v)
      (hd.fderiv.symm.trans hg_max.fderiv_eq_zero)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] using hv
  rcases eq_normal_or_neg_of_orth hc_copy hy₀_lor (by rw [hφ0]; exact hp_y₀) hy₀_tan with h | h
  · exact h.symm
  · exfalso; let s := δ / 2; have hs : 0 < s := half_pos hδ
    have hs_lt : s < δ := by dsimp only [s]; linarith
    set xs : HypAmbient n := hypOfMem _ (mem_hyperboloid_cosh_sinh_aux hu0.1 hu0.2.1 hu0.2.2.1 (-s))
    have hxsK : xs ∈ K := ((hmem 0 (Metric.mem_ball_self hr) (-s) ⟨by linarith, by linarith⟩ xs
      (coe_toHyperboloid_hypOfMem _)).2).mpr (by linarith)
    have hle : TauCeti.lorentzForm (xs.toHyperboloid : DeSitterAmbient n) y₀ ≤ 0 := hsupp xs hxsK θ
    rw [coe_toHyperboloid_hypOfMem, h, map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, map_neg, map_neg, hu0.2.2.1, hu0.2.1,
      Real.sinh_neg] at hle
    linarith [Real.sinh_pos_iff.mpr hs]

/-! ### 3. Spherical Normal Inverse-Function Theorem and Radial Evolution Identity -/

/-- **Spherical normal inverse-function theorem**: `Ψ (s, u, r) := (s, r • Θ (s, u))` admits a
smooth local inverse at `(t, 0, r₀)` for every `r₀ > 0`. -/
theorem exists_localInverse_sphereMap {n : ℕ}
    {Θ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanAmbient n} {t r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΘ_cd : ContDiffAt ℝ ⊤ Θ (t, 0))
    (hΘ_norm : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖Θ (t, y)‖ = 1)
    (hΘ_inj : Injective (fderiv ℝ (fun u ↦ Θ (t, u)) 0)) :
    let Ψ : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ × EuclideanAmbient n :=
      fun q ↦ (q.1.1, q.2 • Θ q.1)
    ∃ Φ : ℝ × EuclideanAmbient n → (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ,
      ContDiffAt ℝ ⊤ Φ (t, r₀ • Θ (t, 0)) ∧ Φ (t, r₀ • Θ (t, 0)) = ((t, 0), r₀) ∧
      (∀ᶠ q in 𝓝 (((t, 0), r₀) : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ), Φ (Ψ q) = q) ∧
      (∀ᶠ z in 𝓝 ((t, r₀ • Θ (t, 0)) : ℝ × EuclideanAmbient n), Ψ (Φ z) = z) := by
  intro Ψ; let Dom := (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ; let a₀ : Dom := ((t, 0), r₀)
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ a₀ :=
    (contDiffAt_fst.comp a₀ contDiffAt_fst).prodMk
      (contDiffAt_snd.smul (hΘ_cd.comp a₀ contDiffAt_fst))
  let π1 : Dom →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ ℝ
  let π11 : Dom →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp π1
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  let DΨ_lin : Dom →L[ℝ] ℝ × EuclideanAmbient n :=
    π11.prod (r₀ • ((fderiv ℝ Θ (t, 0)).comp π1) + π2.smulRight (Θ (t, 0)))
  have hΨ_deriv : HasFDerivAt Ψ DΨ_lin a₀ := π11.hasFDerivAt.prodMk
    (π2.hasFDerivAt.smul ((hΘ_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π1.hasFDerivAt))
  have hΘ0_norm : ‖Θ (t, 0)‖ = 1 := hΘ_norm.self_of_nhds
  have hΘ_orth : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪Θ (t, 0), fderiv ℝ (fun u ↦ Θ (t, u)) 0 v⟫ = 0 := fun v ↦ by
    have hsq_ev : (fun u ↦ ‖Θ (t, u)‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
      hΘ_norm.mono fun u hu ↦ by dsimp only; rw [hu, one_pow]
    have h0 : fderiv ℝ (fun u ↦ ‖Θ (t, u)‖ ^ 2) 0 = 0 := by rw [hsq_ev.fderiv_eq]; simp
    have hd : HasFDerivAt (fun u ↦ Θ (t, u)) (fderiv ℝ (fun u ↦ Θ (t, u)) 0) 0 :=
      ((hΘ_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v)
      (hd.norm_sq.fderiv.symm.trans h0)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
      nsmul_eq_mul, Nat.cast_ofNat] at hv; linarith
  have hDΨ_inj : Injective DΨ_lin := fun q₁ q₂ hq ↦ by
    set dq := q₁ - q₂
    have hdq : DΨ_lin dq = 0 := by dsimp only [dq]; rw [map_sub, hq, sub_self]
    have h1 : dq.1.1 = 0 := congrArg Prod.fst hdq
    have h2 : r₀ • fderiv ℝ Θ (t, 0) (0, dq.1.2) + dq.2 • Θ (t, 0) = 0 := by
      have h := congrArg Prod.snd hdq
      change r₀ • fderiv ℝ Θ (t, 0) dq.1 + dq.2 • Θ (t, 0) = 0 at h
      rwa [show dq.1 = (0, dq.1.2) from Prod.ext h1 rfl] at h
    have hslice : fderiv ℝ Θ (t, 0) (0, dq.1.2) = fderiv ℝ (fun u ↦ Θ (t, u)) 0 dq.1.2 := by
      have hd : HasFDerivAt (fun u ↦ Θ (t, u))
          ((fderiv ℝ Θ (t, 0)).comp ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ _))) 0 :=
        (hΘ_cd.differentiableAt (by simp)).hasFDerivAt.comp 0
          ((hasFDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))).prodMk (hasFDerivAt_id 0))
      simpa using (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n ↦ L dq.1.2)
        hd.fderiv).symm
    rw [hslice] at h2
    have h3 : dq.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪Θ (t, 0), w⟫) h2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hΘ_orth,
        real_inner_self_eq_norm_sq, hΘ0_norm, inner_zero_right] at h; linarith
    have h4 : dq.1.2 = 0 := by
      rw [h3, zero_smul, add_zero] at h2
      exact hΘ_inj ((smul_eq_zero.mp h2).resolve_left hr₀.ne' |>.trans (map_zero _).symm)
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h1 h4) h3)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ (ℝ × EuclideanAmbient n) := by
    simp only [Dom, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  let DΨ : Dom ≃L[ℝ] ℝ × EuclideanAmbient n :=
    (LinearEquiv.ofInjectiveOfFinrankEq DΨ_lin.toLinearMap hDΨ_inj hdim_eq).toContinuousLinearEquiv
  have hΨ_hasDeriv : HasFDerivAt Ψ (DΨ : Dom →L[ℝ] ℝ × EuclideanAmbient n) a₀ := hΨ_deriv
  have hleft := (hΨ_cd.hasStrictFDerivAt hΨ_hasDeriv (by simp)).eventually_left_inverse
  exact ⟨hΨ_cd.localInverse hΨ_hasDeriv (by simp), hΨ_cd.to_localInverse hΨ_hasDeriv (by simp),
    hleft.self_of_nhds, hleft,
    (hΨ_cd.hasStrictFDerivAt hΨ_hasDeriv (by simp)).eventually_right_inverse⟩

private lemma hasDerivWithinAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {I : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' I t) (hg : HasDerivWithinAt g g' I t) :
    HasDerivWithinAt (fun s ↦ (f s, g s)) (f', g') I t :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    ((hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))

/-- **Radial evolution identity** for a smooth hyperbolic variation and its polar dual graph `ρ`. -/
theorem derivWithin_rho_eq_tilt_mul_lorentzForm {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (huniq : UniqueDiffWithinAt ℝ I t₀)
    {F : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    {θ₀ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (hF_diff : DifferentiableAt ℝ F (t₀, 0)) (hu0 : u t₀ = 0)
    (hu_diff : DifferentiableWithinAt ℝ u I t₀) (hρt₀ : IsSmoothDeSitterGraph (ρ t₀))
    (hρ_diff : DifferentiableWithinAt ℝ (fun s ↦ ρ s θ₀) I t₀)
    (hF0 : F (t₀, 0) = deSitterGraphUnitNormal (ρ t₀) θ₀)
    (hFt₀_orth : ∀ v : EuclideanSpace ℝ (Fin n),
      TauCeti.lorentzForm (fderiv ℝ (fun y ↦ F (t₀, y)) 0 v)
        (deSitterCoordPt (ρ t₀ θ₀) θ₀) = 0)
    (heq : ∀ᶠ s in 𝓝[I] t₀,
      TauCeti.lorentzForm (F (s, u s)) (deSitterCoordPt (ρ s θ₀) θ₀) = 0) :
    derivWithin (fun s ↦ ρ s θ₀) I t₀ =
      deSitterTilt (ρ t₀) θ₀ *
        TauCeti.lorentzForm (derivWithin (fun s ↦ F (s, 0)) I t₀)
          (deSitterCoordPt (ρ t₀ θ₀) θ₀) := by
  have hFu : HasDerivWithinAt (fun s ↦ F (s, u s))
      (fderiv ℝ F (t₀, 0) (1, derivWithin u I t₀)) I t₀ :=
    (show HasFDerivAt F (fderiv ℝ F (t₀, 0)) (t₀, u t₀) by
      rw [hu0]; exact hF_diff.hasFDerivAt).comp_hasDerivWithinAt t₀
      (hasDerivWithinAt_prodMk (hasDerivWithinAt_id t₀ I) hu_diff.hasDerivWithinAt)
  have hds : HasDerivWithinAt (fun s ↦ deSitterCoordPt (ρ s θ₀) θ₀)
      (derivWithin (fun s ↦ ρ s θ₀) I t₀ •
        (Real.cosh (ρ t₀ θ₀), Real.sinh (ρ t₀ θ₀) • (θ₀ : EuclideanAmbient n))) I t₀ := by
    refine (hasDerivWithinAt_prodMk
      ((Real.hasDerivAt_sinh (ρ t₀ θ₀)).comp_hasDerivWithinAt t₀ hρ_diff.hasDerivWithinAt)
      (((Real.hasDerivAt_cosh (ρ t₀ θ₀)).comp_hasDerivWithinAt t₀
        hρ_diff.hasDerivWithinAt).smul_const (θ₀ : EuclideanAmbient n))).congr_deriv ?_
    refine Prod.ext (mul_comm _ _) ?_; change (Real.sinh (ρ t₀ θ₀) * _) • _ = _ • _
    rw [smul_smul, mul_comm]
  have hpair_lor : HasDerivWithinAt
      (fun s ↦ TauCeti.lorentzForm (F (s, u s)) (deSitterCoordPt (ρ s θ₀) θ₀))
      (TauCeti.lorentzForm (F (t₀, 0)) (derivWithin (fun s ↦ ρ s θ₀) I t₀ •
          (Real.cosh (ρ t₀ θ₀), Real.sinh (ρ t₀ θ₀) • (θ₀ : EuclideanAmbient n))) +
        TauCeti.lorentzForm (deSitterCoordPt (ρ t₀ θ₀) θ₀)
          (fderiv ℝ F (t₀, 0) (1, derivWithin u I t₀))) I t₀ := by
    have hcomp := (hasFDerivAt_lorentzForm_pair
      (ContinuousLinearMap.fst ℝ (DeSitterAmbient n) (DeSitterAmbient n)).hasFDerivAt
      (ContinuousLinearMap.snd ℝ (DeSitterAmbient n) (DeSitterAmbient n)).hasFDerivAt
      (y := (F (t₀, u t₀), deSitterCoordPt (ρ t₀ θ₀) θ₀))).comp_hasDerivWithinAt t₀
      (hasDerivWithinAt_prodMk hFu hds)
    exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv
      (by simp only [hu0, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'])
  have hzero : TauCeti.lorentzForm (F (t₀, 0)) (derivWithin (fun s ↦ ρ s θ₀) I t₀ •
      (Real.cosh (ρ t₀ θ₀), Real.sinh (ρ t₀ θ₀) • (θ₀ : EuclideanAmbient n))) +
      TauCeti.lorentzForm (deSitterCoordPt (ρ t₀ θ₀) θ₀)
        (fderiv ℝ F (t₀, 0) (1, derivWithin u I t₀)) = 0 := by
    have heq' : (fun s ↦ TauCeti.lorentzForm (F (s, u s)) (deSitterCoordPt (ρ s θ₀) θ₀)) =ᶠ[𝓝[I] t₀]
        fun _ ↦ (0 : ℝ) := heq
    have hd0 : derivWithin (fun s ↦ TauCeti.lorentzForm (F (s, u s))
        (deSitterCoordPt (ρ s θ₀) θ₀)) I t₀ = 0 := by
      rw [heq'.derivWithin_eq (heq.self_of_nhdsWithin ht₀)]; simp
    exact (hpair_lor.derivWithin huniq).symm.trans hd0
  have hdecomp : fderiv ℝ F (t₀, 0) (1, derivWithin u I t₀) =
      derivWithin (fun s ↦ F (s, 0)) I t₀ +
        fderiv ℝ (fun y ↦ F (t₀, y)) 0 (derivWithin u I t₀) := by
    rw [show ((1 : ℝ), derivWithin u I t₀) = ((1 : ℝ), 0) + (0, derivWithin u I t₀) by ext <;> simp,
      map_add]
    refine congrArg₂ (· + ·) ((hF_diff.hasFDerivAt.comp_hasDerivWithinAt t₀
        (hasDerivWithinAt_prodMk (hasDerivWithinAt_id t₀ I)
          (hasDerivWithinAt_const t₀ I (0 : EuclideanSpace ℝ (Fin n))))).derivWithin huniq).symm ?_
    have hd : HasFDerivAt (fun y ↦ F (t₀, y))
        ((fderiv ℝ F (t₀, 0)).comp ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ _))) 0 :=
      hF_diff.hasFDerivAt.comp 0
        ((hasFDerivAt_const t₀ (0 : EuclideanSpace ℝ (Fin n))).prodMk (hasFDerivAt_id 0))
    simpa using (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n ↦
      L (derivWithin u I t₀)) hd.fderiv).symm
  rw [hdecomp, map_smul, map_add, smul_eq_mul, hF0,
    (lorentzForm_deSitterGraphUnitNormal_coords hρt₀ θ₀).2,
    TauCeti.lorentzForm_comm _ (fderiv ℝ _ _ _), hFt₀_orth, add_zero,
    TauCeti.lorentzForm_comm (deSitterCoordPt (ρ t₀ θ₀) θ₀)] at hzero
  have htilt_ne := (deSitterTilt_pos_of_smooth hρt₀ θ₀).ne'
  field_simp [htilt_ne] at hzero ⊢; linarith

end PaperLib.SpaceForm
