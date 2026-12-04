module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Normal-Coordinate Polar Area Density Expansion and Uniform Sphere Second Moments

Second-order normal-coordinate Taylor expansions for the Riemannian volume Jacobian
`|det d(exp_p)_v|` and radial area density `𝒜_p(u, r) = r^(n - 1) |det d(exp_p)_{r u}|`,
isotropic second-moment covariance identities for the normalized uniform measure on unit spheres
and linear subspaces, and concrete round-sphere versus Euclidean witnesses (Lee, *Introduction to
Riemannian Manifolds*, 2nd ed., Ch. 5 & 10; Chavel, *Riemannian Geometry*, 2nd ed., Ch. III).

## Main declarations

- `RiemannianGeometry.normDet_mfderiv_riemannianExp_sq_taylor`: second-order Taylor expansion
  `|det d(exp_p)_v|² = 1 - (1 / 3) Ric_p(v, v) + O(‖v‖³)` as `v → 0`.
- `RiemannianGeometry.normDet_mfderiv_riemannianExp_taylor`: second-order Taylor expansion
  `|det d(exp_p)_v| = 1 - (1 / 6) Ric_p(v, v) + O(‖v‖³)` as `v → 0`.
- `RiemannianGeometry.exists_normDet_mfderiv_riemannianExp_sub_ricci_le`: uniform radial Jacobian
  bound `||det d(exp_p)_{r u}| - (1 - (1 / 6) Ric_p(u, u) r²)| ≤ C r³` for unit `u`.
- `RiemannianGeometry.exists_radialAreaDensity_expansion`: uniform radial area density expansion
  `|𝒜_p(u, r) - r^(n - 1) (1 - (1 / 6) Ric_p(u, u) r²)| ≤ C r^(n + 2)` in dimension `n ≥ 1`.
- `RiemannianGeometry.integral_inner_mul_inner_uniformSphereMeasure`: uniform sphere covariance
  `∫_{S(V)} ⟪u, a⟫ ⟪u, b⟫ dσ = (1 / dim V) ⟪a, b⟫` on finite-dimensional inner product spaces.
- `RiemannianGeometry.integral_inner_mul_inner_uniformSphereMeasure_submodule`: subspace uniform
  sphere covariance `(1 / dim T) ⟪proj_T a, proj_T b⟫`.
- `RiemannianGeometry.sphere_two_radialAreaDensity_witness`,
  `RiemannianGeometry.euclidean_two_radialAreaDensity_witness`,
  `RiemannianGeometry.uniformSphereMeasure_inner_euclidean_three_witness`: non-vacuity and
  sharpness witnesses on round `S²`, flat `ℝ²`, and `ℝ³`.

## Source correspondence

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018 (Ch. 5 & 10).
- I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge Univ. Press, 2006
  (Ch. III).
-/

public section

open Asymptotics Bundle CovariantDerivative Filter Function InnerProductSpace Manifold
  MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Second-order normal-coordinate volume Jacobian and radial area density -/

section MatrixAdjugateSmooth

open scoped Matrix.Norms.Operator

private def rowsToMatrixCLM (ι : Type*) :
    (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ where
  toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
  cont := by
    simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      Matrix.coe_ofLinearEquiv, id_eq] using
      (continuous_id : Continuous (fun M : ι → ι → ℝ ↦ M)).matrixOf

private theorem rowsToMatrixCLM_apply {ι : Type*} (M : ι → ι → ℝ) :
    rowsToMatrixCLM ι M = Matrix.of M := by
  simpa only [rowsToMatrixCLM, LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
    congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M

private def matrixEntryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

private theorem matrixEntryCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (A : Matrix ι ι ℝ) : matrixEntryCLM i j A = A i j := rfl

private theorem contDiff_matrix_adjugate (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  classical
  have hfun : (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun A ↦ rowsToMatrixCLM ι (fun i j ↦
        (rowsToMatrixCLM ι (fun r c ↦ if r = j then (if c = i then (1 : ℝ) else 0) else
          matrixEntryCLM r c A)).det) := by
    funext A
    rw [rowsToMatrixCLM_apply]
    ext i j
    rw [Matrix.of_apply, Matrix.adjugate_apply]
    congr 1
    rw [rowsToMatrixCLM_apply]
    ext r c
    rw [Matrix.of_apply, Matrix.updateRow_apply]
    by_cases hr : r = j <;> simp [hr, Pi.single_apply, matrixEntryCLM_apply]
  rw [hfun]
  refine (rowsToMatrixCLM ι).contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_)
  refine Matrix.contDiff_det.comp ((rowsToMatrixCLM ι).contDiff.comp ?_)
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun c ↦ ?_
  by_cases hr : r = j
  · simp only [hr, ite_true]
    exact contDiff_const
  · simp only [hr, ite_false]
    exact (matrixEntryCLM r c).contDiff

end MatrixAdjugateSmooth

private theorem hasDerivAt_pi_of_forall {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E} {s : ℝ}
    (h : ∀ i : ι, HasDerivAt (fun t ↦ f t i) (f' i) s) :
    HasDerivAt f f' s := by
  have := Fintype.ofFinite ι
  rw [hasDerivAt_iff_hasFDerivAt,
    show ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) from
      by ext c; simp]
  exact hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt

section NormalDensityExpansion

open scoped Matrix.Norms.Operator

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private theorem ricciTensor_norm_bound (p : M) :
    ∃ M_R ≥ 0, ∀ v : TangentSpace I p,
      |(CovariantDerivative.leviCivitaConnection I M).ricciTensor p v v| ≤ M_R * ‖v‖ ^ 2 := by
  let Ric := (CovariantDerivative.leviCivitaConnection I M).ricciTensor p
  let Ric₁ : TangentSpace I p →ₗ[ℝ] (TangentSpace I p →L[ℝ] ℝ) :=
    { toFun := fun x ↦ (Ric x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp [Ric]
      map_smul' := fun c x ↦ by ext z; simp [Ric] }
  let B : TangentSpace I p →L[ℝ] (TangentSpace I p →L[ℝ] ℝ) := Ric₁.toContinuousLinearMap
  refine ⟨‖B‖, norm_nonneg B, fun v ↦ ?_⟩
  have heq : Ric v v = B v v := rfl
  rw [heq, ← Real.norm_eq_abs]
  calc ‖B v v‖ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
    _ ≤ (‖B‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg v)
    _ = ‖B‖ * ‖v‖ ^ 2 := by ring

/-- **Second-order Taylor expansion of the squared normal-coordinate volume Jacobian.** At any
point `p` of a boundaryless smooth Riemannian manifold, the squared Jacobian determinant
`v ↦ |det d(exp_p)_v|²` on `T_p M` satisfies
`|det d(exp_p)_v|² = 1 - (1 / 3) Ric_p(v, v) + O(‖v‖³)` as `v → 0`. -/
theorem normDet_mfderiv_riemannianExp_sq_taylor (p : M) :
    (fun v : TangentSpace I p ↦
        (LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I p) I
            (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap) ^ 2 -
        (1 - (1 / 3 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p v v))
      =O[𝓝 (0 : TangentSpace I p)] fun v ↦ ‖v‖ ^ 3 := by
  classical
  let ι := Fin (Module.finrank ℝ (TangentSpace I p))
  let b : OrthonormalBasis ι ℝ (TangentSpace I p) := stdOrthonormalBasis ℝ (TangentSpace I p)
  let Pij : ι → ι → TangentSpace I p → ℝ :=
    fun i j v ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M p v (b i) (b j)
  let D : TangentSpace I p → ℝ := fun v ↦ (Matrix.of fun i j ↦ Pij i j v).det
  have hD_eq (v : TangentSpace I p) :
      (LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I p) I
          (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap) ^ 2 = D v := by
    have hsq := LinearMap.normDet_sq_eq_det_gram
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [hsq]
    congr 1
    ext i j
    simp only [Matrix.gram_apply, Matrix.of_apply, Pij,
      TauCeti.Manifold.riemannianExpPullbackMetric_apply]
    rfl
  have hPij_cd (i j : ι) : ContDiffAt ℝ 3 (Pij i j) 0 :=
    ((TauCeti.Manifold.contDiffAt_riemannianExpPullbackMetric (I := I) p).clm_apply
      contDiffAt_const |>.clm_apply contDiffAt_const).of_le (by simp)
  have hfPij0 (i j : ι) : fderiv ℝ (Pij i j) 0 = 0 := by
    have h :=
      ((TauCeti.Manifold.contDiffAt_riemannianExpPullbackMetric (I := I) p).differentiableAt
        (by simp)).hasFDerivAt
    rw [TauCeti.Manifold.fderiv_riemannianExpPullbackMetric_zero] at h
    have h2 := (h.clm_apply (hasFDerivAt_const (b i) 0)).clm_apply (hasFDerivAt_const (b j) 0)
    simpa [Pij] using h2.fderiv
  let T : Equiv.Perm ι → TangentSpace I p → ℝ := fun σ v ↦ ∏ i : ι, Pij (σ i) i v
  have hprod_cd (σ : Equiv.Perm ι) (s : Finset ι) :
      ContDiffAt ℝ 3 (fun v ↦ ∏ i ∈ s, Pij (σ i) i v) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hPij_cd (σ a) a).mul ih
  have hT_cd (σ : Equiv.Perm ι) : ContDiffAt ℝ 3 (T σ) 0 := hprod_cd σ Finset.univ
  have hfT0 (σ : Equiv.Perm ι) : fderiv ℝ (T σ) 0 = 0 := by
    suffices h : ∀ s : Finset ι,
        fderiv ℝ (fun v ↦ ∏ i ∈ s, Pij (σ i) i v) 0 = (0 : TangentSpace I p →L[ℝ] ℝ) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfa : HasFDerivAt (fun v ↦ Pij (σ a) a v) (0 : TangentSpace I p →L[ℝ] ℝ) 0 := by
        rw [← hfPij0 (σ a) a]
        exact ((hPij_cd (σ a) a).differentiableAt (by simp)).hasFDerivAt
      have hfs : HasFDerivAt (fun v ↦ ∏ i ∈ s, Pij (σ i) i v)
          (0 : TangentSpace I p →L[ℝ] ℝ) 0 := by
        rw [← ih]
        exact ((hprod_cd σ s).differentiableAt (by norm_num)).hasFDerivAt
      have hmul := hfa.mul hfs
      simp only [smul_zero, add_zero] at hmul
      simpa [Finset.prod_insert ha, Pi.mul_def] using hmul.fderiv
  have hD_rew : D = fun v ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • T σ v :=
    funext fun v ↦ Matrix.det_apply (Matrix.of fun i j ↦ Pij i j v)
  have hD_cd : ContDiffAt ℝ 3 D 0 := by
    rw [hD_rew]
    exact ContDiffAt.sum fun σ _ ↦ (hT_cd σ).const_smul _
  have hD0 : D 0 = 1 := by
    have hmat : Matrix.of (fun i j ↦ Pij i j 0) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Pij, TauCeti.Manifold.riemannianExpPullbackMetric_zero,
        Matrix.one_apply]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    simp [D, hmat]
  have hfD0 : fderiv ℝ D 0 = 0 := by
    rw [hD_rew, ← Finset.sum_fn,
      fderiv_sum fun σ _ ↦ ((hT_cd σ).const_smul _).differentiableAt (by decide)]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hsm : (fun y ↦ (Equiv.Perm.sign σ : ℤ) • T σ y) = (Equiv.Perm.sign σ : ℤ) • T σ := rfl
    rw [hsm, fderiv_const_smul ((hT_cd σ).differentiableAt (by decide)), hfT0 σ, smul_zero]
  have hf2D0 (v : TangentSpace I p) :
      fderiv ℝ (fderiv ℝ D) 0 v v =
        -(2 / 3 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p v v := by
    have hline_D : deriv (deriv fun s : ℝ ↦ D (s • v)) 0 = fderiv ℝ (fderiv ℝ D) 0 v v := by
      have hD2 : ContDiffAt ℝ 2 D (0 + (0 : ℝ) • v) := by
        simpa only [zero_add, zero_smul] using hD_cd.of_le (by norm_num)
      simpa only [zero_add, zero_smul] using ContDiffAt.deriv_deriv_comp_add_smul hD2
    let q : ℝ → ι → ι → ℝ := fun s i j ↦ Pij i j (s • v)
    let Q : ℝ → Matrix ι ι ℝ := fun s ↦ rowsToMatrixCLM ι (q s)
    let q' : ℝ → ι → ι → ℝ := fun s i j ↦ deriv (fun r ↦ q r i j) s
    let Q' : ℝ → Matrix ι ι ℝ := fun s ↦ rowsToMatrixCLM ι (q' s)
    have ht : Tendsto (fun s : ℝ ↦ s • v) (𝓝 (0 : ℝ)) (𝓝 (0 : TangentSpace I p)) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)
    have hq_ev (i j : ι) : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (fun r ↦ q r i j) s := by
      filter_upwards [ht.eventually ((hPij_cd i j).eventually (by simp))] with s hs
      exact (hs.differentiableAt (by simp)).comp s (differentiableAt_id.smul_const v)
    have hq_all : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : ι, DifferentiableAt ℝ (fun r ↦ q r i j) s :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hq_ev i j
    have hq_diff_0 : DifferentiableAt ℝ q 0 :=
      differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
        (hq_ev i j).self_of_nhds
    have hQ0 : Q 0 = 1 := by
      rw [show Q 0 = Matrix.of (q 0) from rowsToMatrixCLM_apply (q 0)]
      ext i j
      simp only [Matrix.of_apply, q, zero_smul, Pij,
        TauCeti.Manifold.riemannianExpPullbackMetric_zero, Matrix.one_apply]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    have hq'0 (i j : ι) : q' 0 i j = 0 := by
      have h1 : HasFDerivAt (Pij i j) (fderiv ℝ (Pij i j) 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact ((hPij_cd i j).differentiableAt (by simp)).hasFDerivAt
      have hd : deriv (fun r : ℝ ↦ Pij i j (r • v)) 0 = fderiv ℝ (Pij i j) 0 v := by
        simpa [Function.comp_def] using
          (h1.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)).deriv
      simpa [q', q, hfPij0 i j] using hd
    have hQ'0 : Q' 0 = 0 := by
      have hq0_eq : q' 0 = 0 := by ext i j; exact hq'0 i j
      simp [Q', hq0_eq]
    have hq2_d0 (i j : ι) : HasDerivAt (fun s ↦ q' s i j) (deriv (fun s ↦ q' s i j) 0) 0 := by
      have h2 : DifferentiableAt ℝ (fderiv ℝ (Pij i j)) (0 + (0 : ℝ) • v) := by
        simpa only [zero_add, zero_smul] using
          ((hPij_cd i j).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hev : ∀ᶠ z in 𝓝 (0 + (0 : ℝ) • v), DifferentiableAt ℝ (Pij i j) z := by
        rw [zero_add, zero_smul]
        exact ((hPij_cd i j).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
      have hd := h2.hasDerivAt_deriv_comp_add_smul hev
      simp only [zero_add, zero_smul] at hd
      exact hd.differentiableAt.hasDerivAt
    have hQ'2 : HasDerivAt Q' (rowsToMatrixCLM ι (fun i j ↦ deriv (fun s ↦ q' s i j) 0)) 0 := by
      have hq'2 : HasDerivAt q' (fun i j ↦ deriv (fun s ↦ q' s i j) 0) 0 :=
        hasDerivAt_pi_of_forall fun i ↦ hasDerivAt_pi_of_forall fun j ↦ hq2_d0 i j
      exact (rowsToMatrixCLM ι).hasFDerivAt.comp_hasDerivAt 0 hq'2
    have hdet_ev : deriv (fun s : ℝ ↦ D (s • v)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ Matrix.trace ((Q s).adjugate * Q' s) := by
      filter_upwards [hq_all] with s hs
      have hq_s : HasDerivAt q (q' s) s :=
        hasDerivAt_pi_of_forall fun i ↦ hasDerivAt_pi_of_forall fun j ↦ (hs i j).hasDerivAt
      have hQs : HasDerivAt Q (Q' s) s := (rowsToMatrixCLM ι).hasFDerivAt.comp_hasDerivAt s hq_s
      have hdet_s : HasDerivAt (fun r : ℝ ↦ (Q r).det)
          (fderiv ℝ Matrix.det (Q s) (Q' s)) s :=
        (Matrix.differentiable_det (Q s)).hasFDerivAt.comp_hasDerivAt s hQs
      have hDeq_line : (fun r : ℝ ↦ D (r • v)) = fun r : ℝ ↦ (Q r).det := by
        funext r
        simp only [D, Q, rowsToMatrixCLM_apply, q]
      rw [hDeq_line, hdet_s.deriv, Matrix.fderiv_det_apply_adjugate]
    have hadj_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (Q s).adjugate) 0 :=
      ((contDiff_matrix_adjugate ι).differentiable (by simp) (Q 0)).comp 0
        ((rowsToMatrixCLM ι).differentiableAt.comp 0 hq_diff_0)
    have hmul_d : HasDerivAt (fun s : ℝ ↦ (Q s).adjugate * Q' s)
        (rowsToMatrixCLM ι (fun i j ↦ deriv (fun s ↦ q' s i j) 0)) 0 := by
      have hm := hadj_diff.hasDerivAt.mul hQ'2
      rw [hQ'0, mul_zero, zero_add, hQ0, Matrix.adjugate_one, one_mul] at hm
      exact hm
    let traceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
      ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩
    have htr_d : HasDerivAt (fun s : ℝ ↦ Matrix.trace ((Q s).adjugate * Q' s))
        (Matrix.trace (rowsToMatrixCLM ι (fun i j ↦ deriv (fun s ↦ q' s i j) 0))) 0 :=
      traceCLM.hasFDerivAt.comp_hasDerivAt 0 hmul_d
    have htr_eq : deriv (deriv fun s : ℝ ↦ D (s • v)) 0 =
        ∑ i : ι, deriv (fun s ↦ q' s i i) 0 := by
      rw [(htr_d.congr_of_eventuallyEq hdet_ev).deriv, rowsToMatrixCLM_apply, Matrix.trace]
      rfl
    have hcurv (i : ι) : deriv (fun s ↦ q' s i i) 0 =
        -(2 / 3 : ℝ) *
          inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p
            (b i) v v) (b i) := by
      simpa only [q', q, Pij, TauCeti.Manifold.riemannianExpPullbackMetric_apply] using
        TauCeti.Manifold.deriv_deriv_inner_mfderiv_riemannianExp_zero (I := I) p v (b i) (b i)
    rw [← hline_D, htr_eq]
    simp_rw [hcurv, ← Finset.mul_sum]
    rw [(CovariantDerivative.leviCivitaConnection I M).ricciTensor_eq_sum_inner p b v v]
    refine congrArg (-(2 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact real_inner_comm _ _
  have htaylor := hD_cd.isBigO_sub_taylor_two
  simp only [sub_zero, hD0, hfD0, zero_apply, hf2D0, smul_eq_mul] at htaylor
  refine htaylor.congr' (Eventually.of_forall fun v ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hD_eq v]
  ring

/-- **Second-order Taylor expansion of the normal-coordinate volume Jacobian.** At any point `p`
of a boundaryless smooth Riemannian manifold, the Jacobian determinant `v ↦ |det d(exp_p)_v|` on
`T_p M` satisfies `|det d(exp_p)_v| = 1 - (1 / 6) Ric_p(v, v) + O(‖v‖³)` as `v → 0`. -/
theorem normDet_mfderiv_riemannianExp_taylor (p : M) :
    (fun v : TangentSpace I p ↦
        LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap -
        (1 - (1 / 6 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p v v))
      =O[𝓝 (0 : TangentSpace I p)] fun v ↦ ‖v‖ ^ 3 := by
  obtain ⟨M_R, hMR, hRic_le⟩ := ricciTensor_norm_bound (I := I) p
  obtain ⟨C₁, hC₁, hsq_ev⟩ :=
    Asymptotics.isBigO_iff'.mp (normDet_mfderiv_riemannianExp_sq_taylor (I := I) p)
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hsq_ev
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsq_ev
  let r₁ : ℝ := min (min r₀ 1) (1 / Real.sqrt (M_R + 1))
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min hr₀ zero_lt_one) (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  rw [Asymptotics.isBigO_iff']
  refine ⟨2 * (C₁ + (1 / 36 : ℝ) * M_R ^ 2), by positivity, ?_⟩
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨r₁, hr₁, fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ < r₁ := by simpa [dist_zero_right] using Metric.mem_ball.mp hv
  have hv_r₀ : v ∈ Metric.ball 0 r₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hv_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv_one : ‖v‖ ≤ 1 :=
    (hv_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hv_ric : ‖v‖ ≤ 1 / Real.sqrt (M_R + 1) :=
    (hv_norm.trans_le (min_le_right _ _)).le
  let J := LinearMap.normDet
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v).toLinearMap
  let Ric := (CovariantDerivative.leviCivitaConnection I M).ricciTensor p v v
  let A := 1 - (1 / 6 : ℝ) * Ric
  have hRic_small : |Ric| ≤ 1 := by
    calc |Ric| ≤ M_R * ‖v‖ ^ 2 := hRic_le v
      _ ≤ (M_R + 1) * (1 / Real.sqrt (M_R + 1)) ^ 2 := by
        refine mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg v) hv_ric 2)
          (sq_nonneg _) (by linarith)
      _ = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        field_simp [(by linarith : M_R + 1 ≠ 0)]
  have hA_ge : (1 / 2 : ℝ) ≤ A := by
    have h1 := (abs_le.mp hRic_small).2
    dsimp only [A]
    linarith
  have hJ_nn : 0 ≤ J := LinearMap.normDet_nonneg _
  have hsum_ge : (1 / 2 : ℝ) ≤ J + A := by linarith
  have hsq_err : |J ^ 2 - (1 - (1 / 3 : ℝ) * Ric)| ≤ C₁ * ‖v‖ ^ 3 := hball v hv_r₀
  have hRic_sq : |(1 / 36 : ℝ) * Ric ^ 2| ≤ (1 / 36 : ℝ) * M_R ^ 2 * ‖v‖ ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36), abs_pow]
    have h4 : ‖v‖ ^ 4 ≤ ‖v‖ ^ 3 := by
      calc ‖v‖ ^ 4 = ‖v‖ ^ 3 * ‖v‖ := by ring
        _ ≤ ‖v‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hv_one (by positivity)
        _ = ‖v‖ ^ 3 := mul_one _
    calc (1 / 36 : ℝ) * |Ric| ^ 2 ≤ (1 / 36 : ℝ) * (M_R * ‖v‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg Ric) (hRic_le v) 2) (by norm_num)
      _ = (1 / 36 : ℝ) * M_R ^ 2 * ‖v‖ ^ 4 := by ring
      _ ≤ (1 / 36 : ℝ) * M_R ^ 2 * ‖v‖ ^ 3 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiff_sq : |J ^ 2 - A ^ 2| ≤ (C₁ + (1 / 36 : ℝ) * M_R ^ 2) * ‖v‖ ^ 3 := by
    have hid : J ^ 2 - A ^ 2 = (J ^ 2 - (1 - (1 / 3 : ℝ) * Ric)) - (1 / 36 : ℝ) * Ric ^ 2 := by
      dsimp only [A]
      ring
    rw [hid]
    calc |(J ^ 2 - (1 - (1 / 3 : ℝ) * Ric)) - (1 / 36 : ℝ) * Ric ^ 2|
        ≤ |J ^ 2 - (1 - (1 / 3 : ℝ) * Ric)| + |(1 / 36 : ℝ) * Ric ^ 2| := abs_sub _ _
      _ ≤ C₁ * ‖v‖ ^ 3 + (1 / 36 : ℝ) * M_R ^ 2 * ‖v‖ ^ 3 := add_le_add hsq_err hRic_sq
      _ = (C₁ + (1 / 36 : ℝ) * M_R ^ 2) * ‖v‖ ^ 3 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  have hprod : (1 / 2 : ℝ) * |J - A| ≤ |J ^ 2 - A ^ 2| := by
    calc (1 / 2 : ℝ) * |J - A| ≤ (J + A) * |J - A| :=
          mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
      _ = |J + A| * |J - A| := by rw [abs_of_pos (show 0 < J + A by linarith)]
      _ = |(J + A) * (J - A)| := (abs_mul _ _).symm
      _ = |J ^ 2 - A ^ 2| := by congr 1; ring
  linarith [hprod.trans hdiff_sq]

/-- **Uniform radial volume Jacobian expansion.** At any point `p` of a boundaryless smooth
Riemannian manifold, there exist a radius `r₀ > 0` and a constant `C ≥ 0` such that for every
unit tangent vector `u ∈ T_p M` and every `r ∈ [0, r₀)`,
`||det d(exp_p)_{r u}| - (1 - (1 / 6) Ric_p(u, u) r²)| ≤ C r³`. -/
theorem exists_normDet_mfderiv_riemannianExp_sub_ricci_le (p : M) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ r : ℝ, 0 ≤ r → r < r₀ →
      |LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p)
            (r • u)).toLinearMap -
        (1 - (1 / 6 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p u u *
          r ^ 2)| ≤ C * r ^ 3 := by
  obtain ⟨C, hC, hev⟩ :=
    Asymptotics.isBigO_iff'.mp (normDet_mfderiv_riemannianExp_taylor (I := I) p)
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hev
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r₀, hr₀, C, hC.le, fun u hu r hr0 hrr₀ ↦ ?_⟩
  have hru_mem : r • u ∈ Metric.ball (0 : TangentSpace I p) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0, hu, mul_one]
    exact hrr₀
  have h := hball (r • u) hru_mem
  have hric : (CovariantDerivative.leviCivitaConnection I M).ricciTensor p (r • u) (r • u) =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor p u u * r ^ 2 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hnorm : ‖r • u‖ ^ 3 = r ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hr0, hu, mul_one]
  rwa [hric, hnorm, ← mul_assoc] at h

end NormalDensityExpansion

section RadialAreaDensity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Uniform radial area density expansion.** At any point `p` of a boundaryless smooth
Riemannian manifold of dimension `n ≥ 1`, there exist a radius `r₀ > 0` and a constant `C ≥ 0`
such that for every unit tangent vector `u ∈ T_p M` and every `r ∈ [0, r₀)`,
`|𝒜_p(u, r) - r^(n - 1) (1 - (1 / 6) Ric_p(u, u) r²)| ≤ C r^(n + 2)`. -/
theorem exists_radialAreaDensity_expansion (hdim : 1 ≤ Module.finrank ℝ E) (p : M) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ r : ℝ, 0 ≤ r → r < r₀ →
      |TauCeti.Manifold.radialAreaDensity I M p u r -
        r ^ (Module.finrank ℝ E - 1) *
          (1 - (1 / 6 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p u u *
            r ^ 2)| ≤ C * r ^ (Module.finrank ℝ E + 2) := by
  obtain ⟨r₀, hr₀, C, hC, hjac⟩ := exists_normDet_mfderiv_riemannianExp_sub_ricci_le (I := I) p
  refine ⟨r₀, hr₀, C, hC, fun u hu r hr0 hrr₀ ↦ ?_⟩
  rw [TauCeti.Manifold.radialAreaDensity_def, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg hr0 _)]
  calc r ^ (Module.finrank ℝ E - 1) *
        |LinearMap.normDet
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p)
              (r • u)).toLinearMap -
          (1 - (1 / 6 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).ricciTensor p u u *
            r ^ 2)|
      ≤ r ^ (Module.finrank ℝ E - 1) * (C * r ^ 3) :=
        mul_le_mul_of_nonneg_left (hjac u hu r hr0 hrr₀) (pow_nonneg hr0 _)
    _ = C * (r ^ (Module.finrank ℝ E - 1) * r ^ 3) := by ring
    _ = C * r ^ (Module.finrank ℝ E + 2) := by
        rw [← pow_add, show Module.finrank ℝ E - 1 + 3 = Module.finrank ℝ E + 2 by omega]

end RadialAreaDensity

/-! ### 2. Uniform sphere second-moment covariance on inner product spaces -/

section UniformSphereCovariance

private theorem integral_coord_mul_coord_uniformSphereMeasure_eq_zero {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≠ j) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) i * (x : EuclideanSpace ℝ (Fin (d + 1))) j
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let R := PaperLib.Geometry.Riemannian.coordReflectionSphereIsometry (d := d) i
  have hmp : MeasurePreserving R μ μ :=
    (PaperLib.Geometry.Riemannian.isometry_reflection_coord_sphere (d := d) i).2.2.1
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun x ↦ (x : EuclideanSpace ℝ (Fin (d + 1))) i * (x : EuclideanSpace ℝ (Fin (d + 1))) j
  have hcomp : ∫ x, g (R x) ∂μ = ∫ x, g x ∂μ :=
    hmp.integral_comp R.toDiffeomorph.toHomeomorph.measurableEmbedding g
  have hneg : (fun x ↦ g (R x)) = fun x ↦ -g x := by
    funext x
    have hi : ((R x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))) i = -(x : EuclideanSpace ℝ (Fin (d + 1))) i := by
      simp [R]
    have hj : ((R x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))) j = (x : EuclideanSpace ℝ (Fin (d + 1))) j := by
      simp [R, hij.symm]
    simp only [g]
    rw [hi, hj]
    ring
  rw [hneg, integral_neg] at hcomp
  linarith

/-- **Uniform sphere second-moment covariance.** On any finite-dimensional real inner product
space `V` with `dim V ≥ 1` and for any `a, b ∈ V`, the expectation of `⟪u, a⟫ ⟪u, b⟫` with respect
to the normalized uniform sphere measure on the unit sphere of `V` equals `(1 / dim V) ⟪a, b⟫`. -/
theorem integral_inner_mul_inner_uniformSphereMeasure
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : 1 ≤ Module.finrank ℝ V) (a b : V) :
    ∫ u : Metric.sphere (0 : V) 1, ⟪(u : V), a⟫_ℝ * ⟪(u : V), b⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure V =
      (1 / (Module.finrank ℝ V : ℝ)) * ⟪a, b⟫_ℝ := by
  let d : ℕ := Module.finrank ℝ V - 1
  have hd_eq : Module.finrank ℝ V = d + 1 := by omega
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hd_eq)).repr
  let φ : Metric.sphere (0 : V) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Subtype.map e (fun _ hx ↦ by simpa using hx)
  have hφ_meas : Measurable φ := e.continuous.measurable.subtype_map _
  have hmap := e.map_uniformSphereMeasure
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun y ↦ ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), e a⟫_ℝ *
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), e b⟫_ℝ
  have hg_cont : Continuous g :=
    ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))
  have hpull : ∫ u : Metric.sphere (0 : V) 1, ⟪(u : V), a⟫_ℝ * ⟪(u : V), b⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure V =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hg_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hφu : ((φ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))) = e (u : V) := rfl
    simp only [g, hφu, e.inner_map_map]
  rw [hpull]
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hint_coord (i j : Fin (d + 1)) :
      Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (y : EuclideanSpace ℝ (Fin (d + 1))) i * (y : EuclideanSpace ℝ (Fin (d + 1))) j) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ ?_)
    have hy1 : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hci : |(y : EuclideanSpace ℝ (Fin (d + 1))) i| ≤ 1 := by
      simpa [Real.norm_eq_abs, hy1] using PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin (d + 1))) i
    have hcj : |(y : EuclideanSpace ℝ (Fin (d + 1))) j| ≤ 1 := by
      simpa [Real.norm_eq_abs, hy1] using PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin (d + 1))) j
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg ((y : EuclideanSpace ℝ (Fin (d + 1))) i),
      abs_nonneg ((y : EuclideanSpace ℝ (Fin (d + 1))) j)]
  have hexpand : g = fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (e a i * e b j) *
          ((y : EuclideanSpace ℝ (Fin (d + 1))) i * (y : EuclideanSpace ℝ (Fin (d + 1))) j) := by
    funext y
    simp only [g, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint_coord i j).const_mul _)]
  have hsum : (∑ i : Fin (d + 1), ∫ y, ∑ j : Fin (d + 1),
        (e a i * e b j) *
          ((y : EuclideanSpace ℝ (Fin (d + 1))) i * (y : EuclideanSpace ℝ (Fin (d + 1))) j) ∂μ) =
      ∑ i : Fin (d + 1), (e a i * e b i) * (1 / ((d : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ (hint_coord i j).const_mul _)]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      rw [integral_const_mul,
        integral_coord_mul_coord_uniformSphereMeasure_eq_zero hji.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
    · rw [integral_const_mul]
      congr 1
      have hsq := PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure (d := d) i
      simpa only [sq] using hsq
  rw [hsum, ← Finset.sum_mul, mul_comm _ (1 / ((d : ℝ) + 1))]
  congr 1
  · rw [hd_eq]
    push_cast
    rfl
  · rw [← e.inner_map_map a b, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Subspace uniform sphere second-moment covariance.** For any submodule `T` of a
finite-dimensional real inner product space `F` with `dim T ≥ 1` and any `a, b ∈ F`, the
expectation of `⟪u, a⟫ ⟪u, b⟫` over the unit sphere of `T` equals
`(1 / dim T) ⟪proj_T a, proj_T b⟫`. -/
theorem integral_inner_mul_inner_uniformSphereMeasure_submodule
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : Submodule ℝ F) [MeasurableSpace T] [BorelSpace T]
    (hdim : 1 ≤ Module.finrank ℝ T) (a b : F) :
    ∫ u : Metric.sphere (0 : T) 1, ⟪((u : T) : F), a⟫_ℝ * ⟪((u : T) : F), b⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure T =
      (1 / (Module.finrank ℝ T : ℝ)) * ⟪T.starProjection a, T.starProjection b⟫_ℝ := by
  have heq : (fun u : Metric.sphere (0 : T) 1 ↦ ⟪((u : T) : F), a⟫_ℝ * ⟪((u : T) : F), b⟫_ℝ) =
      fun u : Metric.sphere (0 : T) 1 ↦
        ⟪(u : T), T.orthogonalProjectionOnto a⟫_ℝ * ⟪(u : T), T.orthogonalProjectionOnto b⟫_ℝ := by
    funext u
    rw [T.inner_orthogonalProjectionOnto_eq_of_mem_left (u : T) a,
      T.inner_orthogonalProjectionOnto_eq_of_mem_left (u : T) b]
  rw [heq, integral_inner_mul_inner_uniformSphereMeasure hdim]
  rfl

end UniformSphereCovariance

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Round `S²` curvature and radial area density witness.** At a point `p ∈ S²` and a unit
tangent vector `u ∈ T_p S²`, the Ricci curvature satisfies `Ric_p(u, u) = 1 > 0`, giving the
strictly negative quadratic area defect `-1 / 6 < 0` in
`|𝒜_p(u, r) - r (1 - r² / 6)| ≤ C r⁴`. -/
theorem sphere_two_radialAreaDensity_witness :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (u : TangentSpace (𝓡 2) p),
      ‖u‖ = 1 ∧
      (CovariantDerivative.leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor p u u = 1 ∧
      -(1 / 6 : ℝ) * (CovariantDerivative.leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor p u u < 0 ∧
      ∃ r₀ > 0, ∃ C ≥ 0, ∀ r : ℝ, 0 ≤ r → r < r₀ →
        |TauCeti.Manifold.radialAreaDensity (𝓡 2)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p u r -
          r * (1 - (1 / 6 : ℝ) * r ^ 2)| ≤ C * r ^ 4 := by
  let S₂ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let p : S₂ := ⟨EuclideanSpace.single 2 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_orth : e₀ ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [p, e₀, EuclideanSpace.inner_single_left]
  let u : TangentSpace (𝓡 2) p := (TauCeti.sphereTangentEquiv p).symm ⟨e₀, he₀_orth⟩
  have hu : ‖u‖ = 1 := by
    simp [u, e₀]
  have hric : (CovariantDerivative.leviCivitaConnection (𝓡 2) S₂).ricciTensor p u u = 1 := by
    rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, hu]
    norm_num
  refine ⟨p, u, hu, hric, by rw [hric]; norm_num, ?_⟩
  obtain ⟨r₀, hr₀, C, hC, hexp⟩ :=
    exists_radialAreaDensity_expansion (I := 𝓡 2) (M := S₂) (by simp) p
  refine ⟨r₀, hr₀, C, hC, fun r hr0 hrr₀ ↦ ?_⟩
  have h := hexp u hu r hr0 hrr₀
  simpa only [S₂, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, Nat.reduceAdd, hric,
    mul_one] using h

/-- **Flat `ℝ²` curvature and radial area density witness.** On `EuclideanSpace ℝ (Fin 2)` with
the standard Euclidean metric, the Ricci tensor vanishes identically and the radial area density
equals `r` identically for all `r` (zero quadratic defect). -/
theorem euclidean_two_radialAreaDensity_witness
    (p : EuclideanSpace ℝ (Fin 2)) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
    (r : ℝ) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).ricciTensor p u u = 0 ∧
    TauCeti.Manifold.radialAreaDensity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) p u r = r := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
    rfl
  · rw [TauCeti.Manifold.radialAreaDensity_def]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one]
    let L : TangentSpace 𝓘(ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) (r • u) →ₗᵢ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) p (r • u)) :=
      { toLinearMap := (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) p) (r • u)).toLinearMap
        norm_map' := fun w ↦ by
          have hm : mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
              𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                (EuclideanSpace ℝ (Fin 2)) p) (r • u) w =
              NormedSpace.fromTangentSpace p
                (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :=
            TauCeti.Manifold.mfderiv_riemannianExp_apply_model_space
              (F := EuclideanSpace ℝ (Fin 2)) p (r • u) w
          change ‖mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) p) (r • u) w‖ = ‖w‖
          rw [norm_tangentSpace_vectorSpace, hm]
          symm
          rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
          rfl }
    change r * L.toLinearMap.normDet = r
    rw [L.normDet_eq_one, mul_one]

/-- **Uniform `S²` second-moment witness.** On `EuclideanSpace ℝ (Fin 3)`, the uniform sphere
second moment of `a` and `b` equals `(1 / 3) ⟪a, b⟫`. -/
theorem uniformSphereMeasure_inner_euclidean_three_witness
    (a b : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u : EuclideanSpace ℝ (Fin 3)), a⟫_ℝ * ⟪(u : EuclideanSpace ℝ (Fin 3)), b⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (1 / 3 : ℝ) * ⟪a, b⟫_ℝ := by
  have h := integral_inner_mul_inner_uniformSphereMeasure
    (V := EuclideanSpace ℝ (Fin 3)) (by simp) a b
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using h

end Witnesses

end RiemannianGeometry
end
