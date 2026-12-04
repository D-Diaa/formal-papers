module

public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton

import PaperLib.Geometry.Riemannian.BusemannFunction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Scalar Curvature Positivity on Gradient Ricci Solitons

Formalizes Chen's elliptic scalar curvature identity and nonnegativity theorem for complete
gradient Ricci solitons with $\lambda \ge 0$, together with Wei--Wylie smooth upper distance
barriers along minimizing geodesics.

## Main declarations

- `Manifold.weightedLaplacian_scalarCurvature_eq`,
  `Manifold.scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq`,
  `Manifold.weightedLaplacian_scalarCurvature_le`: Chen's elliptic identity and differential
  inequality for the scalar curvature on a gradient Ricci soliton.
- `Manifold.scalarCurvature_nonneg_of_isGradientRicciSoliton`: Chen--Zhang--Pigola--Rimoldi--Setti
  nonnegativity $\mathrm{Scal} \ge 0$ on complete gradient Ricci solitons with $\lambda \ge 0$.

## Source correspondence

- `\label{sec:soliton-scalar-positivity}`:
  `Manifold.weightedLaplacian_scalarCurvature_eq`,
  `Manifold.scalarCurvature_nonneg_of_isGradientRicciSoliton`
- `\label{subsec:soliton-elliptic-scalar}`:
  `Manifold.weightedLaplacian_scalarCurvature_eq`,
  `Manifold.scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq`,
  `Manifold.weightedLaplacian_scalarCurvature_le`
- `\label{thm:weighted-laplacian-scalar-curvature-eq}`:
  `Manifold.weightedLaplacian_scalarCurvature_eq`
- `\label{cor:weighted-laplacian-scalar-curvature-le}`:
  `Manifold.scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq`,
  `Manifold.weightedLaplacian_scalarCurvature_le`
- `\label{subsec:soliton-scalar-nonneg}`:
  `Manifold.scalarCurvature_nonneg_of_isGradientRicciSoliton`
- `\label{thm:soliton-scalar-nonneg}`:
  `Manifold.scalarCurvature_nonneg_of_isGradientRicciSoliton`
-/

public section

noncomputable section

namespace Manifold

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

/-! ### 1. Elliptic scalar curvature identity on gradient Ricci solitons -/

section EllipticScalarIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Elliptic scalar curvature identity** on a gradient Ricci soliton
$\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$:
$\Delta_f \mathrm{Scal}(x) = 2\lambda\,\mathrm{Scal}(x)
  - 2\sum_{i,j} \mathrm{Ric}_x(b_i, b_j)^2$. -/
theorem weightedLaplacian_scalarCurvature_eq {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    weightedLaplacian I f (leviCivitaConnection I M).scalarCurvature x =
      2 * lam * (leviCivitaConnection I M).scalarCurvature x -
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2 := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : cov.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  have hS_smooth : ContMDiff I 𝓘(ℝ) (∞ : ℕ∞ω) cov.scalarCurvature :=
    cov.contMDiff_scalarCurvature
  have hf_smooth : ContMDiff I 𝓘(ℝ) (∞ : ℕ∞ω) f := hsol.contMDiff
  have hgradf_smooth : CMDiff (∞ : ℕ∞ω) (T% (mgradient I f)) := contMDiff_mgradient hf_smooth
  have hgradS_smooth : CMDiff (∞ : ℕ∞ω) (T% (mgradient I cov.scalarCurvature)) :=
    contMDiff_mgradient hS_smooth
  have hgradS_eq (y : M) (v : TangentSpace I y) :
      inner ℝ (mgradient I cov.scalarCurvature y) v =
        2 * cov.ricciTensor y v (mgradient I f y) := by
    rw [inner_mgradient, hsol.mvfderiv_scalarCurvature_eq_two_mul_ricciTensor y v]
  have hhess (i : ι) : hessian I cov.scalarCurvature x (b i) (b i) =
      2 * cov.derivRicciTensor x (b i) (mgradient I f x) (b i) +
        2 * cov.ricciTensor x (b i) (cov (mgradient I f) x (b i)) := by
    obtain ⟨B, hB, hBx⟩ := FiberBundle.exists_contMDiff_section_eq I E (∞ : ℕ∞ω) (b i)
    have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
    have h1 := hcov.mvfderiv_inner_eq (FiberBundle.extend E (b i))
      (hgradS_smooth.mdifferentiableAt (by simp)) hBd
    simp only [FiberBundle.extend_apply_self] at h1
    have hfun : (fun y ↦ inner ℝ (mgradient I cov.scalarCurvature y) (B y)) =
        fun y ↦ 2 * cov.ricciTensor y (B y) (mgradient I f y) := funext fun y ↦ hgradS_eq y (B y)
    have h2 : mvfderiv I (fun y ↦ 2 * cov.ricciTensor y (B y) (mgradient I f y)) x (b i) =
        2 * mvfderiv I (fun y ↦ cov.ricciTensor y (B y) (mgradient I f y)) x (b i) := by
      have hsmul : (fun y ↦ 2 * cov.ricciTensor y (B y) (mgradient I f y)) =
          (2 : ℝ) • fun y ↦ cov.ricciTensor y (B y) (mgradient I f y) := rfl
      rw [hsmul, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    have hdrv := cov.derivRicciTensor_apply hBd (hgradf_smooth.mdifferentiableAt (by simp)) (b i)
    have hHess_eq : hessian I cov.scalarCurvature x (b i) (b i) =
        mvfderiv I (fun y ↦ inner ℝ (mgradient I cov.scalarCurvature y) (B y)) x (b i) -
          inner ℝ (mgradient I cov.scalarCurvature x) (cov B x (b i)) := by
      rw [hessian_def]; simp only [hBx] at h1; linarith
    have hR1 : inner ℝ (mgradient I cov.scalarCurvature x) (cov B x (b i)) =
        2 * cov.ricciTensor x (cov B x (b i)) (mgradient I f x) :=
      hgradS_eq x (cov B x (b i))
    rw [hHess_eq, hfun, h2, hR1]; simp only [hBx] at hdrv; linarith
  have hlap : laplaceBeltrami I cov.scalarCurvature x =
      2 * ∑ i, cov.derivRicciTensor x (b i) (mgradient I f x) (b i) +
        2 * ∑ i, cov.ricciTensor x (b i) (cov (mgradient I f) x (b i)) := by
    rw [laplaceBeltrami_eq_sum_hessian I cov.scalarCurvature x b]
    simp_rw [hhess, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbianchi : 2 * ∑ i, cov.derivRicciTensor x (b i) (mgradient I f x) (b i) =
      inner ℝ (mgradient I f x) (mgradient I cov.scalarCurvature x) := by
    rw [hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (mgradient I f x),
      ← inner_mgradient_right]
  have hcov_exp (i : ι) : cov.ricciTensor x (b i) (cov (mgradient I f) x (b i)) =
      ∑ j, hessian I f x (b i) (b j) * cov.ricciTensor x (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' (cov (mgradient I f) x (b i))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (cov (mgradient I f) x (b i)) (b j), ← hessian_def, mul_comm]
  have hsol_ij (i j : ι) : hessian I f x (b i) (b j) =
      (if i = j then lam else 0) - cov.ricciTensor x (b i) (b j) := by
    have h := hsol.bakryEmeryRicci_eq x (b i) (b j)
    rw [bakryEmeryRicci_apply, orthonormal_iff_ite.mp b.orthonormal i j] at h
    dsimp only [cov]; split_ifs with hij
    · subst hij; simp only [ite_true] at h; linarith
    · simp only [hij, ite_false] at h; linarith
  have hsum2 : ∑ i, cov.ricciTensor x (b i) (cov (mgradient I f) x (b i)) =
      lam * cov.scalarCurvature x - ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2 := by
    have hterm (i j : ι) : ((if i = j then lam else 0) - cov.ricciTensor x (b i) (b j)) *
        cov.ricciTensor x (b i) (b j) =
        (if i = j then lam * cov.ricciTensor x (b i) (b i) else 0) -
          cov.ricciTensor x (b i) (b j) ^ 2 := by split_ifs with hij <;> [subst hij; skip] <;> ring
    simp_rw [hcov_exp, hsol_ij, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← cov.scalarCurvature_eq_sum x b]
  rw [weightedLaplacian_def, hlap, hbianchi, hsum2]; ring

/-- **Trace Cauchy–Schwarz bound**: in any orthonormal basis $b$ of $T_x M$,
$\mathrm{Scal}(x)^2 \le (\dim M) \sum_{i,j} \mathrm{Ric}_x(b_i, b_j)^2$. -/
theorem scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ((leviCivitaConnection I M).scalarCurvature x) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2 := by
  classical
  have hcard : Fintype.card ι = Module.finrank ℝ E := by
    rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : ι ↦ (leviCivitaConnection I M).ricciTensor x (b i) (b i))
  rw [Finset.card_univ, hcard, ← (leviCivitaConnection I M).scalarCurvature_eq_sum x b] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
    (f := fun j ↦ (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- **Chen's differential inequality for scalar curvature**: on a positive-dimensional gradient
Ricci soliton $\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$,
$\Delta_f \mathrm{Scal}(x) \le 2\lambda\,\mathrm{Scal}(x) - \frac{2}{\dim M}\mathrm{Scal}(x)^2$. -/
theorem weightedLaplacian_scalarCurvature_le {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hdim : 0 < Module.finrank ℝ E) (x : M) :
    weightedLaplacian I f (leviCivitaConnection I M).scalarCurvature x ≤
      2 * lam * (leviCivitaConnection I M).scalarCurvature x -
        (2 / (Module.finrank ℝ E : ℝ)) *
          ((leviCivitaConnection I M).scalarCurvature x) ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have heq := weightedLaplacian_scalarCurvature_eq hsol x b
  have hcs := scalarCurvature_sq_le_finrank_mul_sum_ricciTensor_sq (I := I) x b
  have hdiv : ((leviCivitaConnection I M).scalarCurvature x) ^ 2 / (Module.finrank ℝ E : ℝ) ≤
      ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hdim)).mpr (by linarith)
  rw [heq]
  have hmul : (2 / (Module.finrank ℝ E : ℝ)) * ((leviCivitaConnection I M).scalarCurvature x) ^ 2 =
      2 * (((leviCivitaConnection I M).scalarCurvature x) ^ 2 / (Module.finrank ℝ E : ℝ)) := by
    ring
  linarith

end EllipticScalarIdentity

private lemma hasDerivAt_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ) g (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (g ∘ γ) (mvfderiv I g (γ t) (curveVelocity I γ t)) t := by
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hg.hasMFDerivAt.comp t hγ.hasMFDerivAt)
  refine hasDerivAt_iff_hasFDerivAt.mpr
    (hm.congr_fderiv (ContinuousLinearMap.ext fun x : ℝ ↦ ?_))
  have hx1 : (x : TangentSpace 𝓘(ℝ, ℝ) t) = x • (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    change x = x * 1; ring
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t) x = x • curveVelocity I γ t := by
    nth_rw 1 [hx1]; rw [map_smul, curveVelocity_apply]; rfl
  change (mfderiv I 𝓘(ℝ) g (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) x) =
    x • mvfderiv I g (γ t) (curveVelocity I γ t)
  rw [h1, map_smul]; rfl

/-! ### 2. Wei--Wylie upper distance barrier and Chen--Zhang--PRS scalar nonnegativity -/

section WeiWylieAndChen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem isGeodesicCurve_exp_smul [CompleteSpace M] (q : M) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace q,
      preimage_univ]
  have heq : (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w :=
    funext fun s ↦ riemannianExp_smul q w s
  rw [heq, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

private theorem contDiff_intervalIntegral_of_contDiff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : V × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (fun v : V ↦ ∫ t in (0 : ℝ)..r, G (v, t)) := by
  let μ : Measure (Icc (0 : ℝ) r) := Measure.comap Subtype.val volume
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) r → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    exact measure_Icc_lt_top⟩
  have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
    (g := fun _ : Icc (0 : ℝ) r ↦ (1 : ℝ)) (ι := Subtype.val) (W := univ) (U := univ)
    (n := (⊤ : ℕ∞)) (integrable_const 1) continuous_subtype_val isOpen_univ hG.contDiffOn
    (fun _ _ _ ↦ mem_univ _)
  exact contDiffOn_univ.mp <| hsm.congr fun v _ ↦ by
    rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t ↦ G (v, t))]
    simp only [μ, one_smul]

omit [IsRiemannianManifold I M] in
private theorem exists_parallelOrthonormalFrame_along_geodesic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {p : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = p)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    ∃ Eframe : ι → ∀ t, TangentSpace I (σ t),
      (∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t))) ∧
      (∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0) ∧
      (∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0) := by
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : ι → ∀ t, TangentSpace I (σ t) := fun i ↦ (hpar_ex i).choose
  refine ⟨Eframe, fun i ↦ (hpar_ex i).choose_spec.1, fun i ↦ (hpar_ex i).choose_spec.2.1,
    fun i ↦ (hpar_ex i).choose_spec.2.2, fun i j t ↦ ?_⟩
  have hconst :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
        (((hpar_ex i).choose_spec.2.1 s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
        (((hpar_ex j).choose_spec.2.1 s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact (hpar_ex i).choose_spec.2.2 s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact (hpar_ex j).choose_spec.2.2 s)
      (mem_univ t) (mem_univ 0)
  have hcast : ∀ (q : M) (hq : q = p) (x y : TangentSpace I p),
      inner ℝ (hq.symm ▸ x : TangentSpace I q) (hq.symm ▸ y : TangentSpace I q) =
        inner ℝ x y := fun q hq x y ↦ by subst hq; rfl
  rw [hconst]
  dsimp only [Eframe]
  rw [(hpar_ex i).choose_spec.1, (hpar_ex j).choose_spec.1, hcast (σ 0) hσ0 (b i) (b j),
    orthonormal_iff_ite.mp b.orthonormal i j]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem sum_inner_curvatureTensor_eq_ricciTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : M}
    {e : ι → TangentSpace I q} (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I q))
    (v : TangentSpace I q) :
    ∑ i : ι, inner ℝ ((leviCivitaConnection I M).curvatureTensor q (e i) v v) (e i) =
      (leviCivitaConnection I M).ricciTensor q v v := by
  have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b0 := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  have hb0 : ∀ i, b0 i = e i := fun i ↦ by
    simp only [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
  let bt : OrthonormalBasis ι ℝ (TangentSpace I q) :=
    b0.toOrthonormalBasis (by rwa [show (⇑b0 : ι → TangentSpace I q) = e from funext hb0])
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner q bt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show bt i = e i by rw [Basis.coe_toOrthonormalBasis, hb0], real_inner_comm]

private theorem norm_mgradient_le_one_of_dist_le [CompleteSpace M] {p q : M} {g : M → ℝ}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hg_q : g q = dist p q)
    (hge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x) :
    ‖mgradient I g q‖ ≤ 1 := by
  by_cases h0 : mgradient I g q = 0
  · simp [h0]
  set w : TangentSpace I q := -(‖mgradient I g q‖⁻¹ • mgradient I g q)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_exp_smul q w
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : curveVelocity I η 0 = (hη0.symm ▸ w : TangentSpace I (η 0)) := by
    have h1 := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w
    have hcast0 : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q') (w' : TangentSpace I q),
        HEq v w' → v = (hq'.symm ▸ w' : TangentSpace I q') := fun q' hq' v w' h ↦ by
      subst hq'; exact eq_of_heq h
    exact hcast0 (η 0) hη0 (curveVelocity I η 0) w (heq_of_eq h1)
  have hderiv : HasDerivAt (g ∘ η) (-(‖mgradient I g q‖)) 0 := by
    have hcomp := hasDerivAt_comp_curve
      (by simpa only [hη0] using hg.mdifferentiableAt two_ne_zero)
      ((hη_geo.contMDiff_infty 0).mdifferentiableAt (by simp))
    refine hcomp.congr_deriv ?_
    have hcast : ∀ (q' : M) (hq' : q' = q),
        mvfderiv I g q' (hq'.symm ▸ w : TangentSpace I q') = mvfderiv I g q w := by
      intro q' hq'; subst hq'; rfl
    rw [hη_vel0, hcast (η 0) hη0, ← inner_mgradient]
    simp only [w, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr h0]
  have hslope_ge : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(1 : ℝ) ≤ (g (η s) - g (η 0)) / s := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (η s) ≤ g (η s) :=
      (hη_geo.contMDiff_infty.continuous.continuousAt).tendsto.eventually (by rwa [hη0])
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs_pos
    have hdist_η : dist q (η s) ≤ s := by
      simpa only [η, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hs_pos.le] using
        dist_riemannianExp_le q (s • w)
    have htri : dist p q - s ≤ dist p (η s) := by
      have htri0 := dist_triangle p (η s) q; rw [dist_comm (η s) q] at htri0; linarith
    rw [le_div_iff₀ hs_pos, hη0, hg_q]; linarith
  have hlim : Tendsto (fun s : ℝ ↦ (g (η s) - g (η 0)) / s) (𝓝[>] 0)
      (𝓝 (-(‖mgradient I g q‖))) := by
    have hsub_compl : Ioi (0 : ℝ) ⊆ (univ : Set ℝ) \ {(0 : ℝ)} := fun s hs ↦
      ⟨mem_univ s, fun h0s ↦ ne_of_gt hs (mem_singleton_iff.mp h0s)⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 hsub_compl)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  linarith [ge_of_tendsto hlim hslope_ge]

private theorem exists_smooth_dist_upperBarrier_laplace [CompleteSpace M]
    (hdim : 0 < Module.finrank ℝ E) {p q : M} {L : ℝ} (hL : L = dist p q) (hL_gt : 1 < L)
    {γ : ℝ → M} (hγ_geo : IsGeodesicCurve I γ) (hγ0 : γ 0 = p) (hγL : γ L = q)
    (hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ g q = L ∧ (∀ᶠ x in 𝓝 q, dist p x ≤ g x) ∧
      ‖mgradient I g q‖ ≤ 1 ∧ mgradient I g q = curveVelocity I γ L ∧
      laplaceBeltrami I g q = ∫ t in (0 : ℝ)..L,
        ((Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 -
          (Real.smoothTransition t) ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t)) := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
  have hL_pos : 0 < L := by linarith
  have hcomp_all : ∀ x : M, expDomain I M x = univ := fun x ↦ expDomain_eq_univ_of_completeSpace x
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ_geo.contMDiff_infty
  let σ : ℝ → M := γ ∘ fun s : ℝ ↦ (-1 : ℝ) * s + L
  have hσ_eq : ∀ s : ℝ, σ s = γ (L - s) := fun s ↦ by
    dsimp only [σ, Function.comp_apply]; congr 1; ring
  have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) L
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hσ0 : σ 0 = q := by rw [hσ_eq, sub_zero, hγL]
  have hσL : σ L = p := by rw [hσ_eq, sub_self, hγ0]
  have hσ_vel_raw : ∀ s : ℝ, curveVelocity I σ s = -curveVelocity I γ ((-1 : ℝ) * s + L) :=
    fun s ↦ by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ ((-1 : ℝ) * s + L) :=
        (hγ_sm ((-1 : ℝ) * s + L)).mdifferentiableAt (by simp)
      have haff : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * t + L) (-1 : ℝ) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-1 : ℝ)).add_const L
      simpa only [neg_one_smul] using curveVelocity_comp haff hmd
  have hσ_vel_0 : HEq (curveVelocity I σ 0) (-curveVelocity I γ L) := by
    have h1 := hσ_vel_raw 0; rw [show (-1 : ℝ) * 0 + L = L by ring] at h1; exact heq_of_eq h1
  have hσ_speed : ∀ s : ℝ, ‖curveVelocity I σ s‖ = 1 := fun s ↦ by
    rw [hσ_vel_raw s, norm_neg, hγ_speed]
  have hdim_q : 0 < Module.finrank ℝ (TangentSpace I q) := by
    rwa [TauCeti.finrank_tangentSpace]
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I q))) := Fin.pos_iff_nonempty.mp hdim_q
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  obtain ⟨Eframe, hEf0, hEf_sm, hEf_par, hEf_inner⟩ :=
    exists_parallelOrthonormalFrame_along_geodesic hσ_geo hσ0 b
  let P : TangentSpace I q → ∀ s, TangentSpace I (σ s) :=
    fun v s ↦ ∑ i, inner ℝ (b i) v • Eframe i s
  have hP0 : ∀ v, P v 0 = (hσ0.symm ▸ v : TangentSpace I (σ 0)) := fun v ↦ by
    dsimp only [P]; simp_rw [hEf0]
    have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
        (∑ i, inner ℝ (b i) w • (hq'.symm ▸ b i : TangentSpace I q')) =
          (hq'.symm ▸ w : TangentSpace I q') := by
      intro q' hq' w; subst hq'; exact b.sum_repr' w
    exact hcast (σ 0) hσ0 v
  have hP_smul : ∀ (c : ℝ) (v : TangentSpace I q) (s : ℝ), P (c • v) s = c • P v s :=
    fun c v s ↦ by simp only [P, inner_smul_right, Finset.smul_sum, mul_smul]
  have hP_sm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (σ s) (P v s)) := fun v ↦
    ContMDiff.sum_sectionAlong Finset.univ (fun i s ↦ inner ℝ (b i) v • Eframe i s)
      hσ_sm fun i _ ↦ contMDiff_const.smul_totalSpace (hEf_sm i)
  have hP_par : ∀ v s, alongCurve (leviCivitaConnection I M) σ (P v) s = 0 := fun v s ↦ by
    have hEf_coord : ∀ i, DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ s)) s :=
      fun i ↦ differentiableAt_sectionCoord σ (Eframe i)
        ((hEf_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hterm_coord : ∀ i, DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) σ (fun r ↦ inner ℝ (b i) v • Eframe i r) (σ s)) s := fun i ↦
      differentiableAt_sectionCoord σ _
        ((contMDiff_const.smul_totalSpace (hEf_sm i) s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hsum := alongCurveWithin_sum (leviCivitaConnection I M) σ Finset.univ
      (fun i r ↦ inner ℝ (b i) v • Eframe i r) (s := univ) (t := s)
      fun i _ ↦ (hterm_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ] at hsum
    change alongCurve (leviCivitaConnection I M) σ
      (fun r ↦ ∑ i, inner ℝ (b i) v • Eframe i r) s = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul := alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i)
      (fun _ ↦ inner ℝ (b i) v) univ (t := s)
      (differentiableWithinAt_const (inner ℝ (b i) v)) (hEf_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ, alongCurveWithin_univ, derivWithin_univ, deriv_const, zero_smul,
      zero_add, hEf_par i s, smul_zero] at hsmul
    rw [alongCurveWithin_univ]; exact hsmul
  let χ : ℝ → ℝ := fun s ↦ Real.smoothTransition (L - s)
  have hχ_sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ0 : χ 0 = 1 := by
    dsimp only [χ]; rw [sub_zero]; exact Real.smoothTransition.one_of_one_le hL_gt.le
  have hχL : χ L = 0 := by
    dsimp only [χ]; rw [sub_self]; exact Real.smoothTransition.zero_of_nonpos le_rfl
  have hχ_deriv : ∀ s : ℝ, HasDerivAt χ (-deriv Real.smoothTransition (L - s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ L - t) (-1 : ℝ) s := by
      simpa only [zero_sub] using (hasDerivAt_const s L).fun_sub (hasDerivAt_id' s)
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (L - s)) (L - s) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (L - s)).hasDerivAt
    change HasDerivAt (Real.smoothTransition ∘ fun t : ℝ ↦ L - t) _ s
    simpa only [mul_neg_one] using h2.comp s h1
  let V : TangentSpace I q → ∀ s, TangentSpace I (σ s) := fun v s ↦ χ s • P v s
  let F : TangentSpace I q × ℝ → M := fun z ↦ riemannianExp I M (σ z.2) (V z.1 z.2)
  have hV_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
      (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (V z.1 z.2)) := by
    have hχ_sm' : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I q × ℝ ↦ χ z.2) :=
      contMDiff_iff_contDiff.mpr (hχ_sm.comp contDiff_snd)
    have hP_sm' : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
        (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (P z.1 z.2)) := by
      refine ContMDiff.sum_sectionAlong Finset.univ
        (fun i (z : TangentSpace I q × ℝ) ↦ inner ℝ (b i) z.1 • Eframe i z.2)
        (hσ_sm.comp contDiff_snd.contMDiff) fun i _ ↦ ?_
      exact (contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)).smul_totalSpace
        ((hEf_sm i).comp contDiff_snd.contMDiff)
    exact hχ_sm'.smul_totalSpace hP_sm'
  have hF_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I ∞ F := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = univ := by
        ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact hcomp_all z.proj ▸ mem_univ z.2
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact hexp_all.comp hV_sm
  let G : TangentSpace I q × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
      (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [contDiffOn_univ] using
      hF_sm.contMDiffOn.contDiffOn_inner_mfderiv (m := (∞ : ℕ∞ω)) (by simp) isOpen_univ
        ((0 : TangentSpace I q), (1 : ℝ)) ((0 : TangentSpace I q), (1 : ℝ))
  have hG_eq : ∀ (v : TangentSpace I q) (s : ℝ),
      G (v, s) = ‖curveVelocity I (fun t ↦ F (v, t)) s‖ ^ 2 := fun v s ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, s) :=
      (hF_sm (v, s)).mdifferentiableAt (by simp)
    have hpath := hasMFDerivAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_const (𝕜 := ℝ) v s).prodMk (hasFDerivAt_id (𝕜 := ℝ) s))
    have hcomp := (hmd.hasMFDerivAt.comp s hpath).mfderiv
    have hvel : curveVelocity I (fun t ↦ F (v, t)) s =
        mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, s) (0, 1) := by
      rw [curveVelocity_apply]; exact (congrFun (congrArg DFunLike.coe hcomp) (1 : ℝ)).trans rfl
    rw [hvel]
  let Efun : TangentSpace I q → ℝ := fun v ↦ L / 2 + energy I (fun s ↦ F (v, s)) 0 L
  have hEfun_sm : ContDiff ℝ ∞ Efun := by
    have hint : ContDiff ℝ ∞ (fun v ↦ L / 2 + (∫ s in (0 : ℝ)..L, G (v, s)) / 2) :=
      contDiff_const.add ((contDiff_intervalIntegral_of_contDiff hG_sm hL_pos.le).div_const 2)
    exact contDiffOn_univ.mp <| hint.contDiffOn.congr fun v _ ↦ by
      dsimp only [Efun]; rw [energy_def]; congr 2
      exact intervalIntegral.integral_congr fun s _ ↦ (hG_eq v s).symm
  obtain ⟨R, hR_pos, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) q
  let U : Set (TangentSpace I q) := ball 0 R
  let gLoc : M → ℝ := fun x ↦ Efun (riemannianLog I M q U x)
  let η₀ : TangentSpace I q → ℝ := fun v ↦ Real.smoothTransition (2 - 4 * ‖v‖ ^ 2 / R ^ 2)
  have hη₀_sm : ContDiff ℝ ∞ η₀ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const (R ^ 2)))
  let g : M → ℝ := fun x ↦
    if x ∈ riemannianExp I M q '' U then
      η₀ (riemannianLog I M q U x) * (Efun (riemannianLog I M q U x) - L) + L
    else L
  have hq_img : q ∈ riemannianExp I M q '' U := ⟨0, mem_ball_self hR_pos, riemannianExp_zero q⟩
  have hq_ball2 : q ∈ riemannianExp I M q '' ball 0 (R / 2) :=
    ⟨0, mem_ball_self (half_pos hR_pos), riemannianExp_zero q⟩
  have hball2_sub : ball (0 : TangentSpace I q) (R / 2) ⊆ U :=
    Metric.ball_subset_ball (half_le_self hR_pos.le)
  have hball2_open : IsOpen (riemannianExp I M q '' ball 0 (R / 2)) :=
    (hU.ball hball2_sub (half_pos hR_pos)).isOpen_image
  have hg_eq_loc : EqOn g gLoc (riemannianExp I M q '' ball 0 (R / 2)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvU : v ∈ U := hball2_sub hv
    have hximg : riemannianExp I M q v ∈ riemannianExp I M q '' U := ⟨v, hvU, rfl⟩
    have hlog : riemannianLog I M q U (riemannianExp I M q v) = v :=
      hU.riemannianLog_riemannianExp hvU
    have hv_norm : ‖v‖ < R / 2 := by simpa only [mem_ball_zero_iff] using hv
    have hη_one : η₀ v = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hsq : 4 * ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
      have hdiv : 4 * ‖v‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR_pos)).mpr hsq
      linarith
    dsimp only [g, gLoc]
    simp only [hximg, ↓reduceIte, hlog, hη_one, one_mul, sub_add_cancel]
  have hg_ev_loc : g =ᶠ[𝓝 q] gLoc :=
    eventually_of_mem (hball2_open.mem_nhds hq_ball2) hg_eq_loc
  have hg_sm : ContMDiff I 𝓘(ℝ) ∞ g := by
    let K : Set M := riemannianExp I M q '' closedBall 0 (3 / 4 * R)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : TangentSpace I q) (3 / 4 * R)).image
        (contMDiffOn_univ.mp (hcomp_all q ▸ contMDiffOn_riemannianExp (I := I) q)).continuous
    have hKc_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
    have hg_eq_Kc : EqOn g (fun _ ↦ L) Kᶜ := fun x hx ↦ by
      dsimp only [g]; split_ifs with hxu
      · set v := riemannianLog I M q U x
        have hv_gt : 3 / 4 * R < ‖v‖ := by
          by_contra hle; rw [not_lt] at hle
          exact hx ⟨v, mem_closedBall_zero_iff.mpr hle, riemannianExp_riemannianLog hxu⟩
        have hη_zero : η₀ v = 0 := by
          apply Real.smoothTransition.zero_of_nonpos
          have hsq : 9 / 4 * R ^ 2 ≤ 4 * ‖v‖ ^ 2 := by nlinarith
          have hdiv : 9 / 4 ≤ 4 * ‖v‖ ^ 2 / R ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]; linarith
          linarith
        rw [hη_zero, zero_mul, zero_add]
      · rfl
    have hg_on_U : ContMDiffOn I 𝓘(ℝ) ∞
        (fun x ↦ η₀ (riemannianLog I M q U x) * (Efun (riemannianLog I M q U x) - L) + L)
        (riemannianExp I M q '' U) :=
      ((hη₀_sm.contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog).mul
        ((hEfun_sm.contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog).sub
          contMDiffOn_const)).add contMDiffOn_const
    intro x
    by_cases hxu : x ∈ riemannianExp I M q '' U
    · exact ((hg_on_U.congr fun y hy ↦ by
        dsimp only [g]; simp only [hy, ↓reduceIte]).contMDiffAt (hU.isOpen_image.mem_nhds hxu))
    · have hxKc : x ∈ Kᶜ := fun ⟨v, hv, hvx⟩ ↦ hxu ⟨v, mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hv).trans_lt (by linarith)), hvx⟩
      exact (contMDiffAt_const (c := L)).congr_of_eventuallyEq
        (eventually_of_mem (hKc_open.mem_nhds hxKc) hg_eq_Kc)
  have hF_zero : (fun s ↦ F (0, s)) = σ := funext fun s ↦ by
    dsimp only [F, V, P]
    simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, smul_zero, riemannianExp_zero]
  have hg_q : g q = L := by
    rw [hg_ev_loc.eq_of_nhds]; dsimp only [gLoc, Efun]
    rw [hU.riemannianLog_self, hF_zero, energy_def]
    simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have hg_ge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x := by
    filter_upwards [hU.isOpen_image.mem_nhds hq_img, hg_ev_loc] with x hx hgx
    rw [hgx]; dsimp only [gLoc]
    set v := riemannianLog I M q U x
    have hv_exp : riemannianExp I M q v = x := riemannianExp_riemannianLog hx
    have hcv_0 : F (v, 0) = x := by
      dsimp only [F, V]; rw [hχ0, one_smul, hP0 v]
      have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
          riemannianExp I M q' (hq'.symm ▸ w : TangentSpace I q') = riemannianExp I M q w :=
        fun q' hq' w ↦ by subst hq'; rfl
      rw [hcast (σ 0) hσ0 v, hv_exp]
    have hcv_L : F (v, L) = p := by
      dsimp only [F, V]; rw [hχL, zero_smul, riemannianExp_zero, hσL]
    have hcv_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s ↦ F (v, s)) (Icc 0 L) :=
      ((hF_sm.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp)).contMDiffOn
    have hG_int : IntervalIntegrable
        (fun s : ℝ ↦ ‖curveVelocity I (fun t ↦ F (v, t)) s‖ ^ 2) volume 0 L :=
      ((hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).congr
        fun s ↦ hG_eq v s).intervalIntegrable 0 L
    have hdist_le : dist x p ≤ √(2 * L * energy I (fun s ↦ F (v, s)) 0 L) := by
      have hed : edist x p ≤
          ENNReal.ofReal √(2 * (L - 0) * energy I (fun s ↦ F (v, s)) 0 L) :=
        calc edist x p = edist (F (v, 0)) (F (v, L)) := by rw [hcv_0, hcv_L]
          _ ≤ pathELength I (fun s ↦ F (v, s)) 0 L :=
              IsRiemannianManifold.edist_le_pathELength hcv_c1 hL_pos.le
          _ ≤ ENNReal.ofReal √(2 * (L - 0) * energy I (fun s ↦ F (v, s)) 0 L) :=
              pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hL_pos.le hG_int
      rw [sub_zero, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
    have hamgm : √(2 * L * energy I (fun s ↦ F (v, s)) 0 L) ≤
        L / 2 + energy I (fun s ↦ F (v, s)) 0 L := by
      have hsq : √(2 * L * energy I (fun s ↦ F (v, s)) 0 L) ^ 2 ≤
          (L / 2 + energy I (fun s ↦ F (v, s)) 0 L) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg (by positivity) (energy_nonneg _ hL_pos.le))]
        nlinarith [sq_nonneg (L / 2 - energy I (fun s ↦ F (v, s)) 0 L)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _)
        (add_nonneg (by positivity) (energy_nonneg _ hL_pos.le))).mp hsq
    dsimp only [Efun]; rw [dist_comm]; linarith
  have hgrad_le : ‖mgradient I g q‖ ≤ 1 :=
    norm_mgradient_le_one_of_dist_le (hg_sm.contMDiffAt.of_le (by simp)) (hg_q.trans hL) hg_ge
  let w : TangentSpace I q := -curveVelocity I γ L
  have hPw_eq : ∀ s : ℝ, P w s = curveVelocity I σ s := fun s ↦ by
    have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have hσ_vel_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) := by
      have hv : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLiftWithin I σ univ) univ :=
        (isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      exact contMDiffOn_univ.mp (hv.congr fun t _ ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ])
    have hσ_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ (curveVelocity I σ) t = 0 :=
      fun t ↦ by
        rw [← alongCurveWithin_univ, ← curveVelocityWithin_univ, ← accelerationWithin_def]
        exact (isGeodesicCurveOn_univ.mpr hσ_geo).accelerationWithin_eq_zero t (mem_univ t)
    have hdiff_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ
        (fun r ↦ P w r - curveVelocity I σ r) t = 0 := fun t ↦ by
      have hc1 := differentiableAt_sectionCoord σ (P w) ((hP_sm w t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hc2 := differentiableAt_sectionCoord σ (curveVelocity I σ)
        ((hσ_vel_sm t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hsub := alongCurveWithin_sub (leviCivitaConnection I M) σ (P w)
        (curveVelocity I σ) (s := univ) (t := t)
        hc1.differentiableWithinAt hc2.differentiableWithinAt
      rw [alongCurveWithin_univ, alongCurveWithin_univ, alongCurveWithin_univ,
        hP_par w t, hσ_par t, sub_self] at hsub
      exact hsub
    have hdiff_coord : ∀ t : ℝ, DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) σ (fun r ↦ P w r - curveVelocity I σ r) (σ t)) t := fun t ↦
      differentiableAt_sectionCoord σ (fun r ↦ P w r - curveVelocity I σ r)
        (((hP_sm w).sub_sectionAlong hσ_vel_sm t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hconst := hcov.inner_eq_of_alongCurveWithin_eq_zero (s := univ) isPreconnected_univ
      (fun t _ ↦ ((hσ_sm t).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun t _ ↦ (hdiff_coord t).differentiableWithinAt)
      (fun t _ ↦ (hdiff_coord t).differentiableWithinAt)
      (fun t _ ↦ by rw [alongCurveWithin_univ]; exact hdiff_par t)
      (fun t _ ↦ by rw [alongCurveWithin_univ]; exact hdiff_par t)
      (mem_univ s) (mem_univ 0)
    have hZ0 : P w 0 - curveVelocity I σ 0 = 0 := by
      have hcv0 : curveVelocity I σ 0 = (hσ0.symm ▸ w : TangentSpace I (σ 0)) :=
        eq_of_heq (hσ_vel_0.trans (eqRec_heq hσ0.symm w).symm)
      rw [hP0 w, hcv0, sub_self]
    rw [hZ0, inner_zero_left, inner_self_eq_zero] at hconst
    exact sub_eq_zero.mp hconst
  have hgrad_g_eq : mgradient I g q = curveVelocity I γ L := by
    have hσ_exp : ∀ a : ℝ, riemannianExp I M q (a • w) = σ a := fun a ↦ by
      have hheq : curveVelocityLiftWithin I (fun r ↦ riemannianExp I M q (r • w)) univ 0 =
          curveVelocityLiftWithin I σ univ 0 := by
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, curveVelocityWithin_univ,
          curveVelocityWithin_univ, zero_smul, riemannianExp_zero]
        refine TotalSpace.ext hσ0.symm ?_
        exact (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w)).trans
          hσ_vel_0.symm
      exact (isGeodesicCurveOn_univ.mpr
        (isGeodesicCurve_exp_smul q w)).eqOn_of_curveVelocityLiftWithin_eq
        (isGeodesicCurveOn_univ.mpr hσ_geo) isPreconnected_univ (mem_univ 0) hheq (mem_univ a)
    have hF_σ : ∀ (a t : ℝ), F (a • w, t) = σ (t + a * χ t) := fun a t ↦ by
      dsimp only [F, V]; rw [hP_smul, smul_comm, smul_smul, hPw_eq t]
      have h1 := isGeodesicCurve_exp_smul (σ t) (curveVelocity I σ t)
      have h2 := hσ_geo.comp_affine 1 t
      have hheq : curveVelocityLiftWithin I
          (fun r ↦ riemannianExp I M (σ t) (r • curveVelocity I σ t)) univ 0 =
          curveVelocityLiftWithin I (σ ∘ fun r ↦ 1 * r + t) univ 0 := by
        have hv2 : curveVelocity I (σ ∘ fun r ↦ 1 * r + t) 0 =
            (by simp : (σ ∘ fun r ↦ 1 * r + t) 0 = σ t) ▸ curveVelocity I σ t := by
          have haff : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) * r + t) 1 0 := by
            simpa only [one_mul] using ((hasDerivAt_id' 0).const_mul (1 : ℝ)).add_const t
          have hc := curveVelocity_comp haff ((hσ_sm (1 * 0 + t)).mdifferentiableAt (by simp))
          have h10 : (1 : ℝ) * 0 + t = t := by ring
          rw [h10, one_smul] at hc
          exact eq_of_heq ((heq_of_eq hc).trans (eqRec_heq _ _).symm)
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, curveVelocityWithin_univ,
          curveVelocityWithin_univ, zero_smul, riemannianExp_zero]
        refine TotalSpace.ext (by simp) ?_
        have hcv := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) (σ t)
          (curveVelocity I σ t)
        exact (heq_of_eq hcv).trans (by rw [hv2]; exact (eqRec_heq _ _).symm)
      have heq := (isGeodesicCurveOn_univ.mpr h1).eqOn_of_curveVelocityLiftWithin_eq
        (isGeodesicCurveOn_univ.mpr h2) isPreconnected_univ (mem_univ 0) hheq (mem_univ (a * χ t))
      simpa [Function.comp_apply, one_mul, add_comm] using heq
    let Iχ : ℝ := ∫ s in (0 : ℝ)..L, deriv χ s ^ 2
    have hgσ_ev : (g ∘ σ) =ᶠ[𝓝 (0 : ℝ)] fun a : ℝ ↦ L - a + a ^ 2 * (Iχ / 2) := by
      have ha_nhds : ∀ᶠ a in 𝓝 (0 : ℝ), a • w ∈ ball (0 : TangentSpace I q) (R / 2) :=
        ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (show ball (0 : TangentSpace I q) (R / 2) ∈ 𝓝 ((0 : ℝ) • w) by
            rw [zero_smul]; exact Metric.ball_mem_nhds 0 (half_pos hR_pos))
      filter_upwards [ha_nhds] with a ha
      dsimp only [Function.comp_apply]
      have hmem2 : σ a ∈ riemannianExp I M q '' ball 0 (R / 2) := ⟨a • w, ha, hσ_exp a⟩
      rw [hg_eq_loc hmem2]; dsimp only [gLoc, Efun]
      rw [← hσ_exp a, hU.riemannianLog_riemannianExp (hball2_sub ha), energy_def]
      have hvel_sq : ∀ s : ℝ, ‖curveVelocity I (fun t ↦ F (a • w, t)) s‖ ^ 2 =
          (1 + a * deriv χ s) ^ 2 := fun s ↦ by
        have hfun : (fun t ↦ F (a • w, t)) = σ ∘ fun t ↦ t + a * χ t :=
          funext fun t ↦ hF_σ a t
        have hcv_norm : ‖curveVelocity I (fun t ↦ F (a • w, t)) s‖ =
            ‖curveVelocity I (σ ∘ fun t ↦ t + a * χ t) s‖ :=
          congrArg (fun γ₁ : ℝ → M ↦ ‖curveVelocity I γ₁ s‖) hfun
        have hd : HasDerivAt (fun t : ℝ ↦ t + a * χ t) (1 + a * deriv χ s) s := by
          have h1 := (hasDerivAt_id' s).add ((hχ_deriv s).const_mul a)
          rwa [← (hχ_deriv s).deriv] at h1
        rw [hcv_norm, curveVelocity_comp hd ((hσ_sm _).mdifferentiableAt (by simp)), norm_smul,
          hσ_speed, mul_one, Real.norm_eq_abs, sq_abs]
      simp_rw [hvel_sq]
      have hexp_int : ∀ s : ℝ, (1 + a * deriv χ s) ^ 2 =
          1 + (2 * a) * deriv χ s + a ^ 2 * deriv χ s ^ 2 := fun s ↦ by ring
      have hχd_cont : Continuous (deriv χ) := hχ_sm.continuous_deriv (by simp)
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 L := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ (2 * a) * deriv χ s) volume 0 L :=
        (continuous_const.mul hχd_cont).intervalIntegrable 0 L
      have hi3 : IntervalIntegrable (fun s : ℝ ↦ a ^ 2 * deriv χ s ^ 2) volume 0 L :=
        (continuous_const.mul (hχd_cont.pow 2)).intervalIntegrable 0 L
      have hi_χ : IntervalIntegrable (deriv χ) volume 0 L := hχd_cont.intervalIntegrable 0 L
      simp_rw [hexp_int]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
          have h1 := hχ_deriv s; rwa [← h1.deriv] at h1) hi_χ, hχL, hχ0]
      dsimp only [Iχ]; ring
    have hderiv_σ : HasDerivAt (g ∘ σ) (-1 : ℝ) 0 := by
      have hpoly : HasDerivAt (fun a : ℝ ↦ L - a + a ^ 2 * (Iχ / 2)) (-1 : ℝ) 0 := by
        have hp := ((hasDerivAt_const (0 : ℝ) L).fun_sub (hasDerivAt_id' 0)).fun_add
          (((hasDerivAt_id' 0).pow 2).mul_const (Iχ / 2))
        simpa using hp
      exact hpoly.congr_of_eventuallyEq hgσ_ev
    have hchain : HasDerivAt (g ∘ σ) (inner ℝ (mgradient I g q) w) 0 := by
      have hgmd : MDifferentiableAt I 𝓘(ℝ) g (σ 0) := by
        simpa [hσ0] using (hg_sm q).mdifferentiableAt (by simp)
      refine (hasDerivAt_comp_curve hgmd ((hσ_sm 0).mdifferentiableAt (by simp))).congr_deriv ?_
      have hcast : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q'),
          mvfderiv I g q' u' = mvfderiv I g q (hq' ▸ u') :=
        fun q' hq' u' ↦ by subst hq'; rfl
      have hvel_q : (hσ0 ▸ curveVelocity I σ 0 : TangentSpace I q) = w :=
        eq_of_heq ((eqRec_heq hσ0 (curveVelocity I σ 0)).trans hσ_vel_0)
      rw [hcast (σ 0) hσ0 (curveVelocity I σ 0), hvel_q, ← inner_mgradient]
    have hinn : inner ℝ (mgradient I g q) w = -1 := hchain.unique hderiv_σ
    have hsq_zero : ‖mgradient I g q + w‖ ^ 2 = 0 := by
      have hle : ‖mgradient I g q + w‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hinn, real_inner_comm, hinn]
        have hnorm_heq : ∀ {q₁ q₂ : M} (hq : q₁ = q₂)
            (v₁ : TangentSpace I q₁) (v₂ : TangentSpace I q₂),
            HEq v₁ v₂ → ‖v₁‖ = ‖v₂‖ := by rintro _ _ rfl _ _ h; rw [eq_of_heq h]
        have hw1 : ‖w‖ = 1 :=
          (hnorm_heq hσ0.symm w (curveVelocity I σ 0) hσ_vel_0.symm).trans (hσ_speed 0)
        have hgsq : ‖mgradient I g q‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (mgradient I g q), hgrad_le]
        rw [hw1, one_pow]; linarith
      exact le_antisymm hle (sq_nonneg _)
    have hadd0 : mgradient I g q + w = 0 := sq_eq_zero_iff.mp hsq_zero |> norm_eq_zero.mp
    exact (eq_neg_of_add_eq_zero_left hadd0).trans (neg_neg (curveVelocity I γ L))
  have hhess_each : ∀ i : Fin (Module.finrank ℝ (TangentSpace I q)),
      hessian I g q (b i) (b i) =
        ∫ s in (0 : ℝ)..L, ((deriv χ s) ^ 2 - (χ s) ^ 2 *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ s) (Eframe i s)
            (curveVelocity I σ s) (curveVelocity I σ s)) (Eframe i s)) := fun i ↦ by
    let η : ℝ → M := fun s ↦ riemannianExp I M q (s • b i)
    have hJη : geodesicInterval I M q (b i) = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp_all q, preimage_univ]
    have hη_eq : η = maximalGeodesic I M q (b i) := funext fun s ↦ riemannianExp_smul q (b i) s
    have hη_geo : IsGeodesicCurve I η := by
      rw [hη_eq, ← isGeodesicCurveOn_univ, ← hJη]
      exact (isGeodesicCurveOnFrom_maximalGeodesic q (b i)).isGeodesicCurveOn
    have hη0 : η 0 = q := by simp [η]
    have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I q) = b i := by
      have hvel := (isGeodesicCurveOnFrom_maximalGeodesic q (b i)).velocity_heq
      rw [hJη, curveVelocityWithin_univ, ← hη_eq] at hvel
      exact eq_of_heq ((eqRec_heq _ _).trans hvel)
    have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian ((hg_sm q).of_le (by simp)) hη_geo hη0
    rw [hη_vel0] at h1
    let Vi : ∀ s, TangentSpace I (σ s) := fun s ↦ χ s • Eframe i s
    have hPi : ∀ s, P (b i) s = Eframe i s := fun s ↦ by
      dsimp only [P]; simp_rw [orthonormal_iff_ite.mp b.orthonormal]; simp
    have hVi_eq : ∀ a s, F (a • b i, s) = exponentialVariation I σ Vi a s := fun a s ↦ by
      dsimp only [F, V, Vi]; rw [hP_smul, hPi, smul_comm, exponentialVariation_apply]
    have hgη_ev : g ∘ η =ᶠ[𝓝 (0 : ℝ)]
        fun a ↦ L / 2 + energy I (exponentialVariation I σ Vi a) 0 L := by
      have hball_nhds : ∀ᶠ a in 𝓝 (0 : ℝ), a • b i ∈ ball (0 : TangentSpace I q) (R / 2) :=
        ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (show ball (0 : TangentSpace I q) (R / 2) ∈ 𝓝 ((0 : ℝ) • b i) by
            rw [zero_smul]; exact Metric.ball_mem_nhds 0 (half_pos hR_pos))
      filter_upwards [hball_nhds] with a ha
      dsimp only [Function.comp_apply]
      rw [hg_eq_loc ⟨a • b i, ha, rfl⟩]; dsimp only [gLoc, η, Efun]
      rw [hU.riemannianLog_riemannianExp (hball2_sub ha)]; congr 1
      exact energy_congr fun s _ ↦ hVi_eq a s
    have hVi_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (σ s) (Vi s)) :=
      (contMDiff_iff_contDiff.mpr hχ_sm).smul_totalSpace (hEf_sm i)
    have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 L) := by
      rw [uIoo_of_le hL_pos.le]
      exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
    have h2 := hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
      (fun s _ ↦ (hVi_sm s).of_le (by simp))
    have hderiv_ev : deriv (g ∘ η) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun a ↦ energy I (exponentialVariation I σ Vi a) 0 L) := by
      filter_upwards [hgη_ev.eventuallyEq_nhds] with a ha
      rw [ha.deriv_eq, deriv_const_add]
    have hhess_idx : hessian I g q (b i) (b i) = geodesicIndexForm I σ Vi Vi 0 L :=
      h1.unique (h2.congr_of_eventuallyEq hderiv_ev)
    rw [hhess_idx, geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
      (hVi_sm.of_le (by simp)).contMDiffOn (hVi_sm.of_le (by simp)).contMDiffOn]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hEf_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ s)) s :=
      differentiableAt_sectionCoord σ (Eframe i) ((hEf_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtVi : alongCurve (leviCivitaConnection I M) σ Vi s = deriv χ s • Eframe i s := by
      simpa only [alongCurveWithin_univ, derivWithin_univ, hEf_par i s, smul_zero, add_zero] using
        alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i) χ univ
          (hχ_deriv s).differentiableAt.differentiableWithinAt hEf_coord.differentiableWithinAt
    have hnorm_Ef : inner ℝ (Eframe i s) (Eframe i s) = 1 := by
      simpa only [↓reduceIte] using hEf_inner i i s
    rw [hDtVi, real_inner_smul_left, real_inner_smul_right, hnorm_Ef]
    dsimp only [Vi]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  let cov := leviCivitaConnection I M
  let term : Fin (Module.finrank ℝ (TangentSpace I q)) → ℝ → ℝ := fun i s ↦
    (deriv χ s) ^ 2 - (χ s) ^ 2 * inner ℝ (cov.curvatureTensor (σ s) (Eframe i s)
      (curveVelocity I σ s) (curveVelocity I σ s)) (Eframe i s)
  have hχd_cont : Continuous (deriv χ) := hχ_sm.continuous_deriv (by simp)
  have hint_each : ∀ i, IntervalIntegrable (term i) volume 0 L := fun i ↦ by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (curveVelocity I σ s)) (Icc 0 L) := by
      have hv : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLiftWithin I σ univ) univ :=
        (isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      refine (hv.mono (subset_univ _)).congr fun s _ ↦ ?_
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hEf_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (Eframe i s)) (Icc 0 L) := (hEf_sm i).contMDiffOn
    have hcurv_cont : ContinuousOn (fun s ↦
        inner ℝ (cov.curvatureTensor (σ s) (Eframe i s)
          (curveVelocity I σ s) (curveVelocity I σ s)) (Eframe i s)) (Icc 0 L) :=
      continuousOn_inner_sectionAlong
        (contMDiffOn_curvatureTensor_sectionAlong cov hEf_on hvel_sm hvel_sm).continuousOn
        (hEf_sm i).continuous.continuousOn
    exact ((hχd_cont.pow 2).continuousOn.sub
      (((hχ_sm.continuous.pow 2).continuousOn).mul hcurv_cont)).intervalIntegrable_of_Icc hL_pos.le
  have hsum_Ric : ∀ s : ℝ,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I q)),
        inner ℝ (cov.curvatureTensor (σ s) (Eframe i s)
          (curveVelocity I σ s) (curveVelocity I σ s)) (Eframe i s) =
        cov.ricciTensor (γ (L - s)) (curveVelocity I γ (L - s))
          (curveVelocity I γ (L - s)) := fun s ↦ by
    rw [sum_inner_curvatureTensor_eq_ricciTensor (fun i j ↦ hEf_inner i j s)
      (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace])
      (curveVelocity I σ s), hσ_vel_raw s]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact congrArg (fun r ↦ cov.ricciTensor (γ r) (curveVelocity I γ r) (curveVelocity I γ r))
      (by ring)
  have hlap_g : laplaceBeltrami I g q =
      ∫ s in (0 : ℝ)..L, ((Module.finrank ℝ E : ℝ) * (deriv χ s) ^ 2 -
        (χ s) ^ 2 * cov.ricciTensor (γ (L - s))
          (curveVelocity I γ (L - s)) (curveVelocity I γ (L - s))) := by
    rw [laplaceBeltrami_eq_sum_hessian I g q b]
    simp_rw [hhess_each]
    change ∑ i, ∫ s in (0 : ℝ)..L, term i s = _
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_Ric s, TauCeti.finrank_tangentSpace]
  have hlap_u : laplaceBeltrami I g q =
      ∫ t in (0 : ℝ)..L, ((Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 -
        (Real.smoothTransition t) ^ 2 * cov.ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
    rw [hlap_g]
    have hch : ∀ s : ℝ,
        (Module.finrank ℝ E : ℝ) * (deriv χ s) ^ 2 -
          (χ s) ^ 2 * cov.ricciTensor (γ (L - s))
            (curveVelocity I γ (L - s)) (curveVelocity I γ (L - s)) =
        (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition (L - s)) ^ 2 -
          (Real.smoothTransition (L - s)) ^ 2 * cov.ricciTensor (γ (L - s))
            (curveVelocity I γ (L - s)) (curveVelocity I γ (L - s)) := fun s ↦ by
      rw [(hχ_deriv s).deriv, neg_sq]
    simp_rw [hch]
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦
      (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 -
        (Real.smoothTransition t) ^ 2 * cov.ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t)) L, sub_self, sub_zero]
  exact ⟨g, hg_sm, hg_q, hg_ge, hgrad_le, hgrad_g_eq, hlap_u⟩

/-- **Wei--Wylie smooth upper distance barrier**: for a fixed basepoint `p` and smooth gradient
Ricci soliton `(f, lam)` with `0 ≤ lam` on a complete positive-dimensional Riemannian manifold,
there is a uniform constant `C₀` (independent of `q`) such that for every `q` with `1 < dist p q`,
there exists a globally smooth upper support function `g : M → ℝ` near `q` satisfying
`g q = dist p q`, `dist p ≤ g` near `q`, `‖∇g(q)‖ ≤ 1`, and `Δ_f g(q) ≤ C₀`. -/
private theorem exists_smooth_dist_upperBarrier_weightedLaplacian [CompleteSpace M]
    (hdim : 0 < Module.finrank ℝ E) {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hlam : 0 ≤ lam) (p : M) :
    ∃ C₀ : ℝ, ∀ q : M, 1 < dist p q →
      ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ g q = dist p q ∧
        (∀ᶠ x in 𝓝 q, dist p x ≤ g x) ∧
        ‖mgradient I g q‖ ≤ 1 ∧ weightedLaplacian I f g q ≤ C₀ := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : ProperSpace M := properSpace_of_completeSpace I
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
  obtain ⟨Mψ0, hMψ0⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  set Mψ : ℝ := max 0 Mψ0
  have hMψ_nn : 0 ≤ Mψ := le_max_left 0 Mψ0
  have hMψ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mψ :=
    fun t ↦ (hMψ0 t).trans (le_max_right _ _)
  obtain ⟨Cf0, hCf0⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
    (continuous_norm_mgradient (hsol.contMDiff.of_le (by simp))).continuousOn
  set Cf : ℝ := max 0 Cf0
  have hCf_nn : 0 ≤ Cf := le_max_left 0 Cf0
  have hCf : ∀ y ∈ closedBall p 1, ‖mgradient I f y‖ ≤ Cf := fun y hy ↦
    (le_abs_self _).trans ((hCf0 y hy).trans (le_max_right 0 Cf0))
  refine ⟨(Module.finrank ℝ E : ℝ) * Mψ ^ 2 + 2 * Mψ * Cf, fun q hL_gt ↦ ?_⟩
  set L : ℝ := dist p q
  have hL_pos : 0 < L := by linarith
  have hcomp_all : ∀ x : M, expDomain I M x = univ := fun x ↦ expDomain_eq_univ_of_completeSpace x
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (I := I) (hcomp_all p) q
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
  set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul p u
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ_geo.contMDiff_infty
  have hγ0 : γ 0 = p := by simp [γ]
  have hγL : γ L = q := by
    dsimp only [γ, L]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
    have hJ : geodesicInterval I M p u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp_all p, preimage_univ]
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
  have hγ_min : ∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t := fun t ht ↦ by
    have hmin : dist p (riemannianExp I M p (L • u)) = ‖L • u‖ := by
      rw [show riemannianExp I M p (L • u) = q from hγL, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hL_pos.le]
    simpa only [zero_smul, riemannianExp_zero, zero_sub, abs_neg, abs_of_nonneg ht.1,
      hu_norm, mul_one] using dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin
      (left_mem_Icc.mpr hL_pos.le) ht
  obtain ⟨g, hg_sm, hg_q, hg_ge, hgrad_le, hgrad_g_eq, hlap_u⟩ :=
    exists_smooth_dist_upperBarrier_laplace hdim rfl hL_gt hγ_geo hγ0 hγL hγ_speed
  let cov := leviCivitaConnection I M
  have hRic_eq : ∀ t : ℝ,
      cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
        lam - deriv (deriv (f ∘ γ)) t := fun t ↦ by
    have hsol_t := hsol.bakryEmeryRicci_eq (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
    rw [bakryEmeryRicci_apply, real_inner_self_eq_norm_sq, hγ_speed t, one_pow, mul_one] at hsol_t
    let γt : ℝ → M := γ ∘ fun r ↦ (1 : ℝ) * r + t
    have hγt_geo : IsGeodesicCurve I γt := hγ_geo.comp_affine 1 t
    have hγt0 : γt 0 = γ t := by simp [γt]
    have hγt_vel0 :
        (hγt0 ▸ curveVelocity I γt 0 : TangentSpace I (γ t)) = curveVelocity I γ t := by
      have haff : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) * r + t) 1 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' 0).const_mul (1 : ℝ)).add_const t
      have hc := curveVelocity_comp haff ((hγ_sm (1 * 0 + t)).mdifferentiableAt (by simp))
      rw [show (1 : ℝ) * 0 + t = t by ring] at hc
      simp only [one_smul] at hc
      exact eq_of_heq ((eqRec_heq _ _).trans (heq_of_eq hc))
    have h2 := hasDerivAt_deriv_comp_geodesic_eq_hessian
      (hsol.contMDiff.contMDiffAt.of_le (by simp)) hγt_geo hγt0
    rw [hγt_vel0] at h2
    have hshift : ∀ r : ℝ, deriv (f ∘ γ) (r + t) = deriv (f ∘ γt) r := fun r ↦ by
      have hcomp : f ∘ γt = fun s ↦ (f ∘ γ) (s + t) := funext fun s ↦ by simp [γt]
      rw [hcomp, deriv_comp_add_const]
    have h3 : HasDerivAt (deriv (f ∘ γ)) (hessian I f (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) t := by
      let gshift : ℝ → ℝ := fun x ↦ x - t
      have hgshift : HasDerivAt gshift 1 t := (hasDerivAt_id' t).sub_const t
      have h2' : HasDerivAt (fun x ↦ deriv (f ∘ γ) (x + t))
          (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) (gshift t) := by
        simpa only [gshift, sub_self] using h2.congr_of_eventuallyEq (Eventually.of_forall hshift)
      have hsub : HasDerivAt (deriv (f ∘ γ))
          (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) * 1) t :=
        (h2'.comp t hgshift).congr_of_eventuallyEq
          (Eventually.of_forall fun y : ℝ ↦ by simp [gshift])
      simpa only [mul_one] using hsub
    linarith [h3.deriv]
  have hfg_cont : ContDiff ℝ ∞ (f ∘ γ) := (hsol.contMDiff.comp hγ_sm).contDiff
  have hfg_d1 : Continuous (deriv (f ∘ γ)) := hfg_cont.continuous_deriv (by simp)
  have hfg_d2 : Continuous (deriv (deriv (f ∘ γ))) := (hfg_cont.iterate_deriv 2).continuous
  have hψ_d1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hint_A :
      IntervalIntegrable
        (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2)
        volume 0 L :=
    (continuous_const.mul (hψ_d1.pow 2)).intervalIntegrable 0 L
  have hint_B :
      IntervalIntegrable (fun t : ℝ ↦ (Real.smoothTransition t) ^ 2 * lam) volume 0 L :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous.pow 2).mul
      continuous_const).intervalIntegrable 0 L
  have hint_C :
      IntervalIntegrable
        (fun t : ℝ ↦ (Real.smoothTransition t) ^ 2 * deriv (deriv (f ∘ γ)) t) volume 0 L :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous.pow 2).mul
      hfg_d2).intervalIntegrable 0 L
  have hlap_split : laplaceBeltrami I g q =
      (∫ t in (0 : ℝ)..L, (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2) -
      (∫ t in (0 : ℝ)..L, (Real.smoothTransition t) ^ 2 * lam) +
      (∫ t in (0 : ℝ)..L, (Real.smoothTransition t) ^ 2 * deriv (deriv (f ∘ γ)) t) := by
    rw [hlap_u, show dist p q = L from rfl]
    have hRic' : ∀ t : ℝ, (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t) = lam - deriv (deriv (f ∘ γ)) t := hRic_eq
    simp_rw [hRic', show ∀ a b c d : ℝ, a - b * (c - d) = a - b * c + b * d from
      fun _ _ _ _ ↦ by ring]
    rw [intervalIntegral.integral_add (hint_A.sub hint_B) hint_C,
      intervalIntegral.integral_sub hint_A hint_B]
  have hd_one_le : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht1
    · exact tendsto_nhds_unique
        (hψ_d1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
        (tendsto_const_nhds.congr' (eventually_of_mem
          (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))
          fun s hs ↦ (Real.smoothTransition.deriv_of_one_lt hs).symm))
    · exact Real.smoothTransition.deriv_of_one_lt ht1
  have hcont_ibp : Continuous fun t : ℝ ↦
      (2 * Real.smoothTransition t * deriv Real.smoothTransition t) * deriv (f ∘ γ) t :=
    ((continuous_const.mul (Real.smoothTransition.contDiff (n := 1)).continuous).mul
      hψ_d1).mul hfg_d1
  have hibp :
      ∫ t in (0 : ℝ)..L, (Real.smoothTransition t) ^ 2 * deriv (deriv (f ∘ γ)) t =
        deriv (f ∘ γ) L - ∫ t in (0 : ℝ)..1,
          (2 * Real.smoothTransition t * deriv Real.smoothTransition t) * deriv (f ∘ γ) t := by
    have hcont_u' : Continuous fun t : ℝ ↦
        2 * Real.smoothTransition t * deriv Real.smoothTransition t :=
      (continuous_const.mul (Real.smoothTransition.contDiff (n := 1)).continuous).mul hψ_d1
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := fun t ↦ Real.smoothTransition t ^ 2) (v := deriv (f ∘ γ))
      (u' := fun t ↦ 2 * Real.smoothTransition t * deriv Real.smoothTransition t)
      (v' := deriv (deriv (f ∘ γ)))
      (fun t _ ↦ ((Real.smoothTransition.contDiff (n := 1)).differentiable
        (by simp) t).hasDerivAt.pow 2 |>.congr_deriv (by simp))
      (fun t _ ↦ ((hfg_cont.of_le (by simp)).differentiable_deriv_two t).hasDerivAt)
      (hcont_u'.intervalIntegrable (μ := volume) 0 L)
      (hfg_d2.intervalIntegrable (μ := volume) 0 L)
    rw [Real.smoothTransition.one_of_one_le hL_gt.le, Real.smoothTransition.zero_of_nonpos le_rfl,
      one_pow, one_mul, zero_pow two_ne_zero, zero_mul, sub_zero] at h1
    rw [h1, sub_right_inj, ← intervalIntegral.integral_add_adjacent_intervals (b := (1 : ℝ))
      (hcont_ibp.intervalIntegrable (μ := volume) 0 1)
      (hcont_ibp.intervalIntegrable (μ := volume) 1 L)]
    have hzero_tail : ∫ t in (1 : ℝ)..L,
        (2 * Real.smoothTransition t * deriv Real.smoothTransition t) * deriv (f ∘ γ) t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hL_gt.le] at ht; simp [hd_one_le t ht.1], intervalIntegral.integral_zero]
    rw [hzero_tail, add_zero]
  have hderiv_fγ_L : deriv (f ∘ γ) L = inner ℝ (mgradient I f q) (mgradient I g q) := by
    have hcomp := hasDerivAt_comp_curve
      ((hsol.contMDiff (γ L)).mdifferentiableAt (by simp)) ((hγ_sm L).mdifferentiableAt (by simp))
    rw [hcomp.deriv]
    have hcast : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q'),
        mvfderiv I f q' u' = mvfderiv I f q (hq' ▸ u') := fun q' hq' u' ↦ by subst hq'; rfl
    rw [hcast (γ L) hγL (curveVelocity I γ L), inner_mgradient]
    refine congrArg (mvfderiv I f q) (eq_of_heq ((eqRec_heq _ _).trans ?_))
    exact (by rfl : HEq (curveVelocity I γ L) (curveVelocity I γ (dist p q))).trans
      (heq_of_eq hgrad_g_eq.symm)
  have htermA_le :
      ∫ t in (0 : ℝ)..L, (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 ≤
        (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by
    have hi01 : IntervalIntegrable
        (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2)
        volume 0 1 := (continuous_const.mul (hψ_d1.pow 2)).intervalIntegrable 0 1
    have hi1L : IntervalIntegrable
        (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2)
        volume 1 L := (continuous_const.mul (hψ_d1.pow 2)).intervalIntegrable 1 L
    rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1L]
    have htail : ∫ t in (1 : ℝ)..L,
        (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hL_gt.le] at ht; simp [hd_one_le t ht.1], intervalIntegral.integral_zero]
    rw [htail, add_zero]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2 ≤
          (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := fun t _ ↦ by
      rw [← sq_abs (deriv Real.smoothTransition t)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMψ t) 2)
        (Nat.cast_nonneg _)
    calc ∫ t in (0 : ℝ)..1, (Module.finrank ℝ E : ℝ) * (deriv Real.smoothTransition t) ^ 2
        ≤ ∫ _ in (0 : ℝ)..1, (Module.finrank ℝ E : ℝ) * Mψ ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hi01 intervalIntegrable_const hpt
      _ = (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by simp
  have htermB_nn : 0 ≤ ∫ t in (0 : ℝ)..L, (Real.smoothTransition t) ^ 2 * lam :=
    intervalIntegral.integral_nonneg hL_pos.le fun t _ ↦ mul_nonneg (sq_nonneg _) hlam
  have htermC_le : -∫ t in (0 : ℝ)..1,
      (2 * Real.smoothTransition t * deriv Real.smoothTransition t) * deriv (f ∘ γ) t ≤
        2 * Mψ * Cf := by
    have hint_neg : IntervalIntegrable (fun t : ℝ ↦
        -((2 * Real.smoothTransition t * deriv Real.smoothTransition t) * deriv (f ∘ γ) t))
        volume 0 1 := hcont_ibp.neg.intervalIntegrable (μ := volume) 0 1
    rw [← intervalIntegral.integral_neg]
    refine (intervalIntegral.integral_mono_on zero_le_one hint_neg
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ 2 * Mψ * Cf) volume 0 1)
      fun t ht ↦ ?_).trans_eq (by simp)
    have hdist_γt : γ t ∈ closedBall p 1 := by
      rw [mem_closedBall, dist_comm, hγ_min t ⟨ht.1, ht.2.trans hL_gt.le⟩]; exact ht.2
    have hd_fg_le : |deriv (f ∘ γ) t| ≤ Cf := by
      have hc := hasDerivAt_comp_curve ((hsol.contMDiff (γ t)).mdifferentiableAt (by simp))
        ((hγ_sm t).mdifferentiableAt (by simp))
      rw [hc.deriv, ← inner_mgradient]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hγ_speed t, mul_one]; exact hCf _ hdist_γt)
    have h1 : |((2 * Real.smoothTransition t * deriv Real.smoothTransition t) *
        deriv (f ∘ γ) t)| ≤ 2 * Mψ * Cf := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.smoothTransition.nonneg t)]
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.smoothTransition.le_one t) (hMψ t) (abs_nonneg _) zero_le_one) zero_le_two)
        hd_fg_le (abs_nonneg _) (by positivity)
      linarith
    exact (neg_le_abs _).trans h1
  refine ⟨g, hg_sm, hg_q, hg_ge, hgrad_le, ?_⟩
  rw [weightedLaplacian_def]
  linarith [hlap_split, hibp, hderiv_fγ_L, htermA_le, htermB_nn, htermC_le]

/-- **Chen--Zhang--Pigola--Rimoldi--Setti scalar curvature nonnegativity**: on any complete
boundaryless smooth Riemannian manifold $(M, g)$, a gradient Ricci soliton
$\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$ with $\lambda \ge 0$ (shrinking or steady) has
nonnegative scalar curvature $\mathrm{Scal}(x) \ge 0$ everywhere. -/
theorem scalarCurvature_nonneg_of_isGradientRicciSoliton [CompleteSpace M]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) (hlam : 0 ≤ lam) (x : M) :
    0 ≤ (leviCivitaConnection I M).scalarCurvature x := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : ProperSpace M := properSpace_of_completeSpace I
  set cov := leviCivitaConnection I M
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim
  · rw [cov.scalarCurvature_eq_sum x (stdOrthonormalBasis ℝ (TangentSpace I x))]
    have hfin0 : Module.finrank ℝ (TangentSpace I x) = 0 := by
      rw [TauCeti.finrank_tangentSpace, hdim0]
    simp [hfin0]
  obtain ⟨C₀, hC₀⟩ := exists_smooth_dist_upperBarrier_weightedLaplacian hdim hsol hlam x
  obtain ⟨Mθ0, hMθ0⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨Mθ20, hMθ20⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  set Mθ : ℝ := max 0 Mθ0; set Mθ2 : ℝ := max 0 Mθ20
  have hMθ_nn : 0 ≤ Mθ := le_max_left 0 Mθ0
  have hMθ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mθ :=
    fun t ↦ (hMθ0 t).trans (le_max_right _ _)
  have hMθ2 : ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ Mθ2 :=
    fun t ↦ (hMθ20 t).trans (le_max_right _ _)
  let θ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - t)
  have hθ_sm : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hθ_anti : Antitone θ := fun _ _ hab ↦ Real.smoothTransition.monotone (by linarith)
  have hθ_bounds : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1 :=
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ_one : ∀ t ≤ 1, θ t = 1 := fun _ ht ↦ Real.smoothTransition.one_of_one_le (by linarith)
  have hθ_zero : ∀ t, 2 ≤ t → θ t = 0 :=
    fun _ ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ_deriv_eq : ∀ s : ℝ, deriv θ s = -deriv Real.smoothTransition (2 - s) := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 - r) (-1 : ℝ) s := by
      simpa only [zero_sub] using (hasDerivAt_const s (2 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) (2 - s)).hasDerivAt
    change deriv (Real.smoothTransition ∘ fun r ↦ 2 - r) s = -deriv Real.smoothTransition (2 - s)
    simpa only [mul_neg_one] using (h2.comp s h1).deriv
  have hθ_d1 : ∀ t : ℝ, |deriv θ t| ≤ Mθ := fun t ↦ by rw [hθ_deriv_eq t, abs_neg]; exact hMθ _
  have hθ_d2 : ∀ t : ℝ, |deriv (deriv θ) t| ≤ Mθ2 := fun t ↦ by
    rw [show deriv θ = fun s ↦ -deriv Real.smoothTransition (2 - s) from funext hθ_deriv_eq]
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 - r) (-1 : ℝ) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 := ((Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two
      (2 - t)).hasDerivAt
    have hd2 := (h2.comp t h1).neg.deriv
    change deriv (fun s : ℝ ↦ -deriv Real.smoothTransition (2 - s)) t =
      -(deriv (deriv Real.smoothTransition) (2 - t) * -1) at hd2
    rw [hd2, mul_neg_one, neg_neg]; exact hMθ2 (2 - t)
  obtain ⟨Cbd, hCbd⟩ : ∃ Cbd : ℝ,
      Cbd = ((Module.finrank ℝ E : ℝ) / 2) * (2 * Mθ * max C₀ 0 + 2 * Mθ2 + 6 * Mθ ^ 2) :=
    ⟨_, rfl⟩
  have hbound : ∀ R : ℝ, 2 < R → -Cbd / R ≤ cov.scalarCurvature x := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    let Φ : M → ℝ := fun y ↦ θ (dist x y / R) ^ 2 * cov.scalarCurvature y
    have hΦ_cont : Continuous Φ :=
      ((hθ_sm.continuous.comp ((continuous_const.dist continuous_id).div_const R)).pow 2).mul
        cov.contMDiff_scalarCurvature.continuous
    have hx_mem : x ∈ closedBall x (2 * R) := mem_closedBall_self (by positivity)
    obtain ⟨q, -, hq_min⟩ :=
      (isCompact_closedBall x (2 * R)).exists_isMinOn ⟨x, hx_mem⟩ hΦ_cont.continuousOn
    have hΦx : Φ x = cov.scalarCurvature x := by
      dsimp only [Φ]; rw [dist_self, zero_div, hθ_one 0 zero_le_one, one_pow, one_mul]
    have hΦq_le : Φ q ≤ cov.scalarCurvature x := by rw [← hΦx]; exact hq_min hx_mem
    by_cases hΦq_nn : 0 ≤ Φ q
    · have hCbd_nn : 0 ≤ Cbd := by rw [hCbd]; positivity
      exact le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hCbd_nn) hR_pos.le)
        (hΦq_nn.trans hΦq_le)
    rw [not_le] at hΦq_nn
    have hSq_neg : cov.scalarCurvature q < 0 := by
      by_contra hSnn; rw [not_lt] at hSnn
      exact absurd (mul_nonneg (sq_nonneg _) hSnn) hΦq_nn.not_ge
    have hθq_pos : 0 < θ (dist x q / R) := by
      refine lt_of_le_of_ne (hθ_bounds _).1 (Ne.symm fun hz ↦ ?_)
      simp [Φ, hz] at hΦq_nn
    have hdist_lt : dist x q < 2 * R := by
      by_contra hge; rw [not_lt] at hge
      rw [hθ_zero _ ((le_div_iff₀ hR_pos).mpr (by linarith))] at hθq_pos
      exact lt_irrefl 0 hθq_pos
    have hq_nhds : closedBall x (2 * R) ∈ 𝓝 q := mem_of_superset (isOpen_ball.mem_nhds
      (show q ∈ ball x (2 * R) by simpa only [mem_ball, dist_comm] using hdist_lt))
      ball_subset_closedBall
    have hΦ_lmin : IsLocalMin Φ q := hq_min.isLocalMin hq_nhds
    by_cases hdist_le : dist x q ≤ 3 / 2
    · have hΦq_eq_S : Φ q = cov.scalarCurvature q := by
        dsimp only [Φ]; rw [hθ_one _ ((div_le_one hR_pos).mpr (by linarith)), one_pow, one_mul]
      have hS_lmin : IsLocalMin cov.scalarCurvature q := by
        have hball_q : ball q (R - 3 / 2) ∈ 𝓝 q :=
          isOpen_ball.mem_nhds (mem_ball_self (by linarith))
        change ∀ᶠ y in 𝓝 q, cov.scalarCurvature q ≤ cov.scalarCurvature y
        filter_upwards [hΦ_lmin, hball_q] with y hy hyb
        have hdist_y : dist x y < R := by
          have hy' : dist q y < R - 3 / 2 := by simpa [mem_ball, dist_comm] using hyb
          linarith [dist_triangle x q y]
        have hΦy : Φ y = cov.scalarCurvature y := by
          dsimp only [Φ]; rw [hθ_one _ ((div_le_one hR_pos).mpr hdist_y.le), one_pow, one_mul]
        rw [← hΦq_eq_S, ← hΦy]; exact hy
      have hgrad_S : mgradient I cov.scalarCurvature q = 0 :=
        mgradient_eq_zero_iff.mpr (mem_criticalPoints.1 (hS_lmin.mem_criticalPoints (I := I)))
      have hwlap_S : 0 ≤ weightedLaplacian I f cov.scalarCurvature q := by
        rw [weightedLaplacian_def, hgrad_S, inner_zero_right, sub_zero]
        exact laplaceBeltrami_nonneg_of_isLocalMin
          (cov.contMDiff_scalarCurvature.contMDiffAt.of_le (by simp)) hS_lmin
      have hchen := weightedLaplacian_scalarCurvature_le hsol hdim q
      have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hdim
      have h1 : 2 * lam * cov.scalarCurvature q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hlam) hSq_neg.le
      have h2 : 0 < (2 / (Module.finrank ℝ E : ℝ)) * (cov.scalarCurvature q) ^ 2 :=
        mul_pos (div_pos two_pos hn_pos) (sq_pos_of_neg hSq_neg)
      linarith
    rw [not_le] at hdist_le
    obtain ⟨g, hg_sm, hg_q, hg_ge, hgradg_le, hwlapg_le⟩ := hC₀ q (by linarith)
    let ψR : M → ℝ := fun y ↦ θ (g y / R)
    let Φt : M → ℝ := fun y ↦ ψR y ^ 2 * cov.scalarCurvature y
    have hψR_sm : ContMDiff I 𝓘(ℝ) ∞ ψR :=
      (hθ_sm.comp (contDiff_id.div_const R)).contMDiff.comp hg_sm
    have hΦt_sm : ContMDiff I 𝓘(ℝ) ∞ Φt := (hψR_sm.pow 2).mul cov.contMDiff_scalarCurvature
    have hΦt_q : Φt q = Φ q := by dsimp only [Φt, ψR, Φ]; rw [hg_q]
    have hS_neg_nhds : ∀ᶠ y in 𝓝 q, cov.scalarCurvature y < 0 :=
      cov.contMDiff_scalarCurvature.continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hSq_neg)
    have hΦt_lmin : IsLocalMin Φt q := by
      change ∀ᶠ y in 𝓝 q, Φt q ≤ Φt y
      filter_upwards [hΦ_lmin, hg_ge, hS_neg_nhds] with y hy hy_ge hy_S
      have hθ_le : θ (g y / R) ≤ θ (dist x y / R) :=
        hθ_anti (div_le_div_of_nonneg_right hy_ge hR_pos.le)
      have hsq_le : θ (g y / R) ^ 2 ≤ θ (dist x y / R) ^ 2 :=
        (sq_le_sq₀ (hθ_bounds _).1 (hθ_bounds _).1).mpr hθ_le
      calc Φt q = Φ q := hΦt_q
        _ ≤ Φ y := hy
        _ ≤ Φt y := mul_le_mul_of_nonpos_right hsq_le hy_S.le
    have hΦt_crit : mgradient I Φt q = 0 :=
      mgradient_eq_zero_iff.mpr (mem_criticalPoints.1 (hΦt_lmin.mem_criticalPoints (I := I)))
    have hlap_Φt : 0 ≤ weightedLaplacian I f Φt q := by
      rw [weightedLaplacian_def, hΦt_crit, inner_zero_right, sub_zero]
      exact laplaceBeltrami_nonneg_of_isLocalMin (hΦt_sm.contMDiffAt.of_le (by simp)) hΦt_lmin
    have hψR_q_pos : 0 < ψR q := by dsimp only [ψR]; rwa [hg_q]
    have hψR_q_le : ψR q ≤ 1 := (hθ_bounds _).2
    have hsq_g : mgradient I (fun y ↦ ψR y ^ 2) q = (2 * ψR q) • mgradient I ψR q := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ψR q) (ψR q) := by
        simpa [mul_comm] using hasDerivAt_pow 2 (ψR q)
      have hc := mgradient_comp_deriv hp.differentiableAt (hψR_sm.mdifferentiable (by simp) q)
      rw [hp.deriv] at hc; exact hc
    have hgrad_rel : ψR q • mgradient I cov.scalarCurvature q =
        -(2 * cov.scalarCurvature q) • mgradient I ψR q := by
      have hmul_g := congrFun (mgradient_mul ((hψR_sm.pow 2).mdifferentiable (by simp))
        (cov.contMDiff_scalarCurvature.mdifferentiable (by simp))) q
      change mgradient I Φt q = _ at hmul_g
      rw [hΦt_crit, hsq_g, smul_smul] at hmul_g
      have hzero : ψR q • (ψR q • mgradient I cov.scalarCurvature q +
          (2 * cov.scalarCurvature q) • mgradient I ψR q) = 0 := by
        rw [smul_add, smul_smul, smul_smul, ← pow_two]
        calc ψR q ^ 2 • mgradient I cov.scalarCurvature q +
              (ψR q * (2 * cov.scalarCurvature q)) • mgradient I ψR q
            = ψR q ^ 2 • mgradient I cov.scalarCurvature q +
                (cov.scalarCurvature q * (2 * ψR q)) • mgradient I ψR q := by ring_nf
          _ = 0 := hmul_g.symm
      exact (smul_eq_zero.mp hzero).elim (fun hqz ↦ absurd hqz hψR_q_pos.ne')
        fun h ↦ (eq_neg_of_add_eq_zero_left h).trans (neg_smul _ _).symm
    have hwlap_Φt :
        weightedLaplacian I f Φt q = ψR q ^ 2 * weightedLaplacian I f cov.scalarCurvature q +
          2 * cov.scalarCurvature q * ψR q * weightedLaplacian I f ψR q -
            6 * cov.scalarCurvature q * ‖mgradient I ψR q‖ ^ 2 := by
      have hm1 := weightedLaplacian_mul f (hψR_sm.pow 2 |>.of_le (by simp))
        (cov.contMDiff_scalarCurvature.of_le (by simp)) q
      have hm2 := weightedLaplacian_comp f (contDiff_id.pow 2) (hψR_sm.of_le (by simp)) q
      have hd1 : deriv (fun t : ℝ ↦ t ^ 2) (ψR q) = 2 * ψR q := by simp
      have hd2 : deriv (deriv fun t : ℝ ↦ t ^ 2) (ψR q) = 2 := by
        rw [show (deriv fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t from funext fun t ↦ by simp]; simp
      change weightedLaplacian I f Φt q = _ at hm1
      change weightedLaplacian I f (fun y ↦ ψR y ^ 2) q =
        deriv (fun t : ℝ ↦ t ^ 2) (ψR q) * weightedLaplacian I f ψR q +
          deriv (deriv fun t : ℝ ↦ t ^ 2) (ψR q) * ‖mgradient I ψR q‖ ^ 2 at hm2
      rw [hm1, hm2, hd1, hd2, hsq_g]
      have hinn : inner ℝ ((2 * ψR q) • mgradient I ψR q) (mgradient I cov.scalarCurvature q) =
          -4 * cov.scalarCurvature q * ‖mgradient I ψR q‖ ^ 2 := by
        rw [real_inner_smul_left, show (2 * ψR q) * inner ℝ (mgradient I ψR q)
            (mgradient I cov.scalarCurvature q) = 2 * inner ℝ (mgradient I ψR q)
              (ψR q • mgradient I cov.scalarCurvature q) by rw [real_inner_smul_right]; ring,
          hgrad_rel, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      change _ = ψR q ^ 2 * weightedLaplacian I f cov.scalarCurvature q +
          2 * cov.scalarCurvature q * ψR q * weightedLaplacian I f ψR q -
            6 * cov.scalarCurvature q * ‖mgradient I ψR q‖ ^ 2
      rw [hinn]; ring
    have hgrad_ψR : ‖mgradient I ψR q‖ ≤ Mθ / R := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t / R) (1 / R) (g q) := (hasDerivAt_id' (g q)).div_const R
      have h2 : HasDerivAt θ (deriv θ (g q / R)) (g q / R) :=
        (hθ_sm.differentiable (by simp) _).hasDerivAt
      have hdiff_comp : HasDerivAt (θ ∘ fun t : ℝ ↦ t / R) (deriv θ (g q / R) / R) (g q) :=
        (h2.comp (g q) h1).congr_deriv
          (show deriv θ (g q / R) * (1 / R) = deriv θ (g q / R) / R by ring)
      have hm := mgradient_comp_deriv hdiff_comp.differentiableAt
        (hg_sm.mdifferentiable (by simp) q)
      change mgradient I ((θ ∘ fun t : ℝ ↦ t / R) ∘ g) q = _ at hm
      rw [show ψR = (θ ∘ fun t : ℝ ↦ t / R) ∘ g from rfl, hm, hdiff_comp.deriv,
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos]
      exact (mul_le_mul (div_le_div_of_nonneg_right (hθ_d1 _) hR_pos.le) hgradg_le
        (norm_nonneg _) (div_nonneg hMθ_nn hR_pos.le)).trans_eq (mul_one _)
    have hwlap_ψR : 2 * Φ q * ψR q * weightedLaplacian I f ψR q ≤
        2 * (-Φ q) * Mθ * max C₀ 0 / R + 2 * (-Φ q) * Mθ2 / R ^ 2 := by
      let ϕ : ℝ → ℝ := fun t ↦ θ (t / R)
      have hϕ_sm : ContDiff ℝ 2 ϕ := (hθ_sm.comp (contDiff_id.div_const R)).of_le (by simp)
      have hw := weightedLaplacian_comp f hϕ_sm (hg_sm.of_le (by simp)) q
      have hϕd1_at : ∀ t : ℝ, deriv ϕ t = deriv θ (t / R) / R := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) t := (hasDerivAt_id' t).div_const R
        have h2 : HasDerivAt θ (deriv θ (t / R)) (t / R) :=
          (hθ_sm.differentiable (by simp) _).hasDerivAt
        change deriv (θ ∘ fun s : ℝ ↦ s / R) t = deriv θ (t / R) / R
        simpa [div_eq_mul_inv] using (h2.comp t h1).deriv
      have hϕd2 : deriv (deriv ϕ) (g q) = deriv (deriv θ) (g q / R) / R ^ 2 := by
        rw [show deriv ϕ = fun t ↦ deriv θ (t / R) / R from funext hϕd1_at]
        have h1 : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) (g q) :=
          (hasDerivAt_id' (g q)).div_const R
        have h2 := ((hθ_sm.of_le (by simp)).differentiable_deriv_two (g q / R)).hasDerivAt
        have hc := ((h2.comp (g q) h1).div_const R).deriv
        change deriv (fun s : ℝ ↦ deriv θ (s / R) / R) (g q) =
          deriv (deriv θ) (g q / R) * (1 / R) / R at hc
        rw [hc]; ring
      change weightedLaplacian I f ψR q = _ at hw
      rw [hw, hϕd1_at (g q), hϕd2]
      have hθ_deriv_nonpos : deriv θ (g q / R) ≤ 0 := hθ_anti.deriv_nonpos
      have hΦ_neg : Φ q < 0 := hΦq_nn
      have hΦ_neg_nn : 0 ≤ -Φ q := (neg_pos.mpr hΦ_neg).le
      have hcoef1_nn : 0 ≤ 2 * Φ q * ψR q * (deriv θ (g q / R) / R) := by
        rw [show 2 * Φ q * ψR q * (deriv θ (g q / R) / R) =
          (Φ q * deriv θ (g q / R)) * (2 * ψR q / R) by ring]
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hΦ_neg.le hθ_deriv_nonpos) (by positivity)
      have hterm1 : 2 * Φ q * ψR q * ((deriv θ (g q / R) / R) * weightedLaplacian I f g q) ≤
          2 * (-Φ q) * Mθ * max C₀ 0 / R := by
        have hmul := mul_le_mul_of_nonneg_left (hwlapg_le.trans (le_max_left C₀ 0)) hcoef1_nn
        have hneg_abs : -(deriv θ (g q / R)) ≤ Mθ := by
          simpa only [← abs_of_nonpos hθ_deriv_nonpos] using hθ_d1 (g q / R)
        have hbound2 : 2 * (-Φ q) * ψR q * (-(deriv θ (g q / R))) * max C₀ 0 / R ≤
            2 * (-Φ q) * 1 * Mθ * max C₀ 0 / R := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (le_max_right C₀ 0))
            hR_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hψR_q_le (by positivity)) hneg_abs
            (neg_nonneg.mpr hθ_deriv_nonpos) (by positivity)
        linarith [show 2 * Φ q * ψR q * ((deriv θ (g q / R) / R) * weightedLaplacian I f g q) =
          2 * Φ q * ψR q * (deriv θ (g q / R) / R) * weightedLaplacian I f g q by ring,
          show 2 * Φ q * ψR q * (deriv θ (g q / R) / R) * max C₀ 0 =
            2 * (-Φ q) * ψR q * (-(deriv θ (g q / R))) * max C₀ 0 / R by ring,
          show 2 * (-Φ q) * 1 * Mθ * max C₀ 0 / R = 2 * (-Φ q) * Mθ * max C₀ 0 / R by ring]
      have hterm2 :
          2 * Φ q * ψR q * ((deriv (deriv θ) (g q / R) / R ^ 2) * ‖mgradient I g q‖ ^ 2) ≤
            2 * (-Φ q) * Mθ2 / R ^ 2 := by
        have hle_abs := le_abs_self
          (2 * Φ q * ψR q * ((deriv (deriv θ) (g q / R) / R ^ 2) * ‖mgradient I g q‖ ^ 2))
        have h1_abs : |2 * Φ q * ψR q| = 2 * (-Φ q) * ψR q := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_neg hΦ_neg, abs_of_nonneg hψR_q_pos.le]
        rw [abs_mul, h1_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hR_pos),
          abs_pow, abs_norm] at hle_abs
        refine hle_abs.trans ?_
        have hb2 : 2 * (-Φ q) * ψR q *
            ((|deriv (deriv θ) (g q / R)| / R ^ 2) * ‖mgradient I g q‖ ^ 2) ≤
            2 * (-Φ q) * 1 * ((Mθ2 / R ^ 2) * 1 ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hψR_q_le (by positivity))
            (mul_le_mul (div_le_div_of_nonneg_right (hθ_d2 _) (sq_nonneg R))
              (pow_le_pow_left₀ (norm_nonneg _) hgradg_le 2) (by positivity) (by positivity))
            (by positivity) (by positivity)
        exact hb2.trans_eq (by ring)
      calc 2 * Φ q * ψR q * (deriv θ (g q / R) / R * weightedLaplacian I f g q +
              deriv (deriv θ) (g q / R) / R ^ 2 * ‖mgradient I g q‖ ^ 2)
          = 2 * Φ q * ψR q * ((deriv θ (g q / R) / R) * weightedLaplacian I f g q) +
              2 * Φ q * ψR q * ((deriv (deriv θ) (g q / R) / R ^ 2) * ‖mgradient I g q‖ ^ 2) := by
            ring
        _ ≤ 2 * (-Φ q) * Mθ * max C₀ 0 / R + 2 * (-Φ q) * Mθ2 / R ^ 2 := add_le_add hterm1 hterm2
    have hmul_sq : 0 ≤ ψR q ^ 4 * weightedLaplacian I f cov.scalarCurvature q +
        2 * Φ q * ψR q * weightedLaplacian I f ψR q - 6 * Φ q * ‖mgradient I ψR q‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlap_Φt (sq_nonneg (ψR q))
      rw [hwlap_Φt] at h1
      have hid : ψR q ^ 2 * (ψR q ^ 2 * weightedLaplacian I f cov.scalarCurvature q +
            2 * cov.scalarCurvature q * ψR q * weightedLaplacian I f ψR q -
              6 * cov.scalarCurvature q * ‖mgradient I ψR q‖ ^ 2) =
          ψR q ^ 4 * weightedLaplacian I f cov.scalarCurvature q +
            2 * Φ q * ψR q * weightedLaplacian I f ψR q -
              6 * Φ q * ‖mgradient I ψR q‖ ^ 2 := by dsimp only [Φ, ψR]; rw [hg_q]; ring
      linarith
    have hchen_mul : ψR q ^ 4 * weightedLaplacian I f cov.scalarCurvature q ≤
        -(2 / (Module.finrank ℝ E : ℝ)) * Φ q ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (weightedLaplacian_scalarCurvature_le hsol hdim q)
        (pow_nonneg hψR_q_pos.le 4)
      have hid1 : ψR q ^ 4 * (2 * lam * cov.scalarCurvature q) = 2 * lam * ψR q ^ 2 * Φ q := by
        dsimp only [Φ, ψR]; rw [hg_q]; ring
      have hid2 : ψR q ^ 4 * ((2 / (Module.finrank ℝ E : ℝ)) * cov.scalarCurvature q ^ 2) =
          (2 / (Module.finrank ℝ E : ℝ)) * Φ q ^ 2 := by dsimp only [Φ, ψR]; rw [hg_q]; ring
      have hlam_np : 2 * lam * ψR q ^ 2 * Φ q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg zero_le_two hlam) (sq_nonneg _))
          hΦq_nn.le
      linarith
    have hterm6 : -6 * Φ q * ‖mgradient I ψR q‖ ^ 2 ≤ 6 * (-Φ q) * Mθ ^ 2 / R ^ 2 := by
      have hsq : ‖mgradient I ψR q‖ ^ 2 ≤ (Mθ / R) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (div_nonneg hMθ_nn hR_pos.le)).mpr hgrad_ψR
      have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 6 * (-Φ q) by linarith)
      linarith [show 6 * (-Φ q) * (Mθ / R) ^ 2 = 6 * (-Φ q) * Mθ ^ 2 / R ^ 2 by ring]
    have hineq_all : (2 / (Module.finrank ℝ E : ℝ)) * (-Φ q) ^ 2 ≤
        (-Φ q) * (2 * Mθ * max C₀ 0 / R + (2 * Mθ2 + 6 * Mθ ^ 2) / R ^ 2) := by
      have hsum : 0 ≤ -(2 / (Module.finrank ℝ E : ℝ)) * Φ q ^ 2 +
          (2 * (-Φ q) * Mθ * max C₀ 0 / R + 2 * (-Φ q) * Mθ2 / R ^ 2) +
          6 * (-Φ q) * Mθ ^ 2 / R ^ 2 := by linarith
      have hid1 : (-Φ q) ^ 2 = Φ q ^ 2 := neg_sq _
      have hid2 : 2 * (-Φ q) * Mθ * max C₀ 0 / R + 2 * (-Φ q) * Mθ2 / R ^ 2 +
          6 * (-Φ q) * Mθ ^ 2 / R ^ 2 =
          (-Φ q) * (2 * Mθ * max C₀ 0 / R + (2 * Mθ2 + 6 * Mθ ^ 2) / R ^ 2) := by ring
      linarith
    have hdiv_Φ : (2 / (Module.finrank ℝ E : ℝ)) * (-Φ q) ≤
        2 * Mθ * max C₀ 0 / R + (2 * Mθ2 + 6 * Mθ ^ 2) / R ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (neg_pos.mpr hΦq_nn)
      calc (-Φ q) * ((2 / (Module.finrank ℝ E : ℝ)) * (-Φ q))
          = (2 / (Module.finrank ℝ E : ℝ)) * (-Φ q) ^ 2 := by ring
        _ ≤ (-Φ q) * (2 * Mθ * max C₀ 0 / R + (2 * Mθ2 + 6 * Mθ ^ 2) / R ^ 2) := hineq_all
    have hR_le : (2 * Mθ2 + 6 * Mθ ^ 2) / R ^ 2 ≤ (2 * Mθ2 + 6 * Mθ ^ 2) / R := by
      refine div_le_div_of_nonneg_left (by positivity) hR_pos ?_
      rw [sq]; exact le_mul_of_one_le_right hR_pos.le (by linarith)
    have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hdim
    have hneg_Φ_le : -Φ q ≤ Cbd / R := by
      have h1 : (2 / (Module.finrank ℝ E : ℝ)) * (-Φ q) ≤
          (2 * Mθ * max C₀ 0 + (2 * Mθ2 + 6 * Mθ ^ 2)) / R := by
        linarith [show (2 * Mθ * max C₀ 0 + (2 * Mθ2 + 6 * Mθ ^ 2)) / R =
          2 * Mθ * max C₀ 0 / R + (2 * Mθ2 + 6 * Mθ ^ 2) / R by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Module.finrank ℝ E : ℝ) / 2 by positivity)
      have hl : (Module.finrank ℝ E : ℝ) / 2 * ((2 / (Module.finrank ℝ E : ℝ)) * (-Φ q)) =
          -Φ q := by field_simp [hn_pos.ne']
      have hr : (Module.finrank ℝ E : ℝ) / 2 *
          ((2 * Mθ * max C₀ 0 + (2 * Mθ2 + 6 * Mθ ^ 2)) / R) = Cbd / R := by rw [hCbd]; ring
      linarith
    calc -Cbd / R = -(Cbd / R) := by rw [neg_div]
      _ ≤ Φ q := neg_le.mp hneg_Φ_le
      _ ≤ cov.scalarCurvature x := hΦq_le
  by_contra hlt; rw [not_le] at hlt; change cov.scalarCurvature x < 0 at hlt
  obtain ⟨S₀, hS₀_eq⟩ : ∃ S₀ : ℝ, S₀ = -cov.scalarCurvature x := ⟨_, rfl⟩
  have hS_pos : 0 < S₀ := hS₀_eq ▸ neg_pos.mpr hlt
  have hC_nn : 0 ≤ Cbd := by rw [hCbd]; positivity
  obtain ⟨R₀, hR₀_gt2, hR₀_ge⟩ : ∃ R₀ : ℝ, 2 < R₀ ∧ 2 * Cbd / S₀ < R₀ :=
    ⟨max 3 (2 * Cbd / S₀ + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
  have h2 : S₀ ≤ Cbd / R₀ := by
    have hb := hbound R₀ hR₀_gt2; rw [neg_div] at hb; exact hS₀_eq ▸ neg_le.mp hb
  have h3 : S₀ * R₀ ≤ Cbd := (le_div_iff₀ (by linarith : 0 < R₀)).mp h2
  have h4 : 2 * Cbd < S₀ * R₀ := ((div_lt_iff₀ hS_pos).mp hR₀_ge).trans_eq (mul_comm R₀ S₀)
  linarith
end WeiWylieAndChen
end Manifold
