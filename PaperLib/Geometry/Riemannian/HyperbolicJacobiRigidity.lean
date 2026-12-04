/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConformalGradientRigidity
public import PaperLib.Geometry.Riemannian.HyperbolicRadialExponential

import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Radial Hyperbolic Jacobi Rigidity and Horospherical Splitting

Formalizes the horospherical warped-product rigidity theorem (`C₁ < 0` regime of Kanai's theorem)
on a complete, connected, Hausdorff, boundaryless smooth Riemannian $(m + 1)$-manifold $(M, g)$
admitting a smooth function $s \ge B > 0$ satisfying
$$\mathrm{Hess}\,s = \alpha^2 s\,g, \qquad \|\nabla s\|_g^2 = \alpha^2(s^2 - B^2)$$
($\alpha > 0$). Combining `PaperLib.Geometry.Riemannian.HyperbolicRadialExponential` with an
explicit horospherical model $\mathbb{R} \times_{e^{\alpha\rho}} N$ over a complete Ricci-flat
$m$-manifold $N$, we construct a global smooth Riemannian isometry
$\mathbb{R} \times_{e^{\alpha\rho}} N \simeq_i M$
(`Manifold.exists_hyperbolic_warpedProd_of_min_point`).

## Main declarations

- `Manifold.exists_hyperbolic_warpedProd_of_min_point`: horospherical warped-product
  splitting `ℝ ×_{exp(α ·)} N ≃ᵢ M` over a complete Ricci-flat manifold `N` from a positive
  solution `s ≥ B > 0` to `Hess s = α² s g` with `‖∇s‖² = α² (s² - B²)`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace MeasureTheory Metric Module Set
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold
  RealInnerProductSpace TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

universe u

section Helpers

private lemma hasDerivAt_exp_mul (c r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * r)) r := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * r)).comp r ((hasDerivAt_id r).const_mul c)


private lemma mvfderiv_prod_fst_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g)
    {t : ℝ} {y : N} {d : ℝ} (hd : HasDerivAt (fun r : ℝ ↦ g (r, y)) d t)
    (s : TangentSpace 𝓘(ℝ, ℝ) t) :
    mvfderiv (𝓘(ℝ, ℝ).prod J) g (t, y)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y)).symm (s, 0)) =
      d * NormedSpace.fromTangentSpace t s := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r : ℝ ↦ (r, y)) t
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)).prod 0) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) y t)
  have hfeq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r : ℝ ↦ (r, y)) t s =
      (tangentSpaceProdEquiv (t, y)).symm (s, 0) := by
    rw [hf.mfderiv, tangentSpaceProdEquiv_symm_apply]; exact Prod.ext rfl rfl
  have hc := mfderiv_comp_apply t ((hg.mdifferentiable (by simp)) (t, y)) hf.mdifferentiableAt s
  rw [hfeq] at hc
  rw [mvfderiv_apply_eq_mfderiv_apply, ← hc]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun r : ℝ ↦ g (r, y)) t) s = _
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
  change NormedSpace.fromTangentSpace t s * d = d * NormedSpace.fromTangentSpace t s
  exact mul_comm _ _

private lemma mvfderiv_prod_snd_slice
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g)
    (t : ℝ) (y : N) (w : TangentSpace J y) :
    mvfderiv (𝓘(ℝ, ℝ).prod J) g (t, y)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y)).symm (0, w)) =
      mvfderiv J (fun z : N ↦ g (t, z)) y w := by
  have hf := (hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, ℝ)) t y).prodMk
    (hasMFDerivAt_id (I := J) y)
  have hmf1 : mfderiv J (𝓘(ℝ, ℝ).prod J) (fun z : N ↦ (t, z)) y =
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (TangentSpace J y)) := hf.mfderiv
  have hfeq : mfderiv J (𝓘(ℝ, ℝ).prod J) (fun z : N ↦ (t, z)) y w =
      (tangentSpaceProdEquiv (t, y)).symm (0, w) := by
    rw [hmf1, tangentSpaceProdEquiv_symm_apply]; rfl
  have hc := mfderiv_comp_apply y ((hg.mdifferentiable (by simp)) (t, y)) hf.mdifferentiableAt w
  rw [hfeq] at hc
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  exact hc.symm

private lemma edist_fst_le_pathELength_warpedProd
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {f : ℝ → ℝ} (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N f)
    {γ : ℝ → ℝ × N} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 γ (Icc a b)) :
    riemannianEDist 𝓘(ℝ, ℝ) (γ a).1 (γ b).1 ≤
      pathELength (𝓘(ℝ, ℝ).prod (𝓡 m)) γ a b := by
  refine (riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ)) (x := (γ a).1) (y := (γ b).1)
    (contMDiff_fst.comp_contMDiffOn hγ) rfl rfl hab).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
  have hγr := (hγ.contMDiffAt
    (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self)).mdifferentiableAt one_ne_zero
  have hfst := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) (n := ∞)).mdifferentiable
    (by simp) (γ r)
  set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ r (1 : TangentSpace 𝓘(ℝ, ℝ) r)
  have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) r (1 : TangentSpace 𝓘(ℝ, ℝ) r) =
      (tangentSpaceProdEquiv (γ r) v).1 := by
    rw [mfderiv_comp_apply r hfst hγr, mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) r 1‖ₑ ≤ ‖v‖ₑ
  rw [hchain, ← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖(tangentSpaceProdEquiv (γ r) v).1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq v, hwarp.inner_eq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (f (γ r).1), sq_nonneg ‖(tangentSpaceProdEquiv (γ r) v).2‖]
  nlinarith [norm_nonneg (tangentSpaceProdEquiv (γ r) v).1, norm_nonneg v]

private lemma edist_snd_le_warpedProd
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {f : ℝ → ℝ} (hf_pos : ∀ r : ℝ, 0 < f r)
    (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N f)
    {T R c_min : ℝ} (hc_min : 0 < c_min)
    (hf_min : ∀ r : ℝ, |r| ≤ T + R → c_min ≤ f r)
    {p q : ℝ × N} (hp : |p.1| ≤ T) :
    min (ENNReal.ofReal c_min * riemannianEDist (𝓡 m) p.2 q.2) (ENNReal.ofReal R) ≤
      riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) p q := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  by_cases hstay : ∀ u ∈ Icc (0 : ℝ) 1, |(γ u).1| ≤ T + R
  · refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left
      (riemannianEDist_le_pathELength (I := 𝓡 m) (x := p.2) (y := q.2)
        (contMDiff_snd.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one)
      zero_le).trans ?_)
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu := (hγ.contMDiffAt
      (mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Icc_self)).mdifferentiableAt one_ne_zero
    have hsnd := (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) (n := ∞)).mdifferentiable
      (by simp) (γ u)
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) (Prod.snd ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
        (tangentSpaceProdEquiv (γ u) v).2 := by
      rw [mfderiv_comp_apply u hsnd hγu, mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
    change ENNReal.ofReal c_min * ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) (Prod.snd ∘ γ) u 1‖ₑ ≤ ‖v‖ₑ
    rw [hchain, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc_min.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hf_ge : c_min ≤ f (γ u).1 := hf_min _ (hstay u (Ioo_subset_Icc_self hu))
    have hsq : (c_min * ‖(tangentSpaceProdEquiv (γ u) v).2‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq v, hwarp.inner_eq,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
      have h1 : c_min ^ 2 ≤ f (γ u).1 ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hc_min, abs_of_pos (hf_pos _)]; exact hf_ge)
      nlinarith [sq_nonneg ‖(tangentSpaceProdEquiv (γ u) v).1‖,
        sq_nonneg ‖(tangentSpaceProdEquiv (γ u) v).2‖]
    nlinarith [mul_nonneg hc_min.le (norm_nonneg (tangentSpaceProdEquiv (γ u) v).2), norm_nonneg v]
  · push Not at hstay
    obtain ⟨u₀, hu₀, hgt⟩ := hstay
    refine (min_le_right _ _).trans ?_
    have hlen_le : pathELength (𝓘(ℝ, ℝ).prod (𝓡 m)) γ 0 u₀ ≤
        pathELength (𝓘(ℝ, ℝ).prod (𝓡 m)) γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      exact lintegral_mono (indicator_le_indicator_of_subset (Ioo_subset_Ioo le_rfl hu₀.2)
        fun _ ↦ zero_le)
    have hed1 := edist_fst_le_pathELength_warpedProd hwarp hu₀.1
      (hγ.mono (Icc_subset_Icc_right hu₀.2))
    rw [h0, ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist, Real.dist_eq] at hed1
    have hdiff_ge : R ≤ |p.1 - (γ u₀).1| := by
      have htri := abs_sub_abs_le_abs_sub (γ u₀).1 p.1; rw [abs_sub_comm] at htri; linarith
    exact ((ENNReal.ofReal_le_ofReal hdiff_ge).trans hed1).trans hlen_le

private theorem isRiemannianManifold_ofRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
    IsRiemannianManifold I M := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact inferInstance

end Helpers

/-! ### Horospherical warped-product splitting (`C₁ < 0` regime) -/

section HyperbolicJacobiRigidity

private theorem isGeodesicallyCompleteAt_warpedProd_exp
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {α : ℝ} (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N (fun r ↦ Real.exp (α * r)))
    (hcompN : ∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y) :
    ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N) p := by
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  have _ : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, ℝ).prod (𝓡 m)) (n := ∞)
  have _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  have _ : LocallyCompactSpace (ℝ × N) := inferInstance
  let nMS : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 m) N
  have nRM : let _ : MetricSpace N := nMS; IsRiemannianManifold (𝓡 m) N := by
    let _ : MetricSpace N := nMS
    exact isRiemannianManifold_ofRiemannianMetric (𝓡 m) N
  have hCompleteN : @CompleteSpace N nMS.toUniformSpace := by
    let _ : MetricSpace N := nMS
    have _ : IsRiemannianManifold (𝓡 m) N := nRM
    obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
    exact (completeSpace_iff_isGeodesicallyCompleteAt y₀).mpr (hcompN y₀)
  let pMS : MetricSpace (ℝ × N) := MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)
  let _ : MetricSpace (ℝ × N) := pMS
  let _ : PseudoMetricSpace (ℝ × N) := pMS.toPseudoMetricSpace
  let _ : PseudoEMetricSpace (ℝ × N) := pMS.toPseudoMetricSpace.toPseudoEMetricSpace
  let _ : UniformSpace (ℝ × N) := pMS.toPseudoMetricSpace.toUniformSpace
  have _ : IsRiemannianManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N) :=
    isRiemannianManifold_ofRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)
  have hCompleteProd : CompleteSpace (ℝ × N) :=
    Metric.complete_of_cauchySeq_tendsto fun (u : ℕ → ℝ × N) hu ↦ by
    have hCauchy1 : CauchySeq (fun k : ℕ ↦ (u k).1) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨K, fun m' hm' k' hk' ↦ lt_of_le_of_lt ?_ (hK m' hm' k' hk')⟩
      have hed : riemannianEDist 𝓘(ℝ, ℝ) (u m').1 (u k').1 ≤
          riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) (u m') (u k') := by
        refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
        have hed_path := edist_fst_le_pathELength_warpedProd hwarp zero_le_one hγ
        rwa [h0, h1] at hed_path
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)),
        ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 m)), edist_dist, edist_dist,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed
    obtain ⟨t_lim, ht_lim⟩ := cauchySeq_tendsto_of_complete hCauchy1
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hCauchy1 1 zero_lt_one
    set T_bound : ℝ := |(u K₀).1| + 1
    have hu_bound : ∀ k ≥ K₀, |(u k).1| ≤ T_bound := fun k hk ↦ by
      have h1 := hK₀ k hk K₀ le_rfl; rw [Real.dist_eq] at h1
      have := abs_sub_abs_le_abs_sub (u k).1 (u K₀).1; linarith
    set c_min : ℝ := Real.exp (-|α| * (T_bound + 1))
    have hc_min : 0 < c_min := Real.exp_pos _
    have hProdEDist : ∀ δ > 0, ∃ K, ∀ m' ≥ K, ∀ k' ≥ K,
        riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) (u m') (u k') < ENNReal.ofReal δ := by
      intro δ hδ
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu δ hδ
      refine ⟨K, fun m' hm' k' hk' ↦ ?_⟩
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 m)), edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hδ]
      exact hK m' hm' k' hk'
    have hy_lim : ∃ y_lim : N, Tendsto (fun k : ℕ ↦ (u k).2) atTop (𝓝 y_lim) := by
      let _ : MetricSpace N := nMS
      have _ : IsRiemannianManifold (𝓡 m) N := nRM
      have _ : CompleteSpace N := hCompleteN
      have hCauchy2 : CauchySeq (fun k : ℕ ↦ (u k).2) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨K₁, hK₁⟩ := hProdEDist (min (c_min * ε / 2) (1 / 2))
          (lt_min (by positivity) (by norm_num))
        refine ⟨max K₀ K₁, fun m' hm' k' hk' ↦ ?_⟩
        have hlt := hK₁ m' (le_of_max_le_right hm') k' (le_of_max_le_right hk')
        have hle_min := edist_snd_le_warpedProd (fun _ ↦ Real.exp_pos _) hwarp (R := 1)
          hc_min (fun r hr ↦ Real.exp_le_exp.mpr (by
            have h1 := neg_le_of_abs_le (abs_mul α r ▸ mul_le_mul_of_nonneg_left hr (abs_nonneg α))
            linarith))
          (hu_bound m' (le_of_max_le_left hm')) (q := u k')
        rw [← IsRiemannianManifold.out (I := 𝓡 m), edist_dist,
          ← ENNReal.ofReal_mul hc_min.le] at hle_min
        have hlt_one : riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) (u m') (u k') < ENNReal.ofReal 1 :=
          lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _) (by norm_num)))
        have hlt_min : min (ENNReal.ofReal (c_min * dist (u m').2 (u k').2)) (ENNReal.ofReal 1) <
            ENNReal.ofReal 1 := lt_of_le_of_lt hle_min hlt_one
        have hlt_prod : ENNReal.ofReal (c_min * dist (u m').2 (u k').2) < ENNReal.ofReal 1 := by
          rcases min_lt_iff.mp hlt_min with h_l | h_r
          · exact h_l
          · exact absurd h_r (lt_irrefl _)
        rw [min_eq_left hlt_prod.le] at hle_min
        have hlt1 : riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) (u m') (u k') <
            ENNReal.ofReal (c_min * ε / 2) :=
          lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        have hlt_dist : ENNReal.ofReal (c_min * dist (u m').2 (u k').2) <
            ENNReal.ofReal (c_min * ε / 2) :=
          lt_of_le_of_lt hle_min hlt1
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt_dist
        nlinarith [mul_lt_mul_of_pos_left hlt_dist (inv_pos.mpr hc_min),
          inv_mul_cancel₀ hc_min.ne']
      exact cauchySeq_tendsto_of_complete hCauchy2
    obtain ⟨y_lim, hy_lim'⟩ := hy_lim
    exact ⟨(t_lim, y_lim), ht_lim.prodMk_nhds hy_lim'⟩
  exact fun p ↦ @TauCeti.Manifold.isGeodesicallyCompleteAt_of_completeSpace _ _ _ _ _
    (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N) pMS.toEMetricSpace _ _ _ _ _ _ _ hCompleteProd p

private theorem radial_potential_hessian
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m))) :
    let φ_N : N → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖(isoN z : EuclideanSpace ℝ (Fin m))‖ ^ 2
    let V_rad : (z : N) → TangentSpace (𝓡 m) z := fun z ↦
      mfderiv (𝓡 m) (𝓡 m) isoN.symm (isoN z)
        ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z))
    ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ_N ∧
    mgradient (𝓡 m) φ_N = V_rad ∧
    (∀ (z : N) (w : TangentSpace (𝓡 m) z),
      (leviCivitaConnection (𝓡 m) N) V_rad z w = w) := by
  let _ : IsManifold (𝓡 m) ((1 : ℕ∞ω) + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 m) 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 m) 1 (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let φ_N : N → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖(isoN z : EuclideanSpace ℝ (Fin m))‖ ^ 2
  have hφ_N_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ_N := contMDiff_const.mul
    ((contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ (n := ∞))).comp isoN.contMDiff)
  let V_rad : (z : N) → TangentSpace (𝓡 m) z := fun z ↦
    mfderiv (𝓡 m) (𝓡 m) isoN.symm (isoN z)
      ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z))
  have hV_rad_map : ∀ z : N,
      mfderiv (𝓡 m) (𝓡 m) isoN z (V_rad z) =
        (tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z) := fun z ↦ by
    have hd1 : HasMFDerivAt (𝓡 m) (𝓡 m) (⇑isoN) (isoN.symm (isoN z))
        (mfderiv (𝓡 m) (𝓡 m) (⇑isoN) (isoN.symm (isoN z))) :=
      ((isoN.contMDiff.mdifferentiable (by simp)) (isoN.symm (isoN z))).hasMFDerivAt
    have hd2 : HasMFDerivAt (𝓡 m) (𝓡 m) (⇑isoN.symm) (isoN z)
        (mfderiv (𝓡 m) (𝓡 m) (⇑isoN.symm) (isoN z)) :=
      ((isoN.symm.contMDiff.mdifferentiable (by simp)) (isoN z)).hasMFDerivAt
    have h_comp_id : (⇑isoN ∘ ⇑isoN.symm :
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = id :=
      funext fun x ↦ isoN.apply_symm_apply x
    have hc := (hd1.comp (isoN z) hd2).congr_of_eventuallyEq (f₁ := id)
      (Eventually.of_forall fun x ↦ (congrFun h_comp_id x).symm)
    have h_eq := congrArg
      (fun M' ↦ M' ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z)))
      (hc.mfderiv.symm.trans (mfderiv_id (I := 𝓡 m) (x := isoN z)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h_eq
    have hpt : (⇑isoN ∘ ⇑isoN.symm) (isoN z) = isoN z := congrFun h_comp_id (isoN z)
    have hcast := eq_of_heq (TauCeti.heq_tangentSpaceCast (I := 𝓡 m) hpt
      (mfderiv (𝓡 m) (𝓡 m) (⇑isoN) (isoN.symm (isoN z))
        (mfderiv (𝓡 m) (𝓡 m) (⇑isoN.symm) (isoN z)
          ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z)))))
    have h1 := hcast.symm.trans h_eq
    have hid' : isoN.symm (isoN z) = z := isoN.symm_apply_apply z
    have hbr : ∀ (y : N) (_ : y = z) (u : TangentSpace (𝓡 m) y),
        u ≍ V_rad z → mfderiv (𝓡 m) (𝓡 m) isoN y u = mfderiv (𝓡 m) (𝓡 m) isoN z (V_rad z) := by
      rintro _ rfl _ rfl; rfl
    rw [hbr (isoN.symm (isoN z)) hid' _ (by simp only [V_rad]; rfl)] at h1
    exact h1
  have hV_rad_grad : mgradient (𝓡 m) φ_N = V_rad := funext fun z ↦ by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, ← isoN.inner_mfderiv z, hV_rad_map z]
    change mvfderiv (𝓡 m) ((fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘
        isoN) z w =
      inner ℝ ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z))
        (mfderiv (𝓡 m) (𝓡 m) isoN z w)
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ (isoN z : EuclideanSpace ℝ (Fin m)))) (isoN z) :=
      ((hasFDerivAt_id (isoN z : EuclideanSpace ℝ (Fin m))).norm_sq).const_mul (1 / 2 : ℝ)
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply z
      (hfd.differentiableAt.mdifferentiableAt) ((isoN.contMDiff.mdifferentiable (by simp)) z),
      ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    change (1 / 2 : ℝ) * (2 * inner ℝ (isoN z : EuclideanSpace ℝ (Fin m))
        (NormedSpace.fromTangentSpace (isoN z) (mfderiv (𝓡 m) (𝓡 m) isoN z w))) =
      inner ℝ ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z))
        (mfderiv (𝓡 m) (𝓡 m) isoN z w)
    rw [inner_tangentSpace_vectorSpace]
    dsimp only [NormedSpace.fromTangentSpace]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change (1 / 2 : ℝ) * (2 * inner ℝ (isoN z : EuclideanSpace ℝ (Fin m))
        (NormedSpace.fromTangentSpace (isoN z) (mfderiv (𝓡 m) (𝓡 m) isoN z w))) =
      inner ℝ (isoN z : EuclideanSpace ℝ (Fin m))
        (NormedSpace.fromTangentSpace (isoN z) (mfderiv (𝓡 m) (𝓡 m) isoN z w))
    ring
  have hV_rad_cov : ∀ (z : N) (w : TangentSpace (𝓡 m) z),
      (leviCivitaConnection (𝓡 m) N) V_rad z w = w := fun z w ↦ by
    apply ext_inner_right ℝ; intro w'
    rw [← hV_rad_grad, ← hessian_def]
    dsimp only [φ_N]
    have hiso := isoN.isLocalRiemannianIsometry.hessian_comp
      (((contDiff_const (c := (1 / 2 : ℝ)).mul
        (contDiff_norm_sq ℝ (n := ∞))).contMDiff).of_le (by simp) (isoN z)) w w'
    change hessian (𝓡 m) ((fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ isoN)
      z w w' = _
    rw [hiso, ← isoN.inner_mfderiv z]
    let E_m := EuclideanSpace ℝ (Fin m)
    let V_euc : (x : E_m) → TangentSpace (𝓡 m) x := fun x ↦ (tangentSpaceCastModel (𝓡 m) x).symm x
    have hg_euc : mgradient (𝓡 m) (fun x : E_m ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = V_euc :=
      funext fun x ↦ by
        apply ext_inner_right ℝ; intro u'
        have hfd : HasFDerivAt (fun y : E_m ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
            ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
          ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
        rw [inner_mgradient, mvfderiv_eq_fderiv, hfd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
          V_euc, inner_tangentSpace_vectorSpace]
        dsimp only [NormedSpace.fromTangentSpace]
        rw [ContinuousLinearEquiv.apply_symm_apply]
        change (1 / 2 : ℝ) * (2 * inner ℝ x (NormedSpace.fromTangentSpace x u')) =
          inner ℝ x (NormedSpace.fromTangentSpace x u')
        ring
    rw [hessian_def, hg_euc]
    have hcov_euc : (leviCivitaConnection (𝓡 m) E_m) V_euc (isoN z)
        (mfderiv (𝓡 m) (𝓡 m) isoN z w) = mfderiv (𝓡 m) (𝓡 m) isoN z w := by
      apply (tangentSpaceCastModel (𝓡 m) (isoN z)).injective
      have hu : mfderiv (𝓡 m) (𝓡 m) isoN z w = (tangentSpaceCastModel (𝓡 m) (isoN z)).symm
          (tangentSpaceCastModel (𝓡 m) (isoN z) (mfderiv (𝓡 m) (𝓡 m) isoN z w)) :=
        ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm_apply_apply _).symm
      dsimp only [V_euc]
      change (tangentSpaceCastModel (𝓡 m) (isoN z)) ((leviCivitaConnection (𝓡 m) E_m)
        (id : E_m → E_m) (isoN z) (mfderiv (𝓡 m) (𝓡 m) isoN z w)) = _
      rw [hu, leviCivitaConnection_eq_fderiv_model_space differentiableAt_id, fderiv_id,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hcov_euc]
  exact ⟨hφ_N_sm, hV_rad_grad, hV_rad_cov⟩

private def hypS1 (α B : ℝ) (r : ℝ) : ℝ :=
  (B / 2) * (Real.exp (α * r) + Real.exp (-α * r))

private lemma hasDerivAt_hypS1 (α B r : ℝ) :
    HasDerivAt (hypS1 α B) ((B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r))) r := by
  have h1 := ((hasDerivAt_exp_mul α r).add (hasDerivAt_exp_mul (-α) r)).const_mul (B / 2)
  change HasDerivAt (hypS1 α B)
    ((B / 2) * (α * Real.exp (α * r) + -α * Real.exp (-α * r))) r at h1
  have hder : (B / 2) * (α * Real.exp (α * r) + -α * Real.exp (-α * r)) =
      (B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r)) := by ring
  exact hder ▸ h1

private def hypPhiN
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m))) (z : N) : ℝ :=
  (1 / 2 : ℝ) * ‖(isoN z : EuclideanSpace ℝ (Fin m))‖ ^ 2

private def hypVRad
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    (z : N) : TangentSpace (𝓡 m) z :=
  mfderiv (𝓡 m) (𝓡 m) isoN.symm (isoN z)
    ((tangentSpaceCastModel (𝓡 m) (isoN z)).symm (isoN z))

private def hypS2
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    (α B : ℝ) (p : ℝ × N) : ℝ :=
  (B * α ^ 2) * (Real.exp (α * p.1) * hypPhiN isoN p.2)

private lemma hypS1_hess
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {α B : ℝ} (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N (fun r ↦ Real.exp (α * r)))
    (p : ℝ × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    hessian (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS1 α B ∘ Prod.fst) p u v =
      α ^ 2 * hypS1 α B p.1 * inner ℝ u v -
        (B * α ^ 2) * Real.exp (α * p.1) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ((1 : ℕ∞ω) + 1) (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 2 (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  let f_exp : ℝ → ℝ := fun ρ ↦ Real.exp (α * ρ)
  have hf_exp_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f_exp :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hs₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (hypS1 α B) := contMDiff_iff_contDiff.mpr
    (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
  rw [hwarp.hessian_comp_fst ((hf_exp_sm.mdifferentiable (by simp)) p.1)
    ((hs₁_sm.of_le (by simp)) p.1) u v, inner_mgradient, hwarp.inner_eq]
  have hd1 : HasDerivAt (hypS1 α B)
      ((B * α / 2) * (Real.exp (α * p.1) - Real.exp (-α * p.1))) p.1 :=
    hasDerivAt_hypS1 α B p.1
  have hd2 : HasDerivAt (fun r : ℝ ↦ (B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r)))
      (α ^ 2 * hypS1 α B p.1) p.1 := by
    convert (((hasDerivAt_exp_mul α p.1).sub (hasDerivAt_exp_mul (-α) p.1)).const_mul
      (B * α / 2)) using 1
    dsimp only [hypS1]; ring
  have hgrad_s1 : mgradient 𝓘(ℝ, ℝ) (hypS1 α B) p.1 =
      (NormedSpace.fromTangentSpace p.1).symm
        ((B * α / 2) * (Real.exp (α * p.1) - Real.exp (-α * p.1))) := by
    apply ext_inner_right ℝ; intro w; rw [inner_mgradient, mvfderiv_eq_fderiv,
      hd1.hasFDerivAt.fderiv]
    simp only [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
    change NormedSpace.fromTangentSpace p.1 w *
        (B * α / 2 * (Real.exp (α * p.1) - Real.exp (-α * p.1))) =
      inner ℝ (B * α / 2 * (Real.exp (α * p.1) - Real.exp (-α * p.1)))
        (NormedSpace.fromTangentSpace p.1 w)
    simp [mul_comm]
  have hhess_s1 : hessian 𝓘(ℝ, ℝ) (hypS1 α B) p.1 (tangentSpaceProdEquiv p u).1
      (tangentSpaceProdEquiv p v).1 =
      α ^ 2 * hypS1 α B p.1 *
        inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 := by
    let V₁ : (r : ℝ) → TangentSpace 𝓘(ℝ, ℝ) r := fun r ↦
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm
        ((B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r)))
    have hg_s1 : mgradient 𝓘(ℝ, ℝ) (hypS1 α B) = V₁ := funext fun r ↦ by
      apply ext_inner_right ℝ; intro w; rw [inner_mgradient, mvfderiv_eq_fderiv]
      have hd' : HasDerivAt (hypS1 α B)
          ((B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r))) r :=
        hasDerivAt_hypS1 α B r
      rw [hd'.hasFDerivAt.fderiv]
      simp only [V₁, inner_tangentSpace_vectorSpace]
      change NormedSpace.fromTangentSpace r w *
          (B * α / 2 * (Real.exp (α * r) - Real.exp (-α * r))) =
        inner ℝ (NormedSpace.fromTangentSpace r
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm
            (B * α / 2 * (Real.exp (α * r) - Real.exp (-α * r)))))
          (NormedSpace.fromTangentSpace r w)
      change NormedSpace.fromTangentSpace r w *
          (B * α / 2 * (Real.exp (α * r) - Real.exp (-α * r))) =
        inner ℝ (B * α / 2 * (Real.exp (α * r) - Real.exp (-α * r)))
          (NormedSpace.fromTangentSpace r w)
      simp [mul_comm]
    rw [hessian_def, hg_s1]
    have hcov1 : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) V₁ p.1 (tangentSpaceProdEquiv p u).1 =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm
          (α ^ 2 * hypS1 α B p.1 *
            tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p u).1) := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).injective
      have hu : (tangentSpaceProdEquiv p u).1 = (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p u).1) :=
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm_apply_apply _).symm
      dsimp only [V₁]
      change (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1) ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        (fun r : ℝ ↦ (B * α / 2) * (Real.exp (α * r) - Real.exp (-α * r))) p.1
        (tangentSpaceProdEquiv p u).1) = _
      rw [hu, leviCivitaConnection_eq_fderiv_model_space hd2.differentiableAt,
        hd2.hasFDerivAt.fderiv, ContinuousLinearEquiv.apply_symm_apply]
      change (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p u).1) *
          (α ^ 2 * hypS1 α B p.1) =
        α ^ 2 * hypS1 α B p.1 * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p u).1
      exact mul_comm _ _
    rw [hcov1, inner_tangentSpace_vectorSpace]
    change inner ℝ (α ^ 2 * hypS1 α B p.1 *
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1)
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) = _
    simp only [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
    ring
  have hmv : mvfderiv 𝓘(ℝ, ℝ) f_exp p.1 (mgradient 𝓘(ℝ, ℝ) (hypS1 α B) p.1) =
      (B * α ^ 2 / 2) * (Real.exp (α * p.1) ^ 2 - 1) := by
    rw [hgrad_s1, mvfderiv_eq_fderiv, (hasDerivAt_exp_mul α p.1).hasFDerivAt.fderiv]
    have h1 : Real.exp (α * p.1) * Real.exp (-α * p.1) = 1 := by rw [← Real.exp_add]; simp
    change ((B * α / 2) * (Real.exp (α * p.1) - Real.exp (-α * p.1))) *
        (α * Real.exp (α * p.1)) = _
    linear_combination -(B * α ^ 2 / 2) * h1
  rw [hhess_s1, hmv]; dsimp only [f_exp, hypS1]
  have h_neg : -α * p.1 = -(α * p.1) := neg_mul α p.1
  have h1 : Real.exp (α * p.1) * Real.exp (-(α * p.1)) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (α * p.1) ^ 2 * Real.exp (-(α * p.1)) = Real.exp (α * p.1) := by
    calc Real.exp (α * p.1) ^ 2 * Real.exp (-(α * p.1))
        = Real.exp (α * p.1) * (Real.exp (α * p.1) * Real.exp (-(α * p.1))) := by ring
      _ = Real.exp (α * p.1) := by rw [h1, mul_one]
  rw [h_neg]
  linear_combination
    -(B * α ^ 2 / 2 * inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2) *
      hexp2

private lemma hypS2_grad
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    {α B : ℝ} (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N (fun r ↦ Real.exp (α * r)))
    (hφ_N_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (hypPhiN isoN))
    (hV_rad_grad : mgradient (𝓡 m) (hypPhiN isoN) = hypVRad isoN)
    (hs₂_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (hypS2 isoN α B))
    (p : ℝ × N) :
    tangentSpaceProdEquiv p (mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p) =
      ((NormedSpace.fromTangentSpace p.1).symm (α * hypS2 isoN α B p),
       (B * α ^ 2 * Real.exp (-α * p.1)) • hypVRad isoN p.2) := by
  apply (tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply ext_inner_right ℝ; intro w
  rw [inner_mgradient, hwarp.inner_eq, ContinuousLinearEquiv.apply_symm_apply]
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p
  have hw_split : w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.symm_apply_apply]
  have hd1 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p (e.symm ((e w).1, 0)) =
      (α * hypS2 isoN α B p) * NormedSpace.fromTangentSpace p.1 (e w).1 := by
    refine mvfderiv_prod_fst_hasDerivAt hs₂_sm ?_ (e w).1
    have h1 := ((hasDerivAt_exp_mul α p.1).mul_const (hypPhiN isoN p.2)).const_mul (B * α ^ 2)
    have h2 : (B * α ^ 2) * ((α * Real.exp (α * p.1)) * hypPhiN isoN p.2) =
        α * hypS2 isoN α B p := by dsimp only [hypS2]; ring
    exact h2 ▸ h1
  have hd2 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p (e.symm (0, (e w).2)) =
      (B * α ^ 2 * Real.exp (α * p.1)) * inner ℝ (hypVRad isoN p.2) (e w).2 := by
    rw [mvfderiv_prod_snd_slice hs₂_sm p.1 p.2 (e w).2]
    have hfun : (fun z : N ↦ hypS2 isoN α B (p.1, z)) =
        fun z : N ↦ (B * α ^ 2 * Real.exp (α * p.1)) • hypPhiN isoN z :=
      funext fun z ↦ by dsimp only [hypS2, smul_eq_mul]; ring
    have hcm := congrArg (fun L ↦ L (e w).2)
      (mvfderiv_const_smul (c := B * α ^ 2 * Real.exp (α * p.1))
        ((hφ_N_sm.mdifferentiable (by simp)) p.2))
    rw [hfun]
    change mvfderiv (𝓡 m) (fun z ↦ (B * α ^ 2 * Real.exp (α * p.1)) • hypPhiN isoN z) p.2
      (e w).2 = _
    rw [hcm, smul_apply, smul_eq_mul, ← inner_mgradient, hV_rad_grad]
  conv_lhs => rw [hw_split]; rw [map_add, hd1, hd2]
  have hexp_mul : Real.exp (α * p.1) ^ 2 * (B * α ^ 2 * Real.exp (-α * p.1)) =
      B * α ^ 2 * Real.exp (α * p.1) := by
    have h1 : Real.exp (α * p.1) * Real.exp (-α * p.1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (α * p.1) ^ 2 * (B * α ^ 2 * Real.exp (-α * p.1))
        = B * α ^ 2 * Real.exp (α * p.1) * (Real.exp (α * p.1) * Real.exp (-α * p.1)) := by ring
      _ = B * α ^ 2 * Real.exp (α * p.1) := by rw [h1, mul_one]
  rw [real_inner_smul_left, inner_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, mul_comm (NormedSpace.fromTangentSpace p.1 (e w).1)]
  simp only [RCLike.re_to_real]
  linear_combination (inner ℝ (hypVRad isoN p.2) (e w).2) * hexp_mul.symm

private def hypE1Base (r : ℝ) : TangentSpace 𝓘(ℝ, ℝ) r :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm (1 : ℝ)

private def hypE1 {m : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] (q : ℝ × N) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q :=
  prodVectorField hypE1Base (fun _ : N ↦ (0 : TangentSpace (𝓡 m) _)) q

private def hypE2
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    (q : ℝ × N) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q :=
  prodVectorField (fun _ : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) _)) (hypVRad isoN) q

private def hypGammaExp {N : Type u} (α B : ℝ) (q : ℝ × N) : ℝ :=
  B * α ^ 2 * Real.exp (-α * q.1)

private lemma hypS2_hess
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    {α B : ℝ} (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N (fun r ↦ Real.exp (α * r)))
    (hφ_N_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (hypPhiN isoN))
    (hV_rad_grad : mgradient (𝓡 m) (hypPhiN isoN) = hypVRad isoN)
    (hV_rad_cov : ∀ (z : N) (w : TangentSpace (𝓡 m) z),
      (leviCivitaConnection (𝓡 m) N) (hypVRad isoN) z w = w)
    (hs₂_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (hypS2 isoN α B))
    (hs₂_grad : ∀ p : ℝ × N,
      tangentSpaceProdEquiv p (mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p) =
        ((NormedSpace.fromTangentSpace p.1).symm (α * hypS2 isoN α B p),
         (B * α ^ 2 * Real.exp (-α * p.1)) • hypVRad isoN p.2))
    (p : ℝ × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    hessian (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p u v =
      α ^ 2 * hypS2 isoN α B p * inner ℝ u v +
        (B * α ^ 2) * Real.exp (α * p.1) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) ((1 : ℕ∞ω) + 1) (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 2 (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓡 m) ((1 : ℕ∞ω) + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle (𝓡 m) 1 (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [hessian_def]
  suffices hcov : (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N))
      (mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B)) p u =
      (α ^ 2 * hypS2 isoN α B p) • u +
        (B * α ^ 2 * Real.exp (-α * p.1)) •
          (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2) by
    rw [hcov, inner_add_left, real_inner_smul_left, real_inner_smul_left, hwarp.inner_eq p u v,
      hwarp.inner_eq p _ v, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
    have h1 : Real.exp (α * p.1) * Real.exp (-α * p.1) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (B * α ^ 2 * Real.exp (α * p.1) *
      inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2) * h1
  apply (tangentSpaceProdEquiv p).injective
  rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  let f_exp : ℝ → ℝ := fun ρ ↦ Real.exp (α * ρ)
  have hf_exp_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f_exp :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hE₁_base_sm : CMDiff 1 (T% hypE1Base) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := (1 : ℝ)))
  have hE₁_sm : CMDiff 1 (T% (hypE1 : (q : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q)) :=
    contMDiff_prodVectorField hE₁_base_sm (contMDiff_zeroSection ℝ (TangentSpace (𝓡 m)))
  have hV_rad_sm : CMDiff 1 (T% (hypVRad isoN)) := by
    have hm := contMDiff_mgradient (n := 1) (hφ_N_sm.of_le (by simp))
    rwa [hV_rad_grad] at hm
  have hE₂_sm : CMDiff 1 (T% (hypE2 isoN)) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hV_rad_sm
  have hγ_exp_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (hypGammaExp (N := N) α B) :=
    contMDiff_const.mul ((contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id))).comp contMDiff_fst)
  have hG_split : mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) =
      ((fun q : ℝ × N ↦ α * hypS2 isoN α B q) •
        (hypE1 : (q : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q)) +
      (hypGammaExp (N := N) α B • hypE2 isoN) := funext fun q ↦ by
    apply (tangentSpaceProdEquiv q).injective
    rw [hs₂_grad q, Pi.add_apply, map_add, Pi.smul_apply', Pi.smul_apply',
      map_smul, map_smul, hypE1, hypE2,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    ext <;> simp [hypGammaExp, hypE1Base, ← map_smul, NormedSpace.fromTangentSpace]
  have hE₁_cov : tangentSpaceProdEquiv p
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)) hypE1 p u) =
      (0, α • (tangentSpaceProdEquiv p u).2) := by
    change tangentSpaceProdEquiv p
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N))
        (prodVectorField hypE1Base (fun _ : N ↦ 0)) p u) = _
    rw [show (prodVectorField hypE1Base (fun _ : N ↦ (0 : TangentSpace (𝓡 m) _)) :
          (q : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q) = prodVectorField hypE1Base 0 from rfl,
      hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
        ((hf_exp_sm.mdifferentiable (by simp)) p.1)
        (hE₁_base_sm.mdifferentiableAt one_ne_zero) u]
    ext
    · apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).injective
      have hu : (tangentSpaceProdEquiv p u).1 = (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p u).1) :=
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm_apply_apply _).symm
      dsimp only [hypE1Base]
      change (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1)
        ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (fun _ : ℝ ↦ (1 : ℝ)) p.1
          (tangentSpaceProdEquiv p u).1) = 0
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (differentiableAt_const (1 : ℝ))]; simp
    · rw [mvfderiv_eq_fderiv, (hasDerivAt_exp_mul α p.1).hasFDerivAt.fderiv]
      simp [hypE1Base, NormedSpace.fromTangentSpace, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  have hE₂_cov : tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)) (hypE2 isoN) p u) =
      ((-Real.exp (α * p.1) *
          inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p u).2 (hypVRad isoN p.2)) •
          mgradient 𝓘(ℝ, ℝ) f_exp p.1,
       (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p u).2 +
         (mvfderiv 𝓘(ℝ, ℝ) f_exp p.1
           (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p u).1 / f_exp p.1) •
           hypVRad isoN p.2) := by
    change tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) p
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N))
        (prodVectorField (fun _ : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) _)) (hypVRad isoN)) p u) = _
    rw [hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      ((hf_exp_sm.mdifferentiable (by simp)) p.1)
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero)
      (hV_rad_sm.mdifferentiableAt one_ne_zero) u]
    ext
    · rw [show (fun _ : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) _)) = 0 from rfl,
        (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).isCovariantDerivativeOnUniv.zero]
      dsimp only [f_exp]; simp
    · dsimp only [f_exp]; rw [hV_rad_cov p.2]; simp only [map_zero, zero_div, zero_smul, add_zero]
  have hgrad_f : mgradient 𝓘(ℝ, ℝ) f_exp p.1 =
      (NormedSpace.fromTangentSpace p.1).symm (α * Real.exp (α * p.1)) := by
    apply ext_inner_right ℝ; intro w; rw [inner_mgradient, mvfderiv_eq_fderiv,
      (hasDerivAt_exp_mul α p.1).hasFDerivAt.fderiv]
    simp only [inner_tangentSpace_vectorSpace]
    change NormedSpace.fromTangentSpace p.1 w * (α * Real.exp (α * p.1)) =
      inner ℝ (α * Real.exp (α * p.1)) (NormedSpace.fromTangentSpace p.1 w)
    simp [mul_comm]
  have hs₂_u : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p u =
      (α * hypS2 isoN α B p) * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 +
        (B * α ^ 2 * Real.exp (α * p.1)) *
          inner ℝ (hypVRad isoN p.2) (tangentSpaceProdEquiv p u).2 := by
    rw [← inner_mgradient (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) (f := hypS2 isoN α B) u, hwarp.inner_eq,
      hs₂_grad p, real_inner_smul_left]
    dsimp only
    have he1 : Real.exp (α * p.1) * Real.exp (-α * p.1) = 1 := by rw [← Real.exp_add]; simp
    have hLHS1 : inner ℝ ((NormedSpace.fromTangentSpace p.1).symm (α * hypS2 isoN α B p))
          (tangentSpaceProdEquiv p u).1 =
        α * hypS2 isoN α B p * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 := by
      rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
      simp [mul_comm]
    rw [hLHS1]
    linear_combination (B * α ^ 2 * Real.exp (α * p.1) *
      inner ℝ (hypVRad isoN p.2) (tangentSpaceProdEquiv p u).2) * he1
  have hγ_u : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypGammaExp (N := N) α B) p u =
      (-B * α ^ 3 * Real.exp (-α * p.1)) *
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 := by
    have hh1 : HasDerivAt (fun r : ℝ ↦ B * α ^ 2 * Real.exp (-α * r))
        (-B * α ^ 3 * Real.exp (-α * p.1)) p.1 := by
      convert (hasDerivAt_exp_mul (-α) p.1).const_mul (B * α ^ 2) using 1; ring
    have hcomp_fst : (hypGammaExp (N := N) α B : ℝ × N → ℝ) =
        (fun r : ℝ ↦ B * α ^ 2 * Real.exp (-α * r)) ∘ Prod.fst := rfl
    have h1 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypGammaExp (N := N) α B) p u =
        mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ ↦ B * α ^ 2 * Real.exp (-α * r)) p.1
          (tangentSpaceProdEquiv p u).1 := by
      rw [hcomp_fst, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply p
        hh1.differentiableAt.mdifferentiableAt
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) (x := p)).mdifferentiableAt,
        mfderiv_fst, tangentSpaceProdEquiv_apply]
      rfl
    rw [h1, mvfderiv_eq_fderiv, hh1.hasFDerivAt.fderiv]
    change NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
        (-B * α ^ 3 * Real.exp (-α * p.1)) = _
    ring
  have hsm_a : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ)
      (fun q : ℝ × N ↦ α * hypS2 isoN α B q) p :=
    (contMDiff_const.mul hs₂_sm).mdifferentiable (by simp) p
  have hadd := (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)).isCovariantDerivativeOnUniv.add
    (hsm_a.smul_section (hE₁_sm.mdifferentiableAt one_ne_zero))
    (((hγ_exp_sm.mdifferentiable (by simp)) p).smul_section
      (hE₂_sm.mdifferentiableAt one_ne_zero))
  have hleib1 :=
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)).isCovariantDerivativeOnUniv.leibniz
      (hE₁_sm.mdifferentiableAt one_ne_zero) hsm_a
  have hleib2 :=
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)).isCovariantDerivativeOnUniv.leibniz
      (hE₂_sm.mdifferentiableAt one_ne_zero) ((hγ_exp_sm.mdifferentiable (by simp)) p)
  have hcov_split : (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N))
      (mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B)) p u =
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N))
        (((fun q : ℝ × N ↦ α * hypS2 isoN α B q) •
            (hypE1 : (q : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q)) +
          (hypGammaExp (N := N) α B • hypE2 isoN)) p u := by
    rw [hG_split]
  have hadd_u := congrArg (fun L ↦ L u) hadd
  have hleib1_u := congrArg (fun L ↦ L u) hleib1
  have hleib2_u := congrArg (fun L ↦ L u) hleib2
  rw [hcov_split, hadd_u, add_apply, hleib1_u, hleib2_u]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    hE₁_cov, hE₂_cov, hγ_u, hgrad_f]
  simp only [hypE1, hypE2, tangentSpaceProdEquiv_prodVectorField]
  have hαs₂_u : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun q : ℝ × N ↦ α * hypS2 isoN α B q) p u =
      α * mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS2 isoN α B) p u := by
    have hcm := congrArg (fun L ↦ L u)
      (mvfderiv_const_smul (c := α) ((hs₂_sm.mdifferentiable (by simp)) p))
    rw [smul_apply, smul_eq_mul] at hcm
    exact hcm
  rw [hαs₂_u, hs₂_u]
  have hexp_1 : Real.exp (α * p.1) * Real.exp (-α * p.1) = 1 := by rw [← Real.exp_add]; simp
  ext
  · apply (NormedSpace.fromTangentSpace p.1).injective
    simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, hypE1Base,
      smul_zero, add_zero, zero_add, smul_eq_mul, hypGammaExp]
    dsimp only [NormedSpace.fromTangentSpace]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_comm (tangentSpaceProdEquiv p u).2 (hypVRad isoN p.2)]
    linear_combination -(B * α ^ 3 * Real.exp (α * p.1) *
      inner ℝ (tangentSpaceProdEquiv p u).2 (hypVRad isoN p.2)) * hexp_1
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    have hd_f : mvfderiv 𝓘(ℝ, ℝ) f_exp p.1 (tangentSpaceProdEquiv p u).1 / f_exp p.1 =
        α * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 := by
      rw [mvfderiv_eq_fderiv, (hasDerivAt_exp_mul α p.1).hasFDerivAt.fderiv]
      change (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1) *
          (α * Real.exp (α * p.1)) / Real.exp (α * p.1) = _
      field_simp [Real.exp_ne_zero _]
    have hV_cancel :
        (hypGammaExp (N := N) α B p *
            (α * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1)) •
            hypVRad isoN p.2 +
          (-B * α ^ 3 * Real.exp (-α * p.1) *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1) •
            hypVRad isoN p.2 = 0 := by
      rw [← add_smul, show hypGammaExp (N := N) α B p *
            (α * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1) +
          -B * α ^ 3 * Real.exp (-α * p.1) *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 = 0 by
          dsimp only [hypGammaExp]; ring, zero_smul]
    have hV_zero :
        hypGammaExp (N := N) α B p • (tangentSpaceProdEquiv p u).2 +
          (hypGammaExp (N := N) α B p *
              (α * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1)) •
              hypVRad isoN p.2 +
          (-B * α ^ 3 * Real.exp (-α * p.1) *
              NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1) •
              hypVRad isoN p.2 =
        hypGammaExp (N := N) α B p • (tangentSpaceProdEquiv p u).2 := by
      rw [add_assoc, hV_cancel, add_zero]
    rw [hd_f, smul_add, smul_smul, smul_smul, hV_zero]
    rw [show α * hypS2 isoN α B p * α = α ^ 2 * hypS2 isoN α B p from by ring,
      show hypGammaExp (N := N) α B p = B * α ^ 2 * Real.exp (-α * p.1) from rfl]

private theorem exists_hyperbolic_model_potential
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    (isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)))
    {α B : ℝ}
    (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N (fun r ↦ Real.exp (α * r))) :
    ∃ (o_hyp : ℝ × N) (s_hyp : ℝ × N → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ s_hyp ∧
      s_hyp o_hyp = B ∧
      mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) s_hyp o_hyp = 0 ∧
      ∀ (p : ℝ × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
        hessian (𝓘(ℝ, ℝ).prod (𝓡 m)) s_hyp p u v = α ^ 2 * s_hyp p * inner ℝ u v := by
  let f_exp : ℝ → ℝ := fun ρ ↦ Real.exp (α * ρ)
  have hf_exp_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f_exp :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  obtain ⟨hφ_N_sm, hV_rad_grad, hV_rad_cov⟩ := radial_potential_hessian isoN
  change ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (hypPhiN isoN) at hφ_N_sm
  change mgradient (𝓡 m) (hypPhiN isoN) = hypVRad isoN at hV_rad_grad
  change ∀ (z : N) (w : TangentSpace (𝓡 m) z),
    (leviCivitaConnection (𝓡 m) N) (hypVRad isoN) z w = w at hV_rad_cov
  have hs₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (hypS1 α B) := contMDiff_iff_contDiff.mpr
    (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
  have hs₂_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (hypS2 isoN α B) :=
    contMDiff_const.mul ((hf_exp_sm.comp contMDiff_fst).mul (hφ_N_sm.comp contMDiff_snd))
  let s_hyp : ℝ × N → ℝ := (hypS1 α B ∘ Prod.fst) + hypS2 isoN α B
  have hs_hyp_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ s_hyp :=
    (hs₁_sm.comp contMDiff_fst).add hs₂_sm
  let o_hyp : ℝ × N := ((0 : ℝ), isoN.symm 0)
  have ho_hyp : s_hyp o_hyp = B := by
    simp [s_hyp, hypS1, hypS2, hypPhiN, o_hyp, Real.exp_zero]; ring
  have hs₂_grad := hypS2_grad isoN hwarp hφ_N_sm hV_rad_grad hs₂_sm
  have ho_hyp_grad : mgradient (𝓘(ℝ, ℝ).prod (𝓡 m)) s_hyp o_hyp = 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient,
      mvfderiv_add (((hs₁_sm.comp contMDiff_fst).mdifferentiable (by simp)) o_hyp)
        ((hs₂_sm.mdifferentiable (by simp)) o_hyp), add_apply,
      ← inner_mgradient (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) (f := hypS2 isoN α B) w,
      hwarp.inner_eq, hs₂_grad o_hyp]
    have hfst_d : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (hypS1 α B ∘ Prod.fst) o_hyp w = 0 := by
      have hd1 : HasDerivAt (hypS1 α B) 0 (0 : ℝ) := by
        simpa using hasDerivAt_hypS1 α B 0
      change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) (hypS1 α B ∘ Prod.fst) o_hyp w = 0
      rw [mfderiv_comp_apply o_hyp hd1.differentiableAt.mdifferentiableAt
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) (x := o_hyp)).mdifferentiableAt]
      have h0 : ∀ x : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (hypS1 α B) o_hyp.1)
          ((NormedSpace.fromTangentSpace o_hyp.1).symm x) = 0 := fun x ↦ by
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (hypS1 α B) 0) x = 0
        rw [hd1.hasFDerivAt.hasMFDerivAt.mfderiv]
        change (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) _ = (0 : ℝ)
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
      exact h0 (NormedSpace.fromTangentSpace o_hyp.1 _)
    rw [hfst_d]
    have hV0 : hypVRad isoN o_hyp.2 = 0 := by
      simp [hypVRad, o_hyp, isoN.apply_symm_apply]; rfl
    simp [hypS2, hypPhiN, o_hyp, hV0, smul_zero, inner_zero_left]
  refine ⟨o_hyp, s_hyp, hs_hyp_sm, ho_hyp, ho_hyp_grad, fun p u v ↦ ?_⟩
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 2 (ℝ × N) := IsManifold.of_le (n := ∞) (by simp)
  dsimp only [s_hyp]
  rw [hessian_add (I := 𝓘(ℝ, ℝ).prod (𝓡 m))
      ((hs₁_sm.comp contMDiff_fst).of_le (by simp)) (hs₂_sm.of_le (by simp)),
    Pi.add_apply, hypS1_hess hwarp,
    hypS2_hess isoN hwarp hφ_N_sm hV_rad_grad hV_rad_cov hs₂_sm hs₂_grad]
  dsimp only [Function.comp_def]
  ring

private structure HorosphereFiber (m : ℕ) : Type u where
  val : EuclideanSpace ℝ (Fin m)

private theorem exists_horospherical_model
    {m : ℕ} {α B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 m) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun y : N ↦ TangentSpace (𝓡 m) y))
      (g_warp : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (ℝ × EuclideanSpace ℝ (Fin m))
        (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)),
      (∀ p v w, g_warp.inner p v w =
        inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
          Real.exp (α * p.1) ^ 2 *
            inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) ∧
      (let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
         ⟨g_warp.toRiemannianMetric⟩
       ∃ (o_hyp : ℝ × N)
         (Φ_hyp : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp ≃ₘ^∞⟮
           𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N)),
        (∀ (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp),
          ‖mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) (𝓘(ℝ, ℝ).prod (𝓡 m))
              Φ_hyp v w‖ ^ 2 =
            @ite ℝ (v = 0) (Classical.propDecidable _) (‖w‖ ^ 2)
              ((inner ℝ v w / ‖v‖) ^ 2 +
                (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 *
                  (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2))) ∧
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y) ∧
        ∀ (y : N) (u v : TangentSpace (𝓡 m) y),
          (leviCivitaConnection (𝓡 m) N).ricciTensor y u v = 0) := by
  let N := HorosphereFiber.{u} m
  let equ : N ≃ EuclideanSpace ℝ (Fin m) :=
    ⟨HorosphereFiber.val, HorosphereFiber.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let _ : TopologicalSpace N := TopologicalSpace.induced equ inferInstance
  let toEucHomeo : N ≃ₜ EuclideanSpace ℝ (Fin m) :=
    { toEquiv := equ
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 continuous_id }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) N := toEucHomeo.pullbackChartedSpace
  have hManN : IsManifold (𝓡 m) ∞ N := toEucHomeo.pullback_isManifold (𝓡 m) ∞
  let toEuc : N ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ EuclideanSpace ℝ (Fin m) :=
    toEucHomeo.toDiffeomorphOfChartAt
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ∞
  let gN : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) :=
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top).pullback toEuc
      (by simpa using toEuc.contMDiff) fun y ↦
        Function.HasLeftInverse.injective ⟨mfderiv (𝓡 m) (𝓡 m) toEuc.symm (toEuc y), fun w ↦ by
          have hc := mfderiv_comp y ((toEuc.symm.contMDiff.mdifferentiable (by simp)) (toEuc y))
            ((toEuc.contMDiff.mdifferentiable (by simp)) y)
          rw [show (⇑toEuc.symm ∘ ⇑toEuc : N → N) = id from funext toEuc.left_inv, mfderiv_id]
            at hc
          exact congrArg (fun M' ↦ M' w) hc.symm⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y) := ⟨gN.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) := Bundle.instIsContMDiffRiemannianBundle gN
  let isoN : RiemannianIsometry (𝓡 m) (𝓡 m) N (EuclideanSpace ℝ (Fin m)) :=
    { toDiffeomorph := toEuc
      inner_mfderiv' := fun y w₁ w₂ ↦ by
        rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
          ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner]; rfl }
  let f_exp : ℝ → ℝ := fun ρ ↦ Real.exp (α * ρ)
  have hf_exp_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f_exp :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let g_warp := ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
    f_exp hf_exp_sm (fun ρ ↦ Real.exp_ne_zero _) gN
  let instRB : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    ⟨g_warp.toRiemannianMetric⟩
  let instContRB : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    Bundle.instIsContMDiffRiemannianBundle g_warp
  have hg_warp_inner : ∀ p v w, g_warp.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        Real.exp (α * p.1) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 :=
    fun p v w ↦ by
      rw [ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
        ContMDiffRiemannianMetric.ofLE_inner,
        ContMDiffRiemannianMetric.inner_riemannianBundle gN]; rfl
  have hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N f_exp := ⟨hg_warp_inner⟩
  have _ : T2Space N := toEucHomeo.isEmbedding.t2Space
  have _ : ConnectedSpace N :=
    toEucHomeo.symm.surjective.connectedSpace toEucHomeo.symm.continuous
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  have hcomp_N : ∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y := by
    have _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 m) N
    have _ : IsRiemannianManifold (𝓡 m) N := isRiemannianManifold_ofRiemannianMetric (𝓡 m) N
    have hCompleteN : CompleteSpace N := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
      have hCauchy : CauchySeq (fun k : ℕ ↦ isoN (u k)) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨K, fun m' hm' k' hk' ↦ ?_⟩
        have hed : edist (isoN (u m')) (isoN (u k')) = edist (u m') (u k') := by
          rw [IsRiemannianManifold.out (I := 𝓡 m), IsRiemannianManifold.out (I := 𝓡 m)]
          exact isoN.riemannianEDist_eq (u m') (u k')
        rw [edist_dist, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg] at hed
        rw [hed]; exact hK m' hm' k' hk'
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
      refine ⟨isoN.symm z, ?_⟩
      have ht : Tendsto (fun k : ℕ ↦ isoN.symm (isoN (u k))) atTop (𝓝 (isoN.symm z)) :=
        isoN.symm.contMDiff.continuous.continuousAt.tendsto.comp hz
      have hcomp : (fun k : ℕ ↦ isoN.symm (isoN (u k))) = u :=
        funext fun k ↦ isoN.symm_apply_apply (u k)
      rwa [hcomp] at ht
    exact fun y ↦ isGeodesicallyCompleteAt_of_completeSpace y
  let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) := instRB
  have _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    instContRB
  have _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) 1
      (ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨o_hyp, s_hyp, hs_hyp_sm, ho_hyp, ho_hyp_grad, hs_hyp_hess⟩ :=
    exists_hyperbolic_model_potential isoN hwarp
  obtain ⟨Φ_hyp, _, hnorm_hyp⟩ := exists_exp_diffeo_norm_sq_of_min
    (isGeodesicallyCompleteAt_warpedProd_exp hwarp hcomp_N)
    hs_hyp_sm hα hB hs_hyp_hess ho_hyp ho_hyp_grad
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, hManN,
    inferInstance, inferInstance, g_warp, hg_warp_inner, o_hyp, Φ_hyp,
    hnorm_hyp, hcomp_N, fun y u v ↦ ?_⟩
  have hric := isoN.isLocalRiemannianIsometry.ricciTensor_mfderiv y u v
  rw [(leviCivitaConnection (𝓡 m)
        (EuclideanSpace ℝ (Fin m))).ricciTensor_eq_zero_of_curvatureTensor_eq_zero
      (isoN y) (curvatureTensor_leviCivitaConnection_model_space (isoN y))] at hric
  simp only [LinearMap.zero_apply] at hric
  exact hric.symm

private theorem norm_mfderiv_comp_diffeo_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {α : ℝ} {o_hyp : ℝ × N} {o : M}
    (Φ_hyp : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp ≃ₘ^∞⟮
      𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N))
    (Φ_M : TangentSpace I o ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I o), I⟯ M)
    (L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp ≃ₗᵢ[ℝ] TangentSpace I o)
    (hnorm_hyp : ∀ (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp),
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) (𝓘(ℝ, ℝ).prod (𝓡 m))
          Φ_hyp v w‖ ^ 2 =
        @ite ℝ (v = 0) (Classical.propDecidable _) (‖w‖ ^ 2)
          ((inner ℝ v w / ‖v‖) ^ 2 +
            (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2)))
    (hnorm_M : ∀ (v w : TangentSpace I o),
      ‖mfderiv 𝓘(ℝ, TangentSpace I o) I Φ_M v w‖ ^ 2 =
        @ite ℝ (v = 0) (Classical.propDecidable _) (‖w‖ ^ 2)
          ((inner ℝ v w / ‖v‖) ^ 2 +
            (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2)))
    (p : ℝ × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    let L_d := L.toContinuousLinearEquiv.toDiffeomorph
    let Φ_diffeo : (ℝ × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), I⟯ M :=
      Φ_hyp.symm.trans (L_d.trans Φ_M)
    ‖mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I (⇑Φ_diffeo) p u‖ = ‖u‖ := by
  intro L_d Φ_diffeo
  set v_hyp : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp := Φ_hyp.symm p
  let d_inv : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) (⇑Φ_hyp.symm) p
  have h_inv_fwd : mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp)
      (𝓘(ℝ, ℝ).prod (𝓡 m)) (⇑Φ_hyp) v_hyp (d_inv u) = u := by
    have hd1 := ((Φ_hyp.contMDiff.mdifferentiable (by simp)) v_hyp).hasMFDerivAt
    have hd2 := ((Φ_hyp.symm.contMDiff.mdifferentiable (by simp)) p).hasMFDerivAt
    have h_comp_id : (⇑Φ_hyp ∘ ⇑Φ_hyp.symm : ℝ × N → ℝ × N) = id :=
      funext fun q ↦ Φ_hyp.apply_symm_apply q
    have hc := (hd1.comp p hd2).congr_of_eventuallyEq (f₁ := id)
      (Eventually.of_forall fun q ↦ (congrFun h_comp_id q).symm)
    have h_eq := congrArg (fun M' ↦ M' u)
      (hc.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) (x := p)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h_eq
    have hpt : (⇑Φ_hyp ∘ ⇑Φ_hyp.symm) p = p := Φ_hyp.apply_symm_apply p
    have hcast := eq_of_heq (TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) hpt
      (mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp)
        (𝓘(ℝ, ℝ).prod (𝓡 m)) (⇑Φ_hyp) v_hyp (d_inv u)))
    exact hcast.symm.trans h_eq
  let w_M : TangentSpace I o := L (d_inv u)
  let w_M' : TangentSpace 𝓘(ℝ, TangentSpace I o) (L v_hyp) :=
    (tangentSpaceCastModel 𝓘(ℝ, TangentSpace I o) (L v_hyp)).symm w_M
  have hmf_eq : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I (⇑Φ_diffeo) p u =
      mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp) w_M' := by
    have hd_M := ((Φ_M.contMDiff.mdifferentiable (by simp)) (L v_hyp)).hasMFDerivAt
    have hd_L := ((L_d.contMDiff.mdifferentiable (by simp)) v_hyp).hasMFDerivAt
    have hd_hyp := ((Φ_hyp.symm.contMDiff.mdifferentiable (by simp)) p).hasMFDerivAt
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I (⇑Φ_diffeo) p u =
        mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) I (⇑Φ_M ∘ ⇑L_d)
          v_hyp (d_inv u) :=
      mfderiv_comp_apply p (hd_M.mdifferentiableAt.comp v_hyp hd_L.mdifferentiableAt)
        hd_hyp.mdifferentiableAt u
    have h2 : mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) I (⇑Φ_M ∘ ⇑L_d)
        v_hyp (d_inv u) =
        mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp)
          (mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp)
            𝓘(ℝ, TangentSpace I o) (⇑L_d) v_hyp (d_inv u)) :=
      mfderiv_comp_apply v_hyp hd_M.mdifferentiableAt hd_L.mdifferentiableAt (d_inv u)
    have hL_d : (⇑L_d : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp → TangentSpace I o) =
        L.toContinuousLinearEquiv := rfl
    have h3 : mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp)
        𝓘(ℝ, TangentSpace I o) (⇑L_d) v_hyp (d_inv u) = w_M' := by
      rw [hL_d, L.toContinuousLinearEquiv.hasMFDerivAt.mfderiv]
      rfl
    exact h1.trans (h2.trans (congrArg (mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp)) h3))
  have hsq1 := hnorm_M (L v_hyp) w_M
  have hsq2 := hnorm_hyp v_hyp (d_inv u)
  have hnorm_inv : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp)
      (𝓘(ℝ, ℝ).prod (𝓡 m)) (⇑Φ_hyp) v_hyp (d_inv u)‖ = ‖u‖ := by
    have hpt : Φ_hyp v_hyp = p := Φ_hyp.apply_symm_apply p
    have hd_eq : ∀ (q₁ q₂ : ℝ × N) (_ : q₁ = q₂)
        (a₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q₁)
        (a₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) q₂), a₁ ≍ a₂ → ‖a₁‖ = ‖a₂‖ := by
      rintro _ _ rfl _ _ rfl; rfl
    exact hd_eq (Φ_hyp v_hyp) p hpt _ _ (heq_of_eq h_inv_fwd)
  rw [hnorm_inv] at hsq2
  have hw_norm : ‖w_M‖ = ‖d_inv u‖ := L.norm_map (d_inv u)
  have hv_norm : ‖L v_hyp‖ = ‖v_hyp‖ := L.norm_map v_hyp
  have hinner_vw : inner ℝ (L v_hyp) w_M = inner ℝ v_hyp (d_inv u) :=
    L.inner_map_map v_hyp (d_inv u)
  have hzero_vw : (L v_hyp = 0) ↔ (v_hyp = 0) := L.toLinearEquiv.map_eq_zero_iff
  rw [hw_norm, hv_norm, hinner_vw, hzero_vw] at hsq1
  have heq_sq : ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp) w_M‖ ^ 2 = ‖u‖ ^ 2 :=
    hsq1.trans hsq2.symm
  have hnorm_rhs : ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp) w_M‖ = ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq_sq
  have hnorm_trans : ‖mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I (⇑Φ_diffeo) p u‖ =
      ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (⇑Φ_M) (L v_hyp) w_M‖ := by
    have hpt : Φ_diffeo p = Φ_M (L v_hyp) := rfl
    have hd_eq : ∀ (y₁ y₂ : M) (_ : y₁ = y₂) (a₁ : TangentSpace I y₁)
        (a₂ : TangentSpace I y₂), a₁ ≍ a₂ → ‖a₁‖ = ‖a₂‖ := by
      rintro _ _ rfl _ _ rfl; rfl
    exact hd_eq (Φ_diffeo p) (Φ_M (L v_hyp)) hpt _ _ (heq_of_eq hmf_eq)
  exact hnorm_trans.trans hnorm_rhs

/-- **Hyperbolic warped-product rigidity from a global minimum**: on a complete, connected,
Hausdorff, boundaryless smooth `(m + 1)`-manifold `(M, g)`, a smooth function `s ≥ B > 0`
satisfying `Hess s = α² s g` (`α > 0`) and `‖∇s‖² = α² (s² - B²)` splits `(M, g)` globally
and isometrically as a horospherical warped product `ℝ ×_{exp(α ·)} N` over a complete,
connected, smooth Ricci-flat `m`-manifold `N`. -/
theorem exists_hyperbolic_warpedProd_of_min_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    (hcons : ∀ x : M, ‖mgradient I s x‖ ^ 2 = α ^ 2 * (s x ^ 2 - B ^ 2))
    (hs_ge : ∀ x : M, B ≤ s x) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 m) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun y : N ↦ TangentSpace (𝓡 m) y))
      (g_warp : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (ℝ × EuclideanSpace ℝ (Fin m))
        (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)),
      (∀ p v w, g_warp.inner p v w =
        inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
          Real.exp (α * p.1) ^ 2 *
            inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) ∧
      (let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
         ⟨g_warp.toRiemannianMetric⟩
       ∃ (_ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 m)) I (ℝ × N) M),
         (∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y) ∧
         ∀ (y : N) (u v : TangentSpace (𝓡 m) y),
           (leviCivitaConnection (𝓡 m) N).ricciTensor y u v = 0) := by
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  obtain ⟨o, ho⟩ := exists_min_of_hessian_eq_sq_mul hcomp hs hα hB hH hcons x₀ (hs_ge x₀)
  have ho_grad : mgradient I s o = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hcons o, ho]; ring))
  obtain ⟨Φ_M, _, hnorm_M⟩ := exists_exp_diffeo_norm_sq_of_min hcomp hs hα hB hH ho ho_grad
  obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, g_warp, hg_warp_inner,
      o_hyp, Φ_hyp, hnorm_hyp, hcomp_N, hRicN⟩ := exists_horospherical_model.{u} hα hB
  let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    ⟨g_warp.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    Bundle.instIsContMDiffRiemannianBundle g_warp
  have hfin1 : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp) = m + 1 := by
    simp [TauCeti.finrank_tangentSpace]; omega
  have hfin2 : Module.finrank ℝ (TangentSpace I o) = m + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) o_hyp ≃ₗᵢ[ℝ] TangentSpace I o :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr hfin1)).repr.trans
      ((stdOrthonormalBasis ℝ _).reindex (finCongr hfin2)).repr.symm
  let L_d := L.toContinuousLinearEquiv.toDiffeomorph
  let Φ_diffeo : (ℝ × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), I⟯ M :=
    Φ_hyp.symm.trans (L_d.trans Φ_M)
  let Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 m)) I (ℝ × N) M :=
    { toDiffeomorph := Φ_diffeo
      inner_mfderiv' := fun p u₁ u₂ ↦ by
        have hnorm_eq := norm_mfderiv_comp_diffeo_eq Φ_hyp Φ_M L hnorm_hyp hnorm_M p
        rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
          real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
          ← map_add, hnorm_eq (u₁ + u₂), hnorm_eq u₁, hnorm_eq u₂] }
  exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
    g_warp, hg_warp_inner, Φ, hcomp_N, hRicN⟩

end HyperbolicJacobiRigidity

end Manifold

end
