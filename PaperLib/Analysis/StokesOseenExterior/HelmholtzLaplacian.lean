/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesWeak

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import PaperLib.Analysis.StokesOseenExterior.OseenWeak
import PaperLib.Analysis.StokesOseenExterior.SobolevBridge

/-!
# Closed Gradient Subspace, $W^{2,2}$ Laplacian, and Complex $L^2$ Bridges

This module establishes the closedness of $\nabla H^1(D)$ in $L^2(D; \mathbb{R}^3)$, Hilbert-space
orthogonal decomposition onto a closed submodule, the general-$n$ $W^{2,2}(D)$ real Laplacian and
Green's first identity, the strong Stokes momentum identity for $W^{2,2}(D)$ functions, and general
$L^p$ / complex $L^2$ norm and inner-product bridges used for the Helmholtz projection and
bounded-domain rotating Oseen resolvent. All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.isClosed_range_w1p_gradientL`: closedness of
  $\nabla H^1(D)$ in $L^2(D; \mathbb{R}^3)$ via Poincaré--Wirtinger.
* `PaperLib.Analysis.StokesOseenExterior.exists_orthogonal_decomp_of_isClosed`: Hilbert-space
  orthogonal decomposition onto a closed submodule.
* `PaperLib.Analysis.StokesOseenExterior.realLaplacianL`,
  `PaperLib.Analysis.StokesOseenExterior.realLaplacianL_apply_ae`,
  `PaperLib.Analysis.StokesOseenExterior.inner_gradient_eq_neg_inner_realLaplacianL`:
  $W^{2,2}(D)$ Laplacian and Green's first identity on open sets $D \subseteq \mathbb{R}^n$.
* `PaperLib.Analysis.StokesOseenExterior.w1pPartialDerivL_eq_add_realLaplacianL_of_isWeakStokesOn`,
  `PaperLib.Analysis.StokesOseenExterior.laplacianOfHess_ae_eq_realLaplacianL`: strong Stokes
  momentum identity $\nabla P = f + \Delta u$ and identification of `laplacianOfHess` with
  `realLaplacianL`.
* `PaperLib.Analysis.StokesOseenExterior.memLp_piLp_of_coords`,
  `PaperLib.Analysis.StokesOseenExterior.isSmoothCompactSupportedOn_second_deriv`,
  `PaperLib.Analysis.StokesOseenExterior.lpNorm_sq_eq_sum_re_im_vec3C`,
  `PaperLib.Analysis.StokesOseenExterior.setIntegral_re_dot_eq_sum_inner`,
  `PaperLib.Analysis.StokesOseenExterior.lpNorm_grad_sq_eq_sum_w1p`,
  `PaperLib.Analysis.StokesOseenExterior.setIntegral_complex_mul_lp_re_im`,
  `PaperLib.Analysis.StokesOseenExterior.helmholtz_real_component_split`,
  `PaperLib.Analysis.StokesOseenExterior.helmholtz_orth_norm_eq`: coordinate $L^p$, complex $L^2$,
  and Helmholtz projection bridge identities.

## References

* P. Constantin and C. Foias, *Navier-Stokes Equations*, University of Chicago Press, 1988
  (DOI: 10.7208/chicago/9780226764320.001.0001).
* J. G. Heywood, *On uniqueness questions in the theory of viscous flow*, Acta Math. 136 (1976),
  61–102 (DOI: 10.1007/bf02392043).
* H. Kozono and H. Sohr, *Density properties for solenoidal vector fields, with applications to
  the Navier-Stokes equations in exterior domains*, J. Math. Soc. Japan 44 (1992), 307–330
  (DOI: 10.2969/jmsj/04420307).
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE
open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ## Section 1: Closedness of `∇H¹(D)` and Orthogonal Decomposition -/

section GradientRangeClosed

private lemma isClosed_range_w1p_gradientL_aux {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))]
    (hvol : volume (D : Set (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (hPW : ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume D 2,
      lpNorm (fun x ↦ W1p.value u x -
          ⨍ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) ≤
        C * lpNorm (W1p.gradient u) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    IsClosed ((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).range :
      Set (Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))) := by
  obtain ⟨C, hC_pos, hPW⟩ := hPW
  let μD := volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))
  have hvol_lt : volume (D : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := by
    simpa only [μD, Measure.restrict_apply_univ] using measure_lt_top μD Set.univ
  have hvol_real_pos : 0 < volume.real (D : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos hvol hvol_lt.ne
  refine IsSeqClosed.isClosed fun g g₀ hg_mem hg_tend ↦ ?_
  have hg_mem' : ∀ k, ∃ u : W1p volume D 2,
      W1p.gradientL (mu := volume) (Omega := D) (p := 2) u = g k := fun k ↦ hg_mem k
  choose u hu using hg_mem'
  let v : ℕ → W1p volume D 2 := fun k ↦
    u k + W1p.const (-(⨍ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value (u k) y))
  have hv_grad : ∀ k, W1p.gradient (v k) = g k := fun k ↦ by
    dsimp only [v]
    rw [W1p.gradient_add_const, ← W1p.gradientL_apply, hu k]
  have hv_int_zero : ∀ k, ∫ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value (v k) y = 0 :=
    fun k ↦ by
    set c : ℝ := ⨍ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value (u k) y
    have h1 : Integrable (W1p.value (u k) : EuclideanSpace ℝ (Fin n) → ℝ) μD :=
      (Lp.memLp (W1p.value (u k))).integrable one_le_two
    have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ -c) μD := integrable_const (-c)
    rw [integral_congr_ae (W1p.value_add_const_ae (u k) (-c)), integral_add h1 h2,
      setIntegral_const, smul_eq_mul, mul_neg]
    have hc : volume.real (D : Set (EuclideanSpace ℝ (Fin n))) * c =
        ∫ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value (u k) y := by
      dsimp only [c]
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol_real_pos.ne', one_mul]
    linarith
  have hv_diff_le : ∀ m k, ‖v m - v k‖ ≤ (C + 1) * ‖g m - g k‖ := fun m k ↦ by
    have havg0 :
        (⨍ y in (D : Set (EuclideanSpace ℝ (Fin n))), W1p.value (v m - v k) y) = 0 := by
      have hsub_ae : (W1p.value (v m - v k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μD]
          fun x ↦ W1p.value (v m) x - W1p.value (v k) x := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
        exact Lp.coeFn_sub (W1p.value (v m)) (W1p.value (v k))
      rw [setAverage_eq, smul_eq_mul, integral_congr_ae hsub_ae,
        integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        hv_int_zero m, hv_int_zero k, sub_self, mul_zero]
    have hpw := hPW (v m - v k)
    simp only [havg0, sub_zero] at hpw
    have hgrad_sub : W1p.gradient (v m - v k) = g m - g k := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        hv_grad m, hv_grad k]
    have hval_le : ‖W1p.value (v m - v k)‖ ≤ C * ‖g m - g k‖ := by
      rw [hgrad_sub] at hpw
      simpa only [lpNorm, ← Lp.norm_def] using hpw
    calc ‖v m - v k‖ ≤ ‖W1p.value (v m - v k)‖ + ‖W1p.gradient (v m - v k)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient (v m - v k)
      _ ≤ C * ‖g m - g k‖ + ‖g m - g k‖ := by rw [hgrad_sub]; linarith
      _ = (C + 1) * ‖g m - g k‖ := by ring
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg_tend.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖v m - v k‖ ≤ (C + 1) * ‖g m - g k‖ := hv_diff_le m k
      _ < (C + 1) * (ε / (C + 1)) := by
          rw [← dist_eq_norm]
          exact mul_lt_mul_of_pos_left (hN m hm k hk) hC1
      _ = ε := mul_div_cancel₀ ε hC1.ne'
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hg_lim : Tendsto g atTop (𝓝 (W1p.gradientL (mu := volume) (Omega := D) (p := 2) v₀)) :=
    (((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).continuous.tendsto v₀).comp hv₀).congr
      fun k ↦ (W1p.gradientL_apply (v k)).trans (hv_grad k)
  exact ⟨v₀, tendsto_nhds_unique hg_lim hg_tend⟩

/-- The range of `W1p.gradientL` is closed in `L²(D; ℝ³)` for every bounded connected Lipschitz
domain `D ⊂ ℝ³`. -/
public theorem isClosed_range_w1p_gradientL {D : Set Euclid3}
    (hD_lip : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    IsClosed ((W1p.gradientL (mu := volume) (Omega := ⟨D, hD_lip.isOpen⟩) (p := 2)).range :
      Set (Lp Euclid3 2 (volume.restrict D))) := by
  have hD_bdd : Bornology.IsBounded D := (isBoundedLipschitzDomain_iff.mp hD_lip).1
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_bdd.measure_lt_top⟩
  have hvol : volume D ≠ 0 := (hD_lip.isOpen.measure_pos volume hconn.nonempty).ne'
  exact @isClosed_range_w1p_gradientL_aux 3 ⟨D, hD_lip.isOpen⟩ hfin hvol
    (exists_poincare_wirtinger_w1p hD_lip hconn)

/-- Orthogonal decomposition of any vector in a real Hilbert space with respect to a closed
submodule `K`: `x = z + y` with `y ∈ K`, `z ⊥ K`, and `‖z‖ ≤ ‖x‖`. -/
public theorem exists_orthogonal_decomp_of_isClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H)) (x : H) :
    ∃ y z : H, y ∈ K ∧ x = z + y ∧ (∀ w ∈ K, ⟪z, w⟫_ℝ = 0) ∧ ‖z‖ ≤ ‖x‖ := by
  let Kc : ClosedSubmodule ℝ H := ⟨K, hK⟩
  let y : H := Kc.starProjection x
  let z : H := x - y
  have hy : y ∈ K := Kc.starProjection_apply_mem x
  have horth : ∀ w ∈ K, ⟪z, w⟫_ℝ = 0 := fun w hw ↦ Kc.starProjection_inner_eq_zero x w hw
  have hxy : x = z + y := by dsimp only [z]; abel
  have hnorm : ‖z‖ ≤ ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
      calc ‖x‖ ^ 2 = ‖z + y‖ ^ 2 := by rw [← hxy]
        _ = ‖z‖ ^ 2 + 2 * ⟪z, y⟫_ℝ + ‖y‖ ^ 2 := norm_add_sq_real z y
        _ = ‖z‖ ^ 2 + ‖y‖ ^ 2 := by rw [horth y hy, mul_zero, add_zero]
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖y‖]) (norm_nonneg x)
  exact ⟨y, z, hy, hxy, horth, hnorm⟩

end GradientRangeClosed

/-! ## Section 2: Real `W^{2,2}` Laplacian and Strong Stokes Identity -/

section RealLaplacian

private def hessDiagL {n : ℕ} (k : Fin n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ k))

/-- Real `L²(D)` Laplacian of a scalar `W^{2,2}(D)` function on an open set `D ⊆ ℝⁿ`, computed
as the trace of the weak Hessian `Wkp.iteratedGradient 1 W`. -/
public def realLaplacianL {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Wkp volume D 2 2) :
    Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ k : Fin n, (hessDiagL k).compLp (Wkp.iteratedGradient 1 W)

/-- Almost-everywhere coordinate formula for `realLaplacianL W`. -/
public theorem realLaplacianL_apply_ae {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Wkp volume D 2 2) :
    (realLaplacianL W : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ k : Fin n,
        ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.basisFun (Fin n) ℝ k),
          EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ := by
  dsimp only [realLaplacianL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun k : Fin n ↦ (hessDiagL k).compLp (Wkp.iteratedGradient 1 W)),
    ae_all_iff.mpr fun k : Fin n ↦ (hessDiagL k).coeFn_compLp (Wkp.iteratedGradient 1 W)] with
    x hsum hcomp
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcomp k, hessDiagL, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply, real_inner_comm]

private lemma hasWeakLineDerivOn_grad_coord {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Wkp volume D 2 2) (k : Fin n) :
    HasWeakLineDerivOn volume D
      (fun x ↦ ⟪W1p.gradient (Wkp.lowerOrder 1 W) x,
        EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ)
      ((hessDiagL k).compLp (Wkp.iteratedGradient 1 W))
      (EuclideanSpace.basisFun (Fin n) ℝ k) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h0 := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
    (innerSL ℝ (b k))).hasWeakLineDerivOn (b k)
  rw [Wkp.iteratedGradient_zero] at h0
  refine (h0.congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [innerSL_apply_apply]; exact real_inner_comm _ (b k))).congr_ae_deriv ?_
  filter_upwards [(hessDiagL k).coeFn_compLp (Wkp.iteratedGradient 1 W)] with x hx
  rw [hx, hessDiagL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]

private lemma inner_lp_ofTestFunction_eq_integral {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (g : Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) (φ : 𝓓(D, ℝ)) :
    ⟪g, W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        (g : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hcongr : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      (g : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (W1p.value (W1p.ofTestFunctionₗ volume D 2 φ) :
          EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
          (g : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx, smul_eq_mul, mul_comm]
  rw [hcongr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxD (φ.tsupport_subset hx)), zero_smul]

private lemma inner_gradient_ofTestFunction_eq_neg_inner_realLaplacianL {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} (W : Wkp volume D 2 2) (φ : 𝓓(D, ℝ)) :
    ⟪W1p.gradient (Wkp.lowerOrder 1 W),
        W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      -⟪realLaplacianL W, W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hφd : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    φ.contDiff.differentiable (by simp)
  have hD_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ D := φ.tsupport_subset
  have h1 : ⟪W1p.gradient (Wkp.lowerOrder 1 W),
      W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), ∑ k : Fin n,
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b k) •
          ⟪W1p.gradient (Wkp.lowerOrder 1 W) x, b k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hφd x).lineDeriv_eq_fderiv, ← inner_gradient_left, smul_eq_mul,
      real_inner_comm (b k) (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x),
      real_inner_comm (b k), mul_comm]
  have hD_weak := hasWeakLineDerivOn_grad_coord W
  have hint_k : ∀ k : Fin n, Integrable
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b k) •
        ⟪W1p.gradient (Wkp.lowerOrder 1 W) x, b k⟫_ℝ) volume :=
    fun k ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hD_weak k).locallyIntegrableOn φ (b k)
  have hlhs : ⟪W1p.gradient (Wkp.lowerOrder 1 W),
      W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      -∑ k : Fin n, ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((hessDiagL k).compLp (Wkp.iteratedGradient 1 W) :
          EuclideanSpace ℝ (Fin n) → ℝ) x := by
    rw [h1, integral_finsetSum Finset.univ (fun k _ ↦ (hint_k k).integrableOn),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxD (hD_sub hx)), zero_smul]]
    exact (hD_weak k).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hrhs : ⟪realLaplacianL W, W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
      ∑ k : Fin n, ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((hessDiagL k).compLp (Wkp.iteratedGradient 1 W) :
          EuclideanSpace ℝ (Fin n) → ℝ) x := by
    dsimp only [realLaplacianL]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ inner_lp_ofTestFunction_eq_integral _ φ
  rw [hlhs, hrhs]

/-- Green's first identity for `W ∈ W^{2,2}(D)` and `v ∈ H¹₀(D)` on an open set `D ⊆ ℝⁿ`:
`⟪∇W, ∇v⟫ = -⟪ΔW, v⟫`. -/
public theorem inner_gradient_eq_neg_inner_realLaplacianL {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} (W : Wkp volume D 2 2)
    {v : W1p volume D 2} (hv : v ∈ w1p0Submodule volume D 2) :
    ⟪W1p.gradient (Wkp.lowerOrder 1 W), W1p.gradient v⟫_ℝ =
      -⟪realLaplacianL W, W1p.value v⟫_ℝ := by
  have hgrad_cont : Continuous (W1p.gradient (mu := volume) (Omega := D) (p := 2)) := by
    have heq : (W1p.gradient (mu := volume) (Omega := D) (p := 2)) =
        (W1p.gradientL (mu := volume) (Omega := D) (p := 2)) :=
      funext fun w ↦ (W1p.gradientL_apply w).symm
    rw [heq]; exact (W1p.gradientL (mu := volume) (Omega := D) (p := 2)).continuous
  have hval_cont : Continuous (W1p.value (mu := volume) (Omega := D) (p := 2)) := by
    have heq : (W1p.value (mu := volume) (Omega := D) (p := 2)) =
        (W1p.valueL (mu := volume) (Omega := D) (p := 2)) :=
      funext fun w ↦ (W1p.valueL_apply w).symm
    rw [heq]; exact (W1p.valueL (mu := volume) (Omega := D) (p := 2)).continuous
  have hcl : IsClosed {w : W1p volume D 2 |
      ⟪W1p.gradient (Wkp.lowerOrder 1 W), W1p.gradient w⟫_ℝ =
        -⟪realLaplacianL W, W1p.value w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner hgrad_cont) ((continuous_const.inner hval_cont).neg)
  exact w1p0Submodule_subset_of_isClosed hcl
    (inner_gradient_ofTestFunction_eq_neg_inner_realLaplacianL W) hv

/-- Strong Stokes momentum identity in `L²(D)`: if `(u, p)` satisfies `IsWeakStokesOn D f h u p`
with `u_j = Wkp.lowerOrder 1 (W j)` and `p = W1p.value P`, then `∂_j P = f_j + Δ(W_j)`. -/
public theorem w1pPartialDerivL_eq_add_realLaplacianL_of_isWeakStokesOn {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))}
    {h : Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))}
    {u : Fin n → W1p volume D 2}
    {p : Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))}
    (hs : IsWeakStokesOn D f h u p)
    (W : Fin n → Wkp volume D 2 2) (hW : ∀ j : Fin n, Wkp.lowerOrder 1 (W j) = u j)
    (P : W1p volume D 2) (hP : W1p.value P = p) (j : Fin n) :
    w1pPartialDerivL (Ω := D) j P = f j + realLaplacianL (W j) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let gLp : Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    f j + realLaplacianL (W j)
  have hweak_g : HasWeakLineDerivOn volume D p (gLp : EuclideanSpace ℝ (Fin n) → ℝ) (b j) := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp p).locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp gLp).locallyIntegrable one_le_two), fun φ ↦ ?_⟩
    have hφd : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ.contDiff.differentiable (by simp)
    have hD_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ D := φ.tsupport_subset
    have hst := (isWeakStokesOn_iff.mp hs).2 j φ
    rw [← hW j, inner_gradient_ofTestFunction_eq_neg_inner_realLaplacianL] at hst
    have hp_int : ⟪p, w1pPartialDerivL (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) •
          (p : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [inner_lp_eq_setIntegral_real]
      have hcongr : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          (p : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (w1pPartialDerivL (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ) :
              EuclideanSpace ℝ (Fin n) → ℝ) x =
          ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b j) •
              (p : EuclideanSpace ℝ (Fin n) → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [w1pPartialDerivL_apply_ae (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ),
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
        rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2, smul_eq_mul, mul_comm,
          (hφd x).lineDeriv_eq_fderiv, inner_gradient_left]
        exact congrArg
          (fun v ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
            (p : EuclideanSpace ℝ (Fin n) → ℝ) x)
          (EuclideanSpace.basisFun_apply (Fin n) ℝ j).symm
      rw [hcongr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxD (hD_sub hx)), zero_smul]
    have hg_int := inner_lp_ofTestFunction_eq_integral gLp φ
    dsimp only [gLp] at hg_int
    rw [inner_add_left] at hg_int
    linarith
  have hweak_P : HasWeakLineDerivOn volume D p (w1pPartialDerivL (Ω := D) j P) (b j) := by
    have h0 := (W1p.hasWeakFDerivOn P).hasWeakLineDerivOn (b j)
    rw [hP] at h0
    refine h0.congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := D) j P] with x hx
    rw [hx, innerSL_apply_apply]
    exact congrArg (inner ℝ (W1p.gradient P x)) (EuclideanSpace.basisFun_apply (Fin n) ℝ j)
  exact Lp.ext (hweak_P.ae_eq hweak_g)

/-- Identification of the real and imaginary parts of `laplacianOfHess (D2v x)` with
`realLaplacianL` of the underlying `W^{2,2}(D)` components. -/
public theorem laplacianOfHess_ae_eq_realLaplacianL {D : Opens Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec (D : Set Euclid3) v Dv D2v)
    (WRe WIm : Fin 3 → Wkp volume D 2 2)
    (hDv : ∀ j : Fin 3,
      (W1p.gradient (Wkp.lowerOrder 1 (WRe j)) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
      (W1p.gradient (Wkp.lowerOrder 1 (WIm j)) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im)) (j : Fin 3) :
    (fun x ↦ (laplacianOfHess (D2v x) j).re) =ᵐ[volume.restrict (D : Set Euclid3)]
        (realLaplacianL (WRe j) : Euclid3 → ℝ) ∧
      (fun x ↦ (laplacianOfHess (D2v x) j).im) =ᵐ[volume.restrict (D : Set Euclid3)]
        (realLaplacianL (WIm j) : Euclid3 → ℝ) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdiag : ∀ (W : Wkp volume D 2 2) (f : Fin 3 → Euclid3 → ℝ) (g : Fin 3 → Euclid3 → ℝ),
      (∀ k : Fin 3, HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) (f k) (g k)) →
      (W1p.gradient (Wkp.lowerOrder 1 W) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ f k x) →
      (fun x ↦ ∑ k : Fin 3, g k x) =ᵐ[volume.restrict (D : Set Euclid3)]
        (realLaplacianL W : Euclid3 → ℝ) := fun W f g hwk hgr ↦ by
    have hk_eq : ∀ k : Fin 3,
        g k =ᵐ[volume.restrict (D : Set Euclid3)]
          ((hessDiagL k).compLp (Wkp.iteratedGradient 1 W) : Euclid3 → ℝ) := fun k ↦ by
      have hw1 : HasWeakLineDerivOn volume D (f k) (g k) (b k) := by
        rw [show b k = EuclideanSpace.single k (1 : ℝ) from
          EuclideanSpace.basisFun_apply (Fin 3) ℝ k]
        exact (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn (D := D) (k := k)).mp (hwk k)
      have hw2 : HasWeakLineDerivOn volume D (f k)
          ((hessDiagL k).compLp (Wkp.iteratedGradient 1 W)) (b k) := by
        refine (hasWeakLineDerivOn_grad_coord W k).congr_ae ?_
        filter_upwards [hgr] with x hx
        rw [hx, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]; rfl
      exact hw1.ae_eq hw2
    filter_upwards [ae_all_iff.mpr hk_eq,
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin 3 ↦ (hessDiagL k).compLp (Wkp.iteratedGradient 1 W))] with x h1 h2
    dsimp only [realLaplacianL]
    rw [h2]
    exact Finset.sum_congr rfl fun k _ ↦ h1 k
  have hre := hdiag (WRe j) (fun k x ↦ (Dv x (j, k)).re) (fun k x ↦ (D2v x (j, k, k)).re)
    (fun k ↦ ((hhess.2 j k k).2).1) (hDv j).1
  have him := hdiag (WIm j) (fun k x ↦ (Dv x (j, k)).im) (fun k x ↦ (D2v x (j, k, k)).im)
    (fun k ↦ ((hhess.2 j k k).2).2) (hDv j).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hre] with x hx
    simpa only [laplacianOfHess_apply, Complex.re_sum] using hx
  · filter_upwards [him] with x hx
    simpa only [laplacianOfHess_apply, Complex.im_sum] using hx

end RealLaplacian

/-! ## Section 3: Complex `L²` Norm, Inner-Product, and Coordinate Bridges -/

section ComplexL2Bridges

/-- A `EuclideanSpace 𝕜 ι`-valued map lies in `Lᵖ(μ)` whenever all its coordinates do. -/
public theorem memLp_piLp_of_coords {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure α} {p : ℝ≥0∞} {f : α → EuclideanSpace 𝕜 ι}
    (hf : ∀ j : ι, MemLp (fun x ↦ f x j) p μ) : MemLp f p μ := by
  classical
  have hsum : f = fun x ↦ ∑ j : ι, f x j • EuclideanSpace.single j (1 : 𝕜) := by
    ext x i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun j _ ↦
    ((hf j).continuousLinearMap_comp
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (EuclideanSpace.single j (1 : 𝕜)))).ae_eq
      (Eventually.of_forall fun x ↦ by simp)

/-- Pure second partial derivative of a smooth compactly supported test function. -/
public theorem isSmoothCompactSupportedOn_second_deriv {D : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) (k : Fin 3) :
    IsSmoothCompactSupportedOn D
      (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ) := by
  have heq : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ =
      partialDerivReal k (partialDerivReal k φ) := by
    ext x
    rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexPartialDeriv_unitMultiIndex]
  rw [heq]
  exact (hφ.partialDerivReal k).partialDerivReal k

/-- `L²` norm squared of a `Vec3C`-valued map equals the sum of squared `L²` norms of its real
and imaginary components. -/
public theorem lpNorm_sq_eq_sum_re_im_vec3C {D : Opens Euclid3}
    {f : Euclid3 → Vec3C} (hf : MemLp f 2 (volume.restrict (D : Set Euclid3)))
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (hre : ∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (f x j).re)
    (him : ∀ j : Fin 3, (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (f x j).im) :
    lpNorm f 2 (volume.restrict (D : Set Euclid3)) ^ 2 =
      (∑ j : Fin 3, ‖fRe j‖ ^ 2) + ∑ j : Fin 3, ‖fIm j‖ ^ 2 := by
  let μD := volume.restrict (D : Set Euclid3)
  have hlhs : lpNorm f 2 μD ^ 2 = ∫ x in (D : Set Euclid3), ‖f x‖ ^ 2 := by
    have hn : lpNorm f 2 μD = ‖hf.toLp f‖ := by
      rw [lpNorm, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hf.coeFn_toLp.symm)
    rw [hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hrhs_re : ∀ j : Fin 3, ‖fRe j‖ ^ 2 = ∫ x in (D : Set Euclid3), (f x j).re ^ 2 := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [hre j] with x hx
    rw [hx, sq]
  have hrhs_im : ∀ j : Fin 3, ‖fIm j‖ ^ 2 = ∫ x in (D : Set Euclid3), (f x j).im ^ 2 := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [him j] with x hx
    rw [hx, sq]
  have hint_re : ∀ j : Fin 3, Integrable (fun x ↦ (f x j).re ^ 2) μD := fun j ↦ by
    have h1 := Complex.reCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hf)
    exact (h1.integrable_mul h1).congr (Eventually.of_forall fun x ↦ by simp [sq])
  have hint_im : ∀ j : Fin 3, Integrable (fun x ↦ (f x j).im ^ 2) μD := fun j ↦ by
    have h1 := Complex.imCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hf)
    exact (h1.integrable_mul h1).congr (Eventually.of_forall fun x ↦ by simp [sq])
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hrhs_re j, Finset.sum_congr rfl fun j _ ↦ hrhs_im j,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_re j,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_im j,
    ← integral_add (integrable_finsetSum _ fun j _ ↦ hint_re j)
      (integrable_finsetSum _ fun j _ ↦ hint_im j)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Real part of the complex `L²(D; ℂ³)` inner product equals the sum of real `L²(D)` inner
products of real and imaginary components. -/
public theorem setIntegral_re_dot_eq_sum_inner {D : Opens Euclid3}
    {a b : Euclid3 → Vec3C}
    (aRe aIm bRe bIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (haRe : ∀ j : Fin 3, (aRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (a x j).re)
    (haIm : ∀ j : Fin 3, (aIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (a x j).im)
    (hbRe : ∀ j : Fin 3, (bRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (b x j).re)
    (hbIm : ∀ j : Fin 3, (bIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (b x j).im) :
    ∫ x in (D : Set Euclid3), (∑ j : Fin 3, a x j * starRingEnd ℂ (b x j)).re =
      (∑ j : Fin 3, ⟪aRe j, bRe j⟫_ℝ) + ∑ j : Fin 3, ⟪aIm j, bIm j⟫_ℝ := by
  let μD := volume.restrict (D : Set Euclid3)
  have hint_r : ∀ j : Fin 3, Integrable (fun x ↦ (aRe j : Euclid3 → ℝ) x * (bRe j : Euclid3 → ℝ) x)
      μD := fun j ↦ (Lp.memLp (aRe j)).integrable_mul (Lp.memLp (bRe j))
  have hint_i : ∀ j : Fin 3, Integrable (fun x ↦ (aIm j : Euclid3 → ℝ) x * (bIm j : Euclid3 → ℝ) x)
      μD := fun j ↦ (Lp.memLp (aIm j)).integrable_mul (Lp.memLp (bIm j))
  simp_rw [inner_lp_eq_setIntegral_real]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_r j,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_i j,
    ← integral_add (integrable_finsetSum _ fun j _ ↦ hint_r j)
      (integrable_finsetSum _ fun j _ ↦ hint_i j)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr haRe, ae_all_iff.mpr haIm,
    ae_all_iff.mpr hbRe, ae_all_iff.mpr hbIm] with x h1 h2 h3 h4
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1 j, h2 j, h3 j, h4 j, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add]

private lemma norm_sq_ofReal_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  simp [sq]

/-- `L²` norm squared of the complex Jacobian matrix built from `(uRe, uIm) : SobolevH10Vec D`. -/
public theorem lpNorm_grad_sq_eq_sum_w1p {D : Opens Euclid3} (uRe uIm : SobolevH10Vec D) :
    let Dv : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ)
    MemLp Dv 2 (volume.restrict (D : Set Euclid3)) ∧
    lpNorm Dv 2 (volume.restrict (D : Set Euclid3)) ^ 2 =
      (∑ j : Fin 3, ‖W1p.gradient (uRe j : W1p volume D 2)‖ ^ 2) +
        ∑ j : Fin 3, ‖W1p.gradient (uIm j : W1p volume D 2)‖ ^ 2 := by
  intro Dv
  let μD := volume.restrict (D : Set Euclid3)
  have hDv_mem : MemLp Dv 2 μD := memLp_piLp_of_coords fun ik ↦ by
    have hre := ((Lp.memLp (W1p.gradient (uRe ik.1 : W1p volume D 2))).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) ik.2)).continuousLinearMap_comp Complex.ofRealCLM
    have him := (((Lp.memLp (W1p.gradient (uIm ik.1 : W1p volume D 2))).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) ik.2)).continuousLinearMap_comp Complex.ofRealCLM).const_smul
      Complex.I
    exact (hre.add him).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hDv_mem, ?_⟩
  have hlhs : lpNorm Dv 2 μD ^ 2 = ∫ x in (D : Set Euclid3), ‖Dv x‖ ^ 2 := by
    have hn : lpNorm Dv 2 μD = ‖hDv_mem.toLp Dv‖ := by
      rw [lpNorm, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hDv_mem.coeFn_toLp.symm)
    rw [hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hDv_mem.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hgrad_sq : ∀ w : Lp Euclid3 2 μD,
      ‖w‖ ^ 2 = ∫ x in (D : Set Euclid3), ‖w x‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
  have hint_re : ∀ j : Fin 3, Integrable
      (fun x ↦ ‖W1p.gradient (uRe j : W1p volume D 2) x‖ ^ 2) μD := fun j ↦
    (Lp.memLp (W1p.gradient (uRe j : W1p volume D 2))).norm.integrable_sq
  have hint_im : ∀ j : Fin 3, Integrable
      (fun x ↦ ‖W1p.gradient (uIm j : W1p volume D 2) x‖ ^ 2) μD := fun j ↦
    (Lp.memLp (W1p.gradient (uIm j : W1p volume D 2))).norm.integrable_sq
  rw [hlhs,
    Finset.sum_congr rfl fun j _ ↦ hgrad_sq (W1p.gradient (uRe j : W1p volume D 2)),
    Finset.sum_congr rfl fun j _ ↦ hgrad_sq (W1p.gradient (uIm j : W1p volume D 2)),
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_re j,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_im j,
    ← integral_add (integrable_finsetSum _ fun j _ ↦ hint_re j)
      (integrable_finsetSum _ fun j _ ↦ hint_im j)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact norm_sq_ofReal_add_I_mul _ _

/-- Real and imaginary parts of `∫_S p(x) q(x) dμ` for `p ∈ L²(μ|_S; ℂ)` and `q ∈ L²(μ|_S; ℝ)`. -/
public theorem setIntegral_complex_mul_lp_re_im {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {p : α → ℂ}
    (hp : MemLp p 2 (μ.restrict S)) (q : Lp ℝ 2 (μ.restrict S)) :
    let hpRe : MemLp (fun x ↦ (p x).re) 2 (μ.restrict S) := Complex.reCLM.comp_memLp' hp
    let hpIm : MemLp (fun x ↦ (p x).im) 2 (μ.restrict S) := Complex.imCLM.comp_memLp' hp
    (∫ x in S, p x * ((q : α → ℝ) x : ℂ) ∂μ).re = ⟪hpRe.toLp _, q⟫_ℝ ∧
      (∫ x in S, p x * ((q : α → ℝ) x : ℂ) ∂μ).im = ⟪hpIm.toLp _, q⟫_ℝ := by
  intro hpRe hpIm
  have hint : Integrable (fun x ↦ p x * ((q : α → ℝ) x : ℂ)) (μ.restrict S) :=
    hp.integrable_mul (Complex.ofRealCLM.comp_memLp' (Lp.memLp q))
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint,
      L2.inner_def]
    refine integral_congr_ae (hpRe.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, RCLike.inner_apply, conj_trivial, mul_comm]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint,
      L2.inner_def]
    refine integral_congr_ae (hpIm.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Linearity of `∑ j : ι, ⟪a_j + s b_j - ω c_j + ω d_j + λ e_j, φ_j⟫_ℝ` in `L²(μ; ℝ)`. -/
public theorem sum_inner_lincomb5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] (a b c d e φ : ι → Lp ℝ 2 μ) (s om lam : ℝ) :
    ∑ j : ι, ⟪a j + s • b j - om • c j + om • d j + lam • e j, φ j⟫_ℝ =
      (∑ j : ι, ⟪a j, φ j⟫_ℝ) + s * (∑ j : ι, ⟪b j, φ j⟫_ℝ) -
        om * (∑ j : ι, ⟪c j, φ j⟫_ℝ) + om * (∑ j : ι, ⟪d j, φ j⟫_ℝ) +
        lam * (∑ j : ι, ⟪e j, φ j⟫_ℝ) := by
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Pointwise a.e. representative of a 5-term linear combination in `L²(μ; ℝ)`. -/
public theorem lp_lincomb5_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b c d e : Lp ℝ 2 μ) (s om lam : ℝ) {fa fb fc fd fe : α → ℝ}
    (ha : (a : α → ℝ) =ᵐ[μ] fa) (hb : (b : α → ℝ) =ᵐ[μ] fb)
    (hc : (c : α → ℝ) =ᵐ[μ] fc) (hd : (d : α → ℝ) =ᵐ[μ] fd)
    (he : (e : α → ℝ) =ᵐ[μ] fe) :
    ((a + s • b - om • c + om • d + lam • e : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ fa x + s * fb x - om * fc x + om * fd x + lam * fe x := by
  filter_upwards [Lp.coeFn_add (a + s • b - om • c + om • d) (lam • e),
    Lp.coeFn_add (a + s • b - om • c) (om • d), Lp.coeFn_sub (a + s • b) (om • c),
    Lp.coeFn_add a (s • b), Lp.coeFn_smul s b, Lp.coeFn_smul om c, Lp.coeFn_smul om d,
    Lp.coeFn_smul lam e, ha, hb, hc, hd, he] with x h1 h2 h3 h4 hs hc1 hd1 he1 hfa hfb hfc hfd hfe
  simp only [h1, h2, h3, h4, hs, hc1, hd1, he1, hfa, hfb, hfc, hfd, hfe,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Pointwise a.e. representative of a difference `a - b` in `L²(μ; ℝ)`. -/
public theorem lp_sub_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b : Lp ℝ 2 μ) {fa fb : α → ℝ}
    (ha : (a : α → ℝ) =ᵐ[μ] fa) (hb : (b : α → ℝ) =ᵐ[μ] fb) :
    ((a - b : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ fa x - fb x := by
  filter_upwards [Lp.coeFn_sub a b, ha, hb] with x h1 h2 h3
  simp only [h1, h2, h3, Pi.sub_apply]

/-- Equality `∫ f = -∫ g` for complex-valued integrable functions from real and imaginary parts. -/
public theorem complex_integral_eq_neg_of_re_im {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hre : ∫ x, (f x).re ∂μ = -∫ x, (g x).re ∂μ)
    (him : ∫ x, (f x).im ∂μ = -∫ x, (g x).im ∂μ) :
    ∫ x, f x ∂μ = -∫ x, g x ∂μ := by
  apply Complex.ext
  · rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hf,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hg]
    exact hre
  · rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hf,
      ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hg]
    exact him

/-- A complex-valued function built from two real `Lᵖ` functions lies in `Lᵖ`. -/
public theorem memLp_complex_of_real_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun x ↦ (f x : ℂ) + Complex.I * (g x : ℂ)) p μ :=
  ((hf.continuousLinearMap_comp Complex.ofRealCLM).add
    ((hg.continuousLinearMap_comp Complex.ofRealCLM).const_smul Complex.I)).ae_eq
    (Eventually.of_forall fun _ ↦ rfl)

/-- A `Vec3C`-valued function built from two real `L²(D; Euclid3)` fields lies in `L²`. -/
public theorem memLp_vec3C_of_euclid3_lp {D : Opens Euclid3}
    (a b : Lp Euclid3 2 (volume.restrict (D : Set Euclid3))) :
    MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (a x j : ℂ) + Complex.I * (b x j : ℂ))
      2 (volume.restrict (D : Set Euclid3)) :=
  memLp_piLp_of_coords fun j ↦
    memLp_complex_of_real_pair
      ((Lp.memLp a).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
      ((Lp.memLp b).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))

/-- Real part of `c * (a + I * b) * d` for real scalars `a, b, c, d`. -/
public theorem re_ofReal_mul_pair_mul_ofReal (c a b d : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) * (d : ℂ)).re = c * a * d := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Imaginary part of `c * (a + I * b) * d` for real scalars `a, b, c, d`. -/
public theorem im_ofReal_mul_pair_mul_ofReal (c a b d : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) * (d : ℂ)).im = c * b * d := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Real part of `(a + I * b) * d` for real scalars `a, b, d`. -/
public theorem re_pair_mul_ofReal (a b d : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) * (d : ℂ)).re = a * d := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Imaginary part of `(a + I * b) * d` for real scalars `a, b, d`. -/
public theorem im_pair_mul_ofReal (a b d : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) * (d : ℂ)).im = b * d := by
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Componentwise Helmholtz decomposition of `Δ W = pLap + ∇ π` in `L²(D; ℝ)`. -/
public theorem helmholtz_real_component_split {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (W : Fin n → Wkp volume D 2 2)
    (hmk : MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
        (realLaplacianL (W j) : EuclideanSpace ℝ (Fin n) → ℝ) x)
      2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (pLap : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (π : W1p volume D 2) (hsplit : hmk.toLp _ = pLap + W1p.gradient π) (j : Fin n) :
    realLaplacianL (W j) =
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLap + w1pPartialDerivL (Ω := D) j π := by
  apply Lp.ext
  filter_upwards [hmk.coeFn_toLp, Lp.coeFn_add pLap (W1p.gradient π),
    Lp.coeFn_add ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLap) (w1pPartialDerivL (Ω := D) j π),
    (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp pLap,
    w1pPartialDerivL_apply_ae (Ω := D) j π] with x h1 h2 h3 h4 h5
  have heq : (hmk.toLp _ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      pLap x + W1p.gradient π x :=
    (congrArg
      (fun f : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) ↦
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) hsplit).trans h2
  have hj := congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) (h1.symm.trans heq)
  rw [h3, Pi.add_apply, h4, h5, PiLp.proj_apply, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial]
  simpa only [PiLp.add_apply] using hj

/-- A divergence-free `W^{2,2} ∩ H¹₀` field satisfies weak Stokes for `-P_Δ u` and `π`. -/
public theorem isWeakStokesOn_helmholtz_real {D : Opens Euclid3}
    (u : SobolevH10Vec D) (hdiv : sobolevDivH10L (Ω := D) u = 0)
    (W : Fin 3 → Wkp volume D 2 2)
    (hW : ∀ j : Fin 3, Wkp.lowerOrder 1 (W j) = (u j : W1p volume D 2))
    (pLapC : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (π : W1p volume D 2)
    (hsplit : ∀ j : Fin 3, realLaplacianL (W j) = pLapC j + w1pPartialDerivL (Ω := D) j π) :
    IsWeakStokesOn D (fun j ↦ -pLapC j) 0 (fun j ↦ (u j : W1p volume D 2)) (W1p.value π) := by
  refine isWeakStokesOn_iff.mpr ⟨by
    simpa only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply] using hdiv,
    fun j φ ↦ ?_⟩
  have h1 := inner_gradient_eq_neg_inner_realLaplacianL (W j)
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  have h2 := inner_value_w1pPartialDerivL_eq_neg j
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) π
  rw [hW j, hsplit j, inner_add_left] at h1
  rw [real_inner_comm _ (W1p.value π), inner_neg_left]
  rw [real_inner_comm _ (w1pPartialDerivL (Ω := D) j π)] at h1
  linarith

/-- Squared `L²` norm of a vector assembled from `ι`-indexed scalar `L²` coordinates. -/
public theorem norm_sq_toLp_coords {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] (w : ι → Lp ℝ 2 μ)
    (hw : MemLp (fun x ↦ WithLp.toLp 2 fun j : ι ↦ (w j : α → ℝ) x) 2 μ) :
    ‖hw.toLp _‖ ^ 2 = ∑ j : ι, ‖w j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : ∀ j : ι, ‖w j‖ ^ 2 = ∫ x, (w j : α → ℝ) x ^ 2 ∂μ := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j,
    ← integral_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (w j)).integrable_sq]
  refine integral_congr_ae (hw.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Pairing a divergence-free `H¹₀` test field against the Helmholtz-projected Laplacian. -/
public theorem sum_inner_value_pLapC {D : Opens Euclid3}
    (u v : SobolevH10Vec D) (hdiv_v : sobolevDivH10L (Ω := D) v = 0)
    (W : Fin 3 → Wkp volume D 2 2)
    (hW : ∀ j : Fin 3, Wkp.lowerOrder 1 (W j) = (u j : W1p volume D 2))
    (pLapC : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (π : W1p volume D 2)
    (hsplit : ∀ j : Fin 3, realLaplacianL (W j) = pLapC j + w1pPartialDerivL (Ω := D) j π) :
    ∑ j : Fin 3, ⟪W1p.value (v j : W1p volume D 2), pLapC j⟫_ℝ =
      -∑ j : Fin 3, ⟪W1p.gradient (u j : W1p volume D 2),
        W1p.gradient (v j : W1p volume D 2)⟫_ℝ := by
  have hsub : ∀ j : Fin 3, pLapC j = realLaplacianL (W j) - w1pPartialDerivL (Ω := D) j π :=
    fun j ↦ by rw [hsplit j]; abel
  simp_rw [hsub, inner_sub_right, Finset.sum_sub_distrib]
  have hπ0 := sum_inner_value_w1pPartialDerivL_eq_zero_of_div_zero hdiv_v π
  have hlap0 : ∀ j : Fin 3, ⟪W1p.value (v j : W1p volume D 2), realLaplacianL (W j)⟫_ℝ =
      -⟪W1p.gradient (u j : W1p volume D 2), W1p.gradient (v j : W1p volume D 2)⟫_ℝ := fun j ↦ by
    rw [real_inner_comm, ← hW j]
    linarith [inner_gradient_eq_neg_inner_realLaplacianL (W j) (v j).2]
  rw [hπ0, sub_zero, Finset.sum_congr rfl fun j _ ↦ hlap0 j, Finset.sum_neg_distrib]

/-- Componentwise orthogonality `∑ j ⟪w_j, ∂_j Q⟫ = 0` from `⟪w, ∇ Q⟫ = 0`. -/
public theorem sum_inner_compLp_proj_w1pPartialDerivL_eq_zero {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (w : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (Q : W1p volume D 2) (hw : ⟪w, W1p.gradient Q⟫_ℝ = 0) :
    ∑ j : Fin n, ⟪(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w,
      w1pPartialDerivL (Ω := D) j Q⟫_ℝ = 0 := by
  let μD := volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))
  rw [← hw, L2.inner_def]
  have h1 : ∀ j : Fin n, ⟪(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w,
      w1pPartialDerivL (Ω := D) j Q⟫_ℝ =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), w x j * W1p.gradient Q x j := fun j ↦ by
    rw [inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp w,
      w1pPartialDerivL_apply_ae (Ω := D) j Q] with x hx1 hx2
    rw [hx1, hx2, PiLp.proj_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have hint : ∀ j : Fin n, Integrable (fun x ↦ w x j * W1p.gradient Q x j) μD := fun j ↦
    ((Lp.memLp w).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)).integrable_mul
      ((Lp.memLp (W1p.gradient Q)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j))
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Squared `L²` norm of a vector field equals the sum of squared `L²` norms of its components. -/
public theorem norm_sq_euclid3_lp_eq_sum_proj {D : Opens Euclid3}
    (w : Lp Euclid3 2 (volume.restrict (D : Set Euclid3))) :
    ‖w‖ ^ 2 = ∑ j : Fin 3, ‖(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w‖ ^ 2 := by
  let μD := volume.restrict (D : Set Euclid3)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcomp : ∀ j : Fin 3, ‖(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w‖ ^ 2 =
      ∫ x in (D : Set Euclid3), (w x j) ^ 2 := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp w] with x hx
    rw [hx, PiLp.proj_apply, sq]
  have hint : ∀ j : Fin 3, Integrable (fun x ↦ (w x j) ^ 2) μD := fun j ↦
    ((Lp.memLp w).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)).integrable_sq
  rw [Finset.sum_congr rfl fun j _ ↦ hcomp j, ← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Energy identity `∑ ‖w_j‖² = -∑ ⟪f_j, w_j⟫` from `∇P = f + ΔW`, `ΔW = w + ∇π`, `w ⊥ ∇H¹`. -/
public theorem helmholtz_orth_norm_eq {n : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    (w : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (P π : W1p volume D 2)
    (f : Fin n → Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (W : Fin n → Wkp volume D 2 2)
    (hw : ∀ Q : W1p volume D 2, ⟪w, W1p.gradient Q⟫_ℝ = 0)
    (hP : ∀ j : Fin n, w1pPartialDerivL (Ω := D) j P = f j + realLaplacianL (W j))
    (hsp : ∀ j : Fin n, realLaplacianL (W j) =
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLp w + w1pPartialDerivL (Ω := D) j π) :
    ∑ j : Fin n, ‖(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w‖ ^ 2 =
      -∑ j : Fin n, ⟪f j, (EuclideanSpace.proj (𝕜 := ℝ) j).compLp w⟫_ℝ := by
  have h1 : ∑ j : Fin n, ⟪(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w,
      f j + ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp w +
        w1pPartialDerivL (Ω := D) j π)⟫_ℝ = 0 := by
    simpa only [hP, hsp] using sum_inner_compLp_proj_w1pPartialDerivL_eq_zero w P (hw P)
  simp only [inner_add_right, Finset.sum_add_distrib, real_inner_self_eq_norm_sq] at h1
  have hf : ∑ j : Fin n, ⟪(EuclideanSpace.proj (𝕜 := ℝ) j).compLp w, f j⟫_ℝ =
      ∑ j : Fin n, ⟪f j, (EuclideanSpace.proj (𝕜 := ℝ) j).compLp w⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
  linarith [sum_inner_compLp_proj_w1pPartialDerivL_eq_zero w π (hw π)]

end ComplexL2Bridges

end PaperLib.Analysis.StokesOseenExterior
