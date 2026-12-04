/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryBarrier
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartPullback
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MatrixDecomp
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurAlgebra

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Half-ball closure MVT and pulled-back Monge–Ampère PDE in flattened charts

This module complements `SchurAlgebra` (publicly re-exported above) with the geometric calculus
and PDE identities on a flattened `GraphBoundaryChart` shared by `EvansKrylovBoundary` and
`MongeAmpereBootstrap`:

1. **Section 1 (Half-ball closure MVT & boundary-trace corollaries)**:
   - `halfBall_closure_mvt` via positive `e_{i₀}` shifts, 1D MVT, and `isCompact_Icc`.
   - `halfBall_closure_abs_sub_le`, `halfBall_closure_tangential_deriv_zero`,
     `halfBall_closure_hasDerivWithinAt_normal`, and `halfBall_closure_abs_le_mul_coord`.
2. **Section 2 (Pulled-back Monge–Ampère Hessian & tangential PDE)**:
   - `jacMat`, `chartHessian`, symmetry, determinant without `abs`
     `(chartHessian H Φ y).det = ((fderiv ℝ Φ y).det) ^ 2 * (H (Φ y)).det`, uniform ellipticity
     for `chartHessian` and its inverse.
   - Exact relation `chartHessian_mongeAmpere_eq` to `fderiv ℝ (fderiv ℝ (u ∘ c.Φ))`.
   - Differentiated tangential PDE `tangential_mongeAmpere_pde_identity` for
     `w_p = ∂_p ((u - φ) ∘ c.Φ)` containing zero `D³u` terms on the right-hand side.
   - Explicit uniform RHS bound `tangential_mongeAmpere_pde_bound` and compact-ball chart
     `C³` bounds `exists_chart_c3_bounds`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

/-! ## Section 1: Universal half-ball closure MVT and trace corollaries -/

section HalfBallMVT

private lemma tendsto_inv_add_two_atTop :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
  congr 1
  ring

private lemma convex_mem_closedHalfBall {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {i₀ : Fin (m + 1)} {r t : ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedHalfBall z₀ i₀ r) (hy : y ∈ closedHalfBall z₀ i₀ r)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ closedHalfBall z₀ i₀ r := by
  refine mem_closedHalfBall.2 ⟨?_, ?_⟩
  · exact convex_closedBall z₀ r (mem_closedHalfBall.1 hx).1 (mem_closedHalfBall.1 hy).1
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (mem_closedHalfBall.1 hx).2)
      (mul_nonneg ht.1 (mem_closedHalfBall.1 hy).2)

/-- **Universal half-ball closure MVT**: if `f` is continuous on `closedHalfBall z₀ i₀ R`, `C¹` on
`halfBall z₀ i₀ R`, and `Df` continuously extends `fderiv ℝ f` to `closedHalfBall z₀ i₀ R`, then
for any `x, y ∈ closedHalfBall z₀ i₀ r` with `r < R`, there exists `t ∈ [0, 1]` such that
`f y - f x = Df ((1 - t) • x + t • y) (y - x)`. -/
theorem halfBall_closure_mvt {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)}
    {R r : ℝ} (hr_lt : r < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Df : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closedHalfBall z₀ i₀ R))
    (hf_cd : ContDiffOn ℝ 1 f (halfBall z₀ i₀ R))
    (hDf_cont : ContinuousOn Df (closedHalfBall z₀ i₀ R))
    (hDf_eq : ∀ w ∈ halfBall z₀ i₀ R, Df w = fderiv ℝ f w)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedHalfBall z₀ i₀ r) (hy : y ∈ closedHalfBall z₀ i₀ r) :
    ∃ t ∈ Icc (0 : ℝ) 1, f y - f x = Df ((1 - t) • x + t • y) (y - x) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  have hgap : 0 < R - r := sub_pos.2 hr_lt
  let ε : ℕ → ℝ := fun k ↦ (R - r) / (2 * ((k : ℝ) + 2))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < R - r := fun k ↦ by
    dsimp [ε]
    have hden : (1 : ℝ) < 2 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_self hgap hden
  have hε_t : Tendsto ε atTop (𝓝 0) := by
    have h2 := tendsto_inv_add_two_atTop.const_mul ((R - r) / 2)
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    dsimp [ε]
    have hk_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hk_ne]
  have hseg_in : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((1 - t) • x + t • y) + ε k • e₀ ∈ halfBall z₀ i₀ R := fun k t ht ↦ by
    have hconv : (1 - t) • x + t • y ∈ closedHalfBall z₀ i₀ r :=
      convex_mem_closedHalfBall hx hy ht
    refine mem_halfBall.2 ⟨?_, ?_⟩
    · have h1 := (mem_closedHalfBall.1 hconv).1
      calc dist (((1 - t) • x + t • y) + ε k • e₀) z₀
          ≤ dist (((1 - t) • x + t • y) + ε k • e₀) ((1 - t) • x + t • y) +
              dist ((1 - t) • x + t • y) z₀ := dist_triangle _ _ _
        _ = ε k + dist ((1 - t) • x + t • y) z₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hε_pos k).le,
              he₀_norm, mul_one]
        _ < (R - r) + r := add_lt_add_of_lt_of_le (hε_lt k) h1
        _ = R := by ring
    · have hnn : 0 ≤ ((1 - t) • x + t • y) i₀ := (mem_closedHalfBall.1 hconv).2
      have hval : (((1 - t) • x + t • y) + ε k • e₀) i₀ =
          ((1 - t) • x + t • y) i₀ + ε k := by
        simp [he₀_i₀]
      rw [hval]
      linarith [hε_pos k]
  have hopen : IsOpen (halfBall z₀ i₀ R) := isOpen_halfBall z₀ i₀ R
  have hex : ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) 1,
      f (y + ε k • e₀) - f (x + ε k • e₀) =
        Df (((1 - t) • x + t • y) + ε k • e₀) (y - x) := fun k ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ ((1 - t) • x + t • y) + ε k • e₀
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
      have hrewrite : γ = fun s ↦ (x + ε k • e₀) + s • (y - x) := by
        funext s; dsimp [γ]; module
      rw [hrewrite]
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add (x + ε k • e₀)
    have hcomp_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (f ∘ γ) (Df (γ t) (y - x)) t := fun t ht ↦ by
      have hmem : γ t ∈ halfBall z₀ i₀ R := hseg_in k t ht
      have hfd := ((hf_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
        one_ne_zero).hasFDerivAt
      rw [hDf_eq (γ t) hmem]
      exact hfd.comp_hasDerivAt t (hγ_d t)
    have hcont : ContinuousOn (f ∘ γ) (Icc 0 1) :=
      fun t ht ↦ (hcomp_d t ht).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ)
      (fun t ↦ Df (γ t) (y - x)) (by norm_num : (0 : ℝ) < 1) hcont
      (fun t ht ↦ hcomp_d t (Ioo_subset_Icc_self ht))
    refine ⟨t, ht, ?_⟩
    have hγ0 : γ 0 = x + ε k • e₀ := by simp [γ]
    have hγ1 : γ 1 = y + ε k • e₀ := by simp [γ]
    simp only [Function.comp_apply, hγ0, hγ1, sub_zero, div_one] at hslope
    exact hslope.symm
  choose tseq htseq_mem htseq_eq using hex
  obtain ⟨t_star, ht_star, φ, hφ_mono, hφ_t⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ Ioo_subset_Icc_self (htseq_mem k)
  refine ⟨t_star, ht_star, ?_⟩
  have hεφ : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_t.comp hφ_mono.tendsto_atTop
  have htφ : Tendsto (fun k ↦ tseq (φ k)) atTop (𝓝 t_star) := hφ_t
  have hlim_x : Tendsto (fun k ↦ x + ε (φ k) • e₀) atTop (𝓝[closedHalfBall z₀ i₀ R] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (tendsto_const_nhds (x := x)).add (hεφ.smul_const e₀)
      simpa only [zero_smul, add_zero] using h
    · exact Eventually.of_forall fun k ↦ halfBall_subset_closedHalfBall (by
        simpa using hseg_in (φ k) 0 ⟨le_rfl, zero_le_one⟩)
  have hlim_y : Tendsto (fun k ↦ y + ε (φ k) • e₀) atTop (𝓝[closedHalfBall z₀ i₀ R] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (tendsto_const_nhds (x := y)).add (hεφ.smul_const e₀)
      simpa only [zero_smul, add_zero] using h
    · exact Eventually.of_forall fun k ↦ halfBall_subset_closedHalfBall (by
        simpa using hseg_in (φ k) 1 ⟨zero_le_one, le_rfl⟩)
  have hlim_mid : Tendsto (fun k ↦ ((1 - tseq (φ k)) • x + tseq (φ k) • y) + ε (φ k) • e₀)
      atTop (𝓝[closedHalfBall z₀ i₀ R] ((1 - t_star) • x + t_star • y)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub htφ).smul_const x
      have h2 := htφ.smul_const y
      have h3 := hεφ.smul_const e₀
      have h := (h1.add h2).add h3
      simpa only [zero_smul, add_zero] using h
    · exact Eventually.of_forall fun k ↦
        halfBall_subset_closedHalfBall
          (hseg_in (φ k) (tseq (φ k)) (Ioo_subset_Icc_self (htseq_mem (φ k))))
  have hxR : x ∈ closedHalfBall z₀ i₀ R := closedHalfBall_subset_closedHalfBall hr_lt.le hx
  have hyR : y ∈ closedHalfBall z₀ i₀ R := closedHalfBall_subset_closedHalfBall hr_lt.le hy
  have hmidR : (1 - t_star) • x + t_star • y ∈ closedHalfBall z₀ i₀ R :=
    closedHalfBall_subset_closedHalfBall hr_lt.le (convex_mem_closedHalfBall hx hy ht_star)
  have hL : Tendsto (fun k ↦ f (y + ε (φ k) • e₀) - f (x + ε (φ k) • e₀))
      atTop (𝓝 (f y - f x)) :=
    ((hf_cont y hyR).tendsto.comp hlim_y).sub ((hf_cont x hxR).tendsto.comp hlim_x)
  have hR : Tendsto (fun k ↦ Df (((1 - tseq (φ k)) • x + tseq (φ k) • y) + ε (φ k) • e₀) (y - x))
      atTop (𝓝 (Df ((1 - t_star) • x + t_star • y) (y - x))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.tendsto _).comp
      ((hDf_cont _ hmidR).tendsto.comp hlim_mid)
  have heq_seq : (fun k ↦ f (y + ε (φ k) • e₀) - f (x + ε (φ k) • e₀)) =
      fun k ↦ Df (((1 - tseq (φ k)) • x + tseq (φ k) • y) + ε (φ k) • e₀) (y - x) :=
    funext fun k ↦ htseq_eq (φ k)
  rw [heq_seq] at hL
  exact tendsto_nhds_unique hL hR

/-- Lipschitz bound on `closedHalfBall z₀ i₀ r` (`r < R`) from `‖Df w‖ ≤ C` on `closedHalfBall`. -/
theorem halfBall_closure_abs_sub_le {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)}
    {R r C : ℝ} (hr_lt : r < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Df : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closedHalfBall z₀ i₀ R))
    (hf_cd : ContDiffOn ℝ 1 f (halfBall z₀ i₀ R))
    (hDf_cont : ContinuousOn Df (closedHalfBall z₀ i₀ R))
    (hDf_eq : ∀ w ∈ halfBall z₀ i₀ R, Df w = fderiv ℝ f w)
    (hDf_bnd : ∀ w ∈ closedHalfBall z₀ i₀ r, ‖Df w‖ ≤ C)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedHalfBall z₀ i₀ r) (hy : y ∈ closedHalfBall z₀ i₀ r) :
    |f y - f x| ≤ C * ‖y - x‖ := by
  obtain ⟨t, ht, heq⟩ := halfBall_closure_mvt hr_lt hf_cont hf_cd hDf_cont hDf_eq hx hy
  have hmid : (1 - t) • x + t • y ∈ closedHalfBall z₀ i₀ r :=
    convex_mem_closedHalfBall hx hy ht
  rw [heq]
  calc |Df ((1 - t) • x + t • y) (y - x)|
      ≤ ‖Df ((1 - t) • x + t • y)‖ * ‖y - x‖ :=
        by simpa only [Real.norm_eq_abs] using (Df _).le_opNorm (y - x)
    _ ≤ C * ‖y - x‖ := mul_le_mul_of_nonneg_right (hDf_bnd _ hmid) (norm_nonneg _)

/-- If `f = 0` on the flat boundary `ball z₀ R ∩ {w | w i₀ = 0}`, then every tangential derivative
`Df z (e_p)` (`p ≠ i₀`) vanishes at every `z ∈ ball z₀ R` with `z i₀ = 0`. -/
theorem halfBall_closure_tangential_deriv_zero {m : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Df : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closedHalfBall z₀ i₀ R))
    (hf_cd : ContDiffOn ℝ 1 f (halfBall z₀ i₀ R))
    (hDf_cont : ContinuousOn Df (closedHalfBall z₀ i₀ R))
    (hDf_eq : ∀ w ∈ halfBall z₀ i₀ R, Df w = fderiv ℝ f w)
    (hzero : ∀ w ∈ ball z₀ R, w i₀ = 0 → f w = 0)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz_b : z ∈ ball z₀ R) (hz_i : z i₀ = 0)
    {p : Fin (m + 1)} (hp : p ≠ i₀) :
    Df z (EuclideanSpace.single p 1) = 0 := by
  let e_p : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  have hep_norm : ‖e_p‖ = 1 := by simp [e_p, PiLp.norm_single]
  have hep_i₀ : e_p i₀ = 0 := by simp [e_p, hp.symm]
  have hdz : dist z z₀ < R := mem_ball.1 hz_b
  let r : ℝ := (dist z z₀ + R) / 2
  have hr_lt : r < R := by dsimp [r]; linarith
  have hgap : 0 < r - dist z z₀ := by dsimp [r]; linarith
  let hseq : ℕ → ℝ := fun k ↦ (r - dist z z₀) / ((k : ℝ) + 2)
  have hh_pos : ∀ k, 0 < hseq k := fun k ↦ by dsimp [hseq]; positivity
  have hh_lt : ∀ k, hseq k < r - dist z z₀ := fun k ↦ by
    dsimp [hseq]
    exact div_lt_self hgap (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh_t : Tendsto hseq atTop (𝓝 0) := by
    have h2 := tendsto_inv_add_two_atTop.const_mul (r - dist z z₀)
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ by dsimp [hseq]; rw [div_eq_mul_inv]
  have hex : ∀ k : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, Df (z + (t * hseq k) • e_p) e_p = 0 := fun k ↦ by
    let y : EuclideanSpace ℝ (Fin (m + 1)) := z + hseq k • e_p
    have hy_i : y i₀ = 0 := by simp [y, hz_i, hep_i₀]
    have hy_dist : dist y z₀ ≤ r := by
      calc dist y z₀ ≤ dist y z + dist z z₀ := dist_triangle y z z₀
        _ = hseq k + dist z z₀ := by
            rw [dist_eq_norm, show y - z = hseq k • e_p by simp [y], norm_smul,
              Real.norm_of_nonneg (hh_pos k).le, hep_norm, mul_one]
        _ ≤ r := by linarith [hh_lt k]
    have hz_in : z ∈ closedHalfBall z₀ i₀ r :=
      mem_closedHalfBall.2 ⟨by linarith [hgap], hz_i.ge⟩
    have hy_in : y ∈ closedHalfBall z₀ i₀ r := mem_closedHalfBall.2 ⟨hy_dist, hy_i.ge⟩
    obtain ⟨t, ht, hmvt⟩ := halfBall_closure_mvt hr_lt hf_cont hf_cd hDf_cont hDf_eq hz_in hy_in
    have hfy : f y = 0 := hzero y (mem_ball.2 (hy_dist.trans_lt hr_lt)) hy_i
    have hfz : f z = 0 := hzero z hz_b hz_i
    have hmid : (1 - t) • z + t • y = z + (t * hseq k) • e_p := by dsimp [y]; module
    have hdiff : y - z = hseq k • e_p := by dsimp [y]; abel
    rw [hfy, hfz, sub_self, hmid, hdiff, map_smul, smul_eq_mul] at hmvt
    refine ⟨t, ht, (mul_eq_zero.1 hmvt.symm).resolve_left (hh_pos k).ne'⟩
  choose tseq htseq hEq using hex
  have hlim : Tendsto (fun k ↦ z + (tseq k * hseq k) • e_p) atTop
      (𝓝[closedHalfBall z₀ i₀ R] z) := by
    have hth : Tendsto (fun k ↦ tseq k * hseq k) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ mul_nonneg (htseq k).1 (hh_pos k).le) (fun k ↦ ?_) hh_t
      simpa using mul_le_mul_of_nonneg_right (htseq k).2 (hh_pos k).le
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hth.smul_const e_p)) ?_
    refine Eventually.of_forall fun k ↦ mem_closedHalfBall.2 ⟨?_, ?_⟩
    · calc dist (z + (tseq k * hseq k) • e_p) z₀
          ≤ dist (z + (tseq k * hseq k) • e_p) z + dist z z₀ := dist_triangle _ _ _
        _ = tseq k * hseq k + dist z z₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (mul_nonneg (htseq k).1 (hh_pos k).le), hep_norm, mul_one]
        _ ≤ hseq k + dist z z₀ := by
            have := mul_le_mul_of_nonneg_right (htseq k).2 (hh_pos k).le
            linarith
        _ ≤ R := by linarith [hh_lt k, hr_lt]
    · simp [hz_i, hep_i₀]
  have hzR : z ∈ closedHalfBall z₀ i₀ R := mem_closedHalfBall.2 ⟨hdz.le, hz_i.ge⟩
  have htend : Tendsto (fun k ↦ Df (z + (tseq k * hseq k) • e_p) e_p) atTop (𝓝 (Df z e_p)) :=
    ((ContinuousLinearMap.apply ℝ ℝ e_p).continuous.tendsto _).comp
      ((hDf_cont z hzR).tendsto.comp hlim)
  have hzero_t : Tendsto (fun k ↦ Df (z + (tseq k * hseq k) • e_p) e_p) atTop (𝓝 0) := by
    simp only [hEq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hzero_t

/-- Right-hand normal derivative at a flat boundary point `z ∈ ball z₀ R` (`z i₀ = 0`):
`HasDerivWithinAt (fun t ↦ f (z + t • e_{i₀})) (Df z e_{i₀}) (Ici 0) 0`. -/
theorem halfBall_closure_hasDerivWithinAt_normal {m : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Df : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closedHalfBall z₀ i₀ R))
    (hf_cd : ContDiffOn ℝ 1 f (halfBall z₀ i₀ R))
    (hDf_cont : ContinuousOn Df (closedHalfBall z₀ i₀ R))
    (hDf_eq : ∀ w ∈ halfBall z₀ i₀ R, Df w = fderiv ℝ f w)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz_b : z ∈ ball z₀ R) (hz_i : z i₀ = 0) :
    HasDerivWithinAt (fun t : ℝ ↦ f (z + t • EuclideanSpace.single i₀ 1))
      (Df z (EuclideanSpace.single i₀ 1)) (Ici 0) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  have hdz : dist z z₀ < R := mem_ball.1 hz_b
  let r : ℝ := (dist z z₀ + R) / 2
  have hr_lt : r < R := by dsimp [r]; linarith
  have hgap : 0 < r - dist z z₀ := by dsimp [r]; linarith
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hzR : z ∈ closedHalfBall z₀ i₀ R := mem_closedHalfBall.2 ⟨hdz.le, hz_i.ge⟩
  have hcont_ev : ContinuousWithinAt (fun w ↦ Df w e₀) (closedHalfBall z₀ i₀ R) z :=
    ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.tendsto _).comp (hDf_cont z hzR).tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hcont_ev ε hε
  have hδ' : 0 < min δ (r - dist z z₀) := lt_min hδ_pos hgap
  filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ) \ {0})
    (Metric.ball_mem_nhds (0 : ℝ) hδ')] with t ⟨⟨ht_nn, ht_ne⟩, ht_ball⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht_ne)
  have ht_lt_min : t < min δ (r - dist z z₀) := by
    have := mem_ball.1 ht_ball
    rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at this
  have ht_lt_gap : t < r - dist z z₀ := lt_of_lt_of_le ht_lt_min (min_le_right _ _)
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
  have hz_in : z ∈ closedHalfBall z₀ i₀ r :=
    mem_closedHalfBall.2 ⟨by linarith [hgap], hz_i.ge⟩
  have hy_in : z + t • e₀ ∈ closedHalfBall z₀ i₀ r := by
    refine mem_closedHalfBall.2 ⟨?_, ?_⟩
    · calc dist (z + t • e₀) z₀ ≤ dist (z + t • e₀) z + dist z z₀ := dist_triangle _ _ _
        _ = t + dist z z₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
              he₀_norm, mul_one]
        _ ≤ r := by linarith
    · simp [hz_i, he₀_i₀, ht_pos.le]
  obtain ⟨θ, hθ, hmvt⟩ := halfBall_closure_mvt hr_lt hf_cont hf_cd hDf_cont hDf_eq hz_in hy_in
  have hmid : (1 - θ) • z + θ • (z + t • e₀) = z + (θ * t) • e₀ := by module
  have hdiff : (z + t • e₀) - z = t • e₀ := add_sub_cancel_left _ _
  rw [hmid, hdiff, map_smul, smul_eq_mul] at hmvt
  have hslope : slope (fun s : ℝ ↦ f (z + s • e₀)) 0 t = Df (z + (θ * t) • e₀) e₀ := by
    rw [slope_def_field, sub_zero, zero_smul, add_zero, hmvt, mul_div_cancel_left₀ _ ht_pos.ne']
  rw [hslope]
  have hw_in : z + (θ * t) • e₀ ∈ closedHalfBall z₀ i₀ R := by
    refine mem_closedHalfBall.2 ⟨?_, ?_⟩
    · calc dist (z + (θ * t) • e₀) z₀
          ≤ dist (z + (θ * t) • e₀) z + dist z z₀ := dist_triangle _ _ _
        _ = θ * t + dist z z₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hθ.1 ht_pos.le), he₀_norm, mul_one]
        _ ≤ t + dist z z₀ := by
            have := mul_le_mul_of_nonneg_right hθ.2 ht_pos.le; linarith
        _ ≤ R := by linarith
    · simp [hz_i, he₀_i₀, mul_nonneg hθ.1 ht_pos.le]
  have hw_dist : dist (z + (θ * t) • e₀) z < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hθ.1 ht_pos.le), he₀_norm, mul_one]
    have := mul_le_mul_of_nonneg_right hθ.2 ht_pos.le
    linarith
  exact hδ hw_in hw_dist

/-- Linear vanishing bound `|f y| ≤ C₀ * y i₀` on `closedHalfBall z₀ i₀ r` (`r < R`, `z₀ i₀ = 0`)
when `f = 0` on `{w i₀ = 0}` and `|Df w (e_{i₀})| ≤ C₀`. -/
theorem halfBall_closure_abs_le_mul_coord {m : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)} (hz₀ : z₀ i₀ = 0)
    {R r C₀ : ℝ} (hr_lt : r < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Df : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closedHalfBall z₀ i₀ R))
    (hf_cd : ContDiffOn ℝ 1 f (halfBall z₀ i₀ R))
    (hDf_cont : ContinuousOn Df (closedHalfBall z₀ i₀ R))
    (hDf_eq : ∀ w ∈ halfBall z₀ i₀ R, Df w = fderiv ℝ f w)
    (hzero : ∀ w ∈ closedHalfBall z₀ i₀ r, w i₀ = 0 → f w = 0)
    (hDf_bnd : ∀ w ∈ closedHalfBall z₀ i₀ r, |Df w (EuclideanSpace.single i₀ 1)| ≤ C₀)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ closedHalfBall z₀ i₀ r) :
    |f y| ≤ C₀ * y i₀ := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  let y' : EuclideanSpace ℝ (Fin (m + 1)) := y - (y i₀) • e₀
  have hy'_i₀ : y' i₀ = 0 := by simp [y', he₀_i₀]
  have hy'_dist : dist y' z₀ ≤ dist y z₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖y' - z₀‖ ^ 2 ≤ ‖y - z₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simpa [y', hz₀, he₀_i₀] using sq_nonneg (y i)
      · simp [y', e₀, hi]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hy'_in : y' ∈ closedHalfBall z₀ i₀ r :=
    mem_closedHalfBall.2 ⟨hy'_dist.trans (mem_closedHalfBall.1 hy).1, hy'_i₀.ge⟩
  obtain ⟨t, ht, hmvt⟩ := halfBall_closure_mvt hr_lt hf_cont hf_cd hDf_cont hDf_eq hy'_in hy
  have hmid : (1 - t) • y' + t • y ∈ closedHalfBall z₀ i₀ r :=
    convex_mem_closedHalfBall hy'_in hy ht
  have hy_sub : y - y' = (y i₀) • e₀ := by dsimp [y']; abel
  rw [hzero y' hy'_in hy'_i₀, sub_zero, hy_sub, map_smul, smul_eq_mul] at hmvt
  rw [hmvt, abs_mul, abs_of_nonneg (mem_closedHalfBall.1 hy).2, mul_comm]
  exact mul_le_mul_of_nonneg_right (hDf_bnd _ hmid) (mem_closedHalfBall.1 hy).2

end HalfBallMVT

/-! ## Section 2: Pulled-back Monge–Ampère Hessian and differentiated tangential PDE -/

section ChartMongeAmpere

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {y v : E}
    (hf : HasFDerivAt f f' y) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • v)) (f' v) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hf' : HasFDerivAt f f' (y + (0 : ℝ) • v) := h0.symm ▸ hf
  exact hf'.comp_hasDerivAt 0 hcurve

/-- The Jacobian matrix `(J_Φ y) i p = (fderiv ℝ Φ y (e_p)) i` representing `fderiv ℝ Φ y` via
`(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm`. -/
@[expose] def jacMat {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ y)

@[simp]
theorem toEuclideanCLM_jacMat {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacMat Φ y) = fderiv ℝ Φ y :=
  StarAlgEquiv.apply_symm_apply _ _

theorem jacMat_apply {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (i p : Fin (m + 1)) :
    jacMat Φ y i p = fderiv ℝ Φ y (EuclideanSpace.single p 1) i := by
  have h := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) (jacMat Φ y)
    (EuclideanSpace.single p (1 : ℝ)) i
  rw [toEuclideanCLM_jacMat] at h
  have hsum : ∑ j : Fin (m + 1), jacMat Φ y i j * (EuclideanSpace.single p (1 : ℝ)) j =
      jacMat Φ y i p := by
    simp [PiLp.single_apply]
  linarith [h, hsum]

@[simp]
theorem det_jacMat {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (jacMat Φ y).det = (fderiv ℝ Φ y).det := by
  rw [← Matrix.det_toEuclideanCLM, toEuclideanCLM_jacMat]

theorem jacMat_mul_leftInv {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) :
    jacMat c.Ψ (c.Φ y) * jacMat c.Φ y = 1 := by
  have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
    (((c.contDiffOn_Φ.of_le hk).differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)).hasFDerivAt
  have hΨd : HasFDerivAt c.Ψ (fderiv ℝ c.Ψ (c.Φ y)) (c.Φ y) :=
    (((c.contDiffOn_Ψ.of_le hk).differentiableOn one_ne_zero (c.Φ y)
      (c.mapsTo_Φ hy)).differentiableAt (c.isOpen_V.mem_nhds (c.mapsTo_Φ hy))).hasFDerivAt
  have hev : (c.Ψ ∘ c.Φ) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ c.leftInvOn hw
  have hcomp : (fderiv ℝ c.Ψ (c.Φ y)).comp (fderiv ℝ c.Φ y) = ContinuousLinearMap.id ℝ _ := by
    have h := (hΨd.comp y hΦd).fderiv
    rw [hev.fderiv_eq, fderiv_id] at h
    exact h.symm
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ))
  rw [map_mul, toEuclideanCLM_jacMat, toEuclideanCLM_jacMat, map_one]
  exact hcomp

/-- Pulled-back Hessian matrix `(J_Φ y)ᵀ * H (Φ y) * J_Φ y` in flattened chart coordinates. -/
@[expose] def chartHessian {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (jacMat Φ y)ᵀ * H (Φ y) * jacMat Φ y

theorem chartHessian_apply {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    chartHessian H Φ y p q =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        H (Φ y) i j * (fderiv ℝ Φ y (EuclideanSpace.single p 1) i) *
          (fderiv ℝ Φ y (EuclideanSpace.single q 1) j) := by
  simp only [chartHessian, Matrix.mul_apply, Matrix.transpose_apply, jacMat_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chartHessian_bilinear_eq {m : ℕ}
    (B : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    chartHessian
      (fun x ↦ Matrix.of fun i j ↦
        B x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Φ y p q =
      B (Φ y) (fderiv ℝ Φ y (EuclideanSpace.single p 1))
        (fderiv ℝ Φ y (EuclideanSpace.single q 1)) := by
  rw [chartHessian_apply]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
      w = ∑ i : Fin (m + 1), w i • EuclideanSpace.single i (1 : ℝ) := fun w ↦ by
    ext k; simp [Pi.single_apply]
  conv_rhs =>
    rw [hexp (fderiv ℝ Φ y (EuclideanSpace.single p 1)),
      hexp (fderiv ℝ Φ y (EuclideanSpace.single q 1))]
  simp only [Matrix.of_apply, map_sum, map_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chartHessian_isSymm {m : ℕ}
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hH : (H (Φ y)).IsSymm) :
    (chartHessian H Φ y).IsSymm := by
  dsimp only [chartHessian, Matrix.IsSymm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
    Matrix.mul_assoc]

/-- Determinant identity without `abs`:
`(chartHessian H Φ y).det = ((fderiv ℝ Φ y).det) ^ 2 * (H (Φ y)).det`. -/
theorem det_chartHessian {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (chartHessian H Φ y).det = ((fderiv ℝ Φ y).det) ^ 2 * (H (Φ y)).det := by
  dsimp only [chartHessian]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_jacMat]
  ring

theorem chartHessian_toQuadraticForm' {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (chartHessian H Φ y).toQuadraticForm' ξ =
      (H (Φ y)).toQuadraticForm' (fderiv ℝ Φ y ξ) := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
  have hmul : (jacMat Φ y) *ᵥ WithLp.ofLp ξ = WithLp.ofLp (fderiv ℝ Φ y ξ) := by
    ext i
    rw [← toEuclideanCLM_jacMat, Matrix.toEuclideanCLM_apply_apply]
    rfl
  dsimp only [chartHessian]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hmul]

theorem chartHessian_bilinearForm {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.ofLp η ⬝ᵥ (chartHessian H Φ y *ᵥ WithLp.ofLp ξ) =
      WithLp.ofLp (fderiv ℝ Φ y η) ⬝ᵥ (H (Φ y) *ᵥ WithLp.ofLp (fderiv ℝ Φ y ξ)) := by
  have h1 : (jacMat Φ y) *ᵥ WithLp.ofLp ξ = WithLp.ofLp (fderiv ℝ Φ y ξ) := by
    ext i; rw [← toEuclideanCLM_jacMat, Matrix.toEuclideanCLM_apply_apply]; rfl
  have h2 : (jacMat Φ y) *ᵥ WithLp.ofLp η = WithLp.ofLp (fderiv ℝ Φ y η) := by
    ext i; rw [← toEuclideanCLM_jacMat, Matrix.toEuclideanCLM_apply_apply]; rfl
  dsimp only [chartHessian]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h2]

/-- Both `1 ≤ c.L` and `1 ≤ c.L'` hold automatically for any `GraphBoundaryChart`, because the
derivatives at the origin / center are orthogonal isometries. -/
theorem GraphBoundaryChart.one_le_L_and_L' {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) :
    1 ≤ c.L ∧ 1 ≤ c.L' := by
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hL : (1 : ℝ) ≤ c.L := by
    calc (1 : ℝ) = ‖c.rot.symm e0‖ := by rw [LinearIsometryEquiv.norm_map, he]
      _ = ‖fderiv ℝ c.Φ 0 e0‖ := by rw [c.hasFDerivAt_Φ_zero.fderiv]; rfl
      _ ≤ ‖fderiv ℝ c.Φ 0‖ * ‖e0‖ := (fderiv ℝ c.Φ 0).le_opNorm e0
      _ = ‖fderiv ℝ c.Φ 0‖ := by rw [he, mul_one]
      _ ≤ c.L := c.norm_fderiv_Φ_le 0 (mem_ball_self c.R_pos)
  have hL' : (1 : ℝ) ≤ c.L' := by
    calc (1 : ℝ) = ‖c.rot e0‖ := by rw [LinearIsometryEquiv.norm_map, he]
      _ = ‖fderiv ℝ c.Ψ x₀ e0‖ := by rw [c.hasFDerivAt_Ψ_center.fderiv]; rfl
      _ ≤ ‖fderiv ℝ c.Ψ x₀‖ * ‖e0‖ := (fderiv ℝ c.Ψ x₀).le_opNorm e0
      _ = ‖fderiv ℝ c.Ψ x₀‖ := by rw [he, mul_one]
      _ ≤ c.L' := c.norm_fderiv_Ψ_le x₀ c.center_mem_V
  exact ⟨hL, hL'⟩

/-- Uniform positivity of `c.L` and `c.L'` for any `GraphBoundaryChart`. -/
theorem GraphBoundaryChart.L_pos_and_L'_pos {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) :
    0 < c.L ∧ 0 < c.L' :=
  let ⟨hL, hL'⟩ := c.one_le_L_and_L'
  ⟨lt_of_lt_of_le zero_lt_one hL, lt_of_lt_of_le zero_lt_one hL'⟩

/-- Uniform ellipticity of `chartHessian H c.Φ` on any subset `S ⊆ ball 0 c.R` mapped into `Ω`
where `H` is uniformly elliptic with constants `(lam_H, Lam_H)`. -/
theorem chartHessian_uniformlyElliptic {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω S : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) (hS : S ⊆ ball 0 c.R)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH : UniformlyEllipticOn (c.Φ '' S) H lam_H Lam_H) :
    UniformlyEllipticOn S (chartHessian H c.Φ) (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) := by
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  have hsq1 : (1 : ℝ) ≤ c.L ^ 2 := by nlinarith
  have hsq2 : (1 : ℝ) ≤ c.L' ^ 2 := by nlinarith
  rw [uniformlyEllipticOn_iff]
  have ⟨_, _, hH_pt⟩ := uniformlyEllipticOn_iff.1 hH
  refine ⟨div_pos hlam (sq_pos_of_pos hL'_pos), ?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · calc lam_H / c.L' ^ 2 ≤ lam_H := div_le_self hlam.le hsq2
      _ ≤ Lam_H := hLam
      _ ≤ Lam_H * c.L ^ 2 := le_mul_of_one_le_right (by linarith) hsq1
  · intro ξ
    have hyR : y ∈ ball 0 c.R := hS hy
    rw [chartHessian_toQuadraticForm']
    have hinv_id : fderiv ℝ c.Ψ (c.Φ y) (fderiv ℝ c.Φ y ξ) = ξ := by
      have hmul := jacMat_mul_leftInv hk c hyR
      have := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M ξ) hmul
      simpa [map_mul, toEuclideanCLM_jacMat] using this
    have hnorm : ‖ξ‖ ≤ c.L' * ‖fderiv ℝ c.Φ y ξ‖ := by
      calc ‖ξ‖ = ‖fderiv ℝ c.Ψ (c.Φ y) (fderiv ℝ c.Φ y ξ)‖ := by rw [hinv_id]
        _ ≤ ‖fderiv ℝ c.Ψ (c.Φ y)‖ * ‖fderiv ℝ c.Φ y ξ‖ := (fderiv ℝ c.Ψ (c.Φ y)).le_opNorm _
        _ ≤ c.L' * ‖fderiv ℝ c.Φ y ξ‖ :=
            mul_le_mul_of_nonneg_right (c.norm_fderiv_Ψ_le _ (c.mapsTo_Φ hyR)) (norm_nonneg _)
    have hdiv : ‖ξ‖ / c.L' ≤ ‖fderiv ℝ c.Φ y ξ‖ := (div_le_iff₀' hL'_pos).2 hnorm
    calc lam_H / c.L' ^ 2 * ‖ξ‖ ^ 2 = lam_H * (‖ξ‖ / c.L') ^ 2 := by ring
      _ ≤ lam_H * ‖fderiv ℝ c.Φ y ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2) hlam.le
      _ ≤ (H (c.Φ y)).toQuadraticForm' (fderiv ℝ c.Φ y ξ) := (hH_pt ⟨y, hy, rfl⟩).1 _
  · intro η ξ
    have hyR : y ∈ ball 0 c.R := hS hy
    rw [chartHessian_bilinearForm]
    have hη : ‖fderiv ℝ c.Φ y η‖ ≤ c.L * ‖η‖ :=
      ((fderiv ℝ c.Φ y).le_opNorm η).trans
        (mul_le_mul_of_nonneg_right (c.norm_fderiv_Φ_le y hyR) (norm_nonneg η))
    have hξ : ‖fderiv ℝ c.Φ y ξ‖ ≤ c.L * ‖ξ‖ :=
      ((fderiv ℝ c.Φ y).le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_right (c.norm_fderiv_Φ_le y hyR) (norm_nonneg ξ))
    calc |WithLp.ofLp (fderiv ℝ c.Φ y η) ⬝ᵥ (H (c.Φ y) *ᵥ WithLp.ofLp (fderiv ℝ c.Φ y ξ))|
        ≤ Lam_H * ‖fderiv ℝ c.Φ y η‖ * ‖fderiv ℝ c.Φ y ξ‖ := (hH_pt ⟨y, hy, rfl⟩).2 _ _
      _ ≤ Lam_H * (c.L * ‖η‖) * (c.L * ‖ξ‖) := by
          have hLam_nn : 0 ≤ Lam_H := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hη hLam_nn) hξ (norm_nonneg _) (by positivity)
      _ = Lam_H * c.L ^ 2 * ‖η‖ * ‖ξ‖ := by ring

/-- Exact second-order chain rule linking `chartHessian (mongeAmpereHessian u) c.Φ` to the flat
Hessian `mongeAmpereHessian (u ∘ c.Φ)` minus the lower-order chart term
`fderiv ℝ u (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y e_p e_q)`. -/
theorem chartHessian_mongeAmpere_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    chartHessian (mongeAmpereHessian u) c.Φ y p q =
      fderiv ℝ (fderiv ℝ (u ∘ c.Φ)) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) -
        fderiv ℝ u (c.Φ y)
          (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
  have hopen : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) :=
    isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ2 : ContDiffOn ℝ 2 c.Φ (halfBall 0 0 c.R) :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hpb := fderiv_fderiv_comp_eq_pullbackHess hopen hΩ_open hu hΦ2 hmaps hy
  have hval := congrArg (fun B ↦ B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) hpb
  simp only [pullbackHess_apply] at hval
  have hch : chartHessian (mongeAmpereHessian u) c.Φ y p q =
      fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) := by
    have heq : mongeAmpereHessian u = fun x ↦ Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext x i j; simp [mongeAmpereHessian_apply]
    rw [heq]
    exact chartHessian_bilinear_eq (fderiv ℝ (fderiv ℝ u)) c.Φ y p q
  linarith

/-- Symmetry of 3rd partial derivatives: `∂_p (∂_{qr} f) = ∂_{qr} (∂_p f)` on an open set. -/
theorem hasDerivAt_snd_partial_eq_snd_partial_deriv {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 3 f W)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ W) (p q r : Fin (m + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (y + t • EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) (EuclideanSpace.single r 1))
      (fderiv ℝ (fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) 0 := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let er : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single r 1
  have hf2 : ContDiffOn ℝ 2 (fderiv ℝ f) W :=
    hf.fderiv_of_isOpen (m := 2) hW (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) W :=
    hf2.fderiv_of_isOpen (m := 1) hW (by norm_num)
  have hd_f2 : HasFDerivAt (fderiv ℝ (fderiv ℝ f))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) y :=
    ((hf1.contDiffAt (hW.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  let ev_q : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ _ eq_
  let ev_r : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ er
  let ev_qr := ev_r.comp ev_q
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (y + t • ep) eq_ er)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y ep eq_ er) 0 :=
    hasDerivAt_comp_line (ev_qr.hasFDerivAt.comp y hd_f2)
  refine hd_lhs.congr_deriv ?_
  let ev_p : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ep
  have h1 : fderiv ℝ (fun w ↦ fderiv ℝ f w ep) =ᶠ[𝓝 y]
      fun w ↦ ev_p.comp (fderiv ℝ (fderiv ℝ f) w) := by
    filter_upwards [hW.mem_nhds hy] with w hw
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
      ((hf2.contDiffAt (hW.mem_nhds hw)).differentiableAt two_ne_zero).hasFDerivAt
    exact (ev_p.hasFDerivAt.comp w hd).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun w ↦ fderiv ℝ f w ep)) y =
      (ContinuousLinearMap.compL ℝ _ _ ℝ ev_p).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) := by
    rw [h1.fderiv_eq (𝕜 := ℝ)]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) ℝ ev_p).hasFDerivAt.comp y hd_f2).fderiv
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ev_p,
    ContinuousLinearMap.apply_apply]
  have hs1 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y ep eq_ er =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ ep er := by
    have hsym := (hf2.contDiffAt (hW.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)
    exact congrArg (fun L ↦ L er) (hsym.eq ep eq_)
  have hs2 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ ep er =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ er ep := by
    have hf_2 : ContDiffOn ℝ 2 f W := hf.of_le (by norm_num)
    have hsym_ev : (fun w ↦ fderiv ℝ (fderiv ℝ f) w ep er) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ (fderiv ℝ f) w er ep := by
      filter_upwards [hW.mem_nhds hy] with w hw
      exact (hf_2.contDiffAt (hW.mem_nhds hw)).isSymmSndFDerivAt (by norm_num) ep er
    have hd1 : HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ f) w ep er)
        (((ContinuousLinearMap.apply ℝ ℝ er).comp (ContinuousLinearMap.apply ℝ _ ep)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) y :=
      ((ContinuousLinearMap.apply ℝ ℝ er).comp (ContinuousLinearMap.apply ℝ _ ep)).hasFDerivAt.comp
        y hd_f2
    have hd2 : HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ f) w er ep)
        (((ContinuousLinearMap.apply ℝ ℝ ep).comp (ContinuousLinearMap.apply ℝ _ er)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) y :=
      ((ContinuousLinearMap.apply ℝ ℝ ep).comp (ContinuousLinearMap.apply ℝ _ er)).hasFDerivAt.comp
        y hd_f2
    have heq := hsym_ev.fderiv_eq (𝕜 := ℝ)
    rw [hd1.fderiv, hd2.fderiv] at heq
    simpa using DFunLike.congr_fun heq eq_
  exact hs1.trans hs2

/-- Exact differentiated tangential Monge–Ampère PDE in flat chart coordinates (ZERO `D³u` terms!).
For `h = (u - φ) ∘ c.Φ`, `w_p = ∂_p h`, and `M = chartHessian (mongeAmpereHessian u) c.Φ`, at every
`y ∈ halfBall 0 0 c.R`:
`∑ q r, (M y)⁻¹ q r * ∂_{qr} w_p(y) = (g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y e_p)`
`+ 2 * (fderiv ℝ c.Φ y).det⁻¹ * trace((jacMat c.Φ y).adjugate * ∂_p(jacMat c.Φ y))`
`- ∑ q r, (M y)⁻¹ q r * ∂_{qr}(∂_p (φ ∘ c.Φ))(y)`
`+ ∑ q r, (M y)⁻¹ q r * (D²u(c.Φ y)(DΦ(y) e_p, D²Φ(y) e_q e_r) + Du(c.Φ y)(D³Φ(y) e_p e_q e_r))`.
-/
theorem tangential_mongeAmpere_pde_identity {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hφ : ContDiffOn ℝ 3 φ Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let M : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      chartHessian (mongeAmpereHessian u) c.Φ
    let wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ u (c.Φ w) - φ (c.Φ w)) z ep
    let J' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1) i
    ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
      (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ wp) y (EuclideanSpace.single q 1)
        (EuclideanSpace.single r 1) =
    (g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep) +
      2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace -
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single r 1) +
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r *
          (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
              (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
            fderiv ℝ u (c.Φ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
                (EuclideanSpace.single q 1) (EuclideanSpace.single r 1))) := by
  intro ep M wp J'
  have hopen : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) :=
    isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ_ball : ContDiffOn ℝ 5 c.Φ (ball 0 c.R) := c.contDiffOn_Φ
  have hΦ3 : ContDiffOn ℝ 3 c.Φ (halfBall 0 0 c.R) :=
    (hΦ_ball.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have huΦ : ContDiffOn ℝ 3 (u ∘ c.Φ) (halfBall 0 0 c.R) := hu.comp hΦ3 hmaps
  have hφΦ : ContDiffOn ℝ 3 (φ ∘ c.Φ) (halfBall 0 0 c.R) := hφ.comp hΦ3 hmaps
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := hmaps hy
  have hg_y : 0 < g (c.Φ y) := hg_pos _ hyΩ
  have hdetΦ_ne : (fderiv ℝ c.Φ y).det ≠ 0 :=
    abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy_ball))
  have hM_det : (M y).det = ((fderiv ℝ c.Φ y).det) ^ 2 * g (c.Φ y) := by
    dsimp only [M]
    rw [det_chartHessian, det_mongeAmpereHessian, hdet _ hyΩ]
  have hM_det_pos : 0 < (M y).det := by rw [hM_det]; positivity
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • ep ∈ halfBall 0 0 c.R :=
    hγ.continuousAt.eventually_mem (hopen.mem_nhds (by simpa using hy))
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun q r ↦
    fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (u ∘ c.Φ) z ep)) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single r 1) -
    (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
        (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
      fderiv ℝ u (c.Φ y)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
          (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)))
  have hM_deriv : ∀ q r : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ M (y + t • ep) q r) (M' q r) 0 := fun q r ↦ by
    have hev : (fun t : ℝ ↦ M (y + t • ep) q r) =ᶠ[𝓝 0]
        fun t ↦ fderiv ℝ (fderiv ℝ (u ∘ c.Φ)) (y + t • ep)
            (EuclideanSpace.single q 1) (EuclideanSpace.single r 1) -
          fderiv ℝ u (c.Φ (y + t • ep))
            (fderiv ℝ (fderiv ℝ c.Φ) (y + t • ep)
              (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) := by
      filter_upwards [hnhds] with t ht
      exact chartHessian_mongeAmpere_eq hΩ_open c (hu.of_le (by norm_num)) ht q r
    have h1 := hasDerivAt_snd_partial_eq_snd_partial_deriv hopen huΦ hy p q r
    have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (c.Φ (y + t • ep))
        (fderiv ℝ (fderiv ℝ c.Φ) (y + t • ep)
          (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)))
        (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
            (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
          fderiv ℝ u (c.Φ y)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
              (EuclideanSpace.single q 1) (EuclideanSpace.single r 1))) 0 := by
      have hΦ_fd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
        ((hΦ3.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have hDu_fd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (c.Φ y)) (c.Φ y) :=
        (((hu.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)).contDiffAt
          (hΩ_open.mem_nhds hyΩ)).differentiableAt two_ne_zero).hasFDerivAt
      have hDu_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (c.Φ (y + t • ep)))
          (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)) 0 :=
        hasDerivAt_comp_line (hDu_fd.comp y hΦ_fd)
      have hD2Φ_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • ep)
          (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single r (1 : ℝ)))
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
            (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single r (1 : ℝ))) 0 := by
        have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ c.Φ)) (halfBall 0 0 c.R) :=
          ((hΦ3.fderiv_of_isOpen (m := 2) hopen (by norm_num)).fderiv_of_isOpen (m := 1) hopen
            (by norm_num))
        have hd := ((hcd1.contDiffAt (hopen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
        let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q (1 : ℝ)
        let er_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single r (1 : ℝ)
        let ev := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) er_).comp
          (ContinuousLinearMap.apply ℝ _ eq_)
        exact hasDerivAt_comp_line (ev.hasFDerivAt.comp y hd)
      have hclm := hDu_d.clm_apply hD2Φ_d
      simpa [zero_smul, add_zero, add_comm] using hclm
    exact (h1.sub h2).congr_of_eventuallyEq hev
  have hdet_L := hasDerivAt_det_curve hM_deriv
  have hdet_ev : (fun t : ℝ ↦ (M (y + t • ep)).det) =ᶠ[𝓝 0]
      fun t ↦ ((fderiv ℝ c.Φ (y + t • ep)).det) ^ 2 * g (c.Φ (y + t • ep)) := by
    filter_upwards [hnhds] with t ht
    dsimp only [M]
    rw [det_chartHessian, det_mongeAmpereHessian, hdet _ (hmaps ht)]
  have hJ_deriv : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ jacMat c.Φ (y + t • ep) i j) (J' i j) 0 := fun i j ↦ by
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ c.Φ) (ball 0 c.R) :=
      (hΦ_ball.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)).of_le (by norm_num)
    have hd := ((hcd1.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt
      one_ne_zero).hasFDerivAt
    let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j (1 : ℝ)
    let ev := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ _ ej)
    have hc := hasDerivAt_comp_line (v := ep) (ev.hasFDerivAt.comp y hd)
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simpa [ev, ej] using (jacMat_apply c.Φ (y + t • ep) i j)
  have hdetΦ_deriv : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ c.Φ (y + t • ep)).det)
      ((jacMat c.Φ y).adjugate * J').trace 0 := by
    have h := hasDerivAt_det_curve hJ_deriv
    have h' : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ c.Φ (y + t • ep)).det)
        ((jacMat c.Φ (y + (0 : ℝ) • ep)).adjugate * J').trace 0 :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (det_jacMat c.Φ (y + t • ep)).symm)
    simpa [zero_smul, add_zero] using h'
  have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ((fderiv ℝ c.Φ (y + t • ep)).det) ^ 2)
      (2 * (fderiv ℝ c.Φ y).det * ((jacMat c.Φ y).adjugate * J').trace) 0 := by
    have hm := hdetΦ_deriv.mul hdetΦ_deriv
    have hm' := hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sq _)
    refine hm'.congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ g (c.Φ (y + t • ep)))
      (fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)) 0 := by
    have hΦd := ((hΦ3.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hgd := ((hg.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt
    exact hasDerivAt_comp_line (hgd.comp y hΦd)
  have hdet_R : HasDerivAt (fun t : ℝ ↦ (M (y + t • ep)).det)
      (2 * (fderiv ℝ c.Φ y).det * ((jacMat c.Φ y).adjugate * J').trace * g (c.Φ y) +
        ((fderiv ℝ c.Φ y).det) ^ 2 * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)) 0 := by
    simpa [zero_smul, add_zero] using (hsq_deriv.mul hg_deriv).congr_of_eventuallyEq hdet_ev
  have heq_deriv := hdet_L.unique hdet_R
  simp only [zero_smul, add_zero] at heq_deriv
  have hinv_adj : (M y).adjugate = (M y).det • (M y)⁻¹ := adjugate_eq_det_smul_inv hM_det_pos.ne'
  rw [hinv_adj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at heq_deriv
  have hsymM : (M y).IsSymm :=
    chartHessian_isSymm c.Φ (mongeAmpereHessian_isSymm
      ((hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hyΩ)))
  have htr_sum : ((M y)⁻¹ * M').trace =
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1), (M y)⁻¹ q r * M' q r := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hM'_symm : M' r q = M' q r := by
      have hsr : HasDerivAt (fun t : ℝ ↦ M (y + t • ep) r q) (M' q r) 0 := by
        refine (hM_deriv q r).congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with t ht
        have hs := chartHessian_isSymm c.Φ (mongeAmpereHessian_isSymm
          ((hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds (hmaps ht))))
        exact congr_fun (congr_fun hs.eq q) r
      exact (hM_deriv r q).unique hsr
    rw [hM'_symm]
  have htr_eq : ∑ q : Fin (m + 1), ∑ r : Fin (m + 1), (M y)⁻¹ q r * M' q r =
      (g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep) +
        2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace := by
    rw [← htr_sum]
    have hdiv : ((M y)⁻¹ * M').trace =
        (2 * (fderiv ℝ c.Φ y).det * ((jacMat c.Φ y).adjugate * J').trace * g (c.Φ y) +
          ((fderiv ℝ c.Φ y).det) ^ 2 * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)) / (M y).det :=
      eq_div_of_mul_eq hM_det_pos.ne' (by rw [mul_comm]; exact heq_deriv)
    rw [hdiv, hM_det]
    field_simp [hg_y.ne', hdetΦ_ne]
    ring
  have hwp_eq : wp =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (u ∘ c.Φ) z ep - fderiv ℝ (φ ∘ c.Φ) z ep := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    have hdu := ((huΦ.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hdφ := ((hφΦ.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (u ∘ c.Φ - φ ∘ c.Φ) z ep = _
    rw [(hdu.sub hdφ).fderiv]
    rfl
  have hwp_d2 : fderiv ℝ (fderiv ℝ wp) y =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (u ∘ c.Φ) z ep)) y -
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y := by
    rw [hwp_eq.fderiv.fderiv_eq]
    have h1 : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (u ∘ c.Φ) z ep) (halfBall 0 0 c.R) :=
      (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (huΦ.fderiv_of_isOpen (m := 2) hopen (by norm_num))
    have h2 : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep) (halfBall 0 0 c.R) :=
      (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (hφΦ.fderiv_of_isOpen (m := 2) hopen (by norm_num))
    have hf1 : fderiv ℝ (fun z ↦ fderiv ℝ (u ∘ c.Φ) z ep - fderiv ℝ (φ ∘ c.Φ) z ep) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ c.Φ) w ep) z -
          fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ c.Φ) w ep) z := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      have d1 := ((h1.contDiffAt (hopen.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
      have d2 := ((h2.contDiffAt (hopen.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
      exact (d1.sub d2).fderiv
    rw [hf1.fderiv_eq (𝕜 := ℝ)]
    have d1' := (((h1.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    have d2' := (((h2.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    exact (d1'.sub d2').fderiv
  have hsum_wp :
      ∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ wp) y (EuclideanSpace.single q 1)
          (EuclideanSpace.single r 1) =
      (∑ q : Fin (m + 1), ∑ r : Fin (m + 1), (M y)⁻¹ q r * M' q r) -
      (∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
      (∑ q : Fin (m + 1), ∑ r : Fin (m + 1),
        (M y)⁻¹ q r *
          (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
              (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) +
            fderiv ℝ u (c.Φ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
                (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)))) := by
    rw [hwp_d2]
    simp only [sub_apply, M', mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hsum_wp, htr_eq]

/-- Compact-ball `C³` derivative bounds for `c.Φ` on `closedBall 0 r` (`r < c.R`). -/
theorem exists_chart_c3_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {r : ℝ} (hr_lt : r < c.R) :
    ∃ C2Φ C3Φ : ℝ, 0 ≤ C2Φ ∧ 0 ≤ C3Φ ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 c.R :=
    closedBall_subset_ball hr_lt
  have hcd2 : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    (c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)).fderiv_of_isOpen
      (m := 3) isOpen_ball (by norm_num)
  have hcd3 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) (ball 0 c.R) :=
    hcd2.fderiv_of_isOpen (m := 2) isOpen_ball (by norm_num)
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
      (hcd2.continuousOn.mono hsub)
  obtain ⟨C3, hC3⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
      (hcd3.continuousOn.mono hsub)
  exact ⟨max C2 0, max C3 0, le_max_right _ _, le_max_right _ _,
    fun y hy ↦ (hC2 y hy).trans (le_max_left _ _),
    fun y hy ↦ (hC3 y hy).trans (le_max_left _ _)⟩

/-- Explicit uniform RHS bound constant for the differentiated tangential Monge–Ampère PDE
`∑ q r, (M y)⁻¹ q r * ∂_{qr} w_p(y)` on `halfBall 0 0 r` (`r < c.R`). Note that it depends ONLY on
`(m, lam_H, c.L, c.L', c.c₀, c_g, K_g, M1, M2, C2Φ, C3Φ, Mφ3)` and is completely independent of
`D³u`. -/
@[expose] def tangentialPdeRhsBound (m : ℕ) (lam_H L L' c₀ c_g K_g M1 M2 C2Φ C3Φ Mφ3 : ℝ) : ℝ :=
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let B_inv : ℝ := L' ^ 2 / lam_H
  c_g⁻¹ * K_g * L +
    2 * c₀⁻¹ * (n ^ 2 * ((Nat.factorial (m + 1) : ℝ) * L ^ (m + 1)) * C2Φ) +
    n ^ 2 * B_inv * Mφ3 +
    n ^ 2 * B_inv * (M2 * L * C2Φ + M1 * C3Φ)

/-- **Uniform RHS bound for the tangential Monge–Ampère PDE** (zero `D³u` dependence):
at every `y ∈ halfBall 0 0 r` (`r < c.R`), `|∑ q r, (M y)⁻¹ q r * ∂_{qr} w_p(y)|` is bounded by
`tangentialPdeRhsBound m lam_H c.L c.L' c.c₀ c_g K_g M1 M2 C2Φ C3Φ Mφ3`. -/
theorem tangential_mongeAmpere_pde_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hφ : ContDiffOn ℝ 3 φ Ω) (hg : ContDiffOn ℝ 1 g Ω)
    {lam_H Lam_H c_g K_g M1 M2 C2Φ C3Φ Mφ3 r : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) (hcg : 0 < c_g) (hr_lt : r < c.R)
    (hKg : 0 ≤ K_g) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hg_grad : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hu1 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M1)
    (hu2 : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M2)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hφ3 : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
      ∀ p q s : Fin (m + 1),
        |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z (EuclideanSpace.single p 1))) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| ≤ Mφ3)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let M : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      chartHessian (mongeAmpereHessian u) c.Φ
    let wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ u (c.Φ w) - φ (c.Φ w)) z ep
    |∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
      (M y)⁻¹ q s * fderiv ℝ (fderiv ℝ wp) y (EuclideanSpace.single q 1)
        (EuclideanSpace.single s 1)| ≤
      tangentialPdeRhsBound m lam_H c.L c.L' c.c₀ c_g K_g M1 M2 C2Φ C3Φ Mφ3 := by
  intro ep M wp
  have hy_R : y ∈ halfBall 0 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1, (mem_halfBall.1 hy).2⟩
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy_R).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hyΩ : c.Φ y ∈ Ω := hmaps hy_R
  have hg_pos : ∀ x ∈ Ω, 0 < g x := fun x hx ↦ lt_of_lt_of_le hcg (hg_low x hx)
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL_nn : 0 ≤ c.L := by linarith
  have hBinv_nn : 0 ≤ c.L' ^ 2 / lam_H := by positivity
  -- Uniform ellipticity of `M` and `M⁻¹` on `halfBall 0 0 c.R`
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R) M
      (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic (by norm_num) c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps))
  have hM_symm : ∀ w ∈ halfBall 0 0 c.R, (M w).IsSymm := fun w hw ↦
    chartHessian_isSymm c.Φ (mongeAmpereHessian_isSymm
      ((hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds (hmaps hw))))
  have hMinv_ell := uniformlyEllipticOn_inv_of_symm hM_ell hM_symm
  have hMinv_bnd : ∀ q s : Fin (m + 1), |(M y)⁻¹ q s| ≤ c.L' ^ 2 / lam_H := fun q s ↦ by
    have hup := (uniformlyEllipticOn_iff.1 hMinv_ell).2.2 hy_R |>.2
      (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single s (1 : ℝ))
    have hq : ‖(EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hs : ‖(EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hdot : (WithLp.ofLp (EuclideanSpace.single q (1 : ℝ))) ⬝ᵥ
        ((M y)⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single s (1 : ℝ))) = (M y)⁻¹ q s := by
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [hdot, hq, hs, mul_one, mul_one, inv_div] at hup
    exact hup
  have hid := tangential_mongeAmpere_pde_identity hΩ_open c hu hφ hg hg_pos hdet hy_R p
  dsimp only at hid
  rw [hid]
  let J' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i j ↦ fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1) i
  have hep_norm : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have hDΦ_le : ‖fderiv ℝ c.Φ y‖ ≤ c.L := c.norm_fderiv_Φ_le y hy_ball
  have hDΦ_ep : ‖fderiv ℝ c.Φ y ep‖ ≤ c.L := by
    calc ‖fderiv ℝ c.Φ y ep‖ ≤ ‖fderiv ℝ c.Φ y‖ * ‖ep‖ := (fderiv ℝ c.Φ y).le_opNorm ep
      _ = ‖fderiv ℝ c.Φ y‖ := by rw [hep_norm, mul_one]
      _ ≤ c.L := hDΦ_le
  -- Bound Term 1
  have ht1 : |(g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)| ≤ c_g⁻¹ * K_g * c.L := by
    rw [abs_mul, abs_inv, abs_of_pos (hg_pos _ hyΩ)]
    have hinv_g : (g (c.Φ y))⁻¹ ≤ c_g⁻¹ := inv_anti₀ hcg (hg_low _ hyΩ)
    have hdg : |fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)| ≤ K_g * c.L := by
      calc |fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)|
          ≤ ‖fderiv ℝ g (c.Φ y)‖ * ‖fderiv ℝ c.Φ y ep‖ :=
            by simpa only [Real.norm_eq_abs] using (fderiv ℝ g (c.Φ y)).le_opNorm _
        _ ≤ K_g * c.L := mul_le_mul (hg_grad _ hyΩ) hDΦ_ep (norm_nonneg _) hKg
    calc (g (c.Φ y))⁻¹ * |fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep)|
        ≤ c_g⁻¹ * (K_g * c.L) := mul_le_mul hinv_g hdg (abs_nonneg _) (inv_nonneg.2 hcg.le)
      _ = c_g⁻¹ * K_g * c.L := by ring
  -- Bound Term 2
  have hJ_bnd : ∀ i j : Fin (m + 1), |jacMat c.Φ y i j| ≤ c.L := fun i j ↦ by
    rw [jacMat_apply]
    have h1 := PiLp.norm_apply_le (fderiv ℝ c.Φ y (EuclideanSpace.single j (1 : ℝ))) i
    rw [Real.norm_eq_abs] at h1
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    calc |fderiv ℝ c.Φ y (EuclideanSpace.single j 1) i|
        ≤ ‖fderiv ℝ c.Φ y (EuclideanSpace.single j (1 : ℝ))‖ := h1
      _ ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single j (1 : ℝ) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
      _ ≤ c.L := by rw [hj, mul_one]; exact hDΦ_le
  have hadj_bnd : ∀ i j : Fin (m + 1),
      |(jacMat c.Φ y).adjugate i j| ≤ (Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1) :=
    fun i j ↦ abs_adjugate_le_of_entry_le h1L hJ_bnd i j
  have hJ'_bnd : ∀ i j : Fin (m + 1), |J' i j| ≤ C2Φ := fun i j ↦ by
    dsimp only [J']
    have h1 := PiLp.norm_apply_le (fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1)) i
    rw [Real.norm_eq_abs] at h1
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    calc |fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1) i|
        ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y ep (EuclideanSpace.single j 1)‖ := h1
      _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y ep‖ * 1 := by
          simpa [hj] using (fderiv ℝ (fderiv ℝ c.Φ) y ep).le_opNorm (EuclideanSpace.single j 1)
      _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y ep‖ := mul_one _
      _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ * ‖ep‖ := (fderiv ℝ (fderiv ℝ c.Φ) y).le_opNorm ep
      _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ := by rw [hep_norm, mul_one]
      _ ≤ C2Φ := hΦ2 y hy_cb
  have htr_bnd : |((jacMat c.Φ y).adjugate * J').trace| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) * C2Φ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (jacMat c.Φ y).adjugate i j * J' j i|
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |(jacMat c.Φ y).adjugate i j * J' j i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
            ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) * C2Φ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hadj_bnd i j) (hJ'_bnd j i) (abs_nonneg _) (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) * C2Φ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have ht2 : |2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace| ≤
      2 * c.c₀⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 *
        ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) * C2Φ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_inv]
    have hdet_inv : |(fderiv ℝ c.Φ y).det|⁻¹ ≤ c.c₀⁻¹ :=
      inv_anti₀ c.c₀_pos (c.abs_det_fderiv_Φ_ge y hy_ball)
    have hc0_pos : 0 < c.c₀ := c.c₀_pos
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_inv (by norm_num)) htr_bnd
      (abs_nonneg _) (by positivity)
  -- Bound Term 3
  have ht3 : |∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
      (M y)⁻¹ q s * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * Mφ3 := by
    calc _ ≤ ∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
            |(M y)⁻¹ q s * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
              (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _q : Fin (m + 1), ∑ _s : Fin (m + 1), (c.L' ^ 2 / lam_H) * Mφ3 := by
          refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hMinv_bnd q s) (hφ3 y hy p q s) (abs_nonneg _) hBinv_nn
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * Mφ3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Bound Term 4
  have ht4 : |∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
      (M y)⁻¹ q s *
        (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
            (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)) +
          fderiv ℝ u (c.Φ y)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
              (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)))| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * (M2 * c.L * C2Φ + M1 * C3Φ) := by
    calc _ ≤ ∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
            |(M y)⁻¹ q s *
              (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
                  (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                    (EuclideanSpace.single s 1)) +
                fderiv ℝ u (c.Φ y)
                  (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
                    (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _q : Fin (m + 1), ∑ _s : Fin (m + 1),
            (c.L' ^ 2 / lam_H) * (M2 * c.L * C2Φ + M1 * C3Φ) := by
          refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          have hq : ‖(EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
            simp [PiLp.norm_single]
          have hs : ‖(EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
            simp [PiLp.norm_single]
          have ha : |fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
              (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                (EuclideanSpace.single s 1))| ≤ M2 * c.L * C2Φ := by
            have hd2Φ : ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                (EuclideanSpace.single s 1)‖ ≤ C2Φ := by
              calc ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                    (EuclideanSpace.single s 1)‖
                  ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)‖ * 1 := by
                    simpa [hs] using (fderiv ℝ (fderiv ℝ c.Φ) y _).le_opNorm
                      (EuclideanSpace.single s 1)
                _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)‖ := mul_one _
                _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ * 1 := by
                    simpa [hq] using (fderiv ℝ (fderiv ℝ c.Φ) y).le_opNorm
                      (EuclideanSpace.single q 1)
                _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ := mul_one _
                _ ≤ C2Φ := hΦ2 y hy_cb
            have hd2u : ‖fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)‖ ≤ M2 * c.L := by
              calc ‖fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)‖
                  ≤ ‖fderiv ℝ (fderiv ℝ u) (c.Φ y)‖ * ‖fderiv ℝ c.Φ y ep‖ :=
                    (fderiv ℝ (fderiv ℝ u) (c.Φ y)).le_opNorm _
                _ ≤ M2 * c.L := mul_le_mul (hu2 _ hyΩ) hDΦ_ep (norm_nonneg _) hM2
            calc |fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
                  (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                    (EuclideanSpace.single s 1))|
                ≤ ‖fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)‖ *
                    ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
                      (EuclideanSpace.single s 1)‖ :=
                  by simpa only [Real.norm_eq_abs] using
                    (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)).le_opNorm _
              _ ≤ (M2 * c.L) * C2Φ :=
                  mul_le_mul hd2u hd2Φ (norm_nonneg _) (mul_nonneg hM2 hL_nn)
          have hb : |fderiv ℝ u (c.Φ y)
              (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)
                (EuclideanSpace.single s 1))| ≤ M1 * C3Φ := by
            have hd3Φ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)
                (EuclideanSpace.single s 1)‖ ≤ C3Φ := by
              calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)
                    (EuclideanSpace.single s 1)‖
                  ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)‖ * 1 := by
                    simpa [hs] using (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep _).le_opNorm
                      (EuclideanSpace.single s 1)
                _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)‖ :=
                    mul_one _
                _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep‖ * 1 := by
                    simpa [hq] using (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep).le_opNorm
                      (EuclideanSpace.single q 1)
                _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep‖ := mul_one _
                _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ * 1 := by
                    simpa [hep_norm] using (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y).le_opNorm ep
                _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ := mul_one _
                _ ≤ C3Φ := hΦ3 y hy_cb
            calc |fderiv ℝ u (c.Φ y)
                  (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)
                    (EuclideanSpace.single s 1))|
                ≤ ‖fderiv ℝ u (c.Φ y)‖ *
                    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep (EuclideanSpace.single q 1)
                      (EuclideanSpace.single s 1)‖ :=
                  by simpa only [Real.norm_eq_abs] using (fderiv ℝ u (c.Φ y)).le_opNorm _
              _ ≤ M1 * C3Φ := mul_le_mul (hu1 _ hyΩ) hd3Φ (norm_nonneg _) hM1
          exact mul_le_mul (hMinv_bnd q s) ((abs_add_le _ _).trans (add_le_add ha hb))
            (abs_nonneg _) hBinv_nn
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * (M2 * c.L * C2Φ + M1 * C3Φ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  dsimp only [tangentialPdeRhsBound]
  have h1 := abs_add_le
    ((g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep) +
      2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace -
      ∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
        (M y)⁻¹ q s * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single s 1))
    (∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
      (M y)⁻¹ q s *
        (fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
            (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
              (EuclideanSpace.single s 1)) +
          fderiv ℝ u (c.Φ y)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep
              (EuclideanSpace.single q 1) (EuclideanSpace.single s 1))))
  have h2 := abs_sub
    ((g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep) +
      2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace)
    (∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
      (M y)⁻¹ q s * fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z ep)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single s 1))
  have h3 := abs_add_le
    ((g (c.Φ y))⁻¹ * fderiv ℝ g (c.Φ y) (fderiv ℝ c.Φ y ep))
    (2 * ((fderiv ℝ c.Φ y).det)⁻¹ * ((jacMat c.Φ y).adjugate * J').trace)
  linarith only [h1, h2, h3, ht1, ht2, ht3, ht4]

end ChartMongeAmpere

end TauCeti.PDE

end
