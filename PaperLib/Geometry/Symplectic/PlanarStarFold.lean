module

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing

import PaperLib.Geometry.Symplectic.PlanarSubgraph
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Area-Calibrated Polar Generating Map for Star-Shaped Half-Disc Folding

This module constructs the polar action-angle reparametrization
`Symplectic.exists_starFold_polarGenMap` underlying smooth star-shaped half-disc folding under
standard Lean axioms. Given $R > 0$ and $\varepsilon > 0$, it produces parameters
$0 < \delta < \delta_0$ (with $\delta_0^2 < \varepsilon$) and a $C^\infty$ symplectic embedding
$$G \colon (0, R^2 / 2) \times \mathbb{R} \longrightarrow (0, \infty) \times \mathbb{R}$$
via a Type-2 generating function calibrated by radial area such that:
1. $G(s, \varphi + 2\pi k) = ((G(s, \varphi))_1,\; (G(s, \varphi))_2 + 2\pi k)$ for every
   $k \in \mathbb{Z}$;
2. Writing $(\sigma, \psi) = G(s, \varphi)$, the shifted Cartesian point
   $(\delta_0 + \sqrt{2\sigma}\cos\psi,\; \sqrt{2\sigma}\sin\psi)$ lies in $\{w_1 > 0\}$ with
   squared norm strictly less than $4s + \varepsilon$;
3. Near $s = 0$, $G(s, \varphi) = (s, \varphi)$ on $(0, \delta^2 / 2) \times \mathbb{R}$, making
   the shifted polar map agree with Euclidean translation $(z_1, z_2) \mapsto (\delta_0 + z_1, z_2)$
   near the origin;
4. Equal output radii and $2\pi\mathbb{Z}$-shifted output angles uniquely recover equal input radii
   and the same $2\pi\mathbb{Z}$ angle shift.

## Main declarations

* `Symplectic.exists_starFold_polarGenMap`: existence of the area-calibrated polar symplectic
  generating map on $(0, R^2 / 2) \times \mathbb{R}$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace Symplectic

/-! ### 1. Smooth Star-Shaped Profile and Sector Area Calibration -/

section StarShapedProfile

private lemma contDiff_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f := rfl
  rw [heq]
  refine (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp ?_
  exact contDiff_infty.mpr fun _ ↦
    contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.fderiv_right (by simp)

private lemma contDiffOn_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (deriv f) U := by
  have heq : deriv f = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn fun _ hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

private noncomputable def softPos (ν t : ℝ) : ℝ :=
  (t + √(t ^ 2 + ν ^ 2)) / 2

private lemma contDiff_softPos {ν : ℝ} (hν : 0 < ν) : ContDiff ℝ ∞ (softPos ν) := by
  unfold softPos
  have hpos : ∀ t : ℝ, t ^ 2 + ν ^ 2 ≠ 0 := fun t ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hν)).ne'
  refine (contDiff_id.add ?_).div_const 2
  rw [contDiff_infty]; intro _
  exact contDiff_iff_contDiffAt.mpr fun t ↦
    ((contDiffAt_id.pow 2).add contDiffAt_const).sqrt (hpos t)

private lemma softPos_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < softPos ν t := by
  unfold softPos
  have hlt : |t| < √(t ^ 2 + ν ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_of_pos_right _ (sq_pos_of_pos hν))
  linarith [neg_abs_le t]

private lemma lt_softPos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : t < softPos ν t := by
  unfold softPos
  have hlt : |t| < √(t ^ 2 + ν ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_of_pos_right _ (sq_pos_of_pos hν))
  linarith [le_abs_self t]

private lemma softPos_le_of_neg {ν t : ℝ} (hν : 0 < ν) (ht : t < 0) :
    softPos ν t ≤ ν ^ 2 / (4 * (-t)) := by
  unfold softPos
  have hrt_ge : -t ≤ √(t ^ 2 + ν ^ 2) := by
    have habs : |t| ≤ √(t ^ 2 + ν ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ν))
    rwa [abs_of_neg ht] at habs
  have hprod : (t + √(t ^ 2 + ν ^ 2)) * (√(t ^ 2 + ν ^ 2) - t) = ν ^ 2 := by
    have hsq : √(t ^ 2 + ν ^ 2) ^ 2 = t ^ 2 + ν ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have heq : (t + √(t ^ 2 + ν ^ 2)) / 2 = ν ^ 2 / (2 * (√(t ^ 2 + ν ^ 2) - t)) := by
    rw [div_eq_div_iff (by norm_num) (by linarith)]; linarith
  rw [heq]
  exact div_le_div_of_nonneg_left (sq_nonneg ν) (by linarith) (by linarith)

private lemma softPos_lt_three_halves {ν t : ℝ} (hν0 : 0 < ν) (hν : ν ≤ 1 / 2) (ht : |t| ≤ 1) :
    softPos ν t < 3 / 2 := by
  unfold softPos
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith
  have hν_sq : ν ^ 2 ≤ 1 / 4 := by nlinarith
  have hsum_lt : t ^ 2 + ν ^ 2 < (3 / 2 : ℝ) ^ 2 := by linarith
  have hrt_lt : √(t ^ 2 + ν ^ 2) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr hsum_lt
  linarith

private noncomputable def starCutoff (δ lam : ℝ) : ℝ :=
  Real.smoothTransition ((lam - δ ^ 2) / δ ^ 2)

private lemma contDiff_starCutoff (δ : ℝ) : ContDiff ℝ ∞ (starCutoff δ) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition :=
    contDiff_infty.mpr fun _ ↦ Real.smoothTransition.contDiff
  exact hst.comp ((contDiff_id.sub contDiff_const).div_const (δ ^ 2))

private lemma starCutoff_eq_zero {δ lam : ℝ} (hlam : lam ≤ δ ^ 2) :
    starCutoff δ lam = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg δ))

private lemma starCutoff_eq_one {δ lam : ℝ} (hδ : 0 < δ) (hlam : 2 * δ ^ 2 ≤ lam) :
    starCutoff δ lam = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith))

private lemma starCutoff_bounds (δ lam : ℝ) :
    0 ≤ starCutoff δ lam ∧ starCutoff δ lam ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma deriv_starCutoff_nonneg (δ lam : ℝ) :
    0 ≤ deriv (starCutoff δ) lam := by
  have hmono : Monotone (starCutoff δ) := fun _ _ hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ))
  exact hmono.deriv_nonneg

private lemma deriv_starCutoff_eq_zero_of_gt {δ lam : ℝ} (hδ : 0 < δ) (hlam : 2 * δ ^ 2 < lam) :
    deriv (starCutoff δ) lam = 0 := by
  have hev : starCutoff δ =ᶠ[𝓝 lam] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hlam)
      fun _ hy ↦ starCutoff_eq_one hδ (le_of_lt hy)
  rw [hev.deriv_eq, deriv_const]

private noncomputable def starRhoDen (c₀ δ₀ ν lam ψ : ℝ) : ℝ :=
  (2 * lam + c₀)⁻¹ + (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2

private noncomputable def starRhoSq (c₀ δ₀ ν lam ψ : ℝ) : ℝ :=
  (starRhoDen c₀ δ₀ ν lam ψ)⁻¹

private lemma starRhoDen_pos {c₀ δ₀ ν lam : ℝ} (h : -c₀ / 4 < lam) (hc₀ : 0 < c₀) (ψ : ℝ) :
    0 < starRhoDen c₀ δ₀ ν lam ψ := by
  unfold starRhoDen
  have h1 : 0 < (2 * lam + c₀)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : 0 ≤ (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2 := by positivity
  linarith

private lemma starRhoSq_pos {c₀ δ₀ ν lam : ℝ} (h : -c₀ / 4 < lam) (hc₀ : 0 < c₀) (ψ : ℝ) :
    0 < starRhoSq c₀ δ₀ ν lam ψ :=
  inv_pos.mpr (starRhoDen_pos h hc₀ ψ)

private lemma contDiffOn_starRhoSq {c₀ δ₀ ν : ℝ} (hc₀ : 0 < c₀) (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (Function.uncurry (starRhoSq c₀ δ₀ ν)) (Ioi (-c₀ / 4) ×ˢ univ) := by
  have h2pos : ∀ p ∈ Ioi (-c₀ / 4) ×ˢ (univ : Set ℝ), 2 * p.1 + c₀ ≠ 0 :=
    fun p hp ↦ by have hp1 : -c₀ / 4 < p.1 := hp.1; linarith
  have hc1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (2 * p.1 + c₀)⁻¹) (Ioi (-c₀ / 4) ×ˢ univ) :=
    ((contDiffOn_const.mul contDiffOn_fst).add contDiffOn_const).inv h2pos
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (softPos ν (-Real.cos p.2)) ^ 2 / (δ₀ / 2) ^ 2) :=
    (((contDiff_softPos hν).comp (Real.contDiff_cos.comp contDiff_snd).neg).pow 2).div_const _
  exact (hc1.add hc2.contDiffOn).inv fun p hp ↦ (starRhoDen_pos hp.1 hc₀ p.2).ne'

private lemma starRhoSq_gt_of_nonneg {c₀ δ₀ ν lam : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (h16 : 16 * δ₀ ^ 2 ≤ c₀)
    (hν0 : 0 < ν) (hν : ν ≤ 1 / 2) (hlam : 0 ≤ lam) (ψ : ℝ) :
    δ₀ ^ 2 / 10 < starRhoSq c₀ δ₀ ν lam ψ := by
  have hsp_lt : softPos ν (-Real.cos ψ) < 3 / 2 :=
    softPos_lt_three_halves hν0 hν (by rw [abs_neg]; exact Real.abs_cos_le_one ψ)
  have hsp_pos : 0 < softPos ν (-Real.cos ψ) := softPos_pos hν0 _
  have hsp_sq : (softPos ν (-Real.cos ψ)) ^ 2 < 9 / 4 := by nlinarith
  have hhalf_sq : (δ₀ / 2) ^ 2 = δ₀ ^ 2 / 4 := by ring
  have hterm2 : (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2 < 9 / δ₀ ^ 2 := by
    rw [hhalf_sq, div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hδ₀)]
    have hm := mul_lt_mul_of_pos_right hsp_sq (sq_pos_of_pos hδ₀)
    linarith
  have hterm1 : (2 * lam + c₀)⁻¹ ≤ 1 / (16 * δ₀ ^ 2) := by
    simpa using inv_anti₀ (by positivity) (show 16 * δ₀ ^ 2 ≤ 2 * lam + c₀ by linarith)
  have hden_lt : starRhoDen c₀ δ₀ ν lam ψ < 10 / δ₀ ^ 2 := by
    unfold starRhoDen
    have hsum : 1 / (16 * δ₀ ^ 2) + 9 / δ₀ ^ 2 < 10 / δ₀ ^ 2 := by
      rw [div_add_div _ _ (by positivity) (sq_pos_of_pos hδ₀).ne',
        div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hδ₀)]
      nlinarith [sq_pos_of_pos hδ₀]
    linarith
  have hden_pos : 0 < starRhoDen c₀ δ₀ ν lam ψ :=
    starRhoDen_pos (show -c₀ / 4 < lam by linarith) hc₀ ψ
  calc δ₀ ^ 2 / 10 = (10 / δ₀ ^ 2)⁻¹ := (inv_div _ _).symm
    _ < (starRhoDen c₀ δ₀ ν lam ψ)⁻¹ := inv_strictAnti₀ hden_pos hden_lt

private lemma starRhoSq_le_linear {c₀ δ₀ ν lam : ℝ} (hc₀ : 0 < c₀) (hlam : 0 ≤ lam) (ψ : ℝ) :
    starRhoSq c₀ δ₀ ν lam ψ ≤ 2 * lam + c₀ := by
  unfold starRhoSq starRhoDen
  have hpos1 : 0 < 2 * lam + c₀ := by positivity
  have hnonneg2 : 0 ≤ (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2 := by positivity
  rw [inv_le_comm₀ (by positivity) hpos1]
  linarith

private lemma starRhoSq_cos_bound {c₀ δ₀ ν lam ψ : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (hν : 0 < ν) (hlam : 0 ≤ lam) (hcos : Real.cos ψ < 0) :
    √(starRhoSq c₀ δ₀ ν lam ψ) * (-Real.cos ψ) < δ₀ / 2 := by
  have hsp_gt : -Real.cos ψ < softPos ν (-Real.cos ψ) := lt_softPos hν _
  have hncos_pos : 0 < -Real.cos ψ := neg_pos.mpr hcos
  have hden_gt : (-Real.cos ψ) ^ 2 / (δ₀ / 2) ^ 2 < starRhoDen c₀ δ₀ ν lam ψ := by
    unfold starRhoDen
    have h1 : 0 < (2 * lam + c₀)⁻¹ := by positivity
    have h2 : (-Real.cos ψ) ^ 2 / (δ₀ / 2) ^ 2 <
        (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2 :=
      div_lt_div_of_pos_right (by nlinarith) (by positivity)
    linarith
  have hdom : -c₀ / 4 < lam := by linarith
  have hden_pos : 0 < starRhoDen c₀ δ₀ ν lam ψ := starRhoDen_pos hdom hc₀ ψ
  have hsq_lt : starRhoSq c₀ δ₀ ν lam ψ * (-Real.cos ψ) ^ 2 < (δ₀ / 2) ^ 2 := by
    unfold starRhoSq
    rw [inv_mul_lt_iff₀ hden_pos]
    have hmul := (div_lt_iff₀ (show 0 < (δ₀ / 2) ^ 2 by positivity)).mp hden_gt
    linarith
  have hprod_sq : (√(starRhoSq c₀ δ₀ ν lam ψ) * (-Real.cos ψ)) ^ 2 < (δ₀ / 2) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (starRhoSq_pos hdom hc₀ ψ).le]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hprod_sq

private noncomputable def starSq (c₀ δ₀ δ ν lam ψ : ℝ) : ℝ :=
  (1 - starCutoff δ lam) * lam + starCutoff δ lam * starRhoSq c₀ δ₀ ν lam ψ

private noncomputable def starSqDeriv (c₀ δ₀ δ ν lam ψ : ℝ) : ℝ :=
  (1 - starCutoff δ lam) +
    starCutoff δ lam * (2 / (2 * lam + c₀) ^ 2 * (starRhoSq c₀ δ₀ ν lam ψ) ^ 2) +
    deriv (starCutoff δ) lam * (starRhoSq c₀ δ₀ ν lam ψ - lam)

private lemma contDiffOn_starSq {c₀ δ₀ δ ν : ℝ} (hc₀ : 0 < c₀) (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (Function.uncurry (starSq c₀ δ₀ δ ν)) (Ioi (-c₀ / 4) ×ˢ univ) := by
  have hcχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ starCutoff δ p.1) :=
    (contDiff_starCutoff δ).comp contDiff_fst
  exact (((contDiffOn_const.sub hcχ.contDiffOn).mul contDiffOn_fst).add
    (hcχ.contDiffOn.mul (contDiffOn_starRhoSq hc₀ hν)))

private lemma periodic_starSq (c₀ δ₀ δ ν lam : ℝ) :
    Function.Periodic (starSq c₀ δ₀ δ ν lam) (2 * Real.pi) := fun ψ ↦ by
  simp [starSq, starRhoSq, starRhoDen, Real.cos_add_two_pi]

private lemma starSq_eq_of_le {c₀ δ₀ δ ν lam : ℝ} (hlam : lam ≤ δ ^ 2) (ψ : ℝ) :
    starSq c₀ δ₀ δ ν lam ψ = lam := by
  simp [starSq, starCutoff_eq_zero hlam]

private lemma starSq_pos {c₀ δ₀ δ ν lam : ℝ} (hc₀ : 0 < c₀) (hlam : 0 < lam) (ψ : ℝ) :
    0 < starSq c₀ δ₀ δ ν lam ψ := by
  obtain ⟨_, hχ1⟩ := starCutoff_bounds δ lam
  have hr_pos : 0 < starRhoSq c₀ δ₀ ν lam ψ :=
    starRhoSq_pos (show -c₀ / 4 < lam by linarith) hc₀ ψ
  unfold starSq
  rcases eq_or_lt_of_le hχ1 with h1 | hlt1
  · rw [h1]; ring_nf; exact hr_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hlam) (by positivity)

private lemma hasDerivAt_starSq {c₀ δ₀ δ ν lam : ℝ} (hc₀ : 0 < c₀) (hlam : -c₀ / 4 < lam)
    (ψ : ℝ) :
    HasDerivAt (fun l ↦ starSq c₀ δ₀ δ ν l ψ) (starSqDeriv c₀ δ₀ δ ν lam ψ) lam := by
  have hd_χ : HasDerivAt (starCutoff δ) (deriv (starCutoff δ) lam) lam :=
    ((contDiff_starCutoff δ).differentiable (by simp) lam).hasDerivAt
  have hd_2l : HasDerivAt (fun l ↦ 2 * l + c₀) 2 lam := by
    simpa using ((hasDerivAt_id' lam).const_mul 2).add_const c₀
  have h2l_ne : 2 * lam + c₀ ≠ 0 := by linarith
  have hd_den : HasDerivAt (fun l ↦ starRhoDen c₀ δ₀ ν l ψ)
      (-(2 / (2 * lam + c₀) ^ 2)) lam :=
    ((hd_2l.inv h2l_ne).add_const ((softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2)).congr_deriv
      (by ring)
  have hden_ne : starRhoDen c₀ δ₀ ν lam ψ ≠ 0 := (starRhoDen_pos hlam hc₀ ψ).ne'
  have hd_rho : HasDerivAt (fun l ↦ starRhoSq c₀ δ₀ ν l ψ)
      (2 / (2 * lam + c₀) ^ 2 * (starRhoSq c₀ δ₀ ν lam ψ) ^ 2) lam := by
    refine (hd_den.inv hden_ne).congr_deriv ?_
    unfold starRhoSq; field_simp [hden_ne, h2l_ne]
  have hd1 := ((hasDerivAt_const lam (1 : ℝ)).sub hd_χ).mul (hasDerivAt_id' lam)
  have hd2 := hd_χ.mul hd_rho
  exact (hd1.add hd2).congr_deriv (by unfold starSqDeriv; simp only [Pi.sub_apply]; ring)

private lemma contDiffOn_starSqDeriv {c₀ δ₀ δ ν : ℝ} (hc₀ : 0 < c₀) (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (Function.uncurry (starSqDeriv c₀ δ₀ δ ν)) (Ioi (-c₀ / 4) ×ˢ univ) := by
  have hcχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ starCutoff δ p.1) :=
    (contDiff_starCutoff δ).comp contDiff_fst
  have hcdχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (starCutoff δ) p.1) :=
    (contDiff_deriv_of_contDiff (contDiff_starCutoff δ)).comp contDiff_fst
  have h2ne : ∀ p ∈ Ioi (-c₀ / 4) ×ˢ (univ : Set ℝ), (2 * p.1 + c₀) ^ 2 ≠ 0 := fun p hp ↦ by
    have h : -c₀ / 4 < p.1 := hp.1
    exact (sq_pos_of_pos (by linarith)).ne'
  have hc_2l : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 2 / (2 * p.1 + c₀) ^ 2)
      (Ioi (-c₀ / 4) ×ˢ univ) :=
    contDiffOn_const.div (((contDiffOn_const.mul contDiffOn_fst).add contDiffOn_const).pow 2) h2ne
  have hrho := contDiffOn_starRhoSq (δ₀ := δ₀) hc₀ hν
  exact ((contDiffOn_const.sub hcχ.contDiffOn).add
    (hcχ.contDiffOn.mul (hc_2l.mul (hrho.pow 2)))).add
    (hcdχ.contDiffOn.mul (hrho.sub contDiffOn_fst))

private lemma periodic_starSqDeriv (c₀ δ₀ δ ν lam : ℝ) :
    Function.Periodic (starSqDeriv c₀ δ₀ δ ν lam) (2 * Real.pi) := fun ψ ↦ by
  simp [starSqDeriv, starRhoSq, starRhoDen, Real.cos_add_two_pi]

private lemma exists_starSqDeriv_lb {c₀ δ₀ δ ν lam : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (h16 : 16 * δ₀ ^ 2 ≤ c₀)
    (hδ_pos : 0 < δ) (h2δ : 2 * δ ^ 2 ≤ δ₀ ^ 2 / 10)
    (hν0 : 0 < ν) (hν : ν ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ m₀ > 0, ∀ ψ, m₀ ≤ starSqDeriv c₀ δ₀ δ ν lam ψ := by
  obtain ⟨hχ0, hχ1⟩ := starCutoff_bounds δ lam
  have hhalf_sq : (δ₀ / 2) ^ 2 = δ₀ ^ 2 / 4 := by ring
  have hrho_lb : ∀ ψ, ((2 * lam + c₀)⁻¹ + 9 / δ₀ ^ 2)⁻¹ ≤ starRhoSq c₀ δ₀ ν lam ψ := fun ψ ↦ by
    have hsp_lt : softPos ν (-Real.cos ψ) < 3 / 2 :=
      softPos_lt_three_halves hν0 hν (by rw [abs_neg]; exact Real.abs_cos_le_one ψ)
    have hsp_pos : 0 < softPos ν (-Real.cos ψ) := softPos_pos hν0 _
    have hsp_sq : (softPos ν (-Real.cos ψ)) ^ 2 ≤ 9 / 4 := by nlinarith
    have hterm2 : (softPos ν (-Real.cos ψ)) ^ 2 / (δ₀ / 2) ^ 2 ≤ 9 / δ₀ ^ 2 := by
      rw [hhalf_sq, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hδ₀)]
      have hm := mul_le_mul_of_nonneg_right hsp_sq (sq_nonneg δ₀)
      linarith
    unfold starRhoSq starRhoDen
    exact inv_anti₀ (starRhoDen_pos (show -c₀ / 4 < lam by linarith) hc₀ ψ) (by linarith)
  let r_min : ℝ := ((2 * lam + c₀)⁻¹ + 9 / δ₀ ^ 2)⁻¹
  have hr_min_pos : 0 < r_min := inv_pos.mpr (by positivity)
  let c_min : ℝ := 2 / (2 * lam + c₀) ^ 2 * r_min ^ 2
  have hc_min_pos : 0 < c_min := by positivity
  refine ⟨min 1 c_min, lt_min one_pos hc_min_pos, fun ψ ↦ ?_⟩
  have h3_nonneg : 0 ≤ deriv (starCutoff δ) lam * (starRhoSq c₀ δ₀ ν lam ψ - lam) := by
    rcases le_or_gt lam (2 * δ ^ 2) with hle | hgt
    · have hr_gt := starRhoSq_gt_of_nonneg hc₀ hδ₀ h16 hν0 hν hlam.le ψ
      exact mul_nonneg (deriv_starCutoff_nonneg δ lam) (by linarith)
    · rw [deriv_starCutoff_eq_zero_of_gt hδ_pos hgt, zero_mul]
  have hdrho_ge : c_min ≤ 2 / (2 * lam + c₀) ^ 2 * (starRhoSq c₀ δ₀ ν lam ψ) ^ 2 := by
    dsimp [c_min]; gcongr; exact hrho_lb ψ
  have hm1 : min 1 c_min ≤ 1 := min_le_left _ _
  have hm2 : min 1 c_min ≤ c_min := min_le_right _ _
  unfold starSqDeriv
  nlinarith

private noncomputable def starArea (c₀ δ₀ δ ν lam : ℝ) : ℝ :=
  (1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSq c₀ δ₀ δ ν lam ψ

private lemma contDiffOn_starArea {c₀ δ₀ δ ν : ℝ} (hc₀ : 0 < c₀) (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (starArea c₀ δ₀ δ ν) (Ioi (-c₀ / 4)) := by
  refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul ?_
  rw [contDiffOn_infty]; intro m
  have hunc : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry (starSq c₀ δ₀ δ ν))
      (Ioi (-c₀ / 4) ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    ((contDiffOn_starSq (δ₀ := δ₀) (δ := δ) hc₀ hν).of_le (by simp)).mono
      fun _ hp ↦ ⟨hp.1, trivial⟩
  exact hunc.parametric_intervalIntegral isOpen_Ioi

private lemma hasDerivAt_starArea_pos {c₀ δ₀ δ ν lam : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (h16 : 16 * δ₀ ^ 2 ≤ c₀)
    (hδ_pos : 0 < δ) (h2δ : 2 * δ ^ 2 ≤ δ₀ ^ 2 / 10)
    (hν0 : 0 < ν) (hν : ν ≤ 1 / 2) (hlam : 0 < lam) :
    HasDerivAt (starArea c₀ δ₀ δ ν)
        ((1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ) lam ∧
      0 < (1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ := by
  have hlam_dom : lam ∈ Ioi (-c₀ / 4) := by change -c₀ / 4 < lam; linarith
  have hunc1 : ContDiffOn ℝ 1 (Function.uncurry (starSq c₀ δ₀ δ ν))
      (Ioi (-c₀ / 4) ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    ((contDiffOn_starSq (δ₀ := δ₀) (δ := δ) hc₀ hν0).of_le (by simp)).mono
      fun _ hp ↦ ⟨hp.1, trivial⟩
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioi.mem_nhds hlam_dom) hunc1
  have hcont_d : Continuous (starSqDeriv c₀ δ₀ δ ν lam) :=
    (contDiffOn_starSqDeriv (δ₀ := δ₀) (δ := δ) hc₀ hν0).continuousOn.comp_continuous
      (Continuous.prodMk_right lam) fun _ ↦ ⟨hlam_dom, trivial⟩
  have hcongr_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun l ↦ starSq c₀ δ₀ δ ν l ψ) lam) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ) := by
    have hL : ∀ y : ℝ, (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry y =
        ContinuousLinearMap.toSpanSingleton ℝ y := fun y ↦ by simp
    have hrew : ∀ ψ, fderiv ℝ (fun l ↦ starSq c₀ δ₀ δ ν l ψ) lam =
        (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry
          (starSqDeriv c₀ δ₀ δ ν lam ψ) := fun ψ ↦
      (hasDerivAt_starSq hc₀ hlam_dom ψ).hasFDerivAt.fderiv.trans (hL _).symm
    simp_rw [hrew]
    exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry.intervalIntegral_comp_comm
      _).trans (hL _)
  rw [hcongr_int] at hfderiv
  have hd_int : HasDerivAt
      (fun l ↦ ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSq c₀ δ₀ δ ν l ψ)
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ) lam :=
    hfderiv.hasDerivAt.congr_deriv (by simp)
  have hd : HasDerivAt (starArea c₀ δ₀ δ ν)
      ((1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ) lam :=
    hd_int.const_mul (1 / 2)
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := exists_starSqDeriv_lb hc₀ hδ₀ h16 hδ_pos h2δ hν0 hν hlam
  have hint_ge : (∫ _ in (0 : ℝ)..(2 * Real.pi), m₀ ∂volume) ≤
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν lam ψ :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (hcont_d.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ ↦ hm₀_le ψ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
  have h2pi_m₀ : 0 < 2 * Real.pi * m₀ := by positivity
  exact ⟨hd, by linarith⟩

private lemma starArea_eq_of_le {c₀ δ₀ δ ν lam : ℝ} (hlam : lam ≤ δ ^ 2) :
    starArea c₀ δ₀ δ ν lam = Real.pi * lam := by
  unfold starArea
  have hcongr : ∫ ψ in (0 : ℝ)..(2 * Real.pi), starSq c₀ δ₀ δ ν lam ψ =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), lam :=
    intervalIntegral.integral_congr fun ψ _ ↦ starSq_eq_of_le hlam ψ
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma pi_mul_lt_starArea {R c₀ δ₀ δ η K₀ ν lam : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (hδ : 0 < δ)
    (hη_pos : 0 < η) (hη_pi4 : η ≤ Real.pi / 4) (hη_bound : η ≤ c₀ / (8 * (R ^ 2 + c₀ + 1)))
    (hK₀_eq : K₀ = (c₀ / 2) / (2 * R ^ 2 + c₀) ^ 2)
    (hν_pos : 0 < ν) (hν_sq : ν ^ 2 ≤ 2 * Real.sin η * (δ₀ / 2) * √K₀)
    (hlam_ge : 2 * δ ^ 2 ≤ lam) (hlam_le : lam ≤ R ^ 2) :
    Real.pi * lam < starArea c₀ δ₀ δ ν lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hlam_dom : -c₀ / 4 < lam := by linarith
  have hK₀_pos : 0 < K₀ := by rw [hK₀_eq]; exact div_pos (half_pos hc₀) (by positivity)
  have hsin_η_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith [Real.pi_pos])
  have hχ_lam : starCutoff δ lam = 1 := starCutoff_eq_one hδ hlam_ge
  have hstar_lam : ∀ u, starSq c₀ δ₀ δ ν lam u = starRhoSq c₀ δ₀ ν lam u := fun u ↦ by
    simp [starSq, hχ_lam]
  have hper_lam : Function.Periodic (starSq c₀ δ₀ δ ν lam) (2 * Real.pi) :=
    periodic_starSq c₀ δ₀ δ ν lam
  have hcont_lam : Continuous (starSq c₀ δ₀ δ ν lam) :=
    (contDiffOn_starSq (δ₀ := δ₀) (δ := δ) hc₀ hν_pos).continuousOn.comp_continuous
      (Continuous.prodMk_right lam) fun _ ↦ ⟨hlam_dom, trivial⟩
  have hshift : ∫ u in (0 : ℝ)..(2 * Real.pi), starSq c₀ δ₀ δ ν lam u =
      ∫ u in (-Real.pi)..Real.pi, starSq c₀ δ₀ δ ν lam u := by
    have h := hper_lam.intervalIntegral_add_eq (-Real.pi) 0
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [hpi, h0] at h
    exact h.symm
  let a₁ : ℝ := -(Real.pi / 2) + η
  let b₁ : ℝ := Real.pi / 2 - η
  have ha₁_gt : -Real.pi ≤ a₁ := by dsimp [a₁]; linarith [Real.pi_pos]
  have hab₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁_lt : b₁ ≤ Real.pi := by dsimp [b₁]; linarith [Real.pi_pos]
  have hsub_int : ∫ u in a₁..b₁, starSq c₀ δ₀ δ ν lam u ≤
      ∫ u in (-Real.pi)..Real.pi, starSq c₀ δ₀ δ ν lam u := by
    have hnonneg : ∀ u, 0 ≤ starSq c₀ δ₀ δ ν lam u := fun u ↦ (starSq_pos hc₀ hlam_pos u).le
    have hi_all : ∀ u v, IntervalIntegrable (starSq c₀ δ₀ δ ν lam) volume u v :=
      fun u v ↦ hcont_lam.intervalIntegrable u v
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_all (-Real.pi) a₁) (hi_all a₁ Real.pi)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_all a₁ b₁) (hi_all b₁ Real.pi)).symm
    have hn1 : 0 ≤ ∫ u in (-Real.pi)..a₁, starSq c₀ δ₀ δ ν lam u :=
      intervalIntegral.integral_nonneg ha₁_gt fun u _ ↦ hnonneg u
    have hn2 : 0 ≤ ∫ u in b₁..Real.pi, starSq c₀ δ₀ δ ν lam u :=
      intervalIntegral.integral_nonneg hb₁_lt fun u _ ↦ hnonneg u
    linarith
  have hsector_lb : ∀ u ∈ Icc a₁ b₁, 2 * lam + c₀ / 2 ≤ starSq c₀ δ₀ δ ν lam u := by
    intro u hu
    rw [hstar_lam]
    have hcos_ge : Real.sin η ≤ Real.cos u := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs u]
      have habs_u : |u| ≤ Real.pi / 2 - η :=
        abs_le.mpr ⟨by dsimp [a₁] at hu; linarith [hu.1], hu.2⟩
      exact Real.antitoneOn_cos ⟨abs_nonneg u, by linarith⟩ ⟨by linarith, by linarith⟩ habs_u
    have ht_neg : -Real.cos u < 0 := by linarith
    have hsp_le : softPos ν (-Real.cos u) ≤ (δ₀ / 2) * √K₀ := by
      have h1 := softPos_le_of_neg hν_pos ht_neg
      rw [neg_neg] at h1
      have h3 : ν ^ 2 / (4 * Real.cos u) ≤ ν ^ 2 / (4 * Real.sin η) :=
        div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (by linarith)
      have h4 : ν ^ 2 / (4 * Real.sin η) ≤
          (2 * Real.sin η * (δ₀ / 2) * √K₀) / (4 * Real.sin η) :=
        div_le_div_of_nonneg_right hν_sq (by positivity)
      have h5 : (2 * Real.sin η * (δ₀ / 2) * √K₀) / (4 * Real.sin η) =
          (δ₀ / 2) * √K₀ / 2 := by field_simp [hsin_η_pos.ne']; ring
      have hpos_rhs : 0 < (δ₀ / 2) * √K₀ := by positivity
      linarith
    have hterm2_le : (softPos ν (-Real.cos u)) ^ 2 / (δ₀ / 2) ^ 2 ≤ K₀ := by
      rw [div_le_iff₀ (by positivity)]
      have hsqK : ((δ₀ / 2) * √K₀) ^ 2 = K₀ * (δ₀ / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK₀_pos.le, mul_comm]
      nlinarith [softPos_pos hν_pos (-Real.cos u)]
    have hK₀_le : K₀ ≤ (2 * lam + c₀ / 2)⁻¹ - (2 * lam + c₀)⁻¹ := by
      rw [hK₀_eq, inv_sub_inv (by positivity) (by positivity)]
      have hsub_eq : 2 * lam + c₀ - (2 * lam + c₀ / 2) = c₀ / 2 := by ring
      rw [hsub_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hden_le : starRhoDen c₀ δ₀ ν lam u ≤ (2 * lam + c₀ / 2)⁻¹ := by
      unfold starRhoDen; linarith
    unfold starRhoSq
    exact (le_inv_comm₀ (show 0 < 2 * lam + c₀ / 2 by positivity)
      (starRhoDen_pos hlam_dom hc₀ u)).mpr hden_le
  have hint_sector : (b₁ - a₁) * (2 * lam + c₀ / 2) ≤
      ∫ u in a₁..b₁, starSq c₀ δ₀ δ ν lam u := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab₁ intervalIntegrable_const
      (hcont_lam.intervalIntegrable a₁ b₁) fun u hu ↦ hsector_lb u hu
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h
  have hlen : b₁ - a₁ = Real.pi - 2 * η := by dsimp [a₁, b₁]; ring
  have hprod_gt : 2 * Real.pi * lam < (Real.pi - 2 * η) * (2 * lam + c₀ / 2) := by
    have h4η : 4 * η * lam < c₀ / 2 := by
      calc 4 * η * lam
        _ ≤ 4 * (c₀ / (8 * (R ^ 2 + c₀ + 1))) * R ^ 2 := by nlinarith
        _ < 4 * (c₀ / (8 * (R ^ 2 + c₀ + 1))) * (R ^ 2 + c₀ + 1) := by
            have hp4 : 0 < 4 * (c₀ / (8 * (R ^ 2 + c₀ + 1))) := by positivity
            nlinarith
        _ = c₀ / 2 := by
            have hne : R ^ 2 + c₀ + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
    have hpi2_gt : (1 : ℝ) < Real.pi - 2 * η := by linarith [Real.pi_gt_three]
    nlinarith
  unfold starArea
  rw [hshift]; rw [hlen] at hint_sector; linarith

end StarShapedProfile

/-! ### 2. Opaque Area Inverse and Polar Symplectic Generating Map -/

section PolarGeneratingMap

private noncomputable def oneDimScaleCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.toSpanSingleton ℝ c)
    (ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
    (fun t ↦ by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hc])
    (fun t ↦ by simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; field_simp [hc])

private noncomputable def twoDimLowerCLE (b c : ℝ) (hc : c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(b / c)) • ContinuousLinearMap.fst ℝ ℝ ℝ + c⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun p ↦ by
      ext
      · simp
      · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [hc]; ring)
    (fun p ↦ by
      ext
      · simp
      · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [hc]; ring)

private lemma exists_starArea_inv {R c₀ δ₀ δ ν : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (h16 : 16 * δ₀ ^ 2 ≤ c₀)
    (hδ_pos : 0 < δ) (h2δ_10 : 2 * δ ^ 2 ≤ δ₀ ^ 2 / 10) (h2δ_R2 : 2 * δ ^ 2 < R ^ 2)
    (hν_pos : 0 < ν) (hν_half : ν ≤ 1 / 2)
    (harea_R2 : Real.pi * R ^ 2 < starArea c₀ δ₀ δ ν (R ^ 2)) :
    ∃ lam : ℝ → ℝ,
      ContDiffOn ℝ ∞ lam (Ioo 0 (Real.pi * R ^ 2)) ∧
      (∀ a ∈ Ioo 0 (Real.pi * R ^ 2),
        lam a ∈ Ioo 0 (R ^ 2) ∧ starArea c₀ δ₀ δ ν (lam a) = a) ∧
      (∀ a ∈ Ioo 0 (Real.pi * δ ^ 2), lam a = a / Real.pi) ∧
      (∀ a ∈ Ioo 0 (Real.pi * R ^ 2),
        HasDerivAt lam ((1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          starSqDeriv c₀ δ₀ δ ν (lam a) ψ)⁻¹ a) := by
  have hmono : StrictMonoOn (starArea c₀ δ₀ δ ν) (Ioo 0 (R ^ 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (R ^ 2))
      ((contDiffOn_starArea hc₀ hν_pos).continuousOn.mono fun l hl ↦ by
        change -c₀ / 4 < l; linarith [hl.1]) fun l hl ↦ ?_
    rw [interior_Ioo] at hl
    obtain ⟨hd, hpos⟩ :=
      hasDerivAt_starArea_pos hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl.1
    rwa [hd.deriv]
  have hsub : Ioo 0 (Real.pi * R ^ 2) ⊆ starArea c₀ δ₀ δ ν '' Ioo 0 (R ^ 2) := by
    intro a ha
    have hcont : ContinuousOn (starArea c₀ δ₀ δ ν) (Icc 0 (R ^ 2)) :=
      (contDiffOn_starArea hc₀ hν_pos).continuousOn.mono fun l hl ↦ by
        change -c₀ / 4 < l; linarith [hl.1]
    have h0 : starArea c₀ δ₀ δ ν 0 = 0 := by rw [starArea_eq_of_le (sq_nonneg δ), mul_zero]
    have hconn : IsConnected (starArea c₀ δ₀ δ ν '' Icc 0 (R ^ 2)) :=
      (isConnected_Icc (sq_nonneg R)).image _ hcont
    obtain ⟨l, hl, rfl⟩ := hconn.Icc_subset ⟨0, ⟨le_rfl, sq_nonneg R⟩, h0⟩
      ⟨R ^ 2, ⟨sq_nonneg R, le_rfl⟩, rfl⟩ ⟨ha.1.le, (ha.2.trans harea_R2).le⟩
    refine ⟨l, ⟨lt_of_le_of_ne hl.1 fun h ↦ ?_, lt_of_le_of_ne hl.2 fun h ↦ ?_⟩, rfl⟩
    · rw [← h, h0] at ha; exact lt_irrefl _ ha.1
    · rw [h] at ha; exact lt_asymm ha.2 harea_R2
  let lam : ℝ → ℝ := Function.invFunOn (starArea c₀ δ₀ δ ν) (Ioo 0 (R ^ 2))
  have hleft : ∀ l ∈ Ioo 0 (R ^ 2), lam (starArea c₀ δ₀ δ ν l) = l := fun l hl ↦
    hmono.injOn (Function.invFunOn_mem ⟨l, hl, rfl⟩) hl (Function.invFunOn_eq ⟨l, hl, rfl⟩)
  have hfderiv : ∀ l ∈ Ioo 0 (R ^ 2), ∃ e : ℝ ≃L[ℝ] ℝ,
      HasFDerivAt (starArea c₀ δ₀ δ ν) (e : ℝ →L[ℝ] ℝ) l := fun l hl ↦ by
    obtain ⟨hd, hpos⟩ :=
      hasDerivAt_starArea_pos hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl.1
    exact ⟨oneDimScaleCLE _ hpos.ne', hd.hasFDerivAt⟩
  obtain ⟨_, hsm_img, hinv_fd⟩ :=
    ((contDiffOn_starArea hc₀ hν_pos).mono fun l hl ↦ by
      change -c₀ / 4 < l; linarith [hl.1]).isOpen_image_and_inv isOpen_Ioo hfderiv hleft
  have hspec : ∀ a ∈ Ioo 0 (Real.pi * R ^ 2),
      lam a ∈ Ioo 0 (R ^ 2) ∧ starArea c₀ δ₀ δ ν (lam a) = a := fun a ha ↦
    ⟨Function.invFunOn_mem (hsub ha), Function.invFunOn_eq (hsub ha)⟩
  refine ⟨lam, hsm_img.mono hsub, hspec, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hlt_δ : a / Real.pi < δ ^ 2 := (div_lt_iff₀' Real.pi_pos).mpr ha.2
    have hl_mem : a / Real.pi ∈ Ioo 0 (R ^ 2) :=
      ⟨div_pos ha.1 Real.pi_pos, by linarith [sq_nonneg δ]⟩
    have heq_a : starArea c₀ δ₀ δ ν (a / Real.pi) = a := by
      rw [starArea_eq_of_le hlt_δ.le, mul_div_cancel₀ _ Real.pi_pos.ne']
    conv_lhs => rw [← heq_a]
    exact hleft (a / Real.pi) hl_mem
  · obtain ⟨hl_mem, hahl⟩ := hspec a ha
    obtain ⟨hd_a, hpos_a⟩ :=
      hasDerivAt_starArea_pos hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl_mem.1
    have hfd := hinv_fd (lam a) hl_mem (oneDimScaleCLE _ hpos_a.ne') hd_a.hasFDerivAt
    rw [hahl] at hfd
    simpa [oneDimScaleCLE] using hfd.hasDerivAt

private lemma exists_starGenMap {R c₀ δ₀ δ ν : ℝ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀) (h16 : 16 * δ₀ ^ 2 ≤ c₀)
    (hδ_pos : 0 < δ) (h2δ_10 : 2 * δ ^ 2 ≤ δ₀ ^ 2 / 10) (h2δ_R2 : 2 * δ ^ 2 < R ^ 2)
    (hν_pos : 0 < ν) (hν_half : ν ≤ 1 / 2)
    {lam : ℝ → ℝ} (hlam_sm : ContDiffOn ℝ ∞ lam (Ioo 0 (Real.pi * R ^ 2)))
    (hlam_spec : ∀ a ∈ Ioo 0 (Real.pi * R ^ 2),
      lam a ∈ Ioo 0 (R ^ 2) ∧ starArea c₀ δ₀ δ ν (lam a) = a)
    (hlam_small : ∀ a ∈ Ioo 0 (Real.pi * δ ^ 2), lam a = a / Real.pi)
    (hlam_deriv : ∀ a ∈ Ioo 0 (Real.pi * R ^ 2),
      HasDerivAt lam ((1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        starSqDeriv c₀ δ₀ δ ν (lam a) ψ)⁻¹ a) :
    ∃ (genMap R₁ : ℝ × ℝ → ℝ × ℝ),
      (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
        (Ioo 0 (R ^ 2 / 2) ×ˢ univ) {p : ℝ × ℝ | 0 < p.1} genMap ∧
      (∀ q ∈ Ioo 0 (R ^ 2 / 2) ×ˢ (univ : Set ℝ),
        (R₁ q).1 = q.1 ∧
          genMap q = ((1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * q.1)) (R₁ q).2,
            (R₁ q).2)) ∧
      (∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ φ (k : ℤ),
        R₁ (s, φ + k * (2 * Real.pi)) = (s, (R₁ (s, φ)).2 + k * (2 * Real.pi))) ∧
      (∀ s ∈ Ioo 0 (δ ^ 2 / 2), ∀ φ, R₁ (s, φ) = (s, φ)) ∧
      (∀ q₁ ∈ Ioo 0 (R ^ 2 / 2) ×ˢ (univ : Set ℝ),
        ∀ q₂ ∈ Ioo 0 (R ^ 2 / 2) ×ˢ (univ : Set ℝ), ∀ k : ℤ,
          (R₁ q₁).2 = (R₁ q₂).2 + k * (2 * Real.pi) → q₁.1 = q₂.1 →
            q₁.2 = q₂.2 + k * (2 * Real.pi)) := by
  let M₁ : Set (ℝ × ℝ) := Ioo 0 (R ^ 2 / 2) ×ˢ univ
  have hM₁_open : IsOpen M₁ := isOpen_Ioo.prod isOpen_univ
  have h2pis_mem : ∀ s ∈ Ioo 0 (R ^ 2 / 2), 2 * Real.pi * s ∈ Ioo 0 (Real.pi * R ^ 2) :=
    fun s hs ↦ ⟨mul_pos (mul_pos two_pos Real.pi_pos) hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
  let Sfn : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * p.1)) p.2
  have hSfn_smooth : ContDiffOn ℝ ∞ Sfn M₁ := by
    have hc_lam : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ lam (2 * Real.pi * p.1)) M₁ :=
      hlam_sm.comp ((contDiff_const (c := 2 * Real.pi)).mul contDiff_fst).contDiffOn
        fun p hp ↦ h2pis_mem p.1 hp.1
    have hpair : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (lam (2 * Real.pi * p.1), p.2)) M₁ :=
      hc_lam.prodMk contDiffOn_snd
    have hmap_dom : MapsTo (fun p : ℝ × ℝ ↦ (lam (2 * Real.pi * p.1), p.2)) M₁
        (Ioi (-c₀ / 4) ×ˢ univ) := fun p hp ↦ by
      have hl := (hlam_spec _ (h2pis_mem p.1 hp.1)).1
      exact ⟨by change -c₀ / 4 < _; linarith [hl.1], trivial⟩
    have hcomp := (contDiffOn_starSq (δ₀ := δ₀) (δ := δ) hc₀ hν_pos).comp hpair hmap_dom
    exact (contDiffOn_const (c := (1 / 2 : ℝ))).mul hcomp
  let SderivS : ℝ × ℝ → ℝ := fun p ↦
    Real.pi * deriv lam (2 * Real.pi * p.1) *
      starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * p.1)) p.2
  have hSderivS_smooth : ContDiffOn ℝ ∞ SderivS M₁ := by
    have hc_2pi : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1) :=
      (contDiff_const (c := 2 * Real.pi)).mul contDiff_fst
    have hc_dlam : ContDiffOn ℝ ∞ (deriv lam) (Ioo 0 (Real.pi * R ^ 2)) :=
      contDiffOn_deriv_of_contDiffOn isOpen_Ioo hlam_sm
    have hc_comp1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv lam (2 * Real.pi * p.1)) M₁ :=
      hc_dlam.comp hc_2pi.contDiffOn fun p hp ↦ h2pis_mem p.1 hp.1
    have hc_lam : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ lam (2 * Real.pi * p.1)) M₁ :=
      hlam_sm.comp hc_2pi.contDiffOn fun p hp ↦ h2pis_mem p.1 hp.1
    have hpair : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (lam (2 * Real.pi * p.1), p.2)) M₁ :=
      hc_lam.prodMk contDiffOn_snd
    have hmap_dom : MapsTo (fun p : ℝ × ℝ ↦ (lam (2 * Real.pi * p.1), p.2)) M₁
        (Ioi (-c₀ / 4) ×ˢ univ) := fun p hp ↦ by
      have hl := (hlam_spec _ (h2pis_mem p.1 hp.1)).1
      exact ⟨by change -c₀ / 4 < _; linarith [hl.1], trivial⟩
    have hcomp := (contDiffOn_starSqDeriv (δ₀ := δ₀) (δ := δ) hc₀ hν_pos).comp hpair hmap_dom
    exact ((contDiffOn_const (c := Real.pi)).mul hc_comp1).mul hcomp
  have hhasDeriv_Sfn_s : ∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ ψ,
      HasDerivAt (fun s' ↦ Sfn (s', ψ)) (SderivS (s, ψ)) s := fun s hs ψ ↦ by
    have h2s := h2pis_mem s hs
    have hd_lam := hlam_deriv (2 * Real.pi * s) h2s
    have hl_dom : -c₀ / 4 < lam (2 * Real.pi * s) := by linarith [(hlam_spec _ h2s).1.1]
    have hd_comp : HasDerivAt (fun s' ↦ lam (2 * Real.pi * s'))
        (deriv lam (2 * Real.pi * s) * (2 * Real.pi)) s := by
      rw [hd_lam.deriv]
      exact hd_lam.comp s (by simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi))
    exact ((hasDerivAt_starSq hc₀ hl_dom ψ).comp s hd_comp |>.const_mul
      (1 / 2)).congr_deriv (by dsimp [SderivS]; ring)
  have hSderivS_pos : ∀ p ∈ M₁, 0 < SderivS p := by
    rintro ⟨s, ψ⟩ ⟨hs, _⟩
    have h2s := h2pis_mem s hs
    have hl_pos : 0 < lam (2 * Real.pi * s) := (hlam_spec _ h2s).1.1
    obtain ⟨_, hpos_a⟩ :=
      hasDerivAt_starArea_pos hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl_pos
    have hdl_pos : 0 < deriv lam (2 * Real.pi * s) := by
      rw [(hlam_deriv (2 * Real.pi * s) h2s).deriv]; exact inv_pos.mpr hpos_a
    obtain ⟨m₀, hm₀_pos, hm₀_le⟩ :=
      exists_starSqDeriv_lb hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl_pos
    have hst_pos : 0 < starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) ψ :=
      lt_of_lt_of_le hm₀_pos (hm₀_le ψ)
    dsimp [SderivS]; positivity
  have hSderivS_int_2pi : ∀ s ∈ Ioo 0 (R ^ 2 / 2),
      ∫ u in (0 : ℝ)..(2 * Real.pi), SderivS (s, u) = 2 * Real.pi := fun s hs ↦ by
    have h2s := h2pis_mem s hs
    have hl_pos : 0 < lam (2 * Real.pi * s) := (hlam_spec _ h2s).1.1
    obtain ⟨_, hpos_a⟩ :=
      hasDerivAt_starArea_pos hc₀ hδ₀ h16 hδ_pos h2δ_10 hν_pos hν_half hl_pos
    have hdl := (hlam_deriv (2 * Real.pi * s) h2s).deriv
    have hpull : ∫ u in (0 : ℝ)..(2 * Real.pi), SderivS (s, u) =
        (Real.pi * deriv lam (2 * Real.pi * s)) *
          ∫ u in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) u := by
      simp only [SderivS, intervalIntegral.integral_const_mul]
    rw [hpull, hdl]
    set I := ∫ u in (0 : ℝ)..(2 * Real.pi), starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) u
    have hI_ne : I ≠ 0 := by linarith
    field_simp [hI_ne]
  let W₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, Sfn (p.1, u)
  let φFn : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.2, SderivS (p.1, u)
  have hparam_smooth : ∀ {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G M₁ →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, G (p.1, u)) M₁ := fun {G} hG ↦ by
    have heq : EqOn (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, G (p.1, u))
        (fun p : ℝ × ℝ ↦ p.2 * ∫ t in (0 : ℝ)..1, G (p.1, t * p.2)) M₁ := by
      rintro ⟨s, ψ⟩ ⟨_, _⟩; dsimp
      rcases eq_or_ne ψ 0 with rfl | hψ0
      · simp
      · have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
          (fun u ↦ G (s, u)) hψ0
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hψ0, one_mul]
    refine ContDiffOn.congr (contDiffOn_snd.mul ?_) heq
    rw [contDiffOn_infty]; intro m
    have hunc : ContDiffOn ℝ (m : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ G (q.1.1, q.2 * q.1.2))
        (M₁ ×ˢ [[(0 : ℝ), 1]]) :=
      (hG.of_le (by simp)).comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn
        fun q hq ↦ ⟨hq.1.1, trivial⟩
    exact hunc.parametric_intervalIntegral hM₁_open
  have hW₁_smooth : ContDiffOn ℝ ∞ W₁ M₁ := hparam_smooth hSfn_smooth
  have hφFn_smooth : ContDiffOn ℝ ∞ φFn M₁ := hparam_smooth hSderivS_smooth
  have hgenGradFst_W₁ : ∀ p ∈ M₁, genGradFst W₁ p = φFn p := by
    rintro ⟨s, ψ⟩ hp
    have hin := inner_genGradFst W₁ (s, ψ) 1
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hin; rw [hin]
    have hdW : DifferentiableAt ℝ W₁ (s, ψ) :=
      (hW₁_smooth.contDiffAt (hM₁_open.mem_nhds hp)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun s' : ℝ ↦ (s', ψ)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const ψ s)
    have hdir : HasDerivAt (W₁ ∘ fun s' : ℝ ↦ (s', ψ)) (fderiv ℝ W₁ (s, ψ) (1, 0)) s := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] using (hdW.hasFDerivAt.comp s h1).hasDerivAt
    have hunc1 : ContDiffOn ℝ 1 (Function.uncurry fun s' u ↦ Sfn (s', u))
        (Ioo 0 (R ^ 2 / 2) ×ˢ [[(0 : ℝ), ψ]]) :=
      (hSfn_smooth.of_le (by simp)).mono fun _ hq ↦ ⟨hq.1, trivial⟩
    have hfderiv_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (isOpen_Ioo.mem_nhds hp.1) hunc1
    have hcongr_int : (∫ u in (0 : ℝ)..ψ, fderiv ℝ (fun s' ↦ Sfn (s', u)) s) =
        ContinuousLinearMap.toSpanSingleton ℝ (φFn (s, ψ)) := by
      have hL : ∀ y : ℝ, (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry y =
          ContinuousLinearMap.toSpanSingleton ℝ y := fun y ↦ by simp
      have hrew : ∀ u, fderiv ℝ (fun s' ↦ Sfn (s', u)) s =
          (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry (SderivS (s, u)) := fun u ↦
        (hhasDeriv_Sfn_s s hp.1 u).hasFDerivAt.fderiv.trans (hL _).symm
      simp_rw [hrew]
      exact
        ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry.intervalIntegral_comp_comm
          _).trans (hL _)
    rw [hcongr_int] at hfderiv_int
    have hdir' : HasDerivAt (fun s' : ℝ ↦ W₁ (s', ψ)) (fderiv ℝ W₁ (s, ψ) (1, 0)) s := hdir
    have hd_int : HasDerivAt (fun s' : ℝ ↦ W₁ (s', ψ)) (φFn (s, ψ)) s :=
      hfderiv_int.hasDerivAt.congr_deriv (by simp)
    exact hdir'.unique hd_int
  have hgenGradSnd_W₁ : ∀ p ∈ M₁, genGradSnd W₁ p = Sfn p := by
    rintro ⟨s, ψ⟩ hp
    have hin := inner_genGradSnd W₁ (s, ψ) 1
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hin; rw [hin]
    have hdW : DifferentiableAt ℝ W₁ (s, ψ) :=
      (hW₁_smooth.contDiffAt (hM₁_open.mem_nhds hp)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun ψ' : ℝ ↦ (s, ψ'))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) ψ :=
      (hasFDerivAt_const s ψ).prodMk (hasFDerivAt_id ψ)
    have hdir : HasDerivAt (W₁ ∘ fun ψ' : ℝ ↦ (s, ψ')) (fderiv ℝ W₁ (s, ψ) (0, 1)) ψ := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] using (hdW.hasFDerivAt.comp ψ h1).hasDerivAt
    have hcont_S : Continuous fun u ↦ Sfn (s, u) :=
      hSfn_smooth.continuousOn.comp_continuous (Continuous.prodMk_right s)
        fun _ ↦ ⟨hp.1, trivial⟩
    have hftc : HasDerivAt (W₁ ∘ fun ψ' : ℝ ↦ (s, ψ')) (Sfn (s, ψ)) ψ :=
      intervalIntegral.integral_hasDerivAt_right (hcont_S.intervalIntegrable 0 ψ)
        hcont_S.stronglyMeasurable.stronglyMeasurableAtFilter hcont_S.continuousAt
    exact hdir.unique hftc
  have hφFn_deriv_ψ : ∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ ψ,
      HasDerivAt (fun ψ' ↦ φFn (s, ψ')) (SderivS (s, ψ)) ψ := fun s hs ψ ↦ by
    have hcont_sd : Continuous fun u ↦ SderivS (s, u) :=
      hSderivS_smooth.continuousOn.comp_continuous (Continuous.prodMk_right s)
        fun _ ↦ ⟨hs, trivial⟩
    exact intervalIntegral.integral_hasDerivAt_right (hcont_sd.intervalIntegrable 0 ψ)
      hcont_sd.stronglyMeasurable.stronglyMeasurableAtFilter hcont_sd.continuousAt
  have hφFn_mono_ψ : ∀ s ∈ Ioo 0 (R ^ 2 / 2), StrictMono fun ψ ↦ φFn (s, ψ) := fun s hs ↦
    strictMono_of_deriv_pos fun ψ ↦ by
      rw [(hφFn_deriv_ψ s hs ψ).deriv]; exact hSderivS_pos (s, ψ) ⟨hs, trivial⟩
  have hφFn_shift_int : ∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ ψ (k : ℤ),
      φFn (s, ψ + k * (2 * Real.pi)) = φFn (s, ψ) + k * (2 * Real.pi) := by
    have h2pi : ∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ ψ,
        φFn (s, ψ + 2 * Real.pi) = φFn (s, ψ) + 2 * Real.pi := fun s hs ψ ↦ by
      have hcont_sd : Continuous fun u ↦ SderivS (s, u) :=
        hSderivS_smooth.continuousOn.comp_continuous (Continuous.prodMk_right s)
          fun _ ↦ ⟨hs, trivial⟩
      have hper_sd : Function.Periodic (fun u ↦ SderivS (s, u)) (2 * Real.pi) := fun u ↦ by
        dsimp [SderivS]; rw [periodic_starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) u]
      dsimp [φFn]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_sd.intervalIntegrable 0 ψ) (hcont_sd.intervalIntegrable ψ (ψ + 2 * Real.pi))]
      have hp := hper_sd.intervalIntegral_add_eq ψ 0
      rw [zero_add] at hp; rw [hp, hSderivS_int_2pi s hs]
    intro s hs ψ k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ihm =>
      have heq : ψ + ↑((m : ℤ) + 1) * (2 * Real.pi) =
          (ψ + ↑(m : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, h2pi s hs, ihm]; push_cast; ring
    | pred m ihm =>
      have heq : (ψ + ↑(-(m : ℤ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          ψ + ↑(-(m : ℤ)) * (2 * Real.pi) := by push_cast; ring
      have hstep := h2pi s hs (ψ + ↑(-(m : ℤ) - 1) * (2 * Real.pi))
      rw [heq, ihm] at hstep; push_cast at hstep ⊢; linarith
  have hA_eq : EqOn (genAngleMap W₁) (fun p ↦ (p.1, φFn p)) M₁ := fun p hp ↦ by
    rw [genAngleMap_def, hgenGradFst_W₁ p hp]
  have hB_eq : EqOn (genActionMap W₁) (fun p ↦ (Sfn p, p.2)) M₁ := fun p hp ↦ by
    rw [genActionMap_def, hgenGradSnd_W₁ p hp]
  have hA_inj : InjOn (genAngleMap W₁) M₁ := by
    rintro ⟨s₁, ψ₁⟩ hp₁ ⟨s₂, ψ₂⟩ hp₂ heq
    rw [hA_eq hp₁, hA_eq hp₂] at heq
    have hs : s₁ = s₂ := congr_arg Prod.fst heq; subst hs
    exact Prod.ext rfl ((hφFn_mono_ψ s₁ hp₁.1).injective (congr_arg Prod.snd heq))
  have hA_surj : M₁ ⊆ genAngleMap W₁ '' M₁ := by
    rintro ⟨s, φ⟩ ⟨hs, _⟩
    have hcont_φ : Continuous fun ψ ↦ φFn (s, ψ) :=
      hφFn_smooth.continuousOn.comp_continuous (Continuous.prodMk_right s)
        fun _ ↦ ⟨hs, trivial⟩
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (|φ - φFn (s, 0)| / (2 * Real.pi))
    have h2piN : |φ - φFn (s, 0)| < N * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hN
    have hlow : φFn (s, -(N : ℝ) * (2 * Real.pi)) ≤ φ := by
      have hsh := hφFn_shift_int s hs 0 (-(N : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at hsh
      linarith [(abs_lt.mp h2piN).1]
    have hhigh : φ ≤ φFn (s, (N : ℝ) * (2 * Real.pi)) := by
      have hsh := hφFn_shift_int s hs 0 (N : ℤ)
      simp only [zero_add, Int.cast_natCast] at hsh
      linarith [(abs_lt.mp h2piN).2]
    have h2piN_nn : 0 ≤ (N : ℝ) * (2 * Real.pi) := by positivity
    have hspan : -(N : ℝ) * (2 * Real.pi) ≤ (N : ℝ) * (2 * Real.pi) := by linarith
    have hconn : IsConnected ((fun ψ ↦ φFn (s, ψ)) ''
        Icc (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi))) :=
      (isConnected_Icc hspan).image _ hcont_φ.continuousOn
    obtain ⟨ψ, _, rfl⟩ := hconn.Icc_subset
      ⟨-(N : ℝ) * (2 * Real.pi), ⟨le_rfl, hspan⟩, rfl⟩
      ⟨(N : ℝ) * (2 * Real.pi), ⟨hspan, le_rfl⟩, rfl⟩ ⟨hlow, hhigh⟩
    exact ⟨(s, ψ), ⟨hs, trivial⟩, hA_eq ⟨hs, trivial⟩⟩
  let R₁ : ℝ × ℝ → ℝ × ℝ := Function.invFunOn (genAngleMap W₁) M₁
  have hA_left : ∀ p ∈ M₁, R₁ (genAngleMap W₁ p) = p := fun p hp ↦
    hA_inj (Function.invFunOn_mem ⟨p, hp, rfl⟩) hp (Function.invFunOn_eq ⟨p, hp, rfl⟩)
  have hA_fderiv : ∀ p ∈ M₁, ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (genAngleMap W₁) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := fun p hp ↦ by
    have hdφ : DifferentiableAt ℝ φFn p :=
      (hφFn_smooth.contDiffAt (hM₁_open.mem_nhds hp)).differentiableAt (by simp)
    let b := fderiv ℝ φFn p (1, 0)
    let c := fderiv ℝ φFn p (0, 1)
    have hc_eq : c = SderivS p := by
      have h1 : HasFDerivAt (fun ψ' : ℝ ↦ (p.1, ψ'))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hd_dir : HasDerivAt (φFn ∘ fun ψ' : ℝ ↦ (p.1, ψ')) c p.2 := by
        simpa only [c, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, zero_apply] using (hdφ.hasFDerivAt.comp p.2 h1).hasDerivAt
      have hd_dir' : HasDerivAt (fun ψ' ↦ φFn (p.1, ψ')) c p.2 := hd_dir
      exact hd_dir'.unique (hφFn_deriv_ψ p.1 hp.1 p.2)
    have hc_pos : 0 < c := hc_eq ▸ hSderivS_pos p hp
    refine ⟨twoDimLowerCLE b c hc_pos.ne', ?_⟩
    have hfderiv_φ : fderiv ℝ φFn p =
        b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ ↦ by
        have hsplit : (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        calc fderiv ℝ φFn p (u₁, u₂)
          _ = fderiv ℝ φFn p (u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ))) := by rw [← hsplit]
          _ = u₁ * b + u₂ * c := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          _ = (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₁, u₂) := by
              simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', smul_eq_mul]
              ring
    have hd_pair : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, φFn q))
        (twoDimLowerCLE b c hc_pos.ne' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
      dsimp [twoDimLowerCLE]; rw [← hfderiv_φ]
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hdφ.hasFDerivAt
    exact hd_pair.congr_of_eventuallyEq (hA_eq.eventuallyEq_of_mem (hM₁_open.mem_nhds hp))
  obtain ⟨_, hR₁_smooth_img, _⟩ :=
    ((contDiffOn_fst.prodMk hφFn_smooth).congr hA_eq).isOpen_image_and_inv hM₁_open hA_fderiv
      hA_left
  have hR₁_smooth : ContDiffOn ℝ ∞ R₁ M₁ := hR₁_smooth_img.mono hA_surj
  have hR₁_spec : ∀ q ∈ M₁, R₁ q ∈ M₁ ∧ genAngleMap W₁ (R₁ q) = q := fun q hq ↦
    ⟨Function.invFunOn_mem (hA_surj hq), Function.invFunOn_eq (hA_surj hq)⟩
  have hR₁_fst : ∀ q ∈ M₁, (R₁ q).1 = q.1 := fun q hq ↦ by
    obtain ⟨hmem, heq⟩ := hR₁_spec q hq
    rw [hA_eq hmem] at heq; exact (Prod.ext_iff.mp heq).1
  let genMap : ℝ × ℝ → ℝ × ℝ := genActionMap W₁ ∘ R₁
  have hgenMap_eq : ∀ q ∈ M₁, genMap q = (Sfn (R₁ q), (R₁ q).2) := fun q hq ↦
    hB_eq (hR₁_spec q hq).1
  have hSfn_mono_s : ∀ ψ, StrictMonoOn (fun s ↦ Sfn (s, ψ)) (Ioo 0 (R ^ 2 / 2)) := fun ψ ↦
    strictMonoOn_of_deriv_pos (convex_Ioo 0 (R ^ 2 / 2))
      (hSfn_smooth.continuousOn.comp (Continuous.prodMk_left ψ).continuousOn
        fun s hs ↦ ⟨hs, trivial⟩) fun s hs ↦ by
      rw [interior_Ioo] at hs
      rw [(hhasDeriv_Sfn_s s hs ψ).deriv]; exact hSderivS_pos (s, ψ) ⟨hs, trivial⟩
  have hgenMap_inj : InjOn genMap M₁ := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    rw [hgenMap_eq q₁ hq₁, hgenMap_eq q₂ hq₂] at heq
    have hψ_eq : (R₁ q₁).2 = (R₁ q₂).2 := (Prod.ext_iff.mp heq).2
    have hS_eq : Sfn ((R₁ q₁).1, (R₁ q₁).2) = Sfn ((R₁ q₂).1, (R₁ q₁).2) := by
      rw [Prod.mk.eta, hψ_eq, Prod.mk.eta]
      exact (Prod.ext_iff.mp heq).1
    have hs1 := hR₁_fst q₁ hq₁; have hs2 := hR₁_fst q₂ hq₂
    rw [hs1, hs2] at hS_eq
    have hq_fst : q₁.1 = q₂.1 := (hSfn_mono_s (R₁ q₁).2).injOn hq₁.1 hq₂.1 hS_eq
    have hR_eq : R₁ q₁ = R₁ q₂ := Prod.ext (by rw [hs1, hs2, hq_fst]) hψ_eq
    rw [← (hR₁_spec q₁ hq₁).2, ← (hR₁_spec q₂ hq₂).2, hR_eq]
  have hgenMap_symp : (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
      M₁ {p : ℝ × ℝ | 0 < p.1} genMap := by
    refine isSymplecticEmbeddingOn_of_generatingFunction hM₁_open hM₁_open hW₁_smooth hR₁_smooth
      (fun q hq ↦ (hR₁_spec q hq).1) (fun q hq ↦ (hR₁_spec q hq).2) ?_ hgenMap_inj
    intro q hq
    change 0 < (genMap q).1
    rw [hgenMap_eq q hq]; change 0 < Sfn (R₁ q)
    have h2s := h2pis_mem (R₁ q).1 (by rw [hR₁_fst q hq]; exact hq.1)
    exact mul_pos (by norm_num) (starSq_pos hc₀ (hlam_spec _ h2s).1.1 (R₁ q).2)
  refine ⟨genMap, R₁, hgenMap_symp, fun q hq ↦ ?_, fun s hs φ k ↦ ?_, fun s hs φ ↦ ?_,
    fun q₁ hq₁ q₂ hq₂ k hψ_sh hs_eq ↦ ?_⟩
  · refine ⟨hR₁_fst q hq, ?_⟩
    rw [hgenMap_eq q hq]; dsimp [Sfn]; rw [hR₁_fst q hq]
  · obtain ⟨hmem, heq⟩ := hR₁_spec (s, φ) ⟨hs, trivial⟩
    rw [hA_eq hmem] at heq
    have hs_eq : (R₁ (s, φ)).1 = s := congr_arg Prod.fst heq
    have hφ_eq : φFn (R₁ (s, φ)) = φ := congr_arg Prod.snd heq
    let p' : ℝ × ℝ := (s, (R₁ (s, φ)).2 + k * (2 * Real.pi))
    have hp'_mem : p' ∈ M₁ := ⟨hs, trivial⟩
    have hAp' : genAngleMap W₁ p' = (s, φ + k * (2 * Real.pi)) := by
      rw [hA_eq hp'_mem]; dsimp [p']
      rw [hφFn_shift_int s hs (R₁ (s, φ)).2 k,
        show (s, (R₁ (s, φ)).2) = R₁ (s, φ) from Prod.ext hs_eq.symm rfl, hφ_eq]
    rw [← hAp', hA_left p' hp'_mem]
  · have hs_M₁ : s ∈ Ioo 0 (R ^ 2 / 2) :=
      ⟨hs.1, hs.2.trans (by linarith [sq_nonneg δ])⟩
    have h2s_small : 2 * Real.pi * s ∈ Ioo 0 (Real.pi * δ ^ 2) :=
      ⟨mul_pos (mul_pos two_pos Real.pi_pos) hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
    have hlam_eq : lam (2 * Real.pi * s) = 2 * s := by
      rw [hlam_small _ h2s_small]; field_simp [Real.pi_pos.ne']
    have hS_const : ∀ u, SderivS (s, u) = 1 := fun u ↦ by
      have hderiv_lam : deriv lam (2 * Real.pi * s) = 1 / Real.pi := by
        have hev : lam =ᶠ[𝓝 (2 * Real.pi * s)] fun a ↦ a / Real.pi :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h2s_small) fun a ha ↦ hlam_small a ha
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun a : ℝ ↦ a / Real.pi) (1 / Real.pi) (2 * Real.pi * s) := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id' (2 * Real.pi * s)).mul_const Real.pi⁻¹
        exact hd.deriv
      have hle : 2 * s < δ ^ 2 := by linarith [hs.2]
      have hχ0 : starCutoff δ (2 * s) = 0 := starCutoff_eq_zero hle.le
      have hdχ0 : deriv (starCutoff δ) (2 * s) = 0 := by
        have hev : starCutoff δ =ᶠ[𝓝 (2 * s)] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hle)
            fun _ hy ↦ starCutoff_eq_zero (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      have hst_one : starSqDeriv c₀ δ₀ δ ν (2 * s) u = 1 := by simp [starSqDeriv, hχ0, hdχ0]
      simp only [SderivS, hderiv_lam, hlam_eq, hst_one]; field_simp [Real.pi_pos.ne']
    have hAp : genAngleMap W₁ (s, φ) = (s, φ) := by
      rw [hA_eq ⟨hs_M₁, trivial⟩]; dsimp [φFn]; simp_rw [hS_const]; simp
    simpa [hAp] using hA_left (s, φ) ⟨hs_M₁, trivial⟩
  · have h1 := (hR₁_spec q₁ hq₁).2
    have h2 := (hR₁_spec q₂ hq₂).2
    rw [hA_eq (hR₁_spec q₁ hq₁).1] at h1
    rw [hA_eq (hR₁_spec q₂ hq₂).1] at h2
    have hφ1 : φFn (q₁.1, (R₁ q₁).2) = q₁.2 := by
      rw [← hR₁_fst q₁ hq₁]; exact congr_arg Prod.snd h1
    have hφ2 : φFn (q₂.1, (R₁ q₂).2) = q₂.2 := by
      rw [← hR₁_fst q₂ hq₂]; exact congr_arg Prod.snd h2
    rw [← hφ1, ← hφ2, hs_eq, hψ_sh, hφFn_shift_int q₂.1 hq₂.1 (R₁ q₂).2 k]

/-- **Area-calibrated polar symplectic generating map:** for every $R > 0$ and $\varepsilon > 0$,
there exist parameters $0 < \delta < \delta_0$ (with $\delta_0^2 < \varepsilon$) and a symplectic
embedding $G \colon (0, R^2 / 2) \times \mathbb{R} \to \{p \in \mathbb{R}^2 \mid p_1 > 0\}$
satisfying $2\pi\mathbb{Z}$-equivariance, half-plane and radial norm bounds, identity near $s = 0$,
and radial-angular uniqueness modulo $2\pi\mathbb{Z}$. -/
theorem exists_starFold_polarGenMap {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (δ δ₀ : ℝ) (G : ℝ × ℝ → ℝ × ℝ),
      0 < δ ∧ 0 < δ₀ ∧ δ₀ ^ 2 < ε ∧
      (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
        (Ioo 0 (R ^ 2 / 2) ×ˢ univ) {p : ℝ × ℝ | 0 < p.1} G ∧
      (∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ φ (k : ℤ),
        G (s, φ + k * (2 * Real.pi)) = ((G (s, φ)).1, (G (s, φ)).2 + k * (2 * Real.pi))) ∧
      (∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ φ,
        0 < δ₀ + √(2 * (G (s, φ)).1) * Real.cos (G (s, φ)).2 ∧
        (δ₀ + √(2 * (G (s, φ)).1) * Real.cos (G (s, φ)).2) ^ 2 +
          (√(2 * (G (s, φ)).1) * Real.sin (G (s, φ)).2) ^ 2 < 4 * s + ε) ∧
      (∀ s ∈ Ioo 0 (δ ^ 2 / 2), ∀ φ, G (s, φ) = (s, φ)) ∧
      (∀ s₁ ∈ Ioo 0 (R ^ 2 / 2), ∀ s₂ ∈ Ioo 0 (R ^ 2 / 2), ∀ φ₁ φ₂ (k : ℤ),
        (G (s₁, φ₁)).1 = (G (s₂, φ₂)).1 →
          (G (s₁, φ₁)).2 = (G (s₂, φ₂)).2 + k * (2 * Real.pi) →
          s₁ = s₂ ∧ φ₁ = φ₂ + k * (2 * Real.pi)) := by
  let c₀ : ℝ := ε / 2
  have hc₀_pos : 0 < c₀ := half_pos hε
  let δ₀ : ℝ := min R (min (√(ε / 32)) (ε / (16 * (√(2 * R ^ 2 + ε) + 1))))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hR (lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos hε (by positivity)))
  have hδ₀_le_R : δ₀ ≤ R := min_le_left _ _
  have hδ₀_sq_le : δ₀ ^ 2 ≤ ε / 32 := by
    have hle : δ₀ ≤ √(ε / 32) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ₀ ^ 2 ≤ √(ε / 32) ^ 2 := sq_le_sq' (by linarith) hle
      _ = ε / 32 := Real.sq_sqrt (by positivity)
  have h16 : 16 * δ₀ ^ 2 ≤ c₀ := by dsimp [c₀]; linarith
  have hδ₀_lin_lt : 2 * δ₀ * √(2 * R ^ 2 + ε) + δ₀ ^ 2 < ε / 4 := by
    have hle : δ₀ ≤ ε / (16 * (√(2 * R ^ 2 + ε) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 2 * δ₀ * √(2 * R ^ 2 + ε) < ε / 8 := by
      calc 2 * δ₀ * √(2 * R ^ 2 + ε)
        _ < 2 * δ₀ * (√(2 * R ^ 2 + ε) + 1) := by nlinarith [hδ₀_pos]
        _ ≤ 2 * (ε / (16 * (√(2 * R ^ 2 + ε) + 1))) * (√(2 * R ^ 2 + ε) + 1) := by
            nlinarith [Real.sqrt_nonneg (2 * R ^ 2 + ε)]
        _ = ε / 8 := by
            have hne : √(2 * R ^ 2 + ε) + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
    linarith
  let δ : ℝ := δ₀ / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_δ₀ : δ < δ₀ := by dsimp only [δ]; linarith
  have hδ_sq_eq : δ ^ 2 = δ₀ ^ 2 / 64 := by dsimp only [δ]; ring
  have h2δ_10 : 2 * δ ^ 2 ≤ δ₀ ^ 2 / 10 := by linarith [sq_pos_of_pos hδ₀_pos]
  have h2δ_lt_R2 : 2 * δ ^ 2 < R ^ 2 := by
    have h2 : δ₀ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hδ₀_le_R
    linarith [sq_pos_of_pos hδ₀_pos]
  let η : ℝ := min (Real.pi / 4) (c₀ / (8 * (R ^ 2 + c₀ + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos hc₀_pos (by positivity))
  have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_left _ _
  have hη_bound : η ≤ c₀ / (8 * (R ^ 2 + c₀ + 1)) := min_le_right _ _
  have hsin_η_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith [Real.pi_pos])
  let K₀ : ℝ := (c₀ / 2) / (2 * R ^ 2 + c₀) ^ 2
  have hK₀_pos : 0 < K₀ := div_pos (half_pos hc₀_pos) (by positivity)
  let ν : ℝ := min (1 / 2) √(2 * Real.sin η * (δ₀ / 2) * √K₀)
  have hν_pos : 0 < ν := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hν_le_half : ν ≤ 1 / 2 := min_le_left _ _
  have hν_sq : ν ^ 2 ≤ 2 * Real.sin η * (δ₀ / 2) * √K₀ := by
    have hle : ν ≤ √(2 * Real.sin η * (δ₀ / 2) * √K₀) := min_le_right _ _
    calc ν ^ 2 ≤ √(2 * Real.sin η * (δ₀ / 2) * √K₀) ^ 2 := sq_le_sq' (by linarith) hle
      _ = 2 * Real.sin η * (δ₀ / 2) * √K₀ := Real.sq_sqrt (by positivity)
  have harea_R2 : Real.pi * R ^ 2 < starArea c₀ δ₀ δ ν (R ^ 2) :=
    pi_mul_lt_starArea hc₀_pos hδ₀_pos hδ_pos hη_pos hη_le_pi4 hη_bound rfl hν_pos hν_sq
      h2δ_lt_R2.le le_rfl
  obtain ⟨lam, hlam_sm, hlam_spec, hlam_small, hlam_deriv⟩ :=
    exists_starArea_inv hc₀_pos hδ₀_pos h16 hδ_pos h2δ_10 h2δ_lt_R2 hν_pos hν_le_half harea_R2
  obtain ⟨genMap, R₁, hgenMap_symp, hgenMap_eq, hR₁_shift, hR₁_small, hR₁_angle_recover⟩ :=
    exists_starGenMap hc₀_pos hδ₀_pos h16 hδ_pos h2δ_10 h2δ_lt_R2 hν_pos hν_le_half hlam_sm
      hlam_spec hlam_small hlam_deriv
  have h2pis_mem : ∀ s ∈ Ioo 0 (R ^ 2 / 2), 2 * Real.pi * s ∈ Ioo 0 (Real.pi * R ^ 2) :=
    fun s hs ↦ ⟨mul_pos (mul_pos two_pos Real.pi_pos) hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
  have hSfn_mono : ∀ ψ, StrictMonoOn
      (fun s ↦ (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s)) ψ) (Ioo 0 (R ^ 2 / 2)) := by
    intro ψ
    have hc_lam : ContinuousOn (fun s ↦ lam (2 * Real.pi * s)) (Ioo 0 (R ^ 2 / 2)) :=
      hlam_sm.continuousOn.comp
        ((continuous_const (y := 2 * Real.pi)).mul continuous_id).continuousOn
        fun s hs ↦ h2pis_mem s hs
    have hpair : ContinuousOn (fun s ↦ (lam (2 * Real.pi * s), ψ)) (Ioo 0 (R ^ 2 / 2)) :=
      hc_lam.prodMk (continuousOn_const (c := ψ))
    have hcomp := (contDiffOn_starSq (δ₀ := δ₀) (δ := δ) hc₀_pos hν_pos).continuousOn.comp hpair
      fun s hs ↦ ⟨by change -c₀ / 4 < _; linarith [(hlam_spec _ (h2pis_mem s hs)).1.1], trivial⟩
    have hc_fn : ContinuousOn (fun s ↦ (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s)) ψ)
        (Ioo 0 (R ^ 2 / 2)) :=
      (continuousOn_const (c := (1 / 2 : ℝ))).mul hcomp
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (R ^ 2 / 2)) hc_fn fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have h2s := h2pis_mem s hs
    have hd_lam := hlam_deriv (2 * Real.pi * s) h2s
    have hl_pos : 0 < lam (2 * Real.pi * s) := (hlam_spec _ h2s).1.1
    obtain ⟨_, hpos_a⟩ :=
      hasDerivAt_starArea_pos hc₀_pos hδ₀_pos h16 hδ_pos h2δ_10 hν_pos hν_le_half hl_pos
    obtain ⟨m₀, hm₀_pos, hm₀_le⟩ :=
      exists_starSqDeriv_lb hc₀_pos hδ₀_pos h16 hδ_pos h2δ_10 hν_pos hν_le_half hl_pos
    have hl_dom : -c₀ / 4 < lam (2 * Real.pi * s) := by linarith
    have hd_comp := hd_lam.comp s (by simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi))
    have hd_st := hasDerivAt_starSq (δ₀ := δ₀) (δ := δ) (ν := ν) hc₀_pos hl_dom ψ
    have hd_tot : HasDerivAt
        (fun s' ↦ (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s')) ψ) _ s :=
      (hd_st.comp s hd_comp).const_mul (1 / 2)
    rw [hd_tot.deriv]
    have hst_pos : 0 < starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) ψ :=
      lt_of_lt_of_le hm₀_pos (hm₀_le ψ)
    have hinv_pos : 0 < ((1 / 2) * ∫ u in (0 : ℝ)..(2 * Real.pi),
        starSqDeriv c₀ δ₀ δ ν (lam (2 * Real.pi * s)) u)⁻¹ := inv_pos.mpr hpos_a
    positivity
  refine ⟨δ, δ₀, genMap, hδ_pos, hδ₀_pos, by linarith, hgenMap_symp, ?_, ?_, ?_, ?_⟩
  · intro s hs φ k
    have hper_star := periodic_starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s))
    rw [(hgenMap_eq _ ⟨hs, trivial⟩).2, (hgenMap_eq _ ⟨hs, trivial⟩).2, hR₁_shift s hs φ k]
    exact Prod.ext (by dsimp only; rw [hper_star.int_mul k (R₁ (s, φ)).2]) rfl
  · intro s hs φ
    let ψ := (R₁ (s, φ)).2
    rw [(hgenMap_eq (s, φ) ⟨hs, trivial⟩).2]
    let l := lam (2 * Real.pi * s)
    obtain ⟨hl_mem, harea_l⟩ := hlam_spec (2 * Real.pi * s) (h2pis_mem s hs)
    let rad := √(starSq c₀ δ₀ δ ν l ψ)
    have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (starSq_pos hc₀_pos hl_mem.1 ψ)
    have h2S : 2 * ((1 / 2) * starSq c₀ δ₀ δ ν l ψ) = starSq c₀ δ₀ δ ν l ψ := by ring
    dsimp only; rw [h2S]
    change 0 < δ₀ + rad * Real.cos ψ ∧
      (δ₀ + rad * Real.cos ψ) ^ 2 + (rad * Real.sin ψ) ^ 2 < 4 * s + ε
    have hstar_le_max : starSq c₀ δ₀ δ ν l ψ ≤ max (δ ^ 2) (starRhoSq c₀ δ₀ ν l ψ) := by
      rcases le_or_gt l (δ ^ 2) with hle | _
      · rw [starSq_eq_of_le hle ψ]; exact hle.trans (le_max_left _ _)
      · obtain ⟨hχ0, hχ1⟩ := starCutoff_bounds δ l
        have hr_gt := starRhoSq_gt_of_nonneg hc₀_pos hδ₀_pos h16 hν_pos hν_le_half hl_mem.1.le ψ
        rcases le_or_gt l (starRhoSq c₀ δ₀ ν l ψ) with hlr | hrl
        · exact (show starSq c₀ δ₀ δ ν l ψ ≤ starRhoSq c₀ δ₀ ν l ψ by
            unfold starSq; nlinarith).trans (le_max_right _ _)
        · have h2δ : 2 * δ ^ 2 < l := lt_of_le_of_lt h2δ_10 (hr_gt.trans hrl)
          have hχ1_eq : starCutoff δ l = 1 := starCutoff_eq_one hδ_pos h2δ.le
          unfold starSq; rw [hχ1_eq]; ring_nf; exact le_max_right _ _
    have hu_pos : 0 < δ₀ + rad * Real.cos ψ := by
      rcases le_or_gt 0 (Real.cos ψ) with hcos | hcos
      · nlinarith [hδ₀_pos, hrad_pos]
      · have hncos_pos : 0 < -Real.cos ψ := neg_pos.mpr hcos
        rcases le_total (δ ^ 2) (starRhoSq c₀ δ₀ ν l ψ) with hmax | hmax
        · rw [max_eq_right hmax] at hstar_le_max
          have hrad_le : rad ≤ √(starRhoSq c₀ δ₀ ν l ψ) := Real.sqrt_le_sqrt hstar_le_max
          have hlt_half := starRhoSq_cos_bound hc₀_pos hδ₀_pos hν_pos hl_mem.1.le hcos
          have hprod_le := mul_le_mul_of_nonneg_right hrad_le hncos_pos.le
          linarith
        · rw [max_eq_left hmax] at hstar_le_max
          have hrad_le : rad ≤ δ :=
            (Real.sqrt_le_sqrt hstar_le_max).trans_eq (Real.sqrt_sq hδ_pos.le)
          have hncos_le : -Real.cos ψ ≤ 1 := by linarith [Real.neg_one_le_cos ψ]
          have hprod_le : rad * (-Real.cos ψ) ≤ δ :=
            (mul_le_mul hrad_le hncos_le hncos_pos.le hδ_pos.le).trans_eq (mul_one δ)
          linarith
    refine ⟨hu_pos, ?_⟩
    have hnorm_le : (δ₀ + rad * Real.cos ψ) ^ 2 + (rad * Real.sin ψ) ^ 2 ≤ (δ₀ + rad) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq ψ
      have hc_le : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
      have hcalc : (δ₀ + rad) ^ 2 -
          ((δ₀ + rad * Real.cos ψ) ^ 2 + (rad * Real.sin ψ) ^ 2) =
          2 * δ₀ * rad * (1 - Real.cos ψ) + rad ^ 2 * (1 - (Real.cos ψ ^ 2 + Real.sin ψ ^ 2)) := by
        ring
      rw [hcs, sub_self, mul_zero, add_zero] at hcalc
      have hnonneg_term : 0 ≤ 2 * δ₀ * rad * (1 - Real.cos ψ) :=
        mul_nonneg (mul_nonneg (by positivity) hrad_pos.le) (by linarith)
      linarith
    have hrad_le_2l : rad ≤ √(2 * l + c₀) := by
      have h1 : δ ^ 2 ≤ 2 * l + c₀ := by dsimp only [c₀]; linarith [hl_mem.1]
      have h2 : starRhoSq c₀ δ₀ ν l ψ ≤ 2 * l + c₀ := starRhoSq_le_linear hc₀_pos hl_mem.1.le ψ
      exact Real.sqrt_le_sqrt (hstar_le_max.trans (max_le h1 h2))
    have hsum_le : (δ₀ + rad) ^ 2 ≤ 2 * l + c₀ + 2 * δ₀ * √(2 * R ^ 2 + ε) + δ₀ ^ 2 := by
      have hrt_le : √(2 * l + c₀) ≤ √(2 * R ^ 2 + ε) :=
        Real.sqrt_le_sqrt (by dsimp only [c₀]; linarith [hl_mem.2])
      have hrad_R : rad ≤ √(2 * R ^ 2 + ε) := hrad_le_2l.trans hrt_le
      have hrad_sq_le : rad ^ 2 ≤ 2 * l + c₀ :=
        (sq_le_sq' (by linarith) hrad_le_2l).trans_eq
          (Real.sq_sqrt (by dsimp only [l, c₀]; linarith [hl_mem.1]))
      have hmid_le : 2 * δ₀ * rad ≤ 2 * δ₀ * √(2 * R ^ 2 + ε) :=
        mul_le_mul_of_nonneg_left hrad_R (by positivity)
      have hexp_sq : (δ₀ + rad) ^ 2 = δ₀ ^ 2 + 2 * δ₀ * rad + rad ^ 2 := by ring
      linarith
    rcases lt_or_ge l (2 * δ ^ 2) with hl_small2 | hl_ge2
    · have h4δ_lt : 2 * l < ε / 4 := by linarith
      dsimp only [c₀] at hsum_le; linarith [hs.1]
    · have harea_gt := pi_mul_lt_starArea hc₀_pos hδ₀_pos hδ_pos hη_pos hη_le_pi4 hη_bound rfl
        hν_pos hν_sq hl_ge2 hl_mem.2.le
      rw [harea_l] at harea_gt
      have hrew_2pi : 2 * Real.pi * s = Real.pi * (2 * s) := by ring
      rw [hrew_2pi] at harea_gt
      have hl_lt_2s : l < 2 * s := (mul_lt_mul_iff_right₀ Real.pi_pos).mp harea_gt
      dsimp only [c₀] at hsum_le; linarith
  · intro s hs φ
    have hs_R : s ∈ Ioo 0 (R ^ 2 / 2) := ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [(hgenMap_eq (s, φ) ⟨hs_R, trivial⟩).2, hR₁_small s hs φ]
    have h2s_small : 2 * Real.pi * s ∈ Ioo 0 (Real.pi * δ ^ 2) :=
      ⟨mul_pos (mul_pos two_pos Real.pi_pos) hs.1, by
        have hm := mul_lt_mul_of_pos_left hs.2 (mul_pos two_pos Real.pi_pos)
        linarith⟩
    have hlam_eq : lam (2 * Real.pi * s) = 2 * s := by
      rw [hlam_small _ h2s_small]; field_simp [Real.pi_pos.ne']
    dsimp only; rw [hlam_eq, starSq_eq_of_le (by linarith [hs.2]) φ]
    exact Prod.ext (by ring) rfl
  · intro s₁ hs₁ s₂ hs₂ φ₁ φ₂ k h1 h2
    have hg1 := (hgenMap_eq (s₁, φ₁) ⟨hs₁, trivial⟩).2
    have hg2 := (hgenMap_eq (s₂, φ₂) ⟨hs₂, trivial⟩).2
    have hψ_sh : (R₁ (s₁, φ₁)).2 = (R₁ (s₂, φ₂)).2 + k * (2 * Real.pi) := by
      rw [hg1, hg2] at h2; exact h2
    have hS_eq : (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s₁)) (R₁ (s₁, φ₁)).2 =
        (1 / 2) * starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s₂)) (R₁ (s₁, φ₁)).2 := by
      rw [hg1, hg2] at h1; dsimp only at h1
      rw [h1, hψ_sh, (periodic_starSq c₀ δ₀ δ ν (lam (2 * Real.pi * s₂))).int_mul k _]
    have hs_eq : s₁ = s₂ := (hSfn_mono (R₁ (s₁, φ₁)).2).injOn hs₁ hs₂ hS_eq
    exact ⟨hs_eq, hR₁_angle_recover (s₁, φ₁) ⟨hs₁, trivial⟩ (s₂, φ₂) ⟨hs₂, trivial⟩ k hψ_sh hs_eq⟩

end PolarGeneratingMap

end Symplectic
