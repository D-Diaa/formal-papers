/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SecondOrderComplex
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Strauss Radial Decay Inequality on $H^1(E, \mathbb{C})$

This module establishes the multidimensional radial Strauss inequality on the complex
Bessel-potential space `H^{1}(E, ℂ)` over any finite-dimensional real inner product space `E` of
dimension `n = Module.finrank ℝ E ≥ 2` under standard Lean axioms:

1. **Radial $C^1_c$ pointwise decay (`strauss_radial_c1_le`)**:
   by 1D integration along rays `(r, ∞)` and polar-coordinate spherical integration, every radial
   `φ ∈ C¹_c(E, ℂ)` satisfies
   `‖x‖ ^ ((n - 1) / 2) * ‖φ x‖ ≤ straussRadialConst E * ‖φ‖_{L²}^{1/2} * ‖∇ φ‖_{L²}^{1/2}`.
2. **`O(n)` Haar averaging & $H^1_r$ density transfer (`strauss_radial_ae_le`)**:
   defining the closed radial subspace `IsRadialH1` on `H^{1}(E, ℂ)` and averaging compactly
   supported Schwartz approximations over `O(n)` preserves `L²` convergence and decreases both `L²`
   and first-order gradient seminorms, yielding `strauss_radial_ae_le`, the exterior-ball
   `L^∞(|x| > R)` bound `strauss_radial_exterior_ball_ae_le`, and the weighted exterior-ball
   nonlinearity estimate `integral_rpow_exterior_ball_le_of_radial`.
3. **Convenience corollaries on $H^2(E, \mathbb{C})$**:
   via the canonical inclusion `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)`, we deduce the corresponding bounds
   `strauss_radial_ae_le_of_h2`, `strauss_radial_exterior_ball_ae_le_of_h2`, and
   `integral_rpow_exterior_ball_le_of_radial_h2` for radial `H^2` functions.

## Main declarations

* `PaperLib.Analysis.Sobolev.straussRadialConst`,
  `PaperLib.Analysis.Sobolev.straussRadialConst_def`,
  `PaperLib.Analysis.Sobolev.straussRadialConst_pos`
* `PaperLib.Analysis.Sobolev.strauss_radial_c1_le`
* `PaperLib.Analysis.Sobolev.IsRadialH1`, `PaperLib.Analysis.Sobolev.isRadialH1_def`,
  `PaperLib.Analysis.Sobolev.isClosed_isRadialH1`,
  `PaperLib.Analysis.Sobolev.IsRadialH2.isRadialH1`
* `PaperLib.Analysis.Sobolev.strauss_radial_ae_le`
* `PaperLib.Analysis.Sobolev.strauss_radial_exterior_ball_ae_le`
* `PaperLib.Analysis.Sobolev.integral_rpow_exterior_ball_le_of_radial`
* `PaperLib.Analysis.Sobolev.strauss_radial_ae_le_of_h2`
* `PaperLib.Analysis.Sobolev.strauss_radial_exterior_ball_ae_le_of_h2`
* `PaperLib.Analysis.Sobolev.integral_rpow_exterior_ball_le_of_radial_h2`

## References

* W. A. Strauss, *Existence of solitary waves in higher dimensions*, Comm. Math. Phys. 55
  (1977), 149–162, doi:10.1007/bf01626517.
* P.-L. Lions, *The concentration-compactness principle in the Calculus of Variations. The
  locally compact case, part 1*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 1 (1984), 109–145,
  doi:10.1016/s0294-1449(16)30428-0.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics 5, AMS, 2000, doi:10.1090/cln/005.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS, 2001,
  doi:10.1090/gsm/014.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.PDE.SchrodingerSobolev Set
  TopologicalSpace
open scoped BesselPotentialSpace Distributions ENNReal InnerProductSpace NNReal Real
  RealInnerProductSpace LineDeriv SchwartzMap Topology

section RadialConstant

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Optimal spherical radial-Strauss constant `√(2 / σ_E)` in `E`, where
`σ_E = (volume : Measure E).toSphere.real univ`. -/
def straussRadialConst : ℝ :=
  √(2 / (volume : Measure E).toSphere.real Set.univ)

/-- Definitional unfolding of `PaperLib.Analysis.Sobolev.straussRadialConst`. -/
theorem straussRadialConst_def :
    straussRadialConst E = √(2 / (volume : Measure E).toSphere.real Set.univ) := by
  rw [straussRadialConst]

/-- `PaperLib.Analysis.Sobolev.straussRadialConst E` is strictly positive whenever
`0 < Module.finrank ℝ E`. -/
theorem straussRadialConst_pos (hdim : 0 < Module.finrank ℝ E) :
    0 < straussRadialConst E := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hsph : 0 < (volume : Measure E).toSphere.real Set.univ := by
    rw [Measure.toSphere_real_apply_univ]
    have hball : 0 < (volume : Measure E).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by exact_mod_cast hdim) hball
  rw [straussRadialConst_def]
  exact Real.sqrt_pos.2 (div_pos two_pos hsph)

end RadialConstant

section C1Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_apply_le_sqrt_sum_sq_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℂ) {v : E} (hv : ‖v‖ = 1) :
    ‖L v‖ ≤ √(∑ i : ι, ‖L (b i)‖ ^ 2) := by
  have hv_sum : v = ∑ i : ι, ⟪v, b i⟫_ℝ • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm]
  have htri : ‖L v‖ ≤ ∑ i : ι, |⟪v, b i⟫_ℝ| * ‖L (b i)‖ := by
    calc ‖L v‖ = ‖∑ i : ι, ⟪v, b i⟫_ℝ • L (b i)‖ := by
          conv_lhs => rw [hv_sum, map_sum]; simp only [map_smul]
      _ ≤ ∑ i : ι, ‖⟪v, b i⟫_ℝ • L (b i)‖ := norm_sum_le _ _
      _ = ∑ i : ι, |⟪v, b i⟫_ℝ| * ‖L (b i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ |⟪v, b i⟫_ℝ|) (fun i ↦ ‖L (b i)‖)
  have hparseval : ∑ i : ι, |⟪v, b i⟫_ℝ| ^ 2 = 1 := by
    simp_rw [sq_abs]
    have hp := b.sum_sq_inner_left v
    simpa [hv] using hp
  rw [hparseval, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs)

/-- **Pointwise radial Strauss inequality for radial `C¹_c(E, ℂ)` functions
(`2 ≤ finrank ℝ E`)**. -/
theorem strauss_radial_c1_le (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hrad : ∀ Q : E ≃ₗᵢ[ℝ] E, ∀ x, φ (Q x) = φ x) (x : E) :
    ‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * ‖φ x‖ ≤
      straussRadialConst E * (∫ y : E, ‖φ y‖ ^ 2) ^ (1 / 4 : ℝ) *
        (∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) ^ (1 / 4 : ℝ) := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hn1 : (0 : ℝ) < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp only [norm_zero, Real.zero_rpow hn1.ne', zero_mul]
    have hconst_nn : 0 ≤ straussRadialConst E := (straussRadialConst_pos E hdim_pos).le
    positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨e₀, he₀, -⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (E := E) ∅
      (by simpa using hdim_pos)
  let g : ℝ → ℂ := fun t ↦ φ (t • e₀)
  have hrad_pt (y : E) : φ y = g ‖y‖ := by
    have hnorm : ‖‖y‖ • e₀‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
    exact ((hrad (Submodule.reflection (ℝ ∙ (‖y‖ • e₀ - y))ᗮ) (‖y‖ • e₀)).symm.trans
      (by rw [Submodule.reflection_sub hnorm])).symm
  have hrad_deriv (t : ℝ) (ω : sphere (0 : E) 1) :
      fderiv ℝ φ (t • e₀) e₀ = fderiv ℝ φ (t • ω.1) ω.1 := by
    let Q : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (e₀ - ω.1))ᗮ
    have hQ_e₀ : Q e₀ = ω.1 := Submodule.reflection_sub (by
      rw [he₀, mem_sphere_zero_iff_norm.mp ω.2])
    have hQt : Q (t • e₀) = t • ω.1 := by rw [map_smul, hQ_e₀]
    have h1 := ((hφ.differentiable one_ne_zero (Q (t • e₀))).hasFDerivAt).comp (t • e₀)
      Q.toContinuousLinearMap.hasFDerivAt
    have hcomp : φ ∘ Q = φ := funext (hrad Q)
    rw [hcomp] at h1
    have hfd : fderiv ℝ φ (t • e₀) = (fderiv ℝ φ (Q (t • e₀))).comp (Q : E →L[ℝ] E) :=
      h1.fderiv
    rw [hfd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ (Q (t • e₀)) (Q e₀) = _
    rw [hQt, hQ_e₀]
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : E)
  set r : ℝ := ‖x‖
  set R : ℝ := max (r + 1) (R₀ + 1)
  have hrR : r ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hgR : g R = 0 := by
    change φ (R • e₀) = 0
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h1 := hR₀ hmem
    rw [mem_closedBall_zero_iff, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (by positivity)] at h1
    linarith [le_max_right (r + 1) (R₀ + 1)]
  let n1 : ℕ := Module.finrank ℝ E - 1
  have hn1_cast : (n1 : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    dsimp [n1]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E)]; simp
  let H : ℝ → ℝ := fun t ↦ t ^ n1 * ‖g t‖ ^ 2
  let H' : ℝ → ℝ := fun t ↦
    (n1 : ℝ) * t ^ (n1 - 1) * ‖g t‖ ^ 2 +
      2 * t ^ n1 * (starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re
  have hH_deriv (t : ℝ) : HasDerivAt H (H' t) t := by
    have hgd : HasDerivAt g (fderiv ℝ φ (t • e₀) e₀) t :=
      ((hφ.differentiable one_ne_zero (t • e₀)).hasFDerivAt).comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const e₀)
    have hre : HasDerivAt (fun s ↦ (g s).re) (fderiv ℝ φ (t • e₀) e₀).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hgd
    have him : HasDerivAt (fun s ↦ (g s).im) (fderiv ℝ φ (t • e₀) e₀).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hgd
    have hnorm_sq : HasDerivAt (fun s ↦ ‖g s‖ ^ 2)
        (2 * (starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re) t := by
      have heq : (fun s ↦ ‖g s‖ ^ 2) = fun s ↦ (g s).re ^ 2 + (g s).im ^ 2 := by
        ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      convert (hre.pow 2).add (him.pow 2) using 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    convert (hasDerivAt_pow n1 t).mul hnorm_sq using 1
    dsimp [H']
    ring
  have hH'_cont : Continuous H' := by
    have hgc : Continuous g := hφ.continuous.comp (continuous_id.smul continuous_const)
    have hg'c : Continuous (fun t : ℝ ↦ fderiv ℝ φ (t • e₀) e₀) :=
      ((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have h2 : Continuous (fun t : ℝ ↦ (starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re) :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp hgc).mul hg'c)
    fun_prop
  have hr_eq : r ^ n1 * ‖g r‖ ^ 2 = ∫ t in Ioc r R, -H' t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
      (hH'_cont.intervalIntegrable r R)
    change ∫ t in r..R, H' t = H R - H r at hftc
    have hHR : H R = 0 := by simp [H, hgR]
    rw [hHR, zero_sub, intervalIntegral.integral_of_le hrR] at hftc
    change r ^ n1 * ‖g r‖ ^ 2 = _
    change H r = _
    rw [← neg_neg (H r), ← hftc, integral_neg]
  have hi_val : Integrable (fun y : E ↦ ‖φ y‖ ^ 2) volume :=
    (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hsupp.mono' fun y hy ↦ by
        rw [Function.mem_support] at hy; by_contra hnot
        exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hi_grad_comp (i : ι) : Integrable (fun y : E ↦ ‖fderiv ℝ φ y (b i)‖ ^ 2) volume := by
    have hcont : Continuous (fun y : E ↦ ‖fderiv ℝ φ y (b i)‖ ^ 2) :=
      (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
    refine hcont.integrable_of_hasCompactSupport (hsupp.mono' fun y hy ↦ ?_)
    rw [Function.mem_support] at hy
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hy (by simp [hzero.fderiv_eq])
  have hi_grad : Integrable (fun y : E ↦ ∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hi_grad_comp i
  let F : E → ℝ := fun y ↦ 2 * (‖φ y‖ * √(∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2))
  have hF_cont : Continuous F :=
    continuous_const.mul (hφ.continuous.norm.mul
      (Real.continuous_sqrt.comp (by
        fun_prop : Continuous fun y : E ↦ ∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2)))
  have hF_supp : HasCompactSupport F :=
    hsupp.mono' fun y hy ↦ by
      rw [Function.mem_support] at hy; by_contra hnot
      exact hy (by simp [F, image_eq_zero_of_notMem_tsupport hnot])
  have hi_prod : Integrable F volume := by
    refine ((hi_val.add hi_grad).const_mul 1).mono' hF_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have hsq : (√(∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2)) ^ 2 = ∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [sq_nonneg (‖φ y‖ - √(∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2)), hsq]
  have hi_ray : IntegrableOn (fun t : ℝ ↦
      t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖))) (Ioi 0) volume := by
    have hcont : Continuous (fun t : ℝ ↦
        t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖))) := by
      have hgc : Continuous g := hφ.continuous.comp (continuous_id.smul continuous_const)
      have hg'c : Continuous (fun t : ℝ ↦ fderiv ℝ φ (t • e₀) e₀) :=
        ((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
          continuous_const
      fun_prop
    refine (hcont.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    have hnot_supp : t • e₀ ∉ tsupport φ := fun hm ↦ hnot (by
      simpa [mem_closedBall_zero_iff, norm_smul, he₀, Real.norm_eq_abs] using hR₀ hm)
    exact ht (by simp [g, image_eq_zero_of_notMem_tsupport hnot_supp])
  have h1D_le : r ^ n1 * ‖g r‖ ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖)) := by
    refine (?_ : r ^ n1 * ‖g r‖ ^ 2 ≤ ∫ t in Ioc r R, _).trans (setIntegral_mono_set
      hi_ray (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_nonneg (pow_nonneg ht.le n1) (by positivity))
      (Eventually.of_forall fun t ht ↦ hx_pos.trans ht.1))
    rw [hr_eq]
    refine setIntegral_mono_on hH'_cont.neg.integrableOn_Ioc
      (hi_ray.mono_set fun t ht ↦ hx_pos.trans ht.1)
      measurableSet_Ioc fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := hx_pos.le.trans ht.1.le
    have hnonneg : 0 ≤ (n1 : ℝ) * t ^ (n1 - 1) * ‖g t‖ ^ 2 := by positivity
    have hre_abs : -(starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re ≤
        ‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖ := by
      calc -(starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re
          ≤ |(starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀).re| := neg_le_abs _
        _ ≤ ‖starRingEnd ℂ (g t) * fderiv ℝ φ (t • e₀) e₀‖ := Complex.abs_re_le_norm _
        _ = ‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖ := by rw [norm_mul, Complex.norm_conj]
    dsimp [H']
    nlinarith [pow_nonneg ht_nn n1, hnonneg, hre_abs]
  have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := (volume : Measure E))
    F hi_prod
  let μs : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hμs_fin : IsFiniteMeasure μs := by infer_instance
  let G : ℝ → ℝ := fun t ↦ t ^ n1 • ∫ ω : sphere (0 : E) 1, F (t • ω.1) ∂μs
  have hG_cont : Continuous G := by
    obtain ⟨B, hB⟩ := hF_cont.bddAbove_range_of_hasCompactSupport hF_supp
    have h_int_cont : Continuous (fun t : ℝ ↦ ∫ ω : sphere (0 : E) 1, F (t • ω.1) ∂μs) := by
      refine continuous_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
      · exact fun t ↦
          (hF_cont.comp (continuous_const.smul continuous_subtype_val)).aestronglyMeasurable
      · exact fun t ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (hB ⟨t • ω.1, rfl⟩).trans (le_max_left _ _)
      · exact Eventually.of_forall fun ω ↦
          hF_cont.comp (continuous_id.smul continuous_const)
    exact (continuous_pow n1).smul h_int_cont
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    have hR0_lt : R₀ < |t| := by simpa [mem_closedBall_zero_iff] using hnot
    have hzero : ∀ ω : sphere (0 : E) 1, F (t • ω.1) = 0 := fun ω ↦ by
      have hnot_supp : t • ω.1 ∉ tsupport φ := fun hm ↦ hR0_lt.not_ge (by
        simpa [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.2] using hR₀ hm)
      simp [F, image_eq_zero_of_notMem_tsupport hnot_supp]
    exact ht (by simp [G, hzero])
  have hG_int : IntegrableOn G (Ioi 0) volume :=
    (hG_cont.integrable_of_hasCompactSupport hG_supp).integrableOn
  have hsph_le : μs.real Set.univ * (r ^ n1 * ‖φ x‖ ^ 2) ≤ ∫ y : E, F y := by
    rw [hrad_pt x, hpol]
    have h1 : μs.real Set.univ * (r ^ n1 * ‖g r‖ ^ 2) ≤
        ∫ t in Ioi (0 : ℝ),
          μs.real Set.univ * (t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h1D_le ENNReal.toReal_nonneg
    refine h1.trans
      (setIntegral_mono_on (hi_ray.const_mul _) hG_int measurableSet_Ioi fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    have hω_le (ω : sphere (0 : E) 1) :
        t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖)) ≤ t ^ n1 * F (t • ω.1) := by
      have hgt_eq : ‖φ (t • ω.1)‖ = ‖g t‖ := by
        rw [hrad_pt (t • ω.1), norm_smul, Real.norm_of_nonneg ht_pos.le,
          mem_sphere_zero_iff_norm.mp ω.2, mul_one]
      have hd_le : ‖fderiv ℝ φ (t • e₀) e₀‖ ≤ √(∑ i : ι, ‖fderiv ℝ φ (t • ω.1) (b i)‖ ^ 2) := by
        rw [hrad_deriv t ω]
        exact norm_apply_le_sqrt_sum_sq_basis b (fderiv ℝ φ (t • ω.1))
          (mem_sphere_zero_iff_norm.mp ω.2)
      dsimp [F]
      rw [hgt_eq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd_le (norm_nonneg _)) (by norm_num)) (pow_nonneg ht_pos.le n1)
    have hconst_int : Integrable (fun _ : sphere (0 : E) 1 ↦
        t ^ n1 * (2 * (‖g t‖ * ‖fderiv ℝ φ (t • e₀) e₀‖))) μs := integrable_const _
    have hF_int : Integrable (fun ω : sphere (0 : E) 1 ↦ t ^ n1 * F (t • ω.1)) μs := by
      have hc : Continuous (fun ω : sphere (0 : E) 1 ↦ t ^ n1 * F (t • ω.1)) :=
        continuous_const.mul (hF_cont.comp (continuous_const.smul continuous_subtype_val))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have him := integral_mono hconst_int hF_int hω_le
    rw [integral_const, smul_eq_mul] at him
    have hpull : (∫ ω : sphere (0 : E) 1, t ^ n1 * F (t • ω.1) ∂μs) = G t := by
      dsimp [G]; rw [← integral_const_mul]
    exact him.trans_eq hpull
  have hCS : ∫ y : E, F y ≤ 2 * √(∫ y : E, ‖φ y‖ ^ 2) *
      √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) := by
    have hsum_int : ∫ y : E, ∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2 =
        ∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2 :=
      integral_finsetSum Finset.univ fun i _ ↦ hi_grad_comp i
    have hmul_int : Integrable (fun y : E ↦
        ‖φ y‖ * √(∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2)) volume :=
      (hi_prod.const_mul (2⁻¹ : ℝ)).congr (.of_forall fun y ↦ by dsimp [F]; ring)
    let a_fn : E → ℝ := fun y ↦ ‖φ y‖
    let b_fn : E → ℝ := fun y ↦ √(∑ i : ι, ‖fderiv ℝ φ y (b i)‖ ^ 2)
    have hA_nn : 0 ≤ ∫ y : E, a_fn y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ ∫ y : E, b_fn y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hb_sq_int : Integrable (fun y : E ↦ b_fn y ^ 2) volume :=
      hi_grad.congr (.of_forall fun y ↦
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)
    have hcs : ∫ y : E, a_fn y * b_fn y ≤ √(∫ y : E, a_fn y ^ 2) * √(∫ y : E, b_fn y ^ 2) := by
      by_cases hA0 : ∫ y : E, a_fn y ^ 2 = 0
      · have hae0 : (fun y : E ↦ a_fn y ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi_val).1 hA0
        have hzero : ∫ y : E, a_fn y * b_fn y = 0 :=
          integral_eq_zero_of_ae (hae0.mono fun y hy ↦ by
            have hy0 : a_fn y = 0 := sq_eq_zero_iff.1 hy
            simp [hy0])
        rw [hA0, hzero, Real.sqrt_zero, zero_mul]
      · have hA_pos : 0 < ∫ y : E, a_fn y ^ 2 := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        set t₀ : ℝ := (∫ y : E, a_fn y * b_fn y) / (∫ y : E, a_fn y ^ 2)
        have hquad : 0 ≤ ∫ y : E, (t₀ * a_fn y - b_fn y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hexp_fn : (fun y : E ↦ (t₀ * a_fn y - b_fn y) ^ 2) =
            fun y ↦ t₀ ^ 2 * a_fn y ^ 2 - 2 * t₀ * (a_fn y * b_fn y) + b_fn y ^ 2 := by
          ext y; ring
        have hi1 : Integrable (fun y : E ↦ t₀ ^ 2 * a_fn y ^ 2 - 2 * t₀ * (a_fn y * b_fn y))
            volume :=
          (hi_val.const_mul (t₀ ^ 2)).sub (hmul_int.const_mul (2 * t₀))
        rw [hexp_fn, integral_add hi1 hb_sq_int, integral_sub (hi_val.const_mul _)
          (hmul_int.const_mul _), integral_const_mul, integral_const_mul] at hquad
        have hsq_le : (∫ y : E, a_fn y * b_fn y) ^ 2 ≤
            (∫ y : E, a_fn y ^ 2) * (∫ y : E, b_fn y ^ 2) := by
          have h1 : 0 ≤ (∫ y : E, a_fn y ^ 2) * (t₀ ^ 2 * (∫ y : E, a_fn y ^ 2) -
              2 * t₀ * (∫ y : E, a_fn y * b_fn y) + ∫ y : E, b_fn y ^ 2) :=
            mul_nonneg hA_nn hquad
          have h2 : (∫ y : E, a_fn y ^ 2) * t₀ = ∫ y : E, a_fn y * b_fn y :=
            mul_div_cancel₀ _ hA_pos.ne'
          nlinarith [h1, h2]
        exact (Real.le_sqrt_of_sq_le (by
          calc (∫ y : E, a_fn y * b_fn y) ^ 2 ≤ (∫ y : E, a_fn y ^ 2) * (∫ y : E, b_fn y ^ 2) :=
              hsq_le
            _ = (√(∫ y : E, a_fn y ^ 2)) ^ 2 * (√(∫ y : E, b_fn y ^ 2)) ^ 2 := by
              rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
            _ = (√(∫ y : E, a_fn y ^ 2) * √(∫ y : E, b_fn y ^ 2)) ^ 2 := by ring)).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsqrt_sq : √(∫ y : E, b_fn y ^ 2) = √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) := by
      rw [← hsum_int]
      refine congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsqrt_sq] at hcs
    calc ∫ y : E, F y = 2 * ∫ y : E, a_fn y * b_fn y := by
          dsimp [F, a_fn, b_fn]; rw [integral_const_mul]
      _ ≤ 2 * (√(∫ y : E, ‖φ y‖ ^ 2) * √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 2 * √(∫ y : E, ‖φ y‖ ^ 2) * √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) := by ring
  have hμs_pos : 0 < μs.real Set.univ := by
    dsimp [μs]
    rw [Measure.toSphere_real_apply_univ]
    have hball : 0 < (volume : Measure E).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (by exact_mod_cast hdim_pos) hball
  have hdiv : r ^ n1 * ‖φ x‖ ^ 2 ≤
      (2 / μs.real Set.univ) * √(∫ y : E, ‖φ y‖ ^ 2) *
        √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) := by
    have h1 := (le_div_iff₀' hμs_pos).mpr (hsph_le.trans hCS)
    linarith [show (2 * √(∫ y : E, ‖φ y‖ ^ 2) * √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2)) /
        μs.real Set.univ = (2 / μs.real Set.univ) * √(∫ y : E, ‖φ y‖ ^ 2) *
        √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) by ring]
  have hr_half : (r ^ n1 * ‖φ x‖ ^ 2) = (r ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * ‖φ x‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast r n1, hn1_cast,
      ← Real.rpow_two (r ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)), ← Real.rpow_mul hx_pos.le]
    congr 2; ring
  have hrhs_sq : (2 / μs.real Set.univ) * √(∫ y : E, ‖φ y‖ ^ 2) *
      √(∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) =
      (straussRadialConst E * (∫ y : E, ‖φ y‖ ^ 2) ^ (1 / 4 : ℝ) *
        (∑ i : ι, ∫ y : E, ‖fderiv ℝ φ y (b i)‖ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, straussRadialConst_def, Real.sq_sqrt (div_pos two_pos hμs_pos).le]
    have h4 (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 4 : ℝ)) ^ 2 = √a := by
      rw [← Real.rpow_two, ← Real.rpow_mul ha, Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [h4 _ (integral_nonneg fun _ ↦ sq_nonneg _),
      h4 _ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hr_half, hrhs_sq] at hdiv
  refine le_of_sq_le_sq hdiv ?_
  exact mul_nonneg (mul_nonneg (straussRadialConst_pos E hdim_pos).le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _)

end C1Pointwise

section H1Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Radiality predicate on `H^{1}(E, ℂ)`: almost-everywhere invariance under all linear
isometries `Q : E ≃ₗᵢ[ℝ] E`. -/
def IsRadialH1 (u : H^{1}(E, ℂ)) : Prop :=
  ∀ Q : E ≃ₗᵢ[ℝ] E,
    (fun x ↦ sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u (Q x)) =ᵐ[volume]
      sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u

/-- Definitional unfolding of `PaperLib.Analysis.Sobolev.IsRadialH1`. -/
theorem isRadialH1_def (u : H^{1}(E, ℂ)) :
    IsRadialH1 u ↔
      ∀ Q : E ≃ₗᵢ[ℝ] E,
        (fun x ↦ sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u (Q x)) =ᵐ[volume]
          sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u := by
  rw [IsRadialH1]

private lemma isRadialH1_iff_compMeasurePreserving (u : H^{1}(E, ℂ)) :
    IsRadialH1 u ↔
      ∀ Q : E ≃ₗᵢ[ℝ] E,
        Lp.compMeasurePreserving Q Q.measurePreserving
            (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) =
          sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u := by
  refine forall_congr' fun Q ↦ ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)
      Q.measurePreserving).trans h
  · exact (Lp.coeFn_compMeasurePreserving (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)
      Q.measurePreserving).symm.trans (by rw [h])

/-- `0 : H^{1}(E, ℂ)` is radial. -/
theorem isRadialH1_zero : IsRadialH1 (0 : H^{1}(E, ℂ)) := by
  rw [isRadialH1_iff_compMeasurePreserving]
  intro Q; simp

/-- Radiality in `H^{1}(E, ℂ)` is closed under addition. -/
theorem IsRadialH1.add {u v : H^{1}(E, ℂ)} (hu : IsRadialH1 u) (hv : IsRadialH1 v) :
    IsRadialH1 (u + v) := by
  rw [isRadialH1_iff_compMeasurePreserving] at hu hv ⊢
  intro Q; simp [hu Q, hv Q]

/-- Radiality in `H^{1}(E, ℂ)` is closed under negation. -/
theorem IsRadialH1.neg {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) : IsRadialH1 (-u) := by
  rw [isRadialH1_iff_compMeasurePreserving] at hu ⊢
  intro Q; simp [hu Q]

/-- Radiality in `H^{1}(E, ℂ)` is closed under subtraction. -/
theorem IsRadialH1.sub {u v : H^{1}(E, ℂ)} (hu : IsRadialH1 u) (hv : IsRadialH1 v) :
    IsRadialH1 (u - v) := by
  rw [isRadialH1_iff_compMeasurePreserving] at hu hv ⊢
  intro Q; simp [hu Q, hv Q]

/-- Radiality in `H^{1}(E, ℂ)` is closed under complex scalar multiplication. -/
theorem IsRadialH1.smul (c : ℂ) {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) :
    IsRadialH1 (c • u) := by
  rw [isRadialH1_iff_compMeasurePreserving] at hu ⊢
  intro Q
  rw [map_smul, show Lp.compMeasurePreserving Q Q.measurePreserving
      (c • sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) =
      c • Lp.compMeasurePreserving Q Q.measurePreserving
        (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) from
    (Lp.compMeasurePreservingₗ ℂ Q Q.measurePreserving).map_smul c _, hu Q]

/-- The radial subspace `{u : H^{1}(E, ℂ) | IsRadialH1 u}` is closed in `H^{1}(E, ℂ)`. -/
theorem isClosed_isRadialH1 : IsClosed {u : H^{1}(E, ℂ) | IsRadialH1 u} := by
  have heq : {u : H^{1}(E, ℂ) | IsRadialH1 u} =
      ⋂ Q : E ≃ₗᵢ[ℝ] E,
        {u : H^{1}(E, ℂ) |
          Lp.compMeasurePreserving Q Q.measurePreserving
              (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) =
            sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u} := by
    ext u; simp [isRadialH1_iff_compMeasurePreserving]
  rw [heq]
  refine isClosed_iInter fun Q ↦ isClosed_eq ?_
    (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)).continuous
  exact (Lp.isometry_compMeasurePreserving Q.measurePreserving).continuous.comp
    (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)).continuous

/-- Any `H^{1}(E, ℂ)` element agreeing almost everywhere with a radial function is radial. -/
theorem isRadialH1_of_ae_radial {u : H^{1}(E, ℂ)} {f : E → ℂ}
    (hu : (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u : E → ℂ) =ᵐ[volume] f)
    (hf : f.IsRadial) : IsRadialH1 u := by
  intro Q
  have hcomp :
      (fun x ↦ sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u (Q x)) =ᵐ[volume]
        fun x ↦ f (Q x) :=
    Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu
  have hrad : (fun x ↦ f (Q x)) =ᵐ[volume] f :=
    Filter.Eventually.of_forall fun x ↦
      congrFun ((Function.isRadial_iff_comp_linearIsometryEquiv f).mp hf Q) x
  exact hcomp.trans (hrad.trans hu.symm)

/-- The canonical `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)` inclusion preserves the `L²` value map. -/
theorem sobolevToLp2_inclusion_one_two (u : H^{2}(E, ℂ)) :
    sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
        (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) =
      sobolevH2Value u := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    toDistr_sobolevToLp2, BesselPotentialSpace.toDistr_inclusion, toDistr_sobolevH2Value]

/-- The canonical `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)` inclusion preserves first-order directional
derivatives in `L²(E, ℂ)`. -/
theorem toLp_lineDerivH_one_inclusion_one_two (v : E) (u : H^{2}(E, ℂ)) :
    (lineDerivH ℂ 1 v
        (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)).toLp =
      sobolevH2Partial v u := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  have hb0 : TemperedDistribution.besselPotential E ℂ ((1 : ℝ) - 1) =
      ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
    rw [show (1 : ℝ) - 1 = 0 by norm_num, TemperedDistribution.besselPotential_zero]
  rw [← (lineDerivH ℂ 1 v
      (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)).bessel_toDistr_eq_toLp,
    hb0, ContinuousLinearMap.id_apply, toDistr_lineDerivH,
    BesselPotentialSpace.toDistr_inclusion, toDistr_sobolevH2Partial]

/-- Radiality in `H^{2}(E, ℂ)` implies radiality under `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)`. -/
theorem IsRadialH2.isRadialH1 {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) :
    IsRadialH1 (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) := by
  rw [isRadialH1_def]
  intro Q
  simpa only [sobolevToLp2_inclusion_one_two] using (isRadialH2_def u).1 hu Q

end H1Radial

section H1Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma sum_sq_norm_basis_eq_basis {ι : Type*} [Fintype ι]
    (b₁ b₂ : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℂ) :
    ∑ i : ι, ‖L (b₁ i)‖ ^ 2 = ∑ j : ι, ‖L (b₂ j)‖ ^ 2 := by
  let g_re : E := (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp L)
  let g_im : E := (InnerProductSpace.toDual ℝ E).symm (Complex.imCLM.comp L)
  have hL (v : E) : ‖L v‖ ^ 2 = ⟪v, g_re⟫_ℝ ^ 2 + ⟪v, g_im⟫_ℝ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ⟪v, g_re⟫_ℝ = (L v).re := by
      dsimp [g_re]; rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
    have him : ⟪v, g_im⟫_ℝ = (L v).im := by
      dsimp [g_im]; rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
    rw [hre, him]; ring
  simp_rw [hL, Finset.sum_add_distrib]
  have h1 := b₁.sum_sq_inner_right g_re
  have h2 := b₂.sum_sq_inner_right g_re
  have h3 := b₁.sum_sq_inner_right g_im
  have h4 := b₂.sum_sq_inner_right g_im
  linarith

private lemma lintegral_norm_sq_avg_sub_le {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (act : α → E ≃ₗᵢ[ℝ] E) (hact : Continuous (fun p : α × E ↦ act p.1 p.2))
    {φ_avg ψ_f u_f : E → ℂ} (hψ : Continuous ψ_f) (hu : Measurable u_f)
    (hu_inv : ∀ a : α, (fun x ↦ u_f (act a x)) =ᵐ[volume] u_f)
    (havg : ∀ x, φ_avg x = ∫ a : α, ψ_f (act a x) ∂μ) :
    ∫⁻ x : E, ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ∂volume ≤
      ∫⁻ y : E, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume := by
  have hmeas_eq : MeasurableSet {p : α × E | u_f (act p.1 p.2) = u_f p.2} :=
    measurableSet_eq_fun (hu.comp hact.measurable) (hu.comp measurable_snd)
  have hswap : ∀ᵐ x ∂(volume : Measure E), ∀ᵐ a ∂μ, u_f (act a x) = u_f x :=
    (Measure.ae_ae_comm hmeas_eq).mp (Eventually.of_forall hu_inv)
  have hpt : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ≤
      ∫⁻ a : α, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂μ := by
    filter_upwards [hswap] with x hx
    have hcont : Continuous (fun a : α ↦ ψ_f (act a x)) :=
      hψ.comp (hact.comp (continuous_id.prodMk continuous_const))
    have hint : Integrable _ μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub : φ_avg x - u_f x = ∫ a : α, (ψ_f (act a x) - u_f x) ∂μ := by
      rw [havg x, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    let hn : α → ℝ := fun a ↦ ‖ψ_f (act a x) - u_f x‖
    have hnc : Continuous hn := (hcont.sub continuous_const).norm
    have hi1 : Integrable hn μ :=
      hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun a : α ↦ hn a ^ 2) μ :=
      (hnc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set c : ℝ := ∫ a : α, hn a ∂μ
    have hsub_i : Integrable (fun a ↦ hn a ^ 2 - 2 * c * hn a) μ := hi2.sub (hi1.const_mul (2 * c))
    have hnn : 0 ≤ ∫ a : α, (hn a - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun a : α ↦ (hn a - c) ^ 2) = fun a ↦ (hn a ^ 2 - 2 * c * hn a) + c ^ 2 by
      ext a; ring, integral_add hsub_i (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn
    have hsq : ‖φ_avg x - u_f x‖ ^ 2 ≤ ∫ a : α, hn a ^ 2 ∂μ :=
      (pow_le_pow_left₀ (norm_nonneg _) (hsub ▸ norm_integral_le_integral_norm _) 2).trans
        (by dsimp only [c] at hnn ⊢; nlinarith)
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (hx.mono fun a ha ↦ by dsimp only [hn]; rw [← ha])
  have hact' : Measurable (fun p : E × α ↦ act p.2 p.1) := hact.measurable.comp measurable_swap
  calc ∫⁻ x, ENNReal.ofReal (‖φ_avg x - u_f x‖ ^ 2) ∂volume
      ≤ ∫⁻ x, ∫⁻ a : α, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂μ ∂volume :=
        lintegral_mono_ae hpt
    _ = ∫⁻ a : α, ∫⁻ x, ENNReal.ofReal (‖ψ_f (act a x) - u_f (act a x)‖ ^ 2) ∂volume ∂μ :=
        lintegral_lintegral_swap (((hψ.measurable.comp hact').sub (hu.comp hact')).norm.pow_const
          2).ennreal_ofReal.aemeasurable
    _ = ∫⁻ a : α, ∫⁻ y, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume ∂μ :=
        lintegral_congr fun a ↦ (act a).measurePreserving.lintegral_comp_emb
          (act a).toHomeomorph.measurableEmbedding (fun y ↦ ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2))
    _ = ∫⁻ y, ENNReal.ofReal (‖ψ_f y - u_f y‖ ^ 2) ∂volume := by simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma haarAvg_c1_of_group {On : Type*} [Group On] [TopologicalSpace On] [CompactSpace On]
    [IsTopologicalGroup On] [MeasurableSpace On] [BorelSpace On] (haarOn : Measure On)
    [IsProbabilityMeasure haarOn] [haarOn.IsMulLeftInvariant]
    (oEquiv : On → (E ≃ₗᵢ[ℝ] E))
    (ho_mul : ∀ U V : On, ∀ x : E, oEquiv (U * V) x = oEquiv U (oEquiv V x))
    (ho_surj : Function.Surjective oEquiv)
    (hclm_inv : Continuous (fun U : On ↦ (oEquiv U⁻¹ : E →L[ℝ] E)))
    (hact_inv : Continuous (fun p : On × E ↦ oEquiv p.1⁻¹ p.2))
    (ψ : 𝓢(E, ℂ)) (hψ_supp : HasCompactSupport (ψ : E → ℂ)) :
    let φ : E → ℂ := fun x ↦ ∫ U : On, ψ (oEquiv U⁻¹ x) ∂haarOn
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ Q : E ≃ₗᵢ[ℝ] E, ∀ x, φ (Q x) = φ x) ∧
      ∀ x : E, ∀ v : E,
        fderiv ℝ φ x v =
          ∫ U : On, fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ v) ∂haarOn := by
  intro φ
  have hφ_rad (Q : E ≃ₗᵢ[ℝ] E) (x : E) : φ (Q x) = φ x := by
    obtain ⟨V, rfl⟩ := ho_surj Q
    have hrew (U : On) : ψ (oEquiv U⁻¹ (oEquiv V x)) = ψ (oEquiv (V⁻¹ * U)⁻¹ x) := by
      rw [← ho_mul, mul_inv_rev, inv_inv]
    dsimp [φ]; simp_rw [hrew]
    exact MeasureTheory.integral_mul_left_eq_self (fun U : On ↦ ψ (oEquiv U⁻¹ x)) V⁻¹
  have hφ_supp : HasCompactSupport φ := by
    obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : E)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hlt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hnot
    have hz : ∀ U : On, ψ (oEquiv U⁻¹ x) = 0 := fun U ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hlt.not_ge (by simpa [mem_closedBall_zero_iff] using hR hm)
    exact hx (by simp [φ, hz])
  have hψ_c1 : ContDiff ℝ 1 (ψ : E → ℂ) := ψ.smooth 1
  obtain ⟨B, hB⟩ := (hψ_c1.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hψ_supp.fderiv ℝ).norm
  have hF'c (y : E) : Continuous (fun U : On ↦
      (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ y)).comp (oEquiv U⁻¹ : E →L[ℝ] E)) :=
    ((hψ_c1.continuous_fderiv one_ne_zero).comp
      (hact_inv.comp (continuous_id.prodMk continuous_const))).clm_comp hclm_inv
  have hdom (U : On) (y : E) :
      ‖(fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ y)).comp (oEquiv U⁻¹ : E →L[ℝ] E)‖ ≤ max B 0 :=
    ((fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ y)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (oEquiv U⁻¹).toLinearIsometry.norm_toContinuousLinearMap_le).trans
        ((hB ⟨oEquiv U⁻¹ y, rfl⟩).trans (le_max_left _ _)))
  have hfd_int (x : E) : HasFDerivAt φ
      (∫ U : On, (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x)).comp (oEquiv U⁻¹ : E →L[ℝ] E) ∂haarOn)
      x := by
    have hFc (y : E) : Continuous (fun U : On ↦ ψ (oEquiv U⁻¹ y)) :=
      ψ.continuous.comp (hact_inv.comp (continuous_id.prodMk continuous_const))
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := haarOn)
      (F := fun y U ↦ ψ (oEquiv U⁻¹ y))
      (F' := fun y U ↦ (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ y)).comp (oEquiv U⁻¹ : E →L[ℝ] E))
      (bound := fun _ ↦ max B 0) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun y ↦ (hFc y).aestronglyMeasurable)
      ((hFc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hF'c x).aestronglyMeasurable (Eventually.of_forall fun U y _ ↦ hdom U y)
      (integrable_const _) (Eventually.of_forall fun U y _ ↦
        ((hψ_c1.differentiable one_ne_zero _).hasFDerivAt).comp y
          (oEquiv U⁻¹ : E →L[ℝ] E).hasFDerivAt)
  have hφ_cd : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfd_int x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (hfd_int x).fderiv]
    refine continuous_of_dominated (bound := fun _ ↦ max B 0)
      (fun x ↦ (hF'c x).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun U ↦ hdom U x)
      (integrable_const _)
      (Eventually.of_forall fun U ↦
        ((hψ_c1.continuous_fderiv one_ne_zero).comp (oEquiv U⁻¹).continuous).clm_comp_const
          (oEquiv U⁻¹ : E →L[ℝ] E))
  have h_ev (x v : E) :
      fderiv ℝ φ x v =
        ∫ U : On, fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ v) ∂haarOn := by
    rw [(hfd_int x).fderiv]
    change ContinuousLinearMap.apply ℝ ℂ v
      (∫ U : On, (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x)).comp (oEquiv U⁻¹ : E →L[ℝ] E) ∂haarOn) = _
    rw [← (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm
      ((hF'c x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rfl
  exact ⟨hφ_cd, hφ_supp, hφ_rad, h_ev⟩

private lemma haarAvg_grad_le_of_group {On : Type*} [Group On] [TopologicalSpace On]
    [CompactSpace On] [MeasurableSpace On] [BorelSpace On]
    (haarOn : Measure On) [IsProbabilityMeasure haarOn]
    (oEquiv : On → (E ≃ₗᵢ[ℝ] E))
    (hclm_inv : Continuous (fun U : On ↦ (oEquiv U⁻¹ : E →L[ℝ] E)))
    (hact_inv : Continuous (fun p : On × E ↦ oEquiv p.1⁻¹ p.2))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ψ : 𝓢(E, ℂ)) {φ : E → ℂ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (h_ev : ∀ x v : E, fderiv ℝ φ x v =
      ∫ U : On, fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ v) ∂haarOn) :
    ∑ i : ι, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2 ≤
      ∑ i : ι, ∫ y : E, ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2 := by
  have hψ_c1 : ContDiff ℝ 1 (ψ : E → ℂ) := ψ.smooth 1
  have hL_cont (x : E) : Continuous fun U : On ↦
      (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x)).comp (oEquiv U⁻¹ : E →L[ℝ] E) :=
    ((hψ_c1.continuous_fderiv one_ne_zero).comp
      (hact_inv.comp (continuous_id.prodMk continuous_const))).clm_comp hclm_inv
  have hprob_sq {g : On → ℂ} (hg : Continuous g) :
      ‖∫ U : On, g U ∂haarOn‖ ^ 2 ≤ ∫ U : On, ‖g U‖ ^ 2 ∂haarOn := by
    have hi1 : Integrable (fun U : On ↦ ‖g U‖) haarOn :=
      hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U : On ↦ ‖g U‖ ^ 2) haarOn :=
      (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set c : ℝ := ∫ U : On, ‖g U‖ ∂haarOn
    have hnn : 0 ≤ ∫ U : On, (‖g U‖ - c) ^ 2 ∂haarOn := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_i : Integrable (fun U : On ↦ ‖g U‖ ^ 2 - 2 * c * ‖g U‖) haarOn :=
      hi2.sub (hi1.const_mul (2 * c))
    rw [show (fun U : On ↦ (‖g U‖ - c) ^ 2) = fun U ↦ (‖g U‖ ^ 2 - 2 * c * ‖g U‖) + c ^ 2 by
      ext U; ring, integral_add hsub_i (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (by dsimp only [c] at hnn ⊢; nlinarith)
  let G_grad : E → ℝ := fun y ↦ ∑ i : ι, ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2
  have hG_cont : Continuous G_grad := by
    have _ : Continuous (fderiv ℝ (ψ : E → ℂ)) := hψ_c1.continuous_fderiv one_ne_zero
    dsimp only [G_grad]
    fun_prop
  have h_pt (x : E) : ∑ i : ι, ‖fderiv ℝ φ x (b i)‖ ^ 2 ≤
      ∫ U : On, G_grad (oEquiv U⁻¹ x) ∂haarOn := by
    have hg_cont (i : ι) :
        Continuous fun U : On ↦ fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ (b i)) :=
      (ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp (hL_cont x)
    have h_sq_le (i : ι) : ‖fderiv ℝ φ x (b i)‖ ^ 2 ≤
        ∫ U : On, ‖fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ (b i))‖ ^ 2 ∂haarOn := by
      rw [h_ev x (b i)]
      exact hprob_sq (hg_cont i)
    have h_sum_int :
        ∑ i : ι, ∫ U : On,
          ‖fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ (b i))‖ ^ 2 ∂haarOn =
        ∫ U : On, G_grad (oEquiv U⁻¹ x) ∂haarOn := by
      rw [← integral_finsetSum (s := Finset.univ)
        (f := fun i U ↦ ‖fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x) (oEquiv U⁻¹ (b i))‖ ^ 2)
        fun i _ ↦ ((hg_cont i).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine integral_congr_ae (.of_forall fun U ↦ ?_)
      dsimp only [G_grad]
      have hbas := sum_sq_norm_basis_eq_basis (b.map (oEquiv U⁻¹)) b
        (fderiv ℝ (ψ : E → ℂ) (oEquiv U⁻¹ x))
      simpa only [OrthonormalBasis.map_apply] using hbas
    exact (Finset.sum_le_sum fun i _ ↦ h_sq_le i).trans_eq h_sum_int
  have hint_phi_i (i : ι) : Integrable (fun x : E ↦ ‖fderiv ℝ φ x (b i)‖ ^ 2) volume :=
    ((((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
      ).integrable_of_hasCompactSupport (hφ_supp.mono' fun x hx ↦ by
        rw [Function.mem_support] at hx
        by_contra hx0
        have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx0
        have hfd0 : fderiv ℝ φ x = 0 := by rw [h0.fderiv_eq]; simp
        exact hx (by simp [hfd0]))
  have hint_psi_i (i : ι) :
      Integrable (fun y : E ↦ ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2) volume := by
    have heq : (fun y : E ↦ ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2) =
        fun y ↦ ‖(∂_{b i} ψ) y‖ ^ 2 := by
      ext y; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [heq]
    exact ((∂_{b i} ψ).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hint_phi : Integrable (fun x : E ↦ ∑ i : ι, ‖fderiv ℝ φ x (b i)‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_phi_i i
  have hint_G : Integrable G_grad volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_psi_i i
  have hact' : Measurable (fun p : E × On ↦ oEquiv p.2⁻¹ p.1) :=
    hact_inv.measurable.comp measurable_swap
  have hlint : ∫⁻ x : E, ENNReal.ofReal (∑ i : ι, ‖fderiv ℝ φ x (b i)‖ ^ 2) ∂volume ≤
      ∫⁻ y : E, ENNReal.ofReal (G_grad y) ∂volume := by
    have h_pt' : ∀ x : E, ENNReal.ofReal (∑ i : ι, ‖fderiv ℝ φ x (b i)‖ ^ 2) ≤
        ∫⁻ U : On, ENNReal.ofReal (G_grad (oEquiv U⁻¹ x)) ∂haarOn := fun x ↦ by
      have hiU : Integrable (fun U : On ↦ G_grad (oEquiv U⁻¹ x)) haarOn :=
        (hG_cont.comp (hact_inv.comp (continuous_id.prodMk continuous_const))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine (ENNReal.ofReal_le_ofReal (h_pt x)).trans_eq ?_
      exact ofReal_integral_eq_lintegral_ofReal hiU
        (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∫⁻ x : E, ENNReal.ofReal (∑ i : ι, ‖fderiv ℝ φ x (b i)‖ ^ 2) ∂volume
        ≤ ∫⁻ x : E, ∫⁻ U : On, ENNReal.ofReal (G_grad (oEquiv U⁻¹ x)) ∂haarOn ∂volume :=
          lintegral_mono h_pt'
      _ = ∫⁻ U : On, ∫⁻ x : E, ENNReal.ofReal (G_grad (oEquiv U⁻¹ x)) ∂volume ∂haarOn :=
          lintegral_lintegral_swap
            ((hG_cont.measurable.comp hact').ennreal_ofReal.aemeasurable)
      _ = ∫⁻ U : On, ∫⁻ y : E, ENNReal.ofReal (G_grad y) ∂volume ∂haarOn :=
          lintegral_congr fun U ↦ (oEquiv U⁻¹).measurePreserving.lintegral_comp_emb
            (oEquiv U⁻¹).toHomeomorph.measurableEmbedding (fun y ↦ ENNReal.ofReal (G_grad y))
      _ = ∫⁻ y : E, ENNReal.ofReal (G_grad y) ∂volume := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint_phi
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint_G
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hlint
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 hlint
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_phi_i i] at hreal
  have hG_sum : ∫ y : E, G_grad y = ∑ i : ι, ∫ y : E, ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2 :=
    integral_finsetSum Finset.univ fun i _ ↦ hint_psi_i i
  exact hreal.trans_eq hG_sum

private lemma exists_radial_c1_compactSupport_approx (hdim : 0 < Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : E → ℂ), ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ Q : E ≃ₗᵢ[ℝ] E, ∀ x, φ (Q x) = φ x) ∧
      √(∫ x : E, ‖φ x - sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ^ 2) < ε ∧
      (∫ x : E, ‖φ x‖ ^ 2) ≤
        (‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ + ε) ^ 2 ∧
      (∑ i : ι, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2) ≤
        (√(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2) + ε) ^ 2 := by
  classical
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let b₀ := stdOrthonormalBasis ℝ E
  let On := Matrix.unitaryGroup (Fin (Module.finrank ℝ E)) ℝ
  let oEquiv : On → (E ≃ₗᵢ[ℝ] E) := fun U ↦
    (b₀.repr.trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)).trans b₀.repr.symm
  have ho_mul (U V : On) (x : E) : oEquiv (U * V) x = oEquiv U (oEquiv V x) := by
    dsimp [oEquiv]; simp
  have ho_surj : Function.Surjective oEquiv := fun Q ↦ by
    let Q' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (b₀.repr.symm.trans Q).trans b₀.repr
    obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective Q'
    refine ⟨U, LinearIsometryEquiv.ext fun x ↦ ?_⟩
    change b₀.repr.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv U (b₀.repr x)) = Q x
    rw [hU]
    simp [Q']
  let _ : MeasurableSpace On := borel On
  let _ : BorelSpace On := ⟨rfl⟩
  let haarOn : Measure On := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have _ : IsProbabilityMeasure haarOn := ⟨Measure.haarMeasure_self⟩
  have _ : haarOn.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  have hclm_pos : Continuous (fun U : On ↦ (oEquiv U : E →L[ℝ] E)) := by
    let F_E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    have hc1 : Continuous (fun U : On ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv U :
        F_E →L[ℝ] F_E)) :=
      Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv
    exact (continuous_const (y := (b₀.repr.symm : F_E →L[ℝ] E))).clm_comp
      (hc1.clm_comp (continuous_const (y := (b₀.repr : E →L[ℝ] F_E))))
  have hclm_inv : Continuous (fun U : On ↦ (oEquiv U⁻¹ : E →L[ℝ] E)) :=
    hclm_pos.comp continuous_inv
  have hact_inv : Continuous (fun p : On × E ↦ oEquiv p.1⁻¹ p.2) :=
    (hclm_inv.comp continuous_fst).clm_apply continuous_snd
  let T : 𝓢(E, ℂ) →L[ℂ] H^{1}(E, ℂ) :=
    SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) 1 2
  have hT_dense : Dense (T '' {ψ : 𝓢(E, ℂ) | HasCompactSupport (ψ : E → ℂ)}) := by
    rw [dense_iff_closure_eq]
    have h1 :
        T '' Set.univ ⊆ closure (T '' {ψ : 𝓢(E, ℂ) | HasCompactSupport (ψ : E → ℂ)}) := by
      rw [← (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℂ)).closure_eq]
      exact image_closure_subset_closure_image T.continuous
    rw [Set.image_univ] at h1
    exact Set.univ_subset_iff.1 ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E)
      (F := ℂ) (p := 2) 1 ENNReal.ofNat_ne_top).closure_eq ▸ closure_minimal h1 isClosed_closure)
  let δ : ℝ := ε / max 1 (2 * Real.pi)
  have hδ : 0 < δ := by positivity
  have hc_ball : (u ∈ closure (T '' {ψ : 𝓢(E, ℂ) | HasCompactSupport (ψ : E → ℂ)})) := by
    rw [hT_dense.closure_eq]; exact Set.mem_univ u
  obtain ⟨_, ⟨ψ, hψ_supp, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hc_ball δ hδ
  rw [dist_comm, dist_eq_norm] at hdist
  let val : H^{1}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
  have hval_ψ : val (T ψ) = ψ.toLp 2 volume := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    dsimp [val]
    rw [toDistr_sobolevToLp2, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      Lp.toTemperedDistribution_toLp_eq]
  have hpart_ψ (i : ι) : (lineDerivH ℂ 1 (b i) (T ψ)).toLp = (∂_{b i} ψ).toLp 2 volume := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    have hb0 : TemperedDistribution.besselPotential E ℂ ((1 : ℝ) - 1) =
        ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
      rw [show (1 : ℝ) - 1 = 0 by norm_num, TemperedDistribution.besselPotential_zero]
    rw [← (lineDerivH ℂ 1 (b i) (T ψ)).bessel_toDistr_eq_toLp, hb0,
      ContinuousLinearMap.id_apply, toDistr_lineDerivH,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
    simpa using TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (μ := volume) ψ (b i)
  let φ : E → ℂ := fun x ↦ ∫ U : On, ψ (oEquiv U⁻¹ x) ∂haarOn
  obtain ⟨hφ_cd, hφ_supp, hφ_rad, h_ev⟩ :=
    haarAvg_c1_of_group haarOn oEquiv ho_mul ho_surj hclm_inv hact_inv ψ hψ_supp
  have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  let φ_Lp : Lp ℂ 2 volume := hφ_mem.toLp φ
  have h_sub_ae : ((φ_Lp - val u : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun x ↦ φ x - val u x := by
    filter_upwards [Lp.coeFn_sub φ_Lp (val u), hφ_mem.coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have h_psi_sub_ae : (val (T ψ - u) : E → ℂ) =ᵐ[volume]
      fun x ↦ (ψ : E → ℂ) x - val u x := by
    filter_upwards [Lp.coeFn_sub (val (T ψ)) (val u),
      ψ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [map_sub, hx1, Pi.sub_apply, hval_ψ, hx2]
  have hint_sub : Integrable (fun x : E ↦ ‖φ x - val u x‖ ^ 2) volume :=
    ((Lp.memLp (φ_Lp - val u)).integrable_norm_pow two_ne_zero).congr
      (h_sub_ae.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  have hint_psi_sub : Integrable (fun y : E ↦ ‖(ψ : E → ℂ) y - val u y‖ ^ 2) volume :=
    ((Lp.memLp (val (T ψ - u))).integrable_norm_pow two_ne_zero).congr
      (h_psi_sub_ae.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  have h_diff_lt : √(∫ x : E, ‖φ x - val u x‖ ^ 2) < ε := by
    have hlint := lintegral_norm_sq_avg_sub_le (μ := haarOn) (fun U ↦ oEquiv U⁻¹) hact_inv
      ψ.continuous (Lp.stronglyMeasurable (val u)).measurable
      (fun U ↦ (isRadialH1_def u).1 hu (oEquiv U⁻¹)) (fun _ ↦ rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_psi_sub (.of_forall fun _ ↦ sq_nonneg _)] at hlint
    have hsq_le : ∫ x : E, ‖φ x - val u x‖ ^ 2 ≤
        ∫ y : E, ‖(ψ : E → ℂ) y - val u y‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hlint
    have hpsi_sq : ∫ y : E, ‖(ψ : E → ℂ) y - val u y‖ ^ 2 =
        ‖val (T ψ - u)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (h_psi_sub_ae.symm.mono fun _ hy ↦ congrArg (‖·‖ ^ 2) hy)
    have h_norm_lt : ‖val (T ψ - u)‖ < ε :=
      (norm_sobolevToLp2_le zero_le_one (T ψ - u)).trans_lt (hdist.trans_le
        (div_le_self hε.le (le_max_left _ _)))
    have hsq_lt : ∫ x : E, ‖φ x - val u x‖ ^ 2 < ε ^ 2 := by
      calc ∫ x : E, ‖φ x - val u x‖ ^ 2
          ≤ ‖val (T ψ - u)‖ ^ 2 := hsq_le.trans_eq hpsi_sq
        _ < ε ^ 2 := pow_lt_pow_left₀ h_norm_lt (norm_nonneg _) two_ne_zero
    calc √(∫ x : E, ‖φ x - val u x‖ ^ 2)
        < √(ε ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hsq_lt
      _ = ε := Real.sqrt_sq hε.le
  have h_l2_le : ∫ x : E, ‖φ x‖ ^ 2 ≤ (‖val u‖ + ε) ^ 2 := by
    have h_phi_sq : ‖φ_Lp‖ ^ 2 = ∫ x : E, ‖φ x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hφ_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
    have h_sub_sq : ‖φ_Lp - val u‖ ^ 2 = ∫ x : E, ‖φ x - val u x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (h_sub_ae.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
    have h_sub_lt : ‖φ_Lp - val u‖ < ε := by
      rw [← Real.sqrt_sq (norm_nonneg _), h_sub_sq]
      exact h_diff_lt
    have h_tri : ‖φ_Lp‖ ≤ ‖val u‖ + ε := by
      calc ‖φ_Lp‖ = ‖val u + (φ_Lp - val u)‖ := by rw [add_sub_cancel]
        _ ≤ ‖val u‖ + ‖φ_Lp - val u‖ := norm_add_le _ _
        _ ≤ ‖val u‖ + ε := by linarith
    rw [← h_phi_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h_tri 2
  let d1 (i : ι) : H^{1}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    ((BesselPotentialSpace.toLpₗᵢ E ℂ (1 - 1) 2).toContinuousLinearEquiv :
        H^{1 - 1}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
      lineDerivH ℂ 1 (b i)
  have hd1_apply (i : ι) (w : H^{1}(E, ℂ)) : d1 i w = (lineDerivH ℂ 1 (b i) w).toLp := by
    dsimp [d1]; rw [BesselPotentialSpace.toLpₗᵢ_apply]
  have h_grad_le : ∑ i : ι, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2 ≤
      (√(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2) + ε) ^ 2 := by
    have h_avg_int_le :=
      haarAvg_grad_le_of_group haarOn oEquiv hclm_inv hact_inv b ψ hφ_cd hφ_supp h_ev
    have h_psi_norm (i : ι) :
        ∫ y : E, ‖fderiv ℝ (ψ : E → ℂ) y (b i)‖ ^ 2 = ‖d1 i (T ψ)‖ ^ 2 := by
      rw [hd1_apply, ← Lp.integral_norm_sq_eq_norm_sq, hpart_ψ i]
      refine integral_congr_ae ?_
      filter_upwards [(∂_{b i} ψ).coeFn_toLp 2 volume] with y hy
      rw [hy, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hgrad_diff_le : √(∑ i : ι, ‖d1 i (T ψ - u)‖ ^ 2) ≤ ε := by
      have hplanch := norm_sq_eq_sobolevToLp2_add_sum_lineDerivH b (T ψ - u)
      have hsum_le : (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : ι, ‖(lineDerivH ℂ 1 (b i) (T ψ - u)).toLp‖ ^ 2 ≤ ‖T ψ - u‖ ^ 2 := by
        linarith [sq_nonneg ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) (T ψ - u)‖]
      have h4 : ∑ i : ι, ‖d1 i (T ψ - u)‖ ^ 2 ≤ (2 * Real.pi * ‖T ψ - u‖) ^ 2 := by
        simp_rw [hd1_apply]
        have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
        have hinv : ((2 * Real.pi) ^ (-2 : ℤ) : ℝ) = ((2 * Real.pi) ^ 2)⁻¹ := by
          rw [zpow_neg, zpow_two, ← sq]
        rw [hinv, inv_mul_le_iff₀ h2pi_pos] at hsum_le
        exact hsum_le.trans_eq (by ring)
      have h5 : 2 * Real.pi * ‖T ψ - u‖ ≤ ε := by
        have hpi2 : 2 * Real.pi ≤ max 1 (2 * Real.pi) := le_max_right _ _
        calc 2 * Real.pi * ‖T ψ - u‖ ≤ max 1 (2 * Real.pi) * δ :=
              mul_le_mul hpi2 hdist.le (norm_nonneg _) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      exact (Real.sqrt_le_sqrt h4).trans ((Real.sqrt_sq (by positivity)).trans_le h5)
    let v_u : EuclideanSpace ℝ ι :=
      (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦ ‖d1 i u‖
    let v_d : EuclideanSpace ℝ ι :=
      (WithLp.equiv 2 (ι → ℝ)).symm fun i ↦ ‖d1 i (T ψ - u)‖
    have h_sum_psi_le : ∑ i : ι, ‖d1 i (T ψ)‖ ^ 2 ≤
        (√(∑ i : ι, ‖d1 i u‖ ^ 2) + ε) ^ 2 := by
      have h_term (i : ι) : ‖d1 i (T ψ)‖ ^ 2 ≤ ((v_u + v_d) i) ^ 2 := by
        have htri_i : ‖d1 i (T ψ)‖ ≤ (v_u + v_d) i := by
          have heq : d1 i (T ψ) = d1 i u + d1 i (T ψ - u) := by
            rw [← map_add, add_sub_cancel]
          rw [heq]
          exact norm_add_le _ _
        exact pow_le_pow_left₀ (norm_nonneg _) htri_i 2
      have h_sqrt : √(∑ i : ι, ‖d1 i (T ψ)‖ ^ 2) ≤ √(∑ i : ι, ‖d1 i u‖ ^ 2) + ε := by
        have h_norm_sum : ∑ i : ι, ((v_u + v_d) i) ^ 2 = ‖v_u + v_d‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp only [Real.norm_eq_abs, sq_abs]
        have h_norm_u : ‖v_u‖ = √(∑ i : ι, ‖d1 i u‖ ^ 2) := by
          rw [EuclideanSpace.norm_eq]; simp [v_u]
        have h_norm_d : ‖v_d‖ = √(∑ i : ι, ‖d1 i (T ψ - u)‖ ^ 2) := by
          rw [EuclideanSpace.norm_eq]; simp [v_d]
        calc √(∑ i : ι, ‖d1 i (T ψ)‖ ^ 2)
            ≤ √(∑ i : ι, ((v_u + v_d) i) ^ 2) :=
              Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ h_term i)
          _ = ‖v_u + v_d‖ := by rw [h_norm_sum, Real.sqrt_sq (norm_nonneg _)]
          _ ≤ ‖v_u‖ + ‖v_d‖ := norm_add_le _ _
          _ ≤ √(∑ i : ι, ‖d1 i u‖ ^ 2) + ε := by rw [h_norm_u, h_norm_d]; linarith
      calc ∑ i : ι, ‖d1 i (T ψ)‖ ^ 2
          = (√(∑ i : ι, ‖d1 i (T ψ)‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        _ ≤ (√(∑ i : ι, ‖d1 i u‖ ^ 2) + ε) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) h_sqrt 2
    simp_rw [h_psi_norm] at h_avg_int_le
    simpa only [hd1_apply] using h_avg_int_le.trans h_sum_psi_le
  exact ⟨φ, hφ_cd, hφ_supp, hφ_rad, h_diff_lt, h_l2_le, h_grad_le⟩

/-- **Radial Strauss inequality on `H^{1}(E, ℂ)` (`2 ≤ finrank ℝ E`)**:
for every radial `u : H^{1}(E, ℂ)` and orthonormal basis `b` of `E`, almost every `x : E`
satisfies `‖x‖ ^ ((n - 1) / 2) * ‖u x‖ ≤ straussRadialConst E * ‖u‖_{L²}^{1/2} * ‖∇ u‖_{L²}^{1/2}`.
-/
theorem strauss_radial_ae_le (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ≤
        straussRadialConst E * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 / 2 : ℝ) *
          (√(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  let val := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  let gradNorm : ℝ := √(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)
  let ε : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  have hε_pos (k : ℕ) : 0 < ε k := pow_pos (by norm_num) k
  choose φ hφ_cd hφ_supp hφ_rad hφ_diff hφ_l2 hφ_grad using
    fun k : ℕ ↦ exists_radial_c1_compactSupport_approx hdim_pos b hu (hε_pos k)
  have h_sum_lint : ∫⁻ x : E, ∑' k : ℕ, ENNReal.ofReal (‖φ k x - val x‖ ^ 2) ∂volume < ⊤ := by
    have h_meas (k : ℕ) :
        AEMeasurable (fun x : E ↦ ENNReal.ofReal (‖φ k x - val x‖ ^ 2)) volume :=
      (((hφ_cd k).continuous.measurable.sub
        (Lp.stronglyMeasurable val).measurable).norm.pow_const 2
        ).ennreal_ofReal.aemeasurable
    rw [lintegral_tsum h_meas]
    have h_term_le (k : ℕ) :
        ∫⁻ x : E, ENNReal.ofReal (‖φ k x - val x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal ((4⁻¹ : ℝ) ^ k) := by
      have hint_k : Integrable (fun x : E ↦ ‖φ k x - val x‖ ^ 2) volume :=
        (((hφ_cd k).continuous.memLp_of_hasCompactSupport (hφ_supp k)).sub
          (Lp.memLp val)).integrable_norm_pow two_ne_zero
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := pow_lt_pow_left₀ (hφ_diff k) (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      have hpow : ε k ^ 2 = (4⁻¹ : ℝ) ^ k := by
        dsimp only [ε]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact hsq.le.trans_eq hpow
    have h_tsum_le : ∑' k : ℕ, ENNReal.ofReal ((4⁻¹ : ℝ) ^ k) < ⊤ := by
      have hsum : Summable (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) k) hsum]
      exact ENNReal.ofReal_lt_top
    exact (tsum_le_tsum h_term_le).trans_lt h_tsum_le
  have h_ae_finite := ae_lt_top' (AEMeasurable.tsum fun k ↦
    (((hφ_cd k).continuous.measurable.sub
      (Lp.stronglyMeasurable val).measurable).norm.pow_const 2
      ).ennreal_ofReal.aemeasurable) h_sum_lint.ne
  filter_upwards [h_ae_finite] with x hx_top
  have h_tendsto_u : Tendsto (fun k : ℕ ↦ ‖φ k x‖) atTop (𝓝 ‖val x‖) := by
    have h_summable : Summable (fun k : ℕ ↦ ‖φ k x - val x‖ ^ 2) := by
      refine summable_of_sum_le
        (c := (∑' k : ℕ, ENNReal.ofReal (‖φ k x - val x‖ ^ 2)).toReal)
        (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      have h_enn : (∑ k ∈ s, ENNReal.ofReal (‖φ k x - val x‖ ^ 2)) ≤
          ∑' k : ℕ, ENNReal.ofReal (‖φ k x - val x‖ ^ 2) :=
        sum_le_tsum s
      have h_toReal := ENNReal.toReal_mono hx_top.ne h_enn
      rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
        Finset.sum_congr rfl (fun _ _ ↦ ENNReal.toReal_ofReal (sq_nonneg _))] at h_toReal
    have h_sq_zero : Tendsto (fun k : ℕ ↦ ‖φ k x - val x‖ ^ 2) atTop (𝓝 0) :=
      h_summable.tendsto_atTop_zero
    have h_zero : Tendsto (fun k : ℕ ↦ ‖φ k x - val x‖) atTop (𝓝 0) := by
      have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_zero
      rw [Real.sqrt_zero] at h1
      exact h1.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have h_tend_phi : Tendsto (fun k : ℕ ↦ φ k x) atTop (𝓝 (val x)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 h_zero
    exact continuous_norm.continuousAt.tendsto.comp h_tend_phi
  have h_ε_zero : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h_lhs_tend :
      Tendsto (fun k : ℕ ↦ ‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * ‖φ k x‖) atTop
        (𝓝 (‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * ‖val x‖)) :=
    tendsto_const_nhds.mul h_tendsto_u
  let M : ℕ → ℝ := fun k ↦
    straussRadialConst E * ((‖val‖ + ε k) ^ 2) ^ (1 / 4 : ℝ) *
      ((gradNorm + ε k) ^ 2) ^ (1 / 4 : ℝ)
  have h_rhs_tend : Tendsto M atTop
      (𝓝 (straussRadialConst E * ‖val‖ ^ (1 / 2 : ℝ) * gradNorm ^ (1 / 2 : ℝ))) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((‖val‖ + ε k) ^ 2) ^ (1 / 4 : ℝ)) atTop
        (𝓝 (((‖val‖ + 0) ^ 2) ^ (1 / 4 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp
        (((tendsto_const_nhds.add h_ε_zero).pow 2))
    have h2 : Tendsto (fun k : ℕ ↦ ((gradNorm + ε k) ^ 2) ^ (1 / 4 : ℝ)) atTop
        (𝓝 (((gradNorm + 0) ^ 2) ^ (1 / 4 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp
        (((tendsto_const_nhds.add h_ε_zero).pow 2))
    have heq1 : ((‖val‖ + 0) ^ 2) ^ (1 / 4 : ℝ) = ‖val‖ ^ (1 / 2 : ℝ) := by
      rw [add_zero, ← Real.rpow_two ‖val‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num
    have heq2 : ((gradNorm + 0) ^ 2) ^ (1 / 4 : ℝ) = gradNorm ^ (1 / 2 : ℝ) := by
      rw [add_zero, ← Real.rpow_two gradNorm, ← Real.rpow_mul (Real.sqrt_nonneg _)]
      congr 1; norm_num
    rw [heq1] at h1
    rw [heq2] at h2
    exact (tendsto_const_nhds.mul h1).mul h2
  refine le_of_tendsto_of_tendsto' h_lhs_tend h_rhs_tend fun k ↦ ?_
  have h_pt_k := strauss_radial_c1_le hn b (hφ_cd k) (hφ_supp k) (hφ_rad k) x
  have h_c_nn : 0 ≤ straussRadialConst E := (straussRadialConst_pos E hdim_pos).le
  have h_l2_pow : (∫ y : E, ‖φ k y‖ ^ 2) ^ (1 / 4 : ℝ) ≤ ((‖val‖ + ε k) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) (hφ_l2 k) (by norm_num)
  have h_grad_pow : (∑ i : ι, ∫ y : E, ‖fderiv ℝ (φ k) y (b i)‖ ^ 2) ^ (1 / 4 : ℝ) ≤
      ((gradNorm + ε k) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hφ_grad k) (by norm_num)
  exact h_pt_k.trans (mul_le_mul (mul_le_mul_of_nonneg_left h_l2_pow h_c_nn) h_grad_pow
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _)
    (by positivity))

/-- **Exterior-ball `L^∞` radial Strauss bound on `H^{1}(E, ℂ)`**:
for `2 ≤ finrank ℝ E`, radial `u : H^{1}(E, ℂ)`, and `R > 0`, almost every `x` with `R < ‖x‖`
satisfies `‖u x‖ ≤ straussRadialConst E * R ^ (-(n - 1) / 2) * ‖u‖_{L²}^{1/2} * ‖∇ u‖_{L²}^{1/2}`.
-/
theorem strauss_radial_exterior_ball_ae_le (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}),
      ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ≤
        straussRadialConst E * R ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 / 2 : ℝ) *
          (√(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hopen : IsOpen {x : E | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ae_restrict_of_ae (strauss_radial_ae_le hn b hu),
    ae_restrict_mem hopen.measurableSet] with x hx hmem
  have hxR : R < ‖x‖ := hmem
  have hexp_nn : 0 ≤ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hpow_pos : 0 < R ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos hR _
  have h1 : R ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ≤
      ‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hxR.le hexp_nn) (norm_nonneg _)
  have h2 := h1.trans hx
  have h3 := (le_div_iff₀' hpow_pos).2 h2
  refine h3.trans_eq ?_
  rw [Real.rpow_neg hR.le]
  ring

/-- **Weighted exterior-ball $L^{2+q}$ estimate for radial $H^1$ functions**:
for `2 ≤ finrank ℝ E`, radial `u : H^{1}(E, ℂ)`, `R > 0`, `0 ≤ c`, and `0 ≤ q`, the weighted
power `‖x‖ ^ (-c) * ‖u x‖ ^ (2 + q)` is integrable on `{x : E | R < ‖x‖}` and bounded by
`R ^ (-c - q * ((n - 1) / 2)) * (straussRadialConst E) ^ q * ‖u‖_{L²}^{2 + q/2} * ‖∇ u‖_{L²}^{q/2}`.
-/
theorem integral_rpow_exterior_ball_le_of_radial (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{1}(E, ℂ)} (hu : IsRadialH1 u) {R c q : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    IntegrableOn
        (fun x : E ↦
          ‖x‖ ^ (-c) * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ^ (2 + q))
        {x : E | R < ‖x‖} volume ∧
      ∫ x in {x : E | R < ‖x‖},
          ‖x‖ ^ (-c) * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x‖ ^ (2 + q) ≤
        R ^ (-c - q * (((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          (straussRadialConst E) ^ q *
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (2 + q / 2) *
          (√(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)) ^ (q / 2) := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have hopen : IsOpen {x : E | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  let val := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  let gradNorm : ℝ := √(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)
  set M : ℝ := straussRadialConst E * R ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
    ‖val‖ ^ (1 / 2 : ℝ) * gradNorm ^ (1 / 2 : ℝ)
  have hM_nn : 0 ≤ M := by
    have := (straussRadialConst_pos E hdim_pos).le
    positivity
  have hint_sq : IntegrableOn (fun x : E ↦ (R ^ (-c) * M ^ q) * ‖val x‖ ^ 2)
      {x : E | R < ‖x‖} volume :=
    (((Lp.memLp val).integrable_norm_pow two_ne_zero).const_mul _).integrableOn
  have hae_le : ∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}),
      ‖‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q)‖ ≤ (R ^ (-c) * M ^ q) * ‖val x‖ ^ 2 := by
    filter_upwards [strauss_radial_exterior_ball_ae_le hn b hu hR,
      ae_restrict_mem hopen.measurableSet] with x hux hmem
    have hxR : R < ‖x‖ := hmem
    have hxc : ‖x‖ ^ (-c) ≤ R ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos hR hxR.le (neg_nonpos.2 hc)
    have h2q : ‖val x‖ ^ (2 + q) = ‖val x‖ ^ q * ‖val x‖ ^ 2 := by
      rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_two, mul_comm]
    have hq_le : ‖val x‖ ^ q ≤ M ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hux hq
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      h2q, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hxc hq_le
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hR.le _)) (sq_nonneg _)
  have haesm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q))
      (volume.restrict {x : E | R < ‖x‖}) :=
    ((continuous_norm.aemeasurable.pow_const (-c)).mul
      ((Lp.stronglyMeasurable val).aemeasurable.norm.pow_const (2 + q))).aestronglyMeasurable
  have hint_on : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q))
      {x : E | R < ‖x‖} volume :=
    hint_sq.mono' haesm hae_le
  refine ⟨hint_on, ?_⟩
  have hae_le' : ∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}),
      ‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q) ≤ (R ^ (-c) * M ^ q) * ‖val x‖ ^ 2 := by
    filter_upwards [hae_le] with x hx
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))] at hx
  have hint_mono :
      ∫ x in {x : E | R < ‖x‖}, ‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q) ≤
        (R ^ (-c) * M ^ q) * ∫ x in {x : E | R < ‖x‖}, ‖val x‖ ^ 2 := by
    calc ∫ x in {x : E | R < ‖x‖}, ‖x‖ ^ (-c) * ‖val x‖ ^ (2 + q)
        ≤ ∫ x in {x : E | R < ‖x‖}, (R ^ (-c) * M ^ q) * ‖val x‖ ^ 2 :=
          integral_mono_ae hint_on hint_sq hae_le'
      _ = (R ^ (-c) * M ^ q) * ∫ x in {x : E | R < ‖x‖}, ‖val x‖ ^ 2 :=
          integral_const_mul _ _
  have hint_ball_le : ∫ x in {x : E | R < ‖x‖}, ‖val x‖ ^ 2 ≤ ‖val‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact setIntegral_le_integral ((Lp.memLp val).integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _)
  have hrhs_le : (R ^ (-c) * M ^ q) * ∫ x in {x : E | R < ‖x‖}, ‖val x‖ ^ 2 ≤
      (R ^ (-c) * M ^ q) * ‖val‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hint_ball_le (by positivity)
  have hrhs_eq : (R ^ (-c) * M ^ q) * ‖val‖ ^ 2 =
      R ^ (-c - q * (((Module.finrank ℝ E : ℝ) - 1) / 2)) *
        (straussRadialConst E) ^ q * ‖val‖ ^ (2 + q / 2) * gradNorm ^ (q / 2) := by
    have hMq : M ^ q =
        (straussRadialConst E) ^ q * R ^ (-(q * (((Module.finrank ℝ E : ℝ) - 1) / 2))) *
          ‖val‖ ^ (q / 2) * gradNorm ^ (q / 2) := by
      have hC_nn : 0 ≤ straussRadialConst E := (straussRadialConst_pos E hdim_pos).le
      have hR_nn : 0 ≤ R ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) :=
        Real.rpow_nonneg hR.le _
      have hU_nn : 0 ≤ ‖val‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      have hG_nn : 0 ≤ gradNorm ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
      dsimp only [M]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hC_nn hR_nn) hU_nn) hG_nn,
        Real.mul_rpow (mul_nonneg hC_nn hR_nn) hU_nn,
        Real.mul_rpow hC_nn hR_nn,
        ← Real.rpow_mul hR.le, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (Real.sqrt_nonneg _)]
      congr 2
      · congr 1; congr 1; ring
      · congr 1; ring
      · ring
    have hRpow : R ^ (-c) * R ^ (-(q * (((Module.finrank ℝ E : ℝ) - 1) / 2))) =
        R ^ (-c - q * (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_add hR]; congr 1
    have hUpow : ‖val‖ ^ (q / 2) * ‖val‖ ^ 2 = ‖val‖ ^ (2 + q / 2) := by
      rw [← Real.rpow_two ‖val‖, ← Real.rpow_add' (norm_nonneg _) (by linarith), add_comm]
    rw [hMq]
    calc R ^ (-c) * ((straussRadialConst E) ^ q *
            R ^ (-(q * (((Module.finrank ℝ E : ℝ) - 1) / 2))) *
            ‖val‖ ^ (q / 2) * gradNorm ^ (q / 2)) * ‖val‖ ^ 2
        = (R ^ (-c) * R ^ (-(q * (((Module.finrank ℝ E : ℝ) - 1) / 2)))) *
            (straussRadialConst E) ^ q * (‖val‖ ^ (q / 2) * ‖val‖ ^ 2) * gradNorm ^ (q / 2) := by
            ring
      _ = R ^ (-c - q * (((Module.finrank ℝ E : ℝ) - 1) / 2)) *
            (straussRadialConst E) ^ q * ‖val‖ ^ (2 + q / 2) * gradNorm ^ (q / 2) := by
            rw [hRpow, hUpow]
  exact hint_mono.trans (hrhs_le.trans_eq hrhs_eq)

end H1Transfer

section H2Corollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Radial Strauss inequality on `H^{2}(E, ℂ)` (`2 ≤ finrank ℝ E`)**:
convenience corollary of `strauss_radial_ae_le` via the `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)` embedding.
-/
theorem strauss_radial_ae_le_of_h2 (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖x‖ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) * ‖sobolevH2Value u x‖ ≤
        straussRadialConst E * ‖sobolevH2Value u‖ ^ (1 / 2 : ℝ) *
          (√(∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  simpa only [sobolevToLp2_inclusion_one_two, toLp_lineDerivH_one_inclusion_one_two] using
    strauss_radial_ae_le hn b hu.isRadialH1

/-- **Exterior-ball `L^∞` radial Strauss bound on `H^{2}(E, ℂ)`**:
convenience corollary of `strauss_radial_exterior_ball_ae_le` via `H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)`.
-/
theorem strauss_radial_exterior_ball_ae_le_of_h2 (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}),
      ‖sobolevH2Value u x‖ ≤
        straussRadialConst E * R ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          ‖sobolevH2Value u‖ ^ (1 / 2 : ℝ) *
          (√(∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  simpa only [sobolevToLp2_inclusion_one_two, toLp_lineDerivH_one_inclusion_one_two] using
    strauss_radial_exterior_ball_ae_le hn b hu.isRadialH1 hR

/-- **Weighted exterior-ball $L^{2+q}$ estimate for radial $H^2$ functions**:
convenience corollary of `integral_rpow_exterior_ball_le_of_radial` via
`H^{2}(E, ℂ) ↪ H^{1}(E, ℂ)`. -/
theorem integral_rpow_exterior_ball_le_of_radial_h2 (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) {R c q : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (-c) * ‖sobolevH2Value u x‖ ^ (2 + q))
      {x : E | R < ‖x‖} volume ∧
    ∫ x in {x : E | R < ‖x‖}, ‖x‖ ^ (-c) * ‖sobolevH2Value u x‖ ^ (2 + q) ≤
      R ^ (-c - q * (((Module.finrank ℝ E : ℝ) - 1) / 2)) *
        (straussRadialConst E) ^ q *
        ‖sobolevH2Value u‖ ^ (2 + q / 2) *
        (√(∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2)) ^ (q / 2) := by
  simpa only [sobolevToLp2_inclusion_one_two, toLp_lineDerivH_one_inclusion_one_two] using
    integral_rpow_exterior_ball_le_of_radial hn b hu.isRadialH1 hR hc hq

end H2Corollaries

section NonVacuity

private lemma radialStrauss_nonvacuity_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ (u₁ : H^{1}(E, ℂ)) (u₂ : H^{2}(E, ℂ)),
      IsRadialH1 u₁ ∧ IsRadialH2 u₂ ∧
      0 < ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u₁‖ ∧
      0 < √(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u₁).toLp‖ ^ 2) := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  let u₂ : H^{2}(E, ℂ) := gaussianH2ℂ (E := E)
  let u₁ : H^{1}(E, ℂ) := BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂
  have hu₂_ne : u₂ ≠ 0 := gaussianH2ℂ_ne_zero
  have hu₂_rad : IsRadialH2 u₂ := isRadialH2_gaussianH2ℂ
  have hval_ne : sobolevH2Value u₂ ≠ 0 := fun h ↦
    hu₂_ne (sobolevH2Value_injective (h.trans (map_zero sobolevH2Value).symm))
  have hval_pos : 0 < ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u₁‖ := by
    rw [sobolevToLp2_inclusion_one_two]
    exact norm_pos_iff.mpr hval_ne
  have hgrad_pos : 0 < √(∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u₁).toLp‖ ^ 2) := by
    dsimp only [u₁]
    simp_rw [toLp_lineDerivH_one_inclusion_one_two]
    exact Real.sqrt_pos.mpr (sum_norm_sobolevH2Partial_sq_pos_of_ne_zero hdim_pos b hu₂_ne)
  exact ⟨u₁, u₂, hu₂_rad.isRadialH1, hu₂_rad, hval_pos, hgrad_pos⟩

end NonVacuity

end PaperLib.Analysis.Sobolev

