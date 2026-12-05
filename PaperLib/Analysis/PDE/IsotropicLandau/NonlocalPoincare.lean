/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.IsotropicLandau.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The Gressman–Krieger–Strain Nonlocal Weighted Poincaré Inequality

For $d \ge 3$ and $p > 0$, this module proves (under standard Lean axioms) the
Gressman–Krieger–Strain nonlocal weighted Poincaré inequality controlling $\int_{\mathbb{R}^d}
u^{p + 1}$ by the Newtonian-potential-weighted Dirichlet energy $\int_{\mathbb{R}^d} a_d[u]
\|\nabla(u^{p/2})\|^2$ with constant $((p + 1)/p)^2$, where $a_d[u] = G_d \star u$ is the positive
$d$-dimensional Newtonian convolution potential: supercritical $L^\infty$ bounds on $a_d[u]$ for
$q > d / 2$, a mollifier-free distributional proof for $C_c^1(\mathbb{R}^d)$ profiles via the
$C_c^2(\mathbb{R}^d)$ autocorrelation of $w^{(p+1)/p}$, whole-space and supercritical extensions
via smooth bump cutoffs and Fatou's lemma, and the constant-one sharpness counterexample when
potential integrability is dropped.

## Main results

* `PaperLib.Analysis.PDE.IsotropicLandau.integrable_newtonianKernel_sub_mul_of_supercritical`
* `PaperLib.Analysis.PDE.IsotropicLandau.newtonianConvPotential_bounded_of_supercritical`
* `PaperLib.Analysis.PDE.IsotropicLandau.gks_nonlocal_poincare_compactSupport`
* `PaperLib.Analysis.PDE.IsotropicLandau.gks_nonlocal_poincare`
* `PaperLib.Analysis.PDE.IsotropicLandau.gks_nonlocal_poincare_of_supercritical`
* `PaperLib.Analysis.PDE.IsotropicLandau.not_gks_conclusion_const_one`

## References

* P. T. Gressman, J. Krieger, and R. M. Strain, *A non-local inequality and global existence*,
  Advances in Mathematics (2012). DOI: `10.1016/j.aim.2012.02.017`.
* J. Krieger and R. M. Strain, *Global solutions to a non-local diffusion equation with quadratic
  non-linearity*, Communications in Partial Differential Equations (2012).
  DOI: `10.1080/03605302.2011.643437`.
* M. Gualdani and N. Guillen, *Estimates for radial solutions of the homogeneous Landau equation
  with Coulomb potential*, Analysis & PDE 9(8) (2016), 1772–1809.
  DOI: `10.2140/apde.2016.9.1772`.
* K. Carrapatoso, L. Desvillettes, and L. He, *Estimates for the large time behavior of the
  Landau equation in the Coulomb case*, Archive for Rational Mechanics and Analysis (2017).
  DOI: `10.1007/s00205-017-1078-3`.
* Y. Guo, *The Landau equation in a periodic box*, Communications in Mathematical Physics (2002).
  DOI: `10.1007/s00220-002-0729-9`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Applied Mathematical Sciences,
  Springer, New York, 1988. DOI: `10.1007/978-1-4612-1039-9`.
* E. H. Lieb and M. Loss, *Analysis*, Graduate Studies in Mathematics 14, American Mathematical
  Society, 2001. DOI: `10.1090/gsm/014`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.IsotropicLandau

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ENNReal Gradient RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Boundedness of the Newtonian Potential on Supercritical Lebesgue Intersections -/

section SupercriticalPotential

private abbrev newtonianConst (d : ℕ) : ℝ :=
  ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹

private lemma newtonianConst_pos {d : ℕ} (hd : 3 ≤ d) : 0 < newtonianConst d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_pos.mpr (mul_pos (mul_pos (by linarith) (by linarith))
    (TauCeti.volume_real_unitBall_pos d))

private lemma measurable_newtonianKernel (d : ℕ) : Measurable (TauCeti.newtonianKernel d) := by
  rw [funext (TauCeti.newtonianKernel_def d)]; fun_prop

private lemma newtonianKernel_nonneg {d : ℕ} (hd : 3 ≤ d) (x : Euc d) :
    0 ≤ TauCeti.newtonianKernel d x := by
  rw [TauCeti.newtonianKernel_def]
  exact mul_nonneg (newtonianConst_pos hd).le (Real.rpow_nonneg (norm_nonneg x) _)

private lemma supercritical_conj_exp_gt_neg_dim {d : ℕ} (hd : 3 ≤ d) {q : ℝ}
    (hq : (d : ℝ) / 2 < q) :
    -(Module.finrank ℝ (Euc d) : ℝ) < (2 - (d : ℝ)) * Real.conjExponent q := by
  rw [finrank_euclideanSpace_fin]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := by linarith
  have hpq := Real.HolderConjugate.conjExponent hq1
  have hrel : Real.conjExponent q * (q - 1) = q := by
    have hinv := hpq.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := hpq.pos.ne'; have hq'0 : q.conjExponent ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv; linarith
  linarith [pos_of_mul_pos_left
    (show 0 < ((2 - (d : ℝ)) * q.conjExponent + (d : ℝ)) * (q - 1) by nlinarith)
    (sub_nonneg.mpr hq1.le)]

private lemma norm_newtonianKernel_sub_mul_le_supercritical {d : ℕ} (hd : 3 ≤ d) {q : ℝ}
    (hq : (d : ℝ) / 2 < q) (u : Euc d → ℝ) (x y : Euc d) :
    ‖TauCeti.newtonianKernel d (x - y) * u y‖ ≤ newtonianConst d *
      ((ball x 1).indicator (fun z ↦ ‖x - z‖ ^ ((2 - (d : ℝ)) * Real.conjExponent q)) y /
        Real.conjExponent q + |u y| ^ q / q + |u y|) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := by linarith
  have hpq : (Real.conjExponent q).HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (newtonianKernel_nonneg hd (x - y)),
    TauCeti.newtonianKernel_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (newtonianConst_pos hd).le
  by_cases hy : y ∈ ball x 1
  · rw [Set.indicator_of_mem hy]
    have hyoung := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (norm_nonneg (x - y)) (2 - (d : ℝ))) (abs_nonneg (u y)) hpq
    rw [← Real.rpow_mul (norm_nonneg (x - y))] at hyoung; linarith [abs_nonneg (u y)]
  · rw [Set.indicator_of_notMem hy, zero_div, zero_add]
    have hge1 : 1 ≤ ‖x - y‖ := by rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
    have hrpow : ‖x - y‖ ^ (2 - (d : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    have hq_nn : 0 ≤ |u y| ^ q / q := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)
    nlinarith [abs_nonneg (u y)]

/-- For `d ≥ 3` and `q > d / 2`, if `u ∈ L¹(ℝ^d)` and `|u|^q ∈ L¹(ℝ^d)`, then
`y ↦ G_d(x - y) u(y)` is integrable on `ℝ^d` for every `x ∈ ℝ^d`. -/
theorem integrable_newtonianKernel_sub_mul_of_supercritical {d : ℕ} (hd : 3 ≤ d) {q : ℝ}
    (hq : (d : ℝ) / 2 < q) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu₁ : Integrable u)
    (huq : Integrable (fun y ↦ |u y| ^ q)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y) := by
  have hind : Integrable ((ball x 1).indicator
      fun z : Euc d ↦ ‖x - z‖ ^ ((2 - (d : ℝ)) * Real.conjExponent q)) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (TauCeti.integrableOn_norm_sub_rpow_ball (supercritical_conj_exp_gt_neg_dim hd hq) x)
  have hmeas : AEStronglyMeasurable
      (fun y : Euc d ↦ TauCeti.newtonianKernel d (x - y) * u y) volume :=
    ((measurable_newtonianKernel d).comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
        hu₁.aestronglyMeasurable
  exact ((((hind.div_const _).add (huq.div_const q)).add hu₁.abs).const_mul
    (newtonianConst d)).mono' hmeas
    (ae_of_all _ (norm_newtonianKernel_sub_mul_le_supercritical hd hq u x))

/-- For `d ≥ 3` and `q > d / 2`, if `u ∈ L¹(ℝ^d)` and `|u|^q ∈ L¹(ℝ^d)`, then the Newtonian
convolution potential `a_d[u] = G_d ⋆ u` is uniformly bounded on `ℝ^d`. -/
theorem newtonianConvPotential_bounded_of_supercritical {d : ℕ} (hd : 3 ≤ d) {q : ℝ}
    (hq : (d : ℝ) / 2 < q) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu₁ : Integrable u)
    (huq : Integrable (fun y ↦ |u y| ^ q)) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |newtonianConvPotential d u x| ≤ M := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := by linarith
  set q' := Real.conjExponent q
  have hq'_pos : 0 < q' := (Real.HolderConjugate.conjExponent hq1).symm.pos
  have hs : -(Module.finrank ℝ (Euc d) : ℝ) < (2 - (d : ℝ)) * q' :=
    supercritical_conj_exp_gt_neg_dim hd hq
  let I₀ : ℝ := (Module.finrank ℝ (Euc d) : ℝ) * volume.real (ball (0 : Euc d) 1) *
    ((1 : ℝ) ^ ((Module.finrank ℝ (Euc d) : ℝ) + (2 - (d : ℝ)) * q') /
      ((Module.finrank ℝ (Euc d) : ℝ) + (2 - (d : ℝ)) * q'))
  have hI₀_nn : 0 ≤ I₀ := by
    have : 0 < (Module.finrank ℝ (Euc d) : ℝ) + (2 - (d : ℝ)) * q' := by linarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by positivity)
  let M : ℝ := newtonianConst d * (I₀ / q' + (∫ y, |u y| ^ q) / q + ∫ y, |u y|)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (newtonianConst_pos hd).le (add_nonneg (add_nonneg (div_nonneg hI₀_nn hq'_pos.le)
      (div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by linarith)))
      (integral_nonneg fun _ ↦ abs_nonneg _))
  refine ⟨M, hM_nn, fun x ↦ ?_⟩
  have hind : Integrable ((ball x 1).indicator fun z : Euc d ↦ ‖x - z‖ ^ ((2 - (d : ℝ)) * q')) :=
    (integrable_indicator_iff measurableSet_ball).mpr (TauCeti.integrableOn_norm_sub_rpow_ball hs x)
  let f₁ : Euc d → ℝ := fun y ↦
    (ball x 1).indicator (fun z ↦ ‖x - z‖ ^ ((2 - (d : ℝ)) * q')) y / q'
  let f₂ : Euc d → ℝ := fun y ↦ |u y| ^ q / q
  have hf₁ : Integrable f₁ := hind.div_const q'
  have hf₂ : Integrable f₂ := huq.div_const q
  have hf₁₂ : Integrable (fun y ↦ f₁ y + f₂ y) := hf₁.add hf₂
  have hdom : Integrable (fun y ↦ newtonianConst d * (f₁ y + f₂ y + |u y|)) :=
    (hf₁₂.add hu₁.abs).const_mul (newtonianConst d)
  rw [newtonianConvPotential_eq_integral, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom
    (ae_of_all _ (norm_newtonianKernel_sub_mul_le_supercritical hd hq u x))).trans_eq ?_
  rw [integral_const_mul, integral_add hf₁₂ hu₁.abs, integral_add hf₁ hf₂]
  dsimp only [f₁, f₂, M, I₀]
  rw [integral_div, integral_div, integral_indicator measurableSet_ball,
    TauCeti.integral_norm_sub_rpow_ball hs zero_le_one x]

end SupercriticalPotential

/-! ### 2. Zero-Mollifier Autocorrelation Proof for Compactly Supported Profiles -/

section CompactSupportPoincare

private lemma continuous_gradient_of_contDiff {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma hasCompactSupport_gradient {d : ℕ} {f : Euc d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (∇ f) :=
  (hf.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Euc d)).symm) (map_zero _)

private def posRpow (r s : ℝ) : ℝ := max s 0 ^ r

private lemma hasDerivAt_posRpow {r : ℝ} (hr : 1 < r) (s : ℝ) :
    HasDerivAt (posRpow r) (r * max s 0 ^ (r - 1)) s := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : posRpow r =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t (ht : t < 0)
      simp [posRpow, max_eq_right ht.le, Real.zero_rpow hr0]
    rw [max_eq_right hs.le, Real.zero_rpow hr1.ne', mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hr1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous fun t : ℝ ↦ |t| ^ (r - 1) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hr1.le
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (r - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hr1.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    simp only [posRpow, zero_add, max_self, Real.zero_rpow hr0, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht, Real.zero_rpow hr0, Real.rpow_nonneg]
    · rw [max_eq_left ht.le, abs_of_pos (mul_pos (inv_pos.mpr ht) (Real.rpow_pos_of_pos ht r)),
        abs_of_pos ht, inv_mul_eq_div, ← Real.rpow_sub_one ht.ne']
  · rw [max_eq_left hs.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 0 < t); simp [posRpow, max_eq_left ht.le]

private lemma contDiff_posRpow {r : ℝ} (hr : 1 < r) : ContDiff ℝ 1 (posRpow r) :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_posRpow hr s).differentiableAt,
    (funext fun s ↦ (hasDerivAt_posRpow hr s).deriv) ▸ continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hr.le))⟩

private lemma contDiff_rpow_of_nonneg {d : ℕ} {w : Euc d → ℝ} {r : ℝ} (hr : 1 < r)
    (hw_diff : ContDiff ℝ 1 w) (hw_nn : ∀ x, 0 ≤ w x) : ContDiff ℝ 1 (fun x ↦ w x ^ r) := by
  have heq : (fun x ↦ w x ^ r) = posRpow r ∘ w := by ext x; simp [posRpow, max_eq_left (hw_nn x)]
  exact heq ▸ (contDiff_posRpow hr).comp hw_diff

private lemma hasCompactSupport_rpow_of_nonneg {d : ℕ} {w : Euc d → ℝ} {r : ℝ} (hr : 0 < r)
    (hw_supp : HasCompactSupport w) : HasCompactSupport (fun x ↦ w x ^ r) :=
  hw_supp.comp_left (g := fun s : ℝ ↦ s ^ r) (Real.zero_rpow hr.ne')

private lemma gradient_rpow_of_nonneg {d : ℕ} {w : Euc d → ℝ} {r : ℝ} (hr : 1 < r)
    (hw_diff : ContDiff ℝ 1 w) (hw_nn : ∀ x, 0 ≤ w x) (x : Euc d) :
    ∇ (fun y ↦ w y ^ r) x = (r * w x ^ (r - 1)) • ∇ w x := by
  have heq : (fun y ↦ w y ^ r) = posRpow r ∘ w := by ext y; simp [posRpow, max_eq_left (hw_nn y)]
  have hfd : HasFDerivAt (fun y ↦ w y ^ r) ((r * w x ^ (r - 1)) • fderiv ℝ w x) x := by
    rw [heq]; simpa [max_eq_left (hw_nn x)] using (hasDerivAt_posRpow hr (w x)).comp_hasFDerivAt x
      ((hw_diff.differentiable one_ne_zero x).hasFDerivAt)
  refine (InnerProductSpace.toDual ℝ (Euc d)).injective ?_; ext v; simp [hfd.fderiv]

private def autocorr {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (ρ : E → ℝ) : E → ℝ :=
  ρ ⋆ (fun y ↦ ρ (-y))

private lemma autocorr_zero {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (ρ : E → ℝ) :
    autocorr ρ 0 = ∫ x, ρ x ^ 2 := by
  simp only [autocorr, convolution_lsmul, smul_eq_mul, zero_sub, neg_neg, sq]

private lemma hasCompactSupport_autocorr {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {ρ : E → ℝ} (hρ_supp : HasCompactSupport ρ) : HasCompactSupport (autocorr ρ) :=
  hρ_supp.convolution (lsmul ℝ ℝ) (hρ_supp.comp_homeomorph (Homeomorph.neg E))

private lemma convolution_lsmul_comm_real {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant] [(volume : Measure E).IsNegInvariant]
    (f g : E → ℝ) : f ⋆ g = g ⋆ f := by
  funext z; rw [convolution_lsmul_swap, convolution_lsmul]; simp only [smul_eq_mul, mul_comm]

section Autocorr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma contDiff_two_autocorr {ρ : E → ℝ} (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_supp : HasCompactSupport ρ) : ContDiff ℝ 2 (autocorr ρ) := by
  let g : E → ℝ := fun y ↦ ρ (-y)
  have hg_diff : ContDiff ℝ 1 g := hρ_diff.comp contDiff_neg
  have hg_supp : HasCompactSupport g := hρ_supp.comp_homeomorph (Homeomorph.neg E)
  have hfd_at : ∀ z, HasFDerivAt (autocorr ρ)
      ((ρ ⋆[(lsmul ℝ ℝ).precompR E, volume] fderiv ℝ g) z) z := fun z ↦
    hg_supp.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (hρ_diff.continuous.locallyIntegrable (μ := volume)) hg_diff z
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hfd_at z).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show fderiv ℝ (autocorr ρ) = (ρ ⋆[(lsmul ℝ ℝ).precompR E, volume] fderiv ℝ g) from
    funext fun z ↦ (hfd_at z).fderiv]
  exact hρ_supp.contDiff_convolution_left ((lsmul ℝ ℝ).precompR E) hρ_diff
    ((hg_diff.continuous_fderiv one_ne_zero).locallyIntegrable (μ := volume))

private lemma laplacian_autocorr {ρ : E → ℝ} (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_supp : HasCompactSupport ρ) (z : E) :
    Δ (autocorr ρ) z = -∫ x, ⟪∇ ρ x, ∇ ρ (x - z)⟫ := by
  let g : E → ℝ := fun y ↦ ρ (-y)
  have hg_diff : ContDiff ℝ 1 g := hρ_diff.comp contDiff_neg
  have hg_supp : HasCompactSupport g := hρ_supp.comp_homeomorph (Homeomorph.neg E)
  have hρ_loc : LocallyIntegrable ρ volume := hρ_diff.continuous.locallyIntegrable
  have hΨ_fd : DifferentiableAt ℝ (fderiv ℝ (autocorr ρ)) z :=
    (((contDiff_two_autocorr hρ_diff hρ_supp).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero) z
  let b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hΨ_fd]
  have hdir : ∀ v : E, fderiv ℝ (fun y ↦ fderiv ℝ (autocorr ρ) y v) z v =
      ∫ x, fderiv ℝ ρ x v * fderiv ℝ g (z - x) v := fun v ↦ by
    have h1 : (fun y ↦ fderiv ℝ (autocorr ρ) y v) = (fun t ↦ fderiv ℝ g t v) ⋆ ρ := by
      funext y
      rw [autocorr, hg_supp.fderiv_convolution_right_apply (lsmul ℝ ℝ) hρ_loc hg_diff y v,
        convolution_lsmul_comm_real]
    have hgv_cont : Continuous fun t ↦ fderiv ℝ g t v :=
      (hg_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [h1, hρ_supp.fderiv_convolution_right_apply (lsmul ℝ ℝ) hgv_cont.locallyIntegrable
      hρ_diff z v, convolution_lsmul_comm_real, convolution_lsmul]
    rfl
  simp_rw [hdir]
  have hint : ∀ i ∈ Finset.univ,
      Integrable (fun x : E ↦ fderiv ℝ ρ x (b i) * fderiv ℝ g (z - x) (b i)) := fun i _ ↦ by
    have h1_cont : Continuous fun x : E ↦ fderiv ℝ ρ x (b i) :=
      (hρ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2_cont : Continuous fun x : E ↦ fderiv ℝ g (z - x) (b i) :=
      ((hg_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_const.sub continuous_id)
    have h1_supp : HasCompactSupport fun x : E ↦ fderiv ℝ ρ x (b i) :=
      (hρ_supp.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A (b i)) rfl
    exact (h1_cont.mul h2_cont).integrable_of_hasCompactSupport h1_supp.mul_right
  rw [← integral_finsetSum _ hint, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hg_fderiv : ∀ v : E, fderiv ℝ g (z - x) v = -fderiv ℝ ρ (x - z) v := fun v ↦ by
    have hd : fderiv ℝ g (z - x) = (fderiv ℝ ρ (-(z - x))).comp (-ContinuousLinearMap.id ℝ E) :=
      ((hρ_diff.differentiable one_ne_zero (-(z - x))).hasFDerivAt.comp (z - x)
        (hasFDerivAt_id (z - x)).fun_neg).fderiv
    rw [hd]; simp [neg_sub]
  simp_rw [hg_fderiv, mul_neg, Finset.sum_neg_distrib, ← inner_gradient_left]
  congr 1
  rw [← b.sum_inner_mul_inner (∇ ρ x) (∇ ρ (x - z))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (b i) (∇ ρ (x - z))]

end Autocorr

private lemma integral_sq_eq_prod_inner_grad_newtonianKernel {d : ℕ} (hd : 3 ≤ d)
    {ρ : Euc d → ℝ} (hρ_diff : ContDiff ℝ 1 ρ) (hρ_supp : HasCompactSupport ρ) :
    Integrable (fun q : Euc d × Euc d ↦
        ⟪∇ ρ q.1, ∇ ρ q.2⟫ * TauCeti.newtonianKernel d (q.1 - q.2)) (volume.prod volume) ∧
      (∫ x, ρ x ^ 2) = ∫ q, ⟪∇ ρ q.1, ∇ ρ q.2⟫ * TauCeti.newtonianKernel d (q.1 - q.2)
        ∂(volume.prod volume) := by
  have hfund := TauCeti.integral_laplacian_mul_newtonianKernel (by omega) (by omega)
    (contDiff_two_autocorr hρ_diff hρ_supp) (hasCompactSupport_autocorr hρ_supp)
  have hId1 : ∫ x, ρ x ^ 2 =
      ∫ z, (∫ x, ⟪∇ ρ x, ∇ ρ (x - z)⟫) * TauCeti.newtonianKernel d z := by
    rw [← autocorr_zero ρ, show autocorr ρ 0 =
      -∫ z, Δ (autocorr ρ) z * TauCeti.newtonianKernel d z by linarith [hfund]]
    have hlap : ∀ z, Δ (autocorr ρ) z * TauCeti.newtonianKernel d z =
        -((∫ x, ⟪∇ ρ x, ∇ ρ (x - z)⟫) * TauCeti.newtonianKernel d z) := fun z ↦ by
      rw [laplacian_autocorr hρ_diff hρ_supp z, neg_mul]
    simp_rw [hlap, integral_neg, neg_neg]
  have hgrad_cont := continuous_gradient_of_contDiff hρ_diff
  have hgrad_supp := hasCompactSupport_gradient hρ_supp
  obtain ⟨Rρ, hRρ⟩ := hgrad_supp.isCompact.isBounded.subset_ball (0 : Euc d)
  let R₁ : ℝ := max Rρ 1
  have hρ_sub : tsupport (∇ ρ) ⊆ ball 0 R₁ := hRρ.trans (ball_subset_ball (le_max_left Rρ 1))
  obtain ⟨Mρ₀, hMρ₀⟩ := hgrad_cont.norm.bounded_above_of_compact_support hgrad_supp.norm
  let Mρ : ℝ := max Mρ₀ 0
  have hMρ_nn : 0 ≤ Mρ := le_max_right Mρ₀ 0
  have hnorm_le : ∀ y, ‖∇ ρ y‖ ≤ Mρ := fun y ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMρ₀ y).trans (le_max_left Mρ₀ 0))
  let K₂ : Euc d → ℝ := (ball (0 : Euc d) (2 * R₁)).indicator (TauCeti.newtonianKernel d)
  have hK₂ : Integrable K₂ volume := (integrable_indicator_iff measurableSet_ball).mpr
    (((TauCeti.locallyIntegrable_newtonianKernel d).integrableOn_isCompact
      (isCompact_closedBall (0 : Euc d) (2 * R₁))).mono_set ball_subset_closedBall)
  have hρ_norm_int : Integrable (fun y ↦ ‖∇ ρ y‖) volume :=
    hgrad_cont.norm.integrable_of_hasCompactSupport hgrad_supp.norm
  have hpt_bound : ∀ a b : Euc d,
      ‖⟪∇ ρ a, ∇ ρ b⟫ * TauCeti.newtonianKernel d (a - b)‖ ≤ Mρ * (‖∇ ρ b‖ * K₂ (a - b)) := by
    intro a b; dsimp only [K₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (newtonianKernel_nonneg hd (a - b))]
    by_cases ha : ∇ ρ a = 0
    · simp only [ha, inner_zero_left, zero_mul, abs_zero]
      exact mul_nonneg hMρ_nn (mul_nonneg (norm_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ newtonianKernel_nonneg hd _) _))
    by_cases hb : ∇ ρ b = 0
    · simp only [hb, inner_zero_right, zero_mul, abs_zero, norm_zero, mul_zero, le_refl]
    have haR : ‖a‖ < R₁ := by simpa [mem_ball_zero_iff] using hρ_sub (subset_tsupport _ ha)
    have hbR : ‖b‖ < R₁ := by simpa [mem_ball_zero_iff] using hρ_sub (subset_tsupport _ hb)
    rw [Set.indicator_of_mem (by rw [mem_ball_zero_iff]; linarith [norm_sub_le a b])]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _)
      (newtonianKernel_nonneg hd _)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hnorm_le a) (norm_nonneg _))
        (newtonianKernel_nonneg hd _)).trans_eq (by ring))
  have hzx_int : Integrable
      (fun q : Euc d × Euc d ↦ ⟪∇ ρ q.2, ∇ ρ (q.2 - q.1)⟫ * TauCeti.newtonianKernel d q.1)
      (volume.prod volume) := by
    refine (hK₂.mul_prod (hρ_norm_int.const_mul Mρ)).mono'
      ((((hgrad_cont.comp continuous_snd).inner
        (hgrad_cont.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable).mul
        ((measurable_newtonianKernel d).comp continuous_fst.measurable).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    have h := hpt_bound (q.2 - q.1) q.2
    have hK_symm : K₂ (q.2 - q.1 - q.2) = K₂ q.1 := by
      rw [show q.2 - q.1 - q.2 = -q.1 by abel]
      by_cases hq : q.1 ∈ ball (0 : Euc d) (2 * R₁)
      · simp only [K₂, Set.indicator_of_mem hq, Set.indicator_of_mem
          (show -q.1 ∈ ball 0 (2 * R₁) by simpa [mem_ball_zero_iff] using hq),
          TauCeti.newtonianKernel_def, norm_neg]
      · simp only [K₂, Set.indicator_of_notMem hq, Set.indicator_of_notMem
          (show -q.1 ∉ ball 0 (2 * R₁) by simpa [mem_ball_zero_iff] using hq)]
    rw [real_inner_comm, show q.2 - q.1 - q.2 = 0 - q.1 by abel,
      TauCeti.newtonianKernel_sub_comm d 0 q.1, sub_zero] at h
    rw [show 0 - q.1 = q.2 - q.1 - q.2 by abel, hK_symm] at h; exact h.trans_eq (by ring)
  let H : Euc d × Euc d → ℝ :=
    fun q ↦ ⟪∇ ρ q.1, ∇ ρ q.2⟫ * TauCeti.newtonianKernel d (q.1 - q.2)
  have hH_int : Integrable H (volume.prod volume) :=
    ((hρ_norm_int.convolution_integrand (lsmul ℝ ℝ) hK₂).const_mul Mρ).mono'
      ((((hgrad_cont.comp continuous_fst).inner
        (hgrad_cont.comp continuous_snd)).aestronglyMeasurable).mul
        ((measurable_newtonianKernel d).comp
          (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ hpt_bound q.1 q.2)
  refine ⟨hH_int, ?_⟩
  rw [hId1]; simp_rw [← integral_mul_const]; rw [integral_integral_swap hzx_int]
  have hsub_eq : ∀ x : Euc d,
      (∫ z, ⟪∇ ρ x, ∇ ρ (x - z)⟫ * TauCeti.newtonianKernel d z) = ∫ y, H (x, y) := fun x ↦ by
    rw [← integral_sub_left_eq_self
      (fun z ↦ ⟪∇ ρ x, ∇ ρ (x - z)⟫ * TauCeti.newtonianKernel d z) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [H]; rw [sub_sub_cancel])
  simp_rw [hsub_eq]; exact (integral_prod H hH_int).symm

private lemma aestronglyMeasurable_of_newtonianKernel_integrable {d : ℕ} (hd : 3 ≤ d)
    {u : Euc d → ℝ}
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y)) :
    AEStronglyMeasurable u volume := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hK_meas : Measurable fun y : Euc d ↦ (TauCeti.newtonianKernel d (0 - y))⁻¹ :=
    ((measurable_newtonianKernel d).comp (continuous_const.sub continuous_id).measurable).inv
  refine (hK_meas.aestronglyMeasurable.mul (hconv 0).aestronglyMeasurable).congr ?_
  filter_upwards [volume.ae_ne (0 : Euc d)] with y hy; dsimp only [Pi.mul_apply]
  rw [← mul_assoc, inv_mul_cancel₀ (TauCeti.newtonianKernel_pos d hd (sub_ne_zero.mpr hy.symm)).ne',
    one_mul]

private lemma aestronglyMeasurable_newtonianConvPotential {d : ℕ} {u : Euc d → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (newtonianConvPotential d u) volume := by
  rw [show newtonianConvPotential d u = TauCeti.newtonianKernel d ⋆ u from
    funext (newtonianConvPotential_def d u)]
  exact (measurable_newtonianKernel d).aestronglyMeasurable.convolution (lsmul ℝ ℝ) hu

private lemma integrableOn_ball_of_newtonianKernel_integrable {d : ℕ} (hd : 3 ≤ d)
    {u : Euc d → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    {R : ℝ} (hR : 0 < R) : Integrable ((ball (0 : Euc d) (2 * R)).indicator u) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let x₀ : Euc d := (3 * R) • e₀
  have hx₀_norm : ‖x₀‖ = 3 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), show ‖e₀‖ = 1 by simp [e₀], mul_one]
  let c₀ : ℝ := newtonianConst d * (5 * R) ^ (2 - (d : ℝ))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (newtonianConst_pos hd) (Real.rpow_pos_of_pos (by positivity) _)
  refine ((hconv x₀).const_mul c₀⁻¹).mono'
    ((aestronglyMeasurable_of_newtonianKernel_integrable hd hconv).indicator measurableSet_ball)
    (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : Euc d) (2 * R)
  · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (hu_nn y)]
    have hy_norm : ‖y‖ < 2 * R := by simpa [mem_ball_zero_iff] using hy
    have hK_ge : c₀ ≤ TauCeti.newtonianKernel d (x₀ - y) := by
      rw [TauCeti.newtonianKernel_def]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by linarith [norm_sub_norm_le x₀ y, hx₀_norm])
        (by linarith [norm_sub_le x₀ y, hx₀_norm]) (by linarith)) (newtonianConst_pos hd).le
    exact (show u y = c₀⁻¹ * (c₀ * u y) by
      rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge (hu_nn y))
        (inv_nonneg.mpr hc₀_pos.le))
  · rw [Set.indicator_of_notMem hy, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc₀_pos.le)
      (mul_nonneg (newtonianKernel_nonneg hd _) (hu_nn y))

private lemma integrable_newtonianKernel_prod_mul_of_hasCompactSupport {d : ℕ} (hd : 3 ≤ d)
    {u φ : Euc d → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    Integrable (fun p : Euc d × Euc d ↦
      TauCeti.newtonianKernel d (p.1 - p.2) * u p.2 * φ p.1) (volume.prod volume) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hu_meas := aestronglyMeasurable_of_newtonianKernel_integrable hd hconv
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : Euc d)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_ball : tsupport φ ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨M₀, hM₀⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hφ_le : ∀ x, φ x ≤ (ball (0 : Euc d) R).indicator (fun _ ↦ M) x := fun x ↦ by
    by_cases hx : x ∈ ball (0 : Euc d) R
    · rw [Set.indicator_of_mem hx]
      exact (le_abs_self (φ x)).trans ((Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left M₀ 0))
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hφ_ball hmem))]
  have hu_ball := integrableOn_ball_of_newtonianKernel_integrable hd hu_nn hconv hR_pos
  let K_in : Euc d → ℝ := (ball (0 : Euc d) (3 * R)).indicator (TauCeti.newtonianKernel d)
  have hK_in : Integrable K_in volume := (integrable_indicator_iff measurableSet_ball).mpr
    (((TauCeti.locallyIntegrable_newtonianKernel d).integrableOn_isCompact
      (isCompact_closedBall (0 : Euc d) (3 * R))).mono_set ball_subset_closedBall)
  have hdom_near : Integrable
      (fun p : Euc d × Euc d ↦ M * ((ball 0 (2 * R)).indicator u p.2 * K_in (p.1 - p.2)))
      (volume.prod volume) := (hu_ball.convolution_integrand (lsmul ℝ ℝ) hK_in).const_mul M
  have hdom_far : Integrable
      (fun p : Euc d × Euc d ↦ (ball (0 : Euc d) R).indicator (fun _ ↦ M) p.1 *
        ((2 : ℝ) ^ ((d : ℝ) - 2) * (TauCeti.newtonianKernel d (0 - p.2) * u p.2)))
      (volume.prod volume) :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_ne_top)).mul_prod
      ((hconv 0).const_mul ((2 : ℝ) ^ ((d : ℝ) - 2)))
  have hmeas_prod : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦ TauCeti.newtonianKernel d (p.1 - p.2) * u p.2 * φ p.1)
      (volume.prod volume) :=
    (((measurable_newtonianKernel d).comp
      (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
        hu_meas.comp_snd).mul (hφ_cont.comp continuous_fst).aestronglyMeasurable
  refine (hdom_near.add hdom_far).mono' hmeas_prod (ae_of_all _ fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (newtonianKernel_nonneg hd _) (hu_nn p.2)) (hφ_nn p.1))]
  have hnear_nn : 0 ≤ M * ((ball (0 : Euc d) (2 * R)).indicator u p.2 * K_in (p.1 - p.2)) :=
    mul_nonneg hM_nn (mul_nonneg (Set.indicator_nonneg (fun y _ ↦ hu_nn y) p.2)
      (Set.indicator_nonneg (fun z _ ↦ newtonianKernel_nonneg hd z) _))
  have hfar_nn : 0 ≤ (ball (0 : Euc d) R).indicator (fun _ ↦ M) p.1 *
      ((2 : ℝ) ^ ((d : ℝ) - 2) * (TauCeti.newtonianKernel d (0 - p.2) * u p.2)) :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hM_nn) p.1)
      (mul_nonneg (by positivity) (mul_nonneg (newtonianKernel_nonneg hd _) (hu_nn p.2)))
  by_cases hx : p.1 ∈ ball (0 : Euc d) R
  · have hx_norm : ‖p.1‖ < R := by simpa [mem_ball_zero_iff] using hx
    have hφ_p : φ p.1 ≤ M := by simpa [Set.indicator_of_mem hx] using hφ_le p.1
    by_cases hy : p.2 ∈ ball (0 : Euc d) (2 * R)
    · have hy_norm : ‖p.2‖ < 2 * R := by simpa [mem_ball_zero_iff] using hy
      have hxy : p.1 - p.2 ∈ ball 0 (3 * R) := by
        rw [mem_ball_zero_iff]; linarith [norm_sub_le p.1 p.2]
      have hle1 : TauCeti.newtonianKernel d (p.1 - p.2) * u p.2 * φ p.1 ≤
          M * ((ball 0 (2 * R)).indicator u p.2 * K_in (p.1 - p.2)) := by
        simp only [K_in, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        exact (mul_le_mul_of_nonneg_left hφ_p
          (mul_nonneg (newtonianKernel_nonneg hd _) (hu_nn p.2))).trans_eq (by ring)
      linarith
    · have hy_norm : 2 * R ≤ ‖p.2‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
      have hy_pos : 0 < ‖p.2‖ := by linarith
      have hxy_ge : ‖p.2‖ / 2 ≤ ‖p.1 - p.2‖ := by
        have htri := norm_sub_norm_le p.2 p.1; rw [norm_sub_rev] at htri; linarith
      have hK_le : TauCeti.newtonianKernel d (p.1 - p.2) ≤
          (2 : ℝ) ^ ((d : ℝ) - 2) * TauCeti.newtonianKernel d (0 - p.2) := by
        rw [TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_def, zero_sub, norm_neg]
        have hrpow : ‖p.1 - p.2‖ ^ (2 - (d : ℝ)) ≤
            (2 : ℝ) ^ ((d : ℝ) - 2) * ‖p.2‖ ^ (2 - (d : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith)).trans_eq <| by
            rw [Real.div_rpow hy_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              show -(2 - (d : ℝ)) = (d : ℝ) - 2 by ring, mul_comm]
        exact (mul_le_mul_of_nonneg_left hrpow (newtonianConst_pos hd).le).trans_eq (by ring)
      have hle2 : TauCeti.newtonianKernel d (p.1 - p.2) * u p.2 * φ p.1 ≤
          (ball (0 : Euc d) R).indicator (fun _ ↦ M) p.1 *
            ((2 : ℝ) ^ ((d : ℝ) - 2) * (TauCeti.newtonianKernel d (0 - p.2) * u p.2)) := by
        rw [Set.indicator_of_mem hx]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hK_le (hu_nn p.2)) hφ_p (hφ_nn p.1)
          (mul_nonneg (mul_nonneg (by positivity) (newtonianKernel_nonneg hd _))
            (hu_nn p.2))).trans_eq (by ring)
      linarith
  · rw [le_antisymm (by simpa [hx] using hφ_le p.1) (hφ_nn p.1), mul_zero]; linarith

private lemma integrable_newtonianConvPotential_mul_of_hasCompactSupport {d : ℕ} (hd : 3 ≤ d)
    {u φ : Euc d → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    Integrable (fun x ↦ newtonianConvPotential d u x * φ x) volume := by
  refine (integrable_newtonianKernel_prod_mul_of_hasCompactSupport hd hu_nn hconv
    hφ_cont hφ_supp hφ_nn).integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [integral_mul_const, newtonianConvPotential_eq_integral]

/-- **Gressman--Krieger--Strain nonlocal weighted Poincaré inequality (compactly supported test
profiles).** For `d ≥ 3`, `p > 0`, `u ≥ 0` with `y ↦ G_d(x - y) u(y)` integrable for every `x`,
and every `w ∈ C_c¹(ℝ^d)` satisfying `0 ≤ w ≤ u^(p / 2)`,
`∫ w^(2(p + 1) / p) ≤ ((p + 1) / p)² ∫ a_d[u] ‖∇w‖²`. -/
theorem gks_nonlocal_poincare_compactSupport {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p)
    {u w : EuclideanSpace ℝ (Fin d) → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    (hw_diff : ContDiff ℝ 1 w) (hw_supp : HasCompactSupport w)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_le : ∀ x, w x ≤ u x ^ (p / 2)) :
    (∫ x, w x ^ (2 * (p + 1) / p)) ≤
      ((p + 1) / p) ^ 2 * ∫ x, newtonianConvPotential d u x * ‖∇ w x‖ ^ 2 := by
  let r : ℝ := (p + 1) / p
  have hr1 : 1 < r := by
    rw [show r = 1 + 1 / p by dsimp [r]; field_simp]; linarith [one_div_pos.mpr hp]
  have hr_sub : r - 1 = 1 / p := by dsimp [r]; field_simp; ring
  let ρ : Euc d → ℝ := fun x ↦ w x ^ r
  have hρ_diff : ContDiff ℝ 1 ρ := contDiff_rpow_of_nonneg hr1 hw_diff hw_nn
  have hρ_supp : HasCompactSupport ρ := hasCompactSupport_rpow_of_nonneg (by linarith) hw_supp
  have hρ_grad : ∀ x, ∇ ρ x = (r * w x ^ (1 / p)) • ∇ w x := fun x ↦ by
    simpa [ρ, hr_sub] using gradient_rpow_of_nonneg hr1 hw_diff hw_nn x
  obtain ⟨hH_int, hId⟩ := integral_sq_eq_prod_inner_grad_newtonianKernel hd hρ_diff hρ_supp
  have hρ_sq : (∫ x, w x ^ (2 * (p + 1) / p)) = ∫ x, ρ x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp [ρ, r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_nn x)]; congr 1; ring)
  let F₁ : Euc d × Euc d → ℝ :=
    fun q ↦ TauCeti.newtonianKernel d (q.1 - q.2) * u q.2 * ‖∇ w q.1‖ ^ 2
  have hF₁_int : Integrable F₁ (volume.prod volume) :=
    integrable_newtonianKernel_prod_mul_of_hasCompactSupport hd hu_nn hconv
      ((continuous_gradient_of_contDiff hw_diff).norm.pow 2)
      ((hasCompactSupport_gradient hw_supp).norm.comp_left
        (g := fun s : ℝ ↦ s ^ 2) (zero_pow two_ne_zero)) (fun _ ↦ sq_nonneg _)
  have hF₂_int : Integrable (fun q : Euc d × Euc d ↦ F₁ q.swap) (volume.prod volume) := hF₁_int.swap
  have hH_le : ∀ q : Euc d × Euc d,
      ⟪∇ ρ q.1, ∇ ρ q.2⟫ * TauCeti.newtonianKernel d (q.1 - q.2) ≤
        (1 / 2 : ℝ) * r ^ 2 * (F₁ q + F₁ q.swap) := fun q ↦ by
    dsimp only [F₁, Prod.fst_swap, Prod.snd_swap]
    rw [TauCeti.newtonianKernel_sub_comm d q.2 q.1, hρ_grad q.1, hρ_grad q.2,
      real_inner_smul_left, real_inner_smul_right]
    have hw_pow : ∀ z, w z ^ (2 / p) ≤ u z := fun z ↦
      (Real.rpow_le_rpow (hw_nn z) (hw_le z) (by positivity)).trans_eq <| by
        rw [← Real.rpow_mul (hu_nn z), show (p / 2) * (2 / p) = 1 by field_simp, Real.rpow_one]
    have hw_sq : ∀ z, (w z ^ (1 / p)) ^ 2 = w z ^ (2 / p) := fun z ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_nn z)]; congr 1; ring
    have ha_nn : 0 ≤ r * w q.1 ^ (1 / p) := mul_nonneg (by linarith) (Real.rpow_nonneg (hw_nn _) _)
    have hb_nn : 0 ≤ r * w q.2 ^ (1 / p) := mul_nonneg (by linarith) (Real.rpow_nonneg (hw_nn _) _)
    have hyoung : 2 * ((w q.2 ^ (1 / p) * ‖∇ w q.1‖) * (w q.1 ^ (1 / p) * ‖∇ w q.2‖)) ≤
        w q.2 ^ (2 / p) * ‖∇ w q.1‖ ^ 2 + w q.1 ^ (2 / p) * ‖∇ w q.2‖ ^ 2 := by
      rw [← hw_sq, ← hw_sq]
      nlinarith [sq_nonneg (w q.2 ^ (1 / p) * ‖∇ w q.1‖ - w q.1 ^ (1 / p) * ‖∇ w q.2‖)]
    have hstep1 : r * w q.1 ^ (1 / p) * (r * w q.2 ^ (1 / p) * ⟪∇ w q.1, ∇ w q.2⟫) ≤
        (1 / 2 : ℝ) * r ^ 2 * (u q.2 * ‖∇ w q.1‖ ^ 2 + u q.1 * ‖∇ w q.2‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hb_nn)
        ha_nn).trans <| (show _ = (1 / 2 : ℝ) * r ^ 2 *
          (2 * ((w q.2 ^ (1 / p) * ‖∇ w q.1‖) * (w q.1 ^ (1 / p) * ‖∇ w q.2‖))) by ring).trans_le <|
        mul_le_mul_of_nonneg_left (hyoung.trans (add_le_add
          (mul_le_mul_of_nonneg_right (hw_pow q.2) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (hw_pow q.1) (sq_nonneg _)))) (by positivity)
    exact (mul_le_mul_of_nonneg_right hstep1 (newtonianKernel_nonneg hd _)).trans_eq (by ring)
  rw [hρ_sq, hId]
  calc ∫ q, ⟪∇ ρ q.1, ∇ ρ q.2⟫ * TauCeti.newtonianKernel d (q.1 - q.2) ∂(volume.prod volume)
      ≤ ∫ q : Euc d × Euc d, (1 / 2 : ℝ) * r ^ 2 * (F₁ q + F₁ q.swap) ∂(volume.prod volume) :=
        integral_mono hH_int ((hF₁_int.add hF₂_int).const_mul _) hH_le
    _ = (1 / 2 : ℝ) * r ^ 2 * ((∫ q, F₁ q ∂(volume.prod volume)) +
          ∫ q : Euc d × Euc d, F₁ q.swap ∂(volume.prod volume)) := by
        rw [integral_const_mul, integral_add hF₁_int hF₂_int]
    _ = r ^ 2 * ∫ q, F₁ q ∂(volume.prod volume) := by rw [integral_prod_swap F₁]; ring
    _ = ((p + 1) / p) ^ 2 * ∫ x, newtonianConvPotential d u x * ‖∇ w x‖ ^ 2 := by
        rw [integral_prod F₁ hF₁_int]; congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp [F₁]; rw [integral_mul_const, newtonianConvPotential_eq_integral]

end CompactSupportPoincare

/-! ### 3. Whole-Space and Supercritical Gressman--Krieger--Strain Inequalities -/

section WholeSpacePoincare

private lemma gradient_mul {d : ℕ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x :=
  (InnerProductSpace.toDual ℝ (Euc d)).injective (by ext v; simp [fderiv_fun_mul hf hg])

private lemma gradient_comp_const_smul {d : ℕ} {f : Euc d → ℝ} (c : ℝ) {x : Euc d}
    (hf : DifferentiableAt ℝ f (c • x)) : ∇ (fun y ↦ f (c • y)) x = c • ∇ f (c • x) := by
  let L : Euc d →L[ℝ] Euc d := c • ContinuousLinearMap.id ℝ (Euc d)
  have hfd : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L x)).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  have heq : (fun y ↦ f (c • y)) = f ∘ L := rfl
  refine (InnerProductSpace.toDual ℝ (Euc d)).injective ?_
  ext v; rw [toDual_apply_apply, inner_gradient_left, heq, hfd.fderiv]; simp [L]

private lemma norm_add_sq_le_one_add {d : ℕ} (ξ ζ : Euc d) {δ : ℝ} (hδ : 0 < δ) :
    ‖ξ + ζ‖ ^ 2 ≤ (1 + δ) * ‖ξ‖ ^ 2 + (1 + δ⁻¹) * ‖ζ‖ ^ 2 := by
  have hd0 : δ ≠ 0 := hδ.ne'
  have hid : (δ * ‖ξ‖ ^ 2 + δ⁻¹ * ‖ζ‖ ^ 2) - δ⁻¹ * (δ * ‖ξ‖ - ‖ζ‖) ^ 2 = 2 * (‖ξ‖ * ‖ζ‖) := by
    field_simp; ring
  linarith [norm_add_sq_real ξ ζ, real_inner_le_norm ξ ζ,
    show 0 ≤ δ⁻¹ * (δ * ‖ξ‖ - ‖ζ‖) ^ 2 by positivity]

private lemma hasCompactSupport_bump_inv_smul {d : ℕ} (χ : ContDiffBump (0 : Euc d))
    (hχ_out : χ.rOut = 2) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x : Euc d ↦ χ (R⁻¹ • x)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) (2 * R)) fun x hx ↦ ?_
  have hx_lt : 2 * R < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hx
  refine χ.zero_of_le_dist ?_
  rw [hχ_out, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR, mul_comm]; exact hx_lt.le

private lemma bump_cutoff_error_tendsto_zero {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    {u : Euc d → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    (hup_cont : Continuous fun x : Euc d ↦ u x ^ p)
    (hext_int : IntegrableOn (fun x ↦ newtonianConvPotential d u x * u x ^ p / ‖x‖ ^ 2)
      (ball (0 : Euc d) 1)ᶜ)
    (χ : ContDiffBump (0 : Euc d)) (hχ_in : χ.rIn = 1) (hχ_out : χ.rOut = 2) :
    (∀ n : ℕ, Integrable (fun x : Euc d ↦ newtonianConvPotential d u x *
        (u x ^ p * ‖∇ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x‖ ^ 2)) volume) ∧
      Tendsto (fun n : ℕ ↦ ∫ x : Euc d, newtonianConvPotential d u x *
        (u x ^ p * ‖∇ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x‖ ^ 2)) atTop (𝓝 0) := by
  have ha_meas := aestronglyMeasurable_newtonianConvPotential
    (aestronglyMeasurable_of_newtonianKernel_integrable hd hconv)
  have ha_nn : ∀ x, 0 ≤ newtonianConvPotential d u x := newtonianConvPotential_nonneg hd hu_nn
  have hχ_diff : ContDiff ℝ 1 (χ : Euc d → ℝ) := χ.contDiff
  have hχ_grad_cont := continuous_gradient_of_contDiff hχ_diff
  have hχ_grad_supp := hasCompactSupport_gradient (f := (χ : Euc d → ℝ)) χ.hasCompactSupport
  obtain ⟨L₀, hL₀⟩ := hχ_grad_cont.norm.bounded_above_of_compact_support hχ_grad_supp.norm
  let L : ℝ := max L₀ 0
  have hχ_grad_le : ∀ z, ‖∇ (χ : Euc d → ℝ) z‖ ≤ L := fun z ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hL₀ z).trans (le_max_left L₀ 0))
  have hχ_grad_zero_in : ∀ {z : Euc d}, ‖z‖ < 1 → ∇ (χ : Euc d → ℝ) z = 0 := fun {z} hz ↦
    (χ.eventuallyEq_one_of_mem_ball (by simpa [mem_ball_zero_iff, hχ_in] using hz)).gradient_eq
      |>.trans (gradient_fun_const z 1)
  have hχ_grad_zero_out : ∀ {z : Euc d}, 2 < ‖z‖ → ∇ (χ : Euc d → ℝ) z = 0 := fun {z} hz ↦ by
    refine (Filter.EventuallyEq.gradient_eq ?_).trans (gradient_fun_const z 0)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y (hy : 2 < ‖y‖)
    exact χ.zero_of_le_dist (by simpa [dist_zero_right, hχ_out] using hy.le)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_ge1 : ∀ n, 1 ≤ R n := fun n ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_pos : ∀ n, 0 < R n := fun n ↦ lt_of_lt_of_le zero_lt_one (hR_ge1 n)
  let χ_seq : ℕ → Euc d → ℝ := fun n y ↦ χ ((R n)⁻¹ • y)
  let err : ℕ → Euc d → ℝ :=
    fun n x ↦ newtonianConvPotential d u x * (u x ^ p * ‖∇ (χ_seq n) x‖ ^ 2)
  let bound : Euc d → ℝ := fun x ↦ 4 * L ^ 2 * (ball (0 : Euc d) 1)ᶜ.indicator
    (fun y ↦ newtonianConvPotential d u y * u y ^ p / ‖y‖ ^ 2) x
  have hbound_int : Integrable bound volume :=
    ((integrable_indicator_iff measurableSet_ball.compl).mpr hext_int).const_mul (4 * L ^ 2)
  have herr_meas : ∀ n, AEStronglyMeasurable (err n) volume := fun n ↦
    ha_meas.mul (hup_cont.mul ((continuous_gradient_of_contDiff
      (hχ_diff.comp (contDiff_id.const_smul (R n)⁻¹))).norm.pow 2)).aestronglyMeasurable
  have herr_le : ∀ n x, ‖err n x‖ ≤ bound x := fun n x ↦ by
    rw [Real.norm_of_nonneg
      (mul_nonneg (ha_nn x) (mul_nonneg (Real.rpow_nonneg (hu_nn x) _) (sq_nonneg _)))]
    have hgrad_eq : ∇ (χ_seq n) x = (R n)⁻¹ • ∇ (χ : Euc d → ℝ) ((R n)⁻¹ • x) :=
      gradient_comp_const_smul (R n)⁻¹ ((hχ_diff.differentiable one_ne_zero) _)
    have hbound_nn : 0 ≤ bound x := mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ ↦
      div_nonneg (mul_nonneg (ha_nn y) (Real.rpow_nonneg (hu_nn y) _)) (sq_nonneg _)) x)
    by_cases hx_in : ‖x‖ < R n
    · have hz : ‖(R n)⁻¹ • x‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR_pos n), inv_mul_lt_iff₀ (hR_pos n)]
        linarith
      simp [hgrad_eq, hχ_grad_zero_in hz, hbound_nn]
    · push Not at hx_in
      by_cases hx_out : 2 * R n < ‖x‖
      · have hz : 2 < ‖(R n)⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR_pos n),
            lt_inv_mul_iff₀ (hR_pos n)]; linarith
        simp [hgrad_eq, hχ_grad_zero_out hz, hbound_nn]
      · push Not at hx_out
        have hx_ge1 : 1 ≤ ‖x‖ := (hR_ge1 n).trans hx_in
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx_ge1
        have hinv_le : (R n)⁻¹ ≤ 2 / ‖x‖ := by
          rw [inv_le_comm₀ (hR_pos n) (div_pos zero_lt_two hx_pos), inv_div,
            div_le_iff₀ zero_lt_two]; linarith
        have hgrad_le : ‖∇ (χ_seq n) x‖ ≤ 2 * L / ‖x‖ := by
          rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR_pos n)]
          exact (mul_le_mul hinv_le (hχ_grad_le _) (norm_nonneg _) (by positivity)).trans_eq
            (by ring)
        have hgrad_sq : ‖∇ (χ_seq n) x‖ ^ 2 ≤ 4 * L ^ 2 / ‖x‖ ^ 2 :=
          (sq_le_sq' (by linarith [norm_nonneg (∇ (χ_seq n) x)]) hgrad_le).trans_eq (by ring)
        dsimp only [bound]
        rw [Set.indicator_of_mem (show x ∈ (ball 0 1)ᶜ by simpa [mem_ball_zero_iff] using hx_ge1)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_sq
          (Real.rpow_nonneg (hu_nn x) _)) (ha_nn x)).trans_eq (by ring)
  have herr_tendsto : ∀ x, Tendsto (fun n ↦ err n x) atTop (𝓝 0) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_; obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : ‖(R n)⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR_pos n), inv_mul_lt_iff₀ (hR_pos n)]
      dsimp [R]; linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
    dsimp only [err, χ_seq]; simp [gradient_comp_const_smul (R n)⁻¹
      ((hχ_diff.differentiable one_ne_zero) _), hχ_grad_zero_in hz]
  exact ⟨fun n ↦ hbound_int.mono' (herr_meas n) (ae_of_all _ (herr_le n)), by
    simpa using tendsto_integral_of_dominated_convergence bound herr_meas hbound_int
      (fun n ↦ ae_of_all _ (herr_le n)) (ae_of_all _ herr_tendsto)⟩

/-- **Gressman--Krieger--Strain nonlocal weighted Poincaré inequality (whole-space form).**
For `d ≥ 3` and `p > 0`, let `u ≥ 0` satisfy `y ↦ G_d(x - y) u(y) ∈ L¹(ℝ^d)` for all `x`,
`u^(p / 2) ∈ C¹(ℝ^d)`, `a_d[u] ‖∇(u^(p / 2))‖² ∈ L¹(ℝ^d)`, and
`x ↦ a_d[u](x) u(x)^p / ‖x‖² ∈ L¹(ℝ^d \ B(0, 1))`. Then `u^(p + 1) ∈ L¹(ℝ^d)` and
`∫ u^(p + 1) ≤ ((p + 1) / p)² ∫ a_d[u] ‖∇(u^(p / 2))‖²`. -/
theorem gks_nonlocal_poincare {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hconv : ∀ x, Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * u y))
    (hup2_diff : ContDiff ℝ 1 (fun x ↦ u x ^ (p / 2)))
    (hgrad_int : Integrable (fun x ↦ newtonianConvPotential d u x *
      ‖∇ (fun y ↦ u y ^ (p / 2)) x‖ ^ 2))
    (hext_int : IntegrableOn (fun x ↦ newtonianConvPotential d u x * u x ^ p / ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) :
    Integrable (fun x ↦ u x ^ (p + 1)) ∧ (∫ x, u x ^ (p + 1)) ≤ ((p + 1) / p) ^ 2 *
      ∫ x, newtonianConvPotential d u x * ‖∇ (fun y ↦ u y ^ (p / 2)) x‖ ^ 2 := by
  let v : Euc d → ℝ := fun x ↦ u x ^ (p / 2)
  have hv_sq : ∀ x, v x ^ 2 = u x ^ p := fun x ↦ by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_nn x)]; norm_num
  have hv_pow : ∀ x, v x ^ (2 * (p + 1) / p) = u x ^ (p + 1) := fun x ↦ by
    dsimp [v]
    rw [← Real.rpow_mul (hu_nn x), show (p / 2) * (2 * (p + 1) / p) = p + 1 by field_simp]
  have ha_nn : ∀ x, 0 ≤ newtonianConvPotential d u x := newtonianConvPotential_nonneg hd hu_nn
  let χ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨herr_int, hint_err_lim⟩ := bump_cutoff_error_tendsto_zero hd hu_nn hconv
    (by simp_rw [← hv_sq]; exact hup2_diff.continuous.pow 2) hext_int χ rfl rfl
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
  let χ_seq : ℕ → Euc d → ℝ := fun n x ↦ χ ((R n)⁻¹ • x)
  let w_seq : ℕ → Euc d → ℝ := fun n x ↦ χ_seq n x * v x
  let err : ℕ → Euc d → ℝ :=
    fun n x ↦ newtonianConvPotential d u x * (u x ^ p * ‖∇ (χ_seq n) x‖ ^ 2)
  have hχ_seq_diff : ∀ n, ContDiff ℝ 1 (χ_seq n) :=
    fun n ↦ χ.contDiff.comp (contDiff_id.const_smul (R n)⁻¹)
  have hw_seq_diff : ∀ n, ContDiff ℝ 1 (w_seq n) := fun n ↦ (hχ_seq_diff n).mul hup2_diff
  have hw_seq_supp : ∀ n, HasCompactSupport (w_seq n) :=
    fun n ↦ (hasCompactSupport_bump_inv_smul χ rfl (hR_pos n)).mul_right
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ Real.rpow_nonneg (hu_nn x) _
  have hw_seq_nn : ∀ n x, 0 ≤ w_seq n x := fun n x ↦ mul_nonneg (χ.nonneg' _) (hv_nn x)
  let I_grad : ℝ := ∫ x, newtonianConvPotential d u x * ‖∇ v x‖ ^ 2
  have hI_grad_nn : 0 ≤ I_grad := integral_nonneg fun x ↦ mul_nonneg (ha_nn x) (sq_nonneg _)
  have hfatou_bound : ∀ {δ : ℝ}, 0 < δ → (∫⁻ x, ENNReal.ofReal (u x ^ (p + 1))) ≤
      ENNReal.ofReal (((p + 1) / p) ^ 2 * ((1 + δ) * I_grad)) := fun {δ} hδ ↦ by
    have hn_le : ∀ n, (∫ x, w_seq n x ^ (2 * (p + 1) / p)) ≤
        ((p + 1) / p) ^ 2 * ((1 + δ) * I_grad + (1 + δ⁻¹) * ∫ x, err n x) := fun n ↦ by
      have hgks := gks_nonlocal_poincare_compactSupport hd hp hu_nn hconv (hw_seq_diff n)
        (hw_seq_supp n) (hw_seq_nn n) (fun x ↦ mul_le_of_le_one_left (hv_nn x) χ.le_one)
      have hgrad_wn_int := integrable_newtonianConvPotential_mul_of_hasCompactSupport hd hu_nn hconv
        ((continuous_gradient_of_contDiff (hw_seq_diff n)).norm.pow 2)
        ((hasCompactSupport_gradient (hw_seq_supp n)).norm.comp_left
          (g := fun s : ℝ ↦ s ^ 2) (zero_pow two_ne_zero)) (fun _ ↦ sq_nonneg _)
      have hpt : ∀ x, newtonianConvPotential d u x * ‖∇ (w_seq n) x‖ ^ 2 ≤
          (1 + δ) * (newtonianConvPotential d u x * ‖∇ v x‖ ^ 2) + (1 + δ⁻¹) * err n x := fun x ↦ by
        have hgm := gradient_mul ((hχ_seq_diff n).differentiable one_ne_zero x)
          (hup2_diff.differentiable one_ne_zero x)
        have hsq := norm_add_sq_le_one_add (χ_seq n x • ∇ v x) (v x • ∇ (χ_seq n) x) hδ
        have hξ : ‖χ_seq n x • ∇ v x‖ ^ 2 ≤ ‖∇ v x‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (χ.nonneg' _), mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (by nlinarith [χ.nonneg' ((R n)⁻¹ • x), (χ.le_one : χ ((R n)⁻¹ • x) ≤ 1)])
        have hwn_sq : ‖∇ (w_seq n) x‖ ^ 2 ≤
            (1 + δ) * ‖∇ v x‖ ^ 2 + (1 + δ⁻¹) * (u x ^ p * ‖∇ (χ_seq n) x‖ ^ 2) := by
          change ‖∇ (fun y ↦ χ_seq n y * v y) x‖ ^ 2 ≤ _; rw [hgm]
          exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hξ (by positivity))
            (by rw [norm_smul, Real.norm_of_nonneg (hv_nn x), mul_pow, hv_sq]))
        exact (mul_le_mul_of_nonneg_left hwn_sq (ha_nn x)).trans_eq (by dsimp [err]; ring)
      let g₁ : Euc d → ℝ := fun x ↦ (1 + δ) * (newtonianConvPotential d u x * ‖∇ v x‖ ^ 2)
      let g₂ : Euc d → ℝ := fun x ↦ (1 + δ⁻¹) * err n x
      have hg₁ : Integrable g₁ := hgrad_int.const_mul (1 + δ)
      have hg₂ : Integrable g₂ := (herr_int n).const_mul (1 + δ⁻¹)
      refine hgks.trans ((mul_le_mul_of_nonneg_left
        (integral_mono hgrad_wn_int (hg₁.add hg₂) hpt) (sq_nonneg _)).trans_eq ?_)
      dsimp only [Pi.add_apply]; rw [integral_add hg₁ hg₂]
      simp only [g₁, g₂, integral_const_mul, I_grad]
    have hwn_meas : ∀ n, Measurable fun x ↦ ENNReal.ofReal (w_seq n x ^ (2 * (p + 1) / p)) :=
      fun n ↦ (((hw_seq_diff n).continuous.rpow_const
        fun _ ↦ Or.inr (by positivity)).measurable).ennreal_ofReal
    have hpt_lim : ∀ x, ENNReal.ofReal (u x ^ (p + 1)) ≤
        liminf (fun n ↦ ENNReal.ofReal (w_seq n x ^ (2 * (p + 1) / p))) atTop := fun x ↦ by
      have hev : (fun n ↦ ENNReal.ofReal (w_seq n x ^ (2 * (p + 1) / p))) =ᶠ[atTop]
          fun _ ↦ ENNReal.ofReal (u x ^ (p + 1)) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hz : (R n)⁻¹ • x ∈ closedBall (0 : Euc d) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (hR_pos n), inv_mul_le_iff₀ (hR_pos n), mul_one]
          dsimp [R]; linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
        simp [w_seq, χ_seq, χ.one_of_mem_closedBall hz, hv_pow]
      rw [Filter.liminf_congr hev, liminf_const]
    have hwn_int : ∀ n, Integrable (fun x ↦ w_seq n x ^ (2 * (p + 1) / p)) volume := fun n ↦
      ((hw_seq_diff n).continuous.rpow_const fun _ ↦ Or.inr (by positivity))
        |>.integrable_of_hasCompactSupport
          (hasCompactSupport_rpow_of_nonneg (by positivity) (hw_seq_supp n))
    have hrhs_tendsto : Tendsto (fun n ↦ ENNReal.ofReal
          (((p + 1) / p) ^ 2 * ((1 + δ) * I_grad + (1 + δ⁻¹) * ∫ x, err n x)))
        atTop (𝓝 (ENNReal.ofReal (((p + 1) / p) ^ 2 * ((1 + δ) * I_grad)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 := (hint_err_lim.const_mul (1 + δ⁻¹)).const_add ((1 + δ) * I_grad)
      rw [mul_zero, add_zero] at h0; exact h0.const_mul (((p + 1) / p) ^ 2)
    refine (lintegral_mono hpt_lim).trans ((lintegral_liminf_le hwn_meas).trans ?_)
    refine (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)).trans_eq hrhs_tendsto.liminf_eq
    rw [← ofReal_integral_eq_lintegral_ofReal (hwn_int n)
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hw_seq_nn n x) _)]
    exact ENNReal.ofReal_le_ofReal (hn_le n)
  have hup1_cont : Continuous fun x : Euc d ↦ u x ^ (p + 1) := by
    simp_rw [← hv_pow]; exact hup2_diff.continuous.rpow_const fun _ ↦ Or.inr (by positivity)
  have hup1_nn : ∀ x, 0 ≤ u x ^ (p + 1) := fun x ↦ Real.rpow_nonneg (hu_nn x) _
  have hup1_int : Integrable (fun x ↦ u x ^ (p + 1)) volume :=
    ⟨hup1_cont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hup1_nn)).mpr
      (lt_of_le_of_lt (hfatou_bound zero_lt_one) ENNReal.ofReal_lt_top)⟩
  refine ⟨hup1_int, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let C : ℝ := ((p + 1) / p) ^ 2 * I_grad
  let δ : ℝ := ε / (C + 1)
  have hle_real : (∫ x, u x ^ (p + 1)) ≤ ((p + 1) / p) ^ 2 * ((1 + δ) * I_grad) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
      (mul_nonneg (by have : 0 < δ := div_pos hε (by positivity); positivity)
        hI_grad_nn))).mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal hup1_int (ae_of_all _ hup1_nn)]
      exact hfatou_bound (div_pos hε (by positivity))
  have hδC : δ * C ≤ ε := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith [show ((p + 1) / p) ^ 2 * ((1 + δ) * I_grad) = C + δ * C by dsimp [C]; ring]

/-- **Gressman--Krieger--Strain nonlocal weighted Poincaré inequality (supercritical Lebesgue
specialization).** For `d ≥ 3` and `p > d / 2`, if `u ≥ 0`, `u ∈ L¹(ℝ^d)`, `u^p ∈ L¹(ℝ^d)`,
`u^(p / 2) ∈ C¹(ℝ^d)`, and `a_d[u] ‖∇(u^(p / 2))‖² ∈ L¹(ℝ^d)`, then `u^(p + 1) ∈ L¹(ℝ^d)` and
`∫ u^(p + 1) ≤ ((p + 1) / p)² ∫ a_d[u] ‖∇(u^(p / 2))‖²`. -/
theorem gks_nonlocal_poincare_of_supercritical {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    (hp : (d : ℝ) / 2 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu₁ : Integrable u) (hup : Integrable (fun x ↦ u x ^ p))
    (hup2_diff : ContDiff ℝ 1 (fun x ↦ u x ^ (p / 2)))
    (hgrad_int : Integrable (fun x ↦ newtonianConvPotential d u x *
      ‖∇ (fun y ↦ u y ^ (p / 2)) x‖ ^ 2)) :
    Integrable (fun x ↦ u x ^ (p + 1)) ∧ (∫ x, u x ^ (p + 1)) ≤ ((p + 1) / p) ^ 2 *
      ∫ x, newtonianConvPotential d u x * ‖∇ (fun y ↦ u y ^ (p / 2)) x‖ ^ 2 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_pos : 0 < p := by linarith
  have huq : Integrable (fun y ↦ |u y| ^ p) :=
    hup.congr (ae_of_all _ fun y ↦ by dsimp only; rw [abs_of_nonneg (hu_nn y)])
  have hconv := integrable_newtonianKernel_sub_mul_of_supercritical hd hp hu₁ huq
  obtain ⟨M, _, hM⟩ := newtonianConvPotential_bounded_of_supercritical hd hp hu₁ huq
  have ha_meas := aestronglyMeasurable_newtonianConvPotential hu₁.aestronglyMeasurable
  have hext_meas : AEStronglyMeasurable
      (fun x : Euc d ↦ newtonianConvPotential d u x * u x ^ p / ‖x‖ ^ 2) volume := by
    simp_rw [div_eq_mul_inv]; exact (ha_meas.mul hup.aestronglyMeasurable).mul
      ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)
  have hext_int : IntegrableOn (fun x ↦ newtonianConvPotential d u x * u x ^ p / ‖x‖ ^ 2)
      (ball (0 : Euc d) 1)ᶜ := by
    refine ((hup.const_mul M).integrableOn).mono' hext_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx
    have ha_nn : 0 ≤ newtonianConvPotential d u x := newtonianConvPotential_nonneg hd hu_nn x
    rw [Real.norm_of_nonneg
      (div_nonneg (mul_nonneg ha_nn (Real.rpow_nonneg (hu_nn x) _)) (sq_nonneg _))]
    exact (div_le_self (mul_nonneg ha_nn (Real.rpow_nonneg (hu_nn x) _)) (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x)) (Real.rpow_nonneg (hu_nn x) _))
  exact gks_nonlocal_poincare hd hp_pos hu_nn hconv hup2_diff hgrad_int hext_int

end WholeSpacePoincare

/-! ### 4. Sharpness of the Potential-Integrability Hypothesis -/

section Sharpness

/-- Sharpness of the potential-integrability hypothesis in the Gressman--Krieger--Strain
inequality: for `d ≥ 3` and any exponent `p : ℝ`, the constant profile `u ≡ 1` on `ℝ^d` satisfies
`u ≥ 0`, `u^(p / 2) ∈ C¹(ℝ^d)`, and `∇(u^(p / 2)) ≡ 0`, while `y ↦ G_d(0 - y) u(y)` fails to be
integrable and `u^(p + 1)` fails to be integrable on `ℝ^d`. -/
theorem not_gks_conclusion_const_one {d : ℕ} (hd : 3 ≤ d) (p : ℝ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    (∀ x, 0 ≤ u x) ∧ ContDiff ℝ 1 (fun x ↦ u x ^ (p / 2)) ∧
      (∀ x, ∇ (fun y ↦ u y ^ (p / 2)) x = 0) ∧
      ¬ Integrable (fun y ↦ TauCeti.newtonianKernel d (0 - y) * u y) ∧
      ¬ Integrable (fun x ↦ u x ^ (p + 1)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨fun _ ↦ zero_le_one, by simp only [Real.one_rpow]; exact contDiff_const,
    fun x ↦ by simp only [Real.one_rpow]; exact gradient_fun_const x 1, fun hconv ↦ ?_,
    fun hint ↦ ?_⟩
  · have hC_pos : 0 < newtonianConst d := newtonianConst_pos hd
    have hon : IntegrableOn (fun y : Euc d ↦ ‖y‖ ^ (2 - (d : ℝ))) (closedBall 0 1)ᶜ volume :=
      ((hconv.const_mul (newtonianConst d)⁻¹).integrableOn).congr_fun (fun y _ ↦ by
        simp only [mul_one, zero_sub, TauCeti.newtonianKernel_def, norm_neg]
        rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul])
        isClosed_closedBall.measurableSet.compl
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
      finrank_euclideanSpace_fin] at hon; linarith
  · have hon : IntegrableOn (fun x : Euc d ↦ ‖x‖ ^ (0 : ℝ)) (closedBall 0 1)ᶜ volume :=
      hint.integrableOn.congr_fun (fun _ _ ↦ by simp) isClosed_closedBall.measurableSet.compl
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
      finrank_euclideanSpace_fin] at hon; linarith

end Sharpness
end PaperLib.Analysis.PDE.IsotropicLandau
end
