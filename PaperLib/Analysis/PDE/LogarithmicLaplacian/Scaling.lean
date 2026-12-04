module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Logarithmic Laplacian: Scaling Law and Green-Type Integration by Parts

This module establishes two fundamental identities for the pointwise logarithmic Laplacian on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
1. The radial inverse-power annulus formula, invariance of `L_0(ℝⁿ)` and `C^{1,1}_{loc}` under
   positive dilations, and the logarithmic scaling law
   `(-\Delta)^L u_r(r x) = (-\Delta)^L u(x) - (2 \log r) u(x)` and
   `L_\Delta u_r(r x) = L_\Delta u(x) - (2 \log r) u(x)` for `u_r(x) = u(r⁻¹ x)` (`r ≥ 1`).
2. Uniform boundedness of the truncated operator `(-\Delta)^L_\varepsilon u` on compactly
   contained balls `B_r(x₀) ⊂ \overline{B_r(x₀)} ⊂ U`, the quadratic boundary vanishing bound
   `|\psi(x)| ≤ K \|x - y\|^2` for `x ∈ B_r(x₀)` and `y ∉ B_r(x₀)` when
   `\psi ∈ C^{1,1}_{loc}(ℝⁿ)` vanishes outside `B_r(x₀)`, product integrability on
   `B_r(x₀) × B_r(x₀)^c` for any `u ∈ L_0(ℝⁿ)`, and the Green-type integration-by-parts formula
   on balls.

## Main declarations

- `PaperLib.PDE.logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff`,
  `PaperLib.PDE.logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff_inv`: radial
  inverse-power annulus integrals `C_n \int_{B_b(x) \setminus B_a(x)} \|x - y\|^{-n} dy =
  2 \log(b / a)`.
- `PaperLib.PDE.InLogTailSpace.comp_inv_smul`, `PaperLib.PDE.IsC11LocOn.comp_inv_smul`:
  preservation of `L_0(ℝⁿ)` and `C^{1,1}_{loc}` under `x ↦ r⁻¹ • x` (`r > 0`).
- `PaperLib.PDE.logLaplacianPVTrunc_comp_inv_smul`,
  `PaperLib.PDE.logLaplacianPV_comp_inv_smul`, `PaperLib.PDE.logLaplacian_comp_inv_smul`:
  truncated, principal-value, and full scaling identities for `r ≥ 1`.
- `PaperLib.PDE.exists_bound_abs_logLaplacianPVTrunc_ball`: uniform bound on
  `(-\Delta)^L_\varepsilon u` on `B_r(x₀)` when `\overline{B_r(x₀)} ⊂ U`.
- `PaperLib.PDE.fderiv_eq_zero_on_sphere_of_eq_zero_compl_ball`,
  `PaperLib.PDE.exists_sq_bound_of_isC11LocOn_ball_supp`: vanishing of `Df` on `\partial B_r(x₀)`
  and quadratic boundary estimate `|\psi(x)| ≤ K \|x - y\|^2`.
- `PaperLib.PDE.integrableOn_mul_div_norm_pow_ball_prod_compl`,
  `PaperLib.PDE.integrableOn_mul_integral_div_norm_pow_compl_ball`: exterior kernel
  integrability on `B_r(x₀) × B_r(x₀)^c` and `B_r(x₀)^c`.
- `PaperLib.PDE.integral_mul_logLaplacianPV_ball_eq`,
  `PaperLib.PDE.integral_mul_logLaplacian_ball_eq`,
  `PaperLib.PDE.integral_mul_logLaplacian_ball_le`: Green-type integration by parts on balls.

## References

- H. Chen and T. Weth, *The Dirichlet problem for the logarithmic Laplacian*, Comm. Partial
  Differential Equations (2019), doi:10.1080/03605302.2019.1611851.
- S. Jarohs, A. Saldaña, and T. Weth, *A new look at the fractional Poisson problem via the
  logarithmic Laplacian*, J. Funct. Anal. (2020), doi:10.1016/j.jfa.2020.108732.
- M. E. Taylor, *Partial Differential Equations I*, Springer, 2010, doi:10.1007/978-1-4419-7055-8.
- L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, doi:10.1007/978-1-4939-1194-3.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-! ### Radial annulus integrals and scaling law -/

section Scaling

variable {n : ℕ}

/-- Radial inverse-power annulus integral: for $n \ge 1$, $x \in \mathbb{R}^n$, and
$0 < a \le b$, $C_n \int_{B_b(x) \setminus B_a(x)} \|x - y\|^{-n}\,\mathrm{d}y =
2 \log(b / a)$. -/
theorem logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff (hn : 1 ≤ n)
    (x : ℝ^[n]) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logLaplacianConst n * ∫ y in ball x b \ ball x a, (1 : ℝ) / ‖x - y‖ ^ n =
      2 * Real.log (b / a) := by
  have : Nontrivial ℝ^[n] :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : ℝ^[n] ↦ v ⟨0, hn⟩) h
      simp at this⟩⟩
  have hpres := measurePreserving_add_right (volume : Measure ℝ^[n]) x
  have hemb := (MeasurableEquiv.addRight x : ℝ^[n] ≃ᵐ ℝ^[n]).measurableEmbedding
  have hpre : (fun z : ℝ^[n] ↦ z + x) ⁻¹' (ball x b \ ball x a) =
      ball (0 : ℝ^[n]) b \ ball (0 : ℝ^[n]) a := by
    ext z
    simp [mem_ball, dist_eq_norm]
  have htrans :
      ∫ y in ball x b \ ball x a, (1 : ℝ) / ‖x - y‖ ^ n =
        ∫ z in ball (0 : ℝ^[n]) b \ ball (0 : ℝ^[n]) a, (1 : ℝ) / ‖z‖ ^ n := by
    rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    refine setIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
      fun z _ ↦ ?_
    simp [norm_neg]
  let f : ℝ → ℝ := (Ico a b).indicator (fun t ↦ (1 : ℝ) / t ^ n)
  have hind :
      ∫ z in ball (0 : ℝ^[n]) b \ ball (0 : ℝ^[n]) a, (1 : ℝ) / ‖z‖ ^ n =
        ∫ z : ℝ^[n], f ‖z‖ := by
    rw [← integral_indicator (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hmem : z ∈ ball (0 : ℝ^[n]) b \ ball (0 : ℝ^[n]) a ↔ ‖z‖ ∈ Ico a b := by
      simp [mem_ball, dist_zero_right, mem_Ico, not_lt, and_comm]
    by_cases hz : ‖z‖ ∈ Ico a b
    · rw [indicator_of_mem (hmem.mpr hz)]
      simp [f, indicator_of_mem hz]
    · rw [indicator_of_notMem (mt hmem.mp hz)]
      simp [f, indicator_of_notMem hz]
  have hrad :
      ∫ z : ℝ^[n], f ‖z‖ =
        (n : ℝ) * volume.real (ball (0 : ℝ^[n]) 1) *
          ∫ t in Ioi (0 : ℝ), t ^ (n - 1) • f t := by
    simpa [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
      MeasureTheory.integral_fun_norm_addHaar (volume : Measure ℝ^[n]) f
  have h1d_eq : EqOn (fun t : ℝ ↦ t ^ (n - 1) • f t)
      ((Ico a b).indicator (fun t : ℝ ↦ t⁻¹)) (Ioi 0) := by
    intro t ht
    by_cases htm : t ∈ Ico a b
    · have ht0 : t ≠ 0 := (ht : 0 < t).ne'
      have hpow : t ^ (n - 1) * t = t ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      simp only [f, smul_eq_mul, indicator_of_mem htm]
      calc t ^ (n - 1) * ((1 : ℝ) / t ^ n)
        = (t ^ (n - 1) * t / t ^ n) * t⁻¹ := by field_simp [ht0]
        _ = (t ^ n / t ^ n) * t⁻¹ := by rw [hpow]
        _ = t⁻¹ := by rw [div_self (pow_ne_zero n ht0), one_mul]
    · simp [f, indicator_of_notMem htm]
  have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have h1d : ∫ t in Ioi (0 : ℝ), t ^ (n - 1) • f t = Real.log (b / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h1d_eq, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr hsub, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab]
    exact integral_inv_of_pos ha (ha.trans_le hab)
  rw [htrans, hind, hrad, h1d, ← mul_assoc, logLaplacianConst_mul_dim_volume_ball_one hn]

/-- Specialization of `logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff` to the
annulus $B_1(x) \setminus B_{r^{-1}}(x)$ for $r \ge 1$. -/
theorem logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff_inv (hn : 1 ≤ n)
    (x : ℝ^[n]) {r : ℝ} (hr : 1 ≤ r) :
    logLaplacianConst n * ∫ y in ball x 1 \ ball x r⁻¹, (1 : ℝ) / ‖x - y‖ ^ n =
      2 * Real.log r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h := logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff hn x
    (inv_pos.mpr hr_pos) (inv_le_one_of_one_le₀ hr)
  simpa [div_inv_eq_mul, one_mul] using h

/-- Positive dilation preserves membership in $L_0(\mathbb{R}^n)$. -/
theorem InLogTailSpace.comp_inv_smul {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u) {r : ℝ}
    (hr : 0 < r) :
    InLogTailSpace (fun x ↦ u (r⁻¹ • x)) := by
  rw [inLogTailSpace_iff] at hu ⊢
  have hcomp : Integrable (fun y : ℝ^[n] ↦ u (r⁻¹ • y) / (1 + ‖r⁻¹ • y‖ ^ n)) volume :=
    hu.comp_smul (inv_ne_zero hr.ne')
  let C : ℝ := max 1 (r⁻¹ ^ n)
  let g : ℝ^[n] → ℝ := fun y ↦ (1 + ‖r⁻¹ • y‖ ^ n) / (1 + ‖y‖ ^ n)
  have hg_cont : Continuous g :=
    (continuous_const.add ((continuous_id.const_smul r⁻¹).norm.pow n)).div
      (continuous_const.add (continuous_norm.pow n)) (fun y ↦ by positivity)
  have hg_bound : ∀ᵐ y ∂volume, ‖g y‖ ≤ C := by
    refine Eventually.of_forall fun y ↦ ?_
    have hden : 0 < 1 + ‖y‖ ^ n := by positivity
    have hnum_nn : 0 ≤ 1 + ‖r⁻¹ • y‖ ^ n := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden.le), div_le_iff₀ hden]
    have hnorm : ‖r⁻¹ • y‖ ^ n = r⁻¹ ^ n * ‖y‖ ^ n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow]
    have h1 : (1 : ℝ) ≤ C := le_max_left _ _
    have hrn : r⁻¹ ^ n ≤ C := le_max_right _ _
    have hyn : 0 ≤ ‖y‖ ^ n := pow_nonneg (norm_nonneg y) n
    rw [hnorm]
    nlinarith
  have hprod : Integrable (fun y : ℝ^[n] ↦
      g y * (u (r⁻¹ • y) / (1 + ‖r⁻¹ • y‖ ^ n))) volume :=
    hcomp.bdd_mul hg_cont.aestronglyMeasurable hg_bound
  refine hprod.congr (Eventually.of_forall fun y ↦ ?_)
  have h1 : 1 + ‖r⁻¹ • y‖ ^ n ≠ 0 := by positivity
  have h2 : 1 + ‖y‖ ^ n ≠ 0 := by positivity
  dsimp only [g]
  field_simp [h1, h2]

/-- Positive dilation preserves $C^{1,1}_{\mathrm{loc}}$ regularity on preimages. -/
theorem IsC11LocOn.comp_inv_smul {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]} (hu : IsC11LocOn u U)
    {r : ℝ} (hr : 0 < r) :
    IsC11LocOn (fun x ↦ u (r⁻¹ • x)) ((fun x ↦ r⁻¹ • x) ⁻¹' U) := by
  rw [isC11LocOn_iff] at hu ⊢
  have hcont : Continuous (fun x : ℝ^[n] ↦ r⁻¹ • x) := continuous_id.const_smul r⁻¹
  have hdiff : DifferentiableOn ℝ (fun x ↦ u (r⁻¹ • x)) ((fun x ↦ r⁻¹ • x) ⁻¹' U) :=
    hu.1.comp (differentiable_id.const_smul r⁻¹).differentiableOn (mapsTo_preimage _ _)
  refine ⟨hdiff, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hu.2 hx
  have ht_pre : (fun y : ℝ^[n] ↦ r⁻¹ • y) ⁻¹' t ∈
      𝓝[(fun y : ℝ^[n] ↦ r⁻¹ • y) ⁻¹' U] x :=
    hcont.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _) ht
  refine ⟨‖r⁻¹‖₊ ^ 2 * K, (fun y : ℝ^[n] ↦ r⁻¹ • y) ⁻¹' t, ht_pre, fun y hy z hz ↦ ?_⟩
  change edist (fderiv ℝ (fun w ↦ u (r⁻¹ • w)) y) (fderiv ℝ (fun w ↦ u (r⁻¹ • w)) z) ≤
    ((‖r⁻¹‖₊ ^ 2 * K : ℝ≥0) : ℝ≥0∞) * edist y z
  rw [fderiv_comp_smul r⁻¹ (f := u) (x := y), fderiv_comp_smul r⁻¹ (f := u) (x := z)]
  have hsmul_edist : ∀ a b : ℝ^[n] →L[ℝ] ℝ,
      edist (r⁻¹ • a) (r⁻¹ • b) = (‖r⁻¹‖₊ : ℝ≥0∞) * edist a b := by
    intro a b
    rw [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ENNReal.ofReal_mul (inv_pos.mpr hr).le, ← edist_dist]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hsmul_pts : edist (r⁻¹ • y) (r⁻¹ • z) = (‖r⁻¹‖₊ : ℝ≥0∞) * edist y z := by
    rw [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ENNReal.ofReal_mul (inv_pos.mpr hr).le, ← edist_dist]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  rw [hsmul_edist]
  calc (‖r⁻¹‖₊ : ℝ≥0∞) * edist (fderiv ℝ u (r⁻¹ • y)) (fderiv ℝ u (r⁻¹ • z))
    ≤ (‖r⁻¹‖₊ : ℝ≥0∞) * ((K : ℝ≥0∞) * edist (r⁻¹ • y) (r⁻¹ • z)) :=
      mul_le_mul_of_nonneg_left (hlip hy hz) zero_le
    _ = (‖r⁻¹‖₊ : ℝ≥0∞) * ((K : ℝ≥0∞) * ((‖r⁻¹‖₊ : ℝ≥0∞) * edist y z)) := by
      rw [hsmul_pts]
    _ = ((‖r⁻¹‖₊ ^ 2 * K : ℝ≥0) : ℝ≥0∞) * edist y z := by
      push_cast
      ring

/-- Scaling identity for the truncated singular integral $(-\Delta)^L_{r\varepsilon} u_r(rx)$
when $r \ge 1$ and $0 < \varepsilon < r^{-1}$. -/
theorem logLaplacianPVTrunc_comp_inv_smul {u : ℝ^[n] → ℝ} (hu : InLogTailSpace u)
    (x : ℝ^[n]) {r ε : ℝ} (hε : 0 < ε) (hr : 1 ≤ r) (hεr : ε < r⁻¹) :
    logLaplacianPVTrunc (r * ε) (fun y ↦ u (r⁻¹ • y)) (r • x) =
      logLaplacianPVTrunc ε u x -
        logLaplacianConst n * u x * ∫ y in ball x 1 \ ball x r⁻¹, (1 : ℝ) / ‖x - y‖ ^ n := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [logLaplacianPVTrunc_def, logLaplacianPVTrunc_def]
  let g : ℝ^[n] → ℝ := fun y ↦
    ((ball (r • x) 1).indicator (fun _ ↦ u (r⁻¹ • (r • x))) y - u (r⁻¹ • y)) /
      ‖r • x - y‖ ^ n
  have hsmul_set : r • (ball x ε)ᶜ = (ball (r • x) (r * ε))ᶜ := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', mem_compl_iff, mem_compl_iff,
      mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
    have hnorm : ‖r⁻¹ • y - x‖ = r⁻¹ * ‖y - r • x‖ := by
      rw [show r⁻¹ • y - x = r⁻¹ • (y - r • x) by
        rw [smul_sub, inv_smul_smul₀ hr_pos.ne'], norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos)]
    rw [hnorm, inv_mul_lt_iff₀ hr_pos]
  have hscale :
      ∫ y in (ball (r • x) (r * ε))ᶜ, g y =
        ∫ z in (ball x ε)ᶜ, ((ball x r⁻¹).indicator (fun _ ↦ u x) z - u z) / ‖x - z‖ ^ n := by
    have hsub := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ^[n]) g
      (ball x ε)ᶜ hr_pos
    rw [hsmul_set, finrank_euclideanSpace_fin, smul_eq_mul] at hsub
    have hpow_ne : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
    have hmul : ∫ y in (ball (r • x) (r * ε))ᶜ, g y = r ^ n * ∫ z in (ball x ε)ᶜ, g (r • z) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
    rw [hmul, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun z _ ↦ ?_
    have hball_iff : r • z ∈ ball (r • x) 1 ↔ z ∈ ball x r⁻¹ := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr_pos, inv_eq_one_div, lt_div_iff₀' hr_pos]
    have hnorm_pow : ‖r • x - r • z‖ ^ n = r ^ n * ‖x - z‖ ^ n := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow]
    dsimp only [g]
    rw [inv_smul_smul₀ hr_pos.ne', inv_smul_smul₀ hr_pos.ne', hnorm_pow]
    by_cases hz : z ∈ ball x r⁻¹
    · rw [indicator_of_mem (hball_iff.mpr hz), indicator_of_mem hz]
      field_simp [hpow_ne]
    · rw [indicator_of_notMem (mt hball_iff.mp hz), indicator_of_notMem hz]
      field_simp [hpow_ne]
  have hf1_int : IntegrableOn
      (fun z : ℝ^[n] ↦ ((ball x 1).indicator (fun _ ↦ u x) z - u z) / ‖x - z‖ ^ n)
      (ball x ε)ᶜ volume :=
    integrableOn_logLaplacianPVTrunc_integrand hu x hε
  let f2 : ℝ^[n] → ℝ := (ball x 1 \ ball x r⁻¹).indicator (fun z ↦ u x / ‖x - z‖ ^ n)
  have hf2_on : IntegrableOn (fun z : ℝ^[n] ↦ u x / ‖x - z‖ ^ n)
      (ball x 1 \ ball x r⁻¹) volume :=
    integrableOn_const_div_norm_pow_ball_diff (u x) (inv_pos.mpr hr_pos)
  have hf2_int : IntegrableOn f2 (ball x ε)ᶜ volume := by
    have hmeas : MeasurableSet (ball x 1 \ ball x r⁻¹) :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    exact ((integrable_indicator_iff hmeas).mpr hf2_on).integrableOn
  have hdiff_eq : EqOn
      (fun z : ℝ^[n] ↦ ((ball x r⁻¹).indicator (fun _ ↦ u x) z - u z) / ‖x - z‖ ^ n)
      (fun z : ℝ^[n] ↦
        ((ball x 1).indicator (fun _ ↦ u x) z - u z) / ‖x - z‖ ^ n - f2 z)
      (ball x ε)ᶜ := by
    intro z _
    have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    by_cases hz1 : z ∈ ball x 1
    · by_cases hzr : z ∈ ball x r⁻¹
      · have hnot : z ∉ ball x 1 \ ball x r⁻¹ := fun h ↦ h.2 hzr
        simp [f2, indicator_of_mem hzr, indicator_of_mem hz1, indicator_of_notMem hnot]
      · have hmem : z ∈ ball x 1 \ ball x r⁻¹ := ⟨hz1, hzr⟩
        simp only [f2, indicator_of_notMem hzr, indicator_of_mem hz1, indicator_of_mem hmem]
        ring
    · have hnr : z ∉ ball x r⁻¹ := fun h ↦ hz1 (ball_subset_ball hrinv_le h)
      have hnot : z ∉ ball x 1 \ ball x r⁻¹ := fun h ↦ hz1 h.1
      simp [f2, indicator_of_notMem hnr, indicator_of_notMem hz1, indicator_of_notMem hnot]
  have hf2_val :
      ∫ z in (ball x ε)ᶜ, f2 z =
        u x * ∫ z in ball x 1 \ ball x r⁻¹, (1 : ℝ) / ‖x - z‖ ^ n := by
    have hmeas : MeasurableSet (ball x 1 \ ball x r⁻¹) :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hinter : (ball x ε)ᶜ ∩ (ball x 1 \ ball x r⁻¹) = ball x 1 \ ball x r⁻¹ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_ball,
        and_iff_right_iff_imp]
      intro hz hlt
      exact hz.2 (lt_trans hlt hεr)
    rw [setIntegral_indicator hmeas, hinter]
    have hmul : (fun z : ℝ^[n] ↦ u x / ‖x - z‖ ^ n) =
        fun z : ℝ^[n] ↦ u x * ((1 : ℝ) / ‖x - z‖ ^ n) := by
      ext z; ring
    rw [hmul, integral_const_mul]
  change logLaplacianConst n * ∫ y in (ball (r • x) (r * ε))ᶜ, g y = _
  rw [hscale, setIntegral_congr_fun isOpen_ball.measurableSet.compl hdiff_eq,
    integral_sub hf1_int hf2_int, hf2_val]
  ring

/-- Scaling law for the principal-value logarithmic Laplacian: for $r \ge 1$ and $x \in U$,
$(-\Delta)^L u_r(r x) = (-\Delta)^L u(x) - (2 \log r) u(x)$ where $u_r(y) = u(r^{-1} y)$. -/
theorem logLaplacianPV_comp_inv_smul (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x : ℝ^[n]} (hx : x ∈ U) {r : ℝ} (hr : 1 ≤ r) :
    logLaplacianPV (fun y ↦ u (r⁻¹ • y)) (r • x) =
      logLaplacianPV u x - 2 * Real.log r * u x := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let u_r : ℝ^[n] → ℝ := fun y ↦ u (r⁻¹ • y)
  let U_r : Set ℝ^[n] := (fun y ↦ r⁻¹ • y) ⁻¹' U
  have hu_rL : InLogTailSpace u_r := huL.comp_inv_smul hr_pos
  have hu_rC : IsC11LocOn u_r U_r := huC.comp_inv_smul hr_pos
  have hU_r : IsOpen U_r := hU.preimage (continuous_id.const_smul r⁻¹)
  have hx_r : r • x ∈ U_r := by simpa [U_r, inv_smul_smul₀ hr_pos.ne'] using hx
  have hlim_rhs : Tendsto
      (fun ε ↦ logLaplacianPVTrunc ε u x - 2 * Real.log r * u x)
      (𝓝[>] (0 : ℝ)) (𝓝 (logLaplacianPV u x - 2 * Real.log r * u x)) :=
    (tendsto_logLaplacianPVTrunc hn hU huL huC hx).sub tendsto_const_nhds
  have hmul_tendsto : Tendsto (fun ε : ℝ ↦ r * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := r)).mul (continuousWithinAt_id (s := Ioi 0) (x := 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hr_pos hε
  have hlim_lhs : Tendsto
      (fun ε ↦ logLaplacianPVTrunc (r * ε) u_r (r • x))
      (𝓝[>] (0 : ℝ)) (𝓝 (logLaplacianPV u_r (r • x))) :=
    (tendsto_logLaplacianPVTrunc hn hU_r hu_rL hu_rC hx_r).comp hmul_tendsto
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      logLaplacianPVTrunc (r * ε) u_r (r • x) =
        logLaplacianPVTrunc ε u x - 2 * Real.log r * u x := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hr_pos)] with ε hε
    rw [logLaplacianPVTrunc_comp_inv_smul huL x hε.1 hr hε.2, mul_right_comm,
      logLaplacianConst_mul_integral_one_div_norm_pow_ball_diff_inv hn x hr]
  exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs

/-- Scaling law for the full logarithmic Laplacian: for $r \ge 1$ and $x \in U$,
$L_\Delta u_r(r x) = L_\Delta u(x) - (2 \log r) u(x)$ where $u_r(y) = u(r^{-1} y)$. -/
theorem logLaplacian_comp_inv_smul (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x : ℝ^[n]} (hx : x ∈ U) {r : ℝ} (hr : 1 ≤ r) :
    logLaplacian (fun y ↦ u (r⁻¹ • y)) (r • x) =
      logLaplacian u x - 2 * Real.log r * u x := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [logLaplacian_def, logLaplacian_def,
    logLaplacianPV_comp_inv_smul hn hU huL huC hx hr, inv_smul_smul₀ hr_pos.ne']
  ring

end Scaling

/-! ### Uniform truncation bounds, boundary vanishing, and Green-type integration by parts -/

section IBP

variable {n : ℕ}

private def truncKernel (n : ℕ) (ε : ℝ) (x y : ℝ^[n]) : ℝ :=
  if ε ≤ ‖x - y‖ then (1 : ℝ) / ‖x - y‖ ^ n else 0

private def unitBallInd (x y : ℝ^[n]) : ℝ :=
  if dist x y < 1 then 1 else 0

private lemma measurable_truncKernel (ε : ℝ) :
    Measurable (Function.uncurry (truncKernel n ε)) :=
  Measurable.ite
    (measurableSet_le measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
    (measurable_const.div ((continuous_fst.sub continuous_snd).norm.pow n).measurable)
    measurable_const

private lemma measurable_unitBallInd :
    Measurable (Function.uncurry (unitBallInd (n := n))) :=
  Measurable.ite (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
    measurable_const measurable_const

private lemma abs_truncKernel_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ^[n]) :
    |truncKernel n ε x y| ≤ 1 / ε ^ n := by
  by_cases hxy : ε ≤ ‖x - y‖
  · have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hxy
    simp only [truncKernel, hxy, ↓reduceIte, abs_div, abs_one, abs_of_pos (pow_pos hxy_pos n)]
    exact one_div_le_one_div_of_le (pow_pos hε n) (pow_le_pow_left₀ hε.le hxy n)
  · simp only [truncKernel, hxy, ↓reduceIte, abs_zero]
    positivity

private lemma truncKernel_mul_diff_eq (ε : ℝ) (g : ℝ^[n] → ℝ) (x y : ℝ^[n]) :
    truncKernel n ε x y * (unitBallInd x y * g x - g y) =
      (ball x ε)ᶜ.indicator
        (fun w ↦ ((ball x 1).indicator (fun _ ↦ g x) w - g w) / ‖x - w‖ ^ n) y := by
  have hmem : y ∈ (ball x ε)ᶜ ↔ ε ≤ ‖x - y‖ := by
    simp [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
  have hball : y ∈ ball x 1 ↔ dist x y < 1 := by rw [mem_ball, dist_comm]
  by_cases hy : y ∈ (ball x ε)ᶜ
  · rw [indicator_of_mem hy]
    by_cases hy1 : y ∈ ball x 1
    · simp [truncKernel, unitBallInd, hmem.mp hy, indicator_of_mem hy1, hball.mp hy1]; ring
    · simp [truncKernel, unitBallInd, hmem.mp hy, indicator_of_notMem hy1, mt hball.mpr hy1]; ring
  · rw [indicator_of_notMem hy]
    simp [truncKernel, mt hmem.mpr hy]

private lemma exists_nonneg_bound_closedBall {f : ℝ^[n] → ℝ} {x₀ : ℝ^[n]} {r : ℝ}
    (hf : ContinuousOn f (closedBall x₀ r)) :
    ∃ B ≥ 0, ∀ x ∈ closedBall x₀ r, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hf
  refine ⟨max B 0, le_max_right B 0, fun x hx ↦ ?_⟩
  have h : |f x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
  exact h.trans (le_max_left B 0)

private lemma ratio_norm_pow_le_of_dist_ge {x₀ x y : ℝ^[n]} {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hx : x ∈ ball x₀ r) (hy : y ∈ (ball x ρ)ᶜ) :
    (1 + ‖y‖ ^ n) / ‖x - y‖ ^ n ≤
      1 + 2 ^ n / ρ ^ n + 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n := by
  rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + r := by
    have hdx : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + r := by linarith
  have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hρ hy
  have h1 : 1 / ‖x - y‖ ^ n ≤ 2 ^ n / ρ ^ n :=
    (one_div_le_one_div_of_le (pow_pos hρ n) (pow_le_pow_left₀ hρ.le hy n)).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (pow_pos hρ n).le)
  have hpow : ‖y‖ ^ n ≤ 2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n) := by
    have hyn : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
    calc ‖y‖ ^ n ≤ (‖x‖ + ‖x - y‖) ^ n := pow_le_pow_left₀ (norm_nonneg y) hyn n
      _ ≤ (2 * max ‖x‖ ‖x - y‖) ^ n := pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left ‖x‖ ‖x - y‖, le_max_right ‖x‖ ‖x - y‖]) n
      _ = 2 ^ n * (max ‖x‖ ‖x - y‖) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖x‖ ‖x - y‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg x) n]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (x - y)) n]
  have h2 : ‖y‖ ^ n / ‖x - y‖ ^ n ≤ 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n := by
    calc ‖y‖ ^ n / ‖x - y‖ ^ n
      ≤ (2 ^ n * (‖x‖ ^ n + ‖x - y‖ ^ n)) / ‖x - y‖ ^ n :=
        div_le_div_of_nonneg_right hpow (pow_nonneg hxy_pos.le n)
      _ = 2 ^ n * ‖x‖ ^ n / ‖x - y‖ ^ n + ‖x - y‖ ^ n / ‖x - y‖ ^ n * 2 ^ n := by ring
      _ = 2 ^ n * ‖x‖ ^ n / ‖x - y‖ ^ n + 2 ^ n := by
        rw [div_self (pow_pos hxy_pos n).ne', one_mul]
      _ ≤ 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n := by
        refine add_le_add ?_ le_rfl
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg x) hx_norm n) (by positivity))
          (pow_pos hρ n) (pow_le_pow_left₀ hρ.le hy n)
  rw [add_div]
  linarith

private lemma uniform_ball_lipschitzOn_fderiv {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huC : IsC11LocOn u U) {x₀ : ℝ^[n]} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ U) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∃ K : ℝ≥0,
      (∀ x ∈ ball x₀ r, ball x ρ ⊆ U) ∧
      (∀ x ∈ ball x₀ r, LipschitzOnWith K (fderiv ℝ u) (ball x ρ)) := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall x₀ r).exists_cthickening_subset_open hU hsub
  let Kset : Set ℝ^[n] := cthickening δ (closedBall x₀ r)
  rw [isC11LocOn_iff] at huC
  obtain ⟨K, hlip⟩ :=
    (huC.2.mono hthick).exists_lipschitzOnWith_of_compact (isCompact_closedBall x₀ r).cthickening
  let ρ : ℝ := min δ 1
  have hball_Kset : ∀ x ∈ ball x₀ r, ball x ρ ⊆ Kset := fun x hx ↦
    (ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening (ball_subset_closedBall hx) δ).trans
        (thickening_subset_cthickening δ (closedBall x₀ r)))
  exact ⟨ρ, lt_min hδ one_pos, min_le_right _ _, K, fun x hx ↦ (hball_Kset x hx).trans hthick,
    fun x hx ↦ hlip.mono (hball_Kset x hx)⟩

private lemma abs_second_diff_integral_le {u : ℝ^[n] → ℝ} {x : ℝ^[n]} {ρ ε : ℝ} {K : ℝ≥0}
    (hdiff : DifferentiableOn ℝ u (ball x ρ)) (hlip : LipschitzOnWith K (fderiv ℝ u) (ball x ρ)) :
    |∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
        (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n| ≤
      (K : ℝ) * ∫ h in ball (0 : ℝ^[n]) ρ, ‖h‖ ^ ((2 : ℝ) - n) := by
  have hs : -(Module.finrank ℝ ℝ^[n] : ℝ) < (2 : ℝ) - n := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hball_rpow : IntegrableOn (fun h : ℝ^[n] ↦ ‖h‖ ^ ((2 : ℝ) - n))
      (ball (0 : ℝ^[n]) ρ) volume :=
    TauCeti.integrableOn_norm_rpow_ball hs
  have hI1_int : IntegrableOn
      (fun h : ℝ^[n] ↦ (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
      (ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε) volume :=
    (integrableOn_second_diff_div_norm_pow hdiff hlip).mono_set sdiff_subset
  calc
    |∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
        (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n|
    _ ≤ ∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
          |(2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : ℝ^[n]) ρ \ ball 0 ε))
          (fun h : ℝ^[n] ↦ (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
    _ ≤ ∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε, (K : ℝ) * ‖h‖ ^ ((2 : ℝ) - n) := by
      refine setIntegral_mono_on hI1_int.norm ((hball_rpow.mono_set sdiff_subset).const_mul
        (K : ℝ)) (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun h hh ↦ ?_
      by_cases h0 : h = 0
      · subst h0
        simp only [add_zero, sub_zero, norm_zero]
        rw [show 2 * u x - u x - u x = 0 by ring, zero_div, abs_zero]
        exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg le_rfl _)
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
        rw [abs_div, abs_of_pos (pow_pos hpos n)]
        calc
          |2 * u x - u (x + h) - u (x - h)| / ‖h‖ ^ n
          _ ≤ ((K : ℝ) * ‖h‖ ^ 2) / ‖h‖ ^ n := div_le_div_of_nonneg_right
              (abs_second_diff_le_of_lipschitzOn_fderiv hdiff hlip hh.1) (pow_nonneg hpos.le n)
          _ = (K : ℝ) * ‖h‖ ^ ((2 : ℝ) - n) := by
            rw [mul_div_assoc, Real.rpow_sub hpos, Real.rpow_natCast,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ ∫ h in ball (0 : ℝ^[n]) ρ, (K : ℝ) * ‖h‖ ^ ((2 : ℝ) - n) :=
      setIntegral_mono_set (hball_rpow.const_mul (K : ℝ))
        (Eventually.of_forall fun h ↦ mul_nonneg K.coe_nonneg (Real.rpow_nonneg (norm_nonneg h) _))
        sdiff_subset.eventuallySubset
    _ = (K : ℝ) * ∫ h in ball (0 : ℝ^[n]) ρ, ‖h‖ ^ ((2 : ℝ) - n) := integral_const_mul _ _

private lemma abs_integral_div_norm_pow_le_of_compl {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    {x₀ x : ℝ^[n]} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hx : x ∈ ball x₀ r)
    {S : Set ℝ^[n]} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ (ball x ρ)ᶜ)
    (hS_int : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖x - y‖ ^ n) S volume) :
    |∫ y in S, u y / ‖x - y‖ ^ n| ≤
      (1 + 2 ^ n / ρ ^ n + 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n) *
        ∫ y : ℝ^[n], |u y| / (1 + ‖y‖ ^ n) := by
  let Cρ : ℝ := 1 + 2 ^ n / ρ ^ n + 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n
  have hCρ_nn : 0 ≤ Cρ := by positivity
  have htail_int : Integrable (fun y : ℝ^[n] ↦ |u y| / (1 + ‖y‖ ^ n)) volume := by
    rw [inLogTailSpace_iff] at huL
    refine huL.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n)]
  calc
    |∫ y in S, u y / ‖x - y‖ ^ n|
    _ ≤ ∫ y in S, |u y / ‖x - y‖ ^ n| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict S)
          (fun y : ℝ^[n] ↦ u y / ‖x - y‖ ^ n)
    _ ≤ ∫ y in S, Cρ * (|u y| / (1 + ‖y‖ ^ n)) := by
      refine setIntegral_mono_on hS_int.norm (htail_int.const_mul Cρ).integrableOn hS_meas
        fun y hy ↦ ?_
      have hxy_ge : ρ ≤ ‖x - y‖ := by
        simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hS_sub hy
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hρ hxy_ge
      have h1y_pos : 0 < 1 + ‖y‖ ^ n := by positivity
      rw [abs_div, abs_of_pos (pow_pos hxy_pos n),
        show |u y| / ‖x - y‖ ^ n = (|u y| / (1 + ‖y‖ ^ n)) * ((1 + ‖y‖ ^ n) / ‖x - y‖ ^ n) by
          field_simp [h1y_pos.ne', (pow_pos hxy_pos n).ne'],
        mul_comm Cρ]
      exact mul_le_mul_of_nonneg_left
        (ratio_norm_pow_le_of_dist_ge hr.le hρ hx (hS_sub hy))
        (div_nonneg (abs_nonneg _) h1y_pos.le)
    _ ≤ ∫ y : ℝ^[n], Cρ * (|u y| / (1 + ‖y‖ ^ n)) :=
      setIntegral_le_integral (htail_int.const_mul Cρ)
        (Eventually.of_forall fun y ↦ mul_nonneg hCρ_nn (div_nonneg (abs_nonneg _) (by positivity)))
    _ = Cρ * ∫ y : ℝ^[n], |u y| / (1 + ‖y‖ ^ n) := integral_const_mul _ _

/-- Uniform bound on the truncated singular integral $(-\Delta)^L_\varepsilon u$ on
$B_r(x_0)$ when $\overline{B_r(x_0)} \subset U$ and
$u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$. -/
theorem exists_bound_abs_logLaplacianPVTrunc_ball {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x₀ : ℝ^[n]} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U) :
    ∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ ball x₀ r,
      |logLaplacianPVTrunc ε u x| ≤ M := by
  obtain ⟨ρ, hρ0, hρ1, K, hball_sub, hball_lip⟩ :=
    uniform_ball_lipschitzOn_fderiv hU huC hsub
  obtain ⟨Bu, hBu_nn, hBu⟩ :=
    exists_nonneg_bound_closedBall (((isC11LocOn_iff.mp huC).1.continuousOn).mono hsub)
  let Cρ : ℝ := 1 + 2 ^ n / ρ ^ n + 2 ^ n * (‖x₀‖ + r) ^ n / ρ ^ n + 2 ^ n
  let tailInt : ℝ := ∫ y : ℝ^[n], |u y| / (1 + ‖y‖ ^ n)
  let innerBnd : ℝ := (K : ℝ) * ∫ h in ball (0 : ℝ^[n]) ρ, ‖h‖ ^ ((2 : ℝ) - n)
  let annBnd : ℝ := volume.real (ball (0 : ℝ^[n]) 1) * (Bu / ρ ^ n)
  let M : ℝ := |logLaplacianConst n| * ((1 / 2 : ℝ) * innerBnd + annBnd + 2 * (Cρ * tailInt))
  refine ⟨M, ρ, hρ0, fun ε hε x hx ↦ ?_⟩
  rw [logLaplacianPVTrunc_eq_decomp huL hε.1 hε.2 hρ1]
  have hI1 := abs_second_diff_integral_le (ε := ε)
    ((isC11LocOn_iff.mp huC).1.mono (hball_sub x hx)) (hball_lip x hx)
  have hI2_ux : IntegrableOn (fun y : ℝ^[n] ↦ u x / ‖x - y‖ ^ n) (ball x 1 \ ball x ρ) volume :=
    integrableOn_const_div_norm_pow_ball_diff (u x) hρ0
  have hI2_uy : IntegrableOn (fun y : ℝ^[n] ↦ u y / ‖x - y‖ ^ n) (ball x 1 \ ball x ρ) volume :=
    (integrableOn_div_norm_pow_compl_ball huL x hρ0).mono_set (fun _ h ↦ h.2)
  have hI2_ux_abs : |∫ y in ball x 1 \ ball x ρ, u x / ‖x - y‖ ^ n| ≤ annBnd := by
    have hmeas : MeasurableSet (ball x 1 \ ball x ρ) :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hfin : volume (ball x 1 \ ball x ρ) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    calc
      |∫ y in ball x 1 \ ball x ρ, u x / ‖x - y‖ ^ n|
      _ ≤ ∫ y in ball x 1 \ ball x ρ, |u x / ‖x - y‖ ^ n| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (ball x 1 \ ball x ρ))
            (fun y : ℝ^[n] ↦ u x / ‖x - y‖ ^ n)
      _ ≤ ∫ _ in ball x 1 \ ball x ρ, Bu / ρ ^ n := by
        refine setIntegral_mono_on hI2_ux.norm (integrableOn_const hfin.ne) hmeas fun y hy ↦ ?_
        have hxy : ρ ≤ ‖x - y‖ := by
          simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy.2
        rw [abs_div, abs_of_pos (pow_pos (lt_of_lt_of_le hρ0 hxy) n)]
        exact div_le_div₀ hBu_nn (hBu x (ball_subset_closedBall hx)) (pow_pos hρ0 n)
          (pow_le_pow_left₀ hρ0.le hxy n)
      _ ≤ volume.real (ball x 1) * (Bu / ρ ^ n) := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset measure_ball_lt_top.ne)
          (div_nonneg hBu_nn (pow_nonneg hρ0.le n))
      _ = annBnd := by
        simp only [annBnd, measureReal_def, Measure.addHaar_ball_center volume x 1]
  have hI2 :
      |∫ y in ball x 1 \ ball x ρ, (u x - u y) / ‖x - y‖ ^ n| ≤ annBnd + Cρ * tailInt := by
    have hsub_int :
        ∫ y in ball x 1 \ ball x ρ, (u x - u y) / ‖x - y‖ ^ n =
          (∫ y in ball x 1 \ ball x ρ, u x / ‖x - y‖ ^ n) -
            (∫ y in ball x 1 \ ball x ρ, u y / ‖x - y‖ ^ n) := by
      rw [← integral_sub hI2_ux hI2_uy]
      exact setIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        fun y _ ↦ sub_div (u x) (u y) (‖x - y‖ ^ n)
    rw [hsub_int]
    exact (abs_sub _ _).trans (add_le_add hI2_ux_abs (abs_integral_div_norm_pow_le_of_compl huL hr
      hρ0 hx (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) (fun _ h ↦ h.2) hI2_uy))
  have hI3 : |∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n| ≤ Cρ * tailInt :=
    abs_integral_div_norm_pow_le_of_compl huL hr hρ0 hx isOpen_ball.measurableSet.compl
      (compl_subset_compl.mpr (ball_subset_ball hρ1))
      (integrableOn_div_norm_pow_compl_ball huL x one_pos)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |(1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
          (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
        + (∫ y in ball x 1 \ ball x ρ, (u x - u y) / ‖x - y‖ ^ n)
        - (∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n)|
    _ ≤ |(1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
          (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)
        + (∫ y in ball x 1 \ ball x ρ, (u x - u y) / ‖x - y‖ ^ n)|
      + |∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n| := abs_sub _ _
    _ ≤ (|(1 / 2 : ℝ) * (∫ h in ball (0 : ℝ^[n]) ρ \ ball (0 : ℝ^[n]) ε,
          (2 * u x - u (x + h) - u (x - h)) / ‖h‖ ^ n)|
      + |∫ y in ball x 1 \ ball x ρ, (u x - u y) / ‖x - y‖ ^ n|)
      + |∫ y in (ball x 1)ᶜ, u y / ‖x - y‖ ^ n| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (1 / 2 : ℝ) * innerBnd + (annBnd + Cρ * tailInt) + Cρ * tailInt := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    _ = (1 / 2 : ℝ) * innerBnd + annBnd + 2 * (Cρ * tailInt) := by ring

/-- If $\psi \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ vanishes outside $B_r(x_0)$, then its
Fréchet derivative vanishes at every boundary point $z \in \partial B_r(x_0)$. -/
theorem fderiv_eq_zero_on_sphere_of_eq_zero_compl_ball {ψ : ℝ^[n] → ℝ}
    (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ}
    (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) {z : ℝ^[n]} (hz : z ∈ sphere x₀ r) :
    fderiv ℝ ψ z = 0 := by
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    (isC11LocOn_iff.mp hψC).1.differentiableAt Filter.univ_mem
  have hr_nn : 0 ≤ r := by rw [← mem_sphere.mp hz]; exact dist_nonneg
  have hz_norm : ‖z - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
  have hz_not_mem : z ∈ (ball x₀ r)ᶜ := by simp [mem_compl_iff, mem_ball, mem_sphere.mp hz]
  have hdir : ∀ u : ℝ^[n], 0 ≤ inner ℝ (z - x₀) u → (fderiv ℝ ψ z) u = 0 := by
    intro u hu
    let g : ℝ → ℝ := fun t ↦ ψ (z + t • u)
    have hg_deriv : HasDerivAt g ((fderiv ℝ ψ z) u) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
      have hfd : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0 : ℝ) • u) := by
        simpa using hψ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hsq : r ^ 2 ≤ ‖(z + t • u) - x₀‖ ^ 2 := by
        rw [show (z + t • u) - x₀ = (z - x₀) + t • u by abel, norm_add_sq_real, hz_norm,
          real_inner_smul_right, norm_smul, mul_pow]
        linarith [show 0 ≤ 2 * (t * inner ℝ (z - x₀) u) by positivity,
          show 0 ≤ ‖t‖ ^ 2 * ‖u‖ ^ 2 by positivity]
      have hdist : r ≤ dist (z + t • u) x₀ := by
        rw [dist_eq_norm]; nlinarith [norm_nonneg ((z + t • u) - x₀)]
      have hmem : z + t • u ∈ (ball x₀ r)ᶜ := by
        simpa [mem_compl_iff, mem_ball, not_lt] using hdist
      simp [g, hψ_supp _ hmem, hψ_supp _ hz_not_mem]
    exact tendsto_nhds_unique hg_deriv.tendsto_slope_zero_right
      (tendsto_const_nhds.congr' (EventuallyEq.symm hzero))
  ext v
  suffices (fderiv ℝ ψ z) v = 0 from this
  rcases le_total 0 (inner ℝ (z - x₀) v) with hv | hv
  · exact hdir v hv
  · have h := hdir (-v) (by rw [inner_neg_right]; linarith)
    rwa [map_neg, neg_eq_zero] at h

/-- Quadratic boundary vanishing estimate: if $\psi \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$
vanishes outside $B_r(x_0)$, then there exists $K \ge 0$ such that
$|\psi(x)| \le K \|x - y\|^2$ for all $x \in B_r(x_0)$ and $y \notin B_r(x_0)$. -/
theorem exists_sq_bound_of_isC11LocOn_ball_supp {ψ : ℝ^[n] → ℝ}
    (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ}
    (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    ∃ K ≥ 0, ∀ x ∈ ball x₀ r, ∀ y ∈ (ball x₀ r)ᶜ, |ψ x| ≤ K * ‖x - y‖ ^ 2 := by
  obtain ⟨L, hlip⟩ :=
    ((isC11LocOn_iff.mp hψC).2.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x₀ r)
  refine ⟨(L : ℝ), L.coe_nonneg, fun x hx y hy ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ dist (x + t • (y - x)) x₀
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hφ_cont.continuousOn ⟨by simpa [φ] using (mem_ball.mp hx).le, by simpa [φ, not_lt] using hy⟩
  let z : ℝ^[n] := x + t • (y - x)
  have hz_sphere : z ∈ sphere x₀ r := by rw [mem_sphere]; exact hφt
  have hψz : ψ z = 0 := hψ_supp z (by simp [mem_compl_iff, mem_ball, mem_sphere.mp hz_sphere])
  have hfz : fderiv ℝ ψ z = 0 :=
    fderiv_eq_zero_on_sphere_of_eq_zero_compl_ball hψC hψ_supp hz_sphere
  have hxz_le : ‖x - z‖ ≤ ‖x - y‖ := by
    have hzx : x - z = -(t • (y - x)) := by dsimp [z]; abel
    rw [hzx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev]
    calc t * ‖x - y‖ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  have hseg_bound : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ ψ w‖ ≤ (L : ℝ) * ‖x - z‖ := by
    intro w hw
    have hw_closed : w ∈ closedBall x₀ r := (convex_closedBall x₀ r).segment_subset
      (sphere_subset_closedBall hz_sphere) (ball_subset_closedBall hx) hw
    have hdwz : dist w z ≤ ‖x - z‖ := by
      rcases hw with ⟨a, b, _, hb, hab, rfl⟩
      have hsub_w : a • z + b • x - z = b • (x - z) := by
        calc a • z + b • x - z = a • z + b • x - (a + b) • z := by rw [hab, one_smul]
          _ = b • (x - z) := by rw [add_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub_w, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_eq (one_mul _)
    calc ‖fderiv ℝ ψ w‖ = dist (fderiv ℝ ψ w) (fderiv ℝ ψ z) := by rw [hfz, dist_zero_right]
      _ ≤ (L : ℝ) * dist w z :=
        hlip.dist_le_mul w hw_closed z (sphere_subset_closedBall hz_sphere)
      _ ≤ (L : ℝ) * ‖x - z‖ := mul_le_mul_of_nonneg_left hdwz L.coe_nonneg
  have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (isC11LocOn_iff.mp hψC).1.differentiableAt Filter.univ_mem) hseg_bound
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  rw [hψz, sub_zero, Real.norm_eq_abs, ← dist_eq_norm, dist_eq_norm x z] at hmv
  calc |ψ x| ≤ (L : ℝ) * ‖x - z‖ * ‖x - z‖ := hmv
    _ = (L : ℝ) * ‖x - z‖ ^ 2 := by ring
    _ ≤ (L : ℝ) * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxz_le 2) L.coe_nonneg

private lemma inLogTailSpace_of_isC11LocOn_ball_supp {ψ : ℝ^[n] → ℝ}
    (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ}
    (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    InLogTailSpace ψ := by
  rw [inLogTailSpace_iff]
  obtain ⟨Bψ, _, hBψ⟩ := exists_nonneg_bound_closedBall
    (((isC11LocOn_iff.mp hψC).1.continuousOn).mono (subset_univ _))
  have hdom : Integrable ((ball x₀ r).indicator fun _ : ℝ^[n] ↦ Bψ) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦
    ((isC11LocOn_iff.mp hψC).1.continuousOn.continuousAt Filter.univ_mem)
  have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ ψ y / (1 + ‖y‖ ^ n)) volume :=
    (hψ_cont.div (continuous_const.add (continuous_norm.pow n))
      fun y ↦ (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n).ne').aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ball x₀ r
  · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one
      (by linarith [pow_nonneg (norm_nonneg y) n])).trans ((div_one _).trans_le
        (hBψ y (ball_subset_closedBall hy)))
  · rw [indicator_of_notMem hy, hψ_supp y hy, zero_div, norm_zero]

private lemma integrableOn_mul_div_norm_pow_ball {u ψ : ℝ^[n] → ℝ}
    (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ} {K : ℝ}
    (hK : ∀ x ∈ ball x₀ r, ∀ y ∈ (ball x₀ r)ᶜ, |ψ x| ≤ K * ‖x - y‖ ^ 2)
    {y : ℝ^[n]} (hy : y ∈ (ball x₀ r)ᶜ) :
    IntegrableOn (fun x : ℝ^[n] ↦ ψ x * u y / ‖x - y‖ ^ n) (ball x₀ r) volume := by
  have hs : -(Module.finrank ℝ ℝ^[n] : ℝ) < (2 : ℝ) - n := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun z ↦
    ((isC11LocOn_iff.mp hψC).1.continuousOn.continuousAt Filter.univ_mem)
  have hsub_y : ball x₀ r ⊆ ball y (r + dist x₀ y) := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    exact (dist_triangle x x₀ y).trans_lt (add_lt_add_of_lt_of_le hx le_rfl)
  have hrpow_y : IntegrableOn (fun x : ℝ^[n] ↦ (K * |u y|) * ‖y - x‖ ^ ((2 : ℝ) - n))
      (ball x₀ r) volume :=
    ((TauCeti.integrableOn_norm_sub_rpow_ball hs y (R := r + dist x₀ y)).mono_set
      hsub_y).const_mul (K * |u y|)
  have hmeas_x : AEStronglyMeasurable (fun x : ℝ^[n] ↦ ψ x * u y / ‖x - y‖ ^ n)
      (volume.restrict (ball x₀ r)) := by
    have hinv : Measurable (fun x : ℝ^[n] ↦ (‖x - y‖ ^ n)⁻¹) :=
      ((continuous_id.sub continuous_const).norm.pow n).measurable.inv
    exact (((hψ_cont.mul continuous_const).measurable.mul hinv).aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine hrpow_y.mono' hmeas_x ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr fun h ↦ hy (h ▸ hx)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hxy_pos n)]
  calc
    |ψ x| * |u y| / ‖x - y‖ ^ n
    _ ≤ (K * ‖x - y‖ ^ 2) * |u y| / ‖x - y‖ ^ n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hK x hx y hy) (abs_nonneg _))
        (pow_nonneg hxy_pos.le n)
    _ = (K * |u y|) * ‖y - x‖ ^ ((2 : ℝ) - n) := by
      rw [norm_sub_rev x y, Real.rpow_sub (by rwa [norm_sub_rev]), Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

private lemma integral_norm_mul_div_norm_pow_ball_le_near {u ψ : ℝ^[n] → ℝ}
    {x₀ y : ℝ^[n]} {r K : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K)
    (hK : ∀ x ∈ ball x₀ r, ∀ y ∈ (ball x₀ r)ᶜ, |ψ x| ≤ K * ‖x - y‖ ^ 2)
    (h_int : IntegrableOn (fun x : ℝ^[n] ↦ ψ x * u y / ‖x - y‖ ^ n) (ball x₀ r) volume)
    (hy : y ∈ (ball x₀ r)ᶜ) (hy_near : y ∈ ball x₀ (r + 1)) :
    ∫ x in ball x₀ r, ‖ψ x * u y / ‖x - y‖ ^ n‖ ≤
      |u y| * (K * ((n : ℝ) * volume.real (ball (0 : ℝ^[n]) 1) * ((2 * r + 1) ^ 2 / 2))) := by
  have hs : -(Module.finrank ℝ ℝ^[n] : ℝ) < (2 : ℝ) - n := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hsub_y : ball x₀ r ⊆ ball y (2 * r + 1) := fun x hx ↦ by
    rw [mem_ball] at hx hy_near ⊢
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ < r + (r + 1) := by rw [dist_comm x₀ y]; exact add_lt_add hx hy_near
      _ = 2 * r + 1 := by ring
  have hrpow_val :
      ∫ x in ball y (2 * r + 1), ‖y - x‖ ^ ((2 : ℝ) - n) =
        (n : ℝ) * volume.real (ball (0 : ℝ^[n]) 1) * ((2 * r + 1) ^ 2 / 2) := by
    have h := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs (by linarith : 0 ≤ 2 * r + 1) y
    rw [finrank_euclideanSpace_fin] at h
    have hexp : (n : ℝ) + ((2 : ℝ) - n) = 2 := by ring
    have hr2 : (2 * r + 1) ^ (2 : ℝ) = (2 * r + 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hexp, hr2] at h
  calc
    ∫ x in ball x₀ r, ‖ψ x * u y / ‖x - y‖ ^ n‖
    _ ≤ ∫ x in ball x₀ r, (K * |u y|) * ‖y - x‖ ^ ((2 : ℝ) - n) := by
      refine setIntegral_mono_on h_int.norm
        (((TauCeti.integrableOn_norm_sub_rpow_ball hs y (R := 2 * r + 1)).mono_set
          hsub_y).const_mul (K * |u y|)) isOpen_ball.measurableSet fun x hx ↦ ?_
      have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr fun h ↦ hy (h ▸ hx)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hxy_pos n)]
      calc
        |ψ x| * |u y| / ‖x - y‖ ^ n
        _ ≤ (K * ‖x - y‖ ^ 2) * |u y| / ‖x - y‖ ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hK x hx y hy) (abs_nonneg _))
            (pow_nonneg hxy_pos.le n)
        _ = (K * |u y|) * ‖y - x‖ ^ ((2 : ℝ) - n) := by
          rw [norm_sub_rev x y, Real.rpow_sub (by rwa [norm_sub_rev]), Real.rpow_natCast,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
    _ ≤ ∫ x in ball y (2 * r + 1), (K * |u y|) * ‖y - x‖ ^ ((2 : ℝ) - n) :=
      setIntegral_mono_set
        ((TauCeti.integrableOn_norm_sub_rpow_ball hs y (R := 2 * r + 1)).const_mul (K * |u y|))
        (Eventually.of_forall fun x ↦
          mul_nonneg (mul_nonneg hK0 (abs_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))
        hsub_y.eventuallySubset
    _ = |u y| * (K * ((n : ℝ) * volume.real (ball (0 : ℝ^[n]) 1) * ((2 * r + 1) ^ 2 / 2))) := by
      rw [integral_const_mul, hrpow_val]; ring

/-- Product integrability of the exterior kernel $(x, y) \mapsto \psi(x) u(y) / \|x - y\|^n$
on $B_r(x_0) \times B_r(x_0)^c$ for any $u \in L_0(\mathbb{R}^n)$ when
$\psi \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ vanishes outside $B_r(x_0)$. -/
theorem integrableOn_mul_div_norm_pow_ball_prod_compl {u ψ : ℝ^[n] → ℝ}
    (huL : InLogTailSpace u) (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ}
    (hr : 0 < r) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    IntegrableOn (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1 * u p.2 / ‖p.1 - p.2‖ ^ n)
      (ball x₀ r ×ˢ (ball x₀ r)ᶜ) (volume.prod volume) := by
  let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)
  let μC : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)ᶜ
  rw [IntegrableOn, ← Measure.prod_restrict]
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦
    ((isC11LocOn_iff.mp hψC).1.continuousOn.continuousAt Filter.univ_mem)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1 * u p.2 / ‖p.1 - p.2‖ ^ n) (μB.prod μC) :=
    (((hψ_cont.comp continuous_fst).aestronglyMeasurable.mul
      huL.aestronglyMeasurable.restrict.comp_snd).mul
      (((continuous_fst.sub continuous_snd).norm.pow n).measurable.inv).aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  rw [integrable_prod_iff' hmeas]
  obtain ⟨K, hK0, hK⟩ := exists_sq_bound_of_isC11LocOn_ball_supp hψC hψ_supp
  have h_left : ∀ y ∈ (ball x₀ r)ᶜ,
      IntegrableOn (fun x : ℝ^[n] ↦ ψ x * u y / ‖x - y‖ ^ n) (ball x₀ r) volume :=
    fun y hy ↦ integrableOn_mul_div_norm_pow_ball hψC hK hy
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
    exact h_left y hy
  obtain ⟨Bψ, hBψ_nn, hBψ⟩ := exists_nonneg_bound_closedBall hψ_cont.continuousOn
  let M1 : ℝ := K * ((n : ℝ) * volume.real (ball (0 : ℝ^[n]) 1) * ((2 * r + 1) ^ 2 / 2))
  let Cfar : ℝ := 1 + 2 ^ n / (1 : ℝ) ^ n + 2 ^ n * (‖x₀‖ + r) ^ n / (1 : ℝ) ^ n + 2 ^ n
  let Ctot : ℝ := max (M1 * (1 + (‖x₀‖ + r + 1) ^ n)) (volume.real (ball x₀ r) * Bψ * Cfar)
  have htail_int : Integrable (fun y : ℝ^[n] ↦ Ctot * (|u y| / (1 + ‖y‖ ^ n))) μC := by
    rw [inLogTailSpace_iff] at huL
    refine (huL.norm.const_mul Ctot).integrableOn.congr_fun (fun y _ ↦ ?_)
      isOpen_ball.measurableSet.compl
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n)]
  refine htail_int.mono' hmeas.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg isOpen_ball.measurableSet
    fun _ _ ↦ norm_nonneg _)]
  by_cases hy_near : y ∈ ball x₀ (r + 1)
  · have hy_norm : ‖y‖ ≤ ‖x₀‖ + r + 1 := by
      have hdy : ‖y - x₀‖ < r + 1 := by simpa [mem_ball, dist_eq_norm] using hy_near
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + r + 1 := by linarith
    have h1y_pos : 0 < 1 + ‖y‖ ^ n := by positivity
    calc
      ∫ x in ball x₀ r, ‖ψ x * u y / ‖x - y‖ ^ n‖
      _ ≤ |u y| * M1 :=
        integral_norm_mul_div_norm_pow_ball_le_near hr hK0 hK (h_left y hy) hy hy_near
      _ = M1 * (1 + ‖y‖ ^ n) * (|u y| / (1 + ‖y‖ ^ n)) := by field_simp [h1y_pos.ne']
      _ ≤ M1 * (1 + (‖x₀‖ + r + 1) ^ n) * (|u y| / (1 + ‖y‖ ^ n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hy_norm n)) (by positivity))
          (div_nonneg (abs_nonneg _) h1y_pos.le)
      _ ≤ Ctot * (|u y| / (1 + ‖y‖ ^ n)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (abs_nonneg _) h1y_pos.le)
  · have hy_far : r + 1 ≤ dist y x₀ := by simpa [mem_ball, not_lt] using hy_near
    calc
      ∫ x in ball x₀ r, ‖ψ x * u y / ‖x - y‖ ^ n‖
      _ ≤ ∫ _ in ball x₀ r, Bψ * Cfar * (|u y| / (1 + ‖y‖ ^ n)) := by
        refine setIntegral_mono_on (h_left y hy).norm (integrableOn_const measure_ball_lt_top.ne)
          isOpen_ball.measurableSet fun x hx ↦ ?_
        have hy1 : y ∈ (ball x 1)ᶜ := by
          rw [mem_compl_iff, mem_ball, not_lt]
          linarith [mem_ball.mp hx, dist_triangle y x x₀]
        have hxy_ge : 1 ≤ ‖x - y‖ := by
          simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy1
        have hxy_pos : 0 < ‖x - y‖ := zero_lt_one.trans_le hxy_ge
        have h1y_pos : 0 < 1 + ‖y‖ ^ n := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hxy_pos n),
          show |ψ x| * |u y| / ‖x - y‖ ^ n =
            |ψ x| * ((1 + ‖y‖ ^ n) / ‖x - y‖ ^ n) * (|u y| / (1 + ‖y‖ ^ n)) by
            field_simp [h1y_pos.ne', (pow_pos hxy_pos n).ne']]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hBψ x (ball_subset_closedBall hx))
          (ratio_norm_pow_le_of_dist_ge hr.le one_pos hx hy1) (by positivity) hBψ_nn)
          (div_nonneg (abs_nonneg _) h1y_pos.le)
      _ = volume.real (ball x₀ r) * Bψ * Cfar * (|u y| / (1 + ‖y‖ ^ n)) := by
        rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ Ctot * (|u y| / (1 + ‖y‖ ^ n)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (abs_nonneg _) (by positivity))

/-- Exterior integrability of
$y \mapsto u(y) \int_{B_r(x_0)} \psi(x) / \|x - y\|^n\,\mathrm{d}x$ on $B_r(x_0)^c$ for any
$u \in L_0(\mathbb{R}^n)$ when $\psi \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ vanishes outside
$B_r(x_0)$. -/
theorem integrableOn_mul_integral_div_norm_pow_compl_ball {u ψ : ℝ^[n] → ℝ}
    (huL : InLogTailSpace u) (hψC : IsC11LocOn ψ Set.univ) {x₀ : ℝ^[n]} {r : ℝ}
    (hr : 0 < r) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    IntegrableOn (fun y : ℝ^[n] ↦ u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n)
      (ball x₀ r)ᶜ volume := by
  have hprod := integrableOn_mul_div_norm_pow_ball_prod_compl huL hψC hr hψ_supp
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  refine hprod.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
  have hmul : (fun x : ℝ^[n] ↦ ψ x * u y / ‖x - y‖ ^ n) =
      fun x : ℝ^[n] ↦ u y * (ψ x / ‖x - y‖ ^ n) := by
    ext x; ring
  dsimp only
  rw [hmul, integral_const_mul]

private lemma aestronglyMeasurable_logLaplacianPVTrunc_ball {u : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (huL : InLogTailSpace u) (huC : IsC11LocOn u U) {x₀ : ℝ^[n]} {r ε : ℝ}
    (hsub : closedBall x₀ r ⊆ U) :
    AEStronglyMeasurable (fun x : ℝ^[n] ↦ logLaplacianPVTrunc ε u x)
      (volume.restrict (ball x₀ r)) := by
  let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)
  have hu_cont : ContinuousOn u (ball x₀ r) :=
    ((isC11LocOn_iff.mp huC).1.continuousOn).mono (ball_subset_closedBall.trans hsub)
  have hu1 : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ u p.1) (μB.prod volume) :=
    (hu_cont.aestronglyMeasurable isOpen_ball.measurableSet).comp_fst
  have hu2 : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ u p.2) (μB.prod volume) :=
    huL.aestronglyMeasurable.comp_snd
  have hG : AEStronglyMeasurable
      (fun p : ℝ^[n] × ℝ^[n] ↦ truncKernel n ε p.1 p.2 * (unitBallInd p.1 p.2 * u p.1 - u p.2))
      (μB.prod volume) :=
    (measurable_truncKernel (n := n) ε).aestronglyMeasurable.mul
      (((measurable_unitBallInd (n := n)).aestronglyMeasurable.mul hu1).sub hu2)
  refine (hG.integral_prod_right'.const_mul (logLaplacianConst n)).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [logLaplacianPVTrunc_def]
  congr 1
  rw [← integral_indicator isOpen_ball.measurableSet.compl]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [truncKernel_mul_diff_eq]

private lemma integrable_K_B1_ball_prod_univ {f g : ℝ^[n] → ℝ} {x₀ : ℝ^[n]} {r ε : ℝ}
    (hε : 0 < ε) (hf : ContinuousOn f (closedBall x₀ r))
    (hg : ContinuousOn g (closedBall x₀ r)) :
    Integrable
      (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1 * truncKernel n ε p.1 p.2 * unitBallInd p.1 p.2 * g p.1)
      (((volume : Measure ℝ^[n]).restrict (ball x₀ r)).prod volume) := by
  let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)
  let μR : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ (r + 1))
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have : IsFiniteMeasure μR := ⟨by simp [μR, measure_ball_lt_top]⟩
  obtain ⟨Bf, hBf_nn, hBf⟩ := exists_nonneg_bound_closedBall hf
  obtain ⟨Bg, _, hBg⟩ := exists_nonneg_bound_closedBall hg
  have hf_meas : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1) (μB.prod volume) :=
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).comp_fst
  have hg_meas : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ g p.1) (μB.prod volume) :=
    ((hg.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).comp_fst
  have hm : AEStronglyMeasurable
      (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1 * truncKernel n ε p.1 p.2 * unitBallInd p.1 p.2 * g p.1)
      (μB.prod volume) :=
    ((hf_meas.mul (measurable_truncKernel (n := n) ε).aestronglyMeasurable).mul
      (measurable_unitBallInd (n := n)).aestronglyMeasurable).mul hg_meas
  have hdom : Integrable ((ball x₀ r ×ˢ ball x₀ (r + 1)).indicator
      fun _ : ℝ^[n] × ℝ^[n] ↦ Bf * (1 / ε ^ n) * Bg) (μB.prod volume) := by
    have hprod_fin : (μB.prod volume) (ball x₀ r ×ˢ ball x₀ (r + 1)) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_lt_top μB _) (by simp [measure_ball_lt_top])
    exact (integrable_indicator_iff (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)).mpr
      (integrableOn_const hprod_fin.ne)
  refine hdom.mono' hm ?_
  have h_ae_fst : ∀ᵐ p ∂(μB.prod (volume : Measure ℝ^[n])), p.1 ∈ ball x₀ r :=
    (Measure.quasiMeasurePreserving_fst (μ := μB) (ν := (volume : Measure ℝ^[n]))).tendsto_ae
      (ae_restrict_mem isOpen_ball.measurableSet)
  filter_upwards [h_ae_fst] with p hp1
  by_cases hp2 : p.2 ∈ ball x₀ (r + 1)
  · have hmem : p ∈ ball x₀ r ×ˢ ball x₀ (r + 1) := ⟨hp1, hp2⟩
    have hB1_le : |unitBallInd p.1 p.2| ≤ 1 := by
      by_cases h : dist p.1 p.2 < 1 <;> simp [unitBallInd, h]
    rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc
      |f p.1| * |truncKernel n ε p.1 p.2| * |unitBallInd p.1 p.2| * |g p.1|
      _ ≤ (Bf * (1 / ε ^ n) * 1) * Bg :=
        mul_le_mul (mul_le_mul (mul_le_mul (hBf p.1 (ball_subset_closedBall hp1))
          (abs_truncKernel_le hε _ _) (abs_nonneg _) hBf_nn) hB1_le (abs_nonneg _)
          (by positivity)) (hBg p.1 (ball_subset_closedBall hp1)) (abs_nonneg _) (by positivity)
      _ = Bf * (1 / ε ^ n) * Bg := by ring
  · have hnot1 : ¬ dist p.1 p.2 < 1 := fun hd ↦ hp2 (by
      rw [mem_ball] at hp1 ⊢
      exact (dist_triangle_left p.2 x₀ p.1).trans_lt (add_lt_add_of_lt_of_le
        (dist_comm p.2 p.1 ▸ hd) hp1.le |>.trans_eq (add_comm _ _)))
    have hnot : p ∉ ball x₀ r ×ˢ ball x₀ (r + 1) := fun h ↦ hp2 h.2
    rw [indicator_of_notMem hnot]
    simp [unitBallInd, hnot1]

private lemma integrableOn_ball_prod_ball_snd {f g : ℝ^[n] → ℝ} {x₀ : ℝ^[n]} {r ε : ℝ}
    (hε : 0 < ε) (hf : ContinuousOn f (closedBall x₀ r)) (hg : ContinuousOn g (closedBall x₀ r)) :
    IntegrableOn (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1 * truncKernel n ε p.1 p.2 * g p.2)
      (ball x₀ r ×ˢ ball x₀ r) (volume.prod volume) := by
  let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  rw [IntegrableOn, ← Measure.prod_restrict]
  obtain ⟨Bf, hBf_nn, hBf⟩ := exists_nonneg_bound_closedBall hf
  obtain ⟨Bg, _, hBg⟩ := exists_nonneg_bound_closedBall hg
  have hf_meas : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1) (μB.prod μB) :=
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).comp_fst
  have hg_meas : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ g p.2) (μB.prod μB) :=
    ((hg.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).comp_snd
  have hm := (hf_meas.mul (measurable_truncKernel (n := n) ε).aestronglyMeasurable).mul hg_meas
  have hp_mem : ∀ᵐ p ∂(μB.prod μB), p ∈ ball x₀ r ×ˢ ball x₀ r := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)
  refine (integrable_const (Bf * (1 / ε ^ n) * Bg)).mono' hm ?_
  filter_upwards [hp_mem] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hBf p.1 (ball_subset_closedBall hp.1))
    (abs_truncKernel_le hε _ _) (abs_nonneg _) hBf_nn)
    (hBg p.2 (ball_subset_closedBall hp.2)) (abs_nonneg _) (by positivity)

private lemma integral_mul_logLaplacianPVTrunc_ball_split {f g : ℝ^[n] → ℝ}
    {x₀ : ℝ^[n]} {r ε : ℝ} (hε : 0 < ε) (hgL : InLogTailSpace g)
    (hf : ContinuousOn f (closedBall x₀ r)) (hg : ContinuousOn g (closedBall x₀ r))
    (hfg_ext : IntegrableOn
      (fun p : ℝ^[n] × ℝ^[n] ↦ f p.1 * truncKernel n ε p.1 p.2 * g p.2)
      (ball x₀ r ×ˢ (ball x₀ r)ᶜ) (volume.prod volume)) :
    ∫ x in ball x₀ r, f x * logLaplacianPVTrunc ε g x =
      logLaplacianConst n *
        ((∫ x in ball x₀ r, ∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x)
          - (∫ x in ball x₀ r, ∫ y in ball x₀ r, f x * truncKernel n ε x y * g y)
          - (∫ x in ball x₀ r, ∫ y in (ball x₀ r)ᶜ, f x * truncKernel n ε x y * g y)) := by
  let B : Set ℝ^[n] := ball x₀ r
  have h1_prod := integrable_K_B1_ball_prod_univ hε hf hg
  have h2_prod := integrableOn_ball_prod_ball_snd hε hf hg
  rw [IntegrableOn, ← Measure.prod_restrict] at h2_prod hfg_ext
  have h1 := h1_prod.integral_prod_left
  have h2 := h2_prod.integral_prod_left
  have h3 := hfg_ext.integral_prod_left
  dsimp only at h1 h2 h3
  have hpoint : EqOn (fun x ↦ f x * logLaplacianPVTrunc ε g x)
      (fun x ↦ logLaplacianConst n *
        ((∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x)
          - (∫ y in B, f x * truncKernel n ε x y * g y)
          - (∫ y in Bᶜ, f x * truncKernel n ε x y * g y))) B := by
    intro x _
    dsimp only
    rw [logLaplacianPVTrunc_def]
    have h_all : Integrable
        (fun y : ℝ^[n] ↦ f x * truncKernel n ε x y * (unitBallInd x y * g x - g y)) volume := by
      have hi := (integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr
        (integrableOn_logLaplacianPVTrunc_integrand hgL x hε)
      refine (hi.const_mul (f x)).congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [mul_assoc, truncKernel_mul_diff_eq]
    have h_eq_all :
        f x * ∫ y in (ball x ε)ᶜ, ((ball x 1).indicator (fun _ ↦ g x) y - g y) / ‖x - y‖ ^ n =
          ∫ y : ℝ^[n], f x * truncKernel n ε x y * (unitBallInd x y * g x - g y) := by
      rw [← integral_const_mul, ← integral_indicator isOpen_ball.measurableSet.compl]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_assoc, truncKernel_mul_diff_eq]
      by_cases hy : y ∈ (ball x ε)ᶜ <;> simp [hy]
    have h_prod_int : Integrable (fun y : ℝ^[n] ↦ f x * truncKernel n ε x y * g y) volume := by
      have hdom : Integrable ((ball x ε)ᶜ.indicator
          fun y : ℝ^[n] ↦ |f x| * (|g y| / ‖x - y‖ ^ n)) volume :=
        ((integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr
          (integrableOn_div_norm_pow_compl_ball hgL x hε).norm).const_mul |f x| |>.congr
          (Eventually.of_forall fun y ↦ by
            dsimp only
            by_cases hy : y ∈ (ball x ε)ᶜ
            · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs, abs_div,
                abs_pow, abs_norm]
            · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero])
      have hK1 := (measurable_truncKernel (n := n) ε).comp (measurable_prodMk_left (x := x))
      refine hdom.mono' ((measurable_const.mul hK1).aestronglyMeasurable.mul
        hgL.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      have hmem : y ∈ (ball x ε)ᶜ ↔ ε ≤ ‖x - y‖ := by
        simp [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
      by_cases hy : y ∈ (ball x ε)ᶜ
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_mul]
        simp only [truncKernel, hmem.mp hy, ↓reduceIte, abs_div, abs_one, abs_pow, abs_norm]
        ring_nf; rfl
      · rw [indicator_of_notMem hy]; simp [truncKernel, mt hmem.mpr hy]
    have h_term1 : Integrable (fun y : ℝ^[n] ↦ f x * truncKernel n ε x y * unitBallInd x y * g x)
        volume := by
      refine (h_all.add h_prod_int).congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    have h_split1 :
        ∫ y : ℝ^[n], f x * truncKernel n ε x y * (unitBallInd x y * g x - g y) =
          (∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x) -
            (∫ y : ℝ^[n], f x * truncKernel n ε x y * g y) := by
      rw [← integral_sub h_term1 h_prod_int]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ring
    rw [mul_left_comm, h_eq_all, h_split1,
      ← integral_add_compl isOpen_ball.measurableSet h_prod_int]
    ring
  rw [setIntegral_congr_fun isOpen_ball.measurableSet hpoint, integral_const_mul]
  congr 1
  have h12 :
      ∫ x in ball x₀ r,
          ((∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x) -
            ∫ y in ball x₀ r, f x * truncKernel n ε x y * g y) =
        (∫ x in ball x₀ r, ∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x) -
          ∫ x in ball x₀ r, ∫ y in ball x₀ r, f x * truncKernel n ε x y * g y :=
    integral_sub h1 h2
  have h123 :
      ∫ x in ball x₀ r,
          (((∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x) -
              ∫ y in ball x₀ r, f x * truncKernel n ε x y * g y) -
            ∫ y in (ball x₀ r)ᶜ, f x * truncKernel n ε x y * g y) =
        (∫ x in ball x₀ r,
            ((∫ y : ℝ^[n], f x * truncKernel n ε x y * unitBallInd x y * g x) -
              ∫ y in ball x₀ r, f x * truncKernel n ε x y * g y)) -
          ∫ x in ball x₀ r, ∫ y in (ball x₀ r)ᶜ, f x * truncKernel n ε x y * g y :=
    integral_sub (h1.sub h2) h3
  exact h123.trans (congrArg (· - _) h12)

private lemma norm_truncKernel_mul_le (ε : ℝ) (ψ : ℝ^[n] → ℝ) (x y : ℝ^[n]) :
    ‖truncKernel n ε x y * ψ x‖ ≤ |ψ x| / ‖x - y‖ ^ n := by
  by_cases hp : ε ≤ ‖x - y‖
  · simp only [truncKernel, hp, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div, abs_one,
      abs_pow, abs_norm]
    rw [mul_comm, mul_one_div]
  · simp only [truncKernel, hp, ↓reduceIte, zero_mul, norm_zero]
    exact div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) n)

private lemma ibp_ball_setup {u ψ : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (huC : IsC11LocOn u U) {x₀ : ℝ^[n]} {r : ℝ} (hsub : closedBall x₀ r ⊆ U)
    (hψC : IsC11LocOn ψ Set.univ) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    ContinuousOn u (closedBall x₀ r) ∧ ContinuousOn ψ (closedBall x₀ r) ∧ InLogTailSpace ψ :=
  ⟨((isC11LocOn_iff.mp huC).1.continuousOn).mono hsub,
    ((isC11LocOn_iff.mp hψC).1.continuousOn).mono (subset_univ _),
    inLogTailSpace_of_isC11LocOn_ball_supp hψC hψ_supp⟩

private lemma integral_mul_logLaplacianPVTrunc_ball_eq {u ψ : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x₀ : ℝ^[n]} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hsub : closedBall x₀ r ⊆ U)
    (hψC : IsC11LocOn ψ Set.univ) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    ∫ x in ball x₀ r, ψ x * logLaplacianPVTrunc ε u x =
      (∫ x in ball x₀ r, u x * logLaplacianPVTrunc ε ψ x) -
        logLaplacianConst n *
          ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, truncKernel n ε x y * ψ x := by
  let B : Set ℝ^[n] := ball x₀ r
  obtain ⟨hu_cont, hψ_cont, hψL⟩ := ibp_ball_setup huC hsub hψC hψ_supp
  have hψu_ext : IntegrableOn (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1 * truncKernel n ε p.1 p.2 * u p.2)
      (B ×ˢ Bᶜ) (volume.prod volume) := by
    have hfull := integrableOn_mul_div_norm_pow_ball_prod_compl huL hψC hr hψ_supp
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1 * truncKernel n ε p.1 p.2 * u p.2)
        ((volume.prod volume).restrict (B ×ˢ Bᶜ)) := by
      rw [← Measure.prod_restrict]
      exact (((((hψ_cont.mono ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet).comp_fst).mul
          (measurable_truncKernel (n := n) ε).aestronglyMeasurable).mul
        huL.aestronglyMeasurable.restrict.comp_snd)
    refine hfull.norm.mono' hmeas ?_
    filter_upwards
      [ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet.compl)]
      with p _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hp : ε ≤ ‖p.1 - p.2‖
    · simp only [truncKernel, hp, ↓reduceIte]
      rw [show ψ p.1 * (1 / ‖p.1 - p.2‖ ^ n) * u p.2 = ψ p.1 * u p.2 / ‖p.1 - p.2‖ ^ n by ring]
    · simp only [truncKernel, hp, ↓reduceIte, mul_zero, zero_mul, abs_zero, abs_nonneg]
  have huψ_ext : IntegrableOn (fun p : ℝ^[n] × ℝ^[n] ↦ u p.1 * truncKernel n ε p.1 p.2 * ψ p.2)
      (B ×ˢ Bᶜ) (volume.prod volume) := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ^[n] × ℝ^[n] ↦ (0 : ℝ))
      (B ×ˢ Bᶜ) (volume.prod volume)).congr_fun (fun p hp ↦ ?_)
      (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet.compl)
    simp [hψ_supp p.2 hp.2]
  have hLHS := integral_mul_logLaplacianPVTrunc_ball_split hε huL hψ_cont hu_cont hψu_ext
  have hRHS := integral_mul_logLaplacianPVTrunc_ball_split hε hψL hu_cont hψ_cont huψ_ext
  have hT1 :
      ∫ x in B, ∫ y : ℝ^[n], ψ x * truncKernel n ε x y * unitBallInd x y * u x =
        ∫ x in B, ∫ y : ℝ^[n], u x * truncKernel n ε x y * unitBallInd x y * ψ x := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ring
  have hT2 :
      ∫ x in B, ∫ y in B, ψ x * truncKernel n ε x y * u y =
        ∫ x in B, ∫ y in B, u x * truncKernel n ε x y * ψ y := by
    have h2 : Integrable (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1 * truncKernel n ε p.1 p.2 * u p.2)
        ((volume.restrict B).prod (volume.restrict B)) := by
      have hBB := integrableOn_ball_prod_ball_snd hε hψ_cont hu_cont
      rwa [IntegrableOn, ← Measure.prod_restrict] at hBB
    rw [integral_integral_swap h2]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ ?_
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    have hKsym : truncKernel n ε x y = truncKernel n ε y x := by simp [truncKernel, norm_sub_rev]
    rw [hKsym]; ring
  have hT3_rhs : ∫ x in B, ∫ y in Bᶜ, u x * truncKernel n ε x y * ψ y = 0 := by
    have h0 : ∀ x : ℝ^[n], ∫ y in Bᶜ, u x * truncKernel n ε x y * ψ y = 0 := fun x ↦
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hψ_supp y hy]
    simp [h0]
  have hT3_lhs :
      ∫ x in B, ∫ y in Bᶜ, ψ x * truncKernel n ε x y * u y =
        ∫ y in Bᶜ, u y * ∫ x in B, truncKernel n ε x y * ψ x := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hψu_ext
    rw [integral_integral_swap hψu_ext]
    refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_; ring
  rw [hLHS, hRHS, hT1, hT2, hT3_rhs, hT3_lhs]
  ring

private lemma tendsto_ball_mul_logLaplacianPVTrunc (hn : 1 ≤ n) {f g : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (hgL : InLogTailSpace g) (hgC : IsC11LocOn g U)
    {x₀ : ℝ^[n]} {r : ℝ} (hf : ContinuousOn f (closedBall x₀ r))
    (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U) :
    IntegrableOn (fun x : ℝ^[n] ↦ f x * logLaplacianPV g x) (ball x₀ r) volume ∧
      Tendsto (fun ε : ℝ ↦ ∫ x in ball x₀ r, f x * logLaplacianPVTrunc ε g x)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in ball x₀ r, f x * logLaplacianPV g x)) := by
  let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ r)
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  obtain ⟨M, ε₀, hε0, hM⟩ := exists_bound_abs_logLaplacianPVTrunc_ball hU hgL hgC hr hsub
  obtain ⟨Bf, hBf_nn, hBf⟩ := exists_nonneg_bound_closedBall hf
  have hf_meas : AEStronglyMeasurable f μB :=
    (hf.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet
  have hmeas_eps : ∀ ε > 0, AEStronglyMeasurable (fun x ↦ f x * logLaplacianPVTrunc ε g x) μB :=
    fun ε _ ↦ hf_meas.mul (aestronglyMeasurable_logLaplacianPVTrunc_ball hgL hgC hsub)
  have hlim_pt : ∀ x ∈ ball x₀ r,
      Tendsto (fun ε ↦ f x * logLaplacianPVTrunc ε g x) (𝓝[>] (0 : ℝ))
        (𝓝 (f x * logLaplacianPV g x)) := fun x hx ↦
    tendsto_const_nhds.mul
      (tendsto_logLaplacianPVTrunc hn hU hgL hgC (hsub (ball_subset_closedBall hx)))
  have hlim_ae : ∀ᵐ x ∂μB,
      Tendsto (fun ε ↦ f x * logLaplacianPVTrunc ε g x) (𝓝[>] (0 : ℝ))
        (𝓝 (f x * logLaplacianPV g x)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hlim_pt x hx
  have hbound : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂μB, ‖f x * logLaplacianPVTrunc ε g x‖ ≤ C := by
    refine ⟨Bf * M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBf x (ball_subset_closedBall hx)) (hM ε hε x hx) (abs_nonneg _) hBf_nn
  have htend := tendsto_integral_filter_of_norm_le_const
    (Eventually.mono self_mem_nhdsWithin hmeas_eps) hbound hlim_ae
  have hseq_tend : Tendsto (fun k : ℕ ↦ ε₀ / ((k : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun k ↦ div_pos hε0 (by positivity)
  have hmeas_lim : AEStronglyMeasurable (fun x ↦ f x * logLaplacianPV g x) μB := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
      (fun k ↦ hmeas_eps (ε₀ / ((k : ℝ) + 2)) (div_pos hε0 (by positivity))) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact (hlim_pt x hx).comp hseq_tend
  have hint_lim : IntegrableOn (fun x ↦ f x * logLaplacianPV g x) (ball x₀ r) volume := by
    refine (integrable_const (Bf * M)).mono' hmeas_lim ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hgx : |logLaplacianPV g x| ≤ M := by
      refine le_of_tendsto (tendsto_logLaplacianPVTrunc hn hU hgL hgC
        (hsub (ball_subset_closedBall hx))).abs ?_
      filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
      exact hM ε hε x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBf x (ball_subset_closedBall hx)) hgx (abs_nonneg _) hBf_nn
  exact ⟨hint_lim, htend⟩

/-- Green-type integration by parts on balls for the principal-value logarithmic Laplacian
$(-\Delta)^L$. -/
theorem integral_mul_logLaplacianPV_ball_eq (hn : 1 ≤ n) {u ψ : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x₀ : ℝ^[n]} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U)
    (hψC : IsC11LocOn ψ Set.univ) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    ∫ x in ball x₀ r, ψ x * logLaplacianPV u x =
      (∫ x in ball x₀ r, u x * logLaplacianPV ψ x) -
        logLaplacianConst n *
          ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n := by
  obtain ⟨hu_cont, hψ_cont, hψL⟩ := ibp_ball_setup huC hsub hψC hψ_supp
  have hlim1 := (tendsto_ball_mul_logLaplacianPVTrunc hn hU huL huC hψ_cont hr hsub).2
  have hlim2 := (tendsto_ball_mul_logLaplacianPVTrunc hn isOpen_univ hψL hψC hu_cont hr
    (subset_univ _)).2
  obtain ⟨K, _, hK⟩ := exists_sq_bound_of_isC11LocOn_ball_supp hψC hψ_supp
  have hbound_ext : IntegrableOn (fun y : ℝ^[n] ↦ |u y| * ∫ x in ball x₀ r, |ψ x| / ‖x - y‖ ^ n)
      (ball x₀ r)ᶜ volume := by
    have hprod := integrableOn_mul_div_norm_pow_ball_prod_compl huL hψC hr hψ_supp
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod
    refine hprod.norm.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_norm]; ring
  have hlim3 : Tendsto (fun ε : ℝ ↦
      ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, truncKernel n ε x y * ψ x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound_ext ?_
    · refine Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ?_
      have hψ_meas : AEStronglyMeasurable (fun p : ℝ^[n] × ℝ^[n] ↦ ψ p.1)
          ((volume.restrict (ball x₀ r)).prod (volume.restrict (ball x₀ r)ᶜ)) :=
        ((hψ_cont.mono ball_subset_closedBall).aestronglyMeasurable
          isOpen_ball.measurableSet).comp_fst
      have hprod_meas := (measurable_truncKernel (n := n) ε).aestronglyMeasurable.mul hψ_meas
      exact huL.aestronglyMeasurable.restrict.mul hprod_meas.prod_swap.integral_prod_right'
    · refine Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
      have h_int1 : IntegrableOn (fun x : ℝ^[n] ↦ |ψ x| / ‖x - y‖ ^ n) (ball x₀ r) volume := by
        refine (integrableOn_mul_div_norm_pow_ball hψC hK (u := fun _ ↦ (1 : ℝ)) hy).norm.congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, mul_one, abs_div, abs_pow, abs_norm]
      have h_int2 : IntegrableOn (fun x : ℝ^[n] ↦ truncKernel n ε x y * ψ x)
          (ball x₀ r) volume := by
        have hK1 := (measurable_truncKernel (n := n) ε).comp (measurable_prodMk_right (y := y))
        have hm : AEStronglyMeasurable (fun x : ℝ^[n] ↦ truncKernel n ε x y * ψ x)
            (volume.restrict (ball x₀ r)) :=
          hK1.aestronglyMeasurable.mul
            ((hψ_cont.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
        exact h_int1.mono' hm (Eventually.of_forall fun x ↦ norm_truncKernel_mul_le ε ψ x y)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc
        |∫ x in ball x₀ r, truncKernel n ε x y * ψ x|
        _ ≤ ∫ x in ball x₀ r, ‖truncKernel n ε x y * ψ x‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (ball x₀ r))
              (fun x : ℝ^[n] ↦ truncKernel n ε x y * ψ x)
        _ ≤ ∫ x in ball x₀ r, |ψ x| / ‖x - y‖ ^ n :=
          setIntegral_mono_on h_int2.norm h_int1 isOpen_ball.measurableSet
            fun x _ ↦ norm_truncKernel_mul_le ε ψ x y
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
      refine tendsto_const_nhds.mul ?_
      have h_dom := (integrableOn_mul_div_norm_pow_ball hψC hK (u := fun _ ↦ (1 : ℝ)) hy).norm
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h_dom ?_
      · refine Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ?_
        have hK1 := (measurable_truncKernel (n := n) ε).comp (measurable_prodMk_right (y := y))
        exact hK1.aestronglyMeasurable.mul
          ((hψ_cont.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
      · refine Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x _
        simpa [Real.norm_eq_abs, mul_one] using norm_truncKernel_mul_le ε ψ x y
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr fun h ↦ hy (h ▸ hx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hxy_pos] with ε hε
        simp only [truncKernel, hε.2.le, ↓reduceIte]
        ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ x in ball x₀ r, ψ x * logLaplacianPVTrunc ε u x =
        (∫ x in ball x₀ r, u x * logLaplacianPVTrunc ε ψ x) -
          logLaplacianConst n *
            ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, truncKernel n ε x y * ψ x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_mul_logLaplacianPVTrunc_ball_eq huL huC hr hε hsub hψC hψ_supp
  exact tendsto_nhds_unique (hlim1.congr' hev) (hlim2.sub (hlim3.const_mul (logLaplacianConst n)))

/-- Green-type integration by parts on balls for the logarithmic Laplacian $L_\Delta$:
for $n \ge 1$, $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(U)$, $\overline{B_r(x_0)}
\subset U$ ($r > 0$), and $\psi \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ vanishing outside
$B_r(x_0)$,
$\int_{B_r(x_0)} \psi(x) L_\Delta u(x)\,\mathrm{d}x =
\int_{B_r(x_0)} u(x) L_\Delta \psi(x)\,\mathrm{d}x -
C_n \int_{B_r(x_0)^c} u(y) \bigl(\int_{B_r(x_0)} \psi(x)/\|x - y\|^n\,\mathrm{d}x\bigr)
\,\mathrm{d}y$. -/
theorem integral_mul_logLaplacian_ball_eq (hn : 1 ≤ n) {u ψ : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x₀ : ℝ^[n]} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U)
    (hψC : IsC11LocOn ψ Set.univ) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0) :
    ∫ x in ball x₀ r, ψ x * logLaplacian u x =
      (∫ x in ball x₀ r, u x * logLaplacian ψ x) -
        logLaplacianConst n *
          ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n := by
  obtain ⟨hu_cont, hψ_cont, hψL⟩ := ibp_ball_setup huC hsub hψC hψ_supp
  have h_pv_u := (tendsto_ball_mul_logLaplacianPVTrunc hn hU huL huC hψ_cont hr hsub).1
  have h_pv_ψ := (tendsto_ball_mul_logLaplacianPVTrunc hn isOpen_univ hψL hψC hu_cont hr
    (subset_univ _)).1
  have h_shift_int : IntegrableOn (fun x : ℝ^[n] ↦ ψ x * (logLaplacianShift n * u x))
      (ball x₀ r) volume := by
    have hcont : ContinuousOn (fun x ↦ ψ x * (logLaplacianShift n * u x)) (closedBall x₀ r) :=
      hψ_cont.mul (continuousOn_const.mul hu_cont)
    exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have h_shift_eq :
      (fun x : ℝ^[n] ↦ ψ x * (logLaplacianShift n * u x)) =
        fun x : ℝ^[n] ↦ u x * (logLaplacianShift n * ψ x) := by
    ext x; ring
  have h_lhs :
      ∫ x in ball x₀ r, ψ x * logLaplacian u x =
        (∫ x in ball x₀ r, ψ x * logLaplacianPV u x) +
          ∫ x in ball x₀ r, ψ x * (logLaplacianShift n * u x) := by
    rw [← integral_add h_pv_u h_shift_int]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    rw [logLaplacian_def]; ring
  have h_rhs :
      ∫ x in ball x₀ r, u x * logLaplacian ψ x =
        (∫ x in ball x₀ r, u x * logLaplacianPV ψ x) +
          ∫ x in ball x₀ r, u x * (logLaplacianShift n * ψ x) := by
    rw [← integral_add h_pv_ψ (h_shift_eq ▸ h_shift_int)]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    rw [logLaplacian_def]; ring
  rw [h_lhs, h_rhs, h_shift_eq,
    integral_mul_logLaplacianPV_ball_eq hn hU huL huC hr hsub hψC hψ_supp]
  ring

/-- Nonnegative corollary of `integral_mul_logLaplacian_ball_eq`: when $u \ge 0$ and
$\psi \ge 0$, $\int_{B_r(x_0)} \psi L_\Delta u\,\mathrm{d}x \le
\int_{B_r(x_0)} u L_\Delta \psi\,\mathrm{d}x$. -/
theorem integral_mul_logLaplacian_ball_le (hn : 1 ≤ n) {u ψ : ℝ^[n] → ℝ} {U : Set ℝ^[n]}
    (hU : IsOpen U) (huL : InLogTailSpace u) (huC : IsC11LocOn u U)
    {x₀ : ℝ^[n]} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ U)
    (hψC : IsC11LocOn ψ Set.univ) (hψ_supp : ∀ y ∈ (ball x₀ r)ᶜ, ψ y = 0)
    (hu_nonneg : ∀ y, 0 ≤ u y) (hψ_nonneg : ∀ x, 0 ≤ ψ x) :
    ∫ x in ball x₀ r, ψ x * logLaplacian u x ≤
      ∫ x in ball x₀ r, u x * logLaplacian ψ x := by
  rw [integral_mul_logLaplacian_ball_eq hn hU huL huC hr hsub hψC hψ_supp]
  have htail_nonneg :
      0 ≤ ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n := by
    refine setIntegral_nonneg isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    refine mul_nonneg (hu_nonneg y) ?_
    exact setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
      div_nonneg (hψ_nonneg x) (pow_nonneg (norm_nonneg _) n)
  have hmul_nonneg :
      0 ≤ logLaplacianConst n *
        ∫ y in (ball x₀ r)ᶜ, u y * ∫ x in ball x₀ r, ψ x / ‖x - y‖ ^ n :=
    mul_nonneg (logLaplacianConst_pos hn).le htail_nonneg
  linarith

end IBP

end PaperLib.PDE
