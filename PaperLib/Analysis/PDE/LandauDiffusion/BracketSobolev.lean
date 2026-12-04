/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Japanese-Bracket Weighted Sobolev Inequalities

Weighted whole-space Sobolev inequalities with Japanese-bracket weights
$\langle x \rangle = \sqrt{1 + \|x\|^2}$ on $\mathbb{R}^d$ ($d \ge 3$), proved in Lean under
standard Lean axioms for weak $H^1_{\mathrm{loc}}$ profiles ($s = 2$) and $C^1(\mathbb{R}^d)$
functions ($1 \le s \le \frac{2d}{d-2}$), with arbitrary polynomial weights
$\langle x \rangle^{-\alpha}$ ($\alpha \ge 0$) and gradient weight $\langle x \rangle^{-\beta}$
($\beta \le \alpha$).

## Main results

- `PaperLib.Analysis.PDE.LandauDiffusion.japaneseBracket_weighted_sobolev_two_of_hasWeakFDerivOn`:
  weak-derivative $s = 2$ weighted Sobolev inequality via `TauCeti.HasWeakFDerivOn` and
  `TauCeti.W1p.sobolevEmbeddingTopL`.
- `PaperLib.Analysis.PDE.LandauDiffusion.japaneseBracket_weighted_sobolev`: weighted
  $L^{\frac{2d}{d-2}}(\langle x \rangle^{-\frac{2\alpha d}{d-2}})$ Sobolev inequality for
  $C^1(\mathbb{R}^d)$ functions and $1 \le s \le \frac{2d}{d-2}$.

## References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**,
  American Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/014.
- G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics **181**,
  American Mathematical Society, Providence, RI, 2017, doi:10.1090/gsm/181.
- L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part I: existence, uniqueness and smoothness*, Comm. Partial Differential Equations
  **25** (2000), no. 1–2, 179–259, doi:10.1080/03605300008821512.
- P. T. Gressman, J. Krieger, and R. M. Strain, *A non-local inequality and global existence*,
  Adv. Math. **230** (2012), no. 2, 642–648, doi:10.1016/j.aim.2012.02.017.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.LandauDiffusion

open MeasureTheory Metric Set Filter Topology TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal NNReal InnerProductSpace

/-! ### 1. Weighted Sobolev inequalities with Japanese-bracket weights -/

section WeightedSobolevInequality

private lemma integrable_norm_rpow_of_memLp {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace E] {μ : Measure E} {f : E → F} {r : ℝ}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) : Integrable (fun x ↦ ‖f x‖ ^ r) μ := by
  simpa only [ENNReal.toReal_ofReal hr.le] using (integrable_norm_rpow_iff
    hf.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mpr hf

private lemma integral_rpow_mul_rpow_le_aux {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g h : E → ℝ} {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh_meas : AEStronglyMeasurable h μ)
    (hle : ∀ x, h x ≤ C * (f x ^ a * g x ^ b)) :
    Integrable h μ ∧ ∫ x, h x ∂μ ≤ C * ((∫ x, f x ∂μ) ^ a * (∫ x, g x ∂μ) ^ b) := by
  have hof : ∀ {u : E → ℝ}, (∀ x, 0 ≤ u x) → Integrable u μ →
      ∫⁻ x, ENNReal.ofReal (u x) ∂μ = ENNReal.ofReal (∫ x, u x ∂μ) := fun hu_nn hu ↦
    (ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hu_nn)).symm
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun x ↦ ENNReal.ofReal (f x)) (g := fun x ↦ ENNReal.ofReal (g x))
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal ha hb hab
  have h_le_enn : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤
      ENNReal.ofReal (C * ((∫ x, f x ∂μ) ^ a * (∫ x, g x ∂μ) ^ b)) := by
    calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal C * (ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (g x) ^ b) ∂μ :=
          lintegral_mono fun x ↦ by
            rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn x) ha,
              ENNReal.ofReal_rpow_of_nonneg (hg_nn x) hb,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x) _), ← ENNReal.ofReal_mul hC]
            exact ENNReal.ofReal_le_ofReal (hle x)
      _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (g x) ^ b ∂μ :=
          lintegral_const_mul'' _ (((hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const
            a).mul ((hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const b))
      _ ≤ ENNReal.ofReal C * ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ a *
            (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ b) := mul_le_mul_of_nonneg_left hhold zero_le
      _ = ENNReal.ofReal (C * ((∫ x, f x ∂μ) ^ a * (∫ x, g x ∂μ) ^ b)) := by
          rw [hof hf_nn hf, hof hg_nn hg,
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hf_nn) ha,
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hg_nn) hb,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hf_nn) _),
            ← ENNReal.ofReal_mul hC]
  have hh_int : Integrable h μ := ⟨hh_meas, by
    rw [hasFiniteIntegral_iff_eNorm, show (fun x ↦ ‖h x‖ₑ) = fun x ↦ ENNReal.ofReal (h x) from
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x)]]
    exact h_le_enn.trans_lt ENNReal.ofReal_lt_top⟩
  rw [hof hh_nn hh_int] at h_le_enn
  exact ⟨hh_int, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg hf_nn) _)
    (Real.rpow_nonneg (integral_nonneg hg_nn) _)))).mp h_le_enn⟩

private lemma integrable_weighted_fderiv_sq {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {β : ℝ} {G : EuclideanSpace ℝ (Fin d) → F}
    (hG : MemLp (fun x ↦ japaneseBracket x ^ (-β) • G x) 2 volume) :
    Integrable (fun x ↦ ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) volume :=
  ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) _),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (japaneseBracket_nonneg x),
        show (-β) * (2 : ℕ) = -2 * β by ring, mul_comm])

private lemma contDiff_japaneseBracket_rpow_aux {d : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ r) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ r) =
      fun x ↦ (1 + inner ℝ x x) ^ (r / 2) from funext fun x ↦ by
    rw [japaneseBracket_apply, real_inner_self_eq_norm_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]; ring_nf]
  exact (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).rpow_const_of_ne
    fun x ↦ by rw [real_inner_self_eq_norm_sq]; positivity

private lemma norm_fderiv_japaneseBracket_rpow_le {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket y ^ r) x‖ ≤
      |r| * japaneseBracket x ^ (r - 1) := by
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id x).norm_sq.const_add (1 : ℝ)).congr_fderiv ?_; ext v; simp [two_smul]
  have hrpow := hbase.rpow_const (p := r / 2) (Or.inl (by positivity))
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket y ^ r) x =
      (r * japaneseBracket x ^ (r - 2)) • innerSL ℝ x := by
    have hjb : (1 + ‖x‖ ^ 2) ^ (r / 2 - 1) = japaneseBracket x ^ (r - 2) := by
      rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket y ^ r) =
        fun y ↦ (1 + ‖y‖ ^ 2) ^ (r / 2) from funext fun y ↦ by
      rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf,
      hrpow.fderiv, hjb]; ext v; simp; ring
  rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (japaneseBracket_pos x) _), innerSL_apply_norm]
  calc |r| * japaneseBracket x ^ (r - 2) * ‖x‖
      ≤ |r| * japaneseBracket x ^ (r - 2) * japaneseBracket x :=
        mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x)
          (mul_nonneg (abs_nonneg r) (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
    _ = |r| * japaneseBracket x ^ (r - 1) := by
        rw [mul_assoc, ← Real.rpow_add_one (japaneseBracket_pos x).ne']; ring_nf

private def baseBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def scaledBumpPow {d : ℕ} (k : ℕ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (baseBump d (R⁻¹ • x)) ^ k

private lemma scaledBumpPow_eq_one_of_norm_le {d : ℕ} (k : ℕ) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) : scaledBumpPow k R x = 1 := by
  have h1 : baseBump d (R⁻¹ • x) = 1 := (baseBump d).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_one₀ hR).mpr hx)
  simp [scaledBumpPow, h1]

private lemma scaledBumpPow_eq_zero_of_le_norm {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * R ≤ ‖x‖) :
    scaledBumpPow k R x = 0 := by
  have h0 : baseBump d (R⁻¹ • x) = 0 := (baseBump d).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      ← div_eq_inv_mul, le_div_iff₀ hR]
    exact hx)
  simp [scaledBumpPow, h0, zero_pow (by omega : k ≠ 0)]

private noncomputable def bracketWeight {d : ℕ} (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  japaneseBracket x ^ (-α)

private noncomputable def weightedCutoff {d : ℕ} (α : ℝ) (k : ℕ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := scaledBumpPow k R x * bracketWeight α x

private lemma contDiff_weightedCutoff {d : ℕ} (α : ℝ) (k : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (weightedCutoff (d := d) α k R) :=
  (((baseBump d).contDiff.comp (contDiff_id.const_smul R⁻¹)).pow k).mul
    (contDiff_japaneseBracket_rpow_aux _)

private lemma hasCompactSupport_weightedCutoff {d : ℕ} (α : ℝ) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : 0 < R) : HasCompactSupport (weightedCutoff (d := d) α k R) := by
  refine HasCompactSupport.mul_right (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (2 * R)) fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  exact hx (scaledBumpPow_eq_zero_of_le_norm hk hR hgt.le)

private lemma exists_bound_fderiv_scaledBumpPow (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {R : ℝ}, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (scaledBumpPow k R) x‖ ≤
        B * (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) * japaneseBracket x ^ (-1 : ℝ) := by
  have hcont : Continuous fun z ↦ ‖fderiv ℝ (baseBump d) z‖ :=
    ((baseBump d).contDiff.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).norm
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨3 * max B₀ 0, by positivity, fun {k} hk {R} hR x ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hrhs_nn : 0 ≤ 3 * max B₀ 0 * (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) *
      japaneseBracket x ^ (-1 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (pow_nonneg (baseBump d).nonneg _)) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)
  by_cases hlt : ‖x‖ < R
  · have hev : scaledBumpPow (d := d) k R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with y hy
      exact scaledBumpPow_eq_one_of_norm_le k hR_pos (mem_ball_zero_iff.mp hy).le
    rwa [hev.fderiv_eq, fderiv_const_apply, norm_zero]
  by_cases hgt : 2 * R < ‖x‖
  · have hev : scaledBumpPow (d := d) k R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      exact scaledBumpPow_eq_zero_of_le_norm hk hR_pos (le_of_lt hy)
    rwa [hev.fderiv_eq, fderiv_const_apply, norm_zero]
  push Not at hlt hgt
  have hchi : HasFDerivAt (fun y ↦ baseBump d (R⁻¹ • y)) ((fderiv ℝ (baseBump d) (R⁻¹ • x)).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (((baseBump d).contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  have hpow : HasFDerivAt (scaledBumpPow k R) (((k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1)) •
      ((fderiv ℝ (baseBump d) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
    (hchi.pow k).congr_fderiv (by ext v; simp [smul_smul, mul_comm])
  have hmem : R⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR_pos), inv_mul_le_iff₀ hR_pos]; linarith
  have hB_le : ‖fderiv ℝ (baseBump d) (R⁻¹ • x)‖ ≤ max B₀ 0 := by
    have hb := hB₀ (R⁻¹ • x) hmem; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  have hcomp_le : ‖(fderiv ℝ (baseBump d) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))‖ ≤ max B₀ 0 * R⁻¹ := by
    refine ((fderiv ℝ (baseBump d) (R⁻¹ • x)).opNorm_comp_le _).trans
      (mul_le_mul hB_le ((norm_smul_le R⁻¹ _).trans ?_) (norm_nonneg _) (le_max_right _ _))
    rw [Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
    exact mul_le_of_le_one_right (inv_pos.mpr hR_pos).le ContinuousLinearMap.norm_id_le
  have hjb_le : japaneseBracket x ≤ 3 * R := by
    rw [japaneseBracket_apply, Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg x]
  have hRinv_le : R⁻¹ ≤ 3 * japaneseBracket x ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (by field_simp [hR_pos.ne'] : R⁻¹ = 3 / (3 * R)).trans_le
      (div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos x) hjb_le)
  rw [hpow.fderiv, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (baseBump d).nonneg _))]
  have hχk_nn : 0 ≤ (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) :=
    mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (baseBump d).nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hcomp_le hχk_nn
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRinv_le (le_max_right B₀ 0))
    hχk_nn
  exact (h1.trans h2).trans_eq (by ring)

private lemma norm_fderiv_weightedCutoff_le {d : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ {k : ℕ}, 1 ≤ k → ∀ {R : ℝ}, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (scaledBumpPow k R) x‖ ≤
        B * (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) * japaneseBracket x ^ (-1 : ℝ))
    {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 1 ≤ R)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hka : (k : ℝ) * a ≤ (k : ℝ) - 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (weightedCutoff α k R) x‖ ≤
      (α + B * (k : ℝ)) * (scaledBumpPow k R x) ^ a * japaneseBracket x ^ (-α - 1) := by
  have hjb_pos := japaneseBracket_pos x
  have hχ_nn : 0 ≤ baseBump d (R⁻¹ • x) := (baseBump d).nonneg
  have hη_nn : 0 ≤ scaledBumpPow k R x := pow_nonneg hχ_nn k
  have hη_le_a : scaledBumpPow k R x ≤ (scaledBumpPow k R x) ^ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hη_nn
      (pow_le_one₀ hχ_nn (baseBump d).le_one) ha0 ha1
  have hχ_le_a : (baseBump d (R⁻¹ • x)) ^ (k - 1) ≤ (scaledBumpPow k R x) ^ a := by
    rcases eq_or_ne k 1 with rfl | hk_ne
    · have ha_zero : a = 0 := by simp only [Nat.cast_one, one_mul, sub_self] at hka; linarith
      simp [ha_zero]
    · rw [scaledBumpPow, ← Real.rpow_natCast (baseBump d (R⁻¹ • x)) k,
        ← Real.rpow_natCast (baseBump d (R⁻¹ • x)) (k - 1), ← Real.rpow_mul hχ_nn]
      rcases hχ_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (Nat.cast_ne_zero.mpr (by omega))]; exact Real.rpow_nonneg le_rfl _
      · rw [Nat.cast_sub hk, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_ge hpos (baseBump d).le_one hka
  have h1 : ‖scaledBumpPow k R x • fderiv ℝ (bracketWeight (d := d) α) x‖ ≤
      α * (scaledBumpPow k R x) ^ a * japaneseBracket x ^ (-α - 1) := by
    rw [norm_smul, Real.norm_of_nonneg hη_nn]
    have hbw := norm_fderiv_japaneseBracket_rpow_le (-α) x
    rw [abs_of_nonpos (neg_nonpos.mpr hα), neg_neg] at hbw
    exact (mul_le_mul hη_le_a hbw (norm_nonneg _) (Real.rpow_nonneg hη_nn _)).trans_eq (by ring)
  have h2 : ‖bracketWeight (d := d) α x • fderiv ℝ (scaledBumpPow k R) x‖ ≤
      (B * (k : ℝ)) * (scaledBumpPow k R x) ^ a * japaneseBracket x ^ (-α - 1) := by
    rw [norm_smul, bracketWeight, Real.norm_of_nonneg (Real.rpow_nonneg hjb_pos.le _)]
    calc japaneseBracket x ^ (-α) * ‖fderiv ℝ (scaledBumpPow k R) x‖
        ≤ japaneseBracket x ^ (-α) *
            (B * (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) * japaneseBracket x ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hB hk hR x) (Real.rpow_nonneg hjb_pos.le _)
      _ = B * (k : ℝ) * (baseBump d (R⁻¹ • x)) ^ (k - 1) *
            japaneseBracket x ^ (-α - 1) := by
          rw [mul_left_comm (japaneseBracket x ^ _) (B * (k : ℝ) * _), ← Real.rpow_add hjb_pos,
            sub_eq_add_neg]
      _ ≤ B * (k : ℝ) * (scaledBumpPow k R x) ^ a * japaneseBracket x ^ (-α - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ_le_a
            (mul_nonneg hB0 (Nat.cast_nonneg k))) (Real.rpow_nonneg hjb_pos.le _)
  have hcd1 : DifferentiableAt ℝ (scaledBumpPow (d := d) k R) x :=
    (((baseBump d).contDiff.comp (contDiff_id.const_smul R⁻¹)).pow k).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  have hcd2 : DifferentiableAt ℝ (bracketWeight (d := d) α) x :=
    (contDiff_japaneseBracket_rpow_aux (-α)).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  rw [show weightedCutoff α k R = fun y ↦ scaledBumpPow k R y * bracketWeight α y from rfl,
    fderiv_fun_mul hcd1 hcd2]
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma abs_weightedCutoff_mul_rpow_le_one {d : ℕ} {α β : ℝ} (hβα : β ≤ α)
    (k : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |weightedCutoff α k R x * japaneseBracket x ^ β| ≤ 1 := by
  have hjb_pos := japaneseBracket_pos x
  rw [weightedCutoff, scaledBumpPow, bracketWeight, mul_assoc, ← Real.rpow_add hjb_pos,
    abs_of_nonneg (mul_nonneg (pow_nonneg (baseBump d).nonneg k) (Real.rpow_nonneg hjb_pos.le _))]
  calc (baseBump d (R⁻¹ • x)) ^ k * japaneseBracket x ^ (-α + β)
      ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (baseBump d).nonneg (baseBump d).le_one)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith))
        (by positivity) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_fderiv_mul_sq {d : ℕ} {α : ℝ} {k : ℕ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hDψf : MemLp (fun x ↦ (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)) 2 volume) :
    Integrable (fun x ↦ ‖fderiv ℝ (weightedCutoff α k R) x‖ ^ 2 * |f x| ^ 2) volume :=
  ((memLp_two_iff_integrable_sq_norm hDψf.aestronglyMeasurable).mp hDψf).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, mul_pow])

private lemma finite_scale_weighted_sobolev {d : ℕ} (hd : 3 ≤ d) {α β : ℝ} (hβα : β ≤ α)
    (k : ℕ) (R : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hw : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f G)
    (hψf : MemLp (fun x ↦ weightedCutoff α k R x * f x) 2 volume)
    (hDψf : MemLp (fun x ↦ (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)) 2 volume)
    (hG2 : MemLp (fun x ↦ japaneseBracket x ^ (-β) • G x) 2 volume) :
    let Csob : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (2 : ℝ≥0∞).toReal
    MemLp (fun x ↦ weightedCutoff α k R x * f x)
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
    (∫ x, |weightedCutoff α k R x * f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
        (((d : ℝ) - 2) / (d : ℝ)) ≤
      2 * Csob ^ 2 * (∫ x, ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
        2 * Csob ^ 2 * ∫ x, ‖fderiv ℝ (weightedCutoff α k R) x‖ ^ 2 * |f x| ^ 2 := by
  intro Csob
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  let pstar_real : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have hpstar_pos : 0 < pstar_real := by positivity
  let pstar : ℝ≥0∞ := ENNReal.ofReal pstar_real
  have hpstar_ne_zero : pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hpstar_ne_top : pstar ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin, show pstar = ENNReal.ofReal pstar_real from rfl,
      ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
      ← ENNReal.ofReal_inv_of_pos hd_pos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : pstar_real⁻¹ + (d : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
      dsimp [pstar_real]; field_simp [hd_pos.ne', hdm2.ne']; ring
    rw [hsum, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have _ : Fact (1 ≤ pstar) := ⟨by
    dsimp [pstar]; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hdm2]; linarith)⟩
  have hG_aesm : AEStronglyMeasurable G volume := by
    rw [show G = fun x ↦ japaneseBracket x ^ β • (japaneseBracket x ^ (-β) • G x) from by
      ext x v; rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero, one_mul]]
    exact (continuous_japaneseBracket_rpow _).aestronglyMeasurable.smul hG2.aestronglyMeasurable
  have hψG_mem : MemLp (fun x ↦ weightedCutoff α k R x • G x) 2 volume := by
    refine hG2.of_le ((contDiff_weightedCutoff α k R).continuous.aestronglyMeasurable.smul hG_aesm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [show weightedCutoff α k R x • G x =
        (weightedCutoff α k R x * japaneseBracket x ^ β) •
          (japaneseBracket x ^ (-β) • G x) from by
      rw [smul_smul, mul_assoc, ← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel,
        Real.rpow_zero, mul_one], norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_weightedCutoff_mul_rpow_le_one hβα k R x)
  have hD_mem : MemLp (fun x ↦ weightedCutoff α k R x • G x +
      (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)) 2 volume := hψG_mem.add hDψf
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hvol_top : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by simp
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (by rw [hvol_top]; exact hψf) (by rw [hvol_top]; exact hD_mem)
    (hw.contDiff_smul (contDiff_weightedCutoff (d := d) α k R))
  let Su := TauCeti.W1p.sobolevEmbeddingTopL (mu := volume) (p := 2) hpstar_ne_top hexp u
  have hSu_ae_top : (Su : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ weightedCutoff α k R x * f x :=
    (TauCeti.W1p.coeFn_sobolevEmbeddingTopL (mu := volume) (p := 2) hpstar_ne_top hexp u).trans
      hu_val
  refine ⟨by have hmem_res := (Lp.memLp Su).ae_eq hSu_ae_top; rwa [hvol_top] at hmem_res, ?_⟩
  have hsob_sq : ‖Su‖ ^ 2 ≤ Csob ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg Su)
      (TauCeti.W1p.norm_sobolevEmbeddingTopL_le (mu := volume) (p := 2) hpstar_ne_top hexp u)
      2).trans_eq (mul_pow _ _ 2)
  have hSu_int_res : ∫ x, |weightedCutoff α k R x * f x| ^ pstar_real ∂(volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖Su‖ ^ pstar_real := by
    have hlp := Lp.integral_norm_rpow_eq_norm_rpow hpstar_ne_zero hpstar_ne_top Su
    simp only [pstar, ENNReal.toReal_ofReal hpstar_pos.le] at hlp
    rw [← hlp]; exact integral_congr_ae (hSu_ae_top.symm.mono fun x hx ↦ by
      dsimp only at hx; dsimp only; rw [hx, Real.norm_eq_abs])
  have hLHS : (∫ x, |weightedCutoff α k R x * f x| ^ pstar_real) ^ (((d : ℝ) - 2) / (d : ℝ)) =
      ‖Su‖ ^ 2 := by
    rw [show ∫ x, |weightedCutoff α k R x * f x| ^ pstar_real = ‖Su‖ ^ pstar_real from by
      rw [← hSu_int_res, hvol_top], ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_two]
    congr 1; dsimp [pstar_real]; field_simp [hd_pos.ne', hdm2.ne']
  have hgrad_int_res : ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ x, ‖weightedCutoff α k R x • G x +
      (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)‖ ^ 2 ∂(volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u)]
    exact integral_congr_ae (hu_grad.mono fun x hx ↦ by
      dsimp only; rw [hx, LinearIsometryEquiv.norm_map])
  have hInt1 := integrable_weighted_fderiv_sq hG2
  have hInt2 := integrable_fderiv_mul_sq hDψf
  have hRHS : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
      2 * (∫ x, ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
        2 * ∫ x, ‖fderiv ℝ (weightedCutoff α k R) x‖ ^ 2 * |f x| ^ 2 := by
    rw [show ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ x, ‖weightedCutoff α k R x • G x +
        (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)‖ ^ 2 from by
          rw [hgrad_int_res, hvol_top],
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hInt1.const_mul 2)
        (hInt2.const_mul 2)]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm hD_mem.aestronglyMeasurable).mp hD_mem)
      ((hInt1.const_mul 2).add (hInt2.const_mul 2)) fun x ↦ ?_
    have h1 : ‖weightedCutoff α k R x • G x‖ ≤ ‖G x‖ * japaneseBracket x ^ (-β) := by
      rw [show weightedCutoff α k R x • G x =
          (weightedCutoff α k R x * japaneseBracket x ^ β) •
            (japaneseBracket x ^ (-β) • G x) from by
        rw [smul_smul, mul_assoc, ← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel,
          Real.rpow_zero, mul_one], norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (abs_weightedCutoff_mul_rpow_le_one hβα k R x)).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) _), mul_comm]
    have h1sq : ‖weightedCutoff α k R x • G x‖ ^ 2 ≤ ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β) :=
      (pow_le_pow_left₀ (norm_nonneg (weightedCutoff α k R x • G x)) h1 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_two (japaneseBracket x ^ _),
          ← Real.rpow_mul (japaneseBracket_nonneg x), show (-β) * 2 = -2 * β by ring])
    have h2sq : ‖(fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)‖ ^ 2 =
        ‖fderiv ℝ (weightedCutoff α k R) x‖ ^ 2 * |f x| ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, mul_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg (weightedCutoff α k R x • G x +
      (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x))) (norm_add_le _ _) 2
    nlinarith [sq_nonneg (‖weightedCutoff α k R x • G x‖ -
      ‖(fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)‖)]
  rw [hLHS]
  exact hsob_sq.trans ((mul_le_mul_of_nonneg_left hRHS (sq_nonneg Csob)).trans_eq (by ring))

private lemma fatou_pass_to_limit {d : ℕ} (hd : 3 ≤ d) (α : ℝ) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_aesm : AEStronglyMeasurable f volume)
    {rhs : ℝ} (hrhs : 0 ≤ rhs)
    (hbound : ∀ n : ℕ,
      MemLp (fun x ↦ weightedCutoff α k ((n : ℝ) + 1) x * f x)
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
      (∫ x, |weightedCutoff α k ((n : ℝ) + 1) x * f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (((d : ℝ) - 2) / (d : ℝ)) ≤ rhs) :
    MemLp (fun x ↦ bracketWeight α x * f x)
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
    (∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
        japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) ^
        (((d : ℝ) - 2) / (d : ℝ)) ≤ rhs := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  let pstar_real : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have hpstar_pos : 0 < pstar_real := by positivity
  let pstar : ℝ≥0∞ := ENNReal.ofReal pstar_real
  have hpstar_ne_zero : pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hpstar_ne_top : pstar ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let θ : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos hdm2 hd_pos
  have hliminf : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖bracketWeight α x * f x‖ₑ ^ pstar_real ≤
        atTop.liminf fun n : ℕ ↦ ‖weightedCutoff α k ((n : ℝ) + 1) x * f x‖ₑ ^ pstar_real :=
    fun x ↦ by
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖weightedCutoff α k ((n : ℝ) + 1) x * f x‖ₑ ^ pstar_real =
            ‖bracketWeight α x * f x‖ₑ ^ pstar_real := by
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hnx : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by
          have : (Nat.ceil ‖x‖ : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
        simp [weightedCutoff, scaledBumpPow_eq_one_of_norm_le k (by positivity) hnx]
      exact le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr'
        (hev.mono fun _ h ↦ h.symm))).symm
  have hfatou : ∫⁻ x, ‖bracketWeight α x * f x‖ₑ ^ pstar_real ≤
      atTop.liminf fun n : ℕ ↦ ∫⁻ x, ‖weightedCutoff α k ((n : ℝ) + 1) x * f x‖ₑ ^ pstar_real :=
    (lintegral_mono hliminf).trans (lintegral_liminf_le' fun n ↦
      ((hbound n).1.aestronglyMeasurable.eNorm).pow_const _)
  have hlin_eq : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable (fun x ↦ |u x| ^ pstar_real) volume →
      ∫⁻ x, ‖u x‖ₑ ^ pstar_real = ENNReal.ofReal (∫ x, |u x| ^ pstar_real) := fun {u} hu ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall
      fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpstar_pos.le]
  have h_n_bound : ∀ n : ℕ, ∫⁻ x, ‖weightedCutoff α k ((n : ℝ) + 1) x * f x‖ₑ ^ pstar_real ≤
      ENNReal.ofReal (rhs ^ θ⁻¹) := fun n ↦ by
    have hbn := hbound n
    rw [hlin_eq (integrable_norm_rpow_of_memLp hpstar_pos hbn.1)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_nn : 0 ≤ ∫ x, |weightedCutoff α k ((n : ℝ) + 1) x * f x| ^ pstar_real :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn θ) hbn.2 (inv_pos.mpr hθ_pos).le
    rwa [← Real.rpow_mul hint_nn, mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one] at hp
  have hlim_le : ∫⁻ x, ‖bracketWeight α x * f x‖ₑ ^ pstar_real ≤ ENNReal.ofReal (rhs ^ θ⁻¹) :=
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall h_n_bound)).trans_eq
      tendsto_const_nhds.liminf_eq)
  have hwf_aesm : AEStronglyMeasurable (fun x ↦ bracketWeight α x * f x) volume :=
    (contDiff_japaneseBracket_rpow_aux _).continuous.aestronglyMeasurable.mul hf_aesm
  have hmem : MemLp (fun x ↦ bracketWeight α x * f x) pstar volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_ne_zero hpstar_ne_top hwf_aesm,
      ENNReal.toReal_ofReal hpstar_pos.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hlim_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hmem, ?_⟩
  rw [show (fun x ↦ |f x| ^ pstar_real * japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) =
      fun x ↦ |bracketWeight α x * f x| ^ pstar_real from funext fun x ↦ by
    have hjb_pos := japaneseBracket_pos x
    rw [bracketWeight, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hjb_pos _),
      Real.mul_rpow (Real.rpow_nonneg hjb_pos.le _) (abs_nonneg _), ← Real.rpow_mul hjb_pos.le,
      mul_comm]; congr 2; dsimp [pstar_real]; ring]
  rw [hlin_eq (integrable_norm_rpow_of_memLp hpstar_pos hmem)] at hlim_le
  refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hrhs _)).mp hlim_le) hθ_pos.le).trans_eq ?_
  rw [← Real.rpow_mul hrhs, inv_mul_cancel₀ hθ_pos.ne', Real.rpow_one]

private lemma memLp_weightedCutoff_of_memLp_two {d : ℕ} (α : ℝ) (k : ℕ) (hk : 1 ≤ k) (R : ℝ)
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : MemLp f 2 volume) :
    MemLp (fun x ↦ weightedCutoff α k R x * f x) 2 volume ∧
    MemLp (fun x ↦ (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)) 2 volume := by
  have hψ_cpt := hasCompactSupport_weightedCutoff (d := d) α hk hR
  have hψ_cont := (contDiff_weightedCutoff (d := d) α k R).continuous
  obtain ⟨M₁, hM₁⟩ := hψ_cont.norm.bddAbove_range_of_hasCompactSupport hψ_cpt.norm
  have hDψ_cont : Continuous (fderiv ℝ (weightedCutoff (d := d) α k R)) :=
    (contDiff_weightedCutoff (d := d) α k R).continuous_fderiv (by simp)
  obtain ⟨M₂, hM₂⟩ := hDψ_cont.norm.bddAbove_range_of_hasCompactSupport (hψ_cpt.fderiv ℝ).norm
  refine ⟨(hf2.norm.const_mul (max M₁ 0)).mono'
      (hψ_cont.aestronglyMeasurable.mul hf2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        simp only [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
          ((hM₁ ⟨x, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)),
    (hf2.norm.const_mul (max M₂ 0)).mono'
      ((ContinuousLinearMap.smulRightL ℝ _ ℝ).aestronglyMeasurable_comp₂
        hDψ_cont.aestronglyMeasurable hf2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        simp only [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hM₂ ⟨x, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _))⟩

private lemma memLp_weightedCutoff_of_continuous {d : ℕ} (α : ℝ) (k : ℕ) (hk : 1 ≤ k) (R : ℝ)
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    MemLp (fun x ↦ weightedCutoff α k R x * f x) 2 volume ∧
    MemLp (fun x ↦ (fderiv ℝ (weightedCutoff α k R) x).smulRight (f x)) 2 volume := by
  have hψ_cpt := hasCompactSupport_weightedCutoff (d := d) α hk hR
  have hDψ_cont : Continuous (fderiv ℝ (weightedCutoff (d := d) α k R)) :=
    (contDiff_weightedCutoff (d := d) α k R).continuous_fderiv (by simp)
  refine ⟨((contDiff_weightedCutoff (d := d) α k R).continuous.mul hf).memLp_of_hasCompactSupport
      hψ_cpt.mul_right, (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      ℝ).isBoundedBilinearMap.continuous).comp (hDψ_cont.prodMk hf)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hψ_cpt.fderiv ℝ).isCompact fun x hx ↦ by
        by_contra hnot
        have h0 : fderiv ℝ (weightedCutoff (d := d) α k R) x = 0 :=
          Function.notMem_support.mp fun hmem ↦ hnot (subset_tsupport _ hmem)
        exact hx (by simp [h0]))⟩

/-- **Japanese-bracket weighted Sobolev inequality for weak $H^1_{\mathrm{loc}}$ profiles
($s = 2$)**.
For $d \ge 3$, $\alpha \ge 0$, and $\beta \le \alpha$, there exist constants $c_1, c_2 > 0$
depending only on $d$, $\alpha$, and $\beta$ (in fact independent of $\beta$) such that for every
$f \in L^2(\mathbb{R}^d)$ having a weak Fréchet derivative $G$ on $\mathbb{R}^d$ with
$\langle \cdot \rangle^{-\beta} G \in L^2(\mathbb{R}^d)$, one has
$\langle \cdot \rangle^{-\alpha} f \in L^{\frac{2d}{d-2}}(\mathbb{R}^d)$ and
$$\left(\int_{\mathbb{R}^d} |f(x)|^{\frac{2d}{d-2}}
    \langle x \rangle^{-\frac{2\alpha d}{d-2}}\,dx\right)^{\frac{d-2}{d}}
  \le c_1 \int_{\mathbb{R}^d} \|G(x)\|^2 \langle x \rangle^{-2\beta}\,dx
    + c_2 \int_{\mathbb{R}^d} f(x)^2\,dx.$$ -/
theorem japaneseBracket_weighted_sobolev_two_of_hasWeakFDerivOn {d : ℕ} (hd : 3 ≤ d)
    {α β : ℝ} (hα : 0 ≤ α) (hβα : β ≤ α) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f G →
        MemLp f 2 volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-β) • G x) 2 volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-α) * f x)
          (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
        (∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
            japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) ^
            (((d : ℝ) - 2) / (d : ℝ)) ≤
          c₁ * (∫ x, ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) + c₂ * ∫ x, f x ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_fderiv_scaledBumpPow d
  let Csob : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (2 : ℝ≥0∞).toReal
  let K : ℝ := α + B * 1
  let c₁ : ℝ := 2 * Csob ^ 2 + 1
  let c₂ : ℝ := 2 * Csob ^ 2 * K ^ 2 + 1
  have hc₁_pos : 0 < c₁ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hc₂_pos : 0 < c₂ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun f G hw hf2 hG2 ↦ ?_⟩
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hG_nn : 0 ≤ ∫ x, ‖G x‖ ^ 2 * japaneseBracket x ^ (-2 * β) :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)
  have hf2_nn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  refine fatou_pass_to_limit hd α 1 hf2.aestronglyMeasurable
    (add_nonneg (mul_nonneg hc₁_pos.le hG_nn) (mul_nonneg hc₂_pos.le hf2_nn)) fun n ↦ ?_
  have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hψf, hDψf⟩ :=
    memLp_weightedCutoff_of_memLp_two α 1 le_rfl ((n : ℝ) + 1) (by positivity) hf2
  obtain ⟨hmem_n, hsob_n⟩ :=
    finite_scale_weighted_sobolev hd hβα 1 ((n : ℝ) + 1) hw hψf hDψf hG2
  have herr_le : ∀ x, ‖fderiv ℝ (weightedCutoff α 1 ((n : ℝ) + 1)) x‖ ^ 2 * |f x| ^ 2 ≤
      K ^ 2 * (f x ^ 2) := fun x ↦ by
    have hgrad := norm_fderiv_weightedCutoff_le hB0 hB hα le_rfl hR (a := 0) le_rfl zero_le_one
      (by simp) x
    simp only [Nat.cast_one, Real.rpow_zero, mul_one] at hgrad
    have hK_nn : 0 ≤ K := by dsimp [K]; linarith
    have hK_le : ‖fderiv ℝ (weightedCutoff α 1 ((n : ℝ) + 1)) x‖ ≤ K :=
      hgrad.trans (by
        simpa only [K, mul_one] using mul_le_of_le_one_right hK_nn
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith)))
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hK_le 2) (sq_nonneg _)
  have herr_int : ∫ x, ‖fderiv ℝ (weightedCutoff α 1 ((n : ℝ) + 1)) x‖ ^ 2 * |f x| ^ 2 ≤
      K ^ 2 * ∫ x, f x ^ 2 :=
    (integral_mono (integrable_fderiv_mul_sq hDψf) (hf2_int.const_mul _) herr_le).trans_eq
      (integral_const_mul _ _)
  have h2c₂ : 2 * Csob ^ 2 * K ^ 2 ≤ c₂ := by dsimp [c₂]; linarith
  exact ⟨hmem_n, hsob_n.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by dsimp [c₁]; linarith) hG_nn) (((mul_le_mul_of_nonneg_left herr_int
      (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2c₂ hf2_nn)))⟩

private lemma hasWeakFDerivOn_fderiv_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f (fderiv ℝ f) :=
  TauCeti.hasWeakFDerivOn_of_differentiableOn
    ((hf.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    fun x _ ↦ hf.differentiable one_ne_zero x

private lemma young_half_absorb {a L G C F : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (h : L ≤ G + C * (L ^ a * F ^ (1 - a))) :
    L ≤ 2 * G + 2 * ((1 - a) * (2 * a) ^ (a / (1 - a)) * C ^ (1 / (1 - a))) * F := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := a) (w₂ := 1 - a)
    (p₁ := (2 * a)⁻¹ * L) (p₂ := (2 * a) ^ (a / (1 - a)) * C ^ (1 / (1 - a)) * F)
    ha0.le h1ma.le (by positivity) (by positivity) (by ring)
  have h2a_ne : (2 * a) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hlhs_eq : ((2 * a)⁻¹ * L) ^ a *
      ((2 * a) ^ (a / (1 - a)) * C ^ (1 / (1 - a)) * F) ^ (1 - a) =
      C * (L ^ a * F ^ (1 - a)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr (by positivity)) hL, Real.mul_rpow (by positivity) hF,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hC _), Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hC,
      div_mul_cancel₀ _ h1ma.ne', div_mul_cancel₀ _ h1ma.ne', Real.rpow_one]
    field_simp [h2a_ne]
  rw [hlhs_eq, show a * ((2 * a)⁻¹ * L) = (1 / 2 : ℝ) * L by field_simp [ha0.ne']] at hgm; linarith

private lemma japaneseBracket_weighted_sobolev_gt_two {d : ℕ} (hd : 3 ≤ d)
    {α β : ℝ} (hα : 0 ≤ α) (hβα : β ≤ α) {s : ℝ}
    (hs2 : 2 < s) (hs_top : s ≤ 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f →
        MemLp f (ENNReal.ofReal s) volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-β) • fderiv ℝ f x) 2 volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-α) * f x)
          (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
        (∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
            japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) ^
            (((d : ℝ) - 2) / (d : ℝ)) ≤
          c₁ * (∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
            c₂ * (∫ x, |f x| ^ s) ^ (2 / s) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsm2 : 0 < s - 2 := by linarith
  have hs_pos : 0 < s := by linarith
  by_cases h_crit : α = 0 ∧ s = 2 * (d : ℝ) / ((d : ℝ) - 2)
  · rcases h_crit with ⟨rfl, rfl⟩
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun f _ hfs hfgrad ↦ ?_⟩
    have hG_nn : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β) :=
      integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)
    have hpstar_pos : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2) := by positivity
    have hfs_int := integrable_norm_rpow_of_memLp hpstar_pos hfs
    have hfs_nn : 0 ≤ ∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow_eq : (2 : ℝ) / (2 * (d : ℝ) / ((d : ℝ) - 2)) = ((d : ℝ) - 2) / (d : ℝ) := by
      field_simp [hd_pos.ne', hdm2.ne']
    refine ⟨by simpa only [neg_zero, Real.rpow_zero, one_mul] using hfs, ?_⟩
    simp only [mul_zero, zero_mul, zero_div, Real.rpow_zero, mul_one, one_mul]
    rw [← hpow_eq]
    exact le_add_of_nonneg_left hG_nn
  · obtain ⟨B, hB0, hB⟩ := exists_bound_fderiv_scaledBumpPow d
    have hw_exp_lt : (d : ℝ) < 2 * (α + 1) * s / (s - 2) := by
      have hs_mul : s * ((d : ℝ) - 2) ≤ 2 * (d : ℝ) := (le_div_iff₀ hdm2).mp hs_top
      have hd_le_ratio : (d : ℝ) / 2 ≤ s / (s - 2) := by
        rw [div_le_div_iff₀ two_pos hsm2]; linarith
      rcases hα.eq_or_lt with rfl | hα_pos
      · have hs_strict : s < 2 * (d : ℝ) / ((d : ℝ) - 2) :=
          lt_of_le_of_ne hs_top fun h ↦ h_crit ⟨rfl, h⟩
        have hs_mul_lt : s * ((d : ℝ) - 2) < 2 * (d : ℝ) := (lt_div_iff₀ hdm2).mp hs_strict
        have hd_lt_ratio : (d : ℝ) / 2 < s / (s - 2) := by
          rw [div_lt_div_iff₀ two_pos hsm2]; linarith
        calc (d : ℝ) = 2 * (0 + 1) * ((d : ℝ) / 2) := by ring
          _ < 2 * (0 + 1) * (s / (s - 2)) := by linarith
          _ = 2 * (0 + 1) * s / (s - 2) := by ring
      · calc (d : ℝ) = 2 * ((d : ℝ) / 2) := by ring
          _ < 2 * (α + 1) * ((d : ℝ) / 2) := by nlinarith
          _ ≤ 2 * (α + 1) * (s / (s - 2)) :=
              mul_le_mul_of_nonneg_left hd_le_ratio (by linarith)
          _ = 2 * (α + 1) * s / (s - 2) := by ring
    let weightExp : ℝ := 2 * (α + 1) * s / (s - 2)
    have hweight_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracket x ^ (-weightExp)) volume :=
      (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
        (r := weightExp) (by simpa only [finrank_euclideanSpace_fin] using hw_exp_lt)).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring)
    let W_int : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), japaneseBracket x ^ (-weightExp)
    have hW_nn : 0 ≤ W_int := integral_nonneg fun x ↦ Real.rpow_nonneg (japaneseBracket_nonneg x) _
    let Csob : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (2 : ℝ≥0∞).toReal
    let K : ℝ := α + B * 1
    let c₁ : ℝ := 2 * Csob ^ 2 + 1
    let c₂ : ℝ := 2 * Csob ^ 2 * K ^ 2 * W_int ^ ((s - 2) / s) + 1
    have hc₁_pos : 0 < c₁ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
    have hc₂_pos : 0 < c₂ := add_pos_of_nonneg_of_pos
      (mul_nonneg (by positivity) (Real.rpow_nonneg hW_nn _)) zero_lt_one
    refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun f hf hfs hfgrad ↦ ?_⟩
    have hfs_int : Integrable (fun x ↦ |f x| ^ s) volume := by
      simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp hs_pos hfs
    have hfs_nn : 0 ≤ ∫ x, |f x| ^ s := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hG_nn : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β) :=
      integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)
    refine fatou_pass_to_limit hd α 1 hf.continuous.aestronglyMeasurable (add_nonneg
      (mul_nonneg hc₁_pos.le hG_nn) (mul_nonneg hc₂_pos.le (Real.rpow_nonneg hfs_nn _))) fun n ↦ ?_
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hψf, hDψf⟩ := memLp_weightedCutoff_of_continuous α 1 le_rfl ((n : ℝ) + 1)
      (by positivity) hf.continuous
    obtain ⟨hmem_n, hsob_n⟩ := finite_scale_weighted_sobolev hd hβα 1 ((n : ℝ) + 1)
      (hasWeakFDerivOn_fderiv_of_contDiff hf) hψf hDψf hfgrad
    have herr_le := (integral_rpow_mul_rpow_le_aux (μ := volume) (C := K ^ 2)
      (a := 2 / s) (b := (s - 2) / s) (sq_nonneg _)
      (by positivity) (by positivity) (by field_simp [hs_pos.ne']; ring)
      (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun x ↦ Real.rpow_nonneg (japaneseBracket_nonneg x) _)
      (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hfs_int hweight_int (integrable_fderiv_mul_sq hDψf).aestronglyMeasurable fun x ↦ by
        have hgrad := norm_fderiv_weightedCutoff_le hB0 hB hα le_rfl hR (a := 0) le_rfl zero_le_one
          (by simp) x
        simp only [Nat.cast_one, Real.rpow_zero, mul_one] at hgrad
        have hjb_pos := japaneseBracket_pos x
        have hgrad_sq : ‖fderiv ℝ (weightedCutoff α 1 ((n : ℝ) + 1)) x‖ ^ 2 ≤
            K ^ 2 * japaneseBracket x ^ (-2 * (α + 1)) :=
          (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans_eq (by
            rw [mul_pow, ← Real.rpow_two (japaneseBracket x ^ _), ← Real.rpow_mul hjb_pos.le,
              show (α + B) ^ 2 = K ^ 2 by dsimp [K]; ring,
              show (-α - 1) * 2 = -2 * (α + 1) by ring])
        rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hjb_pos.le,
          mul_div_cancel₀ _ hs_pos.ne', Real.rpow_two,
          show -weightExp * ((s - 2) / s) = -2 * (α + 1) by
            dsimp [weightExp]; field_simp [hs_pos.ne', hsm2.ne']]
        exact (mul_le_mul_of_nonneg_right hgrad_sq (sq_nonneg _)).trans_eq (by ring)).2
    refine ⟨hmem_n, hsob_n.trans (add_le_add (mul_le_mul_of_nonneg_right
      (by dsimp [c₁]; linarith) hG_nn) ?_)⟩
    have h2c₂ : 2 * Csob ^ 2 * K ^ 2 * W_int ^ ((s - 2) / s) ≤ c₂ := by dsimp [c₂]; linarith
    exact ((mul_le_mul_of_nonneg_left herr_le (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right h2c₂ (Real.rpow_nonneg hfs_nn _))

private lemma japaneseBracket_weighted_sobolev_lt_two {d : ℕ} (hd : 3 ≤ d)
    {α β : ℝ} (hα : 0 ≤ α) (hβα : β ≤ α) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f →
        MemLp f (ENNReal.ofReal s) volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-β) • fderiv ℝ f x) 2 volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-α) * f x)
          (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
        (∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
            japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) ^
            (((d : ℝ) - 2) / (d : ℝ)) ≤
          c₁ * (∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
            c₂ * (∫ x, |f x| ^ s) ^ (2 / s) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_fderiv_scaledBumpPow d
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hs_pos : 0 < s := by linarith
  let pstar_real : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  let denom_a : ℝ := 2 * (d : ℝ) - s * ((d : ℝ) - 2)
  have hdenom_a_pos : 0 < denom_a := by dsimp [denom_a]; nlinarith
  let a : ℝ := (d : ℝ) * (2 - s) / denom_a
  have ha_pos : 0 < a := div_pos (mul_pos hd_pos (by linarith)) hdenom_a_pos
  have ha_lt_one : a < 1 := by dsimp [a, denom_a]; rw [div_lt_one hdenom_a_pos]; nlinarith
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt_one
  have ha_weight_le : -2 * (α + 1) + 2 * α * a ≤ 0 := by nlinarith
  let k : ℕ := Nat.ceil (1 / (1 - a))
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by
    have : (0 : ℝ) < k := lt_of_lt_of_le (div_pos one_pos h1ma_pos) (Nat.le_ceil _)
    exact_mod_cast this)
  have hka : (k : ℝ) * a ≤ (k : ℝ) - 1 := by
    have hmul : 1 ≤ (k : ℝ) * (1 - a) := (div_le_iff₀ h1ma_pos).mp (Nat.le_ceil _); linarith
  let Csob : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (2 : ℝ≥0∞).toReal
  let K : ℝ := α + B * (k : ℝ)
  let C_err : ℝ := 2 * Csob ^ 2 * K ^ 2
  let C_young : ℝ := (1 - a) * (2 * a) ^ (a / (1 - a)) * C_err ^ (1 / (1 - a))
  let c₁ : ℝ := 4 * Csob ^ 2 + 1
  let c₂ : ℝ := 2 * C_young + 1
  have hCy_nn : 0 ≤ C_young := mul_nonneg (mul_nonneg h1ma_pos.le
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by positivity) _)
  have hc₁_pos : 0 < c₁ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hc₂_pos : 0 < c₂ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun f hf hfs hfgrad ↦ ?_⟩
  have hfs_int : Integrable (fun x ↦ |f x| ^ s) volume := by
    simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_memLp hs_pos hfs
  have hfs_nn : 0 ≤ ∫ x, |f x| ^ s := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hG_nn : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β) :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)
  refine fatou_pass_to_limit hd α k hf.continuous.aestronglyMeasurable (add_nonneg
    (mul_nonneg hc₁_pos.le hG_nn) (mul_nonneg hc₂_pos.le (Real.rpow_nonneg hfs_nn _))) fun n ↦ ?_
  have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hψf, hDψf⟩ := memLp_weightedCutoff_of_continuous α k hk1 ((n : ℝ) + 1)
    (by positivity) hf.continuous
  obtain ⟨hmem_n, hsob_n⟩ := finite_scale_weighted_sobolev hd hβα k ((n : ℝ) + 1)
    (hasWeakFDerivOn_fderiv_of_contDiff hf) hψf hDψf hfgrad
  let L_R : ℝ := (∫ x, |weightedCutoff α k ((n : ℝ) + 1) x * f x| ^ pstar_real) ^
    (((d : ℝ) - 2) / (d : ℝ))
  have hint_n := integrable_norm_rpow_of_memLp (by positivity : 0 < pstar_real) hmem_n
  have hDψf_int := integrable_fderiv_mul_sq hDψf
  have hexp_sum : 2 * a / pstar_real + 2 * (1 - a) / s = 1 := by
    have hda_ne : denom_a ≠ 0 := hdenom_a_pos.ne'
    have h1ma_eq : 1 - a = 2 * s / denom_a := by
      dsimp [a]; field_simp [hda_ne]; dsimp [denom_a]; ring
    rw [h1ma_eq]; dsimp [pstar_real, a]
    field_simp [hd_pos.ne', hdm2.ne', hs_pos.ne', hda_ne]; dsimp [denom_a]; ring
  have herr_int := (integral_rpow_mul_rpow_le_aux (μ := volume) (C := K ^ 2)
    (a := 2 * a / pstar_real) (b := 2 * (1 - a) / s) (sq_nonneg _)
    (by positivity) (by positivity) hexp_sum
    (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    hint_n hfs_int hDψf_int.aestronglyMeasurable fun x ↦ by
      have hgrad := norm_fderiv_weightedCutoff_le hB0 hB hα hk1 hR ha_pos.le ha_lt_one.le hka x
      have hjb_pos := japaneseBracket_pos x
      have hjb_split : japaneseBracket x ^ (-2 * (α + 1)) ≤ (bracketWeight α x) ^ (2 * a) := by
        rw [bracketWeight, ← Real.rpow_mul hjb_pos.le,
          show -2 * (α + 1) = (-α) * (2 * a) + (-2 * (α + 1) + 2 * α * a) by ring,
          Real.rpow_add hjb_pos]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hjb_pos.le _)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) ha_weight_le)
      have hη_nn : 0 ≤ scaledBumpPow k ((n : ℝ) + 1) x := pow_nonneg (baseBump d).nonneg k
      have hgrad_sq : ‖fderiv ℝ (weightedCutoff α k ((n : ℝ) + 1)) x‖ ^ 2 ≤
          K ^ 2 * (scaledBumpPow k ((n : ℝ) + 1) x) ^ (2 * a) *
            (bracketWeight α x) ^ (2 * a) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans ?_
        rw [mul_pow, mul_pow, ← Real.rpow_two (scaledBumpPow _ _ _ ^ a),
          ← Real.rpow_two (japaneseBracket x ^ _), ← Real.rpow_mul hη_nn,
          ← Real.rpow_mul hjb_pos.le, show α + B * (k : ℝ) = K from rfl,
          show (-α - 1) * 2 = -2 * (α + 1) by ring, show a * 2 = 2 * a by ring]
        exact mul_le_mul_of_nonneg_left hjb_split (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg hη_nn _))
      have hpstar_ne : pstar_real ≠ 0 := by positivity
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_div_cancel₀ _ hpstar_ne, mul_div_cancel₀ _ hs_pos.ne', weightedCutoff, bracketWeight,
        abs_mul, abs_of_nonneg (mul_nonneg hη_nn (Real.rpow_nonneg hjb_pos.le _)),
        Real.mul_rpow (mul_nonneg hη_nn (Real.rpow_nonneg hjb_pos.le _)) (abs_nonneg _),
        Real.mul_rpow hη_nn (Real.rpow_nonneg hjb_pos.le _)]
      have hfa : |f x| ^ (2 * a) * |f x| ^ (2 * (1 - a)) = |f x| ^ 2 := by
        rcases (abs_nonneg (f x)).eq_or_lt with hf0 | hf_pos
        · rw [← hf0, Real.zero_rpow (by positivity), zero_mul]; norm_num
        · rw [← Real.rpow_add hf_pos, show 2 * a + 2 * (1 - a) = 2 by ring, Real.rpow_two]
      dsimp only [bracketWeight] at hgrad_sq
      exact (mul_le_mul_of_nonneg_right hgrad_sq (sq_nonneg _)).trans_eq (by rw [← hfa]; ring)).2
  have herr_pow : ∫ x, ‖fderiv ℝ (weightedCutoff α k ((n : ℝ) + 1)) x‖ ^ 2 * |f x| ^ 2 ≤
      K ^ 2 * (L_R ^ a * ((∫ x, |f x| ^ s) ^ (2 / s)) ^ (1 - a)) := by
    refine herr_int.trans_eq ?_; dsimp [L_R]
    rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hfs_nn]
    congr 1; congr 1
    · congr 1; dsimp [pstar_real]; field_simp [hd_pos.ne', hdm2.ne']
    · congr 1; ring
  have hL_le : L_R ≤ 2 * Csob ^ 2 * (∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
      C_err * (L_R ^ a * ((∫ x, |f x| ^ s) ^ (2 / s)) ^ (1 - a)) :=
    hsob_n.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left herr_pow
      (mul_nonneg zero_le_two (sq_nonneg Csob))).trans_eq (by dsimp [C_err]; ring)))
  have hy := young_half_absorb ha_pos ha_lt_one
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (by positivity) (Real.rpow_nonneg hfs_nn _) hL_le
  have h2c₁ : 2 * (2 * Csob ^ 2) ≤ c₁ := by dsimp [c₁]; linarith
  have h2y : 2 * C_young ≤ c₂ := by dsimp [c₂]; linarith
  exact ⟨hmem_n, hy.trans (add_le_add ((le_of_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right h2c₁ hG_nn)) (mul_le_mul_of_nonneg_right h2y
      (Real.rpow_nonneg hfs_nn _)))⟩

/-- **Japanese-bracket weighted Sobolev inequality (`thm:ld-bracket-sobolev`)**.
Let $d \ge 3$, $\alpha \ge 0$, $\beta \le \alpha$, and $1 \le s \le \frac{2d}{d-2}$.
There exist constants $c_1, c_2 > 0$ depending only on $d, \alpha, \beta, s$ (in fact independent
of $\beta$) such that for every $f \in C^1(\mathbb{R}^d)$ with $f \in L^s(\mathbb{R}^d)$ and
$\langle \cdot \rangle^{-\beta} \|\mathrm{D} f\| \in L^2(\mathbb{R}^d)$, one has
$\langle \cdot \rangle^{-\alpha} f \in L^{\frac{2d}{d-2}}(\mathbb{R}^d)$ and
$$\left(\int_{\mathbb{R}^d} |f(x)|^{\frac{2d}{d-2}}
    \langle x \rangle^{-\frac{2\alpha d}{d-2}}\,dx\right)^{\frac{d-2}{d}}
  \le c_1 \int_{\mathbb{R}^d} \|\mathrm{D} f(x)\|^2 \langle x \rangle^{-2\beta}\,dx
    + c_2 \left(\int_{\mathbb{R}^d} |f(x)|^s\,dx\right)^{2/s}.$$ -/
theorem japaneseBracket_weighted_sobolev {d : ℕ} (hd : 3 ≤ d)
    {α β : ℝ} (hα : 0 ≤ α) (hβα : β ≤ α) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f →
        MemLp f (ENNReal.ofReal s) volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-β) • fderiv ℝ f x) 2 volume →
        MemLp (fun x ↦ japaneseBracket x ^ (-α) * f x)
          (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
        (∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
            japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) ^
            (((d : ℝ) - 2) / (d : ℝ)) ≤
          c₁ * (∫ x, ‖fderiv ℝ f x‖ ^ 2 * japaneseBracket x ^ (-2 * β)) +
            c₂ * (∫ x, |f x| ^ s) ^ (2 / s) := by
  rcases lt_trichotomy s 2 with hs_lt | rfl | hs_gt
  · exact japaneseBracket_weighted_sobolev_lt_two hd hα hβα hs1 hs_lt
  · obtain ⟨c₁, hc₁, c₂, hc₂, hthm⟩ :=
      japaneseBracket_weighted_sobolev_two_of_hasWeakFDerivOn hd hα hβα
    refine ⟨c₁, hc₁, c₂, hc₂, fun f hf hfs hfgrad ↦ ?_⟩
    rw [show (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 by norm_num] at hfs
    obtain ⟨hmem, hint⟩ := hthm f (fderiv ℝ f) (hasWeakFDerivOn_fderiv_of_contDiff hf) hfs hfgrad
    refine ⟨hmem, hint.trans_eq (by
      congr 2; rw [div_self two_ne_zero, Real.rpow_one]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.rpow_two, sq_abs]))⟩
  · exact japaneseBracket_weighted_sobolev_gt_two hd hα hβα hs_gt hs2

end WeightedSobolevInequality

/-! ### 2. Positive Gaussian non-vacuity check -/

section Witness

private lemma memLp_wholeSpaceGaussian_of_pos {d : ℕ} (c : ℝ) {b r : ℝ} (hb : 0 < b)
    (hr : 0 < r) : MemLp (wholeSpaceGaussian (d := d) c b) (ENNReal.ofReal r) volume := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖wholeSpaceGaussian c b x‖ ^ r) volume := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖wholeSpaceGaussian c b x‖ ^ r) =
        wholeSpaceGaussian (|c| ^ r) (r * b) from funext fun x ↦ by
      rw [Real.norm_eq_abs, wholeSpaceGaussian_apply, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (abs_nonneg c) (Real.exp_nonneg _), ← Real.exp_mul,
        wholeSpaceGaussian_apply]; congr 2; ring]
    exact (memWeightedL1_wholeSpaceGaussian 0 (|c| ^ r) (mul_pos hr hb)).integrable le_rfl
  exact (integrable_norm_rpow_iff (contDiff_wholeSpaceGaussian c b).continuous.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp (by
    simpa only [ENNReal.toReal_ofReal hr.le] using hint)

private lemma memLp_weighted_fderiv_wholeSpaceGaussian {d : ℕ} (c : ℝ) {b : ℝ} (hb : 0 < b)
    {β : ℝ} (hβ : 0 ≤ β) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ (-β) •
      fderiv ℝ (wholeSpaceGaussian c b) x) 2 volume := by
  have haesm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket x ^ (-β) • fderiv ℝ (wholeSpaceGaussian c b) x) volume :=
    (continuous_japaneseBracket_rpow (-β)).aestronglyMeasurable.smul
      ((contDiff_wholeSpaceGaussian (d := d) c b).continuous_fderiv (by simp)).aestronglyMeasurable
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖japaneseBracket x ^ (-β) • fderiv ℝ (wholeSpaceGaussian c b) x‖ ^ (2 : ℝ))
      volume := by
    refine ((memWeightedL1_wholeSpaceGaussian (d := d) 2 1 (mul_pos two_pos hb)).const_mul
      (4 * b ^ 2 * c ^ 2)).mono'
      ((Real.continuous_rpow_const zero_le_two).comp_aestronglyMeasurable haesm.norm)
      (Eventually.of_forall fun x ↦ ?_)
    have hjb_pos := japaneseBracket_pos x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hjb_pos.le _),
      (hasFDerivAt_wholeSpaceGaussian c b x).fderiv, norm_smul, Real.norm_eq_abs,
      innerSL_apply_norm, mul_pow, mul_pow, sq_abs, ← Real.rpow_natCast,
      ← Real.rpow_mul hjb_pos.le, show (-β) * (2 : ℕ) = -2 * β by ring]
    have hnorm_sq : ‖x‖ ^ 2 ≤ japaneseBracket x ^ (2 : ℝ) := by
      rw [japaneseBracket_rpow_two]; linarith
    have hexp2 : wholeSpaceGaussian c b x ^ 2 = c ^ 2 * wholeSpaceGaussian 1 (2 * b) x := by
      rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, one_mul, mul_pow,
        ← Real.exp_nat_mul]; congr 2; ring
    refine ((mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x)
      (by linarith))
      (show (-2 * b * wholeSpaceGaussian c b x) ^ 2 * ‖x‖ ^ 2 ≤
          4 * b ^ 2 * (c ^ 2 * wholeSpaceGaussian 1 (2 * b) x) * japaneseBracket x ^ (2 : ℝ) from by
        rw [← hexp2]
        exact (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)).trans_eq' (by ring))
      (by positivity) zero_le_one).trans_eq (by ring))
  exact (integrable_norm_rpow_iff haesm two_ne_zero (by simp)).mp
    (by simpa only [ENNReal.toReal_ofNat] using hint)

private theorem japaneseBracket_weighted_sobolev_gaussian_nonvacuity {d : ℕ} (hd : 3 ≤ d)
    {α β : ℝ} (hα : 0 ≤ α) (hβα : β ≤ α) (hβ : 0 ≤ β) {s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    ContDiff ℝ 1 f ∧ MemLp f (ENNReal.ofReal s) volume ∧
      MemLp (fun x ↦ japaneseBracket x ^ (-β) • fderiv ℝ f x) 2 volume ∧
      MemLp (fun x ↦ japaneseBracket x ^ (-α) * f x)
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
      0 < ∫ x, |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
        japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2)) := by
  intro f
  obtain ⟨_, _, _, _, hthm⟩ := japaneseBracket_weighted_sobolev hd hα hβα hs1 hs2
  have hc1 : ContDiff ℝ 1 f := (contDiff_wholeSpaceGaussian 1 1).of_le (by simp)
  have hfs := memLp_wholeSpaceGaussian_of_pos (d := d) 1 zero_lt_one (r := s) (by linarith)
  have hfgrad := memLp_weighted_fderiv_wholeSpaceGaussian (d := d) 1 zero_lt_one hβ
  obtain ⟨hmem, _⟩ := hthm f hc1 hfs hfgrad
  refine ⟨hc1, hfs, hfgrad, hmem, ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
        japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) volume := by
    refine (integrable_norm_rpow_of_memLp (by positivity : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2))
      hmem).congr (Eventually.of_forall fun x ↦ ?_)
    have hjb_pos := japaneseBracket_pos x; dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hjb_pos.le _)
        (wholeSpaceGaussian_nonneg zero_le_one 1 x)),
      Real.mul_rpow (Real.rpow_nonneg hjb_pos.le _) (wholeSpaceGaussian_nonneg zero_le_one 1 x),
      ← Real.rpow_mul hjb_pos.le, abs_of_nonneg (wholeSpaceGaussian_nonneg zero_le_one 1 x),
      mul_comm]; congr 2; ring
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (Real.rpow_nonneg
    (abs_nonneg _) _) (Real.rpow_nonneg (japaneseBracket_nonneg x) _)) hint).mpr ?_
  rw [show Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦
      |f x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) *
        japaneseBracket x ^ (-2 * α * (d : ℝ) / ((d : ℝ) - 2))) = univ from by
    ext x; simp only [Function.mem_support, mem_univ, iff_true]
    have hf_pos : 0 < f x := by simp [f, wholeSpaceGaussian_apply, Real.exp_pos]
    exact mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hf_pos.ne') _).ne'
      (Real.rpow_pos_of_pos (japaneseBracket_pos x) _).ne']
  exact isOpen_univ.measure_pos volume univ_nonempty

end Witness

end PaperLib.Analysis.PDE.LandauDiffusion
