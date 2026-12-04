/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Backward Shift and Cauchy--Bergman Coefficient Inequality in $A_\alpha^p(\mathbb{D})$

Develops the bounded backward shift operator `Complex.DiskWeightedBergmanSpace.backwardShift` on
the weighted Bergman spaces `Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$,
$\alpha > -1$), its divided-difference API, Taylor-coefficient shift law, and $m$-step
Taylor-remainder factorization, together with the sharp Cauchy--Bergman Taylor coefficient
inequality in terms of Euler's beta function `ProbabilityTheory.beta` and concrete monomial
witnesses.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.differentiableOn_dslope_weightedBergman`,
  `Complex.DiskWeightedBergmanSpace.memLp_dslope_weightedBergman`,
  `Complex.DiskWeightedBergmanSpace.backwardShift`,
  `Complex.DiskWeightedBergmanSpace.backwardShift_def`,
  `Complex.DiskWeightedBergmanSpace.backwardShift_apply_zero`,
  `Complex.DiskWeightedBergmanSpace.backwardShift_apply_of_mem_of_ne_zero`,
  `Complex.DiskWeightedBergmanSpace.backwardShift_apply_of_notMem`,
  `Complex.DiskWeightedBergmanSpace.norm_backwardShift_le`,
  `Complex.DiskWeightedBergmanSpace.opNorm_backwardShift_le`:
  bounded backward shift operator `f ↦ (z ↦ (f z - f 0) / z)` (with `deriv f 0` at `0`) on
  `DiskWeightedBergmanSpace p α`.
* `Complex.DiskWeightedBergmanSpace.mul_backwardShift_add_eval_zero`,
  `Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_backwardShift`,
  `Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_iterate_backwardShift`,
  `Complex.DiskWeightedBergmanSpace.iterate_backwardShift_mul_pow_add_sum`:
  fundamental shift identity, Taylor-coefficient shift law, and $m$-step Taylor-remainder
  factorization on `Metric.ball (0 : ℂ) 1`.
* `Complex.DiskWeightedBergmanSpace.norm_monomial_rpow_eq_beta`,
  `Complex.DiskWeightedBergmanSpace.norm_taylorCoeffCLM_rpow_le`,
  `Complex.DiskWeightedBergmanSpace.norm_iteratedDeriv_zero_rpow_le`,
  `Complex.DiskWeightedBergmanSpace.norm_iteratedDeriv_zero_rpow_le_normalized`:
  sharp Cauchy--Bergman Taylor coefficient inequality on `DiskWeightedBergmanSpace p α`.
* `Complex.DiskWeightedBergmanSpace.backwardShift_monomial_zero`,
  `Complex.DiskWeightedBergmanSpace.backwardShift_monomial_succ`,
  `Complex.DiskWeightedBergmanSpace.norm_taylorCoeffCLM_monomial_rpow`,
  `Complex.DiskWeightedBergmanSpace.norm_iteratedDeriv_zero_monomial_rpow`:
  concrete monomial shift identities and equality attainment in the Cauchy--Bergman bound.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### Bounded Backward Shift on `DiskWeightedBergmanSpace p α` -/

section BackwardShiftDiff

variable {p α : ℝ}

/-- The divided difference `dslope f 0` of `f : DiskWeightedBergmanSpace p α` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_dslope_weightedBergman (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (dslope (f : ℂ → ℂ) 0) (ball (0 : ℂ) 1) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
    f.differentiableOn

end BackwardShiftDiff

section BackwardShiftConstruction

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

private lemma p_pos_shift : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero_shift : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (p_pos_shift (p := p))).ne'

private lemma alpha_add_one_pos_shift : 0 < α + 1 := by
  linarith [(Fact.out : -1 < α)]

private lemma norm_dslope_le_on_ball (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    ‖dslope (f : ℂ → ℂ) 0 z‖ ≤
      2 * ‖f z‖ + 2 * ((α + 1) ^ (1 / p) * ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1)) * ‖f‖ := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_shift (α := α)
  have hd_diff : DifferentiableOn ℂ (dslope (f : ℂ → ℂ) 0) (ball (0 : ℂ) 1) :=
    differentiableOn_dslope_weightedBergman f
  set K : ℝ := 2 * ((α + 1) ^ (1 / p) * ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1))
  have hK_ge : 2 * (α + 1) ^ (1 / p) ≤ K := by
    have h1 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (-((α + 2) / p)) := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ (α + 1) ^ (1 / p) := Real.rpow_nonneg hα1.le _
    dsimp only [K]
    nlinarith
  by_cases hhalf : ‖z‖ ≤ 1 / 2
  · have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) (1 / 2)) isBounded_ball
      ⟨hd_diff.mono (ball_subset_ball (by norm_num)),
        hd_diff.continuousOn.mono (closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by norm_num)))⟩
      (C := K * ‖f‖) (fun w hw ↦ by
        have hws : w ∈ sphere (0 : ℂ) (1 / 2) := frontier_ball_subset_sphere hw
        have hwn : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hws
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; norm_num)
        have hwB : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; norm_num
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, norm_div, hwn]
        have hev := f.norm_eval_le hwB
        rw [hwn, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num] at hev
        calc
          ‖f w - f 0‖ / (1 / 2 : ℝ) = 2 * ‖f w - f 0‖ := by ring
          _ ≤ 2 * (‖f w‖ + ‖f 0‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_two
          _ ≤ 2 * ((α + 1) ^ (1 / p) * (3 / 4 : ℝ) ^ (-((α + 2) / p)) * ‖f‖ +
              (α + 1) ^ (1 / p) * ‖f‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hev f.norm_apply_zero_le) zero_le_two
          _ = K * ‖f‖ := by dsimp only [K]; ring)
      (by rw [closure_ball (0 : ℂ) (by norm_num), mem_closedBall_zero_iff]; exact hhalf)
    linarith [norm_nonneg (f z)]
  · push Not at hhalf
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div]
    have hinv : ‖z‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hz0) zero_lt_two]; linarith
    calc
      ‖f z - f 0‖ / ‖z‖ = ‖z‖⁻¹ * ‖f z - f 0‖ := by rw [div_eq_inv_mul]
      _ ≤ 2 * (‖f z‖ + ‖f 0‖) :=
        mul_le_mul hinv (norm_sub_le _ _) (norm_nonneg _) zero_le_two
      _ ≤ 2 * ‖f z‖ + 2 * (α + 1) ^ (1 / p) * ‖f‖ := by linarith [f.norm_apply_zero_le]
      _ ≤ 2 * ‖f z‖ + K * ‖f‖ := by nlinarith [norm_nonneg f]

/-- The divided difference `dslope f 0` of `f : DiskWeightedBergmanSpace p α` belongs to
`L^p(weightedDiskAreaMeasure α)`. -/
theorem memLp_dslope_weightedBergman (f : DiskWeightedBergmanSpace p α) :
    MemLp (dslope (f : ℂ → ℂ) 0) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hsm : AEStronglyMeasurable (dslope (f : ℂ → ℂ) 0) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_dslope_weightedBergman f).continuousOn
  have hdom : MemLp (fun z ↦ 2 * ‖f z‖ +
        2 * ((α + 1) ^ (1 / p) * ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1)) * ‖f‖)
      (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
    (f.memLp.norm.const_mul 2).add (memLp_const _)
  exact hdom.mono' hsm (ae_mem_ball_weightedDiskAreaMeasure α |>.mono
    fun z _ ↦ norm_dslope_le_on_ball f z)

private lemma norm_mkOfDifferentiableOn_dslope_le (f : DiskWeightedBergmanSpace p α) :
    ‖mkOfDifferentiableOn p α (dslope (f : ℂ → ℂ) 0)
      (differentiableOn_dslope_weightedBergman f) (memLp_dslope_weightedBergman f)‖ ≤
      (4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p))) * ‖f‖ := by
  have hp0 : 0 < p := p_pos_shift (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_shift (α := α)
  let F : DiskWeightedBergmanSpace p α := mkOfDifferentiableOn p α (dslope (f : ℂ → ℂ) 0)
    (differentiableOn_dslope_weightedBergman f) (memLp_dslope_weightedBergman f)
  set K : ℝ := 2 * ((α + 1) ^ (1 / p) * ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1))
  set K₀ : ℝ := 2 * ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1)
  have hK_nn : 0 ≤ K := by positivity
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hle_eLp : eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
      eLpNorm (fun z ↦ 2 * ‖f z‖ + K * ‖f‖) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
    refine eLpNorm_mono_ae F.memLp.aestronglyMeasurable
      ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    rw [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, Real.norm_of_nonneg (by positivity)]
    exact norm_dslope_le_on_ball f z
  have htri : eLpNorm ((fun z ↦ 2 * ‖f z‖) + (fun _ ↦ K * ‖f‖))
      (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
      eLpNorm (fun z ↦ 2 * ‖f z‖) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) +
        eLpNorm (fun _ : ℂ ↦ K * ‖f‖) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
    eLpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
  have h1 : eLpNorm (fun z ↦ 2 * ‖f z‖) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) =
      2 * eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
    have hsm := eLpNorm_const_smul (2 : ℝ) (fun z ↦ ‖f z‖)
      (ENNReal.ofReal p) (weightedDiskAreaMeasure α)
    have hfun : ((2 : ℝ) • fun z ↦ ‖f z‖) = fun z ↦ 2 * ‖f z‖ := rfl
    rw [hfun, eLpNorm_norm (hf := f.memLp.aestronglyMeasurable)] at hsm
    rw [hsm, ← ofReal_norm, Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
  have h2 : eLpNorm (fun _ : ℂ ↦ K * ‖f‖) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) =
      ENNReal.ofReal (K₀ * ‖f‖) := by
    rw [eLpNorm_const' (K * ‖f‖) (ofReal_p_ne_zero_shift (p := p)) ENNReal.ofReal_ne_top,
      weightedDiskAreaMeasure_univ, ENNReal.toReal_ofReal hp0.le, ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg hK_nn (norm_nonneg _)),
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one hα1.le) (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hK_nn (norm_nonneg _))]
    congr 1
    rw [one_div, Real.inv_rpow hα1.le, ← Real.rpow_neg hα1.le]
    calc
      K * ‖f‖ * (α + 1) ^ (-(1 / p))
          = 2 * (((α + 1) ^ (1 / p) * (α + 1) ^ (-(1 / p))) *
              ((3 / 4 : ℝ) ^ (-((α + 2) / p)) + 1)) * ‖f‖ := by dsimp only [K]; ring
      _ = K₀ * ‖f‖ := by
        rw [← Real.rpow_add hα1, add_neg_cancel, Real.rpow_zero, one_mul]
  have htot := hle_eLp.trans htri
  rw [h1, h2] at htot
  have hfin : 2 * eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) +
      ENNReal.ofReal (K₀ * ‖f‖) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) f.memLp.eLpNorm_ne_top,
      ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfin htot
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) f.memLp.eLpNorm_ne_top)
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg hK₀_nn (norm_nonneg _)), ← norm_eq_eLpNorm,
    ← norm_eq_eLpNorm] at hreal
  change ‖F‖ ≤ _
  linarith

end BackwardShiftConstruction

section BackwardShiftDef

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- The bounded backward shift operator
`backwardShift p α : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α`,
mapping `f` to `z ↦ (f z - f 0) / z` (with value `deriv f 0` at `0`), extended by `0` outside
`Metric.ball (0 : ℂ) 1`. -/
@[expose]
def backwardShift : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p α (dslope (f : ℂ → ℂ) 0)
        (differentiableOn_dslope_weightedBergman f) (memLp_dslope_weightedBergman f)
      map_add' := fun f g ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, add_apply]
        by_cases hz0 : z = 0
        · subst hz0
          have hf0 := f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hg0 := g.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hfun : ((f + g : DiskWeightedBergmanSpace p α) : ℂ → ℂ) =
              (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
          rw [dslope_same, dslope_same, dslope_same, hfun]
          exact deriv_add hf0 hg0
        · simp [dslope_of_ne _ hz0, slope_def_field, add_sub_add_comm, add_div]
      map_smul' := fun c f ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, smul_apply, RingHom.id_apply]
        by_cases hz0 : z = 0
        · subst hz0
          have hf0 := f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hfun : ((c • f : DiskWeightedBergmanSpace p α) : ℂ → ℂ) =
              fun w ↦ c * f w := rfl
          rw [dslope_same, dslope_same, hfun]
          exact deriv_const_mul c hf0
        · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
            sub_zero, smul_apply, smul_apply, ← mul_sub, mul_div_assoc] }
    (4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p)))
    (fun f ↦ by exact norm_mkOfDifferentiableOn_dslope_le f)

end BackwardShiftDef

section BackwardShiftLemmas

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Definitional expansion of `DiskWeightedBergmanSpace.backwardShift`. -/
theorem backwardShift_def (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    backwardShift p α f z = (ball (0 : ℂ) 1).indicator (dslope (f : ℂ → ℂ) 0) z :=
  rfl

@[simp, grind =]
theorem backwardShift_apply_zero (f : DiskWeightedBergmanSpace p α) :
    backwardShift p α f 0 = deriv f 0 := by
  rw [backwardShift_def, indicator_of_mem (mem_ball_self zero_lt_one), dslope_same]

@[simp, grind =]
theorem backwardShift_apply_of_mem_of_ne_zero (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    backwardShift p α f z = (f z - f 0) / z := by
  rw [backwardShift_def, indicator_of_mem hz, dslope_of_ne _ hz0, slope_def_field, sub_zero]

/-- Outside `ball 0 1`, `backwardShift p α f` vanishes. -/
@[grind =]
theorem backwardShift_apply_of_notMem (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    backwardShift p α f z = 0 :=
  (backwardShift p α f).eq_zero_of_notMem hz

/-- Pointwise norm bound for `backwardShift p α`:
`‖backwardShift p α f‖ ≤ (4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p))) * ‖f‖`. -/
theorem norm_backwardShift_le (f : DiskWeightedBergmanSpace p α) :
    ‖backwardShift p α f‖ ≤ (4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p))) * ‖f‖ :=
  norm_mkOfDifferentiableOn_dslope_le f

/-- Operator-norm bound for `backwardShift p α`:
`‖backwardShift p α‖ ≤ 4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p))`. -/
theorem opNorm_backwardShift_le :
    ‖backwardShift p α‖ ≤ 4 + 2 * (3 / 4 : ℝ) ^ (-((α + 2) / p)) :=
  (backwardShift p α).opNorm_le_bound (by positivity) norm_backwardShift_le

/-- Fundamental shift identity on `Metric.ball (0 : ℂ) 1`:
`z * backwardShift p α f z + f 0 = f z`. -/
theorem mul_backwardShift_add_eval_zero (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    z * backwardShift p α f z + f 0 = f z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [backwardShift_apply_of_mem_of_ne_zero f hz hz0, mul_div_cancel₀ _ hz0, sub_add_cancel]

/-- Shifting effect of `backwardShift` on Taylor coefficients at `0`:
`taylorCoeffCLM p α n (backwardShift p α f) = taylorCoeffCLM p α (n + 1) f`. -/
theorem taylorCoeffCLM_backwardShift (n : ℕ) (f : DiskWeightedBergmanSpace p α) :
    taylorCoeffCLM p α n (backwardShift p α f) = taylorCoeffCLM p α (n + 1) f := by
  let g : DiskWeightedBergmanSpace p α := backwardShift p α f
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * g z + f 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact (mul_backwardShift_add_eval_zero f hz).symm
  have hid : ContDiffAt ℂ (n + 1 : ℕ) (fun z : ℂ ↦ z) 0 := contDiffAt_id
  have hg : ContDiffAt ℂ (n + 1 : ℕ) (g : ℂ → ℂ) 0 :=
    (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  have hconst : ContDiffAt ℂ (n + 1 : ℕ) (fun _ : ℂ ↦ f 0) 0 := contDiffAt_const
  have hmul : ContDiffAt ℂ (n + 1 : ℕ) (fun z : ℂ ↦ z * g z) 0 := hid.mul hg
  have hiter : iteratedDeriv (n + 1) f 0 =
      iteratedDeriv (n + 1) (fun z : ℂ ↦ z * g z) 0 := by
    rw [hev.iteratedDeriv_eq (n + 1)]
    have hadd := iteratedDeriv_add (n := n + 1) hmul hconst
    change iteratedDeriv (n + 1) ((fun z : ℂ ↦ z * g z) + fun _ ↦ f 0) 0 = _
    rw [hadd, iteratedDeriv_const,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), add_zero]
  have hleibniz : iteratedDeriv (n + 1) (fun z : ℂ ↦ z * g z) 0 =
      ((n + 1 : ℕ) : ℂ) * iteratedDeriv n g 0 := by
    change iteratedDeriv (n + 1) ((fun z : ℂ ↦ z) * (g : ℂ → ℂ)) 0 = _
    rw [iteratedDeriv_mul hid hg]
    have hterm : ∀ i ∈ Finset.range (n + 2),
        ((n + 1).choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z) 0 *
            iteratedDeriv (n + 1 - i) g 0 =
          if i = 1 then ((n + 1 : ℕ) : ℂ) * iteratedDeriv n g 0 else 0 := fun i _ ↦ by
      rw [iteratedDeriv_fun_id_zero]
      split_ifs with hi
      · subst hi; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  rw [taylorCoeffCLM_apply, taylorCoeffCLM_apply, hiter, hleibniz, Nat.factorial_succ]
  push_cast
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  dsimp only [g]
  field_simp [hn1]

/-- Iterated shift identity on Taylor coefficients:
`taylorCoeffCLM p α n ((backwardShift p α)^[m] f) = taylorCoeffCLM p α (n + m) f`. -/
theorem taylorCoeffCLM_iterate_backwardShift (m n : ℕ) (f : DiskWeightedBergmanSpace p α) :
    taylorCoeffCLM p α n ((backwardShift p α)^[m] f) = taylorCoeffCLM p α (n + m) f := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', taylorCoeffCLM_backwardShift, ih,
      show n + 1 + m = n + (m + 1) by ring]

/-- Iterated $m$-step Taylor-remainder factorization via `backwardShift`: for every `m : ℕ` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`(∑ n ∈ Finset.range m, taylorCoeffCLM p α n f * z ^ n) +`
`z ^ m * ((backwardShift p α)^[m] f z) = f z`. -/
theorem iterate_backwardShift_mul_pow_add_sum (f : DiskWeightedBergmanSpace p α) (m : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ n ∈ Finset.range m, taylorCoeffCLM p α n f * z ^ n) +
        z ^ m * ((backwardShift p α)^[m] f z) = f z := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have ih' := ih (backwardShift p α f)
    have hsum : ∑ n ∈ Finset.range (m + 1), taylorCoeffCLM p α n f * z ^ n =
        f 0 + z * ∑ n ∈ Finset.range m, taylorCoeffCLM p α n (backwardShift p α f) * z ^ n := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : taylorCoeffCLM p α 0 f * z ^ 0 = f 0 := by simp [taylorCoeffCLM_apply]
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [taylorCoeffCLM_backwardShift, pow_succ']
      ring
    rw [hsum, Function.iterate_succ_apply, pow_succ']
    calc f 0 + z * ∑ n ∈ Finset.range m, taylorCoeffCLM p α n (backwardShift p α f) * z ^ n +
          z * z ^ m * (backwardShift p α)^[m] (backwardShift p α f) z
        = f 0 + z * ((∑ n ∈ Finset.range m,
            taylorCoeffCLM p α n (backwardShift p α f) * z ^ n) +
              z ^ m * (backwardShift p α)^[m] (backwardShift p α f) z) := by ring
      _ = f 0 + z * backwardShift p α f z := by rw [ih']
      _ = f z := by rw [add_comm]; exact mul_backwardShift_add_eval_zero f hz

end BackwardShiftLemmas

/-! ### Cauchy--Bergman Taylor Coefficient Inequality -/

section CauchyBergmanInequality

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Exact $A_\alpha^p$-norm of monomials in terms of Euler's beta function:
`‖monomial p α n‖ ^ p = ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)`. -/
theorem norm_monomial_rpow_eq_beta (n : ℕ) :
    ‖monomial p α n‖ ^ p = ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  rw [norm_monomial_rpow, ProbabilityTheory.beta]
  congr 2
  ring

private lemma circleAverage_taylorCoeff_mul_pow_le (f : DiskWeightedBergmanSpace p α) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ ((n : ℝ) * p) * ‖taylorCoeffCLM p α n f‖ ^ p ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
  have hp0 : 0 < p := p_pos_shift (p := p)
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hball_sub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans hsub
  have hd : DifferentiableOn ℂ (f : ℂ → ℂ) (closedBall (0 : ℂ) r) := f.differentiableOn.mono hsub
  have hci := hd.circleIntegral_one_div_sub_center_pow_smul hr0 n
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoeff_eq : taylorCoeffCLM p α n f =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [hci, smul_eq_mul, taylorCoeffCLM_apply]
    field_simp [h2piI]
  let μ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))) univ = 1
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]⟩
  have hcont : Continuous (fun θ : ℝ ↦ f (circleMap 0 r θ)) :=
    (f.continuousOn.mono hball_sub).comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ circleMap_mem_sphere' 0 r θ
  have hint1 : Integrable (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖) μ :=
    ((hcont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have hintp : Integrable (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p) μ :=
    (((hcont.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have hnorm_circ : ∀ θ : ℝ,
      ‖deriv (circleMap 0 r) θ •
          ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ))‖ =
        (r ^ n)⁻¹ * ‖f (circleMap 0 r θ)‖ := fun θ ↦ by
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, sub_zero, norm_mul, norm_mul, norm_mul,
      norm_I, mul_one, norm_div, norm_one, norm_pow, norm_circleMap_zero, abs_of_pos hr0,
      pow_succ]
    field_simp [hr0.ne']
  have hnorm_le : r ^ n * ‖taylorCoeffCLM p α n f‖ ≤ ∫ θ, ‖f (circleMap 0 r θ)‖ ∂μ := by
    rw [hcoeff_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have htri := norm_integral_le_integral_norm
      (fun θ ↦ deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ)))
      (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    simp_rw [hnorm_circ, integral_const_mul] at htri
    have havg_eq : (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖ =
        ∫ θ, ‖f (circleMap 0 r θ)‖ ∂μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
        smul_eq_mul]
    calc
      r ^ n * ((2 * Real.pi)⁻¹ *
          ‖∫ θ in Ioc 0 (2 * Real.pi), deriv (circleMap 0 r) θ •
            ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ))‖)
          ≤ r ^ n * ((2 * Real.pi)⁻¹ *
              ((r ^ n)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr Real.two_pi_pos.le))
              (pow_nonneg hr0.le n)
      _ = (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖ := by
            field_simp [(pow_pos hr0 n).ne']
      _ = ∫ θ, ‖f (circleMap 0 r θ)‖ ∂μ := havg_eq
  have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hint1 hintp
  have hp_eq : ∫ θ, ‖f (circleMap 0 r θ)‖ ^ p ∂μ =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hp_eq] at hjensen
  have hpow := (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr0.le n) (norm_nonneg _))
    hnorm_le hp0.le).trans hjensen
  rwa [Real.mul_rpow (pow_nonneg hr0.le n) (norm_nonneg _), ← Real.rpow_natCast r n,
    ← Real.rpow_mul hr0.le] at hpow

/-- **Cauchy--Bergman Taylor coefficient inequality** on $A_\alpha^p(\mathbb{D})$:
for every $1 \le p < \infty$, $\alpha > -1$, `f : DiskWeightedBergmanSpace p α`, and `n : ℕ`,
`‖taylorCoeffCLM p α n f‖ ^ p ≤ ‖f‖ ^ p / ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)`. -/
theorem norm_taylorCoeffCLM_rpow_le (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    ‖taylorCoeffCLM p α n f‖ ^ p ≤
      ‖f‖ ^ p / ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  have hp0 : 0 < p := p_pos_shift (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_shift (α := α)
  have hbeta_pos : 0 < ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) :=
    ProbabilityTheory.beta_pos (by positivity) hα1
  rw [le_div_iff₀ hbeta_pos, ← norm_monomial_rpow_eq_beta (p := p) (α := α) n,
    ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_smul]
  let g : DiskWeightedBergmanSpace p α := (taylorCoeffCLM p α n f) • monomial p α n
  change ‖g‖ ^ p ≤ ‖f‖ ^ p
  rw [norm_rpow_eq_integral, norm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real g.integrable_norm_rpow,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow]
  refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted g.integrable_norm_rpow)
    (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow) measurableSet_Ioo
    fun r ⟨hr0, hr1⟩ ↦ ?_
  have havg_g : Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r =
      r ^ ((n : ℝ) * p) * ‖taylorCoeffCLM p α n f‖ ^ p := by
    have hcongr : Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r =
        Real.circleAverage (fun _ ↦ r ^ ((n : ℝ) * p) * ‖taylorCoeffCLM p α n f‖ ^ p) 0 r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
      dsimp only [g]
      rw [smul_apply, monomial_apply_of_mem p α n hwm, norm_mul, norm_pow, hwn,
        ← Real.rpow_natCast r n, Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le, mul_comm]
    rw [hcongr, Real.circleAverage_const]
  rw [havg_g]
  exact mul_le_mul_of_nonneg_left (circleAverage_taylorCoeff_mul_pow_le f n hr0 hr1)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))

/-- **Cauchy--Bergman iterated-derivative inequality** at the origin on $A_\alpha^p(\mathbb{D})$:
for every $1 \le p < \infty$, $\alpha > -1$, `f : DiskWeightedBergmanSpace p α`, and `n : ℕ`,
`‖iteratedDeriv n f 0‖ ^ p ≤`
`(n ! : ℝ) ^ p * ‖f‖ ^ p / ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)`. -/
theorem norm_iteratedDeriv_zero_rpow_le (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ^ p ≤
      (n.factorial : ℝ) ^ p * ‖f‖ ^ p /
        ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hderiv : iteratedDeriv n f 0 = (n.factorial : ℂ) * taylorCoeffCLM p α n f := by
    rw [taylorCoeffCLM_apply, mul_inv_cancel_left₀ hfac_ne]
  rw [hderiv, norm_mul, Complex.norm_natCast,
    Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_taylorCoeffCLM_rpow_le f n)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- $(\alpha + 1)$-normalized form of the **Cauchy--Bergman iterated-derivative inequality**
on $A_\alpha^p(\mathbb{D})$ (with normalized area measure $(\alpha + 1)\,\mathrm{d}A_\alpha$):
`‖iteratedDeriv n f 0‖ ^ p ≤ (n ! : ℝ) ^ p * ((α + 1) * ‖f‖ ^ p) /`
`((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1))`. -/
theorem norm_iteratedDeriv_zero_rpow_le_normalized (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ^ p ≤
      (n.factorial : ℝ) ^ p * ((α + 1) * ‖f‖ ^ p) /
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_shift (α := α)
  have heq : (n.factorial : ℝ) ^ p * ((α + 1) * ‖f‖ ^ p) /
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) =
      (n.factorial : ℝ) ^ p * ‖f‖ ^ p /
        ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
    rw [mul_left_comm ((n.factorial : ℝ) ^ p), mul_div_mul_left _ _ hα1.ne']
  rw [heq]
  exact norm_iteratedDeriv_zero_rpow_le f n

end CauchyBergmanInequality

/-! ### Concrete Monomial Witnesses -/

section MonomialWitnesses

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- `backwardShift p α` annihilates the constant monomial `monomial p α 0`. -/
@[simp, grind =]
theorem backwardShift_monomial_zero :
    backwardShift p α (monomial p α 0) = 0 := by
  refine ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  rw [taylorCoeffCLM_backwardShift, taylorCoeffCLM_monomial, map_zero]
  simp

/-- `backwardShift p α` maps `monomial p α (n + 1)` to `monomial p α n`. -/
@[simp, grind =]
theorem backwardShift_monomial_succ (n : ℕ) :
    backwardShift p α (monomial p α (n + 1)) = monomial p α n := by
  refine ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  rw [taylorCoeffCLM_backwardShift, taylorCoeffCLM_monomial, taylorCoeffCLM_monomial]
  simp

/-- Sharpness of `norm_taylorCoeffCLM_rpow_le`: equality is attained on every monomial
`monomial p α n`. -/
theorem norm_taylorCoeffCLM_monomial_rpow (n : ℕ) :
    ‖taylorCoeffCLM p α n (monomial p α n)‖ ^ p =
      ‖monomial p α n‖ ^ p / ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_shift (α := α)
  have hp0 : 0 < p := p_pos_shift (p := p)
  have hbeta_pos : 0 < ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) :=
    ProbabilityTheory.beta_pos (by positivity) hα1
  rw [taylorCoeffCLM_monomial]
  simp only [↓reduceIte, norm_one, Real.one_rpow, norm_monomial_rpow_eq_beta,
    div_self hbeta_pos.ne']

/-- Sharpness of `norm_iteratedDeriv_zero_rpow_le`: equality is attained on every monomial
`monomial p α n`. -/
theorem norm_iteratedDeriv_zero_monomial_rpow (n : ℕ) :
    ‖iteratedDeriv n (monomial p α n) 0‖ ^ p =
      (n.factorial : ℝ) ^ p * ‖monomial p α n‖ ^ p /
        ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hderiv : iteratedDeriv n (monomial p α n) 0 =
      (n.factorial : ℂ) * taylorCoeffCLM p α n (monomial p α n) := by
    rw [taylorCoeffCLM_apply, mul_inv_cancel_left₀ hfac_ne]
  rw [hderiv, norm_mul, Complex.norm_natCast,
    Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _), mul_div_assoc,
    norm_taylorCoeffCLM_monomial_rpow]

end MonomialWitnesses

end DiskWeightedBergmanSpace

end Complex
